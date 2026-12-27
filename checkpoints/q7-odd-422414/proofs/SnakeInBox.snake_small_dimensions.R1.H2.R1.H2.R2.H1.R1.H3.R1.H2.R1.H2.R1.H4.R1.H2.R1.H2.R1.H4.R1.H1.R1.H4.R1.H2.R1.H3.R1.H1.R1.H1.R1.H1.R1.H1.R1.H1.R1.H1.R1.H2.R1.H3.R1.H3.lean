import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1974449) (lf 188022394601542) (lf 3424537)) (node (lf 113809185431687) (lf 12953526425) (lf 1013431976714764448) (lf 3318163)) (node (lf 119307280490633) (lf 127007486189767) (lf 139104396091597) (lf 123155503644696)) (node (lf 123705863905425) (lf 999913480378695822) (lf 66528305946681) (lf 131956831289446))) (node (node (lf 10134610055) (lf 11289668611578937106450) (lf 123709622493337) (lf 3309861)) (node (lf 3422724115) (lf 103366643826842) (lf 1612345298024710182) (lf 3342701)) (node (lf 85772310036618) (lf 14564335817) (lf 132507057660081) (lf 138548935098396)) (node (lf 15503646887) (lf 101553901283135817486237712) (lf 1121531562716496056) (lf 15503646887))) (node (node (lf 1138699) (lf 31339772796967) (lf 68725718491165) (lf 3506487)) (node (lf 14161436819) (lf 139101174472891) (lf 16712016103) (lf 3187075)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 134706483716275) (lf 128655343566906)) (node (lf 1044936280432230536) (lf 8855378520966094717072) (lf 139104597278908) (lf 1044936280432230536))) (node (node (lf 13624369291) (lf 35737953558581) (lf 53332555735073) (lf 3260741)) (node (lf 188435) (lf 106115557171361) (lf 129758144315562) (lf 105562780467216)) (node (lf 4362346513) (lf 44535523106831) (lf 139104933028083) (lf 131955220676686)) (node (lf 7315365933) (lf 6241853525) (lf 3162371) (lf 7315365933)))) (node (node (node (lf 9799024774) (lf 12953460881) (lf 1777753) (lf 3391773)) (node (lf 927820697673220230) (lf 1531963) (lf 1859683) (lf 3514795)) (node (lf 7969822186296669536392) (lf 126457260597382) (lf 1974385) (lf 136349643374616)) (node (lf 1008894837687255184) (lf 62127843434573) (lf 13872528070710125199416) (lf 131957099724906))) (node (node (lf 13355901063) (lf 133602945163411) (lf 136904298930329) (lf 3309863)) (node (lf 3422773267) (lf 35738222026805) (lf 1108013067185733798) (lf 3482023)) (node (lf 1286173) (lf 8560262142083443769480) (lf 132506990543024) (lf 1490998)) (node (lf 15503515783) (lf 132505178595529) (lf 68727329366077) (lf 15503515783))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 123709890928797) (lf 3391803)) (node (lf 86321931657363) (lf 138551150198940) (lf 16175145161) (lf 3416479)) (node (lf 157232310468630) (lf 14027432139) (lf 1108019665060905138) (lf 113262583201856)) (node (lf 1342104577746755594) (lf 1728595) (lf 2023647) (lf 1342104577746755594))) (node (node (lf 112710479126669) (lf 66524279136281) (lf 12987084341976047943712) (lf 3359055)) (node (lf 3691175943) (lf 106115489988768) (lf 62129722712141) (lf 126453501706256)) (node (lf 53330676293661) (lf 1504246261309030414) (lf 136355885498580) (lf 1884262)) (node (lf 11812552870) (lf 14832804051) (lf 3285391) (lf 11812552870)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 8120967257) (lf 3473695)) (node (lf 114909770817679) (lf 1414163272303001626) (lf 133606435250403) (lf 3424615)) (node (lf 1946378259) (lf 7047028807) (lf 70926084153393) (lf 105563585773596)) (node (lf 1368103) (lf 53331750412305) (lf 136905775554777) (lf 133057014022256))) (node (node (lf 40133852274697) (lf 133053122240658) (lf 1117012018828214424) (lf 3211569)) (node (lf 10403094675) (lf 33539064504349) (lf 62129454243913) (lf 3277173)) (node (lf 103914386186389) (lf 129206509478091) (lf 64329148555315) (lf 131953610063926)) (node (lf 1368201) (lf 132506252353741) (lf 14020102025498824769596) (lf 1368201))) (node (node (lf 9597722763) (lf 100617327796375) (lf 139103053717661) (lf 3375425)) (node (lf 116558702772373) (lf 35738222010401) (lf 1630362445917470762) (lf 3441023)) (node (lf 1318945) (lf 14832771277) (lf 68727597867123) (lf 128655746220096)) (node (lf 15771984011) (lf 1522279351851835410) (lf 8658067553) (lf 15771984011))) (node (node (lf 1140973579) (lf 66524816023577) (lf 123710025179345) (lf 3342675)) (node (lf 100065759912082) (lf 1745097) (lf 68727060930605) (lf 136349106503696)) (node (lf 87046201075363972785569808) (lf 114912858267791) (lf 16712130791) (lf 2031736)) (node (lf 1450033) (lf 16443449557) (lf 3449251) (lf 1450033)))) (node (node (node (lf 79187223900077411688054791) (lf 32439284424723) (lf 66526963769429) (lf 3178789)) (node (lf 7674638256168252850312) (lf 103916399648923) (lf 1892455) (lf 3391851)) (node (lf 3959644171) (lf 14027399367) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 1499303) (lf 62127843418129) (lf 136905641107641) (lf 138554706460786))) (node (node (lf 110511187435657) (lf 4094107701) (lf 68725987057741) (lf 3326259)) (node (lf 12013723795) (lf 68723839311925) (lf 136905372803303) (lf 3375481)) (node (lf 6936696433977169445004) (lf 128656552321162) (lf 1666395090623021106) (lf 113262180548666)) (node (lf 1908913) (lf 123709085524113) (lf 139104664395965) (lf 1908913))) (node (node (lf 10403045515) (lf 1107986675685277846) (lf 15101321423) (lf 3522881)) (node (lf 3691192343) (lf 11806492703664571351072) (lf 130307900137643) (lf 83572547584016)) (node (lf 6509830173) (lf 15906480269) (lf 68727597867061) (lf 138551351017536)) (node (lf 4094009387) (lf 1744981) (lf 8658034753) (lf 4094009387))) (node (node (lf 5301723143) (lf 136902151184567) (lf 123709890961569) (lf 3490135)) (node (lf 84628054144109948558278664) (lf 5302198343) (lf 13429788193594314162220) (lf 102264782405656)) (node (lf 106113677893777) (lf 122609439662223) (lf 16577781943) (lf 131956428636256)) (node (lf 62126769446929) (lf 16443416725) (lf 3383707) (lf 62126769446929))))) (node (node (node (node (lf 1138823) (lf 12953460881) (lf 188022394601494) (lf 3490073)) (node (lf 13892722831) (lf 16711688377) (lf 1013431976714698912) (lf 3375457)) (node (lf 119309428007061) (lf 113812943986823) (lf 131957302051020) (lf 126454038577176)) (node (lf 123708011454617) (lf 999912930287337614) (lf 70926620893241) (lf 133056342933606))) (node (node (lf 11208351879) (lf 11289920815357093109778) (lf 136903762026649) (lf 3326245)) (node (lf 5570207763) (lf 103366643761306) (lf 1108013067185963206) (lf 3285391)) (node (lf 102265051635858) (lf 15638077641) (lf 132506789224625) (lf 102266795671606)) (node (lf 15503515783) (lf 123709085573325) (lf 1121530463204868280) (lf 15503515783))) (node (node (lf 1812045835) (lf 31339772796951) (lf 12839492374438441812044) (lf 3522871)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 15638257865) (lf 3219847)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 135805995344051) (lf 131953878499386)) (node (lf 1400875) (lf 8855446076609906966672) (lf 139104060407996) (lf 1400875))) (node (node (lf 13624500363) (lf 66524279136309) (lf 12987084341976316444752) (lf 3293509)) (node (lf 3691175943) (lf 106115557105825) (lf 129207784521898) (lf 113259361976336)) (node (lf 6509830161) (lf 43435743043599) (lf 136905641320661) (lf 136353267253326)) (node (lf 11879669903) (lf 7852466261) (lf 3187075) (lf 11879669903)))) (node (node (node (lf 1105927) (lf 16174817457) (lf 6510288981) (lf 3359007)) (node (lf 1187857) (lf 33539064487979) (lf 63229100089443) (lf 3539297)) (node (lf 7969822190145161576584) (lf 126457663250566) (lf 62129722695729) (lf 138548666662936)) (node (lf 1008911880453062800) (lf 44535523155985) (lf 13872528070710125068344) (lf 133056611369066))) (node (node (lf 13356032135) (lf 133603213598867) (lf 136903761928345) (lf 3162411)) (node (lf 5570256915) (lf 35738222026797) (lf 1108012517094375590) (lf 3391859)) (node (lf 33537051025421) (lf 58829174317131) (lf 132506722107568) (lf 123157516910646)) (node (lf 127005875298439) (lf 132506252353743) (lf 68727329235005) (lf 127005875298439))) (node (node (lf 2885902347) (lf 1396146124410372118) (lf 139103322218701) (lf 3506491)) (node (lf 117108525703317) (lf 138551351550108) (lf 16712016073) (lf 3359103)) (node (lf 157232310468622) (lf 14832738507) (lf 1099011914909499570) (lf 1572928)) (node (lf 1342130966025822218) (lf 7718215763) (lf 2015454) (lf 1342130966025822218))) (node (node (lf 112159850864778) (lf 35737953542169) (lf 123710025212121) (lf 3457359)) (node (lf 100615582834835) (lf 106115221553312) (lf 68726792478797) (lf 128652524994576)) (node (lf 35736342700049) (lf 1504245711217672206) (lf 138554908754132) (lf 1917034)) (node (lf 11812552846) (lf 16443416787) (lf 3293443) (lf 11812552846)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 6510288921) (lf 3490079)) (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 15705358563) (lf 3457383)) (node (lf 1946378251) (lf 5973352521) (lf 62129454063665) (lf 113260167282716)) (node (lf 56628540137479) (lf 62127843434513) (lf 136905775456473) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 133053390676114) (lf 1810525) (lf 3162419)) (node (lf 12013707411) (lf 68723570860085) (lf 66527500755017) (lf 3309941)) (node (lf 121506572181645) (lf 129206375243915) (lf 64329148424243) (lf 136351656640566)) (node (lf 1908903) (lf 123709085556881) (lf 14020102025498287898684) (lf 1908903))) (node (node (lf 10403029131) (lf 135801968418983) (lf 139103053652125) (lf 3408193)) (node (lf 1237015) (lf 35738221944865) (lf 1630362445917274154) (lf 3473791)) (node (lf 2214830105) (lf 15906513101) (lf 66528306159701) (lf 131954281152576)) (node (lf 129205167022219) (lf 16242082003) (lf 8658067521) (lf 129205167022219))) (node (node (lf 1140973575) (lf 11511308765289750364184) (lf 123710025179297) (lf 3359063)) (node (lf 100065759912070) (lf 1745101) (lf 62129722466349) (lf 138548129792016)) (node (lf 88521223381137) (lf 122609573945487) (lf 16712130743) (lf 2064508)) (node (lf 35737416605713) (lf 14564368533) (lf 3482023) (lf 35737416605713)))) (node (node (node (lf 9597689991) (lf 63225878470707) (lf 66526426865689) (lf 3195173)) (node (lf 7674638256168252833928) (lf 103916399583387) (lf 1612345848116297798) (lf 3457387)) (node (lf 10404224881745549475850) (lf 14564270279) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 1368199) (lf 62128917192777) (lf 1121531563521933528) (lf 138555109113976))) (node (node (lf 13490069641) (lf 7852204085) (lf 53332555702301) (lf 3359031)) (node (lf 14161207443) (lf 68723839311917) (lf 132506789404873) (lf 3424633)) (node (lf 8117288054694580748428) (lf 1679437) (lf 135806129692899) (lf 1523770)) (node (lf 1515657) (lf 132505178546321) (lf 139104127525053) (lf 1515657))) (node (node (lf 11476787339) (lf 1107986675685179542) (lf 15034212558) (lf 3547567)) (node (lf 204823) (lf 11806492703664571285536) (lf 129207851638955) (lf 85771570872336)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 13724918087124272185396) (lf 1687630)) (node (lf 7315234859) (lf 5973385299) (lf 8657969249) (lf 7315234859))) (node (node (lf 9961593089371192508422) (lf 12416639129) (lf 123709890896033) (lf 3539287)) (node (lf 84628054252200188107210772) (lf 6912860231) (lf 139104396091627) (lf 105563317338136)) (node (lf 123705863938193) (lf 999913480378728646) (lf 1117028513516142774) (lf 133055940280416)) (node (lf 1369155862660481040) (lf 9003002018649834406036) (lf 3424519) (lf 1369155862660481040))))) (node (node (node (node (lf 1204359) (lf 16174817457) (lf 188022394503190) (lf 3522841)) (node (lf 13892706443) (lf 136902151184537) (lf 1013431976446263456) (lf 3440993)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 138554371817676) (lf 128653061865496)) (node (lf 123708011454609) (lf 1712209) (lf 66527500640313) (lf 136354877866086))) (node (node (lf 13355835527) (lf 102816619585683) (lf 136904298930377) (lf 3162407)) (node (lf 1812127763) (lf 102816283967642) (lf 1108013067185963174) (lf 3375473)) (node (lf 102265051635850) (lf 14027399305) (lf 132506990739664) (lf 105565330604086)) (node (lf 12282290311) (lf 132505178595533) (lf 2072701) (lf 12282290311))) (node (node (lf 1812062219) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3211577)) (node (lf 15944596496403) (lf 139101174472861) (lf 136905372803273) (lf 3375485)) (node (lf 1812127759) (lf 7315529805) (lf 1108019665061036242) (lf 136351925076026)) (node (lf 58827831877675) (lf 8855446076609906933904) (lf 1139544861982818492) (lf 58827831877675))) (node (node (lf 15944059559947) (lf 35737953558553) (lf 12987084341976316444704) (lf 3342661)) (node (lf 188423) (lf 106115490054320) (lf 1941613) (lf 1179664)) (node (lf 6510092321) (lf 1504246261309063238) (lf 139104664576213) (lf 138552290541646)) (node (lf 11476983951) (lf 7852499029) (lf 3195139) (lf 11476983951)))) (node (node (node (lf 1006706695) (lf 16174686353) (lf 8120901717) (lf 3408159)) (node (lf 44531361882121) (lf 33539064487963) (lf 194621209362531) (lf 3309923)) (node (lf 7969822190145161560200) (lf 5436416071) (lf 62129722499121) (lf 100066027552796)) (node (lf 1008911880453030032) (lf 53331750412361) (lf 13872528070709319761976) (lf 136355146301546))) (node (node (lf 7305658333200028598407) (lf 102266796662930) (lf 1117015867454554312) (lf 3244331)) (node (lf 5570453523) (lf 35738222026781) (lf 1908841) (lf 3424627)) (node (lf 51131384602653) (lf 58829174300683) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 1450151) (lf 123709085573265) (lf 14020102025498824900700) (lf 1450151))) (node (node (lf 5033385995) (lf 101717107957911) (lf 123709890863261) (lf 3522875)) (node (lf 116558434312338) (lf 1581121) (lf 1925227) (lf 3383707)) (node (lf 157232310435854) (lf 15906480331) (lf 1108019114164240562) (lf 123158187999296)) (node (lf 12550758539) (lf 5704933395) (lf 8658067577) (lf 12550758539))) (node (node (lf 112160656171146) (lf 66524816023605) (lf 123710025212113) (lf 3490127)) (node (lf 100615582834823) (lf 178126521466952) (lf 68726792478765) (lf 131951059927056)) (node (lf 53330676293657) (lf 114912858300615) (lf 138555110105300) (lf 1966192)) (node (lf 11812520078) (lf 14295916693) (lf 3326211) (lf 11812520078)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 8120901705) (lf 3522847)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 16242229475) (lf 3178857)) (node (lf 3959660571) (lf 7047094345) (lf 13577380161132188991568) (lf 1277980)) (node (lf 161631833481222) (lf 62128917192781) (lf 136905641238745) (lf 138554572243056))) (node (node (lf 10268778631) (lf 3825639475) (lf 68725987057749) (lf 3277107)) (node (lf 14161191059) (lf 68723570860077) (lf 66528037642313) (lf 3342709)) (node (lf 121508719730837) (lf 129206509461643) (lf 1666395641519816786) (lf 138550679928886)) (node (lf 1515697) (lf 132505178579089) (lf 139104664527069) (lf 1515697))) (node (node (lf 11476770955) (lf 828762948696850582) (lf 1008927826794610844) (lf 3440961)) (node (lf 1677910035) (lf 11806208974138999439392) (lf 1630361895557480490) (lf 3506559)) (node (lf 2214830097) (lf 14027432077) (lf 68727329415221) (lf 133053792796736)) (node (lf 128655344099466) (lf 14228807826) (lf 8658034801) (lf 128655344099466))) (node (node (lf 5301739535) (lf 11511308769138242387992) (lf 123710025113761) (lf 3424599)) (node (lf 100065692762246) (lf 14228750536) (lf 13429734148749316948012) (lf 85772107743256)) (node (lf 106113677893785) (lf 113813078204559) (lf 16577880295) (lf 126458870415456)) (node (lf 62126769446957) (lf 16443482325) (lf 3514795) (lf 62126769446957)))) (node (node (node (lf 10134560903) (lf 63225610002451) (lf 66526963769417) (lf 3227941)) (node (lf 1204243) (lf 102816351084699) (lf 1612345848116297766) (lf 3244397)) (node (lf 102814874558611) (lf 15638012103) (lf 132507057856721) (lf 131951865233436)) (node (lf 1892519) (lf 53331750363153) (lf 1121531563521933496) (lf 1892519))) (node (node (lf 13490135177) (lf 4094074901) (lf 68725987057693) (lf 3408183)) (node (lf 12013756563) (lf 68723839311901) (lf 16175145191) (lf 3449251)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 135806129692883) (lf 123157785346106)) (node (lf 1908921) (lf 132506252353681) (lf 139104597410012) (lf 1908921))) (node (node (lf 13624270987) (lf 1107986125593821334) (lf 1843297) (lf 3178821)) (node (lf 3691192343) (lf 11806492703664302850080) (lf 129758144512202) (lf 100065222246416)) (node (lf 4362346521) (lf 1695823) (lf 13724936101522781667380) (lf 123159127523406)) (node (lf 4094042157) (lf 6241820755) (lf 8657969217) (lf 4094042157))) (node (node (lf 9731956875) (lf 16711622839) (lf 123709622460577) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 5302181895) (lf 132507057873101) (lf 113259898847256)) (node (lf 123708011454621) (lf 936862535504150670) (lf 2039929) (lf 136354475212896)) (node (lf 1581233) (lf 5973368903) (lf 3244303) (lf 1581233))))) (node (node (node (node (lf 1204363) (lf 16174686353) (lf 188021991850006) (lf 3244315)) (node (lf 13892706439) (lf 16711622809) (lf 1013430876934635680) (lf 3490145)) (node (lf 7969714099905612644488) (lf 113263121064070) (lf 138554573168844) (lf 131951596797976)) (node (lf 864779649611399312) (lf 53331750412365) (lf 13872528070710125199448) (lf 138553901154406))) (node (node (lf 11208417415) (lf 133603213631667) (lf 123709622395033) (lf 3211559)) (node (lf 3422740499) (lf 1548349) (lf 1044962122311188646) (lf 3457393)) (node (lf 102264984453258) (lf 15638143177) (lf 132506990739632) (lf 113261912113206)) (node (lf 15503646887) (lf 123709085573321) (lf 68727329366109) (lf 15503646887))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 139103322218709) (lf 3359035)) (node (lf 46731190542357) (lf 138551351550138) (lf 16712081641) (lf 3391869)) (node (lf 1288047087359016974) (lf 7315628109) (lf 1108019665061036210) (lf 138550948364346)) (node (lf 58827831861259) (lf 8855446076609772716176) (lf 3129472) (lf 58827831861259))) (node (node (lf 24740957921293) (lf 66524816023607) (lf 12987084341976316379168) (lf 3342667)) (node (lf 450583) (lf 106115490054304) (lf 68727060930667) (lf 123154966773776)) (node (lf 18143888220177) (lf 1504246261309063182) (lf 139104933028053) (lf 1835104)) (node (lf 96768433111182) (lf 14564368595) (lf 3227907) (lf 96768433111182)))) (node (node (node (lf 1543626759) (lf 132504104607889) (lf 6510288969) (lf 3440927)) (node (lf 82209907429036952849072140) (lf 1414163272303001642) (lf 194621209395299) (lf 3342691)) (node (lf 1269787) (lf 5973286983) (lf 70926084153425) (lf 102265050841116)) (node (lf 19596214316) (lf 62128917192783) (lf 136905775554793) (lf 138554169589866))) (node (node (lf 13745036271623) (lf 133053390700723) (lf 1008925627771322520) (lf 3309867)) (node (lf 10134659219) (lf 68723839311931) (lf 66528037642343) (lf 3178869)) (node (lf 85837127537679366701088780) (lf 1486246156249423882) (lf 1990771) (lf 128655075131446)) (node (lf 1515687) (lf 132505178595473) (lf 14020102025498824900668) (lf 1515687))) (node (node (lf 5033517067) (lf 135802102669491) (lf 139103322218653) (lf 3350935)) (node (lf 116558702747794) (lf 35738222010417) (lf 1630362445917470794) (lf 3408255)) (node (lf 157231907782670) (lf 13758980237) (lf 2007157) (lf 126456722931776)) (node (lf 15772115115) (lf 7718199315) (lf 8658067569) (lf 15772115115))) (node (node (lf 1171471) (lf 66524279119897) (lf 123710025212065) (lf 3260753)) (node (lf 83573018345606) (lf 1679561) (lf 68727060930637) (lf 133050571571216)) (node (lf 53330676293649) (lf 114912858300559) (lf 16712130803) (lf 1982578)) (node (lf 11409866894) (lf 14832836821) (lf 3350935) (lf 11409866894)))) (node (node (node (lf 4765048839) (lf 63225878454323) (lf 8120901657) (lf 3326241)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 16242262243) (lf 3342697)) (node (lf 3959644179) (lf 7047159881) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 161635054706694) (lf 53331750395921) (lf 136905641238713) (lf 136355683172466))) (node (node (lf 10268844169) (lf 4094074931) (lf 53332555767837) (lf 3309875)) (node (lf 10403111059) (lf 68723570860061) (lf 1621361844068098120) (lf 3252619)) (node (lf 121508719730829) (lf 113263389532298) (lf 1666395641519816754) (lf 105565599039546)) (node (lf 1450121) (lf 132506252353737) (lf 139104664527037) (lf 1450121))) (node (node (lf 13624254603) (lf 1107986675685277862) (lf 1135028616360984732) (lf 3506497)) (node (lf 1677910023) (lf 11806492703664571351088) (lf 130307900334251) (lf 3539327)) (node (lf 4362346525) (lf 15906611405) (lf 68727597867093) (lf 136352327729216)) (node (lf 3288703019) (lf 16242073746) (lf 8658034785) (lf 3288703019))) (node (node (lf 5301723147) (lf 12953526455) (lf 123709890961617) (lf 3473751)) (node (lf 1253401) (lf 1630279) (lf 13429788191944845393964) (lf 100065759117336)) (node (lf 123705863938201) (lf 122609439694991) (lf 16577880247) (lf 128657893703776)) (node (lf 62125695672337) (lf 14832803989) (lf 3547567) (lf 62125695672337)))) (node (node (node (lf 11208302727) (lf 63225878437907) (lf 136904298930389) (lf 3260709)) (node (lf 1812111379) (lf 103366643826858) (lf 1612345848116068390) (lf 3309933)) (node (lf 102814874558603) (lf 13490512009) (lf 132507057856689) (lf 136349911810076)) (node (lf 12282290311) (lf 62128917192721) (lf 1121531563521802424) (lf 12282290311))) (node (node (lf 900803498022609030) (lf 1499191) (lf 68725718556701) (lf 3424567)) (node (lf 14161240211) (lf 106115557187741) (lf 136904835915977) (lf 3539321)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 135806129692851) (lf 126456320278586)) (node (lf 1908873) (lf 8265082710607389065360) (lf 139104597409980) (lf 1908873))) (node (node (lf 11476885643) (lf 1515577) (lf 53332555800657) (lf 3227973)) (node (lf 3691175955) (lf 106115557171377) (lf 129758144512170) (lf 102264245534736)) (node (lf 6509830169) (lf 44535523139599) (lf 13724936103172250435636) (lf 126457662455886)) (node (lf 7315267629) (lf 7852433491) (lf 8657838145) (lf 7315267629))) (node (node (lf 9731956871) (lf 136901614297241) (lf 1013431976714764496) (lf 3342685)) (node (lf 119307280507029) (lf 6912794631) (lf 139104127639757) (lf 1245208)) (node (lf 106113677861009) (lf 999913480378728590) (lf 66528306077753) (lf 138553498501216)) (node (lf 1450129) (lf 5973270551) (lf 3457297) (lf 1450129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd23cec38f06c9 0xc641bf479f8642 0x1b3430547a18706 0x1df23d1c6510c17) (w 0x19423d2c775095e 0x17dc32c47a78d9a 0x1ea608782a08cb3 0x19543d5c6bd0d75)) (q (w 0x1ebe24884a28f5b 0x1a1635d86bd0d09 0x161a35dc58b08d2 0x182c34147b1895e) (w 0x17e436585c68f67 0x1ed636686ca8bf3 0x1ee62e387b78d06 0x1b3432347bb88d2))) (q (q (w 0x1e041cf86e88c8f 0x198c34086208f7b 0x1a4a3dfc2ed031e 0x1f0625086938be6) (w 0x1f0e12e81af04b1 0x171c3dac7b50d71 0x1a923e3c7b10f8b 0x171c28d86cb0d9a)) (q (w 0x1f2e2fb86148f93 0x13dc30e86b70d39 0x73c0f744f7831e 0x3b40d2825a8f9b) (w 0x1f46113829e8f9f 0x1b5a3e9c6d50b8d 0x18543eac5c70bee 0x1f5e156871c8c2b)))) (q (q (q (w 0x1c523ecc2f70701 0x9623edc2d9055a 0x58437347dd81a6 0x10443dd47df82ca) (w 0x11a42c2851a8fc3 0x194434186a505ba 0x1f9611580088fc7 0x18ca3f3c3ad0701)) (q (w 0x17427046338d82 0xa9c3d447e983d6 0x57c06c814c8f53 0x5d40bb874c8fd7) (w 0x1fbe27d85248fdb 0x5323f8c4fb09b9 0xa823f9c2db0f46 0x9ec08247f58586))) (q (q (w 0x1a1e34486868fef 0x1aa433547f98cae 0x171c1b486d30ff7 0x1ffe10582ea8ffb) (w 0x1c02400c3b70909 0x19b2401c6fb0bbe 0x17c431f466d8d12 0x51c3d984668be3)) (q (w 0x47408f80088c7f 0x192636486488f67 0x174c3bf48058c1a 0x20262ef874a900f) (w 0x1ecc39d480b8ece 0x203e1d382f4901b 0x1204242844b088e 0x1b4636885c69023))))) (q (q (q (q (w 0xbd422583a30905 0x116440884270842 0x1f563ea86429023 0x204e225844705e9) (w 0x48a40ac8110eb5 0xbd2091c125000e 0x1b3431d41258746 0x190240bc6510c77)) (q (w 0x184c12488198bea 0x19d635e86749037 0x207e202881d8c1e 0x183a339c6cd0ce5) (w 0x19cc34148218be2 0x209636486c69047 0x186a2fac5f50c25 0x184e0c786450d86))) (q (q (w 0x187c11185e90c69 0x191632e82ec8bd3 0x17be0c785ef0c45 0x7ba311c5770b95) (w 0x6cc2d0482780b2 0x20ae16082a09053 0x20b6150805f053d 0x7a2417c7f905b5)) (q (w 0x73c2704831839e 0x20d610282e49067 0xa4431ec6490c79 0x15842a348378496) (w 0x20ee24884de9073 0x19a241ec4590b95 0x15842cd46698d9a 0x17743ab46cd8ade)))) (q (q (q (w 0x17343be483f8baa 0x176c3be48418ba2 0x175c3ab48438baa 0x17643be48458e9a) (w 0x12a2422c8450bbe 0x19da423c19d097a 0x6e42d048498d26 0x1c2c2e787069097)) (q (w 0xfdc09a80ce909b 0xdec1a582f4826b 0x207c0a6484f8906 0x213e1d1884e90a3) (w 0x12a209ac0af0269 0x69c0f74853834e 0xabc156872090ab 0xb6c3d386ca90af))) (q (q (w 0x1e9e15e86cb8b8e 0x216639f82ad0e31 0x127a42dc1cd03dd 0x184c139485d895e) (w 0x73441382a284e7 0x217e2458776904f 0x7b2430c1cd03d5 0x21960cc886383fa)) (q (w 0x53236ac6890da9 0x175c3c948678c2a 0x962421c8430ef2 0x14aa434c0eb044a) (w 0x1a9a435c321064e 0xd4c28345f38be6 0xbc417983c690db 0x1ab635e86ac90df)))))) (q (q (q (q (q (w 0xe041c183490671 0x149c1a9850490e3 0x21d60de88738a56 0x178243bc3850701) (w 0x430c88798d82 0x1b24355487b831e 0x21f609881048d57 0x1d421f9c3f3019d)) (q (w 0x243fc78d04ce 0xc222f0c5e30bc2 0xa41c045e38632 0xa3c31e824a9103) (w 0x178c1bf463d8436 0x7540f745e38706 0x99413387089107 0x82c16482e4910b))) (q (q (w 0x22261d482f4910f 0x16c22fbc5f70c99 0x184271464d8aa2 0x174271488b80be) (w 0x99c16e488d80b6 0x224627d84de911f 0x1702449c1cf03d5 0x146a44ac54f054e)) (q (w 0x13ec2de4897873e 0x15c42b784949133 0x15dc2bc84949137 0x227e1f88568913b) (w 0x7aa34dc6a90d35 0x86c14848a1835a 0x1a6636486989147 0x140a452c27705c9)))) (q (q (q (w 0x17dc14748a78a42 0x22ae256849a9153 0x1702456c3ab08fd 0x7c428c48af8582) (w 0xc7c18e81c09163 0x22ce27385b2863f 0x146245ac2690ead 0x1af434848b789ce)) (q (w 0x22e615b87108d23 0x14a245dc3ef05e9 0xbd245ec5250372 0xeac29448bf87e2) (w 0x230e21282f49183 0x162a462c56b0b35 0x122c3a848c7882e 0x6f42cf48c98e9e))) (q (q (w 0xe9c09248cb8b36 0x233e1d5837a919b 0xbb400088790cb9 0x314018802f0cbb) (w 0x59c07d80fd018e 0x84c10c887a8063 0xb0415f8456818b 0xba40da82e68433)) (q (w 0x23461db82f490f3 0x10c424283510901 0xa92469c2ef05e6 0xc8424048d5844e) (w 0xfc42de48d78906 0xc7e18f830891b3 0x1d6201dc03b05e9 0x119246dc5d10bbe))))) (q (q (q (q (w 0xe7c234482f905e 0x89c2bb825c91bb 0x23861fa854491bf 0x5222f4c5e9031d) (w 0x89c2a648e381b6 0x171c3da858a91cb 0x1192474c55111cf 0xc6425448eb8f72)) (q (w 0x201414948ed8646 0x23c608a88e311df 0x23ce12388210299 0x23d6256854f0b0d) (w 0x133a47bc20b0a4d 0x116446748f989ce 0x23ee25c852a919f 0x208e202882308d1))) (q (q (w 0x171a47ec17505cd 0x23fe35486d38da6 0xbd2480c5710b39 0x14aa481c4270842) (w 0x16340f88905895a 0x230a483c27105ba 0xec446848c3883e 0x242608a814891a3)) (q (w 0x238c06d8413103d 0x1b640aa86f49217 0x228645081ee921b 0x243e19884ff09b9) (w 0x1452488c2270a8d 0x12aa258c4b10736 0x91a489c4a30366 0x206433c47d58faa)))) (q (q (q (w 0x245647f866a9033 0x18540a4436b86d6 0x5244108246922f 0x246603a88669043) (w 0x53248dc5c91195 0x52248ec403103a 0x12f4252481f903e 0xe34234491f8342)) (q (w 0x248e10482ea9243 0x171a485c15f1215 0x1b1c36489258d9e 0x219a494c5af124f) (w 0x1b5433c492b80de 0xbec36ac4050b8e 0x24be49385ac925b 0x67c498c27b04b5))) (q (q (w 0xafc47e493381da 0x1b2436749358502 0x199417646c78d8e 0x1b3e16288fc8ccb) (w 0x204249bc0e70da9 0x15bc2e548118306 0x24ee28e859a9273 0x1454353c8ff0d4d)) (q (w 0x3740b6882291ff 0x19e63448678927b 0x1b1e2e386c70b65 0x70249fc1810909) (w 0x17dc36b403f807e 0x250e2e382951283 0x23aa321c65b0c85 0x941bd494582da))))))) (q (q (q (q (q (q (w 0x1ee4231494786fe 0x1ee60de82ea88c7 0xc224a4c20b0a56 0x96a4a3c37b128e) (w 0x5224a5c02b0052 0xd4c23f494d81ce 0x12bc24d494f86ae 0x254e0da825a92a3)) (q (w 0x9624aac6750805 0x6bc2d049578176 0x256e26084a512b3 0x257619b8003060d) (w 0x91a32fc65f05d9 0xac183495f81ce 0x258e2518961894a 0x100a182c3050955))) (q (q (w 0x15842de496581ce 0x212e42582ea92cf 0xbd44668331128d 0x198e33182ec92d3) (w 0x1ed62e387b50b19 0x161a4b5c56d0a89 0x12dc24d46858d0a 0x25be263852492db)) (q (w 0x52a4b8c47305cd 0x19ae33586a90c22 0x167a4b9c07506d2 0x25042e349758846) (w 0x137403183369283 0x2504148497789be 0x159422385bc9283 0x171c3db846692f3)))) (q (q (q (w 0x25ee15382e48f6f 0x25f624183ef0909 0x16f24bfc2bf0541 0x234445e49819026) (w 0x1e7617d879c9307 0x172a456c4591159 0x12e429249858aea 0x262603a814a930f)) (q (w 0x262e12c802704ad 0x214a4c6c0b3019d 0x15dc47248538af2 0x1ec62ea87b091cb) (w 0x23724c7c56f1051 0x15c44ad49918bb6 0x20be2ef882e92b7 0x1e9a427c2ef109d))) (q (q (w 0x104c49e47a78ba6 0x1f8e2ec87e2927b 0x22f5c5eb0001 0x179400045ed8bda) (w 0x62f380008bcb 0x63a00cc5fb0031 0x186c0c745e78c32 0x186630e818e8bf7)) (q (w 0x63a30dc61f031d 0x1984176418f8c42 0x171e36b85c685db 0x1802304c6c90c11) (w 0x1af400c46018d7a 0x17fe35485fe8033 0x1812301c6890c05 0x1b0431246058cb6))))) (q (q (q (q (w 0x187e360862a8c3b 0x17ea2f2c6c30bc9 0x1adc00045fb8d86 0x186635b86188003) (w 0x19ba310c6b70cbd 0x1a8c30d46258d46 0xbb635182ec8c37 0x198a2f5c6810bd5)) (q (w 0x193c30b462b8d02 0x18e632786388c2f 0x229a2f6c64f0bd9 0x54c478464f86a6) (w 0x197e424849a8cb7 0x198620a840d0c55 0x145c2d782cf0b11 0x17e42f988250d72))) (q (q (w 0xb62331c6d3124a 0xd5c294466f855a 0xf5406085468d03 0xc4e18987be8d13) (w 0x1efa351c5011179 0x48415046a98966 0x1af62fc86508d6f 0x18da360c6a70a31)) (q (w 0xfa447046c38bd6 0x151c1f5854c8d93 0xdec02e83388daf 0x141429248498702) (w 0x39407085ec8a0b 0xaec2f748a7829a 0x23c617b891291c3 0x24624c9c17b090d)))) (q (q (q (w 0x6ac12d499581b6 0xecc0bd8482932f 0x1af416e4999889a 0x267632882da9337) (w 0xd9a4cfc5ed0ce1 0x239a335c0750cd6 0x1bc0a549a184d2 0x26960e287be9347)) (q (w 0x2552428c0db10a1 0x170a4aac60f082e 0x97c4bd49a78582 0x26a627386c092f7) (w 0x14044d5c4bd0a49 0x26be30a88e2935b 0xb624d8c5710b95 0xc241c049b38d7a))) (q (q (w 0x26d619c805d0006 0x141c4bb49b7928e 0x22c627288b09373 0x25524ddc2c30b81) (w 0x8c004495581b6 0x1f7610887dc937b 0x100a4dfc6790805 0x56c48e49c181b6)) (q (w 0x25da48ec41701b6 0x15e42e549c389f6 0x271e03a814c938b 0x1f66202806f0fb1) (w 0x1efa4e4c6151311 0x1ff24e5c4f109de 0x140c2de47fd85f6 0x258a4e7c567139b)))))) (q (q (q (q (q (w 0x153c2cf49d18972 0x1b2a4e9c5b104be 0x84415049d5855e 0x2c406649d7821e) (w 0x16f24ecc143027e 0xd2c26e49db8ad2 0xe3c23149dd92ee 0x278627d88bc93bf)) (q (w 0x1146228845305e9 0x10b2229c1a11261 0xfbc46c493185e6 0xb624f1c9db11b3) (w 0x139c2d649e582da 0x13d634e84f493cf 0x1a7618e83190a49 0x27a629483230a4d))) (q (q (w 0x25ae2ba849112d5 0x15724f5c49109b9 0x27b62c3858d0476 0xd924f7c1a104b5) (w 0xba24f8c343067e 0x19f422249f382f2 0x83c17549f58c42 0xd94024832e93ef)) (q (w 0xcfc267432f86d2 0x16d429249f9868e 0x279e2a889e693f7 0x27f6255831d0949) (w 0x1fba4ffc2310549 0xa8a500c321064e 0x23442414a03823e 0x281e17d8400940b)))) (q (q (q (w 0x1eba2c0c5810b61 0x155c4e547af8aea 0x4d40864a098ab2 0x145209ac2e70216) (w 0xe261c48a0b89de 0x12ee17784bb0a09 0x95a282c50113b5 0x33a506c577044e)) (q (w 0x2be085810d015e 0x2256473889505b1 0x18b630c862d0395 0x972507c5010b79) (w 0x384203425d8466 0x13f426e4a11879e 0x285625f84a29427 0x285e251831b12c5))) (q (q (w 0x108e215842305e9 0x231250cc28505d5 0xd443cf4a1b87ea 0x1314462479f87de) (w 0x13f42924a1d85e2 0x28860da85a0943f 0xa1c2d04a238a4e 0x289e15782d8944b)) (q (w 0x285a514c2af05b5 0x8c250bc5710972 0x28ae14f82a3017a 0x28b617883231189) (w 0x1dc03c85ed0ccd 0xbec5088369065e 0x179c30f81c8945f 0x1b4435685349463))))) (q (q (q (q (w 0xbec24588aa8a6b 0x13ec2638a229467 0x28d646887ee9447 0x16fa50fc8d1143d) (w 0x3640a44a3789ca 0x265e07689969473 0x14aa51dc2270541 0x14044b34a3d836a)) (q (w 0x15844654a3f85ea 0x1a2634485449483 0xbd2521ca3d0b41 0x17ec3184a4589fa) (w 0x159c17a41fb83f6 0x273e4e782f48c63 0x291e17a84ff13b5 0x284a524c05b06fd))) (q (q (w 0xbc422a4a138662 0x248e0bf89229497 0xa7a526c1f50bdd 0x39c0a64a4f8582) (w 0x248e140892294a3 0x156a173c17905cd 0x22ea529c62b0d66 0x3a40cb48bb8696)) (q (w 0x2222074c247048a 0x236417a4889874a 0x24c246cc4fb1402 0x12f447b493185de) (w 0x295e11582a494ab 0x1352359c62b0d65 0x6ac1824a59838e 0x296e0d684a8860b)))) (q (q (q (w 0x1412342c68508d1 0x1304512450585e6 0xc0450a4a5d8ae2 0x297e1a982f4942b) (w 0x140a351c6a305e9 0x144c16e4a6185e6 0x1eac32884690b1a 0x1f4c36885f90d0e)) (q (w 0x298e2fa8a508a27 0x532532c7e50541 0x204c5234a6781b6 0x29a618d8848948f) (w 0xbbc18d8a011091 0x29ae14185a09403 0x121424184251025 0x29be27f85bc94db))) (q (q (w 0x168a538c0d911e5 0x12f424a4a73836a 0x17dc1494a7591ee 0xbd41ab852494ef) (w 0x14942ca85bc94f3 0xe8c4614a7b8a02 0x159c4688a3c94fb 0x15aa53fc59b0b42)) (q (w 0x2a0e2ce8a8187e2 0x1342542c5730b95 0xd3c0354a878386 0x2a262b985a0869f) (w 0xa8a489c4911225 0x10f44174a8b839a 0x9c43994a8d857a 0x2a460e782a4951f)))))))) (q (q (q (q (q (q (q (w 0x7aa549c49109c5 0x12d44e54a958386 0x45c08c85ec952f 0x9b415c82d89533) (w 0xb6411d85b09537 0x112417a4a9d8572 0xd1427c4a9f889a 0xaa413582d89543)) (q (w 0x17e4156899c9547 0x2a9610281e8933b 0x2a9e1f883e70a89 0x7aa554c07f03d9) (w 0x73c1514aab840e 0x2abe2488aa6955b 0xf52558c65b0e19 0x15d45574ab387ce))) (q (q (w 0x107c50f88c2955f 0x2ad610381ec943f 0x15ea55bc19d0949 0xcda55cc4930a96) (w 0x2aee27184df069a 0x120a359c6b313d9 0x8ac15049ed875a 0x2afe04181ec957b)) (q (w 0x2b0609f80b10285 0x7a2561c50713d5 0x2f414f4ac5833a 0x1ac09d4ac78546) (w 0x14f41f585689593 0x166e50d859a8a7b 0xefa50dc56b1195 0x2e40044acb8692)))) (q (q (q (w 0x2b3e116854c959b 0x27fa568c4ed0b5d 0x86c12249ff839a 0x2b562dc856a95a7) (w 0x2b5e01180250955 0xa3a482c3851209 0x233256cc2130566 0x2b762428adb8892)) (q (w 0xc22522c86b1489 0x19c43d4adf8636 0x122c29b406580ca 0x2b8e2b0868895c3) (w 0x1584465856f154e 0xd342714ae58ade 0xe4c4b94ae789be 0x2ba61c9851a92e7))) (q (q (w 0x2bae3a681630dc1 0x2bb639c81150e25 0x2bbe3a181150e39 0x2baa578c43d08c9) (w 0x39c47947df8fbe 0x2bce2e7851495d7 0x137a57ac38f06cd 0x171a57bcae70a0e)) (q (w 0x2be615788a99152 0x7ac0f480591379 0x2bee0e68008937b 0x2b1c4de4afd8546) (w 0xfd42b44aff8546 0x15b2580c5c30b7e 0x12aa581c5470dae 0x27f41834b058af2))))) (q (q (q (q (w 0x2c2617d874e960f 0x2c2e0da81af03d1 0x79a586c3e907a9 0x1d82587c1b5035e) (w 0x7ba588c391073e 0x23442954b13834a 0x2c5e27d8526962b 0x7b258cc4471629)) (q (w 0x10f43b94b1b835e 0x15443774b1d8e2a 0xbec39346ef8de6 0x2c86245872c963f) (w 0x24c04c835500d9 0x42c1f981048127 0x2c8e1ab850287e7 0x138a592c1cf1575))) (q (q (w 0x15d455c4b27839e 0x15d424b84a69573 0xbbc17884569653 0x2cb658e87669657) (w 0xbaa595cb2b11ad 0x2c8c2e04b2f8506 0x10242404b238b7e 0x7a40e788729663)) (q (w 0x2cd6586854a9667 0x79a59bc19b1551 0x2ce60ff819b00fe 0x2cee1d983b905e9) (w 0x2cf6010802703d9 0x96c12b8b3f959a 0x204c22a4b418b92 0x11561fa845106a2)))) (q (q (q (w 0x20a25a1c1b30b39 0x15ae5a1856b07e2 0x77411c83430625 0x145c2d785ad0a2a) (w 0xbbc1e243138b9e 0xe3c23343c38786 0x7b402d81d4878b 0x6d40d78b0b1053)) (q (w 0x2d1e2578516968b 0x12ea5a4c2c105c9 0x170a5a5c2f111a2 0x251222ac5bf08aa) (w 0x131c51e49458bbe 0x2d3e1418b48969b 0x2a225a8c8d108fd 0xeec17a4b5384fa))) (q (q (w 0x2d5621181888777 0x23fe2e784e711fd 0x2d5e193831b0f5d 0x2d6625281b903d9) (w 0x2d6e183800507a9 0xdfa5aec4330b85 0x2d7e22c83ad0106 0x21043bf85d70f35)) (q (w 0x236c403874c9083 0x122c3e086d2900f 0x1d1420b86f88f83 0x1ccc20b86f691b7) (w 0x2d8e13c8a8896c3 0x2d9620884170e01 0x2d9438484130ef9 0x7f413b82ea96cb)))))) (q (q (q (q (q (w 0x2da612881ee96cf 0x2dae17882f30781 0x7a25b6c6a50a29 0x2e4119405b80b6) (w 0x17125b7c25b04ae 0x2dc617984470a06 0x7b23f4c1d10fd1 0xd64035405b80b6)) (q (w 0x50c2e1805316e7 0x240c4004b75827a 0xfc45224b7785de 0x29162d088730b3a) (w 0x6e45bcc1b303d9 0xbbc19c87a096f7 0x2dfe263887296fb 0x2d9251cc1531471))) (q (q (w 0x124a5c0c4090b42 0xfd456a4b83833a 0x15e02b834e87eb 0x20e21a7c5711429) (w 0x174c51448398ade 0x22de2e788b6942b 0x22ca326c5cd0c99 0xc8450048b38b9e)) (q (w 0x28a62e68a9a9403 0x27921e2c5db0789 0xbcc42749e58bbe 0x2a360b48a8c909f) (w 0x23a23e3c5d50f8d 0x11644b448e98b9a 0x277e2ed89de92d3 0x2a72489c5751225)))) (q (q (q (w 0x175c3424a9b8ba6 0x198e2e686628d0b 0x3ca483c5d9120d 0x12c2078c0f1000a) (w 0x173c1c440f38bb6 0x12c622c884e8713 0x279a427c5df1279 0x1c4ff493d8baa)) (q (w 0x27562e989d493cf 0x1ea4ffc5d315f1 0x2c5254ec0010bfa 0x12444b04ad5840e) (w 0x16723d7c7af0aea 0x122c24e496196f6 0x2e1641481e895f3 0x7b25c3c89d0b95))) (q (q (w 0x2e2e0378b898322 0x1e1a5c6c349066d 0x8ca5c7c76505f6 0x2e4612d82550aee) (w 0x178a5c9c0050042 0x17c4de4b9580c6 0x1e1c257879a972f 0x2e6e36486889733)) (q (w 0x22025cec6270329 0x15e44f74881810e 0x1e0c257879693df 0x12ae58384aa973f) (w 0x482583c1cf15fd 0xeac0c44ba1816e 0xd640364ba3875e 0x14a41b784dc974b))))) (q (q (q (q (w 0x2ea605b82a0974f 0x149a452c20b1149 0x89c5814bab89ae 0x2ebe0e784de975b) (w 0xb92518c1d91461 0x2ece1418bb183fa 0x17b25dac4af0b11 0x15225dbc1130222)) (q (w 0x9c12c4bb98aee 0x19925ddc227141a 0x29842b44bbd949a 0x167a530cb231602) (w 0x96a5dfc56707de 0x16825e0c0230042 0xdf2191c3230642 0xa418343038606))) (q (q (w 0x2f160dc81e89787 0x2e725e3c1fd03d1 0x69c12b4bc98bf6 0x6842554bcb8af2) (w 0x1734493864c979b 0x249e5d1852a8c9b 0x23025d1c3ab0a55 0x2a0c5b148c18416)) (q (w 0x7f45624b63898e 0x22341b78088979f 0x2a042d04bd189c6 0xa0c2b884c11202) (w 0x12040db81349503 0x2f3a09ac18305d6 0x10542c34bd3839e 0x2f562e689cb152e)))) (q (q (q (w 0xa045ebc18305d5 0xfd423c85a297b3 0x2f76141890097b7 0x2225efc21b048d) (w 0x15c441e4be18122 0x2f960cc825a97c7 0xefa5f3c5c904f6 0xefe293852b0a02)) (q (w 0x52c5f4c1150e29 0x23de2db88f697d7 0x2fb62b785610b39 0x23dc2d1842b077d) (w 0x20d459782c50312 0x168a1dfc4c70416 0xe9429385b70846 0xb140c483bf0a56))) (q (q (w 0x131c1058835165e 0x10ae2458768877f 0x23de26388f71069 0x1bfc3b382fb1215) (w 0x1cec5f487690eb6 0xb141608bdd124e 0x131c59783bf02fe 0xefe47b88350416)) (q (w 0x14ac2db847d0b45 0x131c59783bf0a4e 0xefe14188350416 0x1aa23ec2c10b7d) (w 0x16fe0a1813d00a6 0x7aa47bc5d70f75 0x242e001802303aa 0x1bda493c0db0df1))))))) (q (q (q (q (q (q (w 0x1b9a5f7c0e701b6 0x14aa5f8c15b02be 0x39c3914bf3875e 0x2fde2e786d297eb) (w 0x28e25fcc0e70491 0x57416c4a39822a 0x8ec0c74bfb84ca 0x17742ec879297fb)) (q (w 0x3006226890297ff 0x266a601c15d0e05 0x80c1744c0584ce 0x2ee2604c185180f) (w 0xfc42184bb9844e 0x303617d83689817 0x18aa607c19b03d9 0xae44704c11886a))) (q (q (w 0x282e1ca8a0a91c3 0x1992609ca4d0d69 0x156a60ac439086a 0x2482609c23b1826) (w 0x10e46084921883a 0x305e076825a9823 0x16ba60cc52f16dd 0x145a2bfc5170afe)) (q (w 0xbd22d4c5890b52 0x1f44304c1b93fa 0x307634d84d090c3 0x272a60fcad70955) (w 0x220a610c419083a 0x6940f64883810e 0x309608c85e09847 0x167a613c4b91201)))) (q (q (q (w 0x186427a4c298852 0x18661de852889eb 0x26ca53bca770b8d 0xcc42704c2b82ca) (w 0xeb42424c2d89fa 0x10cc2434c2f88b2 0x12042248b3a9863 0x26644818c33890a)) (q (w 0x30de032808e986b 0xf52574c1f915d1 0x138a61cc54d0dae 0x1bc54a4c3b83a2) (w 0x30f603781ec952b 0x674414c8291589 0x1bc0c881e6987f 0x53a621c24b1883))) (q (q (w 0x168a622c293100a 0x38c2f04c479186 0x312e1d189029893 0x2c5a4f9c20313e5) (w 0x13945ae4c4d897a 0x313e06480f496bb 0x121a628c10b021a 0xe545de4c538812)) (q (w 0x30162ec8c04977b 0x157a62ac8cd08fd 0x18742f343df87be 0xa1c26385a28abf) (w 0x315e08a82908c3b 0x121a62cc4c51629 0x316e21485671676 0x3176502841f0901))))) (q (q (q (q (w 0x2cea62fc54f1131 0x318624084830842 0x318e0de8b171689 0x12da632c5d51769) (w 0xc4624e84a10622 0x14a4435835705e9 0x309608b8c24896f 0x37c6244c678bce)) (q (w 0x31a646184849893 0x2336224844d119a 0x120c242844d1185 0x14dc1ef853898d7) (w 0x31b6060822c87bf 0x306a637c4fb0a51 0x306e2ba84910aca 0x12da638c18513d9))) (q (q (w 0x2fc59a44b787de 0x204c2404b358a96 0xa161428c2898e7 0xeea615c5df1855) (w 0x16c59f43b5876a 0xeee0d389ef04ae 0x318a1b9c37303d9 0x16c5a04b3f8402)) (q (w 0x2e12631c1991683 0x13fc60d4c758332 0x13e61a084f89837 0x135248fc579123d) (w 0xbd263bc9250d32 0x6645b74c798992 0x31f6461848098f7 0x149a630c18118c1)))) (q (q (q (w 0x99c16c4a45948a 0x3206133870c98ff 0x162a111c6c30445 0x1b0e35c82d90b56) (w 0x2d020a0cb730281 0x7345014b73834a 0x1f3e2e487ce9407 0x46a641c2cb0541)) (q (w 0x7b208dc0010c0e 0x7c45c54607810e 0x88e0548222990b 0x2082643c1cf16fd) (w 0x2144504c8981ce 0x32362638a449917 0x46a647c2610bcd 0xa8a648c07700f2))) (q (q (w 0x2cda649c1cf0596 0xe344114c9583fe 0x7ba411c2f9081e 0x1bc5284c97810e) (w 0x326e1058c8c9933 0x2c44371838f0dd9 0x2c460d9825a8dc7 0x11941cf84110f25)) (q (w 0x172464d4c9d88ce 0x327e26084a89937 0x1bda650c5cf0ef1 0x1bea547c885151e) (w 0x7b2442c885116a 0x328e0ff88b58332 0x17240cc895303d9 0x262e2e4898a994b)))))) (q (q (q (q (q (w 0x329e37882670db9 0x4824c6c3f91319 0xf40844ca980b2 0x10ec21b86649957) (w 0x32b615e864c8877 0x3052657c0e70e51 0x140934cb191c2 0x131c2d04cb38006)) (q (w 0x32de0d8825a996b 0x294a65cc27b13dd 0x4740044a53862a 0x17242488bcc9977) (w 0x6f40d784a4997b 0x86c4a04cbf8b92 0x307e2e48c1e9983 0x330e2e482871969))) (q (q (w 0x1d8a640cc810e3d 0x1eea662c72704ce 0x2672663c40f071a 0x151a0b4c5df02d2) (w 0x26762e4854518da 0x42a499c9331979 0xbd265bc27b196e 0x184c13a4cbd8996)) (q (w 0x184e1e5865c84eb 0x261a664c1590e21 0x17242294ccb8a02 0x333608a814a88a7) (w 0x1cfc3a18bb50e89 0x5640b186da999f 0x176c2e8879499a3 0x33560ac890899a7)))) (q (q (q (w 0x335e57b85410549 0x2266cc1550e2d 0x172412c898b01d6 0xa84416812084b3) (w 0x5940af86fa9317 0x57c0ac86f499b7 0x337e27d8a5499bb 0x332670c2fb0f01)) (q (w 0x2bb44714ce38166 0x5e45974aed8dfa 0x5e41754ce58412 0x57c36c4ce78412) (w 0x9dc3ff4ce982c6 0x4fc1fb80cc8fff 0x19d43ec41398272 0x36c1fbc6d110ce))) (q (q (w 0x1eec1c283f68fb3 0xb9e16282e687ef 0x237a359c3e50d65 0xe3c3dd4ceb8042) (w 0x1e54474879099db 0x1bbc3d847918f26 0x1bbe37887bd0dda 0x2d0a3dec27716c5)) (q (w 0x12bc3da4b438ac2 0x17e42d38b6c96c7 0xe3c25787c713be 0xe541cd86b293bf) (w 0x23dc47587c70d72 0x2dba359c4af0bf2 0x2d1a2b5c5730ad6 0x1bcc37586ed09ce))))) (q (q (q (q (w 0x2dbe484871496db 0x1c1a677c4e7125d 0x22cc3b64cf18826 0x33d611f8bee99e7) (w 0x31c2574c5dd15d1 0x8c5c94c7188b2 0x2ea605c8ba89727 0x282a09ac2810269)) (q (w 0x17545a34a0b8b9e 0x1ef61df87bc968f 0x30d262cc2f118b1 0x15bc5a14c3582e6) (w 0x1aee2eb86ba9687 0x326a466c4591199 0x15dc5dd4c9b877e 0x24462bb89109777))) (q (q (w 0xeea490c5d71241 0x15cc3de43bb8af2 0x28b61908a2c8f7b 0x26a25d6c5771759) (w 0xe7c37749a98b9e 0x33de1cf86e48ddf 0x1dda67cc7bb0eda 0x1fb438b4cfb89ce)) (q (w 0x52c06d81150e02 0x1f4c2fa815110ce 0x33f606d89088fdb 0x25f6242897d0861) (w 0x2e6267fc41711cd 0x1bfa680c7b511d2 0x1b6a681c6e502b6 0x54c4844d0582b6)))) (q (q (q (w 0x24340a98d049a0f 0x12042108a04921b 0x341617d8768940b 0x17d45f54d09880a) (w 0x29a44be4d0b8fa6 0x139c5a34a69890a 0x343e1c98c0c9a1b 0x219a469c8d314d1)) (q (w 0xa5c534c25501a6 0x7a403781d51a23 0x5440cc886500b6 0x344e13b81fd05ca) (w 0x21940f4806f1a21 0x1bbc3b64d118332 0x1eac341876708d2 0x1bbe0a6860f0c16))) (q (q (w 0x249c12a82111151 0x2d9415386ef01a6 0x73c164817502f2 0x7b40f4806f0386) (w 0x9dc17281510332 0x20c60cc88308ddf 0x344c377817d0592 0x271413b81fd05ca)) (q (w 0x22a611280088ddf 0x1c1a689c4110e79 0x34045cf4d15882e 0x105c3814b9f8f6a) (w 0x1c1c57788e29a03 0x36c08a89169a2f 0x346638487450e3e 0x26be3838aef135d))))))))) (q (q (q (q (q (q (q (q (w 0x344268dc8a50ddd 0x346c17182e102a2 0x346c17088871a23 0xea401f4d1d8dde) (w 0x2e9c26c837b0a3a 0x2e4c04481d5063e 0x66443281e900b6 0x12541718d1d02f2)) (q (w 0x346c1708d11138a 0x5d4443403f8dde 0x346c1708d11007e 0x7f4175403f8dde) (w 0xc7e15f887882f3 0x1b9a01fc03f16cd 0x1e42377ccd119b2 0x54c67e4791973e))) (q (q (w 0xfe311803e973f 0x1cfc3818cfd0e31 0x1d1467e871e99b3 0x264436f4cfd8e12) (w 0x1f6436c4d118e7a 0x346e208877e8fb3 0x1c5a68ec1b31709 0x78c1bf4d1f82a6)) (q (w 0xc4a691c4e11a43 0xadc62b43139396 0x1d1c6668720856f 0x349e13b88869a4b) (w 0x2d22694c151122d 0x34ae01f81fd04ee 0x170a696c2c114c1 0x28dc5a34d2f9026)))) (q (q (q (w 0x31d2171c1f105c6 0x34443a14a3783fa 0xe143ec86e29a23 0x1f4c34387bb1322) (w 0x36c1fb86e28fb3 0xfde3bc87070f76 0x38421d80710bd9 0x335464e814b01ca)) (q (w 0x1c7c378840f022a 0x336221dc4110e8a 0x1b8e68b8cfd16c6 0x54457682fb10a1) (w 0x30341c787009a63 0x1bc66c8aed1a62 0x21942fa866d157e 0x2d940a887d30332))) (q (q (w 0x345a0c4c1890406 0x5443e981890bea 0x153c17141899a56 0x1f643ba877d0f8e) (w 0x1b4c2f98b6502a2 0xb945b2815107ee 0xfc0c482e7058a 0x1bc432418984ee)) (q (w 0xb3467c87ed05cf 0x5fc3e986871a22 0xfde69581510312 0x1f4c34385f50875) (w 0x32141cc851a8877 0x3842f0885d0c8a 0xe66007807107fe 0x1fb420a840d1212))))) (q (q (q (q (w 0x1df438b86e70f4a 0x54421d873d0eea 0x1b4434887d30bea 0x1de21ffc6d30be6) (w 0xfdc1ff87930822 0xb340c4817f02ea 0x249c43341899a56 0xa3c1088a6887ef)) (q (w 0x7a403781c307ee 0xb94153819910ca 0x1ec412f854f05c6 0x17cc3718cfd19b2) (w 0x1b4c2fa85f70f56 0x5443e985c70da2 0x5444d7818302fa 0xfc695818302fa))) (q (q (w 0xe640a542e38312 0x17d434885f3122e 0x1f4c36886d3022a 0x105c25786f50db2) (w 0x346420a840d1a02 0x1e4a1ccc8db02a2 0x61417183991a2a 0x34ac0c4817d0306)) (q (w 0xb8e68987448313 0x2f820c4c18916cd 0x2e4c27d8c6f174e 0x6644328a3700b6) (w 0x188c3ff849504ee 0xfc6958189040a 0x225c5b6403f938a 0x66402d4189895e)))) (q (q (q (w 0x6645878a0c8733 0x89c0e682a500b2 0x5643d9871087ef 0x105645482a087ff) (w 0x2d1a21dc1f100b5 0x29342f786cb03c2 0x1f1c13683e50cca 0x1da42fc86a516c6)) (q (w 0x23dc47583950736 0x1b8e01f874b0822 0x1e960e782250549 0x1d2a3ecc1651991) (w 0x5943a447ed82ca 0x26be0b2874e912f 0x1b8c534c03f0fd9 0xffe0b283fe8dc7))) (q (q (w 0xa9c0cc843b0d95 0x1ea21dc1cd0546 0x19942fe8cc7073a 0x3c07085ed0002) (w 0x1dc4371876c957f 0x2bb603e8ca28dc7 0x10ee01f843b0e95 0x2aaa524c0631491)) (q (w 0x2cb46564b0f80fa 0x225b6c7730e2a 0x3ac12a47a58f4a 0x241c37f819904f6) (w 0x1eac11288f7070a 0x10442fc86510da2 0x1d2c21d80090dc6 0x23d43f7443b807e)))))) (q (q (q (q (q (w 0x1eac21983851132 0x1fbe36888eb11ee 0x22f21ccc2010731 0x2266424837b069a) (w 0x8040cc8ba703d9 0x1374282833711eb 0x9c4463490789f6 0x16bc0ef86a897c3)) (q (w 0xabc4ea8a290b0e 0x1ae432884350aa2 0x23ac1a185f90d8a 0xe640044cad8f76) (w 0x6640f44cc78dc6 0x75466cc2011993 0x32b43b987ef19f3 0x1dbc39d87690e96))) (q (q (w 0x331c003803f0822 0x225221dc43b0dc6 0x10ea3f7c5f90ca2 0x2a2c20a443b8c46) (w 0x22560608956882b 0x2db24abcb090e91 0x11743a5876f101a 0x203621d803f0512)) (q (w 0x1dbc3b98cad0e75 0x203401f874b0ed2 0x10dc55f480d8822 0x17d438a89170296) (w 0x23ac3dd83430fa6 0x240878041023e 0x21243ad40418876 0x1dac3e082f705f6)))) (q (q (q (w 0x9540c887690ede 0xe1428287ef04be 0x1d2c47587bb0866 0xa6c5804437807e) (w 0x10dc24a84fb1122 0x1b8c02080bd016e 0x106208880d0876 0x1b8c663800719f1)) (q (w 0x23d44bb40418082 0x222c26e89070696 0x125421d804109f6 0x178a020c6e3101a) (w 0x102030c06100b2 0x2fc2a640418c46 0xdbc19b4437817a 0x5bc0b686d88877))) (q (q (w 0x178e0418aaa82db 0x184a020ca690081 0x1043b84613879e 0x21260d28882901b) (w 0x7b2441c15d0df9 0x13fc4c048f5836a 0x105c37e490785de 0x29a627384d29303)) (q (w 0x1522545c56f1455 0x22143924ab99572 0x17542e68794957f 0x2c26679876a9603) (w 0x2db62e685cf0f25 0x32b60b081570db5 0x219c663c0750dc9 0x1d43794cf38eb6))))) (q (q (q (q (w 0x33a45f8870099fb 0x225e44b875c99d3 0x1c02688c1650ea1 0x1c52689c74d02ba) (w 0x54c37d4d1582ae 0x57437a4d178e22 0x1d2c1578b089a33 0x1c040b586e69613)) (q (w 0x82c597416b82da 0x30ac412858082db 0x1d9a2c0c92511d6 0xd443404d2b8fda) (w 0x1a062638b5286a3 0x212a698c17d18d5 0x2c043cd484b8506 0x34660ab8d189a67))) (q (q (w 0x2cba67dccfb0ef1 0xe3c3b64d3583fa 0xa040bc4d378eb6 0x24fa0bac1751a73) (w 0x17643a5493f8772 0x2ffc3a94d3b8ee2 0x55c38b483f907e 0x2a523ecc7d90e9a)) (q (w 0x52254ac29303e2 0x13ec4f44bff9036 0x292e1778a4a9a7b 0x1d4a69fc26d0bcd) (w 0xa526a0c5db0bbe 0x17543b04d43900a 0x17543c44d458ec6 0x17543b64d478f1a)))) (q (q (q (w 0x175c3b14d498ee2 0x175c3b34d4b8eba 0x17543c04d4d8ee2 0xe4c3784d4f8f0a) (w 0x301c6744d518baa 0x1f5c3a94c0782a2 0x124c2608bdc8faf 0x345e68c8d169aa7)) (q (w 0x346639081570eb1 0x1bf25b6cb6d1a65 0x1d2a699c71302a6 0x29926aac7730ba6) (w 0x6a45544a659406 0x28ec02f8cba9553 0x80460747d18fa2 0x1d742e887649aaf))) (q (q (w 0x327e0ce8c9e9ab3 0x280e5018cbb14c9 0x12a2532ccfb0efd 0xa9c57f4cbb835e) (w 0x1dfa67dc2d903e2 0x1b7a650ccd31942 0x33ec16e4cd380ea 0x356e0b2877c99f7)) (q (w 0x25ce39889730db9 0x357627d84551179 0x53412481f11881 0x19643e5864305ba) (w 0x357e0dc805a9883 0x2c4a6b0c19916a6 0xd344da4b138042 0x26d61d58529128e))))))) (q (q (q (q (q (q (w 0x251a53dca7b1185 0x1bc4284d63930e 0xdee1bd837f05ee 0x7aa6b2c06f11e9) (w 0x131c5354d6780de 0x12e451e8c2694d7 0x230c4b784fd0926 0x28f62b7854511a2)) (q (w 0x1e1c32fc65f0801 0x197c3a74b8f971e 0x8145c785d312ae 0x25a427e84ad0a52) (w 0x10942048493143e 0x197e46188d10912 0x197c25c8bdd1aa9 0x28f41e48425147e))) (q (q (w 0x2c5232fc56f0d12 0x197e32f85950402 0x288250fc56f14d5 0x28f62b78c59098a) (w 0x131c2b78a211629 0x158c465465f8cbe 0x197c20f856f1443 0x28fe0ad86e08cbf)) (q (w 0x115a32fc65f0edd 0x25ba22bc56f1442 0x28f454f845706ae 0x197c3b7846d08d6) (w 0xca21abc76f1272 0x28f222bc0250036 0x25be22588131186 0x1cb251ecaeb0e4d)))) (q (q (q (w 0x2bac37b4a6b95d6 0x197c4b7835695d7 0x196c38c43578ede 0x1bc606465f8e7e) (w 0xefc540496f870a 0x2f761df8b7e971f 0xb2232fc65f0e05 0xefc41a82eb02fa)) (q (w 0x2c9262ccbdd039e 0x6cc4438ba3111a 0x31640be81e903d6 0x12541df828305d6) (w 0xd5c2978bdd171e 0x221e0d981e886af 0xd5a5c7c0bb07ad 0x173c3b64357840a))) (q (q (w 0x7f41ab8b4f0ee6 0x1d40fc87f297bb 0x31661d88cca8fe7 0xb6412f81f10775) (w 0x12dc2424ccb85b6 0x119c1a38518896f 0xe561ca86830d4a 0x3ba63dc1b518f5)) (q (w 0x19726b4c003000e 0x5226b5c3dd0156 0x27e06a80fb013e 0x118e2eb841108c5) (w 0x53a09bc1370135 0x18540a74d6d821e 0x35c60a881789adf 0x1bc6b74d738502))))) (q (q (q (q (w 0x2e5e0038b969aeb 0x1a409d81010135 0x1b0627286c08203 0x121a6bbc1cf1141) (w 0x10ea6bcc1811206 0xfc4480443b8692 0x12941a781af05ea 0x17ba1a7c4c10ae2)) (q (w 0x6943e6490183ba 0x35f604280089af7 0x56c37d4d7f992e 0x253e218894e9b03) (w 0xf4e1e980d10185 0x34ba6c1c551118d 0x149a697c4fb1a7a 0x361642284c70402))) (q (q (w 0x1de26c3c74d1a82 0x361c2ef85dd1b0a 0xbec25487749b0b 0xb526c3c5c905ee) (w 0x9241b48c8502ba 0x19dc32c86430ff6 0xe146c384050cf6 0x6bc153825f0812)) (q (w 0x170413e872b01ba 0x1c0428e859d0f3e 0x14042e4893b0846 0x201c3a685dd0ef2) (w 0x1d7216ac8451b0a 0x16740d782d506e6 0x13ec32788450b92 0x1de46c2851d100e)))) (q (q (q (w 0x28aa16ac74d0bba 0x183439e8699150e 0x364538814d0436 0x122c395877b00ea) (w 0x97c3ba870102d6 0xc6425186811986 0x1b9c3ae886b0646 0x222417a877b092e)) (q (w 0x16dc2b38561076a 0x1724327851d05aa 0x1ddc28084e5108a 0x1d342ee877909f6) (w 0x330a0b5c8071b0a 0x45464442d58846 0x14aa1dac21b0647 0x5ac33bc4c70402))) (q (q (w 0x21143a685dd0ef2 0x131c53f416b9012 0x11ac2388a7a8ef7 0x264a3bdc5c90ef6) (w 0xec435148079676 0x28d2404c2ef05e6 0x804626493b98f2 0x81c5c44993892a)) (q (w 0x17643bd8770946b 0x5ac3a585dd0eda 0x1d2c2ee876c82d7 0x101c40e89c694f7) (w 0x174c0b5877294ff 0xd2c19b416b8e96 0x2e262fa894c950f 0x39c53f4c4d8c96)))))) (q (q (q (q (q (w 0x32260b585ca94ff 0x35043bc85dd0e99 0x292419c8d209a83 0x111c225880f1a43) (w 0x29ca407cd5502d6 0x148e29188890ace 0xbbc280834b1ac5 0x203c6a085231a42)) (q (w 0x283a407cd5502d6 0x140429285cb0b1e 0x5ac23f8d211a82 0x148c6aa4a739aaa) (w 0x6d431885a28a47 0xe9c1d181e316f6 0x203c53985231a82 0x273a318cd3b1aaa))) (q (q (w 0xe9c1d182f5088e 0x2e521d1cd551a82 0xe9e0ea8003010a 0x202a407c4c70a4d) (w 0xe8e69d83a30756 0x14042628339128d 0x23ec294852b1492 0x34ec31883a314f6)) (q (w 0x203a1d1cd5502d6 0x34ec45e85238a46 0xe8c6aa8a7b09f6 0x148e2918d3a8747) (w 0x148c28e8b0b0b45 0xe9417a85670746 0xe8e6aa8d3b0752 0x14ac28084c5136d)))) (q (q (q (w 0x804637852911f6 0x35540b583a30753 0x228a1d1ca7b1a76 0x10946a04523989a) (w 0x2d344224631907e 0x5ac5008630901f 0x1bea318c3a31aaa 0x240c42887090bb2)) (q (w 0x1bc1d18409135a 0x3554409848302a2 0x21141d5816b0c62 0xdfc46782f7128e) (w 0x21141d5816b0c62 0x251c62c82f4919f 0x261247dc3ab083e 0x125c1a749ad82d6))) (q (q (w 0x35541d288d9135a 0x23ec405434f8746 0x35541d18631119e 0x15bc2a248cf82d6) (w 0x4960928d4091f7 0x10242ee837b0df5 0x49453681510852 0xe8c20f816b1aaa)) (q (w 0x233c6a08631107e 0x1c1c0a8837a935b 0x10a40928a6d135a 0x233c41f8d41083e) (w 0xe8c2048d5502d6 0x107c6a041258c62 0xcc446c82f5107e 0x49431883a31aaa))))) (q (q (q (q (w 0x5ac10089b486f7 0x17743b6837b0c62 0x309a1bdc80b0e96 0x140417a83f1101e) (w 0x21146a0834f130e 0xdec31883a31aaa 0x203e20f8d3a869f 0x26aa422c34f0746)) (q (w 0x10c41d58903069a 0x49431883a3107e 0x2f8c422834f06f6 0x230a092c37b069e) (w 0xd3e69d880b0762 0x152c2a4889d1571 0xe8e407880a86f7 0x2afa318cc050de1))) (q (q (w 0x112c282480f951e 0xe8c3518d54907f 0xd3c2928327069e 0xbd4100886a864f) (w 0x35541d183270a02 0xd3e2b78ae2864f 0x1202193c32714f5 0x168a1d1c44f02f6)) (q (w 0x200463945258ace 0x23444fd8b508d47 0x2b522c7c5670b1e 0x1d43728813098a) (w 0x35542238d3b14f6 0x21162b889d09003 0x200423f83bd198d 0x202c53d832702d6)))) (q (q (q (w 0x336c0ae874c9003 0x9c62748039006 0xdc0e0810d0216 0x131c340820d050e) (w 0x21ae657814c841b 0x29ec19386811002 0x11fc40548cf9a76 0x18443fd8c0d070a)) (q (w 0x2004193816b119e 0x256c51184969003 0x233e26386cd0ae2 0x34ec46788010ed1) (w 0x20066aa832714f6 0x131c0da8b191015 0x355453d8d3b1002 0x168c2c7880a9003))) (q (q (w 0x29ec69d84c71002 0x32240b58d55064e 0x1f6410688029003 0x34ec53d83270fbe) (w 0x544351880102a2 0xc9c6aa816b1002 0x4943ad416b94f6 0x131c521412582d6)) (q (w 0x2fa44778b6e82d7 0x5ac2e483a8841b 0xc9e28f888682d7 0x1f7c092892b03d9) (w 0x6d40d783af0756 0x131c2d1828717de 0x5ac34088890ace 0xea65b7873a82d7)))))))) (q (q (q (q (q (q (q (w 0x25da1d7c4fb08a9 0x1b421a4c4dd0692 0x1d6a28fc5370d5a 0x9f4631468182d6) (w 0x200e0e78cfa9003 0x128e4b183190945 0x121a405c0eb1971 0x6141754987953e)) (q (w 0x26b666287489357 0x1b2a4dbc4171381 0x7e428c49c1854e 0x274622c875a939f) (w 0x27ee2e48c1f16b1 0x26aa500c2830249 0x5744714a238412 0x17244b885a09487))) (q (q (w 0xb643d48a4292e3 0x1ea60ae86590f96 0x2bda521c679080d 0x29bc4614a49839e) (w 0x29b62e4859f08d6 0x2ec2537c4c10929 0x16c0444a7384ee 0xbaa53dc8650332)) (q (w 0x2ae60e782051616 0x200e16681251005 0xd6401c8a9f1af1 0x281204bc0970132) (w 0x1fda502cb77153e 0x14aa3fbc03501da 0x10cc09e4abf897a 0x941834ad5854e)))) (q (q (q (w 0x139c2e7892895c7 0x2bde64282489253 0x7a258cc0bf07a9 0xe7c2334b439686) (w 0x24fe213893e969b 0x2dbe6308b519026 0x92411b80a70bd1 0x196432182d9048a)) (q (w 0x9164cd85c703ea 0x129a5bbc2370bd1 0xdc60f6852b06e2 0x7b4253831915c5) (w 0x2e5625e819d157e 0xc42502c1771409 0x10c08d4be38482 0x309e0be88788087))) (q (q (w 0x2221f4c3e91631 0x2b8a58cc1eb172e 0x2e0c42381ed11da 0x2e5e24a89c295c7) (w 0x1f6e09287db0e95 0x11c00781c510f5 0x17d448b814b0526 0x313649286490fa6)) (q (w 0x313e205840f0cc9 0x54415388ef0295 0x1eda639c2eb05ca 0x1b2a21ec5d1087a) (w 0x11e41944c8583f2 0x21ea23cc47b1026 0x3ec00681dd047a 0x53407e82dd013e))))) (q (q (q (q (w 0x27e15786c6801b 0x20ca07ec551125d 0x7cc69f423d89f6 0x22ea363c2db05b2) (w 0xc6e1bf83810636 0x311200cc02f0031 0xf74097402f854e 0x23407c4c45818e)) (q (w 0x2360638c4507b6 0x1c72063c1570cdd 0x9dc5a040f982ae 0x322658582548cdf) (w 0x95a006c00d05b1 0x33162e48cb98332 0x2492541ca831511 0x34543a54cc7824a))) (q (q (w 0x20c18d8c2e99f7 0xeb42418459075a 0x55c3a84d2188b2 0x32bc2024d3b8e36) (w 0x1d1413387369a7f 0x1cec67d87da9a83 0x1d5c0ab871e8fb7 0x358e1a384f49aab)) (q (w 0x250a6c2c0e717bd 0x201415b49438436 0x20161008ac4856f 0x19be0fe81990cdd) (w 0x374202881917bd 0x135c5274819882e 0x14ec2a1849308fa 0x2364340447d8aea)))) (q (q (q (w 0x2f7c40b8a268a77 0xc8619083c68d03 0x101420383db07a1 0x16bc1f2855a902f) (w 0x17e436282af013e 0xaac633814a949f 0x1b2c3e580e304c2 0x4942e388671336)) (q (w 0xaa42f34d87859a 0x36260a28c490522 0x245c3ea8c25191d 0x171c2fb80c51b12) (w 0x30ea647c2cd024a 0x77c6b14c3b866a 0x1dc03c8c8e9ac7 0xb6c6c382ab1b13))) (q (q (w 0xb3409285f90ca2 0x26c028806c9b0f 0x18bc0e54d8b8132 0x18be0bb88d68397) (w 0x363622781770905 0x2c926c7c89b09bd 0x20c03e8ac5092a 0x36466bb81cf03fe)) (q (w 0x23f2654c0bd1951 0x17421d48fd8502 0x364e13387288877 0x36562108427148d) (w 0x2f1e0cc8bc7058d 0x1fce2ee81610fe5 0x2f14541c5731505 0xa5c0cc8bc7044e)))))) (q (q (q (q (q (w 0x9340fe8bb31692 0x89c6af8a82978b 0x147a5e3c251049a 0xe3c4d4451f8916) (w 0x170c1c986c09abf 0x10be217881313a2 0x63409c8a4b0b85 0xbbc212806b0a06)) (q (w 0x2a0c3b683f1085e 0x8043728a890b3a 0xa5c14e8ca30372 0x218c58981f1024a) (w 0x89411387cd16e6 0x22a40768bc104a2 0x25c2217c24d0ae6 0x1b061608b490372))) (q (q (w 0x1c0a4b8c86d0691 0x344a525c77502be 0x217c3ba4a8399b6 0x10be2178a8490bf) (w 0x2a7c4cc817b18f9 0x10bc0e68cd89627 0x31f621180ee96e7 0x1dbc570cae10ed5)) (q (w 0x344e496876899b7 0x2da2678ccf10ef1 0x3ba5b4c42f039a 0x365e2178003044a) (w 0x36662178251104d 0xd6a5e3cbc7085d 0x16dc5b4805d00a2 0x16741e18c7d07ea)))) (q (q (q (w 0x89c0dc81ff1512 0x15cc5b98003044a 0x2f1c6cc842f049a 0x14449581e680a3) (w 0x34c6cc82c30fb2 0x10bc0e6812504a2 0x10ba028cbc5178e 0x365c02884291ac2)) (q (w 0x79e19984e080a3 0xdf2112c5731079 0xa5c645424d86aa 0x14621780511b32) (w 0x3322199c1cd1915 0x3314539829703fa 0x17245cd435b84ee 0xfd653386fe8787))) (q (q (w 0x10be6a583bf1ab1 0xda2533c1a11419 0x10a45444a738726 0x135c5944b6984fe) (w 0x12f44238ac5094e 0x182253ca55033a 0xfa030c05f10aa 0x172c52ac5c90ae6)) (q (w 0xade15b890896e7 0xb9403781c3005d 0x6640fe886503d2 0x5f438f811501b6) (w 0x1d14408870916ce 0x2db442182770baa 0x2dcc5428d450eda 0x2e6e420803e805f))))) (q (q (q (q (w 0x2f1601f85cd0ec5 0x2502217c42f16e5 0xba3eec9170fba 0x2e4c53d442f885e) (w 0xbc1028a2310ca 0x2e9a217c277085e 0x125401f884109f6 0x219463a86230f7a)) (q (w 0x210610282770776 0x81469384fb18e9 0xeac0be852914f7 0x10bc13b82eb1082) (w 0xbe337802f040a 0x10be2b9884314a9 0xbc217835b0b95 0x2f940288cb8885f))) (q (q (w 0x2d2213cc57304f2 0x9dc01f8b6d03fa 0x10bc4e8802f04f2 0x10be028825a84f3) (w 0x1ef4017835b0c45 0xb04452435b84f2 0xd6c13c802f1736 0x2e8c26489b48f7b)) (q (w 0x1ef41ad8bc51083 0xd6e13c820b138a 0x82c1ad88410ec9 0x20c413c89c50f7a) (w 0x9e401782051692 0x33aa017c66f04ee 0x15dc3e142798046 0x104c546435b844e)))) (q (q (q (w 0x1b8436c86f30db6 0x147c3aa46e78dce 0x147e09287510e9e 0x1ec23aacc791629) (w 0x104423247bd8822 0x39409580429083 0x1d44e3808f014a 0x10bc12b40439312)) (q (w 0x4ae0cc808f8ae6 0x67e0cf827d011d 0x2ba217c66f007d 0x5543704a558502) (w 0x327a546ccad0e22 0x158447d4b738ae2 0xd5e1ab812491f7 0x289a578c5d115e1))) (q (q (w 0x176c5a64a278ba6 0x1ffe3ff8124969b 0x360a020c5d70081 0x176c1ca4b938b9a) (w 0x2e9e0c08d20872b 0x326a545c5731515 0x2f740924bc58506 0x20661348818978f)) (q (w 0x14ea340c5d30d01 0x10a46ca453b877e 0x18602c806097bb 0x332a5f2c5cf19dd) (w 0x5cc08045dd8bba 0x2e561008b948203 0x144a4efc5db13bd 0x17242c745138bbe))))))) (q (q (q (q (q (q (w 0x2360b3808c8b1f 0x16020b3c5d50b51 0x175c0c445818bbe 0x16a658087908313) (w 0xb6a2ecc5d90fdd 0x2db22efc2cd024a 0x15f402047919402 0x1fbe2ea8b628083)) (q (w 0x27a07ec5cd01f9 0xc030409f8ba6 0x174e2ed8cec80c3 0x25a580c18118b5) (w 0x15f42d4409782e6 0x16a622c89b482e7 0x26d608d804514a1 0x303a53fc2fb14fd))) (q (q (w 0x13042494b63810e 0xfa423e854896db 0xb0415088af166a 0x10c6177843087d3) (w 0x17a223ec1f11879 0x297c1bf40a18142 0x32ec5f6437f8f42 0xad615a8ad08f43)) (q (w 0x34f426e80911595 0xb140ea8a7b13c2 0x21941cc8cd91692 0x81444e8277114a) (w 0x1ffc017835d0b96 0xfe3378b9b007e 0xfe01f8843085d 0x1d1213bcd510ed9)))) (q (q (q (w 0x2bbc2ea871f022a 0x1bc42ea86ec885f 0x1bfc4ca86e48fff 0x60c0a8802f10cb) (w 0x1dca44ec03f030a 0x22742e6c7710b9a 0x133c0ed8aa0913b 0x1a3434f848d09aa)) (q (w 0x19ac1c5808d0c56 0x110c051812e811b 0x1efc33e85e100ce 0x192033c6210c8a) (w 0x9bc0338c45079a 0x234196832b0062 0xc620b80db0baa 0x2fa439d82c11475))) (q (q (w 0x1a643008031021e 0xbf4306860f0c12 0x21440a682f905f6 0x1dbc20b80db123a) (w 0x1bfc38a86e50ed6 0x60c0a8845d005e 0x169401f818502fa 0x82c6374031913a)) (q (w 0x1db43b7862308ea 0x175444e803f0062 0x20fc53a89c28063 0xbc1ae8d4909f6) (w 0xc4297889d007e 0x19668283688063 0xc445282c1146d 0xc63b88d49113a))))) (q (q (q (q (w 0x6140c1815110c9 0xb9c017803f0062 0x105c3f7402f96ce 0xfe0aa87148063) (w 0x1b943b68d0f0ed1 0x1c7c2ea871c80cf 0x28e5f4873a811b 0x4be3a185d50e89)) (q (w 0x1c72017ca85005d 0xba0edc7210b9e 0x2454687402f8cde 0xb9e48a806484df) (w 0x1da21c5c18513ed 0x1c021e6c6ab19b6 0x35da221ccdd1a3e 0x292a26acb25111a))) (q (q (w 0x1dd40a889af1a72 0x13f41a488bc8c03 0x2aec44582a28c13 0x48c02981428c43) (w 0xb1c09e4053824e 0x1be413887448cd7 0x19f61618a028cdf 0x1a7e5f488ef17d5)) (q (w 0x254a432c88b024d 0x164093489d835a 0x2296037886280b3 0x22be00280070111) (w 0x36448b48ef819a 0x1eda48ac7070e62 0x88a48ec1630722 0x356c3ab4953846a)))) (q (q (q (w 0x27de6a08722932b 0x1cc43a982670f25 0x170c45882e4946f 0x182630489c29163) (w 0x17d43e985d70ee1 0xa045d84a3b8296 0xfc61f8856c94eb 0x26ca53dc267144d)) (q (w 0x135c4434aa184be 0x2ed255dc5290a56 0x6d450647c58f8a 0x1b72418c1991062) (w 0x7b40f881ff0c62 0xfca318c06f00ea 0x6f429543f38316 0x124c5c188289597))) (q (q (w 0x1d1a568c1fd1053 0x215e42b870f057a 0x7ba029c0530279 0x27742434aef9afe) (w 0x2cd6670876093bb 0x2ba5a4c0e70e59 0x1e7c53c4b67807a 0xe3c3a443ef87de)) (q (w 0x135c585479f8ea6 0x54469c87de94f3 0x100c40e83a89707 0x259458f8b48903b) (w 0x1d22200c4030802 0x2c7e092874f125a 0x1194234838d1829 0x2a6c0ef85e688cb)))))) (q (q (q (q (q (w 0x18b254dc2db0b66 0xa3c0258b9b83ae 0x2eec3e84bb18522 0x8046314beb8586) (w 0x2e0e5c18ce8988b 0x316e16082c31a2d 0x4f415083f919c5 0xa6c5d285c298f3)) (q (w 0x11ac2388b0b0136 0x2dc0588107020a 0x2c60038037023a 0xee663583b91625) (w 0x30bc630893f1175 0x22fa45dc45916be 0x22fe22783a311ae 0xa044818b671025))) (q (q (w 0x24fe2258447089e 0x1d44397888f0f19 0x1d3c5da8756911f 0x17e435c899b0ea6) (w 0xed43944b13824a 0xbec2458950876b 0x2bce2738af296bf 0x1a945ec8ae90e95)) (q (w 0x168433484ad0372 0x1d452e828700ce 0x1dec580876d0dca 0x11643ad85c91236) (w 0x17fc2fa80428cd3 0x10e36987d30d96 0x5340698cb7195d 0x11ac237877b8b92)))) (q (q (q (w 0x1d6c09280750c2a 0x2c062278cfb08b2 0x49416e825f015d 0x362a057ccfb0e96) (w 0x182c32880af03e2 0x11b422584470ef6 0x113c67d846b08de 0x204c58086e50072)) (q (w 0x7c435e80ae8ef7 0xe43bd806f0132 0x113c4098b010dca 0x11ac237846d088e) (w 0x2ea44c540af824a 0xa8c654829e8ef7 0x17602e8a869027 0x24fa4c5cb3d01e9))) (q (q (w 0xea2057c0af08de 0x15241f483c912aa 0xed4191876f0422 0x16e410c82690e76) (w 0x212c0a988790ee2 0x2fbc38a87290dfe 0xec6c54219805e 0x2bc10c43b58412)) (q (w 0x111c225846f08d6 0x26210cc5c9089e 0x1d4372803b03fe 0x1bfc06d886700de) (w 0x112c22384590eb6 0x345c092846f08da 0xee22780af0432 0x237a057c0db0dfd))))) (q (q (q (q (w 0x2ee40d083d50176 0x11be64a86e48433 0xab46858a9505b5 0x171c2fb865902ae) (w 0x28c09287150e96 0xbec4a849558e76 0x2c063b48771152b 0x2a345d2cb3b1af1)) (q (w 0x30be0ff809a9753 0x1b7263ec3bd1af1 0x39c2fa87271312 0x278264dc9170fa6) (w 0x327e27d897911a2 0xb92654c54f0f8d 0x1d5265bc1fd168a 0x115c0f64cbb8a02))) (q (q (w 0x306c17a83290616 0x6bc0de8cb709fe 0xb9423a84730376 0x170c2b2845905d2) (w 0x25540fe803b12aa 0x303413b891488af 0x1f4a13bc0751a1e 0x9dc37244739a9e)) (q (w 0x6744fd427788e6 0x207a4fdc491122b 0xbec0c28b3b18a6 0x17d43fd847304ee) (w 0x28c01783a90c22 0x121c21883b49837 0x10c60a8890d1676 0x4bc14981c31589)))) (q (q (q (w 0x18342fa86490fa6 0x2fbc21883a91836 0x260c4e881fd17b2 0x159422b82a70b6e) (w 0x255401780a30ac2 0x124456844578076 0x29024c1c02f133a 0x11ca629c5c91186)) (q (w 0xea440f85f505f6 0x28c204890317de 0xf40c18a54903f 0x2cc1fd82f51836) (w 0x101c1e48549045a 0x17d433a847305f6 0x11ce01783a90c1e 0x2d2449182fb12e5))) (q (q (w 0x207c2398bef01ce 0x124c64f84ff18a6 0xbc4ce80a31306 0x25542e484570b7a) (w 0x2d9c1e044738076 0x207e491828116d6 0x207c4868b0b1445 0x207e22c8151090e)) (q (w 0x8b404d800700d9 0x82451185490376 0x240c218890d07ce 0x13fc26b881f08e2) (w 0xbc4ce85bd193e 0xec4aa85c908ae 0x2674568847302a2 0x1b64aa8457005e)))))))))) (q (q (q (q (q (q (w 0xa1459782091219 0x115c239815100da 0x1b64e889550b92 0x19245ef897b1145) (w 0x82630785f10c1a 0x341c3b7802f0e52 0x1b405186ff0e2a 0x25545ec802f17de)) (q (w 0x1b64aa81fd0e76 0x494142c2c5184d 0xf9e2fa806d0fa6 0x10c6372806f1945) (w 0x1d2c0ae89c7029a 0x11643ad8729005e 0x2be05786ff07ce 0x1dc21f3c5c90f85))) (q (q (w 0x1b443d586ff118e 0xbb222bc125110a 0x12f435889cd0676 0xc3c1f184a90aba) (w 0xf24203840305ee 0x153c4ce85490926 0x844109819108ae 0x169444287d50492)) (q (w 0x190c297823f0b92 0x4943e986790b8e 0xbdc3d042ed99ea 0x102424984050982) (w 0xbb42b088cb133a 0x8fc2e487d30cf2 0x314a176c12519ea 0xcee01d896709fe)))) (q (q (q (w 0x115e49688e70f09 0x4943ab8bfb0e11 0x34045da870688e7 0x1eac22b8473082e) (w 0x4942e386d10cb2 0x170c4fd82a7110a 0x241c27f89d10a9e 0xcec67a84591012)) (q (w 0x115e03682850076 0x33fc38387c50e05 0x24ea239c1250ee2 0x176226bc4fb12f2) (w 0x1fbc3a7455d82ba 0x157620b855d0ea6 0x1b4417d869112a1 0x12242ae87070e06))) (q (q (w 0x494239854f133a 0x115c26b89d1110a 0x8fc176833b0ee2 0x2bc03682850076) (w 0x116414282ed13f6 0xbb6057806d0076 0x4943ea821b0edd 0x115e32784868677)) (q (w 0x11ce37f82650e95 0xbb40578cf50676 0x2bda057c06d050a 0x171c433899b0c86) (w 0x1b7a176c15d04ca 0x219c03780751946 0x1c8c0ae84590e72 0x249c092873705da))))) (q (q (q (q (w 0x1b414280af0df2 0x2bc14086ce815f 0xdc08342ed80da 0x50c00380b700d6) (w 0xbcc0658053027a 0x2e9205bc569113e 0xec0a18b7500d2 0x4f603680af02ee)) (q (w 0x15341a98a790a05 0x40c11683d5090e 0x6f458a813d0192 0x5dc2e4827b036a) (w 0x15942e1806d015e 0x5dc05b803b0b82 0xec2e0806d015e 0xd64659813e8207))) (q (q (w 0x12a42818427060e 0x193c0dc8201090e 0x11642e4819d170a 0x170c03680af02ee) (w 0x24cc567413d8076 0x116409e85c90922 0x5dc5ba80c907aa 0x17042b2806d015e)) (q (w 0x3fc22b413d8076 0x124c5678be718ea 0x15945ba80c907aa 0x170405b85c9027a) (w 0x1b405781770b86 0x154271413d8076 0x219409f805700d6 0x32cc035813e80ab)))) (q (q (q (w 0x331408580f50006 0x150448182f5007a 0x159409e84ff00aa 0x2dc0818b750192) (w 0x2bc0bb85c30b82 0x16202ac03b00da 0xd6404a813f1582 0x15401b8ba506a6)) (q (w 0x170c2e080b70aca 0x1b405781770076 0x1a41d98c2e80ab 0x2bc01b806d02ee) (w 0x9ec0da898a80b3 0x41c1fd810d0176 0x2e9448185650196 0x5dc01d803700b2))) (q (q (w 0x1da202cc06d015e 0x2de03a812504de 0x32ba081c76d0dca 0x1d2c3f980d308a6) (w 0x2744081876d0dca 0x240a081c2ed015e 0xec24388bd0a02 0x4f603680af02ee)) (q (w 0x1d41738ae30945 0x14742908385024a 0x25e426b875b0dca 0x40c09e88d10762) (w 0xbb422c85c900b2 0x32ba02cc055054e 0x49467980d317ce 0x1c940b086dc8207)))))) (q (q (q (q (q (w 0x1d2c0b086e4827b 0x2bc22c8103027f 0x14140578c7d05da 0x12a2081c0590076) (w 0x41c0de81af1786 0x50e17880cb021a 0x6bc0d081a318a1 0x17240a18a4711da)) (q (w 0xec5ee848708b2 0x50e03680af02ee 0xc9401b8b6b148d 0x2e3c1fd41a188b2) (w 0x1ba2083c0cb020e 0x145405b86f1095e 0x16dc0838b3b0eda 0x50c24a834909ca))) (q (q (w 0x2f7424383850342 0x2bc0bb803b08b2 0x40c4e8805500da 0xbb409286d30be6) (w 0xf9c394405580b2 0x4ea05bc0d301ce 0x41e11980bd0166 0x2dc68988f10da9)) (q (w 0xd642438409020e 0x15a44ed89cd06a6 0x2bc0bb803b0b92 0x40c4e8812500da) (w 0x16402a849705da 0xdc5a2810c80b3 0x108406584870782 0x15402c82f105e6)))) (q (q (q (w 0x2bc0bb803b08b2 0x2dea02ac10300da 0x1684032805980de 0x121c1c2828714ba) (w 0x27443e9866d0852 0x15417681250b92 0x1b405781770076 0x2cd457486e880ab)) (q (w 0x19a2036c2fb12ae 0x2c4454440af8076 0xa7c515805104fa 0x2c1c66d40518b92) (w 0x6e466386ab0ed2 0x232c2a785a10982 0x2cc0a040b78422 0x2dc13e8231000e))) (q (q (w 0x232c14e8c7902f6 0xec6948b74816f 0x201c09280550586 0x334087827d17de) (w 0x14405b82a1023a 0x2bc16182850b86 0x15446585671482 0x326a065c5c90076)) (q (w 0x297c243815102f6 0x168426581b304ae 0x2dc150810f0196 0xa142e1812500a2) (w 0x290405784590586 0xec02a88cb0ace 0x16443340518b92 0x6cc0478bef016f))))) (q (q (q (w 0x345c0928055037a 0x40e6b288668197 0x17242d081af024a 0x345c0658b5317de) (w 0x1b02028c051015e 0x316c08140af8506 0x9f40d785c117de 0x2bc092803b0b32)) (q (w 0x2db2065c42900aa 0x15841a78bed14da 0x23c5f78d128207 0x2fba083c4c10366) (w 0x10a4095cd130256 0x15405781250812 0x13fc24b41418196 0x17240a089631186))) (w 0x40c083842508b2 0x102421480cb083e 0x50602a80af024a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(6,435608955239042172246866945141269950808074),(12,1042366670682198599163999010823),(23,1581239),(24,544997684231471129),(29,139103322235101),(31,10469253137),(32,8486502173637977514081),(33,316936831488327972468616855569),(40,9335174021314273542336),(41,66497856892333821558685842),(42,139103322235066),(43,13624279181),(44,1908751),(45,11812520075),(46,121509860958351),(48,999912929011916939),(50,1504328724748296206),(51,12323506031602050916366),(54,7464521014883507249714386206056519),(70,1117024659453255708),(71,1121499123901980838),(73,53198639723788536736989320),(75,586851588373261827712784408718),(79,563009333223759931),(80,4206118886174890491925),(81,12483526683),(87,9335174021314273353915),(88,42041399461036567403749448040393629841),(91,128101694832662),(98,2176963526717731848198),(99,11806492703664504242205),(101,9335174021314273550521),(116,11438305440069220491314),(120,12215058583),(121,13577312604388663763017),(124,1080949679992610849),(126,563016481593196636),(128,4462667441652123926058495919726737),(129,76473745663672422133039288),(131,616564566393022958519473340495),(141,2139948428184489377798),(145,12483526811),(146,1572993),(149,616563659698658247547592310863),(151,1117024661466521658),(154,1013431976446140569),(155,547232368480420023590592848008),(156,56825417187140972361957516),(158,864791193677381665),(159,12886081569),(160,76473745636650824368857167),(179,7627097172625338603273428251639856),(180,436884901942657053),(181,9335174030109896728768),(182,136905372475552),(185,76171255940843675956478008),(186,12953297049),(188,12953518240),(196,61149599567608196705159238151102537776),(199,27112407084),(207,136901748514951),(229,1819512526527094794),(237,1135039057962737692),(243,1062978718434410635),(253,504431748856512528),(260,710635919714376543991970873366),(262,5755654399413434187798),(268,9003105609687533838519),(273,34456525915544701768908806),(274,136904298848439),(286,1139543212648120507),(290,2596430713750923623050349996458016),(294,7637875395503328444557),(300,8228076619823156764810),(302,74357866968201516813566098),(313,4427475312559356477464),(314,4427506839406015512600),(315,582618912468102532131412236849145102729242),(316,1094477526070321287),(322,139103321989277),(346,114852675792886373519155245),(347,4611951758295341178902),(362,1121528813333348505),(369,1117015865373171770),(371,1035898288408748046),(385,7674777890850203615367),(386,9076838540037728952455),(392,108816532174566936611143718),(393,517290344743221007296047717385400513667124),(397,8191349783555661750414),(399,106115422748829),(400,8855446081008154804368),(401,2176968032516785307677),(403,132507057856682),(407,100957481266335730660638790),(409,13893066891),(420,1062978719844016334),(424,132505983885488),(427,136905372737665),(429,133603213631638),(437,576504187979350030),(440,72846340961487381637496998),(441,1004417629761700006),(445,9150684072475383972018),(447,8744756606617729450126),(452,13577366650333038239821),(453,1085491218207932561),(458,15200626076826045120544),(460,16174735499),(465,9335065933273478963345),(467,8634112176470049112235),(468,1288131758478589974),(471,9335137998013873062076),(474,64080743203950447027257489),(476,9187491980680044454033),(477,127005942538416),(479,139104932995265),(481,1099011914909606109),(482,12987016787981905813536),(486,15385674557241886146610),(489,599227058650307164852502839443),(495,921139219441970303187357696050),(499,122607828877462),(500,9335151513209727836338),(503,1085495068377948360),(504,138555110105305),(505,4543735175809403536546901127200904),(506,157240363581454),(507,133603213631627),(511,7084391982655930638369),(512,12618608887593540714578),(522,846779546565034118),(529,136903761952921),(533,126451555590243),(535,9150666026735557943323),(536,12281053199),(539,1108019114163789971),(541,14027415695),(542,563003285104230429),(545,123155772538913),(552,139103053611165),(553,1040454121751257238),(554,1139540462124204220),(561,66526963794000),(562,1010265462251925877840346210336),(567,1105936),(569,105563317280823),(572,76473118393306922014220424),(574,11140472847),(593,9076843046387410673870),(595,1085494517078433968),(597,9076838540037661704326),(600,1013423729370775712),(603,72846082666535204345479328),(605,9298244509318174605513),(618,129207784554683),(619,9335147008513407721676),(634,4132561623149539917868),(635,4575283480918569156652),(636,13429788193594314154028),(642,9335169527061703000269),(649,36574175444400737622622240),(655,73148646198845036336513074),(657,4243021385370123370522),(658,9335174025162094452920),(666,576524531696156754),(669,9335174030111171772494),(670,136356019740883),(687,19797540908),(693,9298280542510219985079),(703,63145794043468081231188187460934246448),(704,37783396411922745173442592),(711,76473745681697816966865112),(717,76171514222288910174363864),(724,72846414743959527092715696),(735,66498447197151379519078544),(739,3539072),(742,16913465473),(745,508960090113040416),(748,76472675203001665288863776),(750,96722588789153246367678496),(751,1441187618913386528),(752,213856219643910),(753,132505044074641),(754,216055242899462),(755,26038665260),(756,4206118886174890491922),(757,222652312666118),(758,224851335921670),(759,27447951404),(760,3449143),(761,3481969),(762,3514655),(763,3547451),(764,3383424),(765,26374209580),(767,3481873),(768,126458870415393),(769,3514649),(770,3547417),(771,113811265994887),(772,1139543212648317134),(773,3383583),(777,4243124977508542398470),(778,2351232),(779,3350817),(780,1085497267669303441),(781,26911080492),(782,1121530463808848025),(783,3186987),(784,8670987641421590651050),(785,16309272759),(786,3285329),(789,222656742391880),(790,477410150756737034),(791,8302034753246343700633),(792,74960116178590812323708943),(793,3186995),(796,3350835),(797,3383607),(798,34758831188952051322503190),(799,316941969902744220258340618254),(801,3547447),(802,213310893555784),(803,3383611),(804,3416379),(806,563016481593065532),(812,3547457),(813,270248416054059033),(814,3099395317538511470598),(815,69520097519281709097910314),(816,222659225526348),(817,37783396497502685851615297),(818,224306009833544),(821,623988277804297944960393756820),(822,3514703),(823,9150422813657874776121),(825,3383639),(826,3449175),(827,16712081616),(828,3514711),(830,1139544308938154118),(832,309519768837001462063827255318),(834,36574286156395326617550880),(835,3514721),(836,1108019665061036244),(840,3449191),(841,3481959),(844,3416427),(845,3481963),(846,132506990485703),(847,5755654399413434187790),(849,9335137992517187469472),(851,3022976),(852,36573880323514957748928556),(853,3416435),(854,3449203),(857,2596455474971368998528150712025120),(859,6936818042712114741386),(861,36574286124865180886564896),(862,2629760),(865,68461732470946769442532983246665744416),(867,960738189273935717818408632337),(868,1108019114164330709),(869,576496490458251296),(870,1139547611231748312),(872,3440768),(873,3473536),(874,70374650331158),(875,1108019114164265138),(881,74962256289212361784426593),(883,623989486729982447201827553296),(887,123155772473377),(938,1085491219483164848),(957,846779546229506199),(968,138554572742785),(974,12322934004627232383050),(975,8855365002463449587776),(977,2629919),(978,8670811988389457379462),(979,562985690770702365),(980,130873119857278282312908825),(981,3449209),(982,3088705),(983,8966176093294126809288),(984,13872496542763753201752),(985,102814874558598),(986,576527279736946744),(987,576514084792041504),(988,128106058088608),(989,576514084523606048),(990,13872496542763753201761),(991,378344154973241388),(992,4722884455657577693222),(995,544999334170386520),(996,576522881690370096),(997,3547423),(998,129205166981262),(999,1004403884255551623),(1000,8965964399369407144070),(1001,3506304),(1002,576491542320398358),(1003,8855301932278463569979),(1004,123158188490785),(1005,1441257446358351928),(1006,609122116668194192911713435674),(1007,123158188392481),(1008,576527279267119136),(1009,1020099166546597742856454406176),(1010,1094477525801844870),(1011,8302034746099316695182),(1012,129758144102539),(1013,1288082823433101326),(1014,12885696545),(1015,544997684231733304),(1016,1139543212648317130),(1018,1139513522008596634),(1019,824246703007891591),(1020,2892097),(1021,3481935),(1022,576517382521610254),(1023,1117024658647949328),(1024,136904164434096),(1025,11806974655895244832800),(1026,16175128746),(1028,139104395993293),(1029,127005875183763),(1030,74961887318280646809354337),(1031,1116998272919207993),(1032,1139534414675976345),(1033,846779545692635279),(1034,1139534411521531982),(1035,12619095225768245116946),(1036,4464630018281725943833),(1037,1292563883072208918),(1038,6862891405345837809686),(1040,2066283061724913549334),(1041,4722803375469108658198),(1042,3416445),(1043,103366643728523),(1044,128658095685808),(1045,1139516821147631770),(1046,103366643826827),(1047,29319845722916825407553568),(1048,133606434889911),(1049,129758144315579),(1050,132504104698040),(1051,18136064257745605194104854),(1052,1139547611231699122),(1053,1094504467595583658),(1054,16510623951),(1055,9335169527061703041229),(1056,12987084355170791555104),(1057,136355549806721),(1058,9187564043226314293448),(1059,135256105345222),(1060,8634008573885799284871),(1061,1121531561642565792),(1062,1135039057694302232),(1063,3579028676757112152089),(1064,396355252263264270),(1065,127558852591799),(1066,127005875323022),(1067,1135009371148263485),(1068,8486340029205837258813),(1069,102815478431883),(1070,13208413754460270542886),(1071,8634112177563386011744),(1072,102816149545099),(1073,12953370766),(1075,70370891841550),(1076,9076640358562769608851),(1077,157242376847374),(1078,138554573168849),(1079,1080987070167130256),(1080,8634076139426088599690),(1081,1135039612953886896),(1082,1135039612953501872),(1083,999912930018443345),(1084,12953551008),(1085,234211371087118342),(1086,467996951341241270804879163528),(1087,9150639008432972570679),(1088,999913480378310791),(1089,927825091357057057),(1091,15637807274),(1092,132505379938511),(1093,129207784136843),(1094,129207784038539),(1095,6490985162157264901185089604812832),(1096,1139543212648317098),(1097,129205167063182),(1098,1108001519159402643),(1099,1008919579114192929),(1100,8892384607900559597766),(1101,16712130787),(1102,135252212588694),(1103,136355885498585),(1104,1392782),(1105,11585073225236054728730),(1106,12953370639),(1107,1842129479904903178),(1108,842273747645841542),(1109,1612416766616289350),(1110,1085491220020134095),(1111,113259563843727),(1112,7464553198301734487226637532143696),(1113,14020088508102268911676),(1114,12282364046),(1115,13577366650333239574576),(1116,7084252354570109820987),(1117,1013423726350508177),(1118,16175169744),(1119,626471714886888559583406825617),(1120,1085497267669557441),(1121,136904298930380),(1122,76171514222288910174322900),(1123,13872528070710124806169),(1124,8634112159971199967296),(1125,136905708437720),(1126,9187491980133442781341),(1127,1139547611097522392),(1128,132506252378321),(1129,614088989948030818806362538136),(1130,1094477526070542490),(1131,1013431976714641568),(1132,1139543212648243404),(1133,1116994972370542650),(1134,106390195001530327132012561),(1135,1094477526070509718),(1136,224858517020733),(1137,157232310468633),(1138,1094498968359362743),(1139,576527280542253112),(1140,563016481593032760),(1141,576514084792107040),(1142,1108012515953549478),(1143,7822347312348972318863),(1145,2066283061724913516558),(1146,12416499854),(1147,544988887132012576),(1148,13356005721448725102666),(1149,1139547611231699154),(1150,106115489833113),(1151,563012083009781840),(1152,224854221946929),(1153,123709622419609),(1154,132502963167313),(1156,1288061931168702486),(1157,1053944579198607495),(1158,85772108693537),(1159,1139539913509298381),(1160,1099011914909311159),(1161,133606435250374),(1162,127008761438414),(1163,70370891874326),(1164,576504185160384529),(1165,136905574047960),(1166,576514084792033297),(1167,132506655146167),(1168,12987052816778052313120),(1169,12953264273),(1170,3408000),(1172,563013732679901244),(1173,78623671582742),(1174,576517383058481174),(1175,576529479565672540),(1176,136354476007629),(1178,106115422724249),(1179,70374650331191),(1180,16712098014),(1181,9335137998014946902220),(1182,114852565094406983399596124),(1183,9335065932722179670169),(1184,576493741612089370),(1185,4722884429266077171738),(1186,436899747295928345),(1187,8486502187386772472008),(1188,132505111371936),(1189,1107994922089635975),(1190,157233854021658),(1191,614089896642395531977132933272),(1192,13208413754460270772294),(1193,34456525938062699905761286),(1195,1035941176878358592),(1196,1121531562716496039),(1197,136904701657304),(1198,927853687049093319),(1199,170428060852274),(1200,1121531563521540238),(1201,9076843046387410649288),(1202,188022394601527),(1204,8671005666267071373512),(1205,76171477315286115515269330),(1206,891425031574052344718489616454),(1207,1504317184104259663),(1208,9298240006267967512782),(1210,9187586568370404130969),(1211,1062978719843991756),(1212,1139544312227045589),(1214,74961702850853658038632600),(1215,869297544366366874),(1216,927825094242934862),(1218,16309346526),(1219,8302007725051442626717),(1220,1288072926284955665),(1221,100067370524818),(1222,134702188167317),(1223,1121529912375050407),(1224,12987016787981636993041),(1225,1139543762806857955),(1226,1117015865776078881),(1227,9076838516946373910663),(1228,1013431975707648145),(1229,576496490189815840),(1230,9003105606939492958390),(1231,186368428949510),(1232,4722911482202137485337),(1233,157239759601690),(1234,32341865070008871686668331),(1235,1139540462862344379),(1236,563012083009585200),(1237,1013416031379914897),(1238,9150512907648506642489),(1239,1035933474257379361),(1240,16711999710),(1241,576496490458316832),(1242,708119233924907908056433704966),(1243,188024609194009),(1244,9298240006267967488204),(1245,1139544860908806301),(1246,96768433021074),(1247,235851150409750),(1248,851250702679670816),(1249,9335137998015013961932),(1250,15503966391),(1251,1288072926284922897),(1252,576504185160417297),(1253,4612194985114302218292),(1255,111225898279994890608189457),(1256,15101321294),(1257,7707932217884106356745869977944121),(1258,562985691509030944),(1259,103366642786331),(1260,66498742345056558871937164),(1262,584378731273543599210492444832),(1263,37783396483986388673036367),(1264,139104396075216),(1265,9335169527061367455961),(1266,11806353092076122865689),(1267,1089973926375932043),(1268,132506990485680),(1269,1094504467595583690),(1270,8302034753246746378385),(1271,127005942538390),(1272,1504253408134668358),(1273,106115489833105),(1274,4575211411229903487004),(1275,9150449853955188408377),(1276,1630361895557636173),(1278,1108012517094400166),(1279,562985691509047338),(1280,16711622785),(1281,1094478076094685318),(1282,1085491220153868441),(1283,1540287703315791951),(1284,4612231018311314153544),(1285,13577366650333038387277),(1286,1094477526137757862),(1287,1139544862318362829),(1288,188024206442515),(1289,1085496717980852429),(1290,11806479192865622065184),(1291,9187564043226314383566),(1292,1121502421899804825),(1293,9298280544713001599188),(1294,76171514222288910778302665),(1295,1121529914053034177),(1296,1121531563454693589),(1297,123708011643025),(1298,1121531562716496025),(1299,11806479192865622130720),(1300,11806479223652350337056),(1301,1089974476467519658),(1302,9298280544713001541833),(1303,846851936420366504711005265996),(1304,274751466596818954),(1305,13208918158718316372047),(1306,132500883095591),(1307,9150666030035837517881),(1308,1288061932712206361),(1309,1116946036049526798),(1310,62266394676307793390338062),(1311,864770297587572761),(1312,1139547611433165016),(1313,235850747658262),(1314,76171514222288360418246832),(1316,1135039063265132731),(1317,1035951069798907937),(1318,1842034374364004401),(1319,7545373322991838050063339166851124),(1320,157233854021646),(1321,297140974715045566830726447156),(1323,1094477525197996179),(1324,13355924648406880313355),(1325,1108013067185733809),(1326,136904701575321),(1327,130306356682952),(1328,9335169527061636006076),(1329,235848935407630),(1330,9298240005718076661856),(1331,1094501715594903735),(1332,13356005721448724906026),(1333,69519949702081959495467022),(1335,136905439912163),(1336,2066283061724913541134),(1337,12322933991431280402446),(1338,12953551001),(1339,576493741612023834),(1341,96718677800160054364004384),(1342,1121520016837714127),(1343,3800398617788012560401),(1344,1135044011537260737),(1345,123158188458017),(1346,16711925943),(1347,121509860958346),(1349,1121532109519282346),(1350,105563586428961),(1351,1116992773347090489),(1352,129205167079578),(1353,1094503917571096746),(1354,13208413754460270772303),(1355,37783396483989687744757812),(1356,224854087524358),(1357,7870515857365493512154195773849632),(1358,2877773149089082458118),(1359,123709890822301),(1360,833236304170287136),(1361,96718788228419618550841369),(1362,132504104550566),(1363,1108019114164297941),(1364,127005405356167),(1365,132502560841870),(1366,129205234262170),(1367,1094503917571219669),(1368,55011880446865041688707097),(1369,14564352146),(1370,132502292406414),(1371,135255501365474),(1372,1085496715766096032),(1373,1085496718047969456),(1374,1094478076094660755),(1375,132506654998704),(1377,76171292834334579537576138),(1378,15503589546),(1379,103366643761299),(1380,544755278406032920444406988938),(1381,132505111306416),(1382,98416425255046),(1385,11437499272096421175334),(1386,5903665253400881897533),(1387,1108012517093924999),(1388,11585118260682304167978),(1389,1013431426220679325),(1390,68010268703105896915665053),(1391,126458401448070),(1392,13651644520637265666098),(1393,609139345743155559476735099056),(1394,139104933011682),(1395,129207784546474),(1397,55011732854893104223944718),(1398,12282110091),(1399,113810863341714),(1400,12987070831177165439005),(1401,13577366650333239771216),(1402,12322934001327489499150),(1404,13208386729564038815782),(1405,102815814008966),(1406,846779544618811526),(1407,103366643810474),(1408,13208985775935048138831),(1409,9298276041113441419442),(1410,1040455772025577638),(1411,129205234262192),(1412,114856808354493026492186683),(1413,1515690),(1414,14832787602),(1415,132502560841867),(1417,614090803521092522910729764896),(1418,1085495068646342832),(1419,1139543212648366256),(1420,7600851285371643887750),(1421,12416581774),(1422,138548934877277),(1423,8486430120988654436374),(1424,8486321992267675230262),(1425,1139544862251368636),(1426,1058470171071963274),(1427,129207784521915),(1428,9113745542284175786150),(1429,9298172445125053251740),(1430,138553498763357),(1431,136902151110816),(1432,1013431976714305625),(1433,9298244508215709925542),(1435,11812348039),(1436,11409694855),(1437,123709286916241),(1438,11812397191),(1439,139104395673785),(1440,1004403884255740070),(1441,9335174031207260618922),(1442,15704998073),(1443,13577348635934797389872),(1445,9298244509318174744777),(1446,12987016787981905428497),(1447,1139547607875936432),(1448,9335065933273814474897),(1449,136904768684215),(1450,75263897389748968135819408),(1451,1094503917571219657),(1452,1108012517094113422),(1453,954879133305340103),(1454,139100838273117),(1455,108203325485551235583762511),(1456,1116992773347287094),(1457,13892976775),(1458,136354475475033),(1460,1121523865665069209),(1461,1080981022584717456),(1463,1139534415682281617),(1464,76473561182725834091962556),(1465,16711999686),(1467,4206132400272307486738),(1468,15637807246),(1469,1908878),(1470,8634076139426289926282),(1471,1135044011470176432),(1472,9076843042536300937305),(1473,15033565217),(1474,128655344140454),(1475,15235530935),(1476,235848935407642),(1477,11811479567),(1478,114912791191690),(1480,6863017558367844614290),(1481,13872514559911175585817),(1482,132506655146190),(1483,76473487400253688972427468),(1484,9298276032309361516649),(1485,477410151092281354),(1486,215507903242246),(1487,157234122432537),(1488,85772310077578),(1489,1085495068646301872),(1490,8302025741649243742353),(1491,123708950913169),(1492,557139516420838255449634709537),(1493,8892389116999019921579),(1494,9298276039463032807607),(1495,129758144512187),(1496,94904587819740433364697137),(1497,16711688380),(1499,224852074258438),(1500,1099011913835569335),(1501,1094477526137757831),(1502,279803768429039432424491483185),(1503,9335174032859011391672),(1504,1107986675684991111),(1506,136905372721345),(1507,136904298684545),(1508,243222970133438470),(1509,127005942538418),(1510,9076838540037661843590),(1511,15503728810),(1512,71032730772026571004960902),(1513,129208119992507),(1514,930968692939103469410059976756),(1515,1013416031379914905),(1516,123708011577497),(1517,616567288136508743590943850657),(1518,9335142501614574313625),(1519,11437499272096421175318),(1520,13872528070710124879897),(1521,7302553858654636807933865931235379),(1522,563013732679901276),(1523,122607828672662),(1524,10469466139),(1525,9335146978823170875549),(1526,1139547611231748280),(1527,12215058455),(1528,123154966257689),(1529,1085495067438088337),(1530,102266795671575),(1531,28455182449),(1532,170428060852262),(1533,11806492703664571342873),(1534,222109201014828),(1535,2066283055127843782678),(1536,1013431426757140633),(1537,1035911484024561697),(1538,544971292731113504),(1539,1008912432020783137),(1540,123708011675793),(1541,1117027412326547608),(1542,1504258905759932430),(1543,11812323463),(1544,1824026575072108616),(1545,297140974715081595626671513649),(1546,1837537373954220104),(1547,9076626847212990832775),(1548,9076635854963142344819),(1550,1914089222441812010),(1551,8523413698178970861711),(1552,37783396483989687207927860),(1553,100617126264967),(1554,213858971246598),(1556,9187586568371209437337),(1557,53330676514872),(1558,1085496716705767594),(1560,1013428677374115933),(1561,8302034751044568981649),(1562,1013431972486389905),(1563,45195374578215704188600514972590653446),(1564,1108019114163978386),(1565,129207784562827),(1566,11812519951),(1567,128658364121264),(1568,1072107458091132187438007713814),(1569,93698245039689883380269071),(1570,132506117931191),(1571,9187577554574885093560),(1572,213858702778378),(1573,1013429227197423769),(1574,316944991036607071517210263570),(1575,224306882355276),(1578,8302034753247350784207),(1579,1414163272303001629),(1580,9335174030110903509197),(1581,1139514622124163105),(1582,9187564039927511089312),(1583,1139543212648267893),(1584,1013431976714248337),(1585,122607896027312),(1586,13872496542763753201720),(1587,265740968270192646),(1588,9187491980683266064544),(1589,9187491980683265704093),(1590,116010960470195),(1591,1139543212648169648),(1592,1013430876330533009),(1593,58337459990890955623579662),(1594,128655344197808),(1595,576519582752784426),(1597,1108018561723850929),(1598,8892344074404132757649),(1599,96718788480624496688422944),(1600,9150404801458388541468),(1601,9298023807094353002650),(1602,4722875425365692776465),(1603,9298280541960531214507),(1604,824256599753539734),(1605,13892927627),(1606,9298280544712934228144),(1607,160950038792278775602060804102),(1608,2914846787819471519759),(1609,9298217464627712983194),(1610,1187975),(1611,113810863341703),(1612,157239759790112),(1613,7600878292673944092698),(1614,871584749912737490003191660561),(1616,138554573062273),(1617,12282110094),(1618,122607828648078),(1619,9150404794861318774800),(1620,1103448436743397464),(1621,7969898764532966408340),(1622,85771571175457),(1623,1490967),(1624,4612122918723365904445),(1625,12483518599),(1626,1121531563320475832),(1628,135252279746738),(1629,9335137999114458529968),(1630,136904835760332),(1631,127008761438393),(1632,4722884429816101527578),(1633,1121528813333446809),(1635,3408064),(1638,1288061931168702478),(1639,7626800101776549144912080545464376),(1640,85771571437601),(1641,837748700830187535),(1642,1288082823701569558),(1643,623995835472481667524687380634),(1644,16174735530),(1645,13651680614305537777714),(1647,1139543212648358081),(1650,136902150955153),(1651,106115221397649),(1652,123155504037921),(1656,1080987066072694873),(1657,927820696665718806),(1659,79172421296209),(1660,1085496165540487306),(1661,12886179873),(1662,1134986279256711183),(1664,1035911485299933273),(1665,10201727009),(1668,1540357522304131094),(1670,111225787635561995961163824),(1671,12322934004626023915534),(1672,1053947873035296801),(1674,10469515297),(1675,105563586494497),(1676,1135012669683630113),(1677,1135030259722166361),(1678,128658498338992),(1681,71335294326891245175652529),(1682,86447494099214436525146126),(1685,15033958433),(1686,76473708765688922161815739),(1687,9335137998014946705584),(1688,9187491980683265974429),(1689,927827295346475041),(1690,16711688352),(1691,131955220553809),(1692,12953321625),(1693,1053947876390813729),(1694,1139543212648112304),(1695,188028702883910),(1697,1292565532004139034),(1698,1117024662808698958),(1699,1117024664687747178),(1700,16644964481),(1702,16644833409),(1703,1117024664419311718),(1705,1121530463339176129),(1706,1116998271174115361),(1707,16174399623),(1710,1139543212648104124),(1711,4612194984015663063088),(1713,4132561623150680768561),(1714,12416499727),(1715,11812552719),(1716,10201784459),(1717,28110587807869520008265734),(1718,157240564826126),(1719,70370489188366),(1720,12953518113),(1721,12953264161),(1722,78623671533590),(1723,15772115086),(1725,1058448729051349127),(1726,113809252540550),(1728,864774695634083857),(1730,1396179110363332663),(1731,2914878330061172637728),(1732,23878683279861125979832335),(1734,9335065933272942092441),(1735,1121532112740901034),(1736,133056679075985),(1737,100063678832697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc0f380250111 0x73c0ce81ef1b22 0x10944b188c3092e 0x4ac2048429020e) (w 0x49422c85c90282 0x10a42048055015e 0x274420f80cb0206 0x14602a80af00a2)) (q (w 0xbdc3b68a730dc9 0x6e43e984a90cda 0x2f4c0ce8ac5024a 0x13546bb849500de) (w 0x27442e481cf1b22 0x1daa044c45900aa 0x1dbc057cb010856 0x2d7c48a87688197))) (q (q (w 0x125c3b787710ed6 0x49436886910eda 0x116402889d10112 0x41e0ff8d668207) (w 0x1540448d2d0205 0x11d4565408980a2 0x224105887905ca 0x7b40738d748207)) (q (w 0x80413d81af0e52 0x1ca409f894c8257 0x43c0958c7d04b2 0x141402a82a1105a) (w 0x4943e985f50076 0x4ae02880890206 0x24643b4891f195d 0x125c372813f19b6)))) (q (q (q (w 0x1d6c66386ab024a 0x1164095821118fa 0xec2e0854f0a0a 0x4ae02880890206) (w 0x1d2c3b88be10dfd 0x1ae40958141824a 0x153c08181250bf2 0x40e028803b0b82)) (q (w 0x4ae68b8c7d1519 0x97c1338c450e51 0x1d2c3b88cfb05b2 0xb0c09285f90ca2) (w 0x15408182a70582 0x270a081c0510112 0x22428281031326 0x226028803b08b2))) (q (q (w 0x244414b8d6710d5 0x7c43aa85650dae 0xa9c3e986cb0bea 0x1724044812b024a) (w 0xec02a82c10586 0x40e02a82c10e96 0x1b2c0f88ae3157d 0x4ac081874b0926)) (q (w 0x22422c85c909ae 0x49401d82c3054e 0x40e40480550582 0x17241138aa11971) (w 0x79405882a48257 0x325404980090fca 0x7e4653818110c2 0xb6416d8a37101e))))) (q (q (q (q (w 0xb0c153808900a2 0x6c408182c1024a 0x1af4049c055035a 0xa9c16081250256) (w 0x21aa058c0550112 0x1f4c31881438bea 0x4ac4e880b10303 0x22415382c1024a)) (q (w 0x602058c05500a2 0x1c62095c9d1033a 0x60638e871f0f8e 0x604473880b1901) (w 0x32540ab8d550012 0x121c20481ff10c2 0x54468b8a8d1676 0x49416180510162))) (q (q (w 0xbcc08180550582 0x1d2c01d85bd0a9e 0x1ca2058c0550582 0x19643b88cfb18fe) (w 0x124c10c874b0b8e 0x2c427f85b70d12 0x22402885c905e6 0xb0409282c3054e)) (q (w 0x20c46c940b180aa 0x33ec2e3865905b2 0x140c0c0c1250ee2 0xb0c16081030162) (w 0x1540288089054e 0x68e5d48d168343 0x225440789031955 0x79e12f80bb016a)))) (q (q (q (w 0xf412c80930381 0x97c36581f105ea 0x4942e3865905b2 0x6844bc81a3054e) (w 0xb0416180b10112 0x2a3a10cc03b00aa 0x124c261821914ce 0x1f9400481e70a9a)) (q (w 0x196416c825f05ea 0x49402885c90b8e 0x6844bc81a3054e 0xb0416180b10112) (w 0xf9a0f3c03b00aa 0x8665478d69044e 0xf408483f701e9 0x1c06782191206))) (q (q (w 0xb6412f82f503ce 0x49402885c70cb2 0x6844bc81a3054e 0xb0416180b10112) (w 0x19a084c03b00aa 0x203c3188ba50256 0x97c0848bbb0126 0x171c336865905b2)) (q (w 0x68c4e881250fa6 0x40c0d080b112f2 0x154161803b0582 0x6040288089054e) (w 0xb0c153808900a2 0xb043a580550582 0x6bc172405180aa 0x24e03781fd10c6)))))) (q (q (q (q (q (w 0x209c10888af0d6d 0x97c0d788f310c6 0x7f4142890d05ca 0x14422c8c0914ea) (w 0x14404980e700aa 0xf9a049c02f0e52 0x152058c2270ef6 0x15043104103839e)) (q (w 0x15422c8103053e 0x22401d80510b82 0x4260738d6e8207 0x494084813d1935) (w 0x7fc0d681ef00de 0xa8c087845915fe 0x42602a809300a2 0x1db428c83930dc9))) (q (q (w 0x4ae0f8820113a2 0x170a09ec393139d 0x1442e085651976 0x1b920c0c0890076) (w 0x6044e8876d027a 0x1d2c2e184e50256 0xec02886d30be6 0x1daa095c093024a)) (q (w 0x2421b848909a2 0x331c34c812b192a 0x1442e184e500be 0x22404981030076) (w 0x17e08481c30b92 0x734081cc950011 0x17c0448abd0212 0x60202fc05500a2)))) (q (q (q (w 0x1a9c09e41098402 0x4244e8876d0dca 0x4942e184e500be 0x24c01d80510e96) (w 0x1f440da8b3c8077 0x89c1f380b117d6 0x15404480510076 0x1c3401787108077)) (q (w 0x265a028c26904e2 0x220c3a440558af2 0xbfc0c984a080bf 0x14602886f48113) (w 0x1f52049c52f1439 0x25a2058c91713ae 0x42620f84250ae2 0x4ae19e8345099d))) (q (q (w 0x6063a0848b0e7d 0x2a420d0cb210e5d 0x58437641a38fca 0x9fc60b41e78ea6) (w 0x1b845028d808433 0x58450286d88467 0xbd2119c23302ba 0x328a12bcaaf16ae)) (q (w 0xbc541426f8102 0xbb6017874a85b7 0xc12192c0871af5 0x7c461143058af2) (w 0xc1419284968677 0xbc3ef43058c46 0x21c0d288f4867b 0xd661e68924869f))))) (q (q (q (q (w 0x1e5c3cc8d0d0f15 0x15443b843b18f06 0xbc09283590ee6 0x84414b8a610762) (w 0x17e401486a504aa 0x7b4047887103e2 0x69464b83250eda 0xc0178125010e)) (q (w 0xc161a783050c46 0x7b2192c7bb0ecd 0xec60d2834f8402 0x1db2182c305010e) (w 0x1b9434389910402 0x1d9c01781250fa6 0xece0d281ed16ca 0xecc1e6c0ed17cd))) (q (q (w 0x116419e819f010e 0x5743844305860a 0x9be1378304867b 0x2cb442b882f0ecd) (w 0xc146428cf0860b 0xc1609286e710ae 0x4e402b824d00d5 0x6341638cb3060a)) (q (w 0x31ec651894b17da 0xbc0dc81b50402 0x9bc2b9800505da 0x6940f681f10006) (w 0x69410c82db010e 0x212202bc2250ae6 0x2ec1ad41398006 0x89c2bb88e51872)))) (q (q (q (w 0x1f645d38a8c8433 0x93601782259a2e 0x2d6216dc03b16dd 0x1292182cad70352) (w 0x215c4d943b3837a 0x19cc32c86c287cf 0x161418943f78cf6 0x8e4480431384da)) (q (w 0x257a11cc5af0a32 0x312c24043fb84ce 0x7f4449441f8906 0x109e35a8a4e884b) (w 0x13444ff8a4d0a62 0x2fdc34d84e715b2 0xabc49485c70bee 0x109e526842688af))) (q (q (w 0x115c2988a530a2d 0x17cc56c84d113fe 0x171c2fb8bf70d36 0xd0c157892907ca) (w 0x269222bc4e7013e 0x145c1a18457062a 0xf945fb85f31352 0x139c04f82af1252)) (q (w 0x5240398c24813f 0x30843424315829a 0x305222bc50b0a1a 0x128647588f70736) (w 0x266459d88bf16e1 0x130e227803b0906 0x2bc227fcaa318cd 0x10a409a45018822))))))) (q (q (q (q (q (q (w 0x12de25b8482826b 0x1012099c1330219 0x13da282c2fb0822 0xa341234345868a) (w 0x171c32180d9122e 0x143603788a089ef 0x12f40ce820106e1 0x9c01087cc86e3)) (q (w 0x11640c1841e8a43 0x116418d84848a63 0xebe69e83ae8637 0x11564f484550a51) (w 0x17622a0cb1b1445 0x12f45d5455d8866 0x159e1008b95100a 0x15a61c1806310e1))) (q (q (w 0x2384494823b1365 0x10644754599949a 0xe5c0c78c110c56 0x194451481f3073a) (w 0x69c02043978bf2 0xebc637439d834a 0x16f65bc852a875f 0x1f52310c1b914b5)) (q (w 0x49448b89b3051a 0x113c31742cd859a 0x18c613487ee8c5f 0x193e13884170bb1) (w 0x271a334c5631675 0x8041dd467382b6 0x7b42bc889c8d0b 0x26d40a446a7834e)))) (q (q (q (w 0x1ade2a889288d57 0x120235ec3ab0691 0x5844ea46c1889e 0x274c51346c383f2) (w 0x178454d46cf855e 0x219c32c86c500f2 0x1c1a373c5c70bf2 0x175c2ed8709077e)) (q (w 0x2e52388c5d10e16 0x1dee24b8a6106e2 0x6f458a8a3b0ecd 0xba40a883e90aca) (w 0x43c03782e50506 0xfa61608aff053a 0x1df437888dd0f25 0x1eac4218b65118e))) (q (q (w 0x182e30586830c1e 0x140e28182ef129d 0x10145b08d490161 0x140c4d3847905ee) (w 0x6f412f860b0076 0x2c8c0dd85650a9e 0xb941418b0707d2 0x5440a3860f0cea)) (q (w 0x1bc08782c105d2 0x35ba058c02f17de 0xba405881851086 0xa0c1f4810f00de) (w 0xbc5f782c105ca 0x1c242ea8d6e8163 0x43c1f480b10e0e 0x2fbc16082e50506))))) (q (q (q (q (w 0x1caa058c06f005e 0xe4c2e586bb0076 0x2c8c398854f0a7e 0x544172825f005e) (w 0x29aa0a3c2c105d2 0x51c253885105f6 0x29c45b087330dba 0x5441088aeb0506)) (q (w 0xb04172825f05d2 0x181c0128a3d005e 0x20ac10887e5166e 0x97c03781e50162) (w 0x73458382e902a2 0xbc16082e515fe 0xb0417281af03da 0x1bc403a87628163))) (q (q (w 0xb9414080b0828f 0x116a058c1fd0582 0x14aa0ddc5cb0076 0xb940de81af06e6) (w 0x1dec2bd43738582 0x73c53083730b96 0x7f40178b4f1456 0x1dea1b9c2c10162)) (q (w 0xbc5a78a2b039e 0xfa616080b103fa 0xdcc1f4857b0375 0x2c401781fd169e) (w 0x1cc42ed872a8163 0xdce38887008377 0xfa637881630ef9 0x129e3b685db0ecd)))) (q (q (q (w 0x1dc2281c5d708d1 0x182e37f8417882e 0x14fc11846bb880a 0x2344635453f817a) (w 0x175439947018892 0x1c46092802f0e62 0x4923bdc9850edd 0x174439a437386e6)) (q (w 0x1e0e092802f0e56 0x2cec241844b0769 0x55434f43b5824a 0x1e2e3ff808d025e) (w 0x175e39e85d70e89 0x174639e85d10e8d 0x3042b08d5311f5 0x3284160822d045e))) (q (q (w 0x306092802f1086 0x5222a6c54d0edd 0x2c409247978412 0x1d0c2ed873c8f33) (w 0x1c742ed87168f43 0x1f0e59781248bb7 0x33323e2c03b1271 0x15846a947d19a86)) (q (w 0x86c3e847f39072 0x234388812f085e 0x1d0c2e787468fa3 0xac410b82908b9f) (w 0xac62ea8706842f 0x1c222eac3c9137d 0x82c5ec42b18562 0x201e08a82088417)))))) (q (q (q (q (q (w 0x20d4405c799167d 0x351240fc1251086 0x30c004860704ee 0x159409180f101a2) (w 0x1dbc10887fb130a 0xc8c30885f50a7a 0x24242e0806f0fa2 0x7b402d81c301b2)) (q (w 0x4bc046842f0b96 0x6bc58587110562 0x97c01d802f167e 0x6140c1815105ca) (w 0x207c09282e902fa 0x2b2c172405b8f32 0x16c09282e908f6 0x4940fe8d49103e))) (q (q (w 0x28e202dc1251766 0x1cec37f80a30412 0xbc394871517de 0x1bc34f40c3824a) (w 0x70c2ce8b7b01a3 0x210c26e84e11136 0x112c1a8834b0f42 0x16e416082c5054e)) (q (w 0x49417081510b76 0x2efc65e420980b6 0x175a13bc89b0b3a 0xb0416282a70d3e) (w 0xc8e037812500b6 0xc8c223893b0f15 0x54416082c5054e 0x82426e827700de)))) (q (q (q (w 0x16e42dd812505c2 0x31bc3c5432380b6 0xb0416282a70876 0xd2e037812500b6) (w 0x60c22380f107a5 0x21c0918009094e 0xefc572822f00ba 0xbc19184db0696)) (q (w 0x4943f482c1058a 0x48e0e1805b0b76 0x4941708b7917b5 0x136c57284a700b6) (w 0x1372117c125077e 0xb842dd85b904ee 0x8bc104805b024a 0x2dec58b422f8246))) (q (q (w 0x31bc6a443239086 0x48c117832308f6 0x210c1ba84788247 0x6cc0d8852700ba) (w 0x7ac27084df04ee 0xb842dd85b903d2 0x176104805b024a 0xa9c19180d10bad)) (q (w 0x70c0a882c1058a 0xb8402e81231446 0x176a068c05b024a 0x3441df87a10cb6) (w 0x48c511817f06e6 0xa9c170805d0386 0x16c09282c1058a 0x3460928b2f00bb))))) (q (q (q (q (w 0x7b40e1806f0f15 0xa9c0d78b0b076a 0x17417582c1058a 0x34401d844700b6) (w 0x174175880b024a 0x2cfc4214123824a 0x17417580d10246 0x176092805b0582)) (q (w 0x337c46084d7172d 0x4946a6880909f6 0x14442878c3681a3 0x3522044c49d0112) (w 0x298c32540d181a2 0xa9c0f481c3051e 0x49402d8b2f02a2 0x15bc3b7821b00de))) (q (q (w 0x230c5aa412381a2 0x363c57385b70b46 0xb1409181e50366 0x226c02d8283165e) (w 0x30a091c0d1024a 0xb1409187a1026a 0x172402d83bf0582 0x3442b7876f024a)) (q (w 0x6cc2db8c468187 0x70c0f48d8f15ce 0x6ec391811518e6 0xefc160802f0186) (w 0x226c092805b0506 0xb1438a806f01a2 0x28e2061c12500b6 0x176c1b98bef100e)))) (q (q (q (w 0x288c0bf81bb0f42 0x16c16082c5005e 0x1d46874123824a 0x4242928c5482ff) (w 0x18443fd817f0e72 0xb1409a865f0752 0x2dec2b885c902a2 0x39c31e86df0e86)) (q (w 0x7b40c881eb0386 0x48c16082a70186 0x2cbc141856f0ede 0x3441df805b00ba) (w 0x39c31e87a1024a 0x7b40c882c1054e 0x48c06181eb0386 0x2cbc141856f0ede))) (q (q (w 0x49406883bf00b6 0x4d455886f680bb 0x70c02e81bb0e46 0x1dbc09180c303d6) (w 0xa9c01785c90ade 0x2cbc1df82c1058a 0x49402d80d10506 0x2cbc0a88b8880bb)) (q (w 0x176c08a802f0376 0x16c16087a1058a 0x30e09283bf0076 0xa4c3b781c31685) (w 0x454061864b1146 0xec0dd87a10bb6 0xefc141805d0b96 0xb14153802f01a2)))))))) (q (q (q (q (q (q (q (w 0x7f4092805b0582 0x7f4092405d824a 0x6445f488368187 0xb0416282a7170a) (w 0x30c02e812500b6 0x1f14073876f0436 0x1ffc53f8d4481a3 0x22bc0f541099a9e)) (q (w 0x34745d18d488247 0xb0400381d50246 0x288c068805d00b6 0x22091c1250186) (w 0xe9c0f48c8b1216 0x174092805b0582 0x1942c18762826b 0x184433a87fb12ca))) (q (q (w 0x2fa44a68bff0c1e 0x644295806f070a 0xb140f4888703d6 0x4245eb8bef00b6) (w 0x30c1758151005e 0xec4c283c91446 0x832084c0d1024a 0x2fbc09a81090386)) (q (w 0x16c16282a7005e 0x5445eb803b130a 0x48c09280c305d6 0x17402d82c1168a) (w 0xb045a24109824a 0x48e02e812500b6 0x1bc06282ff0031 0x7140f481eb0322)))) (q (q (q (w 0xa4c14881c3038e 0x524306860f0c92 0xac43ff80e7022a 0xa9c0468d471a9e) (w 0xec4c2805b058a 0xbac0a88a2300ba 0x30c0688bd90246 0x84441b4019824a)) (q (w 0x2e142a5819117d2 0x34742938bef0b6e 0x261424981090032 0xb0416282a7005e) (w 0x2f6401d805d00b6 0x15ea00cc0c3024a 0xbc2e58b85033a 0xec02e805b0582))) (q (q (w 0x49400c80c301a2 0x148a046cd4d0033 0x30c3e18151054e 0xefc06087f30ede) (w 0x17402d808d0032 0xefc2ed8115024a 0x16c1628019011a 0xbc3944019824a)) (q (w 0x6600c8125011b 0x122c12582150111 0x274037876f0322 0x4d445087c503d2) (w 0x1cfc0bf8739074e 0xb14387805d0e82 0x1b7c01d81510e86 0x7f459780e7030a))))) (q (q (q (q (w 0x6439183bf0f42 0x49402d82c1005e 0x17fc30786910be2 0x30fa044c6110ff6) (w 0x16c16081fd00ba 0xe9c45040c1824a 0x271c528873900de 0x544060805d0112)) (q (w 0x39c0c286df0076 0xefc3d081fd165e 0xb0401780190e46 0x532044c12500b6) (w 0x1d40c880e71036 0x5441348739170a 0xbac36f86f91746 0x2cfc1c58bd91a3a))) (q (q (w 0x22409785d70e8a 0x17400c872303fa 0x494017805b0582 0x21ca02dc5cd0033) (w 0x1b5c3b7405d8f72 0x30649c876e8113 0x244522889b17a1 0x221c2958b7f0506)) (q (w 0x7a4011805b0032 0x5b4092820503d6 0xbaa062c12500b6 0x6406281250f22) (w 0x494141805a81a3 0x48e5e382c88213 0x5f402d810905ca 0x314650812501a2)))) (q (q (q (w 0x31609281fd0032 0x643c881790249 0x3440be812281a3 0x640928ca100b6) (w 0x346092805b1766 0x4941028b2f00b5 0x34450f81248213 0x2e2c31e412380b6)) (q (w 0xa3c32585f514a2 0x81406281c30436 0x1e0c0738151024a 0x6402d810906ae) (w 0x42464385d08213 0xb9415381230ede 0x81406280191402 0x16c0688357024a))) (q (q (w 0x31400c8c8681a3 0x48e02d8125040a 0x15bc00c8a011919 0x196c2e7412f80b6) (w 0xa9c0be8bc703b6 0x3140e182e505d6 0x3284214884d024a 0x1e4400c805b01a2)) (q (w 0x30c0978019018b 0x48c08485d08187 0xd5c50082e5054e 0x1dbc02d8019024a) (w 0x7f400c80c50186 0x16e30a8019824a 0x1f4c2fa850d0295 0x1bc2061c10f0032)))))) (q (q (q (q (q (w 0x554384877d1176 0x1c7c0a8815302b2 0x2532062c11d0186 0x1bc0a6405b80b6) (w 0x42600c892a81a3 0x5840f889c1158d 0x240f481fd0eae 0x20c3788c8b010e)) (q (w 0x1c22091c0191142 0x3440a8815b020a 0x39c12586410bea 0xa941088acd0166) (w 0x64404186f11616 0x21c00480c50362 0x6643998c8b1142 0x310c43340c58246))) (q (q (w 0x39c00c85c70c86 0x48e5ec870881a3 0x1d5a092ca570edd 0x5840ad83e90246) (w 0x1adc3a941238de2 0x23a097c7590ea2 0x272c2bf41358366 0x56e00c82d704da)) (q (w 0xa1c0b6cb7b0b41 0x26242188cae830b 0x1f4c2fa89170296 0xbe440b41bb8032) (w 0x2edc21f86710cca 0x19d40a280790dce 0x44408982bd0da2 0xd6c65741118032)))) (q (q (q (w 0x28c088886701a6 0x16ca088c0190a5e 0x6ec088844109d6 0x1b1401d8773057a) (w 0x1dac38a80190bf2 0x11643ad8cfb0e96 0x44e1138c828223 0x116467d81bb0eb5)) (q (w 0x32bc67d89168377 0xec64941c78032 0x4440e3810f0146 0x43c08980a28223) (w 0x4460dd81110076 0x116a089cce519d1 0x330c5b541bb8106 0x28920e3c47108b2))) (q (q (w 0x7560dc84710b92 0x3244c541db9002 0x4440df810d0216 0x75450c803b1436) (w 0x172423885a108ea 0x42e14381c703b6 0xfe414380370219 0xec2e48a1b1196)) (q (w 0x6fe085847508e2 0x42c2e486691851 0x2882085c287037e 0x6fe59d84710b92) (w 0x3320e3c4711235 0xd542df806b000e 0x22bc3e641d593b2 0x21b20edc1af08b2))))) (q (q (q (q (w 0x2b2414d84e111a2 0x11b401d8459171a 0x2c5466b420988ea 0x83601d81d3023e) (w 0x8340ed80cd0411 0x11b408581d5058e 0x11d442581110076 0x165c0df85c9036a)) (q (w 0x33623881c70ac6 0x2e3406683531065 0x4440ea82c7041a 0x158c2cb884b036a) (w 0xec22c85c9038e 0x42c238847508da 0x23bc09d40cd837e 0x75422c829b03da))) (q (q (w 0x6bc585846d08ea 0x71e1aa81b50222 0x1f4c3368d6500c9 0x27440e383c111da) (w 0x6d446588730ac6 0x172442581bd035e 0x11c423a838508b2 0xec06681bf0216)) (q (w 0x158c0ea40cd8032 0x212c4658111058e 0xec2e481bf019a 0x42c238847508da) (w 0x11c40de88c4819b 0x6fe066803b0b92 0x6401d83e70e95 0x232c1fc85bf121a)))) (q (q (q (w 0x11b40df82f3058e 0x97c085847108ea 0x2daa085c03b0b92 0x6bc0da88c51666) (w 0x3342388459037a 0x212c085803b0b92 0x42e23a84710b92 0x172423884751095)) (q (w 0x71e00c87d2837f 0x12542548aa9060d 0x1920eac4590b92 0x1f4c33681db987a) (w 0x6bc0da81d512b6 0x28b408589d1037a 0xe1401d85c9019a 0x1f22066c01908e2))) (q (q (w 0x64433410b8032 0x11c40668cb483ab 0x307c03242098b92 0x6cc22c81ed00de) (w 0x12b41c2810b03e2 0x172423880cd0b42 0x643e9866d13a2 0x168453782090eda)) (q (w 0x1962e48471019a 0xda2085c1df09e9 0x1a94336806d00b2 0x12b41c285f90fa6) (w 0x168426081bf13a2 0x8242e48471019a 0x19202cc01908b2 0x11c4066859f0cd2))))))) (q (q (q (q (q (q (w 0x1b6202cc0590b92 0x1cea032c16102ba 0x1b943b6806d8d86 0x234401d874b0ee6) (w 0x6fe00c8cf2819b 0x6bc09184a91a01 0x172443c82df037a 0x6fc140805908ea)) (q (w 0x101c20182f705f6 0x1b4433a845913a2 0x1ca2091c019019a 0xf242a482110faa) (w 0x15b40178caf0246 0x172401d8059019a 0x3340bc801904be 0x11d40bc412388ea))) (q (q (w 0xbdc35d4209819a 0x6f40d78bef0952 0x83601785c90502 0x822117c2490e51) (w 0x19d40918495041a 0x6402c80cd0da2 0xecc45282e68413 0x172412f822f0322)) (q (w 0x32bc36885f113a2 0xe14066802f0412 0x128c065420d8032 0xbac0f8851b095a) (w 0x8241a4876d041a 0x17e436886a50d22 0x1641c284590b92 0x334468886d13a2)))) (q (q (q (w 0x64091803b08ea 0x33600c89c88197 0x19440728c250d8d 0x3343b885f919e6) (w 0xbc3a58019055e 0x1dcc372802f027e 0x1d6c22c803b00b2 0x1f4a066c73b08b2)) (q (w 0x340a091c0190286 0x5843a581438416 0x2dac3ad80750246 0x1b9406684590196) (w 0x176102805c8197 0x1dba066c0190ff9 0xc7c38a42099226 0x644338155027e))) (q (q (w 0x32c23a8075195e 0x17aa105c9d10dca 0x26241b3818f009a 0x7cc07080e51452) (w 0x219c32885f50cda 0x1d42fc87d30086 0x1dcc372813f0032 0xa241c2803b0ee2)) (q (w 0x2744105802f0196 0x82c017874b00b2 0x23fc4b8876a8087 0xe1422c84ad0197) (w 0xef43b6803b0ee6 0x12bc06540e18086 0x1db407084a30ed2 0x11642e487710ee6))))) (q (q (q (q (w 0xef402c83850076 0xd0449740cb8086 0x17b4333832f13e2 0xd941b4804900f2) (w 0x38600c87d30cda 0x7c416789ab0e95 0x8d45ea85190b5e 0x3841fe88e904be)) (q (w 0x154429a8537079e 0x1ab458084910ede 0x1a9435c86c50d22 0x1dcc3b685f90da2) (w 0x2cec1ec84890ee2 0x10c1de89d10196 0x133401d838500b2 0x9ec5e540e18032))) (q (q (w 0x4b415c8170841b 0x8e44948be5118e 0x359c2ac8617114e 0xcac0e187bf0cca) (w 0x13440f881d7065a 0x17d434d84b5099e 0x26a435286b90d8a 0x1f4c36988ff09ce)) (q (w 0x11743b8876b0bf2 0x2cec1ec84890116 0x16402189d10196 0x1db400c80e1070a) (w 0xec3b98043077a 0x86c1308bb08087 0x32e13d8c4480b3 0x1dba070c83b0edd)))) (q (q (q (w 0x15bc3b7412d8aee 0x8be2a3876e82e3 0x1dba11cc5450edd 0x12443b742778a92) (w 0xa4e3f2876e8523 0x1dba158c52f092d 0x6416e42bd8a86 0xb5e00c82d68593)) (q (w 0x11a2118c52f0461 0x15843b742dd8032 0xb8600c858a85bf 0x161a17cc0190b19) (w 0x642c442ff8032 0xc8e29783d6860f 0x1452197c0190a31 0x642d643418032))) (q (q (w 0xd2e00c85b28693 0x16ba1a8c0190a2d 0x6423343558032 0xd6e00c85b086af) (w 0x15ea1b2c5750edd 0x89c3b743698a5e 0xdce2b1876e844f 0x1dba115c22b0edd)) (q (w 0x6416c42298452 0xdd600c851a85b3 0x1dba1c5c0190c7d 0x14bc24a43a7931e) (w 0xed6297889e8767 0x23aa1e0c52f1189 0x188c3b743d38032 0xf6600c87d487af)))))) (q (q (q (q (q (w 0x24da1f3c8df0edd 0x25ac3b743e98032 0x101e00c85f887fb 0x171a217c01911cd) (w 0x6436844318032 0x112e00c8924887f 0x1dba233c0190da5 0x6448b44698d92)) (q (w 0x11c64f5876e88db 0x278a23ac6890edd 0x2a9c3b744798a5e 0x976297825c8923) (w 0x1dba24ac0190f75 0x14bc4f344979586 0x129e297859a8947 0x1dba25ac0190f81))) (q (q (w 0x6429a44cf957a 0x1376581876e89af 0x1dba270c8390edd 0x1ebc3b7450d975a) (w 0x144600c87b68a1f 0x1dba28acbbb0edd 0x14bc5304517941a 0x146e00c88c68a33)) (q (w 0x1dba291c52f1501 0x2fb43b745259772 0x14f600c89408a6b 0xdaa2a1c01917f5) (w 0x64365436b8032 0x151e61c876e8a8b 0x29da2a4ca930edd 0x6464e454b8032)))) (q (q (q (w 0x158600c88228ab3 0x333a2b1c52f1455 0x26743b745658032 0x15d600c8cc08adf) (w 0x5ca2bbc0190d65 0x14bc2b541738a5e 0x15ee00c87b48ad7 0x20322bfc0190dc5)) (q (w 0x10dc3b745838032 0x161e501876e886f 0x20fa2c4c0191881 0x23543b7458b8a5e) (w 0x165e2978c7a8b1b 0x1dba2cdc0191335 0xdec3b7459d91f6 0x167e366876e86f7))) (q (q (w 0x250a063c019018d 0x6462645ad8032 0x91600c82448b5f 0x24b2006c0190019) (w 0x643d445b18032 0x16e600c8c768b67 0x35ba2dfc0191081 0x6436a45c78032)) (q (w 0xf0e1e1876e8b9b 0x147a2e7c0190fb9 0x14bc5ee451f8a5e 0x9e613c876e8ba3) (w 0xb9a15ac0190569 0x19f43b742e78032 0x176e520876e8baf 0x26ca2fcc0191909))))) (q (q (q (q (w 0x6409e45ff8032 0x2de00c80b6827b 0x1192307c0191341 0x6445844658032) (w 0x1856418876e8c23 0x1dba30bc019111d 0x6448e425784ae 0x27e00c809e8c47)) (q (w 0xd66297801906b1 0x13fa0d1c1a30edd 0x6421344ff8032 0xfde00c83f6884f) (w 0x128210cc2190edd 0x6419244a18032 0x13de00c84f6864b 0xe5a297c0190b31))) (q (q (w 0x643f043978032 0x6600c86ce8b33 0x1dba31ec7c50edd 0x329c37041118222) (w 0x120410584868c7f 0x19063eb87428417 0x1b12325c4cf15f9 0x9942ff465b880e)) (q (w 0x119c2458c1c8cbf 0x1a6c21584d08ccf 0x10443b8442b88ce 0x12bc57c46698ece) (w 0x1a2603788768cfb 0x147a34fc39b1779 0xf62359c7250436 0x10a45f746c38436)))) (q (q (q (w 0x1b2635b87308d8f 0xb5e16b84070ca1 0x4ce4818133090d 0x25404c8069036a) (w 0x84413b4037806e 0x2561e4823880d3 0x75204cc17b1865 0x2fbc08446cb97de)) (q (w 0x1b3e46b8c0a8d9b 0x82a368c2af0bfd 0x20941aa420b95ba 0x29f410546d38ca6) (w 0x82e22c817d1a62 0x20c0f681b317e5 0x1b562cc87708367 0x1ac434b8be307bd))) (q (q (w 0x1b5e130861b0bde 0x99c18387ad05b1 0x17cc21986108dc7 0x1dd2308c4670a22) (w 0x248c22146e7935e 0x1dbe1628c068e23 0x1e0e38a81530dfd 0x1e0c227876f1505)) (q (w 0x1dbc0a8893e8edf 0x1dba3c1c6ef151a 0x1e2e3c1803b16a2 0x1dbc3c589230fb1) (w 0x2d42a6476f8f06 0x2d61fc898d019e 0x135a034c54f00d1 0x23a2067c3cb07ca))))))))) (q (q (q (q (q (q (q (q (w 0xfe63b9877104d2 0x32fc56281cf0561 0xac45ca4783836a 0x744158478b8ace) (w 0xb62255c0090956 0x290c0e3479184ce 0x4be09787568f33 0x15c44228a170125)) (q (w 0xbc425f83c08f43 0x215c45c87588783 0x196e32d88b2897f 0x1ea63c887f90b7d) (w 0xd023d6c4e70ccd 0x97c2e747af870a 0x1ed620482fe8b9f 0x144a3dbc1390081))) (q (q (w 0xcba3dcc2670822 0x257a3ddc39f03f2 0x34c6b647c184be 0xc8c1eb47c380de) (w 0x54409d8a8c8f8b 0x2d9409d881c8f93 0x328c035883d031a 0x15c13780211966)) (q (w 0xbc1e480d301de 0xf541f682f3161a 0x15e05d8323025a 0x15c077c0ed0011) (w 0x2acc04c40578176 0x2a0c68b806508b2 0xbb402b80ef0176 0x328a02bc02f0176)))) (q (q (q (w 0xe6443740ef810a 0x116405d83d501de 0x124c2a340ef80ae 0x3bc1be413b84a2) (w 0x7ba077c057010a 0xcd403188550276 0x4b402b808501de 0x11b202bc0bb0646)) (q (w 0x15c3e240638146 0x5943a940578176 0x34c1e48798810b 0x1e6a02bc05705ee) (w 0x16643ab40ef9a36 0x215c39b412d8e9a 0x1164437413b897e 0xea20c6c37d0706))) (q (q (w 0x6d43e4810d02ee 0x2cf4290812700d6 0x17d400e800301a6 0xce429883ed038e) (w 0x84001818d05e6 0x2c341ea80f50052 0x15c07880bb1566 0x148426d856e803b)) (q (w 0x741e38881192e 0x9c001818d0672 0x15c07a80210052 0xfac17982f10646) (w 0x2cf200ec0bb07aa 0x15c07a801d0402 0x5c42ed401d8176 0x3d464a801c804f))))) (q (q (q (q (w 0x191200ec0570176 0x1dcc21c873b062a 0x12541f086e50bea 0x1bfa014c511038e) (w 0x1544077405782be 0x172035c30705f2 0x17610282e90582 0xf6c055899f07a1)) (q (w 0x1e417d85b10f32 0x2ee0ea846d008a 0x17fc2a283e51825 0x2422078c9290cb6) (w 0x55c07380c70f46 0x7c415383ae81eb 0x49e13382c90f22 0xa9c2288c5f0dc5))) (q (q (w 0x149c1d78d3d095a 0x5842cd418d89f6 0xc8e348843e8583 0x11d21bec03b0ef5) (w 0x236424983838922 0x172a1ccc59f05be 0xab462b43af8076 0xb2423e814c878f)) (q (w 0x11fa1e8c6590f96 0xff21f5c03b0b6a 0x1c1ea83eb12b6 0xc0418c833708ea) (w 0x1524070836505ea 0x8241488ae704ae 0x141c456895c800f 0x2b9c12b854901c2)))) (q (q (q (w 0x1c23482f10412 0xd941d7829106ca 0xc0419882f4800f 0xff42ca850e81c3) (w 0xa441b28b5b0472 0x256a12bc37d0412 0xff212bc2570522 0xbbc12bc25716b6)) (q (w 0x82414880e112ee 0x11fa070c47106fa 0x11a44bb845906da 0x11c407082f30922) (w 0x386104829106ca 0x22b417884bd0a1d 0x13641be82f3092e 0x1244234800701c2))) (q (q (w 0x822178c3650522 0x95e178837d04ae 0xc7424b81ad1629 0xa441b282ef13fa) (w 0x38426c837d0412 0xdfa0d6c2f1000e 0x6b412b845903ca 0xbc400380e109b2)) (q (w 0x1294260856c800f 0xbc4003836508ea 0x482003c29106fa 0xbdc1f440e1886e) (w 0x7960ce834e835b 0xb62104cb0b0a29 0x1eca12bc1490f46 0x7e416042098412)))))) (q (q (q (q (q (w 0x11745b289448523 0x14d40dc88008583 0xbc6017827d058e 0xe7c24a840f0051) (w 0xb1467386e502c6 0x1bc4b040298506 0xb340ea82df04be 0xa43a587ed058e)) (q (w 0x71c2fa8cd50e2a 0xa241788729195e 0x2dec29a40298b92 0x1d2c615825f0106) (w 0xa9c014873b0162 0xe7c21986e50b82 0xb7c22d849507a6 0x176c204863d0ece))) (q (q (w 0x1bc43540298b92 0x6e45bd8b4105bf 0xbc62e485a1074e 0x30ac2ef82610d3d) (w 0x1d2c6518cb10e52 0x33dc21a8ce70106 0x12541e987150736 0x1dcc178840915e2)) (q (w 0x101c34186510052 0x117422d81c70bea 0xbce6b584028053 0x16c417b8b730ed1) (w 0x10a437f80db080a 0x1d9c4e882f10812 0x17d421f86750052 0x32bc1e84029838e)))) (q (q (q (w 0xa0c13e81af0e96 0xa6218802904be 0x92c5fc804512a5 0x1f2c321894d14a2) (w 0xae415d80a085e3 0x3ec1238773055e 0x1814321839913ca 0xbdc3458b730cb2)) (q (w 0x104c42780dd05ba 0x1d9c16a86ff08e6 0x1ca41c2804306a6 0x80440086770a4e) (w 0x1db45e284c70e96 0x1fb2014c5c90052 0x10c3b381511a72 0x3ee0ae86fe8143))) (q (q (w 0x132c54f43018e96 0x44421485a1090e 0x28469582870b92 0xa40a88d350602) (w 0x2860a88d348053 0x1960328a3f0df5 0x7b2143c5b11805 0x1bc0b6431992b2)) (q (w 0x17241c1416d8812 0xcde13286d0863b 0x1cc4376816f1809 0x3ba1a7c7930ea6) (w 0xe7c4c886171352 0x1a1c372845d02de 0x1d2c2188659038e 0x35dc1bb84d482df))))) (q (q (q (q (w 0xc3c17f4353964e 0xbe21b2c4b30936 0xc8c24e436d895e 0x17242e785fe8647) (w 0xb7620982dc86fb 0xdfe592888b0945 0x4d613e813516a5 0x9f6528806f1aed)) (q (w 0x12521c1c0e707b1 0x17aa1b0c5cd06c2 0x257c1258bfd0326 0x17241e0439981ce) (w 0xebe600841e874f 0xf062428adb0901 0x11b21d7c177075e 0x11644f643d581a6))) (q (q (w 0xff617b84b087db 0xf62104c2090b19 0xe8a034c42f00d2 0xec6c643a38076) (w 0x107e09480a28827 0x18ba217c03b0d45 0x1c0462e44378076 0x11a655d849288a3)) (q (w 0xb220c4c5090311 0x6ac12e447184be 0x8cc546425d8af2 0x4542a542338fbe) (w 0xb640fc8ca688eb 0x125e21886590a8a 0x33224ec5af0f1d 0x22e1c8808b19fa)))) (q (q (q (w 0xf640e38533137d 0x33613480dd0c1e 0x129618683431ad5 0xb741e980450026) (w 0x1a0c0af87eb129a 0x37420185f5080e 0x91a16ec1c70cf2 0x91e13382e10a66)) (q (w 0x151a170c36103a9 0x9460c88251096a 0x32540e3866d00cd 0x6f4254852b13a2) (w 0x8c0128bc1036a 0xd8602185c900de 0xbc180833b0b35 0x12bc0b3870a8953))) (q (q (w 0xb5c19e8c0302ba 0x1ae435286510592 0x1d5a0b3c33b080e 0x59c3a786fb0062) (w 0x1b820b3c02f0eda 0x5fe3a7875302fe 0xd8412f83cd02cd 0x9c43b841678076)) (q (w 0xd843e784a90dfe 0x59e017874b02ce 0x19442ee83cd0601 0x1cec3b682af080e) (w 0x59c01d802f0ee6 0xd841d8416785da 0xaec2f3416782ce 0x101c3288a290a8a))))))) (q (q (q (q (q (q (w 0xb5e1b08ca48593 0x172459e85970051 0x2c120b3c2d702ce 0x27bc4a585210562) (w 0x59c2e487830356 0x145c13c88f485af 0x6ae16b81670356 0x1a4c4e880af0ed9)) (q (w 0x6ac249821908ce 0x2ad20cfc167033e 0x80443a42d780fe 0x17240cf83b11782) (w 0xecc13c419f8076 0x6940cf8b250f9a 0xc22c81670356 0xc5c38b2482cf))) (q (q (w 0x1a0cfc08702ce 0x1b620d5c00504ba 0x166c0fc81d501b6 0x9ec032876d0e96) (w 0x1bc0178b9104be 0x1401081a500fe 0x289c39d425d833e 0x1d2c20386510ee6)) (q (w 0x2e4412f827b00ca 0xecc12e8609005e 0x21c03f81a5000a 0xf5c010819f0356) (w 0x6d45c8402182ce 0x69401087cd03da 0x13fc0a4419f800a 0x5264ea82ab0e16)))) (q (q (q (w 0x6ae17d8a111921 0x166c0a48a850cdd 0x19443e582ed0a8a 0x59c00584070862) (w 0x3b406981ed03e2 0x69401087cd033e 0x52407d82ec8293 0x19207dc19f01da)) (q (w 0x5020a4c02f1946 0x151415385c10a9e 0x113c20386b905da 0x15cc0a48063005e) (w 0x3b407d81670b96 0x67c0f681f101a6 0x860d280210f9a 0x1ec4503854f0129))) (q (q (w 0x3ee1968a58812b 0x5743bc8c350e0d 0x1d4c07c81e702ca 0x14f4121846c81f3) (w 0x67e023862c8293 0x9763b182690df9 0x1cda13cc1630dd9 0x5943ac433b82ca)) (q (w 0xd8621980fc867b 0xec617d841107d1 0xdaa1e6c2030a81 0x364410436b85f6) (w 0x144206cc21b04d2 0x19b41c38367067e 0x7fc0f644a9838e 0x12ce60286e08963))))) (q (q (q (q (w 0x301415482ab03f5 0x40c3ef44bd8f22 0x12fe15f8b068207 0x1cf2260c54f06a9) (w 0xcf43bf433b8676 0x131e5f48574867b 0x1b0a265c1570e1d 0x203a168c57505a2)) (q (w 0x4e226cc27105da 0x7741a544db84de 0xd041a8818f08c2 0x155c5058a090c56) (w 0x118c2d3834086a3 0x98c17f83510736 0x15ec41286a50d72 0x98e208844b080e))) (q (q (w 0x1c121a8c9231a21 0x1baa1a8c35102be 0x72a0b1c35102c6 0x1e454c41cb8bd6) (w 0xb7616e83e886a3 0x118600880130969 0x12e025804d0b71 0x23d2231c21b0495)) (q (w 0x2dc0378b81035e 0x1bfc06d85c903aa 0x17244258a828a0f 0x141c0a88b650812) (w 0x640bd8c308a0f 0x1d2c03a873b0dca 0x36c0ea83a90eb6 0xbc22c80430b92)))) (q (q (q (w 0x1b1432881c70bea 0xec2048773080e 0x102409a85070c16 0xc6200cc6ff0c16) (w 0x19cc37280b703fe 0x17240ea806f0eb6 0x10240e385f508b2 0x141c00c8bef0c16)) (q (w 0x212c3a540198dfe 0x10240ae81510b92 0x6637f80190c16 0x27d205bc0bb0ed1) (w 0x15445cf83198686 0x1cec1e5830d0582 0xc943b381410ee2 0x6420184050e96))) (q (q (w 0x1ae40e386790bea 0xb0601780db080e 0xf2e3b880cd0e51 0xf2a160c0190582) (w 0x641608a83005e 0x141e022800c8583 0x1dc41fa827111c6 0xbc06d80190e96)) (q (w 0x19440e385f50c06 0x641e583f5880e 0x2c41fc87288a1f 0xb042878a83005e) (w 0x15741e942c18032 0x153c1e4852487f3 0x19ec35f89b70a36 0x143e13882270b66)))))) (q (q (q (q (q (w 0x19440ee807909fd 0x166c2ff81d508da 0xfd228ac271080e 0x1ca21fac02f1506) (w 0xb761fa801905ba 0x17240e385d500d1 0x200c3d1827c8a37 0x9a406e851a8a4b)) (q (w 0x6416e877d0e56 0x146a160c3f50582 0x15440a042dd84d2 0x101c01787730d72) (w 0x2e4c3b941418796 0xec0a043cb8d7e 0x50600c82c10ee2 0x17e02f8287163d))) (q (q (w 0x1cea143c2dd0e51 0x1d6c3a585150a1e 0x146c39442dd88b2 0x1dc426c82dd07eb) (w 0xb7616081410032 0x214a26cc4d90ee1 0x19e4256840505ee 0x13641fa81c70af6)) (q (w 0x50422c82dd00be 0x36c00c82c10ee2 0x1dc40a082868583 0xb040178bef0032) (w 0x91c20141418dfe 0x91e3d585f10cea 0xbca025c04b0295 0xc3400980450686)))) (q (q (q (w 0x11b40ea83d30cf2 0xc943b381c70b9a 0xf4c2528494850f 0x11b40ea80450026) (w 0xb060e386790806 0x23e0d3808f1831 0x1d6c0068d0904be 0x17d433c8651008a)) (q (w 0x11b40ea84590c06 0x1d2c14381c7080e 0x6406d81410b92 0x17d43288506801b) (w 0x11b40ea84730c06 0x1d2c39481c7080e 0x3600c80db001a 0x19e43ae82c10809))) (q (q (w 0x1dd206dc1c70b62 0x36e06d875f05c2 0x3600680290281 0xb061e881910491) (w 0xb7659383771aed 0x1d72006c3010019 0x6414342e18b62 0xbce006802f17de)) (q (w 0x19d4180cd090eb5 0x376394843f01ba 0x19cc37282831445 0x504218875b0f96) (w 0xbc1798bef08b2 0x44c22142f3801a 0x44e179800d0282 0xec00685230281))))) (q (q (q (q (w 0x44c22c80dd0226 0xa4006802f0032 0xdaa006c6ff0282 0x184c03b814b009a) (w 0x1fec4f8838d140e 0x125407287cb0cea 0x10c421f846707a6 0x2200cc2fb0b62)) (q (w 0x1bc12f885b10d2 0x342e4814d07a2 0x27bc07584aa81bb 0x1bc12f885500aa) (w 0x342e4814d07a2 0x34c2294055834e 0x114c006405580aa 0x19a414380d3195e))) (q (q (w 0x172413f808e81cb 0x18a2047c0e5001a 0x44089c1970bd6 0x342048a5c8283) (w 0xbdc5b942f381ca 0x32bc17980e50b9a 0x32bc143408f811e 0x166167805881cb)) (q (w 0x4642e342f397be 0x65c31385e500ee 0x10c4321821b0496 0x23e695808e832f) (w 0x342e4827b1831 0x1d2c1238770864b 0x29ec093877286d7 0xdac3b8874b0caa)))) (q (q (q (w 0x1ee43b6438d81ce 0x17dc1798a1487a3 0xc921fac6590c86 0x32c00643258332) (w 0x110e07384628197 0xe3c17d89f1145d 0xb540064463878a 0x39c1798d8685ab)) (q (w 0x19a41c68728894b 0x284c16a80cb0e76 0xb7404783b308b6 0xb5604783b308b6) (w 0x144a1c6c2dd0649 0x1dc43b6872904ce 0xb541c6874b0cd2 0xb5604783b308b6))) (q (q (w 0x754143825f02d9 0x1cec3948caf059a 0xe342e482d50e96 0x1d9c04783b308b6) (w 0x23c1d9845b05ba 0x3034482849e811f 0x734062416d85f6 0x28d425a42d58012)) (q (w 0x39c00c872685bb 0x1d7c2e987808033 0x153c1088358871b 0x104409a82d486b3) (w 0x34c07582870812 0xc9400684db17ce 0x23e3b3808f08b6 0xcb460680790cb9)))))))) (q (q (q (q (q (q (w 0xe3c23189f11422 0x4d61e282fb0f3a 0x1a5216ac3950c25 0x641c6438f8bc2) (w 0x1bc0c2401981b6 0x17d400685c914a2 0x19a439480db838e 0x39404781858812)) (q (w 0x14aa047cd2b011e 0x3961038ab512de 0xe3604784590f15 0x1b63b9806d0dc9) (w 0x71c21885f500a9 0x23c22c800d05da 0xc9422c84d480ab 0x23c02a83958766))) (q (q (w 0xec524832488c7 0x127e2e48bcc864b 0x1dac03782dd0dc9 0xb7617d81d5138e) (w 0x3416e80d317cd 0x71c2fa84630ed2 0x12ae04789d100aa 0x34057827f0ad5)) (q (w 0x1543b6843f0d22 0x118c04789d10076 0x94406e427f8956 0x17245f3876b01d6) (w 0x17d421882b1001a 0x34c3a582fb038e 0x1da40b3800d17ce 0x23c231805513a2)))) (q (q (q (w 0x25c30c405584fe 0x1bc1fa86df040e 0x271c394874b0ee6 0x10c00681d50752) (w 0x71c2fa84310076 0x1546578055011e 0x275402c8a26812f 0x112c32484070ca2)) (q (w 0x11641bf809681bb 0xe341d98055011e 0x32bc16e4097899a 0x71c2fa80970ed2) (w 0x11643ad838d00aa 0x37439d4097811e 0x1dcc394827d0e96 0x71c2fa803b099a))) (q (q (w 0x184a128c08f00aa 0x34fc3cc8af3062e 0x134c1b1835f0656 0x1b9427381070386) (w 0x271c03b80790ed6 0x1a9439480e714a2 0x112c34c8679080e 0x9443b681c70bea)) (q (w 0x15404b808f13a2 0x156047803b0ee6 0x25e04784590acd 0x2d02083c08f072a) (w 0x340d3827b03fe 0xc92128c055027e 0x23c08382510766 0x121c2a887b4820f))))) (q (q (q (q (w 0x258c54f8771095a 0x10c2e48b4b0f42 0x9fe15884590076 0x126c0c884ad01c9) (w 0x1da417d848b096a 0x19b420386b904fe 0x1dac21f8691038e 0x127a072c4590eb6)) (q (w 0x22ac5b4427f82ce 0x1da405782fb0916 0x1d6c072876d04a2 0x1dcc67d813f0ed6) (w 0x116401d800d020e 0x15421f869102a2 0x3f43b84107811e 0x10cc54f84e50126))) (q (q (w 0x3424204848713ba 0x5442e480970766 0x1ca407381c70cf2 0x10c01d81070ee6) (w 0x11643ad805519f6 0xe9c4c34093811e 0xec021800d0852 0x85454b8360812f)) (q (w 0x10244af8307090e 0xdac1338551081a 0x101c35c843f0ee2 0x1d2c07384310c86) (w 0xecc22689b8842b 0x8542148097090e 0x1dcc67d80930eda 0x116401d8043001a)))) (q (q (q (w 0x41c394808f02a2 0x28cc253409380aa 0x10a404b84870ed2 0x1d6c072876d042a) (w 0x1dcc67d813f0ed6 0x172408387290126 0x116401d8043001a 0x15421f869102a2)) (q (w 0x116413f4055811e 0x28c0fe8796811f 0xbc394873b195e 0x32049c17500aa) (w 0x60c69c40979ae6 0x41e4a6872881cb 0x60e00680e500a9 0x15210accaf08d9))) (q (q (w 0xf4a049c00d0126 0xbc04b8767030a 0x24d4596418580aa 0x25c04980b1030a) (w 0x1560c1800d00aa 0x3d2049c0a30429 0x1ca438a877104ce 0x3413d868481eb)) (q (w 0x1c54156837c8307 0x1d2c049873b0146 0x19a44c886e4830b 0x9ec1dd81ff0eda) (w 0x101c341800d0306 0x60e02a80290ece 0x16ac1cd869f02b5 0x15dc3f7823b07ca)))))) (q (q (q (q (q (w 0x1db43de85990b7e 0x1d9c3b487710cd2 0x194434186a50d72 0x32c6638407104a) (w 0x15da0adc0550306 0x56c3a541838822 0x94602a802882b7 0x3c43b5415b82b6)) (q (w 0x99c166427f855e 0xb0632182c085bb 0x17240f28379108d 0xc3400b8d6a83cb) (w 0x10144b282490a06 0x10e408c863b0d0e 0x95c328865707ee 0x99c1578a7b0f52))) (q (q (w 0x1cb42bb87328493 0xc341ee831884af 0x10144b285030b7e 0x924160867b0d16) (w 0x1cec3b8866904ce 0x1d2c3b38729195e 0xa40ad81850252 0x12bc131412980aa)) (q (w 0x4a6695812882b7 0x5d4094802f0125 0x4a404b8129001a 0x23d40758d7c8127) (w 0x69c137851707ce 0xf4a094c055001a 0x79422d41858cd2 0x6ee0dd84b0834f)))) (q (q (q (w 0x1dc43a583d10e51 0x69c0ce81bb0fbe 0xa4049845b0252 0x1854249412980aa) (w 0x9da0d3c0550432 0x20cc16580bf0b6e 0x204c00481a30526 0x73c6bb808706ee)) (q (w 0xccc02a85c90926 0x22f42db84dc817f 0x133c044822f1112 0x8045b180090456) (w 0x22602a83330b92 0x10b419c83210605 0x2d408689310922 0x62c1f9801d0472))) (q (q (w 0x21c64a8035036a 0x116c2e4800916c6 0x3402a809306a6 0xf244b28256803b) (w 0x19e422f876d0b4a 0x1b540c284dd0a9a 0x22400e822b038e 0x69c19980bf01c2)) (q (w 0x1542e4845b19f6 0x15401481290126 0xd63d981a2803b 0x2262498d77010e) (w 0xe7c2ac8b5d065d 0x2c4c34186a50c7e 0x2c8c2a78407069e 0x5bc3b640b583e2))))) (q (q (q (w 0x8044508297016a 0x2d8c0438c9503e2 0x17242a381030012 0xccc04483530052) (w 0x4a400e845b034e 0x137205ac0550126 0x2d4002822b0bae 0x116c01483330112)) (q (w 0x4a400e80550b92 0x61200ec7670126 0x2cb404b80550052 0x226049801d0162) (w 0x1d9a04bc9350019 0x24c00e80970112 0x226213809e803b 0x177c16c81f90c7d))) (q (q (w 0x225c1d886e68127 0x27e2af80e8812f 0x27440ea89d519a5 0x31d422981f101a6) (w 0x7402a8007001a 0x7401d877305da 0x2fe0ff8828816b 0x74003808f016a)) (w 0xb580aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(3,129208120254578),(6,1826968),(12,4868347825001918953369756634906656),(14,1835231),(16,129207717257351),(19,139104932790386),(20,16711934066),(23,1581239),(24,544997684231471129),(26,8670811974094732443762),(27,68009751919519816561598606),(29,16980386015),(31,10469253137),(32,8486502173637977514081),(33,15101321425),(37,10552019549200209526795),(40,702645112874147868),(41,66497856892333821558685842),(42,1826931),(43,10201341985),(44,777461105199535243267045515313),(45,3691249690),(46,1085496166010282144),(47,69520835551174243125567510),(48,999912929011916939),(49,102265050628118),(50,105563317993505),(51,12323506031602050916366),(52,609129972398562387859543089174),(53,931007081019835621766788350008),(54,1135009370343350337),(66,1080969471202172961),(68,20771621605576233811022315757700046900),(69,9297717516134766993425),(70,1581110),(71,1040455773837844663),(73,6490985149463174689204974150713376),(74,62480652995110302999604781916407660623),(75,569520125518096661711134580769),(76,1013431976445845649),(79,93695514408156616980840492),(80,16711688225),(81,12483526683),(87,108208011494538635434139727),(88,16980123835),(90,1040454121952829472),(91,1035890591759859734),(93,513466987670929430),(95,128658095685777),(96,16711925874),(97,11409776672),(98,1117006519592108152),(99,1441187618846343197),(101,16175063223),(102,544998782736457753),(103,63228496027733),(104,792726996596965408),(108,36574249060222102464053273),(109,1121518917257715744),(110,37783175091511413495488544),(114,15101075609),(119,1135043460572610649),(120,309521281802300121991927529504),(121,13577312604388663763017),(122,1116992773615525947),(124,1080985969245421601),(125,13355924648407215857675),(126,563016481593196636),(128,4462667441652123926058495919726737),(131,157242376847386),(132,9596829718),(133,4132561623149539917873),(136,1013432524591038578),(137,459388603676573702),(141,2139948428184489377798),(145,12214075406),(146,842266599142613106),(147,792358098593123057195991621664),(149,1630361895557537869),(150,9150593972434954092576),(151,623996742056138868812214173756),(153,4564057205539974486409964910911624),(154,479174403896110729694646514365172353138720),(155,547232368480420023590592848008),(156,1053956124741918855),(157,1135012671697158205),(158,13577312604387052888081),(159,12886081569),(160,459388603676614666),(161,1085491218207604769),(163,1117005966950203407),(164,2213875032562933694490),(173,37783396483986388672765985),(177,128649974784033),(179,123710024900743),(180,436884901942657053),(181,9335174030109896728768),(182,886466022326393432056432738318),(184,16712130674),(185,76171182108771461058199608),(186,12953297049),(188,12953518240),(191,100954161410910393748545600),(192,8634112156672665083962),(193,37481165033591828967596064),(196,7464550726651088202417856934846512),(198,5132046387853694033956232042569760),(199,27112407084),(203,284757039558888942532923899910),(207,477410150756737039),(208,8634112154473641828406),(209,8670811972445465002098),(213,846785747288899124062220148751),(214,13355384887),(217,132505044123793),(223,113259361599510),(227,428),(229,3910907925650737283078),(234,2147663886),(237,12323460965920439664719),(243,1080969473349779489),(253,504431748856512528),(260,842273747042017394),(261,75263934238195073376559248),(262,127005875388569),(266,12214075418),(267,11585073224685896048666),(268,124257364795506),(273,34456525915544701768908806),(274,113812339654689),(275,102816619585650),(276,100617327632498),(277,102816350888050),(280,100067571810419),(281,1085489568873054241),(286,1139543212648120507),(290,282284483509808785101831847968),(291,127243907144467898371072022),(294,113811735674913),(296,2040031),(300,8228076619823156764810),(302,9150512885651294593079),(311,113812004331655),(313,4427475312559356477464),(314,4427506839406015512600),(316,1080943082923106337),(318,1288158698594033696),(319,579393721745152975989081858080),(322,139103321989277),(323,123151208153110),(328,62126769504273),(329,842271545871089778),(344,15705333875),(346,14020088509751536082989),(347,4611951758295341178902),(350,135804921208946),(352,15975173132598267609110),(356,14315236417676849315872),(358,2398342472750273396758),(360,34759015656392787813941270),(362,68457574539831355788750216222407213062),(363,132502292406407),(364,1441187618913452064),(365,139103321661585),(366,4464404832252774842390),(367,157242377756704),(368,8265069143176409448470),(369,1117015865373171770),(371,126449206550542),(376,1072090530547068366416802660358),(377,6369444173131509765320504622063638),(380,1693419987324829752),(383,1693419988130267224),(384,1540357530223050774),(386,135255434215559),(387,1693419988130267192),(392,108816532174566936611143718),(393,517290344743233387603466977292448157933625),(394,14352854951277199802385),(397,8302030243050049241230),(398,1099002568859394162),(399,106115422748829),(401,57181517660198),(403,132507057856682),(409,13893066891),(411,4611978784842451255321),(413,1008911882129981473),(414,1135030264285593633),(416,1657386792527921232),(418,4575283480918904700972),(420,1711436585663037532),(421,1711436585126035516),(424,1842015682263474191),(425,129207784693947),(426,1711436585663037500),(427,1585320401323032608),(428,1103510567002726515),(429,1711436585662906428),(434,113652235457531251960594505),(436,1117028512710443123),(437,127248592964254636855189526),(438,13872496541113814548536),(440,132506655146191),(441,136905641074802),(442,1657386792259289136),(445,9150684067525970772082),(446,67404366244613519273361434),(449,3758546994),(452,13577366650333038239821),(453,29319845686869884164816910),(455,198463056855046),(459,309521583406421588864202440721),(460,767558189237436502995233816586),(462,999899733798363233),(465,1139534415279661201),(468,1288131758478589974),(471,1013431975841865881),(473,15436898419),(474,136355885293683),(476,9187491980680044454033),(479,139104932995265),(480,8302034751047723122845),(481,1099002568859426930),(482,12987016787981905813536),(483,1414166021082071069),(485,15939121853319321419801),(486,123708011323534),(489,53332488683552),(490,10133700634),(491,14899667058),(492,30790016974870),(495,921139219441970303187357696050),(499,842273746773524594),(500,5906153527),(501,9335156013512968044752),(502,1013430876330262673),(503,1085495068377948360),(504,138555110105305),(508,76469022639588679740751904),(509,1396182409300860978),(510,1013423729370464327),(511,7084391982655930638369),(512,12618608887593540714578),(515,413),(521,1139534414742790297),(522,846779546565034118),(523,16643727385),(527,12482486299),(529,136903761952921),(530,129205569806478),(533,1035891143462445098),(535,1139543211977146528),(536,432),(539,1139534414273028249),(541,14027415695),(542,563003285104230429),(543,420),(545,1396179110363324454),(549,416),(552,9187564039927510597789),(554,1139543212715114672),(555,2535600817008984088950525611352096),(560,517972787932028935),(562,123323420671523352985853984),(563,424),(564,1085493969268900016),(566,2147696662),(567,1105936),(568,1441253589946597408),(569,105563317280823),(570,32989308600349),(572,9335169523761758806131),(574,11140472847),(586,53332220182560),(587,74960116079530312219459616),(590,5111746613537520787886677141176338),(592,123315045831708287037014048),(593,842273196212314227),(594,6369444173131509828374198208618528),(596,436892599731879950),(601,58033752548761223439843344),(602,517972787932479526),(603,8892344075503913009312),(605,9298244509318174605513),(606,792318199281050157393977278480),(607,1058452027854946461),(608,1711502556964683836),(609,626470204061668936626499461265),(611,702624767815409719),(613,837755296960430113),(618,129207784554683),(619,63779392733266),(622,9298276041112300175474),(624,1139547610090455154),(634,4132561623149539917868),(635,2250768520160596983833),(636,13429788193594314154028),(639,792301272364126090334858059782),(640,12987070844371908952093),(642,12618117938603604172822),(646,9298276030114566692978),(648,53332488618016),(649,36574175444400737622622240),(652,9335169525961721348211),(655,70730646814484620961644594),(656,129205166858375),(658,8670811923511693991968),(663,123617277250579846629040160),(669,9335174030111171772494),(671,1112523810350194843),(673,1441187618913443865),(674,35738154827808),(688,436892599463444502),(689,846779546498056307),(690,931005871798895159290219675704),(692,8634076139426088837262),(698,517946946456313882),(703,9150666050929243381857),(704,37783396411922745173442592),(705,9150621010532305518689),(707,846779544820039794),(708,130872492159033435205402646),(709,9335169526510873321587),(710,842273747041992818),(711,76473745681697816966865112),(716,66526963695648),(717,35737886392352),(718,1139547610090717298),(724,72846414743959527092715696),(726,517946396431958042),(727,32340979549721143034462226),(728,56630755057686),(732,58830449360938),(734,132505111232654),(735,1585333595798208544),(739,1745010702),(742,5906153494),(744,9335110970919087186035),(745,508960090113040416),(748,76472675203001665288863776),(750,96722588789153246367678496),(751,1441187618913386528),(753,132505044074641),(755,26038665260),(756,4206118886174890491922),(757,222652312666118),(758,224851335921670),(759,27447951404),(760,3449143),(761,3481969),(762,3514655),(763,3547451),(764,508942496047562769),(765,26374209580),(767,35738154893344),(768,126458870415393),(771,113811265994887),(772,1139543212648317134),(776,626455997486003321131781193760),(781,26911080492),(782,1121530463808848025),(783,3186987),(784,135255433986225),(785,53332488609809),(786,3285329),(792,4464621029226359218201),(793,3186995),(796,3350835),(799,9150449851753615007760),(800,8855301948774091194429),(801,3547447),(802,213310893555784),(803,3383611),(805,846779544618713202),(806,563016481593065532),(807,9335043359739870445593),(812,3547457),(813,563012083009683516),(815,292766964819165209),(816,222659225526348),(817,37783396497502685851615297),(818,224306009833544),(819,517973337956999210),(820,16644833369),(821,623988277804297944960393756820),(822,3514703),(823,9150422813657874776121),(827,16712081616),(828,3514711),(830,108203325485551235583762470),(832,309519768837001462063827255318),(835,3514721),(836,999912930017943567),(840,3449191),(841,3481959),(844,3416427),(845,3481963),(846,132506990485703),(847,34155733450810477121011761),(851,127005875159182),(852,36573880323514957748928556),(853,708119233924907908056098160646),(854,3449203),(857,579425458704555253046377447483),(859,4612231017211802509372),(861,1540367422203674646),(862,8892393622247848026321),(864,9335065933273478987933),(865,517946396499173398),(867,1121520016837492759),(868,594266229594006014790428229686),(869,100065758937102),(870,100065759846432),(871,614092314494034765634333835416),(873,1445724207648178236),(875,4126125166683064173642484422395012804478689324),(883,1035951072483262497),(887,123155772473377),(904,1008912429873242145),(938,1085491219483164848),(951,139103053250593),(957,15503966322),(968,11806461178467179749408),(972,5503500310),(975,8855365002463449587776),(978,8670811988389457379462),(979,562985690770702365),(981,3449209),(982,4612203994514123972650),(983,1657439569421631592),(984,13872496542763753201752),(985,102814874558598),(986,1693472765024043112),(987,579425459811472525947105648737),(988,4464621025926280831008),(989,13577312604388260847633),(991,378344154973241388),(992,170436717895730),(993,157240565883023),(995,544999334170386520),(997,3547423),(998,129205166981262),(1004,123158188490785),(1005,1441257446358351928),(1007,123158188392481),(1009,1020099166546597742856454406176),(1011,8302034746099316695182),(1015,544997684231733304),(1016,1139543212648317130),(1018,1139513522008596634),(1019,824246703007891591),(1021,3481935),(1025,11806974655895244832800),(1026,16175128746),(1031,1116998272919207993),(1032,1139534414675976345),(1034,1139534411521531982),(1035,12619095225768245116946),(1036,4464630018281725943833),(1042,3416445),(1054,16510623951),(1068,8486340029205837258813),(1070,13208413754460270542886),(1071,8634112177563386011744),(1072,102816149545099),(1080,8634076139426088599690),(1081,1135039612953886896),(1084,12953551008),(1085,234211371087118342),(1086,467996951341241270804879163528),(1087,9150639008432972570679),(1091,15637807274),(1092,132505379938511),(1093,129207784136843),(1094,129207784038539),(1096,1139543212648317098),(1099,1008919579114192929),(1100,8892384607900559597766),(1101,16712130787),(1104,1392782),(1106,12953370639),(1108,842273747645841542),(1110,1085491220020134095),(1111,113259563843727),(1113,14020088508102268911676),(1114,12282364046),(1115,13577366650333239574576),(1121,136904298930380),(1124,8634112159971199967296),(1126,9187491980133442781341),(1127,1139547611097522392),(1129,614088989948030818806362538136),(1133,1116994972370542650),(1136,224858517020733),(1140,563016481593032760),(1148,13356005721448725102666),(1150,106115489833113),(1151,563012083009781840),(1153,123709622419609),(1156,1288061931168702486),(1158,85772108693537),(1159,1139539913509298381),(1168,12987052816778052313120),(1172,563013732679901244),(1182,114852565094406983399596124),(1187,8486502187386772472008),(1188,132505111371936),(1190,157233854021658),(1192,13208413754460270772294),(1195,1035941176878358592),(1199,170428060852274),(1202,188022394601527),(1206,891425031574052344718489616454),(1210,9187586568370404130969),(1214,74961702850853658038632600),(1215,869297544366366874),(1216,927825094242934862),(1226,1117015865776078881),(1228,1013431975707648145),(1233,157239759601690),(1236,563012083009585200),(1238,9150512907648506642489),(1240,16711999710),(1245,1139544860908806301),(1246,96768433021074),(1250,15503966391),(1251,1288072926284922897),(1256,15101321294),(1258,562985691509030944),(1263,37783396483986388673036367),(1264,139104396075216),(1273,106115489833105),(1274,4575211411229903487004),(1275,9150449853955188408377),(1276,1630361895557636173),(1282,1085491220153868441),(1285,13577366650333038387277),(1287,1139544862318362829),(1297,123708011643025),(1299,11806479192865622130720),(1300,11806479223652350337056),(1304,274751466596818954),(1307,9150666030035837517881),(1316,1135039063265132731),(1317,1035951069798907937),(1318,1842034374364004401),(1320,157233854021646),(1327,130306356682952),(1330,9298240005718076661856),(1332,13356005721448724906026),(1337,12322933991431280402446),(1341,96718677800160054364004384),(1345,123158188458017),(1346,16711925943),(1347,121509860958346),(1349,1121532109519282346),(1350,105563586428961),(1352,129205167079578),(1354,13208413754460270772303),(1356,224854087524358),(1358,2877773149089082458118),(1359,123709890822301),(1362,132504104550566),(1365,132502560841870),(1366,129205234262170),(1369,14564352146),(1371,135255501365474),(1372,1085496715766096032),(1378,15503589546),(1379,103366643761299),(1385,11437499272096421175334),(1386,5903665253400881897533),(1391,126458401448070),(1392,13651644520637265666098),(1395,129207784546474),(1398,12282110091),(1399,113810863341714),(1402,12322934001327489499150),(1405,102815814008966),(1412,114856808354493026492186683),(1413,1515690),(1415,132502560841867),(1420,7600851285371643887750),(1422,138548934877277),(1423,8486430120988654436374),(1425,1139544862251368636),(1426,1058470171071963274),(1428,9113745542284175786150),(1429,9298172445125053251740),(1432,1013431976714305625),(1436,11409694855),(1437,123709286916241),(1440,1004403884255740070),(1443,13577348635934797389872),(1446,12987016787981905428497),(1458,136354475475033),(1461,1080981022584717456),(1467,4206132400272307486738),(1468,15637807246),(1469,1908878),(1470,8634076139426289926282),(1471,1135044011470176432),(1473,15033565217),(1474,128655344140454),(1477,11811479567),(1482,132506655146190),(1484,9298276032309361516649),(1485,477410151092281354),(1486,215507903242246),(1488,85772310077578),(1489,1085495068646301872),(1491,123708950913169),(1495,129758144512187),(1499,224852074258438),(1508,243222970133438470),(1511,15503728810),(1514,930968692939103469410059976756),(1516,123708011577497),(1519,11437499272096421175318),(1522,563013732679901276),(1523,122607828672662),(1527,12215058455),(1528,123154966257689),(1530,102266795671575),(1531,28455182449),(1532,170428060852262),(1538,544971292731113504),(1539,1008912432020783137),(1542,1504258905759932430),(1543,11812323463),(1544,1824026575072108616),(1546,1837537373954220104),(1554,213858971246598),(1556,9187586568371209437337),(1557,53330676514872),(1558,1085496716705767594),(1562,1013431972486389905),(1565,129207784562827),(1566,11812519951),(1572,213858702778378),(1575,224306882355276),(1580,9335174030110903509197),(1581,1139514622124163105),(1584,1013431976714248337),(1585,122607896027312),(1586,13872496542763753201720),(1587,265740968270192646),(1588,9187491980683266064544),(1589,9187491980683265704093),(1590,116010960470195),(1591,1139543212648169648),(1592,1013430876330533009),(1594,128655344197808),(1600,9150404801458388541468),(1604,824256599753539734),(1605,13892927627),(1607,160950038792278775602060804102),(1610,1187975),(1612,157239759790112),(1620,1103448436743397464),(1622,85771571175457),(1623,1490967),(1624,4612122918723365904445),(1635,3408064),(1638,1288061931168702478),(1640,85771571437601),(1644,16174735530),(1660,1085496165540487306),(1661,12886179873),(1665,10201727009),(1674,10469515297),(1675,105563586494497),(1676,1135012669683630113),(1681,71335294326891245175652529),(1682,86447494099214436525146126),(1685,15033958433),(1687,9335137998014946705584),(1689,927827295346475041),(1690,16711688352),(1691,131955220553809),(1692,12953321625),(1693,1053947876390813729),(1695,188028702883910),(1707,16174399623),(1710,1139543212648104124),(1711,4612194984015663063088),(1713,4132561623150680768561),(1720,12953518113),(1721,12953264161),(1723,15772115086),(1730,1396179110363332663),(1731,2914878330061172637728),(1732,23878683279861125979832335),(1735,1121532112740901034)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c16082670ee1 0x38639480e70862 0x2d602a8029016a 0x123c04a86610d19) (w 0x12bc4a883890912 0x1cfc3a3876d05f6 0xec02a85c90e8a 0x1dca04ac01d13a2)) (q (w 0x318a074c01d0076 0x275451381f104be 0x32c04a80e90e96 0x196435286b90d22) (w 0x10c4203843f0cf2 0x25626680b5038e 0x32e1148aed0011 0x6443b4816d00cd))) (q (q (w 0x97c12d875b028a 0x289c069837d03e2 0x1d2c0df82af13aa 0x10c432c84590b92) (w 0x7405a843f0d22 0x59c02a80ca80cf 0x172426e40cb803a 0x40e00e803b00aa)) (q (w 0x19b439d80cb00cd 0x124c08180e9038e 0x94407080b5012a 0x74072800c80cf) (w 0x832033c067012b 0x2d602a800d044e 0x7c44e384b3028d 0x6740f689d1006e)))) (q (q (q (w 0x7542fa806f0052 0x2d439480e7038e 0x5dc03384590086 0x15400e800d0222) (w 0x74c13d82588197 0x86411382090926 0x18fa070c055001a 0x8441ec89ad138e)) (q (w 0x9f4249803709ba 0x71c0ea85f500de 0x340bb84590086 0x444070872901ce) (w 0x7401d80cb00ce 0x11a201bc5c900aa 0x39600e80430402 0x3401b842901b5))) (q (q (w 0x7408880e10e52 0x254065806700aa 0x19e05a80e0806f 0x23c02a8007017d) (w 0x23e01b813f003a 0x1dcc25d8b090e75 0x4440218433153e 0x1546638825000e)) (q (w 0x19aa05ac01d0076 0xdec11680b3017a 0x10241f884030792 0x54401d8043090e) (w 0xdc00e80550222 0x19e40738007016a 0x7402a8729038e 0x23e04780550052))))) (q (q (q (q (w 0xf45a081b90651 0x10c006827b0332 0x7422c81670616 0x154088846b153e) (w 0x14a01ec01d011e 0xb1c5f380eb01fe 0x10c006803d090e 0x154088803702a2)) (q (w 0x1bc201ec01d0076 0x79c0b086e9152a 0xf0a029c03702fe 0xec02a84490ada) (w 0xfc418e40b5803a 0x4fa05ec0b5090e 0x10c2348037040e 0x4ca05fc08f003a))) (q (q (w 0xc2c04d8329037a 0x14c01c8c9503fe 0x3405a8489017e 0xdc0a884590086) (w 0x10fc34881c70cda 0x2a7c226846b011e 0x26e00e80550222 0xf243c2826700d1)) (q (w 0x10242008b1f0b62 0x10c2e4809b090e 0x71c33c815108b2 0xf439480e7011e) (w 0xf601b801d00aa 0xa401e89d10039 0x4fc01b403d80aa 0x7fc09b858680d3)))) (q (q (q (w 0x2a7c0348039192a 0xdc0a88043001a 0x15400e803d0222 0xa7408080688073) (w 0x18841f881e906f6 0x259417b83c9033a 0x121c204890307d2 0x544021800d0072)) (q (w 0x71c33c80070b92 0xf403387290076 0xdc00e80550222 0x19b43488052800f) (w 0x3600381c7087e 0x35dc64a807d0069 0xd4c24480e5001a 0xf402a801d0222))) (q (q (w 0x124c05e400d800e 0x54401d8043001a 0x15400e8111006e 0xa400e89d1000e) (w 0xf5c003c09500aa 0x34c03786a6801b 0x71c2fa846d0296 0xa600389c4803b)) (q (w 0x1ca41338caf0599 0x1d2c3b8873b138a 0x1dea01ac0071a56 0x28145f74037800e) (w 0x281437f40398fb6 0x1c3a58cfb02ba 0x99c01c82cc8077 0x10c432c80290e52)))))) (q (q (q (q (q (w 0x1cec3a587710076 0x1d1a01ac007006a 0xe63a289f711d2 0x88a01ec0070b95) (w 0xf640388073046e 0x10e2ff81d508da 0x1ca2029c2070365 0x1db43b380558f72)) (q (w 0x19e01a80290ee2 0x1b3a034c661031d 0x1b940bd83a305b6 0x170c2e084e5027a) (w 0xabc0518773089e 0x1cec2ee801d054e 0x1a9421886590eda 0x1b9200ec007080e))) (q (q (w 0x1dcc5f7807385b6 0x99c53d8bdf0522 0x1964321801d0e52 0x1cec3b8876d0862) (w 0x7601a80670eb6 0x1f60fc839f0fc5 0x1bfa047c2910ed9 0x20640bd8773102a)) (q (w 0x32bc17b80f50d02 0x23c37280830fce 0x1cec3b8872904ce 0x741ae802900ce) (w 0x34ac00ec007006a 0x4fc61a86fe806b 0x74033c15d19f6 0xdc3a58007006a)))) (q (q (q (w 0xd600380f8803b 0x23e1c3843906ad 0x361c0ea81f51b11 0x26e0738246812b) (w 0x1b6a05ac0e70599 0x39c16e40bd85b6 0x32e07386c2817f 0x119206dc0e70129)) (q (w 0x23c49086650832 0x242403b8c4881c3 0x3964fa8645199a 0x31a074c1c5051d) (w 0x194408a82ad0292 0x38c0a640c7880e 0x7541a8846c81d7 0x38c06f85ec81eb))) (q (q (w 0x1bc45a40f581ea 0x8d405385ae81f3 0x320408a83c71212 0x71c2fa813b0bfe) (w 0x2a72053c4310bee 0x19207fc0450152 0x1c0a883af07da 0x171c17e8c248203)) (q (w 0x7dc03a8a730bce 0xe1459d88b70dc2 0x2fdc3fd85f301ce 0x43600385828207) (w 0x1824086800319f1 0x1ca43b3801d0766 0x4a615684748223 0x4ce00e83b30c11))))) (q (q (q (q (w 0x1d431184a901c9 0x2b8425e89210aa6 0x1a0c32887710ed2 0x1ab40e385f5080e) (w 0x1d6c3b3821b087e 0x444099801d0e76 0x355a072c5090b4a 0x1d9c0208111810e)) (q (w 0x4ce39480070ee2 0x191c32881270ee1 0x632093c0a3052a 0x86c09387710402) (w 0x22440e1873b0266 0x49e072801d0766 0x4ce00387b70e89 0x4cc4fb82e307f1))) (q (q (w 0x39400e87450e7a 0x1edc3b84133824e 0x1c09380e5003a 0x1dc2072c7670e52) (w 0x2fe09980e5017e 0x1eda072c21b07f5 0x34dc2cc4127800e 0x5a44fa41338ee2)) (q (w 0xe6c13685530d3e 0x1db43b485130f62 0x166420885bf0686 0x1dc420386b90d06) (w 0x2fc2d28767003a 0x42c1aa40bf8e76 0xb5c04586f2826f 0x22e0038041073a)))) (q (q (q (w 0xd6c09ecd6306a9 0x154415789d51452 0x52639e877d0efe 0x16041aa84390215) (w 0x154415789d51452 0x101c36286510ee6 0x52426687710e76 0x2fc20386510d8a)) (q (w 0xc1a0a4c509099a 0x1b1420c841d0626 0x101c3e386a50d72 0x1d1c39f84af0aa2) (w 0x1cca0b3c7450e86 0x5a600380dd0afe 0x5b63b487c70ed9 0x5b20b7c0dd0e51))) (q (q (w 0x740b485510822 0x52400e81670ee6 0x2f520b4c0bf099a 0x17fc35c83e104da) (w 0xabc33184070c9a 0x1dfc2a887c7095e 0x1cf43be87750ef2 0x2fc00e814902d2)) (q (w 0x13ac1cb83a08293 0x38416480fd0a22 0x18e431986251822 0x14420b4c6350c6e) (w 0x32c420c86a90256 0x1e4401c83070576 0x5a4110823f04ce 0x28a41b28537015a))))))) (q (q (q (q (q (q (w 0x1ae434886ad0d32 0x331c28486590d0e 0x71c26b8407087e 0x6040b384310aa2) (w 0x1d143a087470e7e 0x49c04587648073 0x39439a408b8f0e 0x1e6c21886430116)) (q (w 0x7405f81490072 0x71427684d08117 0x10e4136813681cb 0x27542c085ff0d8a) (w 0x2e12093c2af080e 0x27540f88007073a 0x1cb41b287be826f 0x99c13682b50342))) (q (q (w 0x1b143488439086a 0x16042ff81270d72 0x15441578407087e 0x14240458771026e) (w 0x7405f81490072 0xcc076802c8117 0x9c43b2870b0102 0x10407782f90ba6)) (q (w 0xb60038b990f36 0xb439a826700d5 0x2544379819105ee 0x122c5cc807d0cfa) (w 0x1e1c3cd878f0f2a 0x10fc34884070d72 0x139c0798c14805b 0x1e343c988b30a5e)))) (q (q (q (w 0x101c36286a50f0a 0x1ae22b87888067 0x1e043df848b06c9 0x10d40ef806b0d6e) (w 0x28a42c083550872 0xabc4ea80330aa2 0x1ae43628691005a 0x22c203843f0ca2)) (q (w 0x52405f801d0072 0x27e41ee87be805b 0x19345148365056a 0x1ae436286910d32) (w 0x331c15784d70ca2 0x1dfc2a88407087e 0x1ddc39e877d0eea 0x2fc0a4802d10be))) (q (q (w 0x13e42dc402d803a 0x1ad41ef828b09a2 0xaa415585ef0d42 0x1342019c43f0d5a) (w 0x17fa01cc1c503be 0x17aa035c48b0066 0x52c2dc800f0092 0x87c146828b08da)) (q (w 0x17bc0c786b507be 0x71c2fa82a90556 0x1c0a024c43f0d5a 0x2060038719140a) (w 0xedc34e8381150d 0x34bc6ae85c303c6 0x22e00381d109f6 0x15140f886bd18dd))))) (q (q (q (q (w 0x1fc404582a709f6 0xb400e83b31122 0x17ac038814a8117 0xc5406b80d509fe) (w 0x2fe0c785e703f6 0x35637984090131 0x1c2c13880bf0b35 0x4ec15482ab140a)) (q (w 0x101c32887470a12 0x35e00381c70bea 0x349409480471735 0x9c43858a050e42) (w 0x35c2ff854504da 0x1c3a381c70bea 0xb43b884cd0116 0x3b60f88c748117))) (q (q (w 0x6542c280150b61 0x122c17d84b50936 0x22b456f8898802b 0x5437e83ab0272) (w 0x1bdc2fd844f0c4e 0x10fc34887050dea 0x1c5200ac0070102 0x1c00e8015140a)) (q (w 0xab4016826704e2 0x1ca200ac2ab0552 0x10fc2f88d8518ea 0x1dc400a859b03e2) (w 0x16ba00ac73b0116 0x3b439440ef843e 0x194400a85450f22 0x560458771080e)))) (q (q (q (w 0x4541e3821f0939 0x9c43858a050e42 0x17dc06b85ff04da 0x22c00a87470862) (w 0x560038771005a 0x2d1c1ba81e10689 0x22e257826d059e 0x35e13887070e06)) (q (w 0x3b62e881770d81 0x1902093c0070e32 0x35c09380ed0116 0x193a06bc007099a) (w 0x49e38c8703089e 0xc632080310de9 0x319409bc0bf0e0d 0xc422785c10a9e))) (q (q (w 0x101c35c8651024e 0xab415381c70bea 0xc62cd82ab0552 0x49e32082910179) (w 0x113c0bb8b310bb1 0xab406b8031024e 0xc600384070d4a 0x17d4094819f1999)) (q (w 0x13943d740d7838e 0x5ec23c84830273 0x35c028844f0746 0x12bc0fc81f50db2) (w 0x101c35287070e06 0x35e003827104da 0x2f638e81f90179 0x11c007821f0395)))))) (q (q (q (q (q (w 0x242466683c703ae 0x17dc0e385f50252 0x3b405e41298862 0x17fc2a280d70252) (w 0x543b884cd0062 0x1c39d802d003a 0x17143308ca88063 0x63c22784e509d2)) (q (w 0x1c1c3818051168e 0x5c5ce40518e0a 0x19f406bc5fb12a2 0x190442c871b0916) (w 0x99c21f869101db 0x1db425783748293 0x52420983850ed2 0x1a9413882cf00a2))) (q (q (w 0xaa415682a7080e 0x5ec26140518556 0x4e42e241498dd2 0x3194204854f08fe) (w 0xa440a484af0fde 0x3614076844f026e 0x101c35c86a50ca2 0x1a442f881c70bea)) (q (w 0xaa415682a7087e 0x1c028859b0556 0x10243f7876c81db 0x113c0bb84810ed2) (w 0xab402880ed024e 0xe406b4051800e 0x1c1c381848b0cfa 0x3bc09440d78e0a)))) (q (q (q (w 0x17dc05e8115078e 0x15142ff826d0862 0x108452f8478817b 0x5dc21b84130902) (w 0x9c406b80bd089e 0x17fc2a2879104da 0xb439d803100a2 0x101c32880150ee2)) (q (w 0x331c34c843f0d22 0x352018c007003a 0x4ec04581730522 0x1e543c384070d4a) (w 0x1c52028c007099a 0x4a438586f3186a 0x17fc2a2827103f2 0x1dc401684cd00a2))) (q (q (w 0xc43ca8747003a 0x2f22028c007002a 0xaac154801704ce 0x13a41a0408b8e8e) (w 0xc3c33240bd8256 0x5cc6328a4d07c6 0x1ae4154808b0b36 0x254433e8747080e)) (q (w 0x1a443c3878f0916 0x2f22045c795087e 0x15143c8826d03ea 0x5c05e808b0bfe) (w 0x1e3c245867d12a2 0x1e1c3ca8b9900a2 0x1a9434886990062 0x101c21f8cc70ca2))))) (q (q (q (q (w 0x5600a8771003a 0x1d407e833f06cd 0x1b7c1c2873909ca 0x2642958ba30a4e) (w 0x102420d84ad0d52 0xc1c09d82bb03e2 0x1be42ff859b11d2 0x1ae401685a50cde)) (q (w 0x28a42a881c70cda 0x1cfc00a84070ca2 0x42a00bc007003a 0x151432683550882) (w 0x5c502813b0e1e 0x154436285090b4a 0xb426687711452 0x1c00a84070ca2))) (q (q (w 0x275409e864c802f 0x15445148017055e 0x101c32886c50ee2 0x5e2668509002a) (w 0x2812018c6d305b1 0x9ac05f4051800e 0x45410b82728117 0x2814053871f047e)) (q (w 0x1a6401c808b0e12 0x17fc2fa86510bee 0x101c2458431198e 0x1e3415789d5038e) (w 0xb400e87850e8a 0x5c28480150b4a 0x13b430d408b800e 0x88409d863506aa)))) (q (q (q (w 0x16943378267140a 0x27e407e40bd800e 0xaec1ed86a909d6 0x2f42ff88e9060e) (w 0x1a645148537015a 0x194435c86c50d5a 0x101c21f8cc709ae 0x154439f87410302)) (q (w 0xd940678664815b 0x1c0c05ec48b0bde 0x1a4420386b90e0a 0x12b43da40bf887e) (w 0x33e003852d08fe 0x33340408c0d0e25 0x17d400e80a701f2 0xeac1c281c70cda))) (q (q (w 0x2fc27a80cf140a 0xd54272834703be 0x7c413682710866 0x17fc32686b90d8a) (w 0x14242d2840713aa 0x22c05682af0aa2 0x5400e802d002e 0x13c40344017800e)) (q (w 0x19443318a2909de 0x1d0c3e38407095e 0xbfa016c5510e7e 0x1e04285818f0cc2) (w 0xf845ea406983be 0x1ae403484f50f62 0x19341a385ff04da 0x101c362835503be)))))))) (q (q (q (q (q (q (q (w 0x27543b88551055e 0x139c05e878080d3 0xd541a381df00d2 0x1ae4362869104da) (w 0x10fc4ea85ff0c9a 0xb41578551080e 0x5400e80170ee2 0x10d435440158e96)) (q (w 0xaa40718c66802f 0x99c3c882cd03ba 0xb62038651180a 0x1dc4016800d0e51) (w 0x323a016c0150e76 0x1a66c3807703ea 0xb400a800d0429 0xb616d880e802b))) (q (q (w 0x1412040c4090fdd 0x2a45bb408b81ce 0x29e2ff83d90576 0x166200ac0150e95) (w 0x34ac00a40a98f3e 0x2b40338014815b 0x26c400ac74b000e 0x1c4d84067800e)) (q (w 0x19fc2548444815b 0x25407a83e1028a 0x1ca408c84950a22 0x1e40754095883e) (w 0x2f60038a8480f3 0x3743b940bf802a 0x182439d8729019f 0x52a06ac3b3099a)))) (q (q (q (w 0x1db403c8069012a 0x5bc69b875b0e52 0x35439d81c70bea 0x1a626680bf00ce) (w 0x5204accaf016d 0x1a600380690182 0x2b8429c83cf0731 0x86c24580fb0072)) (q (w 0x1d6c394876b1b0e 0x1ab42f8873b0ed2 0x19c6638699087e 0x1d6a01cc069017e) (w 0x19c01c8069812a 0x1e3a01cc767017e 0x1c060406781ba 0x2f7c12f8a22812b))) (q (q (w 0x2de21f85f1037e 0x11408b81410885 0x10fc0ea846d0be2 0x440cb40bf81ce) (w 0x11b4125875b022e 0x86c21f85f103aa 0x1cec01b849901ce 0x44c12540d5811a)) (q (w 0x4406bc21b022e 0x35c37c40eb808a 0x1aec2048013019a 0x19e40be83af0782) (w 0x11421f85f1038e 0x33600387710146 0x3343b38411050d 0x12640ea846d0ee2))))) (q (q (q (q (w 0x1252066c0e701aa 0x35600381d50d12 0x1c105817d0771 0x1c4d880cc81db) (w 0xdcc4ba40cd811a 0x1c066877a81df 0x2d940ba8716819b 0x3e64c0876281eb)) (q (w 0x9a45ef86430795 0xadc38a83af0dfe 0x1c073821b0ee6 0x36414280a281fb) (w 0x1d9c07e88110dfe 0x97c6b840d98ee2 0x10fc2f8873b17be 0x3f6017872901ce))) (q (q (w 0xeb418d40cd819a 0xeba085c08318e2 0x3b40514113800e 0x58c3bb4115805e) (w 0x1c066877a824f 0xf145a6807a819b 0x42f685fd182a 0x1ee06687688003)) (q (w 0x110c20780110001 0x1dcc657828714a2 0x1a0c08b81190eda 0x17c40e385f5080e) (w 0xbc394802f087e 0x754009885c8003 0x10fc34880e30326 0x2a6462784a08027)))) (q (q (q (w 0x1dc42578a0b0026 0x1a9403d876d0ee6 0x1c00080c1080e 0x2fba000c02f0e52) (w 0x184412f8bdf0502 0xb144f986e5073e 0xbc394876d0146 0x4e000843f0be2)) (q (w 0x3043b681830ee1 0x1ec00085a50026 0x72a000c767000e 0x16b406f804703b2) (w 0x16a007c00f0aea 0x601787290002 0x1d9c0008d7300ad 0x7545c5824a8003))) (q (q (w 0x86c073843f0be2 0x1252009c001040a 0x1bc2de83850cd2 0x4c07380c103aa) (w 0x4e0038001040a 0x232007c00f0295 0x1bf2009c7670026 0xa040d98b650b62)) (q (w 0x35c405086011706 0xbc39480e7040a 0x4066815f008f 0x6cc17040578026) (w 0xa0c5f8815301ea 0x39c1028d71008e 0x15c3ba802f0e52 0x1cec00080cd0026)))))) (q (q (q (q (q (w 0x4e0178bf48003 0x1dc0a5804d15e9 0x236c31886f8808f 0xea407683af0e8a) (w 0x1c8c39f80010026 0x33401781c70bea 0xf3436f4057800e 0x4c0ea89c700de)) (q (w 0x71c2fa80570e72 0x32ba009c7430002 0x44c0314057805e 0x422e80d880c7) (w 0x1dc08a846c80ef 0x1ca402b80130002 0x15c0314077805e 0x105c31840638002))) (q (q (w 0x1db43b487710dfe 0xbc06080630e52 0x18e0038077019a 0x401780b70e51) (w 0x4e009806300ae 0x1de3b480bb0eb5 0x15c009807b819a 0x3e41b6401380c6)) (q (w 0x1d843af876304ba 0xeac0be894880af 0x4c02d80010146 0x2da009c02f0e52) (w 0x1cec009800101ce 0x1ea02dc02f0e52 0x4e02d801301ce 0x16e1de820f096d)))) (q (q (q (w 0x4e01780130e51 0x4a031c3691079 0xebc01f407b81fa 0x42c0038d030dca) (w 0x1c02d403f82a2 0x1dc4040809880b7 0x1bc2e380a30ed2 0x288c12f83cd0eda)) (q (w 0xbc39480e70002 0x1c03d80c1019a 0x1ec69c8d0280f7 0x50a03dc01302a2) (w 0x4c0a8807b00b6 0x34e448640018002 0x1384636859c8027 0x1ee003848480b7))) (q (q (w 0x1202040c00708fd 0x1c4a3408d800e 0x2de00389988147 0x2df2060c0071655) (w 0x1c63040cd800e 0x3b60038c6a81b3 0x25f207ac0071869 0x1c46940f9800e)) (q (w 0x4560038d2281fb 0x21c2020c0070081 0x1c0304129800e 0x4ae00383b880c3) (w 0x31a209bc0070ad1 0x1c2284139800e 0x506003839c827b 0xf0204cc0070131))))) (q (q (q (q (w 0x1c1194143800e 0x1e00386c0828b 0x33ea0a4c4c505e9 0x52003c151000e) (w 0x15442b2415f8002 0x43a541638e8e 0x257c0c980fe82cf 0x1d0c148894d14a2)) (q (w 0x10c432187cb0e7e 0x190c5fc8d8501ff 0x1eea0b4c35d0862 0x319c3b68c4f09e6) (w 0x2a6454e8767050e 0x110c02281170022 0xd744a68a5101ce 0x5a4130873b022f))) (q (q (w 0x1f2c20386a502ce 0x9120b4c4310c86 0x25207fc74301fe 0xe20b4c15f02d2) (w 0x5a60b481670002 0x5b60b381650ecd 0x44633416982d2 0x5be5288443129a)) (q (w 0x98402c85450556 0x17dc32187cb016a 0x59c39d80598862 0x345a0bac4cd02e7) (w 0x10a44618065016e 0x40ba8007800e 0x57c04a816902be 0x179c612800e816f)))) (q (q (q (w 0xb340ee82a901c6 0x10c43e58c2b0b36 0x3c1308116801f 0x59c06e877f0072) (w 0x10c435287cb0c86 0x2dc2668001080e 0x33a08bc16d0e76 0x59c05b8169899a)) (q (w 0x4ac36f41758e76 0x5de0a884cb02c2 0x5ee0a888cd0201 0xabc263812b00d9) (w 0x401a81770ee6 0x59c0af8117016e 0x1cda036c17502a2 0x25205bc00102ee))) (q (q (w 0x14ea036c15f00da 0xecc0b4835d121e 0x1cec08bc15f00da 0x2540af416982ce) (w 0x454294416982d2 0x45627e83a50662 0x5c407781490b41 0x14c3ef41498846)) (q (w 0x5a6036800102d2 0x54439d81170e95 0x5a408a83ab0272 0x254000815f00da) (w 0xe439b411582be 0x33c0b341178002 0xecc30484cd022e 0x4695811500da))))))) (q (q (q (q (q (q (w 0x1d9406e8748819f 0x57c067809481bb 0x99427b8542819f 0x4e620386510e16) (w 0x10c42fb86430949 0x439d860901ba 0x1b41d98115099a 0x3760af809502ce)) (q (w 0x37406780b702bd 0x5a409d84c682d3 0x1b408a83b30c12 0x3740a8813d0002) (w 0x254036815f019e 0x400e806d82be 0x1d5c054874c819f 0xaac154809e8153))) (q (q (w 0x86c21886430bfe 0x33c056806c813f 0x33e000833a80db 0xf7a06ec17b0449) (w 0x1abc647848b01ca 0x309408c80d704c2 0x39c528894d12be 0x1a6421886430f96)) (q (w 0x10fc356821b0896 0x110c008876b01af 0x190c3e5816714a2 0x57c2be806d0862) (w 0x46416840118e76 0x39c4af839904ea 0x45610d84310c86 0x1a642a880e50aaa)))) (q (q (q (w 0x14e41e785370896 0x86c21f86ad0916 0x469580108233 0x5a615c8a308023) (w 0x31c38181130e31 0x35a0bac09f04ca 0x10c43e58a5108c2 0x5d40b9815f0afa)) (q (w 0x35e39d801102ce 0x35c3a580db0eb5 0x35e3b6873b0002 0x4400080070029) (w 0x27dc0b140db81ae 0x8fc05b80010e8a 0x35c00884070d72 0x37400a416381b6))) (q (q (w 0x64c43d41738002 0x14e42aa84b5079e 0x1acc4ab80e501f6 0x1d643a487511192) (w 0x112c34c823f0e9e 0x3ee21f86ad0436 0x34ec0b0812b0dd5 0x4643b4417582a2)) (q (w 0x3ec3b9817502ba 0x36c0b9815f0002 0x1b406b81630022 0x2944075894c8023) (w 0x7206bc44301ce 0x4405680110002 0x30a409d84c08023 0x97c13286f90226))))) (q (q (q (q (w 0x763a380010e6e 0x406780b70029 0x58409586f2816f 0x16a06dc1511a32) (w 0x124a075c011047e 0x1b40af80eb006e 0xf8c2ad40eb8022 0x23fa08ccbe507a6)) (q (w 0x32c41cd8495062e 0xae447086b50232 0x1cf40af857d01e2 0x3fa08cc0010e6e) (w 0x1b14273835d003a 0x101c08c815f02e2 0x1d0c3a380010e6e 0x3ac008806d0e82))) (q (q (w 0x7405d8738803b 0x76008873f01ce 0x13444a6804d02d1 0x7424c848d11f2) (w 0x1a640e385f509ce 0x3c4470868f0896 0x1d04008815f0afa 0x1d0c000873700da)) (q (w 0x7605b80eb0e8e 0x9fa026c0eb0ee5 0x440af876d0afa 0x1b400e8167009a) (w 0x984109895e809b 0x1de4532877f0112 0x49c218864302ca 0x57c2be8167009a)))) (q (q (q (w 0x74008806d01d6 0xacc219834a816f 0x2dac2148103011a 0x3b409584e700ca) (w 0x5443a887590e92 0x1b1c1ec40bb806a 0x10cc11d8213011a 0x139c1a589290112)) (q (w 0x2ec06d8175055e 0x57c2be80dd006a 0x467d8cc7104a 0x2dc00e8011047e) (w 0x1b4075804d02a2 0x6440f88b848023 0x13620883f8803b 0x10240d680e701a9))) (q (q (w 0x57c008803902d6 0x22639e80010e6e 0x27c035800f0eed 0x222007c44b0d32) (w 0x3a436b405980b2 0x17dc2458049016f 0x1ab410d86910862 0x2fc0444049887e)) (q (w 0x1b400780590092 0x442be85a50a12 0x1260b3808902be 0x1b4569801d0b35) (w 0x2da00ec4310c86 0x10c42fb848b0066 0x86c22586990d22 0x252019c43f0d5a)))))) (q (q (q (q (q (w 0x2ada024c15f0092 0x12e42b8806d0562 0x59a02cc01102be 0xa3a00ec73b003a) (w 0x186c0e2866703c2 0x232411d83df0d62 0x17dc3a8851f0e9e 0x22621f86ad0862)) (q (w 0xcc15582f30a89 0x1f2c07380d702de 0x98421885f70c86 0x7404480110a12) (w 0x57c2be873b0436 0x16c000806d0b4a 0x57c036823f0926 0x316446188ce803b))) (q (q (w 0x57c0088049003a 0x32c024c0cf003b 0x22401986e6816f 0x4024821b016e) (w 0x15f42d280110a12 0x74036812702be 0x12400080068093 0x124c02d815f003a)) (q (w 0x760af806d047e 0xfbc507404980b2 0x12401b405985de 0x1c4025401d803a) (w 0xf62024c4310f96 0x64c2f58c49043a 0x63c2f386970622 0xb6415c82bb11c2)))) (q (q (q (w 0x10fc34884070ca2 0xe640f987a68097 0x29441e784610d56 0x1f2c29b853901ce) (w 0x10fc35684310c86 0x11841c7405b8092 0x90c120814d0622 0x124025805b043a)) (q (w 0x142408b80530dbe 0x10fc34884310f96 0x1d04008815f0afa 0x1b40c080010e6e) (w 0x12600e87470e7e 0x5ba025c1f116fd 0x23243ac855501ca 0x190c3e587510a3e))) (q (q (w 0x86c22586990862 0x1944513800e80b7 0xcc3c3400f880e 0xcc02589d48067) (w 0x16c033800f0067 0x57c024857d0a12 0x40368011003a 0x289c035809e801f)) (q (w 0x112c34c84070ca2 0x33c00740338066 0x15541e781148093 0x39429b85390aa2) (w 0x1b9c541848b01ee 0x3c0938001067a 0x112c34c843f0d5a 0x12410d806d003a))))) (q (q (q (q (w 0x3ec0b9805a801f 0x7400780010e6e 0x15f4019404980da 0x19c008850902be) (w 0x1b400e873b0092 0x5140958d148067 0x3c008800102be 0x3e01981510092)) (q (w 0x7ec02180df0bd1 0x166c15c82bb0706 0x1944007850905b2 0x743a38737080e) (w 0x19da019c0110002 0x10e0b880ef1112 0x97c39b82650df2 0x54008800f0066))) (q (q (w 0x3c11f80690002 0x42024c0b50067 0x97c034800f0086 0x7411f81390092) (w 0xcc0b3815f001e 0x14a41a680a28087 0x11cc0a482ef074a 0x44000803904be)) (q (w 0x289c4ea81f1001e 0x10c01984070ca2 0x1c82007c16702be 0x1bfa01cc13900a2) (w 0xe419b871500a2 0x59c00e8011018e 0x5b4007c00f0066 0x33ec09e8014803b)))) (q (q (q (w 0x3c0a880110002 0x1ca40af80ad003a 0x405e815e8003 0x4a406683088003) (w 0x461da83ea801f 0xb5a00acab3004d 0x166200ec0410282 0x19e418040278722)) (q (w 0xa240004033838e 0x10e05880008073 0x622024c3690079 0x7bc0f4808303e2) (w 0x2025c67d0322 0xa4c0004051839e 0x19e14e800080b7 0x2035c2990001))) (q (q (w 0xafc000406d823e 0x22608e800080e3 0x204fc29f0001 0xa8400040a38546) (w 0x2d616180008163 0x72205bc2a50001 0x89c00040bb8072 0x31e0e68000817f)) (q (w 0x2065c22b0001 0xa6c00040cd852e 0x3561f38000819f 0x206bc1250001) (w 0x128c00040df958e 0x3a6592800081cb 0x28c2075c7cd0001 0xe408d40ed8072))))))))) (q (q (q (q (q (q (q (w 0x3c63d9800081df 0x207bc50d0001 0x1e9400040fb882a 0x40e1ff800081ff) (w 0x208ac58d0001 0x2ab400041178ac6 0x46e54880008233 0x208ec97f0001)) (q (w 0x2ebc000411f9572 0x4ae11e8000824b 0x209ccd770001 0x2a2c000413b9006) (w 0x5064308000827b 0x20a2c4d50001 0x26ec000414998b6 0x57e0d1800082bb))) (q (q (w 0x20b1c3330001 0x109400041679492 0x5ae10c800082d3 0x20b6c26f0001) (w 0x314000416f8a42 0x5c657d8000818b 0x20b9c31f0001 0x17400041778c96)) (q (w 0x5ee454800080bb 0xbc20bec2090001 0x9f4000417f8072 0x60e3fa80008303) (w 0x20c2c4bf0001 0xe40d540018a4a 0xe601c80a68313 0x1c9439885f90db9)))) (q (q (q (w 0x1cd4280870c814f 0x29a43cd418b8e66 0x39c01c418d8f1a 0x1d4c3ca8a37129a) (w 0xe621887cb0e62 0x27a0c7c08319a1 0xac0944193854e 0x65604386070057)) (q (w 0x1ca2025c04b0ed1 0x1964153874b0f22 0x66c57741978862 0x11ba06bc0d70012) (w 0x65c0bb874b00fa 0x1243b684070086 0x1d9c0218d2b0ee2 0x3c64c818a80fb))) (q (q (w 0x7f40ca817700e2 0x1d2a0c5c05102c6 0x62c01c877100aa 0x1a0c21887cb0092) (w 0x63a01cc07d080e 0x6540bb800f00e2 0x1b9a02ac05103fa 0xcf401a899502b6)) (q (w 0x12401c872900aa 0x35c3b3816300fa 0x4cc01cc04902c6 0x2fbc282805680ab) (w 0x225a02bc7291496 0xcf401a86e713be 0x1dc420880571a72 0x1ae433c805502a2))))) (q (q (q (q (w 0xe403e8407038e 0x1563888cd08073 0x85201cc0390ecd 0x1bc09b407d821e) (w 0x39c1f4814f05ee 0x10c43e5841100a2 0xe4394810f0ee2 0x30e01c80c3029f)) (q (w 0x16c57780870055 0x9e2015c09f01be 0x1a9434982030096 0x1c4203846705d2) (w 0x10c0b387150ed6 0x5640a883b31a56 0x20c450404b818a 0x1bba02dc0430fbe))) (q (q (w 0x56e043808301e2 0x2140c884af0645 0x56c0b480eb0dce 0x16e02d81670912) (w 0x65202ac07100a9 0x1543ef810303fe 0x30c025805b0056 0xe40b1814f018a)) (q (w 0x3a201cc1330057 0x25c4ca404b9116 0x1dc469c805680ab 0x1ae4394805502a2) (w 0xe40e38679080e 0x29a015c7670056 0x20c01cc1d501ce 0x15e153805580de)))) (q (q (q (w 0x1f402880a30272 0xb543b6405b8086 0x65417b81f10f32 0x103c00781290016) (w 0x2944143806f008a 0x10c43e5840701ce 0x16c10a81630e52 0x394074405b812a)) (q (w 0x25444d80858096 0x4d43b44097807a 0x103c205875b0eda 0x1a0c33686790032) (w 0x6602d8407038e 0x13842ce80cb0029 0x16c04b84930032 0x10f407740158056))) (q (q (w 0x1b9405280e3073e 0x1bc041814b03aa 0x23e40e1804f1142 0x1dac3b9848b0f5a) (w 0x1f2c394876d0ed2 0x59c233869b0862 0x3c200cc0150766 0x252027cba102de)) (q (w 0x2ea00cc02b0032 0x3cc0eb86450c3e 0x1eb42738d5f086a 0x1dac04783c5008e) (w 0x1f2c3ad876d0ed2 0x101c35286830862 0x59c3b981c70cda 0x5400c80950766)))))) (q (q (q (q (q (w 0x28469540158056 0x60200ac0150056 0x59a00cc4310f96 0xae04a80430766) (w 0x278200ac0150ecd 0x14409588a10876 0x5a421d852a808f 0x10e400b405b840a)) (q (w 0x20943d58349060e 0x194c32a82bb0572 0x1544133813b0062 0x1ca43b487730e96) (w 0xc61338000802f 0x1394193805b002d 0x11c1d984df09c6 0xe2a00bc051018a))) (q (q (w 0x1bc58e8caf070a 0x5a444381850a56 0x1d2a047c051040a 0x11c394808f0062) (w 0x1440b180d7021e 0x1440628015002e 0xd54153813c802f 0x11cc21185a30a9e)) (q (w 0x1dcc3a5800104be 0x20940288d8f09ca 0x16c39481810c1a 0x226c6c784e3064e) (w 0x1446168017007a 0x63b38015008e 0x54408f85e30fbd 0x602880150002)))) (q (q (q (w 0x1ca200bc3b30109 0x2c6408d40198032 0x8c0a28091057a 0x5a408f88870a56) (w 0x144102803d154a 0x3c40af4023802e 0x1f7c5878aab00fe 0x5c01180190fb2)) (q (w 0x600a80510002 0x1dc43a582670099 0x1bc088800e8033 0x58c39480e703aa) (w 0x2dfa011c0150002 0x1743ef4031840a 0x54029802302a2 0x6439440238002))) (q (q (w 0x1d24045874e8033 0x62023c7570e4a 0x238407040198086 0x1d6c3b887730f22) (w 0x1a0c21886590e52 0xb7c5bd404d880e 0x10c43e5820510e6 0x71c33c804680a7)) (q (w 0x5400c8053009a 0x663b380010046 0x6244b68bb70d2d 0x1e417d848b0ac2) (w 0x1da43b58caf14a2 0x1a4c33c87290eb6 0x10c43e5810708ce 0x15f42848767038e))))) (q (q (q (q (w 0x8c00a8019012a 0x17469540198002 0x54000801902a2 0x5b402080c48003) (w 0x3a4001810c802b 0xecc3b38051002a 0xe000800d0002 0x43b3816d0219)) (q (w 0x1a4c057875a802b 0x1b9200cc76d08ce 0x1f7c00e875b004e 0xbc00c8771003a) (w 0x1d9c00a80030002 0x405e8001001a 0xe0fe8c0e8003 0x146200ac063002d))) (q (q (w 0xb416c401d819a 0x1eb43b540238126 0x1aea013c7690ee6 0x2de4439402d97de) (w 0x9e013876c8083 0x1b2a023c1fd03d5 0x11c03781fd17b2 0x101c3288022808f)) (q (w 0x654366800e8047 0x1da026c0c700a2 0x7f45ec804d17de 0x1d2a026c0010092) (w 0x1bc09140538046 0xa9c02a800e80bb 0x134063804902ee 0x19c440b404d80a2)))) (q (q (q (w 0x1e6402280ab0bda 0x17d4073894d14a2 0xbdc39481c70cf2 0x1340058087026e) (w 0x26b2005c0510092 0x190c5fc817f00f2 0x17d45288b8b01ce 0x1363948431038e)) (q (w 0x2e024800b00d1 0x18e5d184c90b51 0x18c10080430099 0x400580510402) (w 0x17402040498092 0x14400580490402 0x51444680d68017 0x4e405b803d057a))) (q (q (w 0x1363c8874a8093 0x1ca2031c4070ca2 0x1a605b821101a2 0x1ca403481fd00c5) (w 0x2c3b880a3054e 0x18e196887a8017 0x8e39880230e49 0x1ccc39786c90e69)) (q (w 0x6dc0d881e880d3 0x14fc227815c80ef 0x1fe06f809f0242 0x3aa005c07d0015) (w 0x200fc01b003e 0x1440244015802a 0x2c2c0bc4015802a 0x7fc032404980a2))))))) (q (q (q (q (q (q (w 0x203c43e809e810b 0x92c5fc821104be 0x190c03780eb0322 0x43c02884310b8e) (w 0x414042408781ce 0x2160a881311616 0x5bc3948151010d 0x12467d80f1003e)) (q (w 0x560058151002a 0x50c089847701f9 0x33ec024c1510202 0x2c00a803f010f) (w 0xe140ed40158002 0x34cc17580f9035e 0x71c0fe8d390cda 0x402181730182))) (q (q (w 0x102402f403f82a2 0x39c09f809901ea 0x5c202fccfb0e52 0xfc02f408b992a) (w 0x2e00a800b0002 0x16a00ac20303d5 0xac2718125064e 0xae1d9800b00a2)) (q (w 0x70c0218031004d 0x401580470016 0xc2015c00b012a 0x16ec0404031877e) (w 0x4e408c803f86de 0x4e401f807e808f 0xf419a88c3008e 0x2b9c092801702ce)))) (q (q (q (w 0x4005805109c6 0xd64591403f8766 0x7e403940478162 0x197c2a2876d0dfe) (w 0x1ca43a58047054e 0x11e000802b007e 0x7c413080ed0bbd 0x9c0e181eb0b12)) (q (w 0x48c073804500de 0x10c432c8729042a 0xac01f80470e96 0x164402c403f80fa) (w 0x61a022c8c30b26 0x2040ae83bd0c3a 0x11c23d8676808f 0xf4022842f0b1e))) (q (q (w 0xfc01580010016 0x2c1d586768057 0x2dfa022c03f0002 0x5c005802b0402) (w 0x2c04a803f008a 0x54469a80dc8057 0xfe000800b0056 0x36c4d482d30cb5)) (q (w 0x1c01a874b02ea 0x10cc03d83851a6a 0xea003c151011a 0xfc00b80070062) (w 0x1e000800b0056 0x2fbc01983fd0b99 0x1c20484291186 0xac0a880010016))))) (q (q (q (q (w 0x3222003c00b012a 0x27c05a8ba10332 0x33640b3400b80a2 0x30ec0bd80ff0016) (w 0x4010800d0766 0x2232005c051000e 0x46c08a817b0766 0x1c00080210272)) (q (w 0xecc006401780a2 0x5c00580070096 0x5e61e814c8017 0x95412f85ff0e95) (w 0x3c037814d01a6 0x5b401780c7019a 0x3e15381c70bea 0x3c05b8c8b02f5))) (q (q (w 0x5b407d800b0332 0x70c013400f800e 0x374024824c8043 0x2c0178001001e) (w 0x7405f400f800e 0x9540698016803b 0x17fc2a2825f03e2 0x32b200bc1c70bea)) (q (w 0x1d2c00b814905b6 0x2c40c182a70332 0x1c0178001003a 0x66400b401d8016) (w 0x1c010816a802f 0xe4c17340278926 0x74013402b80ea 0x6940bd401d8016)))) (q (q (q (w 0x1b940ff814103d2 0x7405b875b0056 0x2f4003876d001e 0xa9c00b401d800e) (w 0x147400840178162 0x6c22381c10b82 0x94c22a87551aae 0x804066817b049e)) (q (w 0x162c01e874b002e 0x74006802f0076 0x4606380070002 0x14a4272842b0ed5) (w 0x1bc3ad82e7070a 0x70c00882010082 0x3c003801d001a 0x1c00e8cd90016))) (q (q (w 0x1462007c007017a 0x3400780cf0016 0x7c4238400d800e 0x82008c1ed04aa) (w 0x3407b800d0016 0x360058493000e 0x1bc06981990021 0x17d432c814b08da)) (q (w 0x43c3a581c70862 0x34017803b00ce 0x6003800f0002 0x952006c06b0a31) (w 0x6644508b0b0f86 0x3c0e385f5001a 0x36003800b0002 0x33ec0cc83d501a9)))))) (q (q (q (q (q (w 0x43c017800d02fa 0x360038001001e 0x15140f889a303d5 0x64c0e385f5025e) (w 0x34007810f005e 0x4600080070016 0x2459c87f700c9 0x544003802f0262)) (q (w 0x27c007806d0112 0x1d2c00881570e2a 0x260038001005e 0x3c0b6806102f5) (w 0x2c00c80070012 0x124c003800d01ee 0x1c0008cd90016 0x2292000c007017a))) (q (q (w 0x10c0348a51033a 0xe7c0964007854e 0x7fc2ef86e10e9a 0x260ce81ed03e2) (w 0x46c2fa80070161 0x2451b400b838e 0x196415380550bfe 0x34fa004c74b0862)) (q (w 0x360e386790cd2 0x2600580090161 0x1c5403888fd180d 0x4da005c76702b2) (w 0x1f7c041800d05ee 0x46c00080090016 0x7f402e81ec8013 0x14a006c001033a)))) (q (q (q (w 0x2e9c24b400f854e 0xbdc016800f025e 0x19e41538055026e 0x1db408d80b1038e) (w 0x4a006c009001a 0x42c007c151023a 0x24006808702a2 0x2600080370236)) (q (w 0x46c058800b000d 0x294423e8544801b 0x460e385f50152 0x34008808b0fbd) (w 0x240e385f50e52 0x5c405882a70352 0x3c084400d8002 0x1a4045800301ce))) (q (q (w 0x5c405882a70086 0x1340a340038236 0x1964011808b0072 0x51a009c0090862) (w 0x4bc3c881230116 0x10c432c801300d2 0x46c05882a70012 0x4fa006c003001a)) (q (w 0xe001800d0116 0x17d405880070001 0x1c22003c11b038e 0x54c382870b0d6e) (w 0x3c38a820317b2 0x2c408d82a700e2 0x10c003800b0eda 0x6740088728800f))))) (q (q (q (q (w 0x2400382a70002 0x1e4031400b8162 0x21fc13081f5031a 0x17fc2a28791135a) (w 0xa9c029812f00d2 0x19640e385f50386 0x24233869b0862 0x1db4003809d0236)) (q (w 0x2605880030016 0xd435b8ad51279 0x26540648183067a 0x46c0938a830fb2) (w 0x364546400b82a2 0x360c1876f1a2e 0x1c5420480990dc9 0x1dc40b081570136))) (q (q (w 0x46c21f82a7025e 0x1ca400580b1001a 0x1b1400180070012 0x2dc0008037080e) (w 0x7f43e082e48007 0x190c00180cd0422 0x21e2003c7290862 0xfec394400982a2)) (q (w 0x10c4321874b0ee2 0x1e00380030422 0x2005c10500c9 0x3e003800d979e) (w 0x1c05180571141 0x7fc4574011801e 0x674562823103de 0x1c00180010022)))) (q (q (q (w 0x2cc05c800a8023 0x2c2c03b823103fe 0x3c0088151158a 0xdc00380030002) (w 0xdc400040038002 0x2e5402882b10006 0x400180510562 0x44028002800f)) (q (w 0xe0008037000e 0x26409f400780fa 0x55c20487670e2a 0x243a5836b02ca) (w 0x1c394843f01ce 0x401b8003019e 0x2e03881168013 0x13c00f8085022d))) (q (q (w 0x22403680f1137a 0xc0068cfb001a 0x52006c0070012 0x5542e386e500de) (w 0x1c54394810f01ce 0xc00380090016 0x3e0788cfa8017 0x7bc01281b91651)) (q (w 0x140d48305137a 0x34158800b001e 0x1c00480030002 0x40148001006e) (w 0x1015a 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h97 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u87 (R u84 Z1215 84) 87),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3434⟩,⟨Z333,(R u84 Z1437 84),(R Z2484 u128 128),Z3756⟩,⟨Z606,Z1778,Z2793,Z3931⟩,⟨Z821,(R Z2009 u119 119),Z3087,Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R Z1256 u17 17),Z2262,Z3495⟩,⟨(R u1 Z414 1),(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1836 98),Z2901,Z3960⟩,⟨(R u84 Z952 84),Z2034,(R Z3122 u128 128),(R u84 Z952 84)⟩⟩,⟨⟨Z194,Z1343,Z2349,Z3578⟩,⟨(R u65 Z452 65),Z1530,(R u84 Z2682 84),Z3866⟩,⟨Z722,(R u34 Z1911 34),Z2947,Z4060⟩,⟨(R u84 Z1021 84),Z2060,(R (R Z3226 u125 125) u128 128),(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1395,Z2450,Z3637⟩,⟨(R u43 (R u15 Z525 15) 43),Z1644,(R (R Z2750 u119 119) u125 125),Z3903⟩,⟨(R u15 Z785 15),Z1965,Z2992,Z4110⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3317,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u84 Z1225 84),Z2223,Z3452⟩,⟨(R Z348 u79 79),Z1447,Z2488,Z3763⟩,⟨Z615,(R (R Z1796 u97 97) u107 107),Z2859,Z3938⟩,⟨(R Z825 u79 79),Z2014,(R Z3093 u59 59),Z4158⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2268,Z3505⟩,⟨(R u1 Z423 1),Z1501,(R Z2645 u119 119),Z3830⟩,⟨Z671,Z1850,(R (R Z2909 u119 119) u128 128),(R (R Z4040 u45 45) u109 109)⟩,⟨(R u87 Z962 87),Z2043,Z3195,(R u87 Z962 87)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),Z2368,Z3591⟩,⟨Z486,(R (R Z1551 u86 86) u90 90),(R u84 Z2692 84),Z3875⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1932 98),(R Z2961 u125 125),Z4067⟩,⟨(R (R Z1044 u17 17) u23 23),Z2064,(R u127 Z3258 127),(R (R Z1044 u17 17) u23 23)⟩⟩,⟨⟨Z288,Z1404,(R Z2460 u47 47),Z3680⟩,⟨(R u43 Z532 43),(R (R Z1656 u95 95) u128 128),Z2756,Z3912⟩,⟨Z793,(R (R Z1983 u47 47) u55 55),(R (R Z3015 u90 90) u114 114),(R (R Z4127 u45 45) u109 109)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2148 98),Z3324,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,(R u43 Z2229 43),Z3464⟩,⟨Z388,(R (R Z1470 u31 31) u61 61),Z2525,Z3787⟩,⟨(R u15 Z619 15),(R u34 Z1802 34),Z2877,Z3946⟩,⟨Z917,Z2020,Z3100,Z4162⟩⟩,⟨⟨Z159,(R (R Z1285 u81 81) u90 90),(R Z2273 u107 107),Z3546⟩,⟨(R u65 Z437 65),Z1506,Z2653,Z3847⟩,⟨Z703,Z1881,Z2921,Z4046⟩,⟨(R u84 (R u82 Z999 82) 84),Z2051,(R Z3200 u61 61),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z221 65),Z1381,Z2374,Z3614⟩,⟨(R (R Z511 u66 66) u90 90),Z1618,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z777,(R u98 Z1942 98),Z2966,Z4074⟩,⟨(R u87 Z1065 87),(R (R Z2089 u33 33) u45 45),(R u63 Z3267 63),(R u87 Z1065 87)⟩⟩,⟨⟨(R u15 Z302 15),Z1413,Z2466,Z3706⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1736 98),Z2768,Z3916⟩,⟨Z803,Z1991,(R u127 Z3049 127),(R (R Z4131 u45 45) u109 109)⟩,⟨Z1182,(R u98 Z2157 98),Z3333,Z1182⟩⟩⟩,⟨⟨⟨Z113,Z1247,Z2235,Z3488⟩,⟨Z404,Z1479,Z2594,Z3803⟩,⟨(R u15 Z632 15),(R u98 Z1826 98),(R Z2883 u55 55),Z3955⟩,⟨(R u87 (R u84 Z948 84) 87),Z2027,Z3113,Z4166⟩⟩,⟨⟨Z185,(R u18 Z1299 18),Z2343,Z3561⟩,⟨(R u65 Z446 65),Z1513,Z2678,Z3858⟩,⟨Z718,(R (R Z1903 u97 97) u109 109),(R (R Z2938 u59 59) u61 61),Z4053⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2055,Z3222,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1390 u95 95),(R u127 Z2416 127),Z3619⟩,⟨(R u15 Z518 15),(R Z1629 u31 31),Z2736,Z3895⟩,⟨(R u15 Z781 15),(R u98 Z1950 98),Z2978,Z4078⟩,⟨(R u18 Z1081 18),Z2117,(R u63 Z3271 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z318 15),Z1427,Z2474,Z3722⟩,⟨Z587,(R u43 Z1751 43),(R Z2779 u50 50),Z3924⟩,⟨Z817,Z2002,(R u127 Z3062 127),Z4137⟩,⟨Z1202,(R u98 Z2163 98),Z3341,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1216 87),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3437⟩,⟨(R u87 Z336 87),(R u84 Z1438 84),(R Z2485 u128 128),Z3758⟩,⟨Z607,Z1779,(R (R Z2802 u86 86) u114 114),Z3934⟩,⟨Z822,(R Z2010 u119 119),Z3090,Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R Z1260 u17 17),Z2265,Z3496⟩,⟨(R u1 Z415 1),(R (R Z1497 u95 95) u125 125),(R Z2641 u119 119),Z3823⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1837 98),Z2904,Z4034⟩,⟨(R u84 Z953 84),Z2039,(R Z3123 u128 128),(R u84 Z953 84)⟩⟩,⟨⟨(R u1 Z199 1),Z1344,(R Z2350 u45 45),Z3579⟩,⟨Z455,Z1536,(R u84 Z2683 84),Z3868⟩,⟨Z723,(R u34 Z1916 34),Z2953,Z4061⟩,⟨Z1023,Z2061,(R (R Z3227 u125 125) u128 128),Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1398,(R Z2456 u47 47),Z3639⟩,⟨(R u15 Z529 15),Z1646,(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨(R u15 Z786 15),Z1971,Z2994,Z4112⟩,⟨(R u87 Z1158 87),(R u34 Z2131 34),Z3318,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨Z88,(R u84 Z1226 84),(R u43 Z2224 43),Z3460⟩,⟨Z353,Z1452,Z2499,Z3764⟩,⟨Z616,(R (R Z1798 u97 97) u107 107),Z2872,Z3939⟩,⟨(R Z827 u79 79),Z2015,(R Z3094 u59 59),Z4159⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2269,Z3517⟩,⟨(R u1 Z424 1),Z1502,(R Z2646 u119 119),Z3835⟩,⟨Z679,Z1855,(R (R Z2910 u119 119) u128 128),Z4041⟩,⟨Z963,Z2045,Z3196,Z963⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1367 u31 31) u59 59),Z2369,Z3595⟩,⟨Z498,(R (R Z1552 u86 86) u90 90),(R u84 Z2693 84),Z3880⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1936 98),(R Z2963 u125 125),(R (R Z4069 u45 45) u109 109)⟩,⟨(R (R Z1046 u17 17) u23 23),(R u43 Z2067 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R (R Z1046 u17 17) u23 23)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1406,Z2462,Z3684⟩,⟨Z541,(R (R Z1657 u95 95) u128 128),Z2761,Z3913⟩,⟨Z794,(R (R Z1984 u47 47) u55 55),(R (R Z3016 u90 90) u114 114),(R (R Z4128 u45 45) u109 109)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2151 98),Z3325,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,(R u43 Z2230 43),Z3465⟩,⟨Z400,(R (R Z1471 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3789⟩,⟨(R u15 Z620 15),(R u34 Z1810 34),Z2878,Z3949⟩,⟨Z937,Z2021,Z3105,Z4163⟩⟩,⟨⟨Z172,(R (R Z1286 u81 81) u90 90),Z2329,Z3553⟩,⟨(R u65 Z440 65),Z1507,Z2655,Z3848⟩,⟨Z715,Z1888,Z2922,Z4048⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2052,(R Z3201 u61 61),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1382,Z2375,Z3615⟩,⟨Z512,Z1620,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u15 Z778 15),(R u98 Z1943 98),Z2968,Z4075⟩,⟨Z1069,(R (R (R Z2111 u97 97) u107 107) u109 109),(R u63 Z3268 63),Z1069⟩⟩,⟨⟨(R u15 Z305 15),(R Z1418 u20 20),Z2468,Z3716⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1739 98),Z2769,Z3917⟩,⟨Z814,Z1993,(R u127 Z3051 127),(R (R Z4132 u45 45) u109 109)⟩,⟨Z1196,(R u98 Z2158 98),Z3335,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1248,Z2239,Z3489⟩,⟨Z405,Z1481,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R Z643 u45 45),(R u98 Z1827 98),(R Z2884 u55 55),Z3956⟩,⟨(R u87 (R u84 Z949 84) 87),Z2028,(R Z3118 u128 128),Z4167⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1303 18),Z2344,Z3572⟩,⟨(R u65 Z447 65),Z1515,Z2679,Z3860⟩,⟨Z719,Z1905,Z2940,(R (R Z4055 u45 45) u109 109)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2056,Z3223,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1392 u95 95),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3620⟩,⟨(R u43 (R u15 Z519 15) 43),(R Z1630 u31 31),Z2745,Z3896⟩,⟨(R u15 Z782 15),Z1955,(R Z2989 u50 50),(R (R Z4104 u45 45) u109 109)⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),(R u63 Z3272 63),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z323 u23 23),(R u84 Z1428 84),Z2476,Z3724⟩,⟨Z588,(R u43 Z1763 43),Z2781,Z3925⟩,⟨Z818,(R Z2005 u119 119),(R Z3068 u107 107),Z4138⟩,⟨(R (R Z1205 u20 20) u23 23),Z2166,Z3343,(R (R Z1205 u20 20) u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1217 87),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3439⟩,⟨(R u87 Z342 87),Z1439,(R Z2486 u128 128),Z3760⟩,⟨Z612,Z1791,(R (R Z2804 u86 86) u114 114),Z3935⟩,⟨Z823,Z2011,Z3091,Z4156⟩⟩,⟨⟨(R u65 Z127 65),Z1273,Z2266,Z3498⟩,⟨(R u1 Z417 1),(R (R Z1499 u95 95) u125 125),(R Z2642 u119 119),Z3826⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R u87 Z960 87),Z2040,Z3177,(R u87 Z960 87)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3582⟩,⟨Z460,Z1542,Z2690,Z3873⟩,⟨(R u15 Z735 15),(R u34 Z1917 34),(R Z2959 u125 125),Z4063⟩,⟨Z1032,Z2062,(R Z3229 u128 128),Z1032⟩⟩,⟨⟨Z249,Z1400,(R Z2458 u47 47),Z3641⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1654 u95 95) u128 128),Z2753,(R (R Z3908 u45 45) u109 109)⟩,⟨(R u15 Z787 15),(R (R Z1979 u47 47) u55 55),Z2997,Z4113⟩,⟨(R u87 Z1167 87),(R u34 Z2134 34),Z3319,(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u84 Z1227 84),(R u43 Z2226 43),Z3462⟩,⟨Z366,Z1453,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨Z617,(R u34 Z1800 34),Z2875,Z3944⟩,⟨(R Z828 u79 79),Z2016,(R Z3096 u59 59),Z4160⟩⟩,⟨⟨Z139,(R (R Z1282 u81 81) u90 90),(R Z2270 u107 107),Z3521⟩,⟨(R u1 Z426 1),Z1503,Z2647,Z3837⟩,⟨Z687,Z1868,(R Z2911 u128 128),Z4044⟩,⟨(R u84 (R u82 Z997 82) 84),Z2046,(R Z3198 u61 61),(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),Z1370,Z2370,Z3596⟩,⟨(R (R Z509 u66 66) u90 90),Z1606,Z2700,Z3881⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1937 98),(R Z2964 u125 125),Z4070⟩,⟨(R u87 Z1063 87),(R u43 Z2068 43),(R u63 Z3265 63),(R u87 Z1063 87)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1407,Z2463,Z3686⟩,⟨Z546,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2762,Z3914⟩,⟨Z796,Z1985,(R (R Z3017 u90 90) u114 114),(R (R Z4129 u45 45) u109 109)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2152 98),Z3327,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,(R u43 Z2231 43),Z3467⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),(R Z2880 u55 55),(R (R Z3951 u45 45) u109 109)⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),Z2025,Z3111,Z4164⟩⟩,⟨⟨(R u84 Z175 84),(R u18 Z1290 18),Z2341,Z3559⟩,⟨(R u65 Z441 65),Z1509,Z2664,Z3849⟩,⟨Z716,Z1894,(R (R Z2933 u59 59) u61 61),Z4049⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2053,Z3220,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1388 u95 95),(R Z2377 u109 109),Z3616⟩,⟨(R u15 Z513 15),(R Z1627 u31 31),(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u15 Z779 15),(R u98 Z1944 98),Z2972,Z4076⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u63 Z3269 63),(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1420 u20 20),Z2470,Z3719⟩,⟨(R (R Z564 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),Z3918⟩,⟨Z815,Z1997,(R u127 Z3055 127),Z4135⟩,⟨Z1197,(R u98 Z2160 98),Z3337,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1251,Z2240,Z3491⟩,⟨Z406,Z1490,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z650,(R u98 Z1828 98),Z2897,Z3957⟩,⟨(R u87 (R u84 Z950 84) 87),Z2029,(R Z3119 u128 128),(R u87 (R u84 Z950 84) 87)⟩⟩,⟨⟨(R u84 Z187 84),(R u18 Z1305 18),Z2345,Z3574⟩,⟨(R u65 Z449 65),Z1516,(R u84 Z2680 84),Z3861⟩,⟨Z720,(R u34 Z1906 34),Z2941,Z4056⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2057,(R (R Z3224 u125 125) u128 128),(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1393 u95 95),Z2435,Z3632⟩,⟨(R u43 Z522 43),(R Z1631 u31 31),(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨(R u15 Z783 15),Z1958,(R Z2990 u50 50),Z4105⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),(R u63 Z3273 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R u87 Z329 87),(R u84 Z1429 84),Z2479,Z3745⟩,⟨Z590,(R u43 Z1764 43),Z2782,Z3928⟩,⟨Z819,(R Z2007 u119 119),Z3071,Z4139⟩,⟨(R u87 (R u84 Z1213 84) 87),(R u43 Z2172 43),Z3385,(R u87 (R u84 Z1213 84) 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u87 Z1218 87),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3445⟩,⟨(R u87 Z345 87),(R u84 Z1440 84),(R Z2487 u128 128),Z3762⟩,⟨Z613,(R (R Z1794 u97 97) u107 107),(R (R Z2805 u86 86) u114 114),Z3936⟩,⟨(R Z824 u79 79),Z2013,(R Z3092 u59 59),Z4157⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2267,Z3500⟩,⟨(R u1 Z420 1),Z1500,(R Z2643 u119 119),Z3829⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z4038⟩,⟨(R u87 Z961 87),Z2042,Z3194,(R u87 Z961 87)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),Z2367,Z3589⟩,⟨Z472,(R (R Z1548 u86 86) u90 90),(R u84 Z2691 84),Z3874⟩,⟨(R (R u15 Z746 15) u47 47),(R u34 Z1922 34),(R Z2960 u125 125),Z4064⟩,⟨Z1043,Z2063,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1043⟩⟩,⟨⟨Z261,Z1401,(R Z2459 u47 47),Z3670⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1655 u95 95) u128 128),Z2755,Z3909⟩,⟨Z788,(R (R Z1982 u47 47) u55 55),Z3003,(R (R Z4124 u45 45) u109 109)⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2145 98),Z3321,(R (R u87 Z1176 87) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1228,(R u43 Z2228 43),Z3463⟩,⟨Z377,(R (R Z1469 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩,⟨Z618,(R u34 Z1801 34),Z2876,Z3945⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),Z2019,Z3099,Z4161⟩⟩,⟨⟨Z146,(R (R Z1283 u81 81) u90 90),(R Z2271 u107 107),Z3524⟩,⟨(R u65 Z434 65),Z1504,Z2652,Z3842⟩,⟨Z693,(R (R Z1877 u33 33) u45 45),Z2912,Z4045⟩,⟨(R u84 (R u82 Z998 82) 84),Z2047,(R Z3199 u61 61),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1371,Z2371,Z3613⟩,⟨(R (R Z510 u66 66) u90 90),Z1617,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1938 98),Z2965,Z4073⟩,⟨(R u87 Z1064 87),(R u43 Z2080 43),(R u63 Z3266 63),(R u87 Z1064 87)⟩⟩,⟨⟨Z300,Z1410,Z2465,Z3692⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1735 98),Z2767,Z3915⟩,⟨Z797,Z1988,(R u127 Z3045 127),(R (R Z4130 u45 45) u109 109)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2154 98),Z3328,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1242,(R u43 Z2233 43),Z3475⟩,⟨Z403,Z1478,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩,⟨(R u15 Z630 15),(R u34 Z1813 34),(R Z2881 u55 55),Z3952⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),Z2026,Z3112,Z4165⟩⟩,⟨⟨(R u84 Z184 84),(R u18 Z1293 18),Z2342,Z3560⟩,⟨(R u65 Z443 65),Z1510,(R (R Z2673 u20 20) u50 50),Z3854⟩,⟨Z717,(R (R Z1900 u97 97) u109 109),(R (R Z2934 u59 59) u61 61),Z4050⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2054,Z3221,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1389 u95 95),(R Z2380 u109 109),Z3618⟩,⟨(R u15 Z517 15),(R Z1628 u31 31),Z2733,Z3886⟩,⟨(R u15 Z780 15),(R u98 Z1948 98),Z2977,Z4077⟩,⟨(R u18 Z1077 18),(R (R (R Z2116 u97 97) u107 107) u109 109),(R u63 Z3270 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z315 15),(R u84 Z1425 84),Z2472,Z3721⟩,⟨Z565,Z1746,(R Z2778 u50 50),Z3923⟩,⟨Z816,Z1999,(R u127 Z3057 127),Z4136⟩,⟨Z1198,(R u98 Z2161 98),Z3339,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1254,Z2261,Z3493⟩,⟨(R u1 Z411 1),(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨Z652,(R u98 Z1829 98),Z2898,Z3959⟩,⟨(R u84 Z951 84),Z2031,(R Z3120 u128 128),(R u84 Z951 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1341,Z2348,Z3575⟩,⟨(R u65 Z450 65),Z1529,Z2681,Z3864⟩,⟨Z721,(R u34 Z1910 34),Z2942,Z4059⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2059,(R (R Z3225 u125 125) u128 128),(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2446,Z3635⟩,⟨(R u15 Z524 15),Z1643,(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨(R u15 Z784 15),Z1962,(R Z2991 u50 50),Z4108⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),(R u63 Z3274 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u87 Z332 87),Z1430,(R Z2482 u128 128),Z3749⟩,⟨Z595,(R u43 Z1766 43),Z2787,(R (R Z3930 u45 45) u109 109)⟩,⟨Z820,(R Z2008 u119 119),Z3086,Z4140⟩,⟨(R u87 (R u84 Z1214 84) 87),(R u43 Z2179 43),Z3395,(R u87 (R u84 Z1214 84) 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
