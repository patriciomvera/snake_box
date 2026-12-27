import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2082233 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816619585683) (lf 136905372803241) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 103366643826858) (lf 133605831098546) (lf 7674638256168252850312)) (node (lf 8117414157133615890572) (lf 128656552321162) (lf 3350935) (lf 8117414157133615890572)) (node (lf 129204361715851) (lf 8120901705) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 11208417415) (lf 16443187381) (lf 1062978719843958954) (lf 11208417415)) (node (lf 99516339658901) (lf 103916399599773) (lf 139104664330421) (lf 99516339658901)) (node (lf 1482925) (lf 5436432399) (lf 3187075) (lf 1482925)) (node (lf 15906250925) (lf 6241755165) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624270987) (lf 101167352135846) (lf 132507057627309) (lf 13624270987)) (node (lf 119309428072601) (lf 3758489632) (lf 136905574121656) (lf 119309428072601)) (node (lf 819750800968704134) (lf 1728595) (lf 1966192) (lf 819750800968704134)) (node (lf 3288719405) (lf 1859683) (lf 3288719405) (lf 3288719405))) (node (node (lf 3154255887) (lf 101717107875993) (lf 132506990543024) (lf 3154255887)) (node (lf 12550627475) (lf 14027399367) (lf 139104597278908) (lf 12550627475)) (node (lf 1400875) (lf 16443449557) (lf 1400875) (lf 1400875)) (node (lf 132503030800529) (lf 127558852591782) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 9799024774) (lf 837769598330101906) (lf 1117020816129196200) (lf 9799024774)) (node (lf 3422773267) (lf 1548349) (lf 68727597867061) (lf 3422773267)) (node (lf 2214830097) (lf 5436448781) (lf 3162443) (lf 2214830097)) (node (lf 1053944578930204810) (lf 119311240331416) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 84122371432583) (lf 1499191) (lf 68727060930637) (lf 84122371432583)) (node (lf 3691192343) (lf 139100905906333) (lf 2039929) (lf 3691192343)) (node (lf 56628540137479) (lf 663629) (lf 100065222246416) (lf 56628540137479)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 1080994218401956012) (lf 7453250302387237781643)) (node (lf 7969822186296669536392) (lf 1745101) (lf 68727329366109) (lf 7969822186296669536392)) (node (lf 7046766631) (lf 16309199059) (lf 128655075131446) (lf 7046766631)) (node (lf 62125695688721) (lf 15705358563) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 96216999387271) (lf 136901614182553) (lf 64329148555315) (lf 96216999387271)) (node (lf 51131384569883) (lf 14564335817) (lf 3195139) (lf 51131384569883)) (node (lf 32438747488267) (lf 5973270551) (lf 32438747488267) (lf 32438747488267)) (node (lf 32439284441139) (lf 62129454243913) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 3825639445) (lf 59380809351210) (lf 4764852231)) (node (lf 14161191059) (lf 68723570860085) (lf 136905641320661) (lf 14161191059)) (node (lf 270353) (lf 15906480331) (lf 3318163) (lf 270353)) (node (lf 4094042157) (lf 1728715) (lf 4094042157) (lf 4094042157))) (node (node (lf 900812294652502150) (lf 30239992635415) (lf 139104396091627) (lf 900812294652502150)) (node (lf 100615582834823) (lf 1135011022027194524) (lf 66528238960728) (lf 100615582834823)) (node (lf 127005338443943) (lf 7583965201) (lf 102265050841116) (lf 127005338443943)) (node (lf 26391433527310) (lf 139103053652125) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 112710479093899) (lf 8120639543) (lf 62129655578704) (lf 112710479093899)) (node (lf 32437539397651) (lf 6912811079) (lf 68727262249020) (lf 32437539397651)) (node (lf 12416524455) (lf 6241820755) (lf 138550948364346) (lf 12416524455)) (node (lf 7583703081) (lf 57181517660230) (lf 7583703081) (lf 7583703081))) (node (node (lf 2951695242168969052172) (lf 1531963) (lf 63228495937586) (lf 2951695242168969052172)) (node (lf 121506840682651) (lf 14564270217) (lf 3178789) (lf 121506840682651)) (node (lf 102816082665643) (lf 5906153494) (lf 102816082665643) (lf 102816082665643)) (node (lf 63225878437907) (lf 13282196222757367775272) (lf 63225878437907) (lf 63225878437907)))) (node (node (node (lf 13355786375) (lf 12685058227) (lf 130307900137643) (lf 13355786375)) (node (lf 12013756563) (lf 8389107757) (lf 134706483601589) (lf 12013756563)) (node (lf 10805805200) (lf 15906611405) (lf 3244397) (lf 10805805200)) (node (lf 11611234445) (lf 1810525) (lf 11611234445) (lf 11611234445))) (node (node (lf 11476770955) (lf 30239925518358) (lf 139104127639725) (lf 11476770955)) (node (lf 119307280507029) (lf 3825606689) (lf 136905641238745) (lf 119307280507029)) (node (lf 100617059360903) (lf 131955422757064) (lf 1490998) (lf 100617059360903)) (node (lf 96768768688270) (lf 6174736464) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 918828891648401546) (lf 8120639529) (lf 132507057856721) (lf 918828891648401546)) (node (lf 10537361555) (lf 13423403142) (lf 139104664527037) (lf 10537361555)) (node (lf 11879653513) (lf 14564368595) (lf 138554572243056) (lf 11879653513)) (node (lf 97318524493969) (lf 128108608413863) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 32438948806682) (lf 133605898215603) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 7181262859) (lf 3211559) (lf 8117288054694580748428)) (node (lf 129205167038635) (lf 729161) (lf 129205167038635) (lf 129205167038635)) (node (lf 133602945179827) (lf 132506789404841) (lf 133602945179827) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 132506789159081) (lf 1138823)) (node (lf 7674638256168252833928) (lf 103366643826842) (lf 2007157) (lf 7674638256168252833928)) (node (lf 1318945) (lf 1679437) (lf 3178821) (lf 1318945)) (node (lf 129205167022219) (lf 136903762026649) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 13355901063) (lf 16443220149) (lf 129207784521898) (lf 13355901063)) (node (lf 117108525703317) (lf 139100906021037) (lf 1117027414004367540) (lf 117108525703317)) (node (lf 12081004712) (lf 5369315398) (lf 3219847) (lf 12081004712)) (node (lf 12684992653) (lf 8389369885) (lf 12684992653) (lf 12684992653))) (node (node (lf 11476885643) (lf 101167352135830) (lf 139104127393965) (lf 11476885643)) (node (lf 6789122479188201341064) (lf 178126521466952) (lf 136905573990584) (lf 6789122479188201341064)) (node (lf 1035923583082487942) (lf 7718215763) (lf 1982578) (lf 1035923583082487942)) (node (lf 3288719401) (lf 63229100089443) (lf 3288719401) (lf 3288719401))) (node (node (lf 3154239499) (lf 136901614297257) (lf 132506722107568) (lf 3154239499)) (node (lf 12550627467) (lf 14564270279) (lf 139104060407996) (lf 12550627467)) (node (lf 32438747504683) (lf 16443482325) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080961229026328744) (lf 127008761233574) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 1543577607) (lf 1089971177462849682) (lf 1117024664621220008) (lf 1543577607)) (node (lf 5570256915) (lf 4094124061) (lf 13724918087124272185396) (lf 5570256915)) (node (lf 270365) (lf 7315628109) (lf 3342667) (lf 270365)) (node (lf 1417261) (lf 1810643) (lf 1417261) (lf 1417261))) (node (node (lf 92919001391241) (lf 31339772796967) (lf 68727060930605) (lf 92919001391241)) (node (lf 3691175955) (lf 1135011022429913260) (lf 66528306077785) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 663625) (lf 136349106503696) (lf 10847144907794660253702)) (node (lf 1433647) (lf 14832738461) (lf 1433647) (lf 1433647))) (node (node (lf 86321394720907) (lf 3825655861) (lf 1135037413930401964) (lf 86321394720907)) (node (lf 7969822190145161576584) (lf 14228750536) (lf 68727329235005) (lf 7969822190145161576584)) (node (lf 3825606697) (lf 16309182611) (lf 131953610063926) (lf 3825606697)) (node (lf 3288702993) (lf 16242229475) (lf 3288702993) (lf 3288702993))) (node (node (lf 79174434898054) (lf 833265998702641304) (lf 64329148424243) (lf 79174434898054)) (node (lf 3394471143134332141588) (lf 15638077641) (lf 3326211) (lf 3394471143134332141588)) (node (lf 58827831894059) (lf 5570617367) (lf 58827831894059) (lf 58827831894059)) (node (lf 63225878454323) (lf 66527500755017) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 59380809154602) (lf 2617434119)) (node (lf 10403111059) (lf 68723570860061) (lf 136905641320629) (lf 10403111059)) (node (lf 88521223381137) (lf 14832771277) (lf 3162467) (lf 88521223381137)) (node (lf 3288702989) (lf 1728667) (lf 3288702989) (lf 3288702989))) (node (node (lf 5033287691) (lf 30790016974886) (lf 132507057873101) (lf 5033287691)) (node (lf 83573018345606) (lf 4094107697) (lf 66528238960696) (lf 83573018345606)) (node (lf 100616656707719) (lf 7583965201) (lf 131951865233436) (lf 100616656707719)) (node (lf 26391433494542) (lf 6241853473) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 112711552835723) (lf 66524279136281) (lf 62129655578672) (lf 112711552835723)) (node (lf 32437539397643) (lf 843847) (lf 68727262117948) (lf 32437539397643)) (node (lf 11342766217) (lf 5973385237) (lf 136354877866086) (lf 11342766217)) (node (lf 7583703057) (lf 57181517430822) (lf 7583703057) (lf 7583703057))) (node (node (lf 114908697059469) (lf 32989308665898) (lf 134706483716307) (lf 114908697059469)) (node (lf 103914386186389) (lf 15638012041) (lf 3227941) (lf 103914386186389)) (node (lf 96218878664843) (lf 5503500310) (lf 96218878664843) (lf 96218878664843)) (node (lf 11289920813158069854226) (lf 13282196226605859799080) (lf 11289920813158069854226) (lf 11289920813158069854226)))) (node (node (node (lf 10134610055) (lf 12148170901) (lf 129758144512202) (lf 10134610055)) (node (lf 14161436819) (lf 8389107741) (lf 139104933028053) (lf 14161436819)) (node (lf 160532187676712) (lf 14832738445) (lf 3309941) (lf 160532187676712)) (node (lf 15906218155) (lf 8389369941) (lf 15906218155) (lf 15906218155))) (node (node (lf 13624254603) (lf 101717107957927) (lf 130307900154029) (lf 13624254603)) (node (lf 119307817394327) (lf 4026990640) (lf 136905641238713) (lf 119307817394327)) (node (lf 127005875364007) (lf 114912656949392) (lf 1523770) (lf 127005875364007)) (node (lf 96768768655502) (lf 6174736416) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1171471) (lf 8120639513) (lf 132507057856689) (lf 1171471)) (node (lf 102814874558603) (lf 1646665) (lf 139104127525053) (lf 102814874558603)) (node (lf 15637815465) (lf 14832804051) (lf 15637815465) (lf 15637815465)) (node (lf 132503030849705) (lf 127558852821190) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 103916399648939) (lf 134156727894226) (lf 7674566190327676371080)) (node (lf 8117414157133615939732) (lf 1486246156249423882) (lf 3244331) (lf 8117414157133615939732)) (node (lf 129204227498123) (lf 991321) (lf 129204227498123) (lf 129204227498123)) (node (lf 102816485367955) (lf 136904835915977) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 136904835670185) (lf 1204359)) (node (lf 1812127763) (lf 103366643761306) (lf 68727597867123) (lf 1812127763)) (node (lf 2214830105) (lf 6241755211) (lf 3293509) (lf 2214830105)) (node (lf 837765199746654346) (lf 136903761928345) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 13356032135) (lf 16443154581) (lf 1941613) (lf 13356032135)) (node (lf 954862087519248530) (lf 139100906021021) (lf 1135041812513849524) (lf 954862087519248530)) (node (lf 1368103) (lf 5369282574) (lf 85771570872336) (lf 1368103)) (node (lf 15906349229) (lf 16980353237) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624369291) (lf 101167352037526) (lf 1135039063399416012) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 1679561) (lf 136904768684216) (lf 7969714099905612644488)) (node (lf 1035927981128999046) (lf 7718199315) (lf 2031736) (lf 1035927981128999046)) (node (lf 3288719377) (lf 194620672491619) (lf 3288719377) (lf 3288719377))) (node (node (lf 3154239495) (lf 136901614297241) (lf 1085497268139327664) (lf 3154239495)) (node (lf 1286173) (lf 15638012103) (lf 3162371) (lf 1286173)) (node (lf 58827026571307) (lf 16443416725) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080961228892078224) (lf 1908841) (lf 1080961228892078224) (lf 1080961228892078224)))) (node (node (node (lf 2617319431) (lf 1089973376486105234) (lf 1925227) (lf 2617319431)) (node (lf 10134659219) (lf 8389107771) (lf 13724936103172250435636) (lf 10134659219)) (node (lf 2214797329) (lf 14027432139) (lf 3162451) (lf 2214797329)) (node (lf 3288703019) (lf 1810635) (lf 3288703019) (lf 3288703019))) (node (node (lf 110511187435657) (lf 31339772796951) (lf 13429734148749316948012) (lf 110511187435657)) (node (lf 3691175943) (lf 1135011022429913244) (lf 66528305946681) (lf 3691175943)) (node (lf 100617059377319) (lf 925777) (lf 1245208) (lf 100617059377319)) (node (lf 26941189316623) (lf 16980353181) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 95117487743115) (lf 3825655849) (lf 1135039063399170220) (lf 95117487743115)) (node (lf 7969822190145161560200) (lf 1630279) (lf 68726792364093) (lf 7969822190145161560200)) (node (lf 7046832169) (lf 133055135768722) (lf 131953878499386) (lf 7046832169)) (node (lf 7583703085) (lf 16242262243) (lf 7583703085) (lf 7583703085))) (node (node (lf 95667109314694) (lf 1116994424628740264) (lf 63779392733234) (lf 95667109314694)) (node (lf 3394471143134332141580) (lf 14027399305) (lf 3350935) (lf 3394471143134332141580)) (node (lf 58827026554891) (lf 5906251846) (lf 58827026554891) (lf 58827026554891)) (node (lf 32439284424723) (lf 66528037642313) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 4094074901) (lf 130307900334283) (lf 9597689991)) (node (lf 12013723795) (lf 8389107765) (lf 139104664576213) (lf 12013723795)) (node (lf 88521156264080) (lf 15906513101) (lf 3342691) (lf 88521156264080)) (node (lf 11879686315) (lf 1663131) (lf 11879686315) (lf 11879686315))) (node (node (lf 2885902347) (lf 30790016974870) (lf 132507057873069) (lf 2885902347)) (node (lf 100065692762246) (lf 4094107681) (lf 66528238829624) (lf 100065692762246)) (node (lf 127005875314855) (lf 132505178579089) (lf 138548935098396) (lf 127005875314855)) (node (lf 25841342136334) (lf 6241787937) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 95118293082253) (lf 8120639541) (lf 62129655382064) (lf 95118293082253)) (node (lf 1270030489893355530) (lf 581639) (lf 68726725247036) (lf 1270030489893355530)) (node (lf 15637749927) (lf 7852499029) (lf 136355146301546) (lf 15637749927)) (node (lf 97318524526737) (lf 56631426072614) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 88520417992841) (lf 32989308665882) (lf 134706483716275) (lf 88520417992841)) (node (lf 121508719763613) (lf 1663051) (lf 3309861) (lf 121508719763613)) (node (lf 129204361732267) (lf 1777753) (lf 129204361732267) (lf 129204361732267)) (node (lf 102816619602099) (lf 136905372803303) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 11208351879) (lf 16443154611) (lf 129758144512170) (lf 11208351879)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 139104933028021) (lf 7748434236364146507923)) (node (lf 1417385) (lf 15906480269) (lf 3342709) (lf 1417385)) (node (lf 12685025453) (lf 6241820701) (lf 12685025453) (lf 12685025453))) (node (node (lf 10403045515) (lf 101717107957911) (lf 139104396091597) (lf 10403045515)) (node (lf 119307817394325) (lf 4026990624) (lf 136905641107641) (lf 119307817394325)) (node (lf 127005338427527) (lf 131955422757008) (lf 1884262) (lf 127005338427527)) (node (lf 96218677297294) (lf 6174670880) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1140973579) (lf 101717107974297) (lf 132506990739664) (lf 1140973579)) (node (lf 10537361547) (lf 5973352521) (lf 139104597410012) (lf 10537361547)) (node (lf 15637881001) (lf 16443416787) (lf 15637881001) (lf 15637881001)) (node (lf 132503030849681) (lf 127558852821158) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 7674638247921714299016) (lf 103916399648923) (lf 134156727894194) (lf 7674638247921714299016)) (node (lf 8117414157133615939724) (lf 15772262603) (lf 3326251) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 729113) (lf 102816082649227) (lf 102816082649227)) (node (lf 133603213615283) (lf 136904835915945) (lf 133603213615283) (lf 133603213615283))))) (node (node (node (node (lf 1204363) (lf 133603213598867) (lf 1080992019110232232) (lf 1204363)) (node (lf 5570224147) (lf 102816283967642) (lf 68727597867093) (lf 5570224147)) (node (lf 2214830097) (lf 6241787981) (lf 3342661) (lf 2214830097)) (node (lf 1053937981860438154) (lf 136354006204616) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 22541129293831) (lf 9002857885867424759956) (lf 68727060930667) (lf 22541129293831)) (node (lf 1237015) (lf 139100905971869) (lf 1135043461982617780) (lf 1237015)) (node (lf 56628540203047) (lf 1712209) (lf 1179664) (lf 56628540203047)) (node (lf 15906218125) (lf 14832803997) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624500363) (lf 100617260679318) (lf 1135039063399415980) (lf 13624500363)) (node (lf 7969822190145161576596) (lf 1745097) (lf 2072701) (lf 7969822190145161576596)) (node (lf 1384489) (lf 1522279351851835410) (lf 2064508) (lf 1384489)) (node (lf 7583703087) (lf 133606435250403) (lf 7583703087) (lf 7583703087))) (node (node (lf 96216999387275) (lf 136901614280857) (lf 1990771) (lf 96216999387275)) (node (lf 51129237069837) (lf 13490512009) (lf 3187075) (lf 51129237069837)) (node (lf 58827831877675) (lf 5973368855) (lf 58827831877675) (lf 58827831877675)) (node (lf 1466419) (lf 66528037642343) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 1482805) (lf 58830516477995) (lf 1543626759)) (node (lf 12013707411) (lf 33539064504349) (lf 139104933028083) (lf 12013707411)) (node (lf 270361) (lf 14832738507) (lf 3342675) (lf 270361)) (node (lf 4094009387) (lf 1810587) (lf 4094009387) (lf 4094009387))) (node (node (lf 900812294115631238) (lf 31339772698647) (lf 13429788191944845393964) (lf 900812294115631238)) (node (lf 100615582834835) (lf 1135011022429847708) (lf 66527500640313) (lf 100615582834835)) (node (lf 96218610196615) (lf 663569) (lf 1277980) (lf 96218610196615)) (node (lf 26391433527334) (lf 139103053717661) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 112709673787531) (lf 3825655833) (lf 62129454063665) (lf 112709673787531)) (node (lf 1269787) (lf 598087) (lf 68727262249052) (lf 1269787)) (node (lf 11879653543) (lf 1744981) (lf 136351925076026) (lf 11879653543)) (node (lf 3288670225) (lf 1892455) (lf 3288670225) (lf 3288670225))) (node (node (lf 2951623176328392572936) (lf 1116994424494424216) (lf 63779392602162) (lf 2951623176328392572936)) (node (lf 103914654638235) (lf 15638143177) (lf 3162395) (lf 103914654638235)) (node (lf 10994736874783114616842) (lf 5906251798) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 63225878470707) (lf 66528037642281) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 12416622771) (lf 130307900334251) (lf 11208302727)) (node (lf 14161207443) (lf 4094009373) (lf 139104664576181) (lf 14161207443)) (node (lf 10805805208) (lf 14027432077) (lf 3309929) (lf 10805805208)) (node (lf 12684992683) (lf 120960373571738) (lf 12684992683) (lf 12684992683))) (node (node (lf 10403029131) (lf 30790016876566) (lf 139104127639757) (lf 10403029131)) (node (lf 3246879176145877778452) (lf 4094042145) (lf 66527433523256) (lf 3246879176145877778452)) (node (lf 127004935774343) (lf 132505178546321) (lf 1425454) (lf 127004935774343)) (node (lf 96768768688294) (lf 5973352481) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 112710479126669) (lf 3825541145) (lf 62129386946608) (lf 112710479126669)) (node (lf 102814874558611) (lf 127007083520135) (lf 139104664527069) (lf 102814874558611)) (node (lf 12416589993) (lf 6241820693) (lf 136355548954736) (lf 12416589993)) (node (lf 132503030849709) (lf 128108608643239) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 97316510998665) (lf 32989308600346) (lf 134706483585203) (lf 97316510998665)) (node (lf 6936696433977169445004) (lf 7181279307) (lf 3326245) (lf 6936696433977169445004)) (node (lf 102815948431499) (lf 729173) (lf 102815948431499) (lf 102815948431499)) (node (lf 100617462112403) (lf 132506789404873) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 13355835527) (lf 12685090997) (lf 129758144315562) (lf 13355835527)) (node (lf 86321931657363) (lf 139100906021045) (lf 136905641074869) (lf 86321931657363)) (node (lf 1482921) (lf 8707854109071898132620) (lf 3252619) (lf 1482921)) (node (lf 11879686285) (lf 8389369933) (lf 11879686285) (lf 11879686285))) (node (node (lf 11476787339) (lf 100617327796375) (lf 139104396091565) (lf 11476787339)) (node (lf 119307280490633) (lf 4026925088) (lf 136905574121688) (lf 119307280490633)) (node (lf 127005875298439) (lf 131955422724240) (lf 1917034) (lf 127005875298439)) (node (lf 1450033) (lf 5906235424) (lf 1450033) (lf 1450033))) (node (node (lf 1140973575) (lf 136901614297269) (lf 132506990739632) (lf 1140973575)) (node (lf 12550643867) (lf 7047094345) (lf 139104597409980) (lf 12550643867)) (node (lf 15637749897) (lf 14832836821) (lf 15637749897) (lf 15637749897)) (node (lf 132503030833297) (lf 1044962122311188646) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 7674638256168252850316) (lf 102816351084699) (lf 134156727763122) (lf 7674638256168252850316)) (node (lf 8117414155484147122316) (lf 15772246155) (lf 3162419) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 8120901705) (lf 129205167055019) (lf 129205167055019)) (node (lf 133602810945683) (lf 136905372803273) (lf 133602810945683) (lf 133602810945683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a2adc32d0645 0x24c141455d85d2 0x15861e383da8abf 0x149a2b1c3e70961) (w 0x13d22b2c5410666 0x159e08d85050a22 0x55420545698586 0x15b60bf81bc8ad7)) (q (w 0x15be05881390489 0xa022b8c4730835 0x71c16045738406 0x15de14585328aeb) (w 0x15e629b817f0a75 0x14dc29d816b0361 0xefc25784568af7 0x81c00444af8582))) (q (q (w 0x13c429084fe8afb 0xaea0f9c11b03e6 0xa4426844ff851a 0x10420f457f8912) (w 0x5d40eb84350372 0x160e10b82088b03 0x16160cb819b09bd 0x222c3c43108b9)) (q (w 0x6da2c4c0d901ba 0x24c05a458b8276 0x16360b981b88127 0xb2a2c7c13b048d) (w 0xdec2a245918752 0x16560aa81228b27 0xb0a2cbc2650485 0x13b427b45998a06)))) (q (q (q (w 0x8442b344ed8236 0xf40de42118586 0x159e24784c289ef 0x16522cdc0e30509) (w 0x167626184c50926 0x167e14180430501 0x12fa2d0c3c70839 0x10f423045a3891e)) (q (w 0x4c41fc83e08b4b 0x16a609d81bc8b4f 0x14d6146828b0a69 0xa122d5c29b057d) (w 0x14fa27bc17d09ee 0x16be2a185ad8786 0x3e22d8c21b0149 0xbac20445b38756))) (q (q (w 0x90a204c46108be 0x118a2dac0af0402 0x11322dbc2e905de 0x71416045b9862a) (w 0xe401f80788b77 0x16fe18a844a8b7b 0x9b22e0c46308be 0xa0a136c11d0242)) (q (w 0x48a2e1c217043e 0x148427245c5832a 0x46c00084f10b8f 0x5960b2816d0b93) (w 0x5b62a384850a89 0x139627384e50001 0x622273c48309a1 0x11421145cb832a))))) (q (q (q (q (w 0x109426840458086 0xfc02084228b9b 0x174612882c08b9f 0x11b22e9c3e7096d) (w 0x5840de45d58906 0x120c14484e08baf 0x176e21884dc8bb3 0x13822c8c3a50b21)) (q (w 0x6e22eec3990906 0x9d22efc197033a 0xd741a645e183de 0x178e21284e2869b) (w 0x143628185210a19 0x14222f2c3e507a1 0xf9425b45098a42 0x109c26a45e788c6))) (q (q (w 0x17ae21384548bd3 0x7922f6c35f0595 0x47413745ef8242 0x131411084a484df) (w 0xf9426245f1897e 0x42e385028be7 0x80c14345038586 0x17d61b084dc8b8f)) (q (w 0x11ea2fbc2e305b1 0x57426145f986c6 0x7dc12145fb897e 0x17f624284b483ef) (w 0x17fe17582e107c1 0x128a300c3c708f5 0x112a23bc21d08ee 0xfd423146038632)))) (q (q (q (w 0x181e1f284628c0b 0x182610e82230501 0x182e0918439094d 0x1142306c4350245) (w 0x12c024460f865a 0x184e0c185c68c23 0xefa30ac3f907b9 0xb4c1b846178656)) (q (w 0x186e1d183ba8c33 0x91230ec19b0309 0xb0a30fc13304c2 0x4dc30a45078a0e) (w 0xaf209bc123089a 0x116425f4615821e 0x188e05483708c43 0xc8a312c1830af9))) (q (q (w 0x43c1dd4627864e 0x188624886208c53 0x50a315c32d08a9 0x18b612082430042) (w 0x1312317c3e707a1 0x18c61fe83dd02a2 0x18ce1fe813507b9 0x18d624981f908f9)) (q (w 0xb6231bc2670245 0x18e61ed83dd004a 0x15ae1ed856b07c5 0x12fa31dc27b0411) (w 0x123c26e463d87ea 0x19060aa84068c7f 0x11fa321c48309a5 0xb0a322c49303f2)))))) (q (q (q (q (q (w 0x87425345058a0a 0x1182323c47b0902 0x5241f94649866a 0xb0a1f9c3d107aa) (w 0xe9426e42c38a1a 0x1436169855a874b 0x1172325c0950011 0x84120464d87ea)) (q (w 0x23c2d8464f8486 0x187e058861e8b63 0x2311c37d0c45 0x13a400044eb89d6) (w 0x13a6278811a8003 0x46a278c4f30235 0x1484289411b89ea 0x13be29084ee89e7))) (q (q (w 0x13c2000c5230001 0x144428244f18a3e 0x13f628084fc89eb 0x11da275c50109d5) (w 0x4fc104447786ba 0x1416169836c8a03 0x12021adc35b0bf1 0x112a1aec47d06ba)) (q (w 0x112e22e84630342 0x18f2288c29909d9 0x167c0c345138922 0x14860b385688a3f) (w 0x118c291c1bf057d 0x194615284e08bf3 0x194e211819b0899 0x145a32ac01d0011)))) (q (q (q (w 0x10a42b4465789ea 0x109c22846598856 0x197624d84dc8cb7 0x117a32fc3f50c71) (w 0x120c2614661886a 0x199614682be8cc7 0xee2333c10b0775 0xec41654669865a)) (q (w 0xd7c2fa466b875e 0x7840ef81228beb 0x10b628c842c8cdb 0x11b2337c21d0505) (w 0x117a338c1ef0782 0x191a339c46105d6 0xf1c20d4675878e 0x19e624b847c8cef))) (q (q (w 0x19ee18383050645 0xc8c019800f09d5 0x21c1a3400f864a 0x143a33ec36d06e2) (w 0xdc40438347001e 0xc44180408786da 0xd1e0a781228603 0x143e21982fd0835)) (q (w 0xc94191803305f5 0x38c17f83968067 0xf8c17283dc85f7 0x10c42b885da8cff) (w 0xba417785868ae3 0x1a0e06d82848d03 0x27c04e46858306 0x12b625684d2813b))))) (q (q (q (q (w 0x108c20d81790899 0x1a260bc82848d0f 0x112e16283f70895 0x115a345c4830969) (w 0x902346c33103a6 0x234052468f8406 0xaf2046c0cb019a 0xb2a2ecc4b50bb2)) (q (w 0xef2348c3ab074e 0x13ec0b74693864e 0xcb41de44fb89e2 0xcc28485988d2b) (w 0xfc632b83f08b33 0xf741ed80250281 0x91410b820c8caf 0xdd42614697848e))) (q (q (w 0xaf41dd82490d33 0x1a761ff82ca8d37 0x1a7e1cd83770771 0x1a861ed82e30c71) (w 0x1a8e1c283830595 0x1572352c3750775 0x17c2189c35f0626 0x48a2aec2c707fe)) (q (w 0xa3415e46a784d2 0x127414f84e08d53 0xa1404c820a8d57 0xb1c17585f08d5b) (w 0x1abe12f84c28be3 0x1ac614e81f50505 0x138a359c6310245 0x1ade21c86b58552)))) (q (q (q (w 0x131235cc2630245 0x1af61fe86bb84c6 0x100422f81570989 0xac06546bf8862) (w 0x1b0e20281228d83 0x17da362c32708c5 0x124c35745f78046 0x80c0bc82808d5f)) (q (w 0x1b2631886568d8f 0x18fa365c34b0901 0x69427046cd8b22 0x1b4610182828d9f) (w 0x11fa369c32d0cb5 0x1e236ac49303fa 0x10fc26f46d780aa 0x1b6e21982ca8db3))) (q (q (w 0x50a14cc2990b91 0xb2a2e4c40107ea 0x99436446dd8936 0x197416546df898a) (w 0x17d41c3465d8b22 0x13b2370c4310d02 0x122a0e6c1cd03a2 0xee20e8c4f50a36)) (q (w 0x124423d46e3864e 0x1a042fa82ca8dcb 0x55c23145f58862 0x1b7e1fa86de8d03) (w 0x1b9e1ed82ef0ad5 0x1ba61fe82690989 0x13b2375c327077d 0xb2422446ed84aa))))))) (q (q (q (q (q (q (w 0x12dc22782c08ddf 0x79c120444f877e 0x1bce18984be8de3 0x10f422e84b909b9) (w 0x1bde1b084a48deb 0xf1c2b546f98982 0x8404b80088ad7 0x6ec09e83c8812f)) (q (w 0xd4c10846fb82fe 0x3ac0a581930612 0x5840d840eb81da 0x64e14582be81db) (w 0x6e2108c17f050d 0xfbc32c430982c2 0x2240f9435387da 0x95414a82bc8113))) (q (q (w 0xfbe19a85a483e7 0x16961428219050d 0x11ea37ec0df0509 0x6ea1acc36106b2) (w 0x60402446ff80d2 0x1c0e0bf82848e03 0x6e2382c3c706b1 0x864270470783ae)) (q (w 0x6ec2e581bc8e13 0x1c2e09883dc8b97 0x3ea103c2070505 0x194a386c2a501ae) (w 0xb2a329c677078e 0x1c14350870f85de 0x124c23e4705878e 0x4c40db471183fa)))) (q (q (q (w 0xa1404c82808e27 0x426084852e8e2b 0x1022149c2930a5d 0xcea38bc11d03ae) (w 0x74c332430d861a 0x1c6e09d82448e33 0x50238ec19b08bd 0x5061ed83e302aa)) (q (w 0x1c7e1458107057d 0x1876211861d0835 0x8ca390c3e508a5 0x694226472383de) (w 0x7400f83e28e4b 0x1bc609286f08e4f 0x9ca394c1af04e6 0x138a0f4c1e90522))) (q (q (w 0x16dc36d42918886 0x160c38784c08db7 0x86431d84208e57 0x10dc26e84df061e) (w 0x9ec1c584e0861f 0x13042c183910846 0x26c18782cb05de 0xd64247847d08f6)) (q (w 0x10e415184de861f 0x17ec2c182170246 0x11ec04d830f0986 0x108a187c48f08fa) (w 0x6c231dc41d0622 0x16c2a0872d838e 0x184293472f80fa 0x1cbc2a0872d00c3))))) (q (q (q (q (w 0xb2c20d831d0a6e 0x101c0ad815f06b2 0xb4c192472d85de 0x1cc619684568e5f) (w 0x5840bf82fd0e59 0x47c10483590596 0x11ec04d82ef080e 0xcb41df472d88fa)) (q (w 0xb2c396863a8e67 0x1082396c35905de 0x9a4091843b02f2 0x85c16282fd0712) (w 0x10841c886868843 0x13042c18359061e 0x11f423d809b0e5a 0xf9430785408843))) (q (q (w 0x19dc35084250877 0xce2307c47b0722 0x11ec1c8841b062a 0x1086307842105d2) (w 0x10142db81570981 0x1c440bc81230596 0x143c1c8872b0846 0x11ec04d83590842)) (q (w 0x10d420e442188fa 0x108c1c8847a8c1f 0x85c091858302f2 0x26c21085fb0986) (w 0x14ba210c47d08f6 0x1c9414245838216 0x9ca343c63b083a 0xbd42ad4725851a)))) (q (q (q (w 0x1952395c4230ab7 0x19560dc81b7007a 0x5c4396c2850e2a 0x128a39bc1230e6b) (w 0x1ce627184df06c6 0x91a39dc1d70ca9 0xa0a39ec1390162 0xb6239fc287032e)) (q (w 0xf1c1ee47418cfe 0x1d1610f82808e87 0x1d1e0ab8151036d 0x172a367c6cf09b9) (w 0x1c5a3a4c1bd02ea 0x10e420e474b887e 0x1d123a7c1750e9b 0x85c1234745842e))) (q (q (w 0x1d4e218845e8ea3 0x11223aac48f09bd 0x5fc21147578632 0x1d6e0bf87468eb3) (w 0x13823aec4270a7d 0x17023abc4df0eae 0x6ea3afc1b702fe 0x1bfa3b0c727027a)) (q (w 0x24091812f825e 0x223b1c17102fa 0x6e43b2c06900ce 0x840dd47638ec6) (w 0x66c09147678036 0x1dae3b3864a8ed3 0x48a3b6c2450482 0x1dc60ed876f83ae)))))) (q (q (q (q (q (w 0x1cd23b9c59109c5 0x183a3bac1a50342 0xbbc320477782ea 0x13123bcc4c10986) (w 0x12941b082c70c82 0xb1419f46418ef2 0xb4c311433d867a 0x169c29685390a7a)) (q (w 0x71429b826904c6 0x1aa429d433f8a4e 0x10fc0d285470e6e 0xcec170833f0246) (w 0xcf425d845f062a 0x149c0e28537037e 0xdec25a433d8442 0xb2419d433f8906))) (q (q (w 0x151419e82c08b4f 0x10c141433d867e 0xcfe10e82230c12 0x18260cd81a1036d) (w 0x1dee0dd803f0311 0x55c0a8811d0e8e 0x1dfe01680c48efb 0xd1a37ec2a50df9)) (q (w 0xd1e22e8463087e 0xef23c0c3f508bd 0xcdc29383270222 0x1e0e21f84e30732) (w 0x10fc3c1819d0ce5 0x14ec0e2871e8f07 0xaa429785270546 0x1e1621f87830ee6)))) (q (q (q (w 0xdf4017808d0a59 0x9242ef81b7003a 0xb241df8375057a 0x1e1429b833b0232) (w 0xa24193811d0242 0x149c083819d032e 0x1e0c3b982a90a5e 0xdec1df408d887e)) (q (w 0x19743c2c545020f 0x14bc04683350216 0xc9c3c187730552 0xa7c26f408d887e) (w 0xffc2c8465d893a 0x1bca3c1c6ab08c6 0x18a4296445988b2 0x127425f83750d46))) (q (q (w 0x11643c1845b0732 0x1274355865d0632 0x1194087869288b3 0x135c13481570a5a) (w 0xe6420085fb098a 0xc4c200868088b7 0x1bce19783be8d03 0x119433685270222)) (q (w 0xc4c34084c109ae 0x116e200845b06ea 0x14b2340c6230a59 0x92413482890c2a) (w 0x1e0e20084c109c2 0xd5c10a83070ad1 0x2dc1df83bb0322 0x2a408782bd0582))))) (q (q (q (q (w 0xb2c29682db049e 0x14e41ba843d0d46 0x6460e28526816f 0x42c15f81bf08bd) (w 0x138c14482a50a5e 0x1bac23240b7816e 0x14bc08582bf037e 0x8562718289054a)) (q (w 0x11b216dc5b70595 0x14f40f383578b5e 0xb6c0a783dd0482 0x1004218843d079a) (w 0x120c1ba82150a86 0x123c24d80b7097a 0x51c200845b0f06 0xb2c19b833c816f))) (q (q (w 0x43c22f8463087a 0x92413481570a5a 0x2dc2fd84c50936 0x2de22c81230802) (w 0x14e429e81ef06ad 0xf340a8826307ba 0x120c20086bf098a 0x150a10ac48f0a86)) (q (w 0x85429d42db86ae 0x12fa10ac5fb016e 0xa2c15e433d893a 0x1384335852f06af) (w 0x87c133852d021e 0x130c1ff849d0492 0x854091849d067a 0x15a210ac0b70a76)))) (q (q (q (w 0xf440b3825705a2 0xeec1838411057a 0x16bc2978105077e 0x13841ac8289054e) (w 0x1a8c165852d069e 0xdd426e8425087a 0xf241ff820f07ca 0x14f425c85db0a7e)) (q (w 0x199c297416787ea 0x48c0b383990cd6 0x2dc29d840107fe 0x13020b3c21506ea) (w 0xdd43144257843e 0x1304133852d0732 0x116c09142d1893a 0xb460b3821505a2))) (q (q (w 0x14b426082490c29 0x1374144843d0d46 0x5ac208433d89c2 0x14f429b85af06b3) (w 0xd1c1ee84250ee2 0x123c1e6845d08c6 0x14ec2c3853f067a 0x149c08883be867b)) (q (w 0xcf419383750cda 0x14b408783be868f 0xd1c22f843d0d46 0x2dc19e832706ea) (w 0x2de1688167042a 0x2dc24e825709c1 0x14f205bc16705a2 0xcdc16541678b5e)))))))) (q (q (q (q (q (q (q (w 0x95e15384e0842b 0xb461ee815b0375 0x48c0c281310e81 0xb6219ec047078e) (w 0x4740ba865705ca 0x140ff8205067a 0x57412242e5878e 0xa4e07f8292867b)) (q (w 0x65c13c80cf04e6 0x151c19e81230332 0x12641b284950412 0xb2c1ad834908f6) (w 0x94011863905fa 0x14ec172800905ae 0x79c0238161078e 0xd94064868085cb))) (q (q (w 0xb2c382834908f6 0x57416683c705fa 0x6401181230c72 0x15f40bc853905ae) (w 0xf1c17281fd0406 0xbf416542e5808e 0xb5c1a58008867b 0xb94240835d067a)) (q (w 0x22172c3c7008e 0xd6e1a5834785fe 0x191c218872b0a81 0xb3416382d706b6) (w 0x11661e382e5083a 0x102a22dc00505b1 0x4dc31c811d0c1e 0x126424a845b0012)))) (q (q (q (w 0x107417f834908f6 0xb9431d84590596 0x125409b42e5878e 0xb241a4847b0932) (w 0x149c1988450826f 0x1504205815b00fa 0xb2c287831d062a 0xf943938019026e)) (q (w 0x66c212863905b2 0xf1c17284230cee 0x1840df807c8033 0x150209bc1b5035e) (w 0x184192833108c6 0x14da22cc07d0a4e 0x173c0c08039026e 0xb84172842302c2))) (q (q (w 0x6433f812505ce 0x135c1cb4137878e 0x11ec24086470132 0xb5c09b80090696) (w 0xb9433b8019058e 0x66c3594019878e 0xb5c1ad86770846 0x6424983c705c6)) (q (w 0x19dc1fe8768826f 0xb2c19e86390c76 0x124c24883c7026e 0x18940c241378032) (w 0xff41ee80250262 0xb9600c83c70246 0x195c01282050011 0x91410442e787ba))))) (q (q (q (q (w 0x12ec16c80050046 0x5e40ba82e707b2 0xb2c31d82e5023a 0x120400c84930922) (w 0xe6414942e5878e 0x69c0d284cf09a2 0xb9c0ba841d084a 0x14ec35983c7023a)) (q (w 0x242be8099011e 0xb9417183fb05ae 0x120c24981370902 0x2662a38019078e) (w 0x4de23e81f90841 0xe4430e4293878e 0xb961e3847b0e92 0x48c17282030841))) (q (q (w 0x9431c83fd0526 0x26c00482d70e4e 0xf1c04c847b08fa 0x16142d040258032) (w 0x7e431981230872 0xf1c247830f08fa 0xa4e17f84228133 0x6404c802502f6)) (q (w 0x8ec26242d7878e 0x48a172c3fb0cfe 0x640fc863305ae 0x1dd409142d7878e) (w 0xb8c1fd86310d92 0x189420e863b0596 0xf1c24884930412 0x26401280070006)))) (q (q (q (w 0xb5c21082d70032 0x116216bc019078e 0x16e429b814f02a6 0x66c0c080390246) (w 0xc1ad842285c7 0x120400c8099004a 0xb8a173c3c705ae 0x11c33b85cf059a)) (q (w 0x5ec09183fd07ba 0x124c04c802505ce 0xf1c00c82d708fa 0xb2c2db863085c7) (w 0xf740a782e30866 0x5ec33b812307fa 0xd7424982e7008e 0x26401282d708fa))) (q (q (w 0xb2a00cc3c70032 0x194a012c43307ee 0x125c012840b058a 0x11f41ae849305af) (w 0x19dc0a0812303f2 0xc023818102f6 0x15841e383e302aa 0x4f4004417b8032)) (q (w 0x11ec23e81850136 0x612171c4930e22 0x26c0fe8009027a 0xb5a173c47b08fa) (w 0x48c17182e70932 0xf8c0aa819b0832 0x5ec00c8561078e 0xf9412884b285af)))))) (q (q (q (q (q (w 0x14e42a284830ac2 0x126432380970486 0xb9c10e8221092e 0xf8c0bd812105c6) (w 0x2204bc3c70032 0xb9e04d82e38a02 0xd7425383fb0679 0x19dc0bd82e708fa)) (q (w 0x48c263817905ae 0xf1c1f18155012e 0x502173c0190ac2 0xf8c1718005040a) (w 0xcf61cc84e285c7 0x5ec0ba82e30d95 0x55404b812302f2 0x642b083c707c6))) (q (q (w 0xf66046846086b7 0x1f429381c9035d 0xbac17980090e4e 0xf642a0840b06b6) (w 0x12041738547091e 0x5e429b82e308fa 0x48c0ca819902ea 0x5840bd82d7012e)) (q (w 0xf1c1f18155024a 0x8ca04bc0190ac2 0x84064852d04a6 0xf8c09281ab0282) (w 0x1f4293417b8a72 0x114c22881bf0662 0x4f400485cf0076 0x85c10d817b0a6e)))) (q (q (q (w 0x125c23e81e703f2 0x1b9c09182eb05e6 0x10e42a285410816 0x5541f280990862) (w 0x108c00c856107c6 0xf1c04b841d084a 0x4ec3ba82088077 0x7240d940998242)) (q (w 0x173c03e852700c2 0x641f1812505c6 0x114a0bdc537078e 0x1c9c03e85270392) (w 0x14dc0bd82030282 0xbcc253847d0132 0xf9420582c705d6 0x642b083e302aa))) (q (q (w 0x6840908541084a 0xec31d844d034e 0xee1e38097083a 0x124404cc34908f5) (w 0x158401d83fb0596 0xf1c04b863b0032 0x48c24c80988077 0x55401d860f004a)) (q (w 0x107400c856107c6 0xd7201dc3c7012e 0x183c012812303fe 0x642b083e302aa) (w 0xec1e38097083a 0xb1c248856a804b 0x191c1fd82ca8133 0x11ec09184390132))))) (q (q (q (q (w 0xf8c0aa809b03fe 0x18ec20e80190ac2 0x9401d83c7012e 0x48424b844c8077) (w 0xd7416583fb0c16 0x18ec012803b08fa 0xf8c0aa8097083a 0x661e380190ac2)) (q (w 0xdec012c4c50a89 0x484157403b86ea 0x93c1604097855a 0xf0c1ea4099821e) (w 0x5ee10e82408283 0x8320e4c03f036d 0x7fe1228241012a 0x1620e4c1c90375))) (q (q (w 0x4042718037063a 0x642a1403781f6 0xd8436d421b8a7a 0x94e26285c10982) (w 0xab60ad81550375 0x1152157c4010b81 0x7ec14142d783a6 0xf24098812285c7)) (q (w 0xcc616783f085cf 0x1152088c1110a4d 0xcb433483990bc6 0xfc624f82ca86b7) (w 0xb2a22cc0a10199 0x99c22c445b8942 0xb241c444658d46 0x12541d242c5858a)))) (q (q (q (w 0xe96085861a8593 0xcc2157c11d055d 0x4e434b433185a6 0x7240cd8188892b) (w 0xb4c1e9449f836e 0x91409d87788967 0x12f602186548973 0x102e1ee867f0815)) (q (w 0x107420d80470309 0x130410e8242830b 0x107431d844c897f 0x135e3a083e2889b) (w 0xf62280c17f0e59 0x5d40db43d9887e 0x15a617980308ac3 0x138a2b5c41708bd))) (q (q (w 0x66c1404585887e 0x178e0fa81228bb7 0x22305c13d0795 0xa84142460f8ade) (w 0x7740dc46158bc6 0x185630a82868c3b 0x90a312c0690379 0x4ce01081330bc6)) (q (w 0x22314c0690011 0x37c29746338ece 0x1ce437784a28c77 0x59c23646538eae) (w 0x199e05880c882cf 0x19de00e801b0489 0x129610181f50949 0xa04143803d0bbd))))))) (q (q (q (q (q (q (w 0x1a060ce81c88bbf 0x10722b6c5cf0ad9 0x9022e7c44d0342 0x4d42f146978276) (w 0x135a359c243048a 0x173420e46bf826a 0x1be435e42db85b6 0x1b2607086548b9b)) (q (w 0x14fa043c2d3010d 0x12c236dc5430032 0xd4e32c835306fe 0xa0a1bfc1ef0469) (w 0x4b412246e7853e 0x5c438a46ef84c2 0x195e1fa86568e57 0xb2a3a0c48f0981))) (q (q (w 0x6240dc4783866a 0x19e23c3c003003a 0x5e43a6467983fa 0x1e260e382be8e9b) (w 0x8e23c5c1330489 0x22042c08503da 0x84111833f0abe 0x87411082410486)) (q (w 0x157e0ab81e2867f 0x1fc03d815903c5 0x566090826e80f7 0x1fa137c13b0c11) (w 0x13d23c6c1a70342 0xa54288478f8736 0x14460d2872c852b 0x17a2396c1cd0a39)))) (q (q (q (w 0x7640914791876a 0xe6c283479383aa 0x1cb42454795873e 0xe0430b42138426) (w 0x185e1cf878e8703 0x4fe09f80b10489 0x141a396c46703fd 0x35c171478f87da)) (q (w 0x4e009812a85c7 0x4ae1ee82ad0815 0x177a1eec5d70821 0x35c00445d782fa) (w 0xc2e185842e8bbf 0x1c02217c1810371 0x37417f80670096 0x1e5e39384d68e03))) (q (q (w 0x13b43ca84ad0775 0x7ce0f982bd0702 0x10b2256c3f50981 0x66c2e0442d89e2) (w 0x107a3cdc7810f33 0x1c4a3cec43305fa 0x185c08d479f8ef6 0x1a8c28982ca8f43)) (q (w 0x1e8e3028335066e 0x118a19ec4250679 0x13123d2c2f305da 0x10f420087a78d46) (w 0x123c27047a984d2 0x5743a9877c8f57 0x108421284e68efb 0x21413a44e78b42))))) (q (q (q (q (w 0x8ac0d7408583da 0x8ae39284ff03db 0x11842db83190595 0x139e1e384e68633) (w 0xc3a2d0c16b04e5 0x26c104430f878e 0x1eb621884608413 0x175218cc35f0631)) (q (w 0xf1c26b45d58782 0x1ec60ba841e8f5f 0x1ece0ca81a1083d 0x118423184410d39) (w 0x85619a82148d3b 0x190c34d469d8d3a 0x9040e4876a8c87 0x173234dc13b0e36))) (q (q (w 0x78c2af811f02b6 0x79c31641e38f66 0x874320455f8b42 0x76c3be45cd8ef2) (w 0x1db60e4876c8ed7 0x127a3bcc6730ee5 0x2bc004477d824a 0x1eac177866a8f6b)) (q (w 0xf4a3dbc5670e82 0xcdc23147b9824a 0x12743ab43f787ee 0xfec1c284c48f77) (w 0x17cc22b47bd84ca 0xd6c3dfc3750be7 0x4b40ff47c1865a 0x116612e84588f87)))) (q (q (q (w 0x1bca129c25308bd 0x1702379c5930206 0x72c08d47c582e2 0xaf415f824b049a) (w 0x1a0e0be86828f8f 0x48a379c6f30a4d 0x66407f47c982e2 0x14ba3e5c2a10c2a)) (q (w 0xa123e6c37b0c36 0x1f460d287cf8336 0x15143e6c7cd0a8d 0x1bcc3e9c1030226) (w 0x6b40dd85368fab 0x6b60df805b024a 0x1f5e12681cf0581 0x1e5430b82950f8d))) (q (q (w 0xcbc1df83bd06f2 0x149c08187c78fae 0x151c29c81130faf 0x5543e585e28fb3) (w 0x130405d80bd048a 0x48a05ec2650986 0x3fa3e5c61f0f96 0xb6a3edc2850072)) (q (w 0x48c1fe853d0796 0x1f6c14482a104f6 0x28c26287cb0012 0x2f424184a50dee) (w 0x16d40f3820303ea 0x55426240bd84ca 0xa7415080bb0246 0x2f414182430482)))))) (q (q (q (q (q (w 0x1f543ec826501be 0xa6c32140bd8a8e 0x18960bf862485b7 0x40c3e5c2db0a5d) (w 0x1f5605e87d50fb3 0x1f543edc3a30a5d 0x6743c040bd817a 0xde41b847d5834a)) (q (w 0xbf435147dd859e 0x2f605e85468fbf 0x1f2e08187db0f95 0xd9400480290ccd) (w 0x9942da84c3094a 0x1f863ed86428ccf 0x130a3f1c1df0d39 0xbcc01746a58d4a))) (q (q (w 0x1f9e1fe83e08fcb 0x149a3f4c6f90989 0x1f5c2a347c78f8e 0x1f5c08987d88faf) (w 0x14e42a380bd0732 0x15141bd83ba8faf 0xe6408187d70fb3 0x3c414147d7817a)) (q (w 0xd8c25240f181ea 0x40c13286a481eb 0x2f43eb80f50732 0x2f41cc81030fb2) (w 0x4643e587d28d4b 0x2f42a386a501e2 0xd7c1778388817b 0x6e2078c4c30982)))) (q (q (q (w 0x1a960b882ef83aa 0x1292054c0a90a59 0xfd425684c506c2 0x76409681ba8f97) (w 0x127413384c28fa7 0x3fc21b80588faf 0x66c003809f030e 0x1f663d584e30416)) (q (w 0x82c2d880950191 0x9a42fd85670936 0x1f5c09187d70056 0x123c2fd81228fd7) (w 0x1fbe3c485408fdb 0x167e327859f0011 0x48a3f8c43f08c1 0x6ca3f9c2a3053e))) (q (q (w 0x97409141b3824e 0xa8c2ed47f584c2 0xa7c19f84de8bb7 0x1fd63fa82428fef) (w 0xa0a3fcc68b09bd 0xa9406f86ab0fb2 0x1f6608c86fd075a 0x123c21287210981)) (q (w 0x1b3c1c782848e43 0x1c82367c2a30336 0x66c3564721838e 0x61c38a46ad8242) (w 0x1d5c24e820b000e 0x26c1cb47fb8d5a 0x136c224820b0622 0x1fec151829f04fa))))) (q (q (q (q (w 0xc4616981408137 0x1a8c3f54449824e 0x1d5431f82a30752 0xb4349807c89b7) (w 0xe642c881950332 0x1a4e15184e3050a 0xa0a28fc51f0501 0x117a3fdc4e3071e)) (q (w 0x1a223fec40103c2 0x1c842a046898546 0x1b3c3f580b70182 0x1ab2060c113091e) (w 0x10dc04d46ad8546 0x1ab43f580b70d46 0x150204dc1130182 0x1ab61ba80c18e66))) (q (q (w 0x1b434987eb016e 0x82c002800701c2 0x40c04d865d09b6 0x18aa036c5370226) (w 0x2dc2a0809b838e 0xea26dc4250bb6 0x2dc3f7462b87ca 0x136c3fd82890546)) (q (w 0x2f408187d900da 0xa8c3e7406d8a6e 0xa140ca87788d27 0x1612390c2a30d26) (w 0x1ea43fe47798546 0x1c841c787788f9f 0x1f661c285908e43 0x61a3f5c6ab0fae)))) (q (q (q (w 0x1a4c1cb80470832 0x138414184e308ee 0x1bf41d682a501be 0x200612882bc8fff) (w 0x14e412885750a81 0x17741dd48038a8a 0x100c23145dd896a 0x1a2e34584e08807)) (q (w 0xe5a402c37b071e 0xeea23bc4e108ee 0x11c23b88078732 0x9444028285030e) (w 0x1b12402c51f06f6 0x201429c46c587ca 0xa244008538900b 0x10fc2188545100a))) (q (q (w 0x2002401c5371006 0xdec12887f90512 0x40c40185450a72 0xc02036c0bd00da) (w 0xd341cb80470832 0x37c27087ab09c6 0xc0637e83ad054a 0x10662a081c70f81)) (q (w 0x1f3c09146fd84ca 0x10c421f851f03ea 0x91237ec5370dfa 0x130c26080bb0b2a) (w 0x1bf4151829f09b2 0x5dc32540bb84ca 0x101406485e30162 0x1a8c16584c5005a))))))))) (q (q (q (q (q (q (q (q (w 0xd8c14280a504ca 0x137c3fd838f0752 0x9942da830109c6 0xbfc20f43a98cba) (w 0x15043fe8122880b 0xea414482a30f12 0x14dc08180bb0cba 0x994058878a8177)) (q (w 0xc0405d81188753 0x2f403682650b6a 0x80c34987388177 0x1f2180c2830246) (w 0xce400480290cee 0x6842b984a3058e 0x66c3bc81a70886 0x138c27085b50242))) (q (q (w 0x91409980088673 0x4cc05880088267 0x16d41c780e30672 0x194c0c180088267) (w 0x164419b807c8673 0x11dc0f08039007e 0xce42188187008e 0xc04349802b0c3e)) (q (w 0xa0c10181f50e72 0xe62da8133050a 0x38c13e864f0011 0x61e30c853c8267) (w 0x1514091837b026a 0x80c3478243014e 0x14f4188853e83c3 0xd1c21143118a86)))) (q (q (q (w 0x187c09a83cb0622 0x16d412281250246 0xce613d829f0546 0x14f41a3c37b0c31) (w 0x11de1e686bf0a8a 0x2420284310fdd 0x29c058812308ee 0xa8c144827b0672)) (q (w 0x40c2da80bd053e 0x60c09a83108673 0xa1c09280090246 0x78419c82410c9e) (w 0xe4151829f0266 0x4642da80bd0a6e 0x1b405e80bb0ffe 0x155c1bd85dc8073))) (q (q (w 0x48c1c787790aea 0x9743f982490602 0x1b405d803904c2 0xe605e81030a6e) (w 0x149a036c3650b61 0xa6c2ac40bb8b76 0xa7433740bd8a66 0x78613386a68267)) (q (w 0xc061d0839d0a0d 0xc4629c88010a89 0x151a19cc5e30fe9 0x2da1cec5350fc2) (w 0x6fc0e3854107b2 0xc02251c2bf08ef 0xe429d44df89da 0x16560b582788a67))))) (q (q (q (q (w 0xb5c1de82890679 0x14ba16bc333057e 0x151a199c1130326 0x644081833d8cca) (w 0x644089839c8323 0xaa42c241918206 0xb5c2a080b7073b 0x4642938477075a)) (q (w 0x14dc29981910206 0x16160ef83d885af 0x1e242a08653816e 0xb5c089852f0516) (w 0x14dc08185330322 0x40c19986f30323 0xaf216bc0390a76 0xeec19583010dda))) (q (q (w 0xa2c1bd8301877e 0x149c089852f0a8a 0xb5c0e081c50386 0xe429b81030a76) (w 0xfd426240398322 0xa2e21884e28323 0x147a076c0ed0509 0xc6c35142d783fa)) (q (w 0x4cc07d80f70986 0x4ce0508267053a 0x654004802900f1 0x154142820702ee) (w 0xc5403d42078542 0x1b34221831d087a 0x1ee2b383850d46 0xc6e015814f00f1)))) (q (q (q (w 0x3f218ec1770509 0x15d405e433380aa 0x178c37340bd857a 0x65403c44438246) (w 0xc6a299c61500aa 0xa1c1508123007e 0x1ac4101868f0506 0x14cc091431b8096)) (q (w 0x1ac4014861f0cee 0xa1c0a785bc8a67 0x3da30ac2030d1e 0x66615082850332) (w 0x20a18ec2a10639 0xa400e83c90bfe 0x15f410386470596 0x5e40ca838b0756))) (q (q (w 0x3f4051809f0416 0x66418e8283050a 0x65606f82a100aa 0x48a0ccc2950f29) (w 0x1be435d43ab843a 0x48c01585bd02b6 0x6a22ffc26502ee 0xfc426146478512)) (q (w 0x119623286a3005a 0x138232ec1df0cc1 0x127415384650762 0xaa4199466184ce) (w 0xb2c1ff84c48667 0x1004262466f8d46 0x28c1b180fa8cef 0x131426186c30596)))))) (q (q (q (q (q (w 0x99423286a30556 0xe9c05180f886c7 0x1a3e05080c2874f 0xbcc316823f0195) (w 0x130c24d82cb0f7a 0x32e13286a3098a 0xa4615483b10521 0xa443db80cb03fd)) (q (w 0x994090811d0552 0x130c36186dc8197 0x99435187d7098a 0x159c0aa81fe85e7) (w 0xa9c01b462d898a 0x18b409140378142 0x8340aa87408d27 0x3e405c8243048a))) (q (q (w 0x48c30f800900a2 0x1461d882650d26 0x48c12281530185 0x146028809f015e) (w 0x91409180170d1d 0x14205cc0b10c3e 0x198401b405184ca 0xbcc05c858900a2)) (q (w 0xde1d682650196 0x130c2e4849103fd 0x48434e8383098a 0x984360405184ca) (w 0x54e05080c68197 0x94a0e8c2df03a1 0x99409f83f500a2 0x168437881b483ff)))) (q (q (q (w 0x15c1b141b582d6 0x2ac0b242f380aa 0x17aa0b2c24d0496 0x1a8436f4363865a) (w 0x42c2d5466187ea 0x103c31384628d1f 0x6bc1ea83e50cda 0x49c16983d30e22)) (q (w 0x103e29f853d0792 0x1e8c33681df05ad 0x14fc1b18541081e 0xa141ca842285af) (w 0x6bc1ea81610782 0x6429e812705a6 0x198429e42d785ae 0xf341b184490a82))) (q (q (w 0x30a207c5430a7e 0x25409182690056 0xa141058179013e 0x4ce06f81330506) (w 0x103c099868f0a5d 0x94a16bc53905ae 0xb5c030440f84d2 0xaea313c53b0a8e)) (q (w 0x8d424480ab0532 0x48c0a38251096a 0xa0c10381e703fa 0xe942a1852f01be) (w 0x1514128837b0bfa 0x14ec29c854700c2 0x16c03180650c4e 0xb5c08887c680c7))))) (q (q (q (q (w 0x14dc29d85390a8e 0x37c2c140658072 0x14e42a282850ba2 0x1940d881610a76) (w 0x18e01c853700c6 0x8e411980ad02c9 0x6bc0b0828103ce 0x138c10584da80cb)) (q (w 0x5961c780e10f56 0x1b3c3ab87a90245 0x81e3f5848f0eaa 0xf34105800509ad) (w 0x1fac0b28283040e 0x81e093853d024a 0x15143ff85830ba1 0x14fc03282070533))) (q (q (w 0x23c04a80c280cb 0x9a4015807b0416 0xa0c03286890246 0x18414c87eb02ca) (w 0x19601c805b0a6e 0xa643f5816501d9 0x14dc29c80650a72 0x182031c0630a76)) (q (w 0x91405880090bfe 0x5840d781b1024a 0x1a3c29780df050a 0x151c2cf820303ea) (w 0x14f2032c2650b6a 0x92429985af09ae 0x17f4092806108da 0xf340d781b1090a)))) (q (q (q (w 0x79c10181610a86 0x14bc06f8283050a 0x1942a2837b074a 0x187c2f140618a8e) (w 0xa1410081790012 0x18434280df0506 0x15141bd83a50a5e 0x2da030c0650a8e)) (q (w 0x19613284190e42 0x95412c829709bd 0x177415f83bb0702 0xdec3ff852f0216) (w 0x1ed2032c0650a8a 0x60c3fa807b8162 0x3b62b986c70406 0x1820b2c7f70e71))) (q (q (w 0x14ec01c853700ca 0xecc345406180c6 0x1cc42a040638732 0x117c1c1862080cb) (w 0x48c1f2869d08c6 0x49c169871107a6 0x5e63d1853d0792 0xf3422486570a79)) (q (w 0x6fc15781790a86 0x71429381c70a82 0xee20bcc5390a7e 0xc9c09081950fb6) (w 0x12dc1f284630b82 0x5e42a2825106f6 0x71c2a081bf0a8e 0x5e629c81c50a4e))))))) (q (q (q (q (q (q (w 0x18c25b86c50771 0x9441bd80638bba 0x6fc0bc84770a8a 0x65629c81c70a82) (w 0x1c4432e840f0245 0xf541e983c107ca 0x6429e812705a6 0x1f6c08582da8363)) (q (w 0x14e40d881330a5e 0x9a433b41338a8e 0x99c24984c28363 0x82e2198648840f) (w 0x4ce01c81330a6d 0xfac23187950dc5 0x12dc276853d07ca 0x12d42a184890032))) (q (q (w 0x70c0e081bf0bfa 0xdec2a381c70a82 0x151412880198a8a 0x65429c8133052f) (w 0x71c2a081c50a4e 0x4ce0df80390a6e 0x1eb421883370ee5 0x150429381950266)) (q (w 0x7140e381bf0a76 0x4ce01c853700c2 0x12da0cac1270965 0x1dca14cc25106f6) (w 0x1d4c3d6843105d6 0xb6e2f284c485af 0x14f41c185af05a6 0x80c2f187cb0d3a)))) (q (q (q (w 0x99415785b50b3e 0xae415981f285d7 0x15cc3cc845e83e7 0x17f425b854307ca) (w 0xbac2a2837b03e6 0x15040e181c1037e 0x151c0e28527038e 0xd3417d866685d7)) (q (w 0x16d4261859f01ea 0x6207ac2650d46 0x82c07a854503e6 0x149c2a382eb01da) (w 0x71c0df853b0a82 0x3d60e181c50382 0x31a175c1f30bf9 0x1a8c33784c306ca))) (q (q (w 0x3d403042fb84ca 0x166a07ac1330a6e 0x187c01580090b7a 0xd3628f82010bc6) (w 0xd34076843102c9 0x1504293847707b2 0x7140e381bf0a76 0xe429b813301ea)) (q (w 0x1e443c4406180c2 0x142c01940ed8bd6 0x10ac214833109da 0x26c22b824d0496) (w 0xcb4076869f0576 0x3d614485470952 0x12dc2fe83e70435 0x1512099c25106f6))))) (q (q (q (q (w 0x3b429f813301ea 0x151c14485370a82 0x19b4157854481eb 0xa8414e82510246) (w 0x1a3c088852f0576 0x4ce2a38289057e 0xa7435181b10245 0x444297820b0542)) (q (w 0x151c14482bf0d1e 0xa7433641338266 0xafc34781110a5e 0x151c09981658512) (w 0xaea07ac53901ea 0xa2407a854504a2 0x42c32140f58a72 0x151c099c52f0fb6))) (q (q (w 0xa8414e81228437 0x1a8c0d8821b069b 0x714293820b0512 0x14dc0e3854102f2) (w 0xa5c07a81bf0072 0x14ec29c80f502f2 0x3d603080390a6e 0x3320bcc31301f1)) (q (w 0xafa14bc2cb0146 0xa241c0c52f0216 0x42c18843d5854a 0x1b1414c43eb8a5e) (w 0xfaa207c37b0772 0x14dc15283d508ee 0x1efc33443d58512 0xf5429d4419865a)))) (q (q (q (w 0x128a07ac0f500c2 0x4ca1eac52f0216 0x4ce2a382890542 0xf2c0f185b90105) (w 0x12c22682ff080a 0x14fc015831b0bfe 0x15043c480ed0222 0xea400485470512)) (q (w 0x3d413285b50266 0x14dc030834d053a 0x129412041e38072 0x94c2608383029e) (w 0x53e13284010362 0x4cc1a680df03c6 0x1a620f1c0f500c2 0x14bc15883a5067e))) (q (q (w 0x994099854703c6 0x9020f1c06101ea 0x53c12985e30b92 0x78c0df81c70a82) (w 0x18429b81330752 0x11b2099c0f504ca 0xa1c1e0816d03ce 0x184c0c1844d0a86)) (q (w 0x151c2a080ed0a7e 0x20c1d3821481db 0x594088802b0096 0x37c00480ed057e) (w 0xd34130861f0b6a 0xa241d2852f0542 0x3b62a2837b0a8e 0x1514297810b0f99)))))) (q (q (q (q (q (w 0x18541758542829f 0xac2da80df0012 0x53c1a682610c3e 0x7040e281c30a4e) (w 0x151c2a2837b01da 0x18401c85370266 0x70418040ed81ea 0xf542a2837b0702)) (q (w 0x48c29781470216 0xa8c152829f0512 0x14ec030853701da 0xf4c315837080c3) (w 0x13a427280ad0022 0x13fc0b4824d0496 0x49c04281b3035e 0x22c06a4011851a))) (q (q (w 0xf140f785e108e2 0x139c27984ef0a86 0x92c29e853f09d2 0x5840b4816b049a) (w 0x14e411584ff0022 0x1a440804011851a 0x15434e82c70146 0x6fc0e381110a82)) (q (w 0x21614684ff057a 0x1541cc80a30201 0x150429386430d3a 0x6fc0e381c50572) (w 0x62c04282490022 0x2160728547051a 0x14e411581630021 0xfd40ca853c8023)))) (q (q (q (w 0x71c2a0825307ca 0x39429c8011037e 0x21406ac1e10a8e 0x33c0d380fc810b) (w 0x9dc22f85c10732 0x14fc1f2840f02d6 0x71c00c82990a82 0x151412884ff037e)) (q (w 0x151c1468539010a 0x42c3218310810b 0xa3404287db0a5e 0x19bc03240858a8e) (w 0x130c262849b07ca 0x7bc2ca40658d46 0xccc2a1853f019e 0x4441d687ab0d6e))) (q (q (w 0x1172076c5390aea 0x23436c843f0976 0x19412480ed0a82 0x26a046c4770522) (w 0x1941d884e3084a 0x2dc2a081e108ee 0x42c0c94065811a 0x194076c52f011b)) (q (w 0xeb4345406588ee 0x151429c837b04a2 0x14bc085835681eb 0x1942a2825101ea) (w 0xe429b8539010a 0x1f7c262406580c2 0x115c21283e5083e 0x216132832d0136))))) (q (q (q (q (w 0x109426187df083d 0x3d626984d50906 0x10cc26886a30cc5 0xbcc07e4127884a) (w 0xe64093841f072a 0x14fc042854101ea 0x1ca4088816102d6 0x86c13282710cca)) (q (w 0x14dc0308547051a 0xabc2af40f58072 0x14409141338a7e 0x1ff417d84650162) (w 0x7fc09981270416 0x71c0e285410a4e 0xa3410d80f5037e 0x9c403282650a8e))) (q (q (w 0x3d601c853700c2 0x26c34f84c906a5 0x53e1bd832d0cd2 0xee426a83290859) (w 0xed4167803282cb 0x53c0b2839f0c2e 0x58c274811b0a12 0x95412c872902d6)) (q (w 0xdec27f86650492 0x9da019c547051a 0x12240b585a10112 0x6425a85fd0a7e) (w 0xcc0e081c303e6 0x151c2a2828d06f6 0xc9c2f340338452 0xeec1dc82b90113)))) (q (q (q (w 0x3d4019411b837e 0x3d603280610a6e 0x9c423b803701d9 0x104c19083be806f) (w 0x14fc15a816b0af6 0x120c2128431096a 0xeb42a084e109c6 0x15141bd827106b6)) (q (w 0x3b6046852f006e 0xd6c1d6828b0a81 0x924394816b0a7e 0x23429780ed0576) (w 0x3b601b854506f6 0x120c19386070961 0xe6415c84e1077e 0x71c2a0811b00c6))) (q (q (w 0x15141bd80ed037e 0x18401c8537006e 0x42031c0f500ca 0x652008c2bb0492) (w 0x1f5422f853d07ca 0x69400881c70a82 0x25c07280d5033a 0x14e42a382710512)) (q (w 0x117c0d285c08023 0xf940df81c70a82 0x94414c84ff0032 0x151c29c80110a8a) (w 0xbcc1d3866e8023 0x49c20f839505fa 0x5ac29f80850a82 0xafc394811102c2)))))))) (q (q (q (q (q (q (q (w 0x151c01c853704e2 0xaaa00cc26500c2 0xbec23280b100a2 0x149c0ff81330416) (w 0x6fc0e381c50a82 0x4401982650032 0x25c14480390a6e 0x46031806104e2)) (q (w 0x6615581a301f1 0xce0b581ed0b41 0x61424186710a85 0xe6421284dd0c7e) (w 0xcc29f84190136 0xaa412480b70a82 0x9c4046852f0576 0x18c29c84770512))) (q (q (w 0xdc29b801100c2 0xe429b80610022 0x7bc1ae85428067 0x168416583c103ce) (w 0x109429f833706b2 0x117c1f7875308c6 0x6fc0e383e50a82 0xc4408882bb0532)) (q (w 0xde2a2853904a2 0x14604d830b0cd1 0x1b8420287b50195 0x146402885410862) (w 0x2e4091853f09e2 0xa9c0b0816b02c6 0x14bc08887290552 0xafc124825504b2)))) (q (q (q (w 0xdec26382bb011a 0x14614480370a8a 0x2bc03c804b0011 0xac0da824300b6) (w 0xa9c09182610c3e 0x19614485a103ce 0xa5a042c10b0601 0xac21886e10ce6)) (q (w 0x194091853f04c2 0xfbc042852f054e 0x70c2a0852707b2 0x6fc0e381c1038a) (w 0xdc2a2837b00a2 0xe429b80330512 0x46008806300c2 0xce23d820908f9))) (q (q (w 0xe5a01bc1a50839 0xd0c28140398682 0x1861c684e280a3 0x18e10c822308f9) (w 0x1ed2032c1090a4d 0x1d5a042c2430c9e 0x14b2046c121092e 0x8741064097821e)) (q (w 0x19a426484508137 0x2e619683e70ac6 0x133a065c0af03ed 0xc543c640d5884e) (w 0xc2072c447088a 0xc603c807f05da 0xb8a076c15f0ad1 0x36c18e40f5853a))))) (q (q (q (q (w 0x42e12f84be8213 0x17c2087c2630c59 0x47c087411b85d2 0x49e16385a6821f) (w 0x22099c2d30a79 0x1e94017414f8402 0x58e08f87c2805f 0x10ba0b2c77b036d)) (q (w 0xa8c221416980ce 0x5dc221416b850a 0x384004416b82d6 0x27c08980c2830b) (w 0x6560c082928327 0x6be0bf8201050d 0x1b2a0d9c5df0b05 0x19c30e41b5840a))) (q (q (w 0x6be0d780088383 0x70e0ed812d036d 0x1c5a0e2c25d0485 0x132c2a341e3886a) (w 0x7ce10e870883db 0x36e2c180db0365 0xe9c03f802d0f05 0x70402580670b7a)) (q (w 0xd14028407f83ba 0x6ce00d85ca80a3 0xa0a0fbc17d050d 0x7fe144829b0c76) (w 0x826294868d0a95 0xc42106c3f50d41 0x6fc332421b851a 0x1184200860c8453)))) (q (q (q (w 0x100435d422b88c6 0x354255865a84a7 0x150206ac32d0cd2 0x7740dd42558eba) (w 0xa1e0ee83f684ef 0x1502145c4310ce5 0x127c22f4293865a 0x14b4082852e852f)) (q (w 0xa0c0fe87c8820b 0x4f437f429d850a 0xa8609887e6853f 0x6da152c1090245) (w 0x4404b42b182b6 0x178c3a2824285c7 0x1d1c12242e98246 0x13da174c2e9025a))) (q (q (w 0x2a429c42eb8d02 0xbb624981228153 0x51210fc21f0fd9 0x16c397401d803a) (w 0x130a17dc32705e7 0xf320bdc25f02f6 0xa7c0db84d702ea 0x19ac080430183aa)) (q (w 0xc6e0d380fe8617 0x140a0abc15702c5 0x1812045c3510116 0x1e0218ec64d0342) (w 0xc4c0664321886a 0xcce00384bc8653 0x18219bc289057d 0x18621c87b3033a)))))) (q (q (q (q (q (w 0x175a0cec0670d49 0x6c219fc2eb0476 0x2dc2a243438d46 0x75c38e8706868b) (w 0xd4e0eb873486a3 0x98c1abc12d0ed9 0x18e417083da86b3 0x102c3cb82d086b7)) (q (w 0xbbe0ba82ee85a3 0x866111821908fd 0x182a01bc175006d 0x1312111c62503fa) (w 0xaf21c0c2450bee 0xa404043a58492 0x1cc0bc43a780d2 0xea61fc846282f3))) (q (q (w 0x20e02b83350105 0xb6219ac09f01f1 0x1f541a9401f803e 0xec621384d085b3) (w 0x760dc801d036d 0x7a1eac1210f75 0xea40dd83df05c2 0x170200fc3f90262)) (q (w 0x642170c45f0a22 0xb821ecc4ad0dee 0xde428342e18f8a 0xe8c1de43db86ee) (w 0xb403b830a87bf 0xc2e14684d480ef 0xf0c30c837505b5 0x17dc15042db85a6)))) (q (q (q (w 0xd5424543ef8d7a 0xfde146830b09a2 0x161a205c1130efd 0x17b2207c7ad02b6) (w 0xbc606180c705e2 0x1d60648075018d 0xd62189c3130631 0x7d410187e902b6)) (q (w 0x1dbc0db4319847a 0x48a209c1f50386 0xc6411f81f505d6 0x59e0b385428633) (w 0xb6e29e82db0a7d 0xdf430c44198a86 0x14f405880a70a5a 0x1ab42614429829e))) (q (q (w 0xfd42a1846d0906 0x10a41f183e10782 0x8f410181e7012e 0x53c01180b1047e) (w 0x150436985468047 0x954229414f8a7e 0x104a1f1c5410a8e 0x8fc27b441382fa)) (q (w 0x8a214c5370046 0x15b420c43198632 0x9f40b583ef0796 0x8fc05382030852) (w 0x14dc18c8023047a 0x8f60bb81a882d7 0xc10080110165 0x8e0b581ab0046))))) (q (q (q (q (w 0x2ce08180790221 0x1160c180450d0d 0xc6001804d0061 0x13612283d90285) (w 0xaf42a3829b0a49 0xb042dd81bf0062 0x98c20087e882d7 0xa9408282bc8307)) (q (w 0x60c02682650492 0x80c0fa80230006 0xfc01e82850512 0x77c08a816a807b) (w 0x8f20b5c105022b 0x1104029804904fa 0x45c018833b061a 0x5dc01e811b02d6))) (q (q (w 0x92429b82a50246 0xc0c1804d04ca 0xc60fa82030046 0x3b40d3807d0175) (w 0x924001846308c2 0xc408a8265020a 0xf409182a5020a 0x13412482650a6e)) (q (w 0x7d40c180030046 0x30c1c440318406 0x49c25285b10986 0xffc23080230232) (w 0x75c3f487d1005e 0xba4152823b0e76 0xc40be81c10826 0x7d410082030306)))) (q (q (q (w 0x1902017c0030046 0xba4175833f0276 0x8c0fa820302fa 0x7d435c82448063) (w 0x1acc2e6403d8046 0x8c101803d0476 0x15040e383e2807b 0x80c3f483e50a6e)) (q (w 0x1fa41eb804503ea 0x7d4101823b0286 0xc401e811d0006 0x92405e4045805e) (w 0x99429b8109020a 0xc401e8045048a 0x1072017c023005e 0xe2c23d403182fe))) (q (q (w 0x1160fc81c4807b 0x144c256838304d5 0x47409087e30922 0x5442e18122809b) (w 0xc393874880a7 0x59203ec13b09ae 0x91205dc123025a 0x65c02940bd8046)) (q (w 0x90c12386d10b8e 0xdec2b140538406 0x41609e867e81db 0x118a05ec0bd0481) (w 0x1a5c00841098802 0x45e247847a822b 0xc2065c25d0195 0x76c00f40318eea))))))) (q (q (q (q (q (q (w 0x1fe089807e803f 0x1fa08cc17f0371 0x1342df407f81ba 0x7da026c7810c0a) (w 0x94429c40e381c6 0x4b6099836c8237 0x48a0a1c24f0579 0x173c0dc416b83e6)) (q (w 0x6600c80fa82ef 0x56e385815b0e25 0x5f615185db09c5 0x720c1c33d0a75) (w 0x15941df419782ea 0x1aa0e3c375038b 0x15120efc005000e 0x5f4091411b8236))) (q (q (w 0x7ce1b084a682fb 0x7de3d581a50c7d 0x149a100c1d502d1 0x4ba0e9c54103a6) (w 0xb9c3cf412f83b2 0x154211dc11d0792 0x8f629a85310536 0x108a11fc49704ad)) (q (w 0xefa121c41b0ed2 0x32c307410d821a 0x18c4121424784ba 0x76c0844257878e) (w 0x4de24981368213 0x1662135c3e50f71 0x13ea13ec323060a 0x9d41398035031a)))) (q (q (q (w 0x3ae16e80ea850b 0x30a14dc1db06ad 0x254047827b0e8e 0x27c1d6870c84f7) (w 0x1e4c2c18763054b 0x12da16ec103012e 0xe7c1d981cd0f1e 0x122424385e90576)) (q (w 0xaee2a0853f0762 0x1d7c15d8579036d 0x9a40a8815d0a8a 0x9c408e81ab0492) (w 0x9ec10842e78a8e 0x464034876301b6 0x46608187930056 0xea42a2811b0575))) (q (q (w 0x5e430c853d0542 0x29c03d85f706ea 0x151c1738193019a 0x27c06b80070056) (w 0x174a03dc1030b06 0x14f42a085450236 0xc5c09882e10d46 0x1e40dd82ad06ea)) (q (w 0x1ec06687d30102 0x160c0158763013e 0x40c14482e70232 0x17aa08cc79305ba) (w 0xadc23085410526 0x2429f854700f6 0x180c039806900ce 0x2404f80fb01ee))))) (q (q (q (q (w 0x474034806701b6 0x1ce28081030b06 0x27c0a8832901f5 0x2043b181bb01ae) (w 0x46403987930056 0x40c3c982dd0b06 0x173a039c11f012e 0x1e4c14080090446)) (q (w 0x1404342871503ba 0x1ee13881ab0af2 0xae415a87910bd5 0xa406180a7046a) (w 0x7ec10b85390012 0x28408181e703ea 0x36c06f828281b7 0x1ec29f85470a82))) (q (q (w 0x160c039834d0d06 0x18cc17840db812e 0x170c07d805703f6 0x77406f80f70506) (w 0x25c08180a101b6 0x1cc2c1834d0d06 0xd4c31480e481b7 0x5c402a81a90e56)) (q (w 0x1a0c06d87930246 0x1cc1a6807b0206 0x46c25a407b8b06 0x30c24183750162) (w 0x36e2a28227019a 0x48406d82210ead 0x29c11a40db87aa 0x39629c811b0186)))) (q (q (q (w 0x36c0f381f5042e 0x28434180d70012 0x39206bc34d07aa 0x1b9c2e181e703ea) (w 0x2841a683d501ae 0x30c010862481af 0x15e438a87450012 0x1dc06b82710356)) (q (w 0x2841a6868303ba 0x9241ba84b680ef 0x14f406180c507ce 0x24014829f0ece) (w 0x15041ea854501ea 0x30e28080a10d06 0x11641d382a50169 0xc4c10a802d0816))) (q (q (w 0xb605083af0cd6 0x12840048215074d 0x30c01686510e1a 0xd3434180a100ee) (w 0x1a401486d6805b 0x48c39580090053 0x1ec341802d0f26 0x25c0398583069a)) (q (w 0x17442aa402d8206 0xf0c31740738a92 0x1adc091407785a6 0x30e0d6814080f7) (w 0xce2062c265027d 0x119c2ae40d78dde 0x1e0418a860481b7 0x1eac10f856681cb)))))) (q (q (w 0x3de00e801081eb 0x1f9207ac1f701e9 0xcbc086411982be 0x160028494821b) (w 0xb0415e81bf0c8d 0x57e08f85ee827f 0x4ae393813d0255 0x1132002c0b10009)) (q (w 0x196c2a041798062 0x16c19241a98a8e 0x11a428e83f6835b 0x7a42088725039a) (w 0x73614683b1084e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(2,8929061901823173140615),(7,1842016232757452818),(8,1425561),(9,10847144907794660253719),(12,623988277582909994478114914452),(14,8486322025807343861928),(15,1085494518957334697),(17,1121499123834839191),(18,127557845844088),(20,435807790716356108556700885127),(22,102816082436129),(23,9298280512273448853643),(24,1058470169796796589),(25,9003105606937009897652),(27,1058470169931014317),(28,120959836307539),(29,15570763865),(30,134156727894237),(34,1094475326912929942),(38,5111783787710920992413176068178065),(40,4243124977508542398470),(41,1094477526070411414),(48,139103992946861),(49,133605830926517),(50,10470162465),(54,134702188167317),(57,9150639002935414358048),(58,65288783350142316842197135),(59,544998784414605415),(61,9335110968167825211549),(62,8523413677836462317741),(63,8892118859784725340299),(65,72845344589573134576918664),(66,828762948696744074),(67,513466988275335248),(68,8892123343588780810296),(69,28110587807869520008265734),(70,9335147007963584495797),(73,100065961238662),(75,1245217),(76,3691380761),(77,1103514962096447634),(78,63475173277808086433841299),(84,12215058455),(89,792711609139134497),(91,139104932995244),(92,563016481458937944),(93,70729023460508926341406892),(94,1121499123901980838),(96,16106848288),(97,4243233078742872367119),(98,1121523313090437255),(101,100617461899411),(106,563016481458970716),(107,6899906538517992513686),(109,9298280541962477576307),(113,102816284008587),(114,1121528813870227632),(117,1866202061345908189909284039139354),(118,66528239034471),(120,1121530462466408600),(122,1139547611231650008),(123,8486322025807008301209),(130,1040455772226838663),(131,8120827936),(132,1121528812326477993),(133,1121523862846480534),(134,5905784849),(135,9335174016363987919017),(136,1179681),(138,1040432681274720409),(139,1139547611231699154),(140,128102769434758),(141,16644489273),(147,14295900304),(149,9150666051479267565703),(150,15435759698),(151,96218610016391),(153,1884231),(155,1121529913650462901),(159,8707642418994327519264),(160,517972787932479526),(161,32989040082969),(167,138554573144168),(169,65288783476248604570755222),(171,8929061901823307538601),(172,136351858401432),(173,1040455770481967273),(175,131953543487632),(177,8929061902373466005673),(178,8633913992795529773222),(179,1089999768120098866),(180,1058442681200550027),(181,1139531664017686696),(182,138555109056627),(187,76171182131347187582713998),(188,76171182131347188388061354),(189,1121515066753458342),(190,9335043396031472877736),(193,138550947741728),(194,102814740201606),(195,15435759638),(200,1121528813870317752),(201,55616380669045303061651592),(202,129207784300683),(203,71032878224385271357874344),(204,563001085544341544),(206,842269349196734603),(212,1135039054674198608),(214,9597222982),(215,71031291808897980798419078),(216,1121528812863299737),(217,70729023424472431063023751),(218,133605830877331),(224,1085463728873414795),(225,1085468127255675049),(226,131951059730464),(227,131955959136288),(228,96768768655499),(230,309521281765379585857793957930),(232,297140974715045566830726447156),(233,16107307057),(239,9866182799),(240,136901614207129),(241,9150670557278186627245),(244,562982392705753130),(246,138546317598781),(249,1135043461982658740),(251,1139547611231649965),(255,102816283598909),(256,1058442131310518411),(259,1121529912375025817),(260,1080963975791575094),(261,1085496716571312273),(262,1121528813870399705),(264,1058448728716075162),(265,36272091640024608841080881),(266,132505379938449),(268,133604757184693),(269,1116992771535101984),(276,97315168149536),(277,9187564045424129376432),(285,70730536107033769406750889),(286,138550948626493),(287,1139544311152943261),(289,1058470170803470504),(291,824258249356419210),(297,1121528812863414441),(298,131957099831405),(299,75264598447103409489789108),(309,128104312660038),(310,136351858475181),(311,1067480117562171565),(315,1085463728604979342),(318,3911128624576628064326),(322,262461424392744853085664690216),(323,1085494517279613073),(325,1139543212648112304),(328,139101979648157),(329,1966161),(330,224858516987944),(331,72846414752945283790135462),(332,8121024567),(333,1085468677548400809),(334,8965964399368870363290),(335,1040428282691068039),(336,1121523314097250473),(342,128104850071694),(343,9298280541963685331113),(344,1049434931854647462),(353,186372858675272),(354,14564303000),(356,139104530301141),(360,9150666051479267565734),(363,1139543212648005808),(364,9187564043223696793773),(365,9187532517476347568150),(369,1425441),(370,75264155684704996470218931),(374,1121531013698519208),(375,1058442131310518414),(377,9597411408),(381,14026924135),(384,8929264559408224190609),(388,96768768458795),(389,68726725247035),(390,114912589840528),(391,9335174031210683621558),(392,136351656149024),(397,71636972226331059042861204),(398,1121528813870252205),(400,9187564045425672847533),(408,4427691501835755511848),(409,96768768565387),(410,66496823744058005826723980),(411,12683968544),(417,1121528812057993369),(418,139104395559032),(419,8121016342),(422,103916399558813),(424,1085495065290580110),(425,1085470876840091821),(428,1121496924341788841),(429,127558852821201),(430,133605831123122),(433,68727060914224),(447,517946396499173398),(448,9187523493234663153830),(462,1139543211641249949),(466,12415631392),(469,134702188298408),(472,563013732679901244),(493,27381145676),(494,6457108101409060773986),(495,68724845707293),(501,136351656935484),(504,1121531011081502901),(505,108807751488354105707528262),(513,1085481872895901865),(514,129758144053387),(516,9150670557827942449320),(519,1139543212648169641),(528,9187577560622870315190),(541,16108036204),(549,9298244509318174605513),(551,544997683224838176),(557,1139545409590984885),(598,1121530463808970936),(599,544997682687901728),(604,75264635363083714307678358),(619,127008760971398),(629,224851335921670),(630,224853617901608),(634,222656742391880),(638,3350827),(639,68723436617776),(640,1058449279075877039),(642,6912933970),(646,7584145482),(647,132506923581645),(656,264944558653512676857186967592),(657,11878760480),(685,13624025158),(688,1058442681200779430),(689,544999334170386520),(690,16107307089),(691,1139547611231617208),(693,8892389116999019921579),(695,828762948495417479),(696,76473524293741835720483018),(698,62126165450784),(699,1080949679992578107),(702,1094477525801844870),(703,563016481123033141),(704,1085496714558021771),(705,1277985),(706,139104395567249),(708,10537361542),(709,1040432131049119914),(710,792729753295634571),(711,1040432131183337622),(712,16980353224),(713,2031705),(715,1121496924475826326),(718,9187573042176412975271),(721,1139547611231748312),(722,102816485294234),(724,1040432130981970062),(725,68722698223645),(726,128650578813027),(729,7563885732483294199948),(730,842274297670213779),(731,132505715417264),(736,9298244509318241452204),(737,102816753819802),(738,98967926169768),(741,8633913992245169733770),(744,66524144861216),(746,134705409056818),(748,9335043359741414146080),(752,517946946456313882),(756,563012083009683516),(757,563012083009585200),(761,9187451427389522444336),(762,1139543212648243404),(764,1085495067504246816),(765,136905573990569),(766,563016481593032760),(768,1099011915513651410),(770,1121528813870252208),(772,130303873360038),(776,61057026490673648194666635),(779,222659493994568),(780,6912933910),(781,68725382578205),(783,100616656593031),(785,4698071065),(786,8670811983992216232071),(789,12348891225),(792,1121523315976634537),(794,1121529913046130869),(795,1121498023584923801),(798,1121530463808970968),(802,1121529911972389045),(805,98416425255046),(806,1121528814205984976),(809,139104932995217),(810,792729753094414482),(812,37783101318056363772248104),(815,1121528813870399688),(818,68723436552224),(821,139103053611165),(822,132503232192657),(825,132506990485680),(826,76171477315286115515269330),(828,1139544311555645621),(829,6241755206),(830,1522279352120279110),(840,14832697501),(842,7584055328),(843,1040432681274720431),(845,1040432681274704047),(847,8389304400),(848,127558852821209),(849,136903761952921),(850,842269349196734606),(852,68723436617760),(853,1139547609687875765),(855,1121529912375042229),(858,1139540462862180509),(859,1139539913106366621),(866,132502963167313),(868,842269899086971035),(870,1139547611231781064),(873,68727060914280),(874,1121529911972421813),(877,15503081578),(880,1139547061341741273),(882,1121529913046376658),(884,1121523315305160857),(885,14026473504),(887,824254950418882710),(890,76473745654662473696542925),(893,68613440138143526198296711),(896,1058442130236776587),(897,1058449279075868826),(898,1094503917571219660),(899,1085463729074946190),(901,1044962122311000233),(903,128107668996300),(904,1121529913046163637),(905,1040428282691272873),(907,9150670557827942441133),(908,563012079787966481),(909,1040432681274695830),(911,32438814482449),(913,517946396499173414),(914,68723436568618),(918,6863017558368784269427),(919,6912868366),(921,7584022560),(923,6936818043812968784040),(926,824256600088977543),(927,102816283992218),(929,1094503917638443174),(933,9335169526511208620205),(934,1139539913509134509),(935,1139539913509036205),(936,833266548525547670),(937,1139543212648366256),(939,9335151511563211866284),(940,1058470170803527855),(941,1058448729185837225),(943,623994626140594960057253593254),(944,1040455770549117063),(946,96217066512527),(948,130304208887976),(949,9335137971074227364009),(950,828762948562706598),(952,132503232192687),(955,1085496717980590253),(958,8744810635517526138919),(962,16643653664),(963,70729023428980979902242951),(969,98967926202513),(970,224308761436232),(971,127008760971407),(973,623997044324487282614945054891),(974,132506923409578),(976,4612104892778641981480),(979,1121523864255791257),(983,1094503917570801798),(984,1062978718233125037),(985,129206173704365),(990,1121523314298642585),(1001,824254950418817166),(1003,1139547609419391129),(1004,1139547609755230361),(1005,10470006877),(1006,598038),(1009,1121528812594897041),(1014,9335174031209408135340),(1016,1139543210835968173),(1017,139100906021032),(1027,14831779872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082233,get4 s2082233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x73423481d108a5 0xd540f484110e4a 0xc2c183828d0762 0xb7c29041d1884e) (w 0x114c126830703a2 0xec41aa84ff0bd6 0x746213830b051a 0xaf20bcc17f02f1)) (q (w 0xe8c30d83df01d6 0x7a6325821081d7 0x5920fac2670f4d 0x17620aac11d02aa) (w 0xfd41ad41fb8732 0xfd43cd4217863a 0x88e1b2831a843f 0x62400480af02b1))) (q (q (w 0x5560aa846282b3 0x89e1e3850f0e09 0x9d2138c4810a85 0xb0213dc28f03d6) (w 0x332140c11b03a6 0xb4088428382ba 0x1e4a152c2e3051f 0xaee34b869b03f2)) (q (w 0x81439287650611 0xe4402442dd83ce 0x2140b980670666 0x2ec02a82dd0902) (w 0xaec1e486350f26 0xa942c185470a76 0x44404b826505c6 0x14e40e885408577)))) (q (q (q (w 0x83c29f85470a76 0x12a40df81dd0f26 0xb8c08882bb054a 0x5840d681b883a3) (w 0x17ac0a681cd0662 0xed41cf839b0352 0x12a42a082550616 0xaec29c853f03a2)) (q (w 0xb8c152853b0a8e 0x11f43f182ec8353 0x58439281e706ba 0x13415783c9003a) (w 0xaec2a3853b0352 0x7441718111054a 0x14ec0e986648353 0x19d424c8600835b))) (q (q (w 0x7bc1258284839b 0x75c2b0414b8296 0x956130829a83a3 0x4da142c0670c21) (w 0x7e42a14137878e 0x7f60fe854283f3 0x150a14dc4930a85 0x11ec2a142a5892e)) (q (w 0xb7623f85428577 0x150a16fc3c70a85 0x119c1e642e18afa 0xb9e23a854285c7) (w 0x150a174c4790a85 0x123c2a142eb88e6 0xbc61a4854285db 0x150a182c34b0a85))))) (q (q (q (q (w 0x12442a142038406 0x8161028542860f 0xf2a184c59d0a85 0x19142a1430b88ce) (w 0xb2616485428627 0x150a18ac5710a85 0x10842a143178d5e 0xc9638885428633)) (q (w 0x150a194c6d50a85 0x19e42a143318d9a 0xcee31a85428673 0x150a19ec5670a85) (w 0xcc2a1430f861e 0x18e03185428067 0x150a046c08d0a85 0x119c0b1433f8c02))) (q (q (w 0x6d60da854282c7 0x55a14ec29d0a85 0x45c2a1415788ce 0xd262d18542822f) (w 0x150a180c4670601 0x8642a1434b8e86 0x13602685428433 0x150a01ec03d0a85)) (q (w 0x119c0b3405380a6 0xd5e372854282cf 0x150a0fbc1f70a85 0x95c2a1435d8fda) (w 0x8fe11f854284af 0x121b0c7050a85 0x3d42a1400588ce 0x26e233809a81eb)))) (q (q (q (w 0x150a1b6c7af0a85 0x81c2a14227844e 0x1160228542840f 0x150a0d4c1a90a85) (w 0x4dc2a141cd839a 0xe0e2bb854c826f 0x116a1c4c1130b65 0xe9e27184e1087a)) (q (w 0xea62a0856508a9 0xaea1d7c2df0079 0xb7c0bc43b38682 0x4f41e083dc82f3) (w 0x3221dac0690256 0x1c8c29d41198232 0x4740b8801c8783 0x8d40098232878f))) (q (q (w 0x8ce1fd83488027 0x1b4052809104e1 0x48a036c365044a 0x5d41714091855a) (w 0x2960dd81b70f2e 0x9840dbc13b0246 0x57e256815e855b 0x2426b818105c5)) (q (w 0xe1c07282ca86cb 0x3962db8605024e 0x64431e82210245 0x36a093c1db03ae) (w 0x113a06dc65f041a 0xaea106c25106f6 0xd5410942218906 0xec42f482bd057e)))))) (q (q (q (q (q (w 0xc1410c80fa8427 0xd3439b435581b2 0xaf41258538870f 0x83c1c3829504a6) (w 0x74c0e583db09da 0xe7c1ba81bf039e 0x83e29383a30a5e 0x59c14e81db055d)) (q (w 0x1c0c0f383a90322 0x7fc26684cb0492 0x83c15f82c10512 0x37c1ba828f098e) (w 0xefc1de83a30a5e 0x59e2938111065e 0x7740eb80b70a8e 0x1bec3b28166841f))) (q (q (w 0xe4c35585a50a8e 0x38c18280090716 0x59e0fe83250652 0x1fcc24e83450ead) (w 0x7f6090811f0952 0x15040a7862b0e65 0xf942d683d0829f 0x87c2e0853d0266)) (q (w 0x16940bf81fd029e 0x16aa0fec1210b86 0x1aac2a381ff01d6 0x37c1c7827f0a5e) (w 0xa3c0fe80cf0d92 0x8bc16040eb82ce 0x1c4c2b5870a82cf 0xd3428041fd87f2)))) (q (q (q (w 0x1a4406c80fa83ff 0x1d340ad8122845f 0xb7c0bc817f0672 0x5e621a87b082b7) (w 0x70e0bc81c30245 0x6ba129c1db0375 0x61609c8195030a 0x6be11e85830579)) (q (w 0x1182129c13104a5 0x4740cb427f842a 0xa561fe834a832f 0xa7605382450151) (w 0x98c09a838107c1 0xb7c318413587fa 0xc2415884c484c7 0x5fe08e875b02fe))) (q (q (w 0x7360e682a5067d 0x115c12681990ab1 0x92426283e50412 0x15941de82c1057e) (w 0x7540eb81110413 0xabe0cb81bf00c2 0xa4c34a800f0f29 0x8b439242b18a82)) (q (w 0x7429d81610d52 0x151c1588771078e 0x4741bc83690156 0xf6c18182ca845b) (w 0x13140a784ed07fe 0x8d4124824d0496 0xd04138835703ce 0xf241ba813306e6))))) (q (q (q (q (w 0x81c008822d0352 0x14e40d4818b06ea 0xdd41bc8011055e 0x3d41c58116845b) (w 0x4415783c9045a 0x53a116c37506f2 0x6a409181b104d2 0x48a126c20706ba)) (q (w 0x92c32c417f82fe 0x1aa4241854109a2 0x51c2fd81b1051a 0xd7409185470a76) (w 0x9a4184424b840e 0x1e4c02d81230376 0xedc088853d0e5e 0x9340bf85390496))) (q (q (w 0x81c1bc8377045a 0x6ba0bfc3750022 0x924047841d0636 0xb840048175006e) (w 0xfec08283ab098a 0xe5418382cb04e2 0x65417e838d0722 0xc3c16f82570632)) (q (w 0xb2c18382dc811f 0x1024339830b040a 0xe4409d81390012 0x1ddc0e881d705fa) (w 0x10d408e858102f2 0x5d43a78176820b 0xc1415d82710756 0x4ac0ca806b0012)))) (q (q (q (w 0x55c156413985be 0x55e08f801102c6 0x5de2a28065020d 0x5dc0bcc32f0a4d) (w 0x6be3ed854682ef 0x1f5c09181d70fe1 0x6bc1de41d18362 0x5e60328179035f)) (q (w 0x72e0f581cb09d9 0x43c0db840d05b5 0x14e40c6816f04ca 0x340e5823904e6) (w 0x1bc0df800b004e 0x39c07484eb00e2 0x440d580d101a6 0x14ec1cc80f50fae))) (q (q (w 0x63c13c400b89fa 0x73c0e584ed04ea 0x3d4005827b0e3e 0x11ba005c53b0732) (w 0x3440f8827b091a 0x17402f84eb00a2 0xf6c27a851b0016 0x14bc1d0853b0a4e)) (q (w 0xde41bb839901ea 0x1941df83bd06ea 0x5e426381770952 0x1a8c2c886f48017) (w 0xc9c2b281d1070a 0x5dc00881790016 0x361be83be8017 0x2c032852d065e))))))) (q (q (q (q (q (q (w 0x194c2a340278a4e 0x99425c405d8526 0x8c41b9405f8022 0x47c11d40658282) (w 0x1c63c3816480df 0x1260b9819f0091 0x2bc2e2836503f1 0x31438d869b022a)) (q (w 0x9942d4813b026a 0xbc07140d18022 0x9942b785b50012 0x19ec1ed402f8022) (w 0x34e0558369001e 0x94425a846b0469 0x141424183b281cf 0xd413a40e98ac6))) (q (q (w 0xa140f2403584e6 0x402087c1810f66 0x220b7c0550552 0x15407c833301b2) (w 0x160c04b80a30052 0x1a8c06641738206 0x5a4004417784d2 0x254108801882f3)) (q (w 0xd7c2fa80af0126 0x6605180cd0326 0xdec08d85fd010d 0x17d414187528127) (w 0x1f4c1938092819b 0x5dc2a2834f0102 0x20c05180cd0a8e 0x25c088802b0b06)))) (q (q (q (w 0x1d92040c1db0206 0x14f404080690032 0x20c08f83f902ba 0x76c2c180970056) (w 0xaaa049c1030222 0x47408f822f0ebe 0x640a882c703b6 0x33408f80690eca)) (q (w 0x160c01580830146 0x40c04b811103b6 0x20429e40198126 0x100a00cc01904a6) (w 0x6410a82cb03b6 0x25c2c1802b0106 0x6608181db0222 0x7bc1bf82b504e5))) (q (q (w 0x20e09281408103 0xa4a049c1810809 0x92051c327063a 0x12bc124837507ca) (w 0x96160873308ae 0xa4a066c7590a75 0xe9a0a8c3270c0a 0x9120aec2a70cd6)) (q (w 0xa242f041778ea2 0xac0508122831b 0x40c19980b301f2 0x160c088804b00ce) (w 0x27c0b781228057 0x2ce067818c8097 0x14b2044c089077d 0xfec2c840cf86fa))))) (q (q (q (q (w 0x14da07ac0f50692 0x7ec1dd40f98542 0x12d426582bc82df 0x151a0c6c25b0776) (w 0x33c12d818d02de 0x63629680970a8a 0x17e2073c0e706dd 0xcac258819907ca)) (q (w 0x9641dd83bf064e 0xe3c2e180f0831f 0x3c60c686ab093a 0xb1426082f10e1d) (w 0xc5c14d831304be 0xb2a0c9c18d0246 0x1a84131419f85ca 0x23a0dbc3fd05be))) (q (q (w 0xd841ab8271033e 0xb7c12182fd0722 0x8a402e408f836e 0xc9c14985270c0a) (w 0x33c29d83bf021a 0x105c171419f831a 0x37c06d864d0b4a 0xefc29783270526)) (q (w 0x67c07885470c36 0xefa06dc18d019e 0x28e0c680cf0146 0x37e1dd81990285) (w 0x188c2ba82cd01f1 0x37c2a380b70a82 0x14e4054824f0fba 0x28c0918147026a)))) (q (q (q (w 0x28e06d818d019e 0xa7406dc26b0215 0x97c0678619014e 0x4cc30c80a9031a) (w 0x2a605180cf0a7a 0x8ac28b85ad07e5 0xcac02e866d0c2e 0x1ccc29383270526)) (q (w 0x33c08683bb077e 0x14f4099818d0952 0x7da051c0a30152 0x2a60c680cf100e) (w 0x63418e83270019 0x37c149800c81bf 0x360c681350326 0x2641df81bf02a1))) (q (q (w 0x634067800d0a72 0xb0c33e400d8146 0xefc33d839b0656 0x2dc06040998776) (w 0x151a05bc18d019e 0x33c05b80c18132 0x2a406040b78266 0x28c0678133016e)) (q (w 0x262006c097001a 0x3429640978266 0x92434d811a801b 0xa4c29381dd0112) (w 0x442a283bf065e 0x1812051c593001a 0x2a61fa812706b6 0x49c0c883210c6d)))))) (q (q (q (q (q (w 0x57a05bc00d0dd2 0x2bc04d872d0eca 0x1c6c34b869b017a 0x34132813b01a2) (w 0xdfc159814a8137 0x48c15181ae817b 0x14ec07581ff0a02 0xa4c01281bf017a)) (q (w 0x6ac20680b70a82 0x2f600686e90022 0x53c29d849d02f9 0x9240f381ef0986) (w 0x135c09282370472 0xe640df81d3053e 0x15041498695004a 0x1ba405e82e30152))) (q (q (w 0x44051809b0a72 0x77429340a9801a 0xc9c149832f0c0a 0xdd406980a8817b) (w 0x14e405e83bf077a 0x28c00680110136 0x91c38082e28147 0x1418084d70246)) (q (w 0x16006813b02ae 0x138400082890069 0x5b400983ad09f2 0x52405580ad0906) (w 0x39c0f78723096a 0x1429c811b0532 0x1514147837b0a76 0xf3c00680110356)))) (q (q (q (w 0x605181110b06 0x130c0de85d50f2d 0x8e41248161024a 0x160f7837f0102) (w 0x14541ed82f70789 0x2ac00784710646 0xdd4002836706d2 0x22a007c1ef079e)) (q (w 0xb3c2f080350606 0xdbc15a86a305aa 0x341bf800506e2 0x99c0a9400583de) (w 0x92415c85f28027 0x1f8c09285410782 0x1e4c0918173014a 0x40c00686e90026))) (q (q (w 0x2cc1c44013817a 0x1e201ac0570202 0x27c05f87930eca 0x1a8c02b80350142) (w 0xe6400280a70026 0x14ec29c800f0772 0x4147809b017a 0x160c081800d0022)) (q (w 0x7f2000c0a30222 0x954091400583b6 0x654007c00d048e 0xe5431281e88027) (w 0xc43ac818501ae 0x4a018c195001a 0xffc1f840138eee 0x48c0f081f50986))))) (q (q (q (q (w 0xd600683430d46 0xc2c00680130021 0x6fc04440798002 0x46c1bd80818ba2) (w 0x1e603c85390a8a 0x1ddc03c850f0069 0x3400880010616 0xddc1bc827c80f3)) (q (w 0x4cc1498733077a 0x403c840d0a82 0x34130816280f3 0x48c04181768117) (w 0x15141a380a70a7e 0x4429e808b05a6 0x20e0008079001a 0x994262826b02f5))) (q (q (w 0x36c0bb409b801a 0x26c1ba8187014e 0x20c091853d05a6 0x400680110116) (w 0x224242818e8107 0x151c0eb855306f6 0x20c00680110e96 0x1b141e940898002)) (q (w 0x22404dc2d30e5e 0x66c092870700b6 0x75c00087170c12 0x22600680110106) (w 0xd42051c0010a79 0x26c1e9805b07ca 0x28c04dc1d705a6 0x224132872d024a)))) (q (q (q (w 0x3400880830242 0x8c07180088107 0x2c40c3837b0a8a 0x4406b80a7015e) (w 0xbc38b4023801a 0x341a982a3034a 0x20c00680110046 0x89408c40238002)) (q (w 0x51426184c504ee 0x15140d881e10246 0x34008837506f6 0x8c00380b50002) (w 0xe2017c03f0006 0xbc1dd812d0732 0xbe0008043008e 0x99c05081190989))) (q (q (w 0xdec2a281b10246 0x8c00380b506ea 0xbc0e080270006 0x512003c00d0022) (w 0x1040dc81bd03b6 0x4b41cc8341072e 0x9c06e80070776 0x44001802f0382)) (q (w 0xe0008023001a 0x1e0a2806b0b95 0x6f2010c0210365 0x560648015002e) (w 0x48c13380a10042 0x740ee8027000e 0xdd41bd85450362 0x8c000800d0022)))))))) (q (q (q (q (q (q (q (w 0x5e03c80030312 0x1e00e81dd000d 0x14e2010c1db02a9 0xbe039814102ce) (w 0x341c2815d0305 0x2840178267002a 0x6fc0ee8123004e 0xdac010801d000e)) (q (w 0xefc09680a7064e 0xc0c48017030e 0x8c00680110a7a 0x6ea001c0790002) (w 0x14f404d812505e6 0x3dc0cd8461064e 0x44001811d03ae 0xe0118001001a))) (q (q (w 0x1e091820f01d5 0xdd41bd85450362 0x20200ac00d0022 0x8c2a285390236) (w 0x5c0848006802f 0x4400a83bf064e 0xf1a003c003001a 0x34008800703ae)) (q (w 0xe00080030046 0x4cc39780c30049 0x14f414985410a7e 0xe00080790006) (w 0x904260821d0e59 0x156c121400784ca 0x91c16985410116 0x4440ca80130062)))) (q (q (q (w 0xc2c00680110a7a 0xa5a009c0030002 0x1c2a2401583ba 0x4400a854100ee) (w 0x5040928111001a 0x14fc000853d05a6 0xf441f2802d0006 0x14f408883c305a6)) (q (w 0x14fc000800d0022 0x17f2003c0130006 0xdec21885470236 0x143c01a85450812) (w 0x443bb81dd0032 0x444003830b001a 0x9ca009c0030002 0x115406681ef056e))) (q (q (w 0x106c211842502c2 0x1504286832d05ea 0xc2c00680110026 0x429e80070a72) (w 0xbec23140138006 0x11c200ac1dd04ee 0xbdc17c805100ca 0x542a0850d07d2)) (q (w 0xf44092812907ca 0x3400882d30282 0xf0c08880070a72 0x4c29f80010a7a) (w 0x7e412040018006 0x4006813b04ba 0x99c14d84ac8007 0x32003c001001a))))) (q (q (q (q (w 0x9bc35a401384aa 0xa941d7808c802b 0x5e000823f054e 0xa4433586a30465) (w 0x76000800d03ee 0x7a010c28d0425 0x138200fc1db00de 0x403182a5007a)) (q (w 0x960ee827e8047 0x2409581dd0ec1 0xb7c0e68195060a 0xb600680110002) (w 0x8540b582f105b9 0x17042318591054a 0xfaa017c1210002 0xf5c0118031847a))) (q (q (w 0xa1c0ee8165005e 0xb400880030242 0xfaa017c00d0016 0x23401840398512) (w 0x4016802f0072 0x3400880030016 0x13c375831e805f 0xf41c883050012)) (q (w 0x59403883d70576 0xcc411e82bf037e 0x1a8c260843b084a 0x1c1338375070a) (w 0xbc09b82070536 0x3400580110242 0x1d2017c0010b06 0x7cc0048271012a)))) (q (q (q (w 0xbbc136874f00da 0xcc0ca812b0722 0x90c091807d0eee 0x2c008800105be) (w 0x8142c74039801a 0x162c14f800902b2 0x48c0ea81c90eda 0x9201ec0010276)) (q (w 0x161409140258592 0xe0c1068544807f 0x10e2c1853907d6 0xe401e8031007e) (w 0xbc006800b0022 0xe6132869a8063 0xe400085850099 0xe6006801103aa))) (q (q (w 0x3407a87d903ed 0xa4c0d740478002 0xc40478039008e 0x2c008802f0246) (w 0xbe0008583001a 0x764097836d02c9 0x44000811d0262 0x2c0178031801a)) (q (w 0x143c02c402f801a 0xe4c1c5813901fe 0x7340168063032a 0x484008800105be) (w 0x8fa016c00d0142 0x1360008047875a 0x444027c21b0a75 0x151c00680110006)))))) (q (q (q (q (q (w 0x22026c02f009a 0x1a44038805186aa 0x44c03f828703ba 0xbc0508121009a) (w 0x136000800d0022 0x151a02cc1110501 0xac028404f809e 0x109c0df8399076a)) (q (w 0x14fc2a0836301aa 0x164089804f0a8a 0xb402680170a8e 0x4400181210002) (w 0xe017800d0142 0xe2408083930431 0x6a40e2811300ae 0xe1435180170d22))) (q (q (w 0x4dc103800706ea 0x3401780a10006 0x88c25340038002 0x1d3c20e8395071a) (w 0x5d403e8033006e 0x4400082df0486 0x1e12003c123001a 0x9bc0eb8461064e)) (q (w 0x5200bc00d0022 0x560068011075a 0x153c2ab87190a55 0x159400a8547020e) (w 0x4401e8111002e 0xc0038123001a 0x195407e4015805e 0x1da400681130096)))) (q (q (q (w 0x6840d3805909c6 0xeb4154839d09c6 0x112a00bc00d0022 0xe6434883bd064e) (w 0x1a4406c83348057 0x15403f82870012 0x13c08181110052 0xbc006801103ae)) (q (w 0xfb42bf87a0805b 0x1b4c1b18427029a 0x151429f854101aa 0x5c2a3802d0a76) (w 0x1c091818b002a 0xe5a003c02f0006 0x2417485890082 0x34408a8691040a))) (q (q (w 0x99406287bd00fa 0x5600680110002 0x1ac020802b072d 0x18f432a813d05d6) (w 0x39410f81df0c12 0xfd40eb835108be 0x6a40068011042e 0x82200bc01d0002)) (q (w 0xae00081a903a6 0x5c0e2837506f2 0x34008808f0352 0xbc0008015003a) (w 0x5600380030246 0x150429d80210db5 0x12a40d480150072 0x151c0068011011e))))) (q (q (q (q (w 0x48c0178001003a 0x1372001c0070006 0x15943c24007875a 0x340088013002b) (w 0x1416840178062 0x44098800105be 0x5c1404005801a 0x1400f80310222)) (q (w 0x16001800d0022 0xa54374801f038d 0x4c40188111000a 0x3400880010006) (w 0x6fc19b84e08007 0x2416e81690716 0x32c0fc82a50ade 0x34008800104ba))) (q (q (w 0x68c124813e800b 0xe3410284e3010a 0x80420f80690012 0x48c0ba843905de) (w 0x40058583000a 0x1ea002c00d0022 0x400283ad047e 0x440ec8178800b)) (q (w 0x44400a4017801a 0x4c0578017002b 0x1400bc6ef0c3e 0x3a002c00d0022) (w 0x3e0f181dd02d2 0x44123852302d1 0xe94042401d801a 0x8040348009040a)))) (q (q (q (w 0x8f400e812305de 0x34008800b0b06 0x25a005c001000a 0xc000854506f6) (w 0x142a38111003b 0xbfc0878168800b 0x974123856f0b12 0x27200fc00d0022)) (q (w 0xc1410280af01b2 0x75410080290012 0x44c007801f0246 0x34008800b000a) (w 0x4400b80010006 0x3cc0634005801a 0x1ac1cb801b01de 0x24c1868091062a))) (q (q (w 0x103c145875305ae 0x1b840ed876b0862 0x1adc091800d0022 0x401383ad047e) (w 0x10c4012400b802a 0x3e00680110002 0x340088061032d 0x2c0078042802b)) (q (w 0x48c0238017800a 0xc00280150002 0x136420a80328037 0x3b429e401f8002) (w 0x3c00185410a8a 0xe5c00f80070906 0x27c08980fb060a 0x7640b4800901b2))))))) (q (q (q (q (q (w 0x44005812f0002 0x6c08f83ad001a 0x13a003c017000a 0x2e00380050222) (w 0x3e003801d0a8d 0x3dc20484170575 0x77400c83410906 0x150408d812d096a)) (q (w 0x151429e837b0172 0x44000800b001e 0x151c0028003001a 0x10dc1984005800e) (w 0x3419e83850d46 0x1e7420340078002 0xe1435181810982 0x47c18b82470536))) (q (q (w 0x3413280110002 0x2410280848017 0x342b780010402 0x48c0ec8358801f) (w 0x994008800b001e 0xb9c0ca400f801a 0x814082800900be 0x437785970246)) (q (w 0x3400882650ade 0x6040e181ac802f 0x5c057800905fe 0x151c005800f0222) (w 0x44132856f000e 0x2e0028003001a 0x3400a81e1000d 0x65c1058034800f)))) (q (q (q (w 0x3e006801103ba 0x3c149869f010d 0x4cc0bf80990222 0x151c000800d0a7a) (w 0xc002800b000e 0x10243be809a800b 0x150402281dd0176 0xd1c3e980e9014e)) (q (w 0x34008876506f6 0x44400083c9036a 0xc002853d0a8a 0x149c022803e800f) (w 0xcbc05385470026 0xefc30c80990526 0x14f4099837b000e 0x3400880010a8a))) (q (q (w 0x88425a40078006 0x4096811b0682 0xf24003854506f6 0x48a003c003000a) (w 0x19c3c987d30b1a 0x244024858c8017 0xc8c01d805b05ea 0x162419783bf0e5e)) (q (w 0x2400580270a4e 0x6d419d853d0266 0x400180050792 0x4400382650ade) (w 0x25c2a3400f801a 0x5fc0968341022e 0x3c1e48001001a 0x3e0038003000a))))) (q (q (q (w 0x6d42b7800b0011 0x4400082650676 0x8c019400b801a 0x2c0d4800105da) (w 0xf24003800f0222 0xe0008003000a 0x2405780e100a5 0x410180e30e7a)) (q (w 0xeea002c00d0022 0xc440b784b503da 0x1408d854506f6 0x89c05b40078006) (w 0x34008800102b6 0x1b24170873e8013 0x67435281d500d2 0x34008800102e2))) (q (q (w 0x3d409182d90056 0xdd41bc82070dd2 0x3400880bd077e 0x1c0008009000a) (w 0x17429340098006 0x5fc1df8099065e 0x24000800d0266 0x60038003000a)) (w 0x34008828f0005 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h39 h55 h59 h61 h64 h79 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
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
  have good : Claims4 f s2082233 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1273,Z2691,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,(R (R Z1495 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),Z404⟩,⟨Z723,(R (R Z1901 u97 97) u103 103),Z3613,Z723⟩,⟨Z1065,(R u48 Z2240 48),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R Z2751 u125 125),(R u65 Z128 65)⟩,⟨Z497,Z1534,Z3010,Z497⟩,⟨(R u82 Z910 82),(R u39 Z1962 39),Z3866,(R u82 Z910 82)⟩,⟨(R u82 Z1115 82),(R u48 Z2344 48),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),Z2795,(R u65 Z233 65)⟩,⟨Z610,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R Z3119 u123 123) u128 128),Z610⟩,⟨(R Z964 u81 81),Z2064,(R (R Z3977 u15 15) u79 79),(R Z964 u81 81)⟩,⟨(R u32 Z1184 32),Z2488,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u39 Z310 39),Z1428,(R (R Z2909 u119 119) u128 128),(R u39 Z310 39)⟩,⟨(R u109 Z663 109),(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),(R u109 Z663 109)⟩,⟨Z1023,(R u98 Z2157 98),Z1023,Z1023⟩,⟨Z1227,(R (R Z2645 u119 119) u123 123),Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1282 u81 81),(R Z2697 u114 114),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z423 1),Z1500,Z2978,(R u1 Z423 1)⟩,⟨(R u48 Z792 48),(R u34 Z1918 34),Z3661,(R u48 Z792 48)⟩,⟨(R Z1074 u81 81),(R (R Z2271 u107 107) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z172,Z1341,Z2767,Z172⟩,⟨(R u43 Z522 43),Z1546,Z3071,(R u43 Z522 43)⟩,⟨Z937,(R u48 (R u39 Z2013 39) 48),Z3901,Z937⟩,⟨Z1126,(R u109 Z2363 109),Z1126,Z1126⟩⟩,⟨⟨Z244,Z1394,(R Z2802 u114 114),Z244⟩,⟨Z615,(R u98 Z1739 98),Z3194,Z615⟩,⟨(R u18 Z974 18),(R u109 Z2096 109),Z4045,(R u18 Z974 18)⟩,⟨Z1192,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1192,Z1192⟩⟩,⟨⟨Z332,Z1440,Z2921,Z332⟩,⟨Z681,(R u98 Z1836 98),Z3319,Z681⟩,⟨Z1037,(R u43 Z2179 43),Z1037,Z1037⟩,⟨Z1236,Z2653,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1302 18),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z101 1)⟩,⟨(R u65 Z441 65),Z1507,Z2994,(R u65 Z441 65)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1937 98),Z3756,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u18 Z1087 18),(R u111 (R u109 Z2313 109) 111),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1355,Z2781,(R Z191 u66 66)⟩,⟨Z546,(R Z1552 u96 96),(R (R (R Z3092 u59 59) u64 64) u188 188),Z546⟩,⟨Z950,(R u39 Z2021 39),Z3945,Z950⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2375,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z282,(R u32 Z1401 32),(R (R (R Z2880 u55 55) u64 64) u184 184),Z282⟩,⟨Z624,(R u43 Z1754 43),(R (R (R Z3199 u61 61) u64 64) u190 190),Z624⟩,⟨(R u82 Z998 82),(R u34 Z2122 34),Z4064,(R u82 Z998 82)⟩,⟨(R u32 Z1200 32),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R Z377 u136 136),Z1447,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z377 u136 136)⟩,⟨Z701,(R u98 Z1840 98),Z3488,Z701⟩,⟨Z1051,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z1051,Z1051⟩,⟨Z1254,(R Z2671 u50 50),Z1254,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1319 82),Z2736,(R u65 Z118 65)⟩,⟨(R u65 Z449 65),(R u32 Z1515 32),Z3001,(R u65 Z449 65)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1948 98),Z3813,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1108 82),Z2329,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2788,(R u65 Z226 65)⟩,⟨Z595,(R u32 Z1623 32),Z3111,Z595⟩,⟨Z960,(R (R Z2058 u103 103) u112 112),(R (R Z3964 u15 15) u79 79),Z960⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1412 32),Z2897,(R Z296 u66 66)⟩,⟨(R u109 Z651 109),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3221,(R u109 Z651 109)⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z4164,(R u82 Z1008 82)⟩,⟨Z1214,Z2630,Z1214,Z1214⟩⟩,⟨⟨Z400,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2958,Z400⟩,⟨Z719,(R u39 Z1868 39),Z3500,Z719⟩,⟨Z1058,(R u48 (R u43 Z2228 43) 48),Z1058,Z1058⟩,⟨Z1265,Z2680,Z1265,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2692,(R u65 Z24 65)⟩,⟨Z405,(R (R Z1496 u95 95) u125 125),Z2965,Z405⟩,⟨Z777,Z1905,Z3632,Z777⟩,⟨Z1069,Z2265,Z1069,Z1069⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R (R Z2752 u119 119) u125 125),(R u65 Z129 65)⟩,⟨Z498,Z1535,(R Z3015 u114 114),Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3868,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1119 82),(R u48 Z2345 48),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),Z2799,(R u65 Z237 65)⟩,⟨Z612,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3120 u123 123) u128 128),Z612⟩,⟨(R Z966 u81 81),(R u43 Z2067 43),(R (R Z3978 u15 15) u79 79),(R Z966 u81 81)⟩,⟨(R u32 Z1187 32),Z2499,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u39 Z316 39),Z1429,(R (R Z2910 u119 119) u128 128),(R u39 Z316 39)⟩,⟨(R u109 Z664 109),(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),(R u109 Z664 109)⟩,⟨Z1025,(R u98 Z2160 98),Z1025,Z1025⟩,⟨(R Z1230 u96 96),(R (R Z2646 u119 119) u123 123),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1285 u81 81),(R Z2699 u114 114),(R u1 Z90 1)⟩,⟨(R u1 Z424 1),(R u32 Z1503 32),(R Z2989 u50 50),(R u1 Z424 1)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1922 34),Z3670,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1076,(R u111 (R u109 Z2303 109) 111),Z1076,Z1076⟩⟩,⟨⟨Z184,Z1343,Z2768,Z184⟩,⟨(R u43 Z528 43),(R Z1548 u96 96),Z3085,(R u43 Z528 43)⟩,⟨(R Z940 u17 17),(R u48 (R u39 Z2016 39) 48),Z3916,(R Z940 u17 17)⟩,⟨Z1129,(R u109 Z2364 109),Z1129,Z1129⟩⟩,⟨⟨Z275,(R u32 Z1395 32),(R Z2804 u114 114),Z275⟩,⟨Z616,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3196,Z616⟩,⟨(R u18 Z981 18),(R u109 Z2109 109),Z4046,(R u18 Z981 18)⟩,⟨(R u32 Z1196 32),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z1441 u96 96),Z2922,(R (R Z348 u79 79) u103 103)⟩,⟨(R Z694 u142 142),(R u98 Z1837 98),Z3327,(R Z694 u142 142)⟩,⟨Z1038,(R u43 Z2185 43),Z1038,Z1038⟩,⟨Z1242,Z2655,Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u1 Z102 1)⟩,⟨(R u65 Z443 65),Z1510,Z2995,(R u65 Z443 65)⟩,⟨Z814,(R u98 Z1942 98),Z3765,Z814⟩,⟨(R u18 Z1088 18),(R u111 (R u109 Z2315 109) 111),(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2782,(R u1 Z207 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R u32 Z1617 32),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z560 u79 79) u107 107)⟩,⟨Z951,(R u48 Z2031 48),Z3957,Z951⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u48 Z2448 48),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z283,Z1404,(R (R (R Z2881 u55 55) u64 64) u184 184),Z283⟩,⟨Z626,(R u43 (R u39 Z1763 39) 43),(R (R (R Z3200 u61 61) u64 64) u190 190),Z626⟩,⟨(R u82 Z999 82),(R u34 Z2132 34),Z4156,(R u82 Z999 82)⟩,⟨(R u32 Z1202 32),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z383,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2946,Z383⟩,⟨Z703,(R u98 Z1841 98),Z3491,Z703⟩,⟨Z1052,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z1052,Z1052⟩,⟨(R Z1259 u17 17),(R Z2673 u50 50),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),(R u65 Z125 65)⟩,⟨(R u65 Z452 65),(R u32 Z1516 32),Z3003,(R u65 Z452 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1949 98),Z3848,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u48 Z2341 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1369,Z2789,(R u65 Z227 65)⟩,⟨Z598,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3112,Z598⟩,⟨Z961,(R (R Z2059 u103 103) u112 112),(R (R Z3965 u15 15) u79 79),Z961⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u32 Z1413 32),Z2898,Z300⟩,⟨Z652,Z1799,Z3223,Z652⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1215,(R (R Z2641 u119 119) u123 123),Z1215,Z1215⟩⟩,⟨⟨Z401,Z1478,(R (R Z2959 u123 123) u125 125),Z401⟩,⟨Z720,(R (R Z1877 u33 33) u45 45),Z3521,Z720⟩,⟨Z1059,(R u48 (R u43 Z2229 43) 48),Z1059,Z1059⟩,⟨Z1267,Z2681,Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,Z2693,(R u65 Z25 65)⟩,⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),Z2966,(R u1 Z417 1)⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),Z3639,(R u32 Z789 32)⟩,⟨(R Z1070 u81 81),Z2269,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1334 82),Z2753,(R u65 Z130 65)⟩,⟨(R Z510 u66 66),Z1536,(R Z3016 u114 114),(R Z510 u66 66)⟩,⟨Z917,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3896,Z917⟩,⟨(R u82 Z1120 82),(R u109 Z2361 109),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R Z2800 u114 114),(R u65 Z238 65)⟩,⟨Z613,(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),Z613⟩,⟨(R Z967 u81 81),(R u43 Z2080 43),(R (R Z3979 u15 15) u79 79),(R Z967 u81 81)⟩,⟨(R u32 Z1190 32),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u39 Z319 39),Z1430,(R Z2911 u128 128),(R u39 Z319 39)⟩,⟨Z671,(R u98 Z1828 98),Z3317,Z671⟩,⟨Z1027,(R u98 Z2163 98),Z1027,Z1027⟩,⟨(R Z1234 u96 96),Z2647,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1286 u81 81),Z2700,(R u1 Z91 1)⟩,⟨(R u65 Z434 65),(R u32 Z1504 32),(R Z2991 u50 50),(R u65 Z434 65)⟩,⟨(R u48 Z795 48),(R u98 Z1932 98),Z3697,(R u48 Z795 48)⟩,⟨(R u18 Z1077 18),(R u111 (R u109 Z2304 109) 111),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z185,Z1344,(R Z2776 u50 50),Z185⟩,⟨(R u43 Z532 43),(R Z1549 u96 96),Z3087,(R u43 Z532 43)⟩,⟨Z948,(R u48 (R u39 Z2019 39) 48),(R (R Z3919 u15 15) u79 79),Z948⟩,⟨Z1135,(R u109 Z2365 109),Z1135,Z1135⟩⟩,⟨⟨Z276,(R u32 Z1399 32),(R Z2805 u114 114),Z276⟩,⟨Z617,Z1746,Z3197,Z617⟩,⟨(R u18 Z983 18),(R (R Z2114 u97 97) u107 107),Z4061,(R u18 Z983 18)⟩,⟨(R u32 Z1197 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1442 u96 96),(R (R (R Z2934 u59 59) u61 61) u185 185),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z695 u142 142),(R u98 Z1838 98),Z3328,(R Z695 u142 142)⟩,⟨Z1039,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z1039,Z1039⟩,⟨Z1247,Z2664,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1305 18),Z2732,(R u65 Z115 65)⟩,⟨(R u65 Z446 65),(R u32 Z1513 32),Z2997,(R u65 Z446 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1943 98),Z3774,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1103 82),(R u111 (R u109 Z2317 109) 111),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2783,(R u1 Z211 1)⟩,⟨(R (R Z564 u79 79) u107 107),(R u32 Z1618 32),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z564 u79 79) u107 107)⟩,⟨Z952,Z2053,Z3960,Z952⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u48 Z2450 48),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,(R u32 Z1407 32),(R (R (R Z2883 u55 55) u64 64) u184 184),Z287⟩,⟨(R (R Z640 u15 15) u45 45),(R u43 (R u39 Z1764 39) 43),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R Z640 u15 15) u45 45)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z4160,(R u82 Z1000 82)⟩,⟨Z1211,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1211,Z1211⟩⟩,⟨⟨Z384,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2947,Z384⟩,⟨Z713,Z1852,Z3495,Z713⟩,⟨Z1053,Z2223,Z1053,Z1053⟩,⟨Z1262,Z2678,Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),(R u65 Z126 65)⟩,⟨Z455,Z1532,Z3004,Z455⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3849,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R u48 Z2342 48),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2793,(R u65 Z231 65)⟩,⟨Z604,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3113,Z604⟩,⟨Z962,(R (R Z2061 u103 103) u112 112),(R (R Z3975 u15 15) u79 79),Z962⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z304 39),Z1423,(R (R Z2906 u119 119) u128 128),(R u39 Z304 39)⟩,⟨(R u109 Z653 109),(R u34 Z1810 34),(R (R Z3224 u125 125) u128 128),(R u109 Z653 109)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1218,(R (R Z2642 u119 119) u123 123),Z1218,Z1218⟩⟩,⟨⟨Z402,Z1479,(R (R Z2960 u123 123) u125 125),Z402⟩,⟨Z721,(R u109 Z1886 109),Z3525,Z721⟩,⟨Z1063,(R u48 (R u43 Z2230 43) 48),Z1063,Z1063⟩,⟨Z1268,Z2682,Z1268,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1280,(R Z2696 u114 114),(R u65 Z28 65)⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),Z2977,(R u1 Z421 1)⟩,⟨(R u32 Z791 32),(R u34 Z1916 34),Z3641,(R u32 Z791 32)⟩,⟨(R Z1072 u81 81),(R (R Z2270 u107 107) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z147,Z1337,Z2755,Z147⟩,⟨Z512,Z1545,(R Z3017 u114 114),Z512⟩,⟨Z935,Z2011,(R (R Z3897 u15 15) u79 79),Z935⟩,⟨(R u82 Z1121 82),(R u109 Z2362 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R Z2801 u114 114),(R u65 Z239 65)⟩,⟨Z614,(R u98 Z1736 98),Z3177,Z614⟩,⟨Z970,(R (R Z2089 u33 33) u45 45),(R (R Z3980 u15 15) u79 79),Z970⟩,⟨(R u32 Z1191 32),Z2525,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z329,Z1436,Z2912,Z329⟩,⟨Z680,(R u98 Z1829 98),Z3318,Z680⟩,⟨Z1032,(R u43 Z2174 43),Z1032,Z1032⟩,⟨Z1235,Z2652,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1288,Z2719,(R u1 Z99 1)⟩,⟨(R u65 Z440 65),Z1506,Z2992,(R u65 Z440 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1936 98),Z3706,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1081 18),(R u111 (R u109 Z2306 109) 111),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1349,(R Z2778 u50 50),(R Z190 u66 66)⟩,⟨Z541,(R Z1550 u96 96),Z3091,Z541⟩,⟨Z949,(R u48 (R u39 Z2020 39) 48),(R (R Z3940 u15 15) u79 79),Z949⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2374,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z277,(R u32 Z1400 32),Z2878,Z277⟩,⟨Z618,(R u43 (R u39 Z1751 39) 43),(R (R (R Z3198 u61 61) u64 64) u190 190),Z618⟩,⟨(R u82 Z997 82),Z2117,Z4063,(R u82 Z997 82)⟩,⟨(R u32 Z1199 32),Z2594,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R Z375 u136 136),(R Z1446 u96 96),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z375 u136 136)⟩,⟨Z700,(R u98 Z1839 98),Z3441,Z700⟩,⟨(R Z1046 u17 17),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1248,Z2665,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1316 82),Z2733,(R u65 Z117 65)⟩,⟨(R u65 Z447 65),(R u32 Z1514 32),Z2998,(R u65 Z447 65)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1944 98),Z3799,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R (R u109 Z2327 109) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2787,(R u65 Z225 65)⟩,⟨(R Z588 u140 140),(R u32 Z1620 32),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z588 u140 140)⟩,⟨Z953,Z2056,(R (R Z3963 u15 15) u79 79),Z953⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2453 48),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R u32 Z1411 32),(R (R (R Z2884 u55 55) u64 64) u184 184),Z288⟩,⟨Z650,Z1782,Z3220,Z650⟩,⟨(R u82 Z1007 82),(R u34 Z2135 34),Z4163,(R u82 Z1007 82)⟩,⟨Z1212,Z2624,Z1212,Z1212⟩⟩,⟨⟨Z391,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2948,Z391⟩,⟨Z718,(R u39 Z1855 39),Z3496,Z718⟩,⟨Z1057,(R u48 (R u43 Z2224 43) 48),Z1057,Z1057⟩,⟨Z1264,Z2679,Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1325 82),(R (R Z2750 u119 119) u125 125),(R u65 Z127 65)⟩,⟨Z486,Z1533,Z3007,Z486⟩,⟨(R u82 Z907 82),Z1955,Z3854,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R u48 Z2343 48),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2794,(R u65 Z232 65)⟩,⟨Z606,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R Z3118 u123 123) u128 128),Z606⟩,⟨Z963,(R (R Z2062 u103 103) u112 112),(R (R Z3976 u15 15) u79 79),Z963⟩,⟨Z1182,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z1182,Z1182⟩⟩,⟨⟨(R u39 Z307 39),Z1424,(R (R Z2907 u119 119) u128 128),(R u39 Z307 39)⟩,⟨(R u109 Z654 109),(R u34 Z1811 34),(R (R Z3225 u125 125) u128 128),(R u109 Z654 109)⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1224,(R Z2643 u119 119),Z1224,Z1224⟩⟩,⟨⟨Z403,Z1490,(R (R Z2961 u123 123) u125 125),Z403⟩,⟨Z722,(R u109 Z1898 109),Z3553,Z722⟩,⟨Z1064,(R u43 Z2231 43),Z1064,Z1064⟩,⟨Z1271,Z2690,Z1271,Z1271⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
