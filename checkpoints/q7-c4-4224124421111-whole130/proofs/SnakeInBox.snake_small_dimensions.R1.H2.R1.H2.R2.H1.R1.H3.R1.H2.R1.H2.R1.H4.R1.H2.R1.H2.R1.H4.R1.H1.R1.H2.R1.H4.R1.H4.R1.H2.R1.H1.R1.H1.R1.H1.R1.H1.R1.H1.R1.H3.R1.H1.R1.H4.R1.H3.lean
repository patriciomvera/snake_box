import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s1640415 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15638077641) (lf 10201333784) (lf 9518817198302440800262)) (node (lf 121506840682651) (lf 6510321753) (lf 786522) (lf 121506840682651)) (node (lf 129204361732267) (lf 1666395641519816754) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443187381) (lf 3195173) (lf 16443187381) (lf 16443187381))) (node (node (lf 10403029131) (lf 15906480269) (lf 12886237248) (lf 10403029131)) (node (lf 88521223381137) (lf 127008828350631) (lf 136355146301546) (lf 88521223381137)) (node (lf 1062946280693907596) (lf 139104933028021) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 35737953558569) (lf 3178821) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10134659219) (lf 14228807826) (lf 136351119769646) (lf 10134659219)) (node (lf 1482925) (lf 1117020816129196200) (lf 1482925) (lf 1482925)) (node (lf 132504104607919) (lf 139104664527069) (lf 132504104607919) (lf 132504104607919)) (node (lf 136902151184537) (lf 3506535) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 5838921751) (lf 66526963769431) (lf 12885639232) (lf 5838921751)) (node (lf 7046897705) (lf 139104396091597) (lf 7046897705) (lf 7046897705)) (node (lf 102816619602099) (lf 3195139) (lf 102816619602099) (lf 102816619602099)) (node (lf 12953452704) (lf 3219847) (lf 12953452704) (lf 12953452704)))) (node (node (node (lf 1204363) (lf 58829979607051) (lf 10940022812) (lf 1204363)) (node (lf 990878240020267148) (lf 133606435250403) (lf 827488) (lf 990878240020267148)) (node (lf 129205167055019) (lf 134706483716275) (lf 129205167055019) (lf 129205167055019)) (node (lf 1396146674501828630) (lf 3440943) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 95118293082253) (lf 16174948557) (lf 1335392) (lf 95118293082253)) (node (lf 88521156264080) (lf 127008761233574) (lf 138554572243056) (lf 88521156264080)) (node (lf 96768768688294) (lf 1117027414004367540) (lf 96768768688294) (lf 96768768688294)) (node (lf 101717107974297) (lf 3424599) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 12013723795) (lf 16443416787) (lf 12214599734) (lf 12013723795)) (node (lf 30239724199943) (lf 130307900334283) (lf 30239724199943) (lf 30239724199943)) (node (lf 106114751733905) (lf 16980476124) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531963) (lf 3391851) (lf 1531963) (lf 1531963))) (node (node (lf 1253401) (lf 136903762026649) (lf 128655746220096) (lf 1253401)) (node (lf 12416589993) (lf 1080994218401956012) (lf 12416589993) (lf 12416589993)) (node (lf 102816619585683) (lf 3482023) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 85771570872336) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4764803079) (lf 7315497035) (lf 10469769244) (lf 4764803079)) (node (lf 2214830105) (lf 860261) (lf 16241279072) (lf 2214830105)) (node (lf 8633913990596238000266) (lf 133605831098546) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101717107957911) (lf 3473719) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 385041) (lf 16174948497) (lf 16107462768) (lf 385041)) (node (lf 1368227) (lf 132506789404873) (lf 1368227) (lf 1368227)) (node (lf 11745444006) (lf 136905641238713) (lf 11745444006) (lf 11745444006)) (node (lf 136902151184567) (lf 3391835) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 99516339626131) (lf 14564368533) (lf 105565599039546) (lf 99516339626131)) (node (lf 127005875314855) (lf 129207784521898) (lf 127005875314855) (lf 127005875314855)) (node (lf 7084346957107568115856) (lf 1024065) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 102816351084699) (lf 3342701) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 119307817394325) (lf 1558296054712647706) (lf 138551351017536) (lf 119307817394325)) (node (lf 1400875) (lf 132507057856721) (lf 1400875) (lf 1400875)) (node (lf 6863008549520194945170) (lf 3424537) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630279) (lf 9664413712) (lf 1630279) (lf 1630279)))) (node (node (node (lf 9740205152083120300038) (lf 14832771277) (lf 11678277678) (lf 9740205152083120300038)) (node (lf 4362346521) (lf 1612345848116068390) (lf 131956831289446) (lf 4362346521)) (node (lf 11611234445) (lf 136905641320629) (lf 11611234445) (lf 11611234445)) (node (lf 101167352037526) (lf 3473723) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 936845489248239752) (lf 1728595) (lf 100067235512366) (lf 936845489248239752)) (node (lf 10773348927599370633250) (lf 136905372803241) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 106114751783081) (lf 136905573990584) (lf 106114751783081) (lf 106114751783081)) (node (lf 136902151184565) (lf 3375457) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1237015) (lf 1540279456911474710) (lf 136351925076026) (lf 1237015)) (node (lf 8486285992611741450374) (lf 132507057873101) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63225610018867) (lf 925793) (lf 63225610018867) (lf 63225610018867)) (node (lf 102816283967642) (lf 3506547) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 6107144219) (lf 68725718605853) (lf 15435874390) (lf 6107144219)) (node (lf 58827831894059) (lf 132506990543024) (lf 58827831894059) (lf 58827831894059)) (node (lf 3825639475) (lf 3440927) (lf 3825639475) (lf 3825639475)) (node (lf 4899528713) (lf 138548129792016) (lf 4899528713) (lf 4899528713))))) (node (node (node (node (lf 1138823) (lf 15638143177) (lf 131951596797976) (lf 1138823)) (node (lf 720662262378037388) (lf 12986944727638820388896) (lf 16107044954) (lf 720662262378037388)) (node (lf 102815948431499) (lf 1666395641519685682) (lf 102815948431499) (lf 102815948431499)) (node (lf 1098979476296319124) (lf 3309861) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 13624254603) (lf 1712331) (lf 1335363) (lf 13624254603)) (node (lf 106113677893785) (lf 127558852821190) (lf 138554169589866) (lf 106113677893785)) (node (lf 1433647) (lf 139104664330421) (lf 1433647) (lf 1433647)) (node (lf 31339772715033) (lf 3293509) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 10403094675) (lf 7852433491) (lf 138550143057966) (lf 10403094675)) (node (lf 98967590600866) (lf 1630362445917470762) (lf 98967590600866) (lf 98967590600866)) (node (lf 106114751766673) (lf 139104597410012) (lf 106114751766673) (lf 106114751766673)) (node (lf 136901614182553) (lf 3539303) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 100615582834835) (lf 53332287348761) (lf 12885688384) (lf 100615582834835)) (node (lf 11879653543) (lf 139104396091565) (lf 11879653543) (lf 11879653543)) (node (lf 100617462112403) (lf 3293443) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115221553312) (lf 3416479) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1335435) (lf 15772262603) (lf 102265050841116) (lf 1335435)) (node (lf 990879889489035404) (lf 128658297348258) (lf 15435874400) (lf 990879889489035404)) (node (lf 129205167022219) (lf 134156727894226) (lf 129205167022219) (lf 129205167022219)) (node (lf 1396146674501730326) (lf 3457327) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 918820095555379338) (lf 14027432081) (lf 1335397) (lf 918820095555379338)) (node (lf 105563922071696) (lf 1908841) (lf 136355683172466) (lf 105563922071696)) (node (lf 96768768688294) (lf 1135041812513849524) (lf 96768768688294) (lf 96768768688294)) (node (lf 136901614297269) (lf 3473751) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013756563) (lf 14295916693) (lf 131953610063926) (lf 12013756563)) (node (lf 56628540203047) (lf 129758144512202) (lf 56628540203047) (lf 56628540203047)) (node (lf 132504104607913) (lf 1024121) (lf 132504104607913) (lf 132504104607913)) (node (lf 1414163272303001626) (lf 3441003) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 84628054252200188107210772) (lf 136903761928345) (lf 131954281152576) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 1135037413930401964) (lf 15637815465) (lf 15637815465)) (node (lf 133603213631667) (lf 3514795) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 100065222246416) (lf 1745097) (lf 1745097)))) (node (node (node (lf 4765048839) (lf 14832738507) (lf 131951865233436) (lf 4765048839)) (node (lf 2214830097) (lf 893029) (lf 16643981408) (lf 2214830097)) (node (lf 8633913991695749628042) (lf 2007157) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100617327796375) (lf 3506487) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 385035) (lf 132505178579089) (lf 16241680498) (lf 385035)) (node (lf 1400995) (lf 132506789404841) (lf 1400995) (lf 1400995)) (node (lf 1450033) (lf 136904835801273) (lf 1450033) (lf 1450033)) (node (lf 136901614297257) (lf 3490139) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 954848893111279762) (lf 16443482325) (lf 12482986042) (lf 954848893111279762)) (node (lf 100617059360903) (lf 1941613) (lf 100617059360903) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 991345) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12550815914) (lf 3482023) (lf 12550815914) (lf 12550815914))) (node (node (lf 7969822186296669536392) (lf 1558296054712582170) (lf 786499) (lf 7969822186296669536392)) (node (lf 32438747504683) (lf 132507057856689) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929061901273753084066) (lf 3490073) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15503777927) (lf 9664462864) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 92919001391241) (lf 15906513101) (lf 12215148598) (lf 92919001391241)) (node (lf 6509830169) (lf 1612345298024710182) (lf 136354877866086) (lf 6509830169)) (node (lf 15906218155) (lf 139104664576213) (lf 15906218155) (lf 15906218155)) (node (lf 1515577) (lf 3506491) (lf 1515577) (lf 1515577))) (node (node (lf 936845490254913676) (lf 50033618231379) (lf 105564793733166) (lf 936845490254913676)) (node (lf 1482915) (lf 132506789159081) (lf 1482915) (lf 1482915)) (node (lf 97318524493969) (lf 136904768684216) (lf 97318524493969) (lf 97318524493969)) (node (lf 136901614280857) (lf 3514795) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 3691192343) (lf 1540279456911376406) (lf 138550948364346) (lf 3691192343)) (node (lf 8486322021408760414342) (lf 132507057873069) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 32439284424723) (lf 925761) (lf 32439284424723) (lf 32439284424723)) (node (lf 35738222026781) (lf 3539315) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 50031738724379) (lf 139103053717661) (lf 16107044950) (lf 50031738724379)) (node (lf 58827026554891) (lf 132506722107568) (lf 58827026554891) (lf 58827026554891)) (node (lf 12416622771) (lf 3490079) (lf 12416622771) (lf 12416622771)) (node (lf 5436416009) (lf 100065759117336) (lf 5436416009) (lf 5436416009))))) (node (node (node (node (lf 1204359) (lf 1663051) (lf 136349643374616) (lf 1204359)) (node (lf 990879889489084564) (lf 1859683) (lf 16643981402) (lf 990879889489084564)) (node (lf 129205167038635) (lf 1666395090623021106) (lf 129205167038635) (lf 129205167038635)) (node (lf 1499191) (lf 3326245) (lf 1499191) (lf 1499191))) (node (node (lf 11476885643) (lf 13960298694) (lf 1335386) (lf 11476885643)) (node (lf 106113677893777) (lf 127558852821158) (lf 133057014022256) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 1135043461982863572) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 66524279136281) (lf 3359063) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 12013707411) (lf 14564368595) (lf 105565330604086) (lf 12013707411)) (node (lf 1368103) (lf 1630362445917274154) (lf 1368103) (lf 1368103)) (node (lf 132504104607917) (lf 16980541676) (lf 132504104607917) (lf 132504104607917)) (node (lf 7084382990303170461848) (lf 3211625) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 100615582834823) (lf 66526426882073) (lf 12885729344) (lf 100615582834823)) (node (lf 12416524455) (lf 132507057627309) (lf 12416524455) (lf 12416524455)) (node (lf 133602945179827) (lf 3350935) (lf 133602945179827) (lf 133602945179827)) (node (lf 680003) (lf 3383707) (lf 680003) (lf 680003)))) (node (node (node (lf 1335443) (lf 15772246155) (lf 105563585773596) (lf 1335443)) (node (lf 157232310468630) (lf 133056343859362) (lf 15704342624) (lf 157232310468630)) (node (lf 6862972516324592599178) (lf 134156727894194) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1396146124410372118) (lf 3408183) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 918828891648401546) (lf 16174948553) (lf 15436374118) (lf 918828891648401546)) (node (lf 105563922038928) (lf 108807751488355205353373736) (lf 138554706460786) (lf 105563922038928)) (node (lf 11812593834) (lf 2039929) (lf 11812593834) (lf 11812593834)) (node (lf 106115288719529) (lf 3490135) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161240211) (lf 14832836821) (lf 136351656640566) (lf 14161240211)) (node (lf 100617059377319) (lf 129758144512170) (lf 100617059377319) (lf 100617059377319)) (node (lf 132503030800529) (lf 1024113) (lf 132503030800529) (lf 132503030800529)) (node (lf 1414163272302936090) (lf 3457387) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 84628054252200188107210760) (lf 119311240331416) (lf 133053792796736) (lf 84628054252200188107210760)) (node (lf 15637881001) (lf 1135039063399170220) (lf 15637881001) (lf 15637881001)) (node (lf 133602945163411) (lf 3547567) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 105562780467216) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208417415) (lf 15906480331) (lf 136349911810076) (lf 11208417415)) (node (lf 6509830173) (lf 1892455) (lf 16912449632) (lf 6509830173)) (node (lf 1417261) (lf 139104933028083) (lf 1417261) (lf 1417261)) (node (lf 101167352135846) (lf 3522871) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 385031) (lf 132505178546321) (lf 16644333688) (lf 385031)) (node (lf 1466531) (lf 136904835915945) (lf 1466531) (lf 1466531)) (node (lf 106114751783085) (lf 136905574121688) (lf 106114751783085) (lf 106114751783085)) (node (lf 136901614297241) (lf 3539291) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 954862087250813074) (lf 14832803989) (lf 12483035194) (lf 954862087250813074)) (node (lf 127005875364007) (lf 110016824881924623227781164) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466419) (lf 991329) (lf 1466419) (lf 1466419)) (node (lf 12550815898) (lf 3391859) (lf 12550815898) (lf 12550815898))) (node (node (lf 1269787) (lf 1810525) (lf 16912449603) (lf 1269787)) (node (lf 58827026571307) (lf 132506990739664) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929043885775664726162) (lf 3359007) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 126457260597382) (lf 131951059927056) (lf 126457260597382) (lf 126457260597382)))) (node (node (node (lf 900812294652502150) (lf 15906611405) (lf 12483584058) (lf 900812294652502150)) (node (lf 6509830161) (lf 128108608643271) (lf 138553901154406) (lf 6509830161)) (node (lf 15906250925) (lf 139104664576181) (lf 15906250925) (lf 15906250925)) (node (lf 35737953558581) (lf 3522875) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1204243) (lf 63228026216531) (lf 11677728814) (lf 1204243)) (node (lf 1417385) (lf 136904835670185) (lf 1417385) (lf 1417385)) (node (lf 132503030849705) (lf 1121530463204868280) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115288604825) (lf 3424615) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5838675991) (lf 1540278906820018198) (lf 12885450816) (lf 5838675991)) (node (lf 3288670217) (lf 139104127639757) (lf 3288670217) (lf 3288670217)) (node (lf 63225878470707) (lf 794689) (lf 63225878470707) (lf 63225878470707)) (node (lf 12953518256) (lf 3449251) (lf 12953518256) (lf 12953518256))) (node (node (lf 6107389979) (lf 139103053652125) (lf 16643981398) (lf 6107389979)) (node (lf 102816082665643) (lf 1990771) (lf 102816082665643) (lf 102816082665643)) (node (lf 12148170901) (lf 3522847) (lf 12148170901) (lf 12148170901)) (node (lf 14027399367) (lf 105563317338136) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1335431) (lf 58829979623499) (lf 138548666662936) (lf 1335431)) (node (lf 990879889489084556) (lf 63229100089443) (lf 16912449626) (lf 990879889489084556)) (node (lf 102816082649227) (lf 134706483716307) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 3408175) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 13624369291) (lf 1712209) (lf 786467) (lf 13624369291)) (node (lf 106113677861009) (lf 127558852591782) (lf 136355548954736) (lf 106113677861009)) (node (lf 97318524510375) (lf 1135043461982863540) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288719541) (lf 3408215) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10403111059) (lf 14832804051) (lf 12214517814) (lf 10403111059)) (node (lf 30239724216359) (lf 1630361895557480490) (lf 30239724216359) (lf 30239724216359)) (node (lf 132503030833297) (lf 16980541660) (lf 132503030833297) (lf 132503030833297)) (node (lf 9150418326558640242840) (lf 3309929) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 83573018345606) (lf 66526963769369) (lf 126456722931776) (lf 83573018345606)) (node (lf 15637749927) (lf 139104127393965) (lf 15637749927) (lf 15637749927)) (node (lf 133603213615283) (lf 3449251) (lf 133603213615283) (lf 133603213615283)) (node (lf 11953940565911115726914) (lf 83572547584016) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 89070240874630) (lf 1679437) (lf 10469720092) (lf 89070240874630)) (node (lf 1318945) (lf 133056612294818) (lf 16107044960) (lf 1318945)) (node (lf 8633859947400709554314) (lf 134156727763122) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 3424567) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 918828892453707914) (lf 14027399313) (lf 15704809578) (lf 918828892453707914)) (node (lf 352291) (lf 136905372803303) (lf 138555109113976) (lf 352291)) (node (lf 11812593830) (lf 136905641238745) (lf 11812593830) (lf 11812593830)) (node (lf 106115288719513) (lf 3539287) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161436819) (lf 16443449557) (lf 138550679928886) (lf 14161436819)) (node (lf 100616656707719) (lf 129758144315562) (lf 100616656707719) (lf 100616656707719)) (node (lf 132504104607889) (lf 1024097) (lf 132504104607889) (lf 132504104607889)) (node (lf 1414162721943142426) (lf 3539307) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 119307817394327) (lf 1558296054712647754) (lf 136352327729216) (lf 119307817394327)) (node (lf 15637749897) (lf 1974385) (lf 15637749897) (lf 15637749897)) (node (lf 133603213598867) (lf 3211529) (lf 133603213598867) (lf 133603213598867)) (node (lf 14228750536) (lf 9664380944) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13356032135) (lf 13758980237) (lf 138548935098396) (lf 13356032135)) (node (lf 2214797329) (lf 1612345848116297766) (lf 16912449637) (lf 2214797329)) (node (lf 11879686315) (lf 136905641320661) (lf 11879686315) (lf 11879686315)) (node (lf 101167352135830) (lf 3391803) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 97317584773257) (lf 1080978823225868432) (lf 16912769148) (lf 97317584773257)) (node (lf 1859747) (lf 136905372803273) (lf 1859747) (lf 1859747)) (node (lf 132503030849709) (lf 136905574121656) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115288703129) (lf 3318163) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 954862087519248530) (lf 1540279456911474758) (lf 131953878499386) (lf 954862087519248530)) (node (lf 6715398561535624495238) (lf 139104396091627) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 32439284441139) (lf 991297) (lf 32439284441139) (lf 32439284441139)) (node (lf 12550750362) (lf 3424627) (lf 12550750362) (lf 12550750362))) (node (node (lf 3959660571) (lf 53332555816989) (lf 786518) (lf 3959660571)) (node (lf 32438747488267) (lf 132506990739632) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929061900174174208146) (lf 3408159) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7047028807) (lf 136349106503696) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 221195) (lf 14832738445) (lf 12885426211) (lf 221195)) (node (lf 6510092321) (lf 128108608643239) (lf 131957099724906) (lf 6510092321)) (node (lf 15906218125) (lf 139104933028053) (lf 15906218125) (lf 15906218125)) (node (lf 31339772813337) (lf 3547567) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 5570207763) (lf 50033618214931) (lf 131953073193006) (lf 5570207763)) (node (lf 1482921) (lf 1080992019110232232) (lf 1482921) (lf 1482921)) (node (lf 106114751783057) (lf 2072701) (lf 106114751783057) (lf 106114751783057)) (node (lf 136902151184553) (lf 3457383) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 47832447000599) (lf 1777753) (lf 12885606464) (lf 47832447000599)) (node (lf 7046832169) (lf 139104127639725) (lf 7046832169) (lf 7046832169)) (node (lf 63225610002451) (lf 3162371) (lf 63225610002451) (lf 63225610002451)) (node (lf 12953518240) (lf 3187075) (lf 12953518240) (lf 12953518240))) (node (node (lf 85772310036618) (lf 121510263619740) (lf 16912449622) (lf 85772310036618)) (node (lf 96218878664843) (lf 1666395641519816786) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443154611) (lf 3178789) (lf 16443154611) (lf 16443154611)) (node (lf 14564335817) (lf 10201251864) (lf 14564335817) (lf 14564335817))))))
set_option maxRecDepth 65536 in
private def p1640415 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd2258c1ff03dd 0x1f4046437587ca 0x12d61b483be8967 0x8ae115822f03dd) (w 0x4c2117c36d06f9 0x32c092437d8212 0x1d407881d6896f 0x12ee03084b28973)) (q (w 0xd120b8c17b02e1 0xb5c17a44bd8236 0x130618a830e897f 0xe3a261c1b70185) (w 0xf8c1cb436786ce 0xd461a88494871f 0xe5e240835d08c1 0x3a212c425001d))) (q (q (w 0x10a400744218842 0x107620e800e8853 0xe2a261c1bd0985 0xdac1c9438b86d2) (w 0x131e1bd818b098b 0xde41d4c3dd0751 0xe92265c25b0993 0xd9c1bc43a587ca)) (q (w 0x106e20d800e87cb 0x65a1b5c36b06f5 0x2d40e9437b836a 0x30a261c4c30166) (w 0xd941c24437886e 0xc5419c43658172 0x77408b81d2870b 0x75401281d2899b)))) (q (q (q (w 0x13460a081dc899f 0xec2269c3150619 0xabc23c44d587c6 0xd2c249447988f6) (w 0xd64249434b869e 0xd5423744d786a6 0xd5c249446f88c6 0x11321abc46f06ba)) (q (w 0x782226c44906aa 0x1064007446f828a 0x1366143848c8833 0x120202bc17d00ad) (w 0x126a0bec41100f2 0x36224dc48b06aa 0x80416040d98162 0x4ba160c2f905ee))) (q (q (w 0x129a26dc0cd0272 0x129e26b848f06aa 0x65a26ec16103a5 0xbea26fc06302d2) (w 0x71a270c1ff0406 0x10f2271c0bd0182 0x86c17544e58062 0x74a175c2fb05ee)) (q (w 0x5ec0ea44e782aa 0xd7e1ef835e89d3 0xdfe05c800106fe 0xf5207dc0f501f6) (w 0x45c08843df87c6 0xe1e1f1838689d7 0x1102276c14b03b9 0x7ba277c45901f2))))) (q (q (q (q (w 0xdb41ce44f1845a 0xa3605b828c86db 0xb321b4c3690721 0x94c13f439d85ae) (w 0x13d6189834689e7 0xf5227bc17f068d 0xc41f94387870e 0xf361e983cc87ab)) (q (w 0x38c09643998732 0xda61b483be87a7 0xf221dfc15d0395 0x7721e4c38d07c6) (w 0xf741e544f9835a 0x94c1a443d787ae 0xef61ee83bc89f7 0x62a27ec1d508a1))) (q (q (w 0xafa14cc29906d2 0xda619a833901da 0x79c000835f0741 0x55c0ad837e86bf) (w 0x77c07481c682af 0xd74238415b83c2 0x94c185437f869e 0xcd407683388743)) (q (w 0x10e401883ea88e3 0x86410f803887d7 0x10e602e808c843f 0xdda27fc163032d) (w 0x7f415343e387c6 0x52c17b41fd8402 0x140e15782fa8a03 0xec2282c0a303bd)))) (q (q (q (w 0x8ec1af43b187c6 0x98c265423b847e 0x4c211fc43900ba 0x13141d6435f87a6) (w 0x6221f1c18907a7 0x132c04644c587ca 0xbc419a44cb80c2 0xeb61dd83ac8a0f)) (q (w 0x10f21cac39f0729 0x7d4112439f86b2 0x5406c41f58006 0x232284c195032e) (w 0x594186450b80c2 0xabc19a450d8632 0x14461a7843c8a1f 0x73a289c3150685))) (q (q (w 0x39c15f451580fa 0x145e18a834481cf 0xeca0f3c3a303cd 0xd5421e43a38776) (w 0x146615782f48767 0x146e0cb80150329 0x15a28ec1b10671 0x2dc1454045808a)) (q (w 0x5de05a817680af 0xa3a06bc0b101ad 0x2d40ba428b816e 0x436059810c82eb) (w 0x43a088c0b30221 0x2c406d410f8166 0x5ce05a817281b7 0x5c2089c0b30225)))))) (q (q (q (q (q (w 0x2cc2754171816a 0xa4614882ac851f 0x3ea156c29305a9 0x79411d40fb815e) (w 0x8ee04b84b283cb 0x216ac3630001 0xe0405c400186c2 0x2e61c180b886c3)) (q (w 0xdca1b1c3dd06e1 0xf8400043718776 0xd861f083608003 0x79a16ac3b705a9) (w 0x2c400741e7876e 0x2ee05d800e8163 0x3a05bc0b7001d 0x2d400740b38166))) (q (q (w 0xdce211800e816b 0x3a1c0c42b001d 0x10cc0074383885a 0xeee218800e876f) (w 0x3a1eec409001d 0x10bc00743e1886a 0x1e00380c2801f 0x30a005c00b0185)) (q (w 0x26c11f400d801a 0x2c00380b48187 0x102610e82f8847f 0x108e120804f0619) (w 0x43a215c33103b9 0x1e42854025804a 0xe8612383a0885b 0x92618682490621)))) (q (q (q (w 0x1062188c3170a1d 0xc5e005800d000e 0x77220cc0790871 0x6fc18b442f8336) (w 0xec413844318372 0x79e0f383c68867 0xcea1e3c2db05ed 0x9e413844358362)) (q (w 0x9f40f7427980f2 0xd941e844eb84f6 0xf4611c827086cb 0xbda287c14f03c1) (w 0x78a28fc2f90402 0x5540c44521829e 0x149618983368a47 0x35a293c1b103b9))) (q (q (w 0x5e15282a3002e 0x7ba06bc2d90595 0x9a40f74529856e 0x864258426b84d6) (w 0x70419d44b1849a 0x14b619083468a57 0x14be0eb804b02e9 0x7401c453183a6)) (q (w 0xbdc074833a8a67 0xc5a29ac2d70572 0x9d41a345378642 0xc640b3830e8a73) (w 0x14f617183448a77 0xafa211c4230615 0xb640f742bf81d6 0xae415780d885b3))))) (q (q (q (q (w 0x150618f81ee8a7f 0xbe22a1c2df0689 0x82c06b4545828e 0x151e0f5827e81af) (w 0x13c22a4c0a503bd 0xacc28044f18452 0x153618d83468a97 0xb2c166820d0219)) (q (w 0x8361d683d8821b 0x14e629c83130605 0xd1a0f6c1ed05d1 0x8f412c454f862a) (w 0x95e11e82568aa3 0xd1a2a9c3210671 0x14b418b4555865e 0xbd417d82e30296))) (q (q (w 0x8741a245558aaa 0x934101832f03de 0xb8c2188336865f 0x155419782f50682) (w 0xd54220835d0876 0xd3c2218359087e 0xd1c1708540865f 0xcf22a0c2b70692)) (q (w 0x52c21883170642 0x155617a82fb05c6 0x14de1a281450a6d 0x10c40ee455785f2) (w 0xae42ab82e305e6 0x10ec19785558aaa 0x10fc1aa844106ba 0xcbe1a7844306b2)))) (q (q (q (w 0x7bc218824f066d 0x15041a482e105c6 0xd7421d81ff0962 0xd6421f83550882) (w 0xcbe197834f0886 0x8641a2825303dd 0xbc610082f10a82 0x140617b85010a6d)) (q (w 0x10c418b8321066d 0xcd229bc1450296 0x10c21a1c3430962 0xbc4280833d05c6) (w 0x8a411681ef063e 0xcbc21e42298aaa 0xcbe08e834485e3 0x10f219ec5110885))) (q (q (w 0xcf4114843b06ba 0x8a6178839f087e 0x8a611483b30881 0xcdc178c24f0655) (w 0xcf607882c28657 0x106a1cfc07b04e1 0xece003800d0016 0x106e12782450615)) (q (w 0x4c221fc10903ad 0x74a147c12f051e 0x6f40f1444182ce 0x6dc0ef44438292) (w 0x14460b781d48a03 0x15060b383190619 0x12e0eb804b03a5 0x4b22aac17f02e9))))))) (q (q (q (q (q (q (w 0x2c409845578236 0x3e424645598166 0x15760ae84908ab7 0x9fa2adc55b08a9) (w 0x157e1a38345043a 0x61a181c15d0605 0x5140ee456182ba 0x1596065848a8ac7)) (q (w 0xd222b3c30f0921 0x138416c42e785ce 0x15a615b82f485b3 0x15ae20d83150845) (w 0x11c40bd8543047d 0xc2c027856b0672 0xb422b5c315061a 0x108a10ac2cd042a))) (q (q (w 0x1594224456d8836 0x15be03082588acb 0xb322b8c0e9066d 0x142c23c457385b6) (w 0xd6424a44798896 0xf940c34575869a 0x23c2ba844b08f2 0xaa403f80c50116)) (q (w 0x1d401380b503e6 0x66c0aa856b03ae 0xa54166811f05a2 0x92c1d0857306d2) (w 0x8fc082821503de 0xce40b8847102f6 0x15b419a830d009e 0x7ac21141f38616)))) (q (q (q (w 0x1c1db41eb83e6 0x4d400341f38016 0x4d411f424b8272 0x1c20e42958272) (w 0x2c409542a98016 0xcd600580070166 0xcd2154c00d0551 0x34c0984335801a)) (q (w 0xd14129832886d3 0x3421043e58692 0xc3a210c0070016 0x91c120404d809a) (w 0x11e627d83288847 0xa3a27dc4bd0236 0xb32147c1310202 0x3f40eb456d85be))) (q (q (w 0x15de072812e8aeb 0x5ec0e9457981d2 0xc9e23c83268af7 0x1a23cc2d705ed) (w 0x7522bec1b9037e 0x75a2bfc4e902ea 0x8741744581822e 0xd1c1a281090b07)) (q (w 0x161e0c0857b0b0b 0x78a168c10905a1 0x1342884589837e 0xd142c18346809b) (w 0x160e2c381de8a23 0x94c275821904fd 0xce410180e68b0f 0x49c0ca40e7866e))))) (q (q (q (q (w 0xd142c38348824f 0x162e15782f68b0f 0xd122c6c1bf03b9 0xb841a2458f85ae) (w 0x164e18f84f08b23 0xb0a11ac23503dd 0xd54257459581f2 0x118a257c34b092a)) (q (w 0x6521a8c37f06a2 0x4d4096437f8362 0x98413284008b2f 0x1014131849284c3) (w 0x99c1ff426184c2 0x986130847d08ee 0x5da132c13503b9 0x99e0cc81950092))) (q (q (w 0xb22ccc1010259 0x93c16c459b8442 0xb6619d82eb066e 0x8f42a8820d0609) (w 0x167615c82ea841b 0x15f4005800d001d 0xeca2bec1bf0372 0xba2cfc14b028a)) (q (w 0x28c28040238046 0x110e05384428b43 0x15a211fc00d047d 0x24420c45a3845a) (w 0x106606085828123 0x1322c1c0bd0b39 0x50429b404d82de 0xba608d82e882df)))) (q (q (q (w 0xbda271c4e303b9 0xa1c14b43338666 0x16960d381dc8a6f 0x362088c1110259) (w 0xb0206cc177000a 0x39a0bbc0d5019a 0xea06ac19901aa 0xabc19b40298052)) (q (w 0x81610282248077 0x1562160c08f03bd 0x4e4125800b001a 0x341f0424b826a) (w 0x11da2acc0070016 0x169e24884810aa2 0xba2d4c2310151 0x514293402f8442))) (q (q (w 0x16b602381d48b57 0x13742d7c02503a9 0x52c27c45b18182 0x16ce171834889f3) (w 0xc9e17183270a79 0x4822dac11b03a5 0x63c0e9402b8056 0x3405b41218252)) (q (w 0x8fa05bc0070016 0x4e40ee412982c2 0x9c03f418f837e 0x4a2013c04b03ae) (w 0x65a2dbc1430292 0x5600a80cf0252 0xca2067c0d3025d 0x60428883e503da)))))) (q (q (q (q (q (w 0x8040ff833a83db 0x806066812e83ff 0xca615c832b0869 0xbc619b82f10675) (w 0x3a195c15d0311 0x3e006800b000e 0x16e600680070165 0x16ee170858705f1)) (q (w 0x103a2dec2f3066d 0x16f41a2440f80ee 0xf5c18045bd83ba 0x167a1ebc2870b2a) (w 0x5741eb459f832a 0x16fe157801687af 0x32c18083870249 0x5742df8383050e))) (q (q (w 0x2dc099859f030a 0x51418b80f90162 0xe7400781d3083a 0x2c00381f30166) (w 0xc8405b823f001a 0x13442de8313062a 0x6160ee814509da 0xcda1c3c2ab0a49)) (q (w 0x1f4207441d862a 0x6141988346881f 0x16541e481868a4b 0xe640e743c98196) (w 0xcd421880f90b2a 0x13ac21283dd00f6 0x74c154815d0a4a 0xadc1578383050e)))) (q (q (q (w 0x6c41d982d305e6 0xedc16b800f0166 0x134c005800d000e 0x6fc17180b7047e) (w 0x4aa03dc1850372 0x2cc058831702de 0xb8c006800b000e 0x1ec0c281bf0372)) (q (w 0x57414383c88257 0x5bc0e982a882df 0x4ac09180170706 0x134c1db80b300f6) (w 0x8fc0068007001e 0xb8c1d980b70016 0x6e40cd82d305ae 0x3e0c281bf0362))) (q (q (w 0xa44108824303cd 0xc1418081f701be 0x49414b829b058e 0xe2c14380f902de) (w 0xf7c1c883cd096a 0x32c0ae8187071a 0x5c1ce857c802f 0x134c0f981d30552)) (q (w 0x2cc1c083730706 0x66c19682ef016a 0x6fc05b81b10766 0x6e400381850372) (w 0x6fc0058185037e 0x6e400681850372 0x48c2df8185037e 0x6e40df80b70362))))) (q (q (q (q (w 0x50419a407b830a 0x6fc0dc807b062e 0xcc417b407b830a 0x1ec0a28185068a) (w 0x44c015400f801e 0x18402d83fe8057 0x2ce065829880f7 0x2c00680070851)) (q (w 0x214010802c81bf 0xc08840218116 0x174223408581b6 0xfca03dc07b07f6) (w 0xfc2045c0970136 0x13941f940978062 0x44601883f681b7 0x62a089c23105f5))) (q (q (w 0x4142b6412580c2 0x5be11082ec8257 0x6161a8832106ad 0x129c1a683210929) (w 0xfcc0a78187891e 0x53c1ea41e78062 0x6140f381dc83e7 0x36a0f3c181087a)) (q (w 0x6040ee8187029e 0xce01982d481b7 0x12fa0c3c23d0605 0xfba108c32509e2) (w 0x13c417c42218062 0xa661a784768487 0x1342154c25f0621 0xacc23c42b782f6)))) (q (q (q (w 0xd2428f84ea858f 0xd7423b42d585c6 0xf4418742f388be 0x1f4259837709aa) (w 0xc4613b839e8607 0xb8415c826b0675 0x6041a343178386 0x11da1b9c1dd064b)) (q (w 0x11da1c0c47d06aa 0xe04007847b06b2 0xa66179829908fe 0xa421c0c35908f5) (w 0x7de14b829b03ee 0x55a148c14f0225 0x3cc07b80c9018e 0x3de0dc81de81e7))) (q (q (w 0x11f20abc2890ad5 0xd4019429b86aa 0x82c14e82248067 0xa7616b82f8806b) (w 0xb3a019c0330171 0x14a205cc117023a 0xb9617c82fb05ca 0x8d617282330469)) (q (w 0x161a1c1c1810689 0xe7e17c83998a3e 0xc2c20d816d0481 0x107410182be82db) (w 0xc842884241870a 0xd9415642bf8182 0x44e1598112855b 0xe121b2c23105f1)))))))) (q (q (q (q (q (q (q (w 0xb6417b43b384be 0xede2cd808885b3 0x4821e4c0310451 0x46c0eb412181fa) (w 0x184262850a87a3 0xfbe117850a87bb 0x8a216cc2b905b1 0x146424543f18aea)) (q (w 0xffe01883f487f7 0xa92212c03107f1 0xfa2184c03b0612 0xb62218c42d0062) (w 0x134411442d98296 0xd642548425088f 0x12bc0e080a7069e 0x11ee2c081dc88f3))) (q (q (w 0xcd223cc47906a1 0x8a413284db0496 0xabc184447d8062 0x122c06584468613) (w 0x12441a6848f0612 0x9e40c6823d018a 0xddc1bc84d506ce 0x104424a8481085a)) (q (w 0x12bc0aa844900c2 0x1e404b83f084f3 0x6dc1ee80df00ea 0x55413c819b037a) (w 0x60a04bc4490822 0x134406d833900e2 0xd2c24782d901be 0x25c24a84cd069a)))) (q (q (q (w 0xd4405180a708f2 0x7042574071811e 0x1c61a88071012f 0x9e60b081af08f9) (w 0x65c03284cf0851 0x1c413c81af09be 0xd44053847907e6 0x9e604081d480e3)) (q (w 0x9b216cc34d091d 0xce419b824d0406 0xae40a682fa8407 0x4142b9424d8462) (w 0x4ee09d82008697 0xce2100c00b0b71 0x1ca1f8c3210376 0xc7c0ba80450092))) (q (q (w 0x6c0e18471070a 0xc41f6401b87e2 0x111e0cd83dc808b 0x8fa23cc3150abd) (w 0xca00dc3f10036 0xe140ba8115007a 0x109c24483f10036 0x11e42d3401b88e6)) (q (w 0x7ba019c25f04d2 0x9ac0e1833b057a 0xc7c087820105ba 0x14b41a483470236) (w 0xf613c81d3099e 0xaf6006800b00fd 0xb3a23ec4c90aa1 0xb3e08282df004e))))) (q (q (q (q (w 0x13160a382e305f1 0x2841ea835d0089 0x11b418484668993 0x63411e80c50196) (w 0x66c26a836704e2 0x10b41ee837706f2 0x134e03c815500c2 0x1114262c4c50251)) (q (w 0x9dc118824d09a6 0xd741ac840d08d6 0x169c184848a89bf 0x63412f80c50196) (w 0x6741b383a90036 0xf741bc819b0342 0x5542248061085a 0x934262817d0822))) (q (q (w 0x118c1ad848f0462 0x23c26480ab09be 0x11b200dc39700e2 0x67611c823d0982) (w 0x234222805906f5 0x9c41da822f085a 0x103413b8079033a 0xdc11a419d86ba)) (q (w 0xce403980df063e 0x11c021803307e2 0x9340ea84cf00fe 0x32c17183fa8067) (w 0x66c0dd812501be 0xde41b383a90066 0x10440478061085a 0x1122019c24d0462)))) (q (q (q (w 0x1fc019804706f6 0xd6c24781d5099e 0xf4055819d08c6 0x23c03883970036) (w 0x9c200dc2f30452 0x6c1ab40338a72 0x30408d852e8037 0x24087804a806f)) (q (w 0x16bc0e9403d82ea 0xae40a682f68097 0x2dc10082cc80e7 0xc7c1cc82e48157) (w 0xf440eb853d022e 0x1ce18b807282eb 0x2c0d0c0b10329 0xb8c06f4235800e))) (q (q (w 0x8cc13f42cd862e 0xb8c0a3831f05f2 0x762119c5b30a7a 0xf520ecc201057a) (w 0x15ba15ec22906ba 0x49411c819b0766 0x5540798315061e 0xefc0e581cd0922)) (q (w 0xde41c783670752 0x115425d81db06ee 0x1124208848102fa 0xd74244842708e6) (w 0x284179822906a2 0xd5c00d808f057a 0x9ac1f8842081e7 0xd1429e821d062e)))))) (q (q (q (q (q (w 0xf241f641cb868e 0x9dc26941cd81e6 0xd64235840d033a 0xd441ab8461033b) (w 0x118c22281cd0142 0xbcc114808f01e6 0x546075815081e7 0x736166854501bd)) (q (w 0xc841f8859104d5 0xf540398231039a 0x123c1ab83510452 0xcea039c35d06b6) (w 0x65428d806f0a7e 0xa320e6c1b5032e 0x51c210810d02ca 0x76e16b829d0a32))) (q (q (w 0xc54185803b00ad 0xc4411c823d08da 0x3e40e7839b0746 0x8c420681db08d2) (w 0x1f402280a1049a 0x11441798229072e 0x5540da83510036 0x118c1ac846b039a)) (q (w 0x6e079835700e6 0x802022c2af0675 0x8fa050c1d30b6a 0xa201bc0a1006e) (w 0x59c0254029828e 0xe1413484788143 0x934014823e81e7 0x1403f40298462)))) (q (q (q (w 0x8fc0ec407f8006 0x59e1a7844e828f 0xbd20e6c2b90675 0xb9a0a8c2f902a2) (w 0x8fc11a41d984fa 0x68605a81a083b7 0x44a11ac4ef0941 0x6a42844113829a)) (q (w 0xca0a6c0bf02c2 0x70c0e64033847a 0x1c00683ba8353 0x13c0b841c38016) (w 0x72a0e6c30b061a 0xd0c25f41cb862a 0x9ba134c2af05ae 0x97414081f1040a))) (q (q (w 0xe8c1d6823d0aa2 0xbfc0cd838684bb 0xf041ec8125052e 0x8f4143825d0726) (w 0xfb411881cb08da 0xd6423580cb0062 0x111422f806108c2 0xd5c1a8846708d2)) (q (w 0x45c210425d88c6 0x9ac14e83f10a6a 0xe7416580d70446 0x2540ce40d785ae) (w 0xa3428984eb081a 0x168c22f846101ae 0xd64235825d05ae 0x10ec231835106ae))))) (q (q (q (q (w 0xcda0cec073088a 0x4ac21042238632 0xc5c071858a8257 0x97615785bf054a) (w 0xa2c1348593097d 0x11ac15781cb04ba 0x6741a8835706b2 0x39a0cec07308c6)) (q (w 0x65419b85090572 0x13c40a840e7836a 0xc7c05e824d062e 0x39e0da80e70a12) (w 0x4a20a8c0f90a29 0xfb412680290466 0x544228814d0062 0x8f418283db06da))) (q (q (w 0x117c21d8467050e 0x39c0aa84610036 0xd5c231835908d6 0x6e039819d06a2) (w 0x11b41c2831502d9 0x6d423480570036 0x118c1ac846b01ce 0x1cc0ce835106ae)) (q (w 0xb5c28b828c8037 0xd64235801b01ae 0x1cc231835106ae 0x13c417085188037) (w 0xec19d831f04d6 0xd441ac846b055e 0x67403981b508c6 0x80200dc3570036)))) (q (q (q (w 0x32c29b4029822e 0x35e08b853080e7 0x128201bc03707c9 0x39e251849f001e) (w 0x2da0a6c1450ab1 0x2741f440b7828a 0x6dc0a64095812a 0x53600781df03c2)) (q (w 0x52c0a2823f0095 0x2860a280a102db 0x6761ac834f0951 0x6d622b80f9093d) (w 0x72e0db80a103b9 0x52c0a2850101bd 0x50c06f423383c2 0x76e00681da84bb))) (q (q (w 0x9a605f80c102a5 0x143a137c0a70a41 0xb8c1cf427d814e 0x7740db83550ab2) (w 0xd540884281801e 0x8a4140814f057b 0xf52165c01b001e 0xb2c11982cd814e)) (q (w 0x772165c01b0452 0xd3c21242e5812e 0xfca172c2e5029e 0x12bc01881c104de) (w 0x8a416582e505cf 0x70425342cb8036 0xffa182c50505e7 0x129c0e081df014e))))))) (q (q (q (q (q (q (w 0xb2c00d822906b2 0xc460a183d48613 0x168405180df03c2 0x140412e83f2862f) (w 0x24e047809303c2 0x704079855d02a1 0x12ec1bb84d7071e 0x120418b84110126)) (q (w 0x12342248455091e 0xa6400d82290612 0xd3424a40938596 0x24c0a8c19d091e) (w 0xd414640938596 0x2ac2d0831d04fe 0xa7425f8145021a 0xd241a2825309e2))) (q (q (w 0x25c282403585ae 0xd41728228812f 0xf5212ec01b0126 0xb9c11442cb84de) (w 0x6c01a825d0036 0xc1400d40358126 0x82c279425d806a 0x47405c8349068a)) (q (w 0x77c0ee80a702a6 0x6c049825d05e6 0xd601a8151006a 0x28c282846f0985) (w 0x6c05082808127 0xc7405540a1806a 0x28416b82cf068a 0x1354138823d0956)))) (q (q (q (w 0x1e413b842d06ee 0x53420a8485011e 0x24c0078355089a 0x3c14d801b006a) (w 0x55401940a18036 0x3040e5804b0922 0x24c0be848108ee 0xc6c12140338036)) (q (w 0xdc051c53d05c6 0x1354019816d01be 0x5f4285837707be 0x11dc2248233011e) (w 0xd400780930142 0x36c06f40338036 0xcc16b82cf068a 0x6c01a80930142))) (q (q (w 0x54c13480d68067 0x3cc0ef81dd014e 0xd418284a70382 0x882019c0330036) (w 0x11bc0a3403780e2 0xcc11480370a02 0x25c00d803504fa 0xcc0ce801b0066)) (q (w 0x37c23782d8806f 0x11dc24a80710a02 0x6c01a8033006e 0x18423e84308067) (w 0xd642258483094a 0x14ac12f8381012a 0x3ac253850501e6 0x6f411481dd0296))))) (q (q (q (q (w 0xf5400d80330886 0x6c01984430452 0x6740de84ec806b 0xf5401a801b0066) (w 0x6c11480330886 0x8a400782bc8067 0xcc00d81af04de 0x29c1ac83fe806b)) (q (w 0xd411481af03be 0x77a01ac01b0066 0x6c01981af059a 0x109201ac035087a) (w 0x6bc1a7819d04de 0xde01a801b0066 0xd3424781af0595 0xd41148037092a))) (q (q (w 0xd1a00dc01b0066 0xd619080338406 0xde04f809b07f9 0x34415a841d04cd) (w 0x24e0d5855280e3 0x142204ac20103a5 0x25e28681650512 0x27604e809b07cd)) (q (w 0x20c043825500a9 0x20e060832680ab 0x121a043c2d70219 0x77204fc45b00fa) (w 0x3e425140a181c6 0x5842d840ab88b6 0x6b405f832881af 0x3ce197851081b7)))) (q (q (q (w 0x2860ca80a10a11 0x4a2086c0810691 0x7740cb819901c6 0x52c15982ea828f) (w 0x2c41bf414d817a 0x4740a9400d801a 0x18e03184fe8163 0x99a0a9c2af0869)) (q (w 0xba06cc50901b2 0x47c0b7402f823e 0x20e0078082823f 0x36a024c0490b59) (w 0x6cc03840db801e 0x5b614982ac80e3 0x252038c0bf00e1 0x45c0874095847e))) (q (q (w 0x37c0d381de82df 0x1c005800c82fb 0x5a405a4007847e 0x3609381d28017) (w 0x166205ac55702ed 0x3f41004127826a 0x36094800c82ef 0x160a0ccc05b0315)) (q (w 0x16fc15782a501c6 0x72e03e8270833b 0x1002105c4b30762 0x1622045c09d0116) (w 0x864204409d8296 0x2e610980b90433 0x147a109c4c70119 0x7a42a3422185ae)))))) (q (q (q (q (q (w 0xd641ae846a8467 0x37c1aa85588487 0x8d41aa848c84bb 0x7260e4822901f2) (w 0x9a624283550901 0x22a137c05b0425 0x32c22542778a1e 0x3a4120427d8932)) (q (w 0xa2615c82f48503 0xd3c252800f0959 0xf8c12c429386b2 0x216042812e8537) (w 0x1474284817f01b1 0xcd20a9c1b102a6 0x19a156c1bf0372 0x65c1bf80150092))) (q (q (w 0x6c42d580db0252 0x7740dc8530802b 0x36c0dc817681b7 0x19a06dc1dd0b1a) (w 0x12aa094c0030012 0x119a0bbc3550526 0x4dc06c4293850e 0xbd415c83310842)) (q (w 0x36619082f90a32 0x10840e281370035 0x161c28f81ff01d2 0x5b20e2c3450642) (w 0x5b61fe819f0346 0x118c12184f101b1 0xd441a2831f0a2e 0x164c1a240d986ae)))) (q (q (q (w 0xa24146812a833f 0xc8428b819f0a32 0x8f422f412b868a 0xc041ec83a304e2) (w 0x5d40e9807502aa 0xa1c2108461022e 0x146417a84670572 0xc4c28b846d05f2)) (q (w 0xd2413a83450642 0x90c06c812b08d2 0x13c41ab835108c6 0xd1418f84630486) (w 0xf5a06cc35706a2 0x11a4228801702da 0x2e429882290036 0x83c08a8117026e))) (q (q (w 0x119c15c81ef0842 0xbe428c82f50ad2 0xc7c06c8445038a 0xd2423683130642) (w 0xd5c1968517068a 0x107c2328351067e 0x118c121835908ba 0x8e411e8566802f)) (q (w 0x3661a283508173 0xbfc1ed822f0121 0xa1c2408477047a 0x6c208848d0802) (w 0x45c09b81d9042a 0x37c0f7828d0922 0xc4c190831f062a 0x15a424582b901b2))))) (q (q (q (q (w 0xd5c17c851905ea 0xd741ad848f06a2 0x164c24740d9802e 0xd5c1a880d906b6) (w 0xd441a2801706ba 0x141c2588346802f 0x123c00b835106ae 0xd5c2c9846306b6)) (q (w 0xd44231835b091e 0xae42b882fa81b3 0x6a41f880de822b 0x4f41e4412b84d6) (w 0xae412682fb07e6 0x1d42198438826f 0x9d4105845503aa 0xcc0bd83470172))) (q (q (w 0x26409b80df030a 0x100423b848100ba 0xb8c17080d90256 0xd5c231835b091e) (w 0x79204cc01706a2 0xa0c103820903f6 0xee4139827100da 0xdd400984d506c6)) (q (w 0x84c061837706f2 0x4e131805b0872 0x4c03a807d09f9 0xb5c234841f08ca) (w 0xd741a880170486 0x2641ae84610132 0x117c1a8834704ea 0xff40bd819b006e)))) (q (q (q (w 0xd5c0d584450376 0x4e0c2809906ba 0x4c19c826b0065 0x90c1708357030a) (w 0x4e04c8351002e 0x7c40c483d304b5 0xc3c05cc2a702aa 0x7bc20d824500ae)) (q (w 0x11c422284e100be 0x66c07480e50366 0xb5c170841d062a 0xb8c00984210572) (w 0x90c1ae801706a2 0x30e04c826306ae 0x103413a82510041 0xc7c048828308e2))) (q (q (w 0x9342788037015a 0x10841708357044e 0xd4412182e30026 0xebc1178069002e) (w 0x11b412b83a50772 0x264131835d0186 0xbfc15282928043 0x45417d831301c6)) (q (w 0x95c1d383df0042 0x4c21082b908d2 0xa2c131835705c6 0xd4400b824305ae) (w 0xd74061846d047a 0xcf41af40218132 0xc41d5843b079a 0xa1c1f6805d0aa2))))))))) (q (q (q (q (q (q (q (q (w 0x7c41518467049a 0x30c236828b0042 0x11a4169826308c2 0x4c21082b905ae) (w 0x90c00b835105c6 0x2641ae845f06ae 0xde13581a88043 0x108401b802107f9)) (q (w 0xd7417182e10026 0xd4400b80990486 0x11f421c401386ae 0x15ec298401780ba) (w 0xde0aa81ce8043 0x161a034c15d0535 0x92c097409185ae 0x136c00681dc8133))) (q (q (w 0xacc17d400d84ca 0x36607e85968187 0x8208ac1b90445 0x145c010412b89f6) (w 0x14c209bc117023a 0xe0c1f2416d8182 0x6160a0812c82eb 0x15ec27482d70049)) (q (w 0x13421140258706 0x13618e8347061e 0xa20cfc1b709a1 0x68e0f081df01d2) (w 0x129a0d4c00f089d 0x6ae00984af0106 0x3200cc0dd0031 0x4d4090400d834e)))) (q (q (q (w 0x6c03340dd84ca 0x15411983488243 0x7a401682e9015a 0xcdc178824f04da) (w 0x4ec075813d0676 0xda401481d101fa 0x5ac1be80cf0132 0x1940c9816102d2)) (q (w 0xfd2014c1910016 0xb601883f306b2 0x2a202ac229001e 0x7740ef80b1021a) (w 0x122a056c00f08f6 0x16dc02a40cf89b2 0x4c00a815103ba 0xa40c8800b00ca))) (q (q (w 0x834240400b82d6 0x77200ac49108ee 0x85c0114029852a 0xe408c810e8047) (w 0x1244067801480cb 0xa40018120802b 0x5a40b081910016 0x12bc2d581508007)) (q (w 0x5ac0d881aa8017 0x16dc05683e48053 0x5ac01481dd023a 0x37400d80bd02c2) (w 0xc253400b8016 0x8fc0d684f9028e 0x76a001c00b02c2 0x2ea005c00d019a))))) (q (q (q (q (w 0x137406b810b0092 0x360d8800b03b6 0x146c00680d10141 0xdfc266800b032e) (w 0xf82005c1b10006 0x133c024842906aa 0xc28d81970016 0x6b40d3825c801b)) (q (w 0x1fc00e821e8053 0x9e4119827f0152 0xd141f283490636 0x68c0d781170236) (w 0x74c0d681a703aa 0x2c00680030052 0xeda001c00b095e 0x11c02081830682))) (q (q (w 0x58c03181970152 0x4d42ab400b8342 0xb5410c827e801b 0xd141a48253094e) (w 0x129a006c135001a 0x136c2ac81a709a2 0x362578355001a 0x262020c1350a4d)) (q (w 0x1042534049816a 0x4d4060804880c7 0x6aa020c04100c6 0x135a024c4af0146) (w 0x123c0a883450642 0x266259848080c7 0x37c0d384d100c5 0x542031c04109b6)))) (q (q (q (w 0x1bc1a984930126 0x123c02084db01be 0x47c10e80888143 0x2c028804705da) (w 0x2e09480a900ce 0x4c428d80f1006d 0x284005403781a6 0x120403e803700c6)) (q (w 0x16404c8377071e 0x136c06f81a7011e 0x134400184550082 0x10426d80df034e) (w 0x2c09f81dc8017 0x10426d80df034e 0x10426d817c8017 0x123c06a84d6806f))) (q (q (w 0x2c0cb82b702fe 0x136c06f81a7006e 0x354006400b8082 0x2c0cb82b702fe) (w 0x340054037834e 0x360a081508017 0x24c190806f0065 0xdc0d3800b001a)) (q (w 0x69c0ef81a703ba 0xcc02080068067 0x542003c00b09b6 0x6c40ed85270296) (w 0x38c14082668017 0x2c00781dd00e2 0x2e0d8800303b6 0x2c11483110a4d)))))) (q (q (q (q (q (w 0x16ac0054033800e 0x149c0a183fe806f 0x8a40198359006e 0x129c005c00b000e) (w 0xde04782768067 0x76a020c1450091 0xcc020802909f2 0xaf4114400b8016)) (q (w 0x1694007814f07aa 0x59400a40298452 0x1474284825f02aa 0x11dc02e84af0076) (w 0x2fc00d840103ce 0x1c0058029034e 0xfe40a785a4802b 0xa400a834f0062))) (q (q (w 0x5600580070452 0xa340ca829f0421 0x163c18e817f0646 0x69c060800f010e) (w 0xa600180070016 0x11fa019c0bf012d 0x54c256825f002e 0x121c04d809f0066)) (q (w 0x6c1a784af080e 0xa400581a7017e 0xe0018007002a 0x2c11481f30b49) (w 0x1152001c003000e 0x5611a81c906aa 0x6c253803502a1 0xc00581a7000e)))) (q (q (q (w 0x39427482008007 0x93c270826c800f 0x9a005c03b008a 0x74c0eb84f70102) (w 0x9e18a80f2802f 0xa6212834f07a9 0xce088835507a9 0xd61f9835507ed)) (q (w 0xc2a022c1770025 0x3040124047862a 0x1060208012804b 0x14aa024c0c10255) (w 0x1f4205405184d6 0x166207845300f2 0xde41b3842f0655 0xf7c27a818680bb))) (q (q (w 0x19e07281dc80c7 0x1be2c5821b0a05 0x2da038c27b0a99 0x73419c4079829a) (w 0x1960b7806480fb 0x4c1aa834f01cd 0x2261a78410810f 0x12ca034c23d00d1)) (q (w 0x114248409380b6 0x25e07b81a2808b 0xb4429880170831 0x24200bc0030212) (w 0x8a2048c29d0442 0x3c2014099830a 0x26e1aa8359080a 0x144204fc34f080e))))) (q (q (q (q (w 0x13404a40a183da 0x4bc00380e503a2 0x1e0ee80d9025a 0x254220831d0b09) (w 0x1c0a08139026a 0x8941198236800f 0xa3408481310542 0x10fc04080170592)) (q (w 0xd141a3851105ba 0x25420c813f000e 0x129a00bc1410272 0x4e404a80170642) (w 0x16a429940178282 0x8cc01780a900fe 0x25427483250102 0x77426181e10aee))) (q (q (w 0x424050810702ea 0x77400180db0042 0x5b200bc007002e 0xc003801701fa) (w 0x8a41ac83d4800f 0x19200bc22907fe 0x2941158233003a 0xd642244017802e)) (q (w 0x20c00b401d8896 0x94c0d181050206 0xf940e084bd0692 0x15fc00280c10236) (w 0xc0b6811703ba 0x1002002c0bd000e 0xf7400e4017813e 0x314153827c8043)))) (q (q (q (w 0x98c265821303e2 0x136001809b06b2 0x84c06282a50ac9 0xa6403d801d009a) (w 0x1403a82290006 0x41414580070106 0x12f419881a3011e 0x30408d83e50382)) (q (w 0x5b408b81dd0336 0xc5427140058006 0x13600184bd022e 0x77c0f0813702b5) (w 0x138a032c0c10006 0xc1a4854f0162 0x1c00d407f817a 0x1fc04080a88137))) (q (q (w 0x1c0ee85630286 0x26c02681d700ca 0x3c010407f800a 0x1d405e80c1038e) (w 0x23c03f819b03ae 0x1340e9815500ca 0xc14c80050136 0x5240038054800b)) (q (w 0x14010c0950b1a 0x80a02ac321009b 0x13602a804d02f6 0x10e12a804300a5) (w 0x2a2029c1b90305 0x14c04a858d0292 0x74c04b80810086 0x1402a804d03aa))))))) (q (q (q (q (q (q (w 0x120c1ac84808087 0x10c2968020809b 0x1c1f54021800a 0x9425340438006) (w 0x1c00181df02b6 0x8425340538042 0x196001807a80ab 0x3c41b78019096d)) (q (w 0x7c01881d70002 0x7e4008821300ea 0x1b412d8259007e 0xe2c1b883ad00d6) (w 0x6940c583910726 0x109c23984490802 0x23c24985650916 0x8413080530452))) (q (q (w 0x19400380030532 0x9404a400186aa 0x53c14881dd01da 0x4400083f68023) (w 0x1540108005000e 0x600382290062 0x10c00883590895 0x11240018007000a)) (q (w 0x2e402540118006 0x39407684a7058e 0x660a481dd0336 0x1540a7802503b9) (w 0x98403d8019012a 0x8400280070532 0x600880010006 0x400380330451)))) (q (q (q (w 0x6003801b0042 0x3c0da83590ab5 0xfd2002c229002a 0xd541ac83f7001e) (w 0x21a003c03107e6 0x2aa008c48d06b2 0x4c0028455069e 0x1600880f90246)) (q (w 0x3240af815901f5 0x560c58189018e 0x6606f834f086d 0x11bc007809d01ee) (w 0x3a404a401f8026 0x11bc0ef81e10af6 0x9c29840218026 0x54425382bf03c2))) (q (q (w 0x4c00180050042 0x40a8402181e2 0xfe00280258026 0x10e245834f0939) (w 0x3c23a834f08e5 0xd3c24440538026 0x5e41b04055892e 0x63407081f7078a)) (q (w 0x12740658073050e 0x1141458015033a 0x3d405781230006 0x15419682ef0022) (w 0x56009803f001e 0x66c0ee814f0069 0x2341bc83670312 0x75c007815500ea))))) (q (q (q (q (w 0xd6047801303a6 0x6414583070a75 0xc0a6803b033a 0x1560098563095e) (w 0x53c032c34f07e5 0x4c2a081dd002a 0xef41b3803f00a6 0x640a5859c802b)) (q (w 0x158c02a8057002a 0xd425781230026 0x8401f80050062 0x139c0c4401581e2) (w 0x141b380150336 0x1941fc401581e2 0xde425c808c806b 0x84002808f002a))) (q (q (w 0x11341a781a8800b 0x5600980030892 0x5400280610531 0x5c0094005807e) (w 0xc0b38448802b 0xa6403080178026 0x32c1c48367031a 0xec0218017096e)) (q (w 0x12bc00c81b902fe 0x5140a5813302aa 0x1c00940218026 0x4c0028021029e) (w 0x5ba01dc1510043 0xafc29885550012 0x9c009800301e6 0xfc15f8172807f)))) (q (q (q (w 0x4c00184a7004e 0x8601d80210246 0xa62013c1e90b75 0xa1416183cf07de) (w 0x7bc27583a100b2 0x5cc024803c8077 0xf60bd80130006 0xbec2d4807109e1)) (q (w 0xfe00980ed037a 0xb8c16a80a70055 0x9c01f823f038e 0xf400081710012) (w 0x7840918003001e 0x8400981dd02f6 0x62402f82988013 0xa1416183cf072a))) (q (q (w 0x940b8804f008e 0x66c0aa851705a6 0x54001801d0022 0x9e00984a70382) (w 0x24013800102e5 0x7740bd80050006 0x812004c0210026 0x10c05982c503e2)) (q (w 0xf3428182ab05a6 0xe44118829106ca 0x16c0188189006a 0x5c25781510026) (w 0x4425781c1002a 0x4c01081dd0336 0x2600281550012 0x1162010c059088d)))))) (q (q (q (q (q (w 0x116a013c45506aa 0xa2a015c455069e 0xc157819d022a 0x7bc154825a807b) (w 0x31415381fd03e2 0x2940448416807f 0x84c0188077006a 0x66c0e0801500b6)) (q (w 0x4c0f081dd011e 0x32c0158017095e 0x1d41374031802e 0x7040ea808f002a) (w 0xc40ee801f0336 0x32c25780090026 0x53c014401f802e 0x7e009801f0053))) (q (q (w 0xe541d4803f0249 0x2c1e783cb0336 0x144161829900f6 0xa14145806f05a6) (w 0xf403c82f705f6 0x4c00182af033a 0x2c00f80428017 0x1400884af002e)) (q (w 0x4c003800b8246 0x2c0a78372800f 0x7d200fc0070026 0x152401c802f0046) (w 0xaec07680ef0026 0xb8c00f825d0226 0x53c14883650462 0x4c005800f000e)))) (q (q (q (w 0x23c0528020800f 0x11340a7850f03ba 0xcc009800f0006 0x12c013815d0532) (w 0xc22680090246 0x2c00782fd0106 0xe8c0e5401f8026 0x8e00080128043)) (q (w 0x97418e80370605 0x6c020807b04d2 0x3c01180270006 0x48c00f80450026) (w 0x1c13a800b0012 0x13c41a082f8803f 0xea017c249061a 0x30c04582d3045a))) (q (q (w 0xbc02b81130a96 0xc22680110036 0x3c011814b0432 0x52c1cf401b8026) (w 0x19c152402f8026 0xc6009814b0566 0x1cc15582910065 0xa1c16183cb077a)) (q (w 0x4416980310936 0x4c001800f089a 0x7c00d828b008a 0x14004800b000e) (w 0x2c00f802f0246 0x115c1ac8454800f 0x104c1ac84108017 0x70c1ac80de8037))))) (q (q (q (q (w 0x4c0a18149003f 0x122c1ac8498805f 0xc84017802c8063 0xbe00380f3000e) (w 0x4c02d805d0125 0xe3c03b81ce806f 0x17c0ae832b071a 0x9d4105804c8073)) (q (w 0xee260854f0472 0xe400d80a50059 0xa6402f803b008a 0x70400a80230016) (w 0x7840ee808f0336 0x240028013005e 0x1c00e4005800e 0x129c00280130006))) (q (q (w 0x160038151000e 0x1e03182750415 0x1202004c1b9003d 0xf1a00dc487069e) (w 0x62016c013028a 0x6600981bf0372 0x3c00c802903b9 0x10ac01640298026)) (q (w 0x140148013028a 0x4c2b18028805f 0xf0c1ca81988073 0xd201dc285052e) (w 0x17c1b2801b0476 0x1142b0839306d6 0xac017800303d6 0x70400a803b0696)))) (q (q (q (w 0xb415580430196 0x5c16d81450b16 0x4c0078029000a 0x6e14c80390336) (w 0x2600981bf0011 0x8f40c3802107b1 0xd240228275009a 0x150c16f8313062a)) (q (w 0xc14c8005003a 0x4c0a880010016 0x8f400340218036 0x1e25d837700c2) (w 0x1a014c1570481 0x11414c80130582 0x1401080090052 0x740a880010016))) (q (q (w 0xb600980030036 0xc14c80070039 0x2401681e3011e 0x544000800b0042) (w 0xbe00d804d0026 0xa5c1e1822f0975 0xc414282ab0196 0x1140ab856b083a)) (q (w 0xb40f1808f005e 0xa64002801d009a 0x544000800b0006 0x6c01080090026) (w 0x2440a780328013 0x2425784a70026 0x5041cf4005800a 0x4c0028229094e)))))))) (q (q (q (q (w 0x9c03480448013 0x4130830f00be 0x4c001844d0532 0x7bc1238269002a) (w 0x60415b82e10336 0xb8c12e819f09a2 0x129c00282290026 0x8b417d401b8012)) (q (w 0x4c0a0801b0562 0xd1c25380050452 0xb8c12e84d10302 0x1411480130012) (w 0xc042401b894e 0x8c00980050452 0x4c0a080910036 0x2417180050452))) (q (q (w 0x129c2688579094e 0x2600980050452 0x4d40c782bf003d 0x2400780050452) (w 0x36c005401b8026 0x1411482fd006e 0x4c001800f003a 0xd9c29184c0803f)) (q (w 0x24c10583790472 0x153c13a80250016 0x5402d801f008a 0x66c0078003003a) (w 0x23c00481dd0382 0x134009801b03c2 0x6e0098009001e 0x240dc824b0559)))) (q (q (q (w 0x7e00282290026 0x77c04780070531 0x6c0ee8029008a 0x3c0268003003a) (w 0x400580130012 0x7c0098009001e 0x14114801b024e 0x1e25780018026)) (q (w 0x2600980050131 0x24005c00102a1 0x3f4001807c8013 0x15c26882f70662) (w 0x4c0a0811b0b16 0x8a408080070016 0xa3a001c009000a 0xe4425a8537018a))) (q (q (w 0x3f401580ff0656 0xaac0cd81010022 0x46c2c5804305ee 0x70400a805b0282) (w 0x14114800909a2 0x400380170026 0x3c0018044801f 0x640ee40038016)) (q (w 0x5040038001001f 0x4c00282290016 0xccc26840038006 0x1411480130236) (w 0x3c0018009000e 0x2c00380010026 0x1400682288007 0x180010026)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640415 : (runProg 5 (evenMask 217) (s1640415,get4 s1640415 0) p1640415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h55 h59 h61 h64 h79 h94 h95 h97 h103 h111 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have good : Claims4 f s1640415 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1837 98),(R Z3931 u112 112),(R (R u1 Z18 1) u2 2)⟩,⟨Z701,(R u64 Z2447 64),(R (R Z4124 u109 109) u112 112),Z701⟩,⟨Z1053,(R (R Z2934 u59 59) u61 61),Z1053,Z1053⟩,⟨(R u82 Z1329 82),Z3489,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1950 98),Z3988,(R u65 Z225 65)⟩,⟨Z814,Z2636,Z4160,Z814⟩,⟨(R Z1126 u94 94),Z3004,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1399,Z3632,Z1399,Z1399⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2112 u97 97) u107 107) u109 109),Z4032,(R u65 Z434 65)⟩,⟨(R u82 Z910 82),(R Z2697 u114 114),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1217,Z3220,Z1217,Z1217⟩,⟨Z1439,Z3791,Z1439,Z1439⟩⟩,⟨⟨(R u15 Z531 15),Z2229,(R Z4069 u109 109),(R u15 Z531 15)⟩,⟨(R u18 Z985 18),Z2793,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1262,Z3319,Z1262,Z1262⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z3868,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1872,Z3942,(R u65 Z28 65)⟩,⟨(R Z722 u94 94),Z2525,(R Z4133 u112 112),(R Z722 u94 94)⟩,⟨Z1064,Z2947,Z1064,Z1064⟩,⟨(R (R Z1364 u31 31) u59 59),Z3539,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z287,(R u103 Z2040 103),(R Z4000 u112 112),Z287⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2646 u119 119) u123 123),Z4164,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z3015 u114 114),(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1423,Z3719,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2151 98),(R Z4041 u112 112),(R u65 Z446 65)⟩,⟨Z934,Z2732,Z934,Z934⟩,⟨Z1225,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1225,Z1225⟩,⟨Z1447,Z3803,Z1447,Z1447⟩⟩,⟨⟨Z565,Z2265,Z4074,Z565⟩,⟨(R u82 Z1007 82),(R Z2802 u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1273,Z3335,Z1273,Z1273⟩,⟨(R u98 Z1735 98),Z3896,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u34 Z1911 34),(R Z3952 u112 112),(R u1 Z92 1)⟩,⟨(R u15 Z778 15),(R u34 (R u18 Z2557 18) 34),(R Z4138 u112 112),(R u15 Z778 15)⟩,⟨Z1074,(R (R Z2964 u123 123) u125 125),Z1074,Z1074⟩,⟨Z1370,Z3577,Z1370,Z1370⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R u103 Z2047 103),Z4010,(R u15 (R u7 Z308 7) 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2679,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3112,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1427,Z3735,Z1427,Z1427⟩⟩,⟨⟨Z491,(R u98 Z2158 98),Z4050,Z491⟩,⟨Z952,(R (R Z2752 u119 119) u125 125),Z952,Z952⟩,⟨Z1229,(R u64 (R u63 Z3268 63) 64),Z1229,Z1229⟩,⟨Z1490,Z3817,Z1490,Z1490⟩⟩,⟨⟨Z604,(R (R Z2299 u47 47) u61 61),Z4078,Z604⟩,⟨Z1023,Z2897,Z1023,Z1023⟩,⟨Z1282,Z3434,Z1282,Z1282⟩,⟨Z1746,(R Z3908 u109 109),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u98 Z1942 98),Z3982,(R Z164 u2 2)⟩,⟨(R u15 Z783 15),(R (R Z2619 u55 55) u59 59),Z4154,(R u15 Z783 15)⟩,⟨(R u82 Z1108 82),Z2995,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3594,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z402 u71 71),Z2064,Z4017,(R Z402 u71 71)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2691,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1213,(R (R Z3120 u123 123) u128 128),Z1213,Z1213⟩,⟨Z1433,Z3758,Z1433,Z1433⟩⟩,⟨⟨Z512,(R (R Z2193 u47 47) u59 59),Z4063,Z512⟩,⟨Z966,Z2782,Z966,Z966⟩,⟨Z1239,(R u64 (R u63 Z3272 63) 64),Z1239,Z1239⟩,⟨(R (R Z1499 u95 95) u125 125),Z3840,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z622 15),Z2339,(R Z4118 u107 107),(R u15 Z622 15)⟩,⟨Z1038,(R (R Z2909 u119 119) u128 128),Z1038,Z1038⟩,⟨(R u18 Z1290 18),Z3463,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u34 Z1803 34),Z3917,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1839 98),Z3936,(R u65 Z24 65)⟩,⟨(R Z718 u94 94),(R Z2457 u47 47),(R Z4129 u109 109),(R Z718 u94 94)⟩,⟨Z1057,(R (R Z2935 u59 59) u61 61),Z1057,Z1057⟩,⟨(R Z1337 u94 94),Z3495,(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨(R u65 Z227 65),(R u111 (R u103 Z1986 103) 111),Z3991,(R u65 Z227 65)⟩,⟨Z815,(R (R Z2641 u119 119) u123 123),Z4161,Z815⟩,⟨Z1129,Z3010,Z1129,Z1129⟩,⟨Z1402,Z3639,Z1402,Z1402⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z2125 34),Z4033,(R u65 Z437 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2722 u55 55) u61 61),(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1222,(R (R Z3224 u125 125) u128 128),Z1222,Z1222⟩,⟨Z1440,Z3792,Z1440,Z1440⟩⟩,⟨⟨Z541,Z2230,(R Z4070 u112 112),Z541⟩,⟨(R u82 Z997 82),Z2794,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1264,Z3325,Z1264,Z1264⟩,⟨(R (R Z1657 u95 95) u128 128),Z3875,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u103 Z1881 103),Z3945,(R u65 Z29 65)⟩,⟨(R Z723 u94 94),(R (R Z2537 u97 97) u114 114),(R Z4135 u112 112),(R Z723 u94 94)⟩,⟨Z1069,(R (R Z2959 u123 123) u125 125),Z1069,Z1069⟩,⟨(R (R Z1366 u31 31) u59 59),Z3540,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z295 u66 66),(R u103 Z2041 103),Z4003,(R Z295 u66 66)⟩,⟨(R (R Z827 u79 79) u112 112),Z2647,Z4165,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3016 u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,Z3721,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2152 98),Z4046,(R u65 Z449 65)⟩,⟨Z935,(R (R Z2747 u119 119) u125 125),Z935,Z935⟩,⟨Z1226,(R u64 (R u63 Z3265 63) 64),Z1226,Z1226⟩,⟨(R (R Z1470 u31 31) u61 61),Z3805,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z588,Z2269,Z4075,Z588⟩,⟨(R u82 Z1009 82),(R Z2804 u114 114),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1274,Z3337,Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z3901,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1936 98),Z3957,(R u1 Z104 1)⟩,⟨(R u15 Z779 15),(R u34 (R u18 Z2560 18) 34),(R Z4139 u112 112),(R u15 Z779 15)⟩,⟨Z1075,Z2965,Z1075,Z1075⟩,⟨Z1381,Z3578,Z1381,Z1381⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z2053,Z4012,(R u15 (R u7 Z314 7) 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2680,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z3117,Z1182,Z1182⟩,⟨Z1429,Z3739,Z1429,Z1429⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z2160 98),(R Z4055 u109 109),(R Z507 u66 66)⟩,⟨Z960,Z2753,Z960,Z960⟩,⟨Z1231,(R u64 (R u63 Z3269 63) 64),Z1231,Z1231⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3830,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z615,(R (R Z2300 u47 47) u61 61),(R Z4085 u112 112),Z615⟩,⟨Z1025,Z2898,Z1025,Z1025⟩,⟨Z1283,Z3437,Z1283,Z1283⟩,⟨(R u103 Z1791 103),(R Z3909 u112 112),(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩⟩,⟨⟨⟨Z184,(R u98 Z1943 98),Z3984,Z184⟩,⟨(R u15 Z784 15),(R (R Z2620 u55 55) u59 59),Z4156,(R u15 Z784 15)⟩,⟨(R u82 Z1109 82),Z2997,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1394,Z3595,Z1394,Z1394⟩⟩,⟨⟨(R Z403 u71 71),Z2065,Z4019,(R Z403 u71 71)⟩,⟨(R u82 Z903 82),Z2692,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1214,(R (R Z3122 u123 123) u128 128),Z1214,Z1214⟩,⟨Z1436,Z3763,Z1436,Z1436⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z2195 u47 47) u59 59),Z4064,(R u15 Z518 15)⟩,⟨Z967,Z2783,Z967,Z967⟩,⟨Z1247,(R u64 (R u63 Z3273 63) 64),Z1247,Z1247⟩,⟨Z1503,Z3841,Z1503,Z1503⟩⟩,⟨⟨Z628,Z2374,(R Z4120 u107 107),Z628⟩,⟨Z1039,(R (R Z2910 u119 119) u128 128),Z1039,Z1039⟩,⟨(R u82 Z1316 82),Z3465,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1812 34),Z3923,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1852,Z3938,(R u65 Z25 65)⟩,⟨(R Z720 u94 94),Z2488,(R Z4131 u109 109),(R Z720 u94 94)⟩,⟨Z1058,(R (R Z2938 u59 59) u61 61),Z1058,Z1058⟩,⟨Z1341,Z3496,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z237 65),(R (R u103 (R Z2007 u71 71) 103) u119 119),(R Z3998 u109 109),(R u65 Z237 65)⟩,⟨Z817,(R (R Z2642 u119 119) u123 123),Z4162,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z3012 u114 114),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1404,Z3716,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2145 98),Z4035,(R u65 Z440 65)⟩,⟨Z917,(R (R Z2724 u55 55) u61 61),Z917,Z917⟩,⟨Z1223,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1223,Z1223⟩,⟨Z1441,Z3794,Z1441,Z1441⟩⟩,⟨⟨Z546,Z2233,Z4071,Z546⟩,⟨(R u82 Z998 82),Z2795,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1265,Z3328,Z1265,Z1265⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3881,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u103 Z1894 103),Z3946,(R u65 Z31 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2538 u97 97) u114 114),(R Z4136 u112 112),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1070,(R (R Z2960 u123 123) u125 125),Z1070,Z1070⟩,⟨(R (R Z1367 u31 31) u59 59),Z3574,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R Z296 u66 66),(R u103 Z2043 103),Z4006,(R Z296 u66 66)⟩,⟨(R (R Z828 u79 79) u112 112),Z2673,Z4166,(R (R Z828 u79 79) u112 112)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3071,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1425,Z3722,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),Z4048,(R u65 Z450 65)⟩,⟨Z948,(R (R Z2748 u119 119) u125 125),Z948,Z948⟩,⟨Z1227,(R u64 (R u63 Z3266 63) 64),Z1227,Z1227⟩,⟨(R (R Z1471 u31 31) u61 61),Z3806,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z590,(R (R Z2271 u107 107) u112 112),Z4076,Z590⟩,⟨(R u82 Z1011 82),(R Z2805 u114 114),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1277,Z3339,Z1277,Z1277⟩,⟨(R u98 Z1739 98),Z3903,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1937 98),Z3959,(R u65 Z128 65)⟩,⟨(R u15 Z781 15),Z2594,(R Z4140 u112 112),(R u15 Z781 15)⟩,⟨Z1076,Z2992,Z1076,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),Z3579,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z2056,Z4014,(R u15 (R u7 Z317 7) 15)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2682,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1210,(R (R Z3118 u123 123) u128 128),Z1210,Z1210⟩,⟨Z1430,Z3741,Z1430,Z1430⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z2161 98),(R Z4056 u112 112),(R Z509 u66 66)⟩,⟨Z961,Z2779,Z961,Z961⟩,⟨Z1235,(R u64 (R u63 Z3270 63) 64),Z1235,Z1235⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3835,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z618,Z2329,Z4101,Z618⟩,⟨Z1027,(R (R Z2906 u119 119) u128 128),Z1027,Z1027⟩,⟨Z1285,Z3460,Z1285,Z1285⟩,⟨(R (R Z1796 u97 97) u107 107),Z3914,(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R u98 Z1948 98),Z3986,(R Z191 u66 66)⟩,⟨(R u15 Z786 15),Z2623,Z4157,(R u15 Z786 15)⟩,⟨(R u82 Z1115 82),Z2998,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1395,Z3596,Z1395,Z1395⟩⟩,⟨⟨Z406,Z2076,(R Z4025 u112 112),Z406⟩,⟨(R u82 Z906 82),Z2693,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1215,(R Z3123 u128 128),Z1215,Z1215⟩,⟨Z1437,Z3787,Z1437,Z1437⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z2196 u47 47) u59 59),Z4065,(R u15 Z519 15)⟩,⟨(R u18 Z982 18),Z2787,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1248,(R u64 (R u63 Z3274 63) 64),Z1248,Z1248⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3861,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z634 15),Z2375,(R Z4122 u107 107),(R u15 Z634 15)⟩,⟨Z1051,Z2912,Z1051,Z1051⟩,⟨(R u82 Z1322 82),Z3467,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1826 98),Z3925,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1860,Z3939,(R u65 Z26 65)⟩,⟨(R Z721 u94 94),Z2499,(R Z4132 u109 109),(R Z721 u94 94)⟩,⟨Z1063,Z2946,Z1063,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),Z3538,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),Z2011,(R Z3999 u112 112),(R u65 Z238 65)⟩,⟨Z820,(R (R Z2645 u119 119) u123 123),Z4163,Z820⟩,⟨Z1156,(R Z3013 u114 114),Z1156,Z1156⟩,⟨Z1421,Z3718,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2148 98),(R Z4039 u107 107),(R u65 Z443 65)⟩,⟨Z922,(R (R Z2726 u55 55) u61 61),Z922,Z922⟩,⟨Z1224,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1224,Z1224⟩,⟨Z1444,Z3799,Z1444,Z1444⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2242,Z4073,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z1000 82),Z2799,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1268,Z3333,Z1268,Z1268⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3895,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1905,(R Z3951 u109 109),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z777,(R (R Z2539 u97 97) u114 114),(R Z4137 u112 112),Z777⟩,⟨Z1072,(R (R Z2961 u123 123) u125 125),Z1072,Z1072⟩,⟨Z1369,Z3575,Z1369,Z1369⟩⟩,⟨⟨(R Z298 u66 66),(R u103 Z2044 103),Z4008,(R Z298 u66 66)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2678,Z4167,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3111,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨Z1426,Z3724,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),Z4049,(R u65 Z452 65)⟩,⟨Z951,(R (R Z2750 u119 119) u125 125),Z951,Z951⟩,⟨Z1228,(R u64 (R u63 Z3267 63) 64),Z1228,Z1228⟩,⟨(R (R Z1473 u31 31) u61 61),Z3809,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z598,(R (R Z2297 u47 47) u61 61),Z4077,Z598⟩,⟨(R u82 Z1012 82),Z2859,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1280,Z3352,Z1280,Z1280⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3907 u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1938 98),Z3960,(R u65 Z130 65)⟩,⟨(R u15 Z782 15),(R (R Z2616 u55 55) u59 59),Z4151,(R u15 Z782 15)⟩,⟨(R u82 Z1103 82),Z2994,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3591,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z396,(R Z2063 u112 112),Z4016,Z396⟩,⟨(R u82 (R u65 Z866 65) 82),Z2690,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1212,(R (R Z3119 u123 123) u128 128),Z1212,Z1212⟩,⟨Z1432,Z3756,Z1432,Z1432⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z2191 u47 47) u59 59),Z4061,(R Z510 u66 66)⟩,⟨Z964,Z2781,Z964,Z964⟩,⟨Z1236,(R u64 (R u63 Z3271 63) 64),Z1236,Z1236⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3837,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z621 15),Z2333,(R (R Z4115 u107 107) u112 112),(R u15 Z621 15)⟩,⟨Z1037,(R (R Z2907 u119 119) u128 128),Z1037,Z1037⟩,⟨Z1286,Z3462,Z1286,Z1286⟩,⟨(R u34 Z1802 34),Z3916,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u98 Z1949 98),Z3987,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u15 Z787 15),Z2624,Z4158,(R u15 Z787 15)⟩,⟨(R u82 Z1121 82),Z3003,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1397,Z3620,Z1397,Z1397⟩⟩,⟨⟨(R u1 Z415 1),Z2077,Z4030,(R u1 Z415 1)⟩,⟨(R u82 Z907 82),(R Z2696 u114 114),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1216,Z3177,Z1216,Z1216⟩,⟨Z1438,Z3789,Z1438,Z1438⟩⟩,⟨⟨Z522,Z2223,(R Z4068 u107 107),Z522⟩,⟨(R u18 Z983 18),Z2788,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1251,Z3317,Z1251,Z1251⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z3866,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R (R Z2377 u109 109) u112 112),(R Z4123 u107 107),(R (R Z666 u79 79) u109 109)⟩,⟨Z1052,(R (R Z2933 u59 59) u61 61),Z1052,Z1052⟩,⟨(R u82 Z1323 82),Z3488,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1836 98),(R Z3929 u107 107),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640415 ok1640415)
