import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2084366 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 128655746220096) (lf 286727) (lf 286727)) (lf 15637749927) (lf 15906513101) (lf 134706483716275)) (node (lf 918828891648401546) (lf 32439284441139) (lf 48934106587207) (lf 3293443)) (node (lf 5838659591) (lf 66524816023605) (lf 68725987057755) (lf 9664225296)) (node (lf 1812127759) (lf 11953940565911115726914) (lf 56631426072614) (lf 15033172003))) (node (node (node (lf 2617368583) (lf 16241942642) (lf 2617368583) (lf 2617368583)) (lf 129204361732267) (lf 6510223433) (lf 139104933028083)) (node (lf 95667176464522) (lf 133603213631667) (lf 972895731106496662) (lf 3162419)) (node (lf 396347555212083220) (lf 136901614280857) (lf 139103322218701) (lf 100065759117336)) (node (lf 1008911880453062800) (lf 6912794631) (lf 136904835915977) (lf 105564793733166))) (node (node (node (lf 92919001325703) (lf 15435874394) (lf 92919001325703) (lf 92919001325703)) (lf 1417387) (lf 50033618214931) (lf 66528305946681)) (node (lf 3422773267) (lf 12416622741) (lf 66526426767385) (lf 3342675)) (node (lf 1946378251) (lf 32438948806682) (lf 6510313552) (lf 10940022812)) (node (lf 1482915) (lf 14564270279) (lf 129758144512170) (lf 13087719478))) (node (node (node (lf 5033517067) (lf 16242221170) (lf 5033517067) (lf 5033517067)) (lf 1433773) (lf 7852466261) (lf 68726792364093)) (node (lf 99516339626131) (lf 100617327796375) (lf 136904298930329) (lf 3285391)) (node (lf 1286173) (lf 1581121) (lf 8634112179769926238370) (lf 138548935098396)) (node (lf 127005875314855) (lf 58829979607051) (lf 16980484269) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 15906480269) (lf 134156727894194)) (node (lf 1140973575) (lf 63225610002451) (lf 48384350765126) (lf 3211543)) (node (lf 118207768879251) (lf 94298575369917379513745432) (lf 68725718605901) (lf 123154966773776)) (node (lf 1745010702) (lf 1679561) (lf 127008828350631) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 14362034262) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 15101206733) (lf 139104664576181)) (node (lf 43981606076428) (lf 8929043885775664726162) (lf 48934106603545) (lf 3277117)) (node (lf 88520954929289) (lf 136901614182553) (lf 139103053652125) (lf 13087473688)) (node (lf 352291) (lf 127008023044231) (lf 15638012073) (lf 11677679662))) (node (node (node (lf 110511187435657) (lf 16912449626) (lf 110511187435657) (lf 110511187435657)) (lf 1941677) (lf 102158438002440724053245970) (lf 66527433523256)) (node (lf 12013707411) (lf 1499191) (lf 119311441764505) (lf 3318163)) (node (lf 3959644179) (lf 102816283967642) (lf 15101304993) (lf 105563585773596)) (node (lf 1482925) (lf 15638077641) (lf 1941613) (lf 12214640694))) (node (node (node (lf 10403045515) (lf 16913309820) (lf 10403045515) (lf 10403045515)) (lf 12953444497) (lf 14564368595) (lf 68726725247036)) (node (lf 117110136348821) (lf 101167352037526) (lf 9150593986187708924056) (lf 3342709)) (node (lf 414364153013288972) (lf 532536) (lf 860261) (lf 12215148598)) (node (lf 127005338427527) (lf 1679437) (lf 1941737) (lf 128655343566906)))) (node (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (lf 58827831877675) (lf 5033746447) (lf 2007157)) (node (lf 3154239499) (lf 92487031319405306755432466) (lf 14564384979) (lf 3227941)) (node (lf 118209782145171) (lf 106115288719529) (lf 68725987057741) (lf 128652524994576)) (node (lf 106113677893777) (lf 1876173) (lf 127008761233574) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 14027399313) (lf 136905641074869)) (node (lf 114908697043081) (lf 7852171315) (lf 66526426882121) (lf 3227973)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 1135030266232406172) (lf 10201374744)) (node (lf 1400995) (lf 5436416071) (lf 59930565173323) (lf 126455514972206))) (node (node (node (lf 900812294115631238) (lf 128657893703776) (lf 900812294115631238) (lf 900812294115631238)) (lf 3154460686) (lf 963886882651390098) (lf 136905574121688)) (node (lf 14161207443) (lf 252231819058266134) (lf 136903762043081) (lf 3178857)) (node (lf 6107389979) (lf 68723839311931) (lf 123709890896033) (lf 10469720092)) (node (lf 1368103) (lf 15638012041) (lf 13429788191944442740780) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 1581229) (lf 14832836821) (lf 16980541660)) (node (lf 1677910035) (lf 31339772813337) (lf 50033349713947) (lf 83572547584016)) (node (lf 121506572230797) (lf 581699) (lf 1908965) (lf 12886237248)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 1990771) (lf 12885450816)))) (node (node (node (node (lf 873787397950750854) (lf 15436636262) (lf 873787397950750854) (lf 873787397950750854)) (lf 90067113590792198824411146) (lf 4966629390) (lf 68727329415221)) (node (lf 385039) (lf 102816485367955) (lf 14564384919) (lf 3309863)) (node (lf 963870385950048390) (lf 136901614297257) (lf 105181121517887267174711324) (lf 85772107743256)) (node (lf 123705863905425) (lf 5839069255) (lf 13282196222757233557544) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 50033618231379) (lf 9298262528114529304756)) (node (lf 1812111379) (lf 7852171285) (lf 53332287332377) (lf 3211591)) (node (lf 7969822190145161576584) (lf 32439015923739) (lf 1843297) (lf 133051108442136)) (node (lf 827445) (lf 7047094345) (lf 58830449360938) (lf 138550143057966))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 11745419407) (lf 5973385299) (lf 1121530463204868280)) (node (lf 7748434236364146507923) (lf 30239925518358) (lf 123709622493337) (lf 3342697)) (node (lf 85772310036618) (lf 68723839311901) (lf 106993846205060452603936802) (lf 126454307012636)) (node (lf 100617059377319) (lf 7181279307) (lf 139104127639757) (lf 12482797626))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 1384593) (lf 14832803989) (lf 3187075)) (node (lf 47832447000599) (lf 66524816023607) (lf 50033282596890) (lf 95667175669776)) (node (lf 990879889489084564) (lf 1630403) (lf 57731273482311) (lf 14362001443)) (node (lf 7046897705) (lf 14832738507) (lf 63779392733234) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 133053792796736) (lf 286739) (lf 286739)) (lf 1515689) (lf 14027432077) (lf 134706483585203)) (node (lf 918828892453707914) (lf 63225610018867) (lf 48934106587159) (lf 3326211)) (node (lf 5838921751) (lf 35737953443865) (lf 53332555816989) (lf 13087408144)) (node (lf 213014) (lf 1646787) (lf 128108608643271) (lf 15033720928))) (node (node (node (lf 4764852231) (lf 16644595832) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 5436416017) (lf 136905641320661)) (node (lf 95667176464518) (lf 133602945163411) (lf 1777753) (lf 3277107)) (node (lf 396347555212083208) (lf 106115288604825) (lf 123709890863261) (lf 102264782405656)) (node (lf 1008911880453030032) (lf 98531217821732469624815622) (lf 136904835915945) (lf 11677491246))) (node (node (node (lf 110511187370119) (lf 15704342618) (lf 110511187370119) (lf 110511187370119)) (lf 11611234445) (lf 63227757748243) (lf 66528238960728)) (node (lf 5570256915) (lf 16443187381) (lf 103972048106303450790821912) (lf 3211609)) (node (lf 3959660571) (lf 12550815914) (lf 6510280784) (lf 95667980976156)) (node (lf 1417385) (lf 15638012103) (lf 129758144315562) (lf 117659958689846))) (node (node (node (lf 10403029131) (lf 16643981413) (lf 10403029131) (lf 10403029131)) (lf 12953444521) (lf 7852499029) (lf 68727262249052)) (node (lf 99516339658901) (lf 101167352135846) (lf 136903761928345) (lf 3178869)) (node (lf 33537051025421) (lf 4362567736) (lf 8929260084949279064226) (lf 11677319203)) (node (lf 127004935774343) (lf 99740291233316286277107722) (lf 139104127393965) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 5436432455) (lf 134156727763122)) (node (lf 3154255887) (lf 63225878437907) (lf 48384350765078) (lf 3244315)) (node (lf 100615582834823) (lf 106115288719541) (lf 68725718605853) (lf 9664503824)) (node (lf 88521223381137) (lf 1745097) (lf 127558852821190) (lf 15436374118))) (node (node (node (lf 11208302727) (lf 123159664394326) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 123709085556881) (lf 134706483601589)) (node (lf 43981606076424) (lf 8929061900174174208146) (lf 53332287348809) (lf 3350935)) (node (lf 101715631349911) (lf 7084382990303170461848) (lf 1135030266232471756) (lf 117657945423896)) (node (lf 417827) (lf 963880284776317062) (lf 136904835670185) (lf 123156980039726))) (node (node (node (lf 110512261177481) (lf 15033213024) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 102158438020455122562727954) (lf 136905641238745)) (node (lf 14161191059) (lf 31339772796967) (lf 123709622509769) (lf 3162467)) (node (lf 6107127827) (lf 35738222026805) (lf 15101272273) (lf 10469531676)) (node (lf 1876141) (lf 14027399305) (lf 68726792478797) (lf 15369420854))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 1581231) (lf 14832804051) (lf 139104664527069)) (node (lf 954862087250813074) (lf 100617260679318) (lf 51133398278219) (lf 3252619)) (node (lf 121506840682651) (lf 12953526433) (lf 893029) (lf 12482723875)) (node (lf 127005875298439) (lf 5436448843) (lf 1941713) (lf 133053390143546)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (lf 58827831894059) (lf 5369315398) (lf 68727597867123)) (node (lf 122891) (lf 102816619602099) (lf 119311441748167) (lf 3260709)) (node (lf 118209782145159) (lf 106115288719513) (lf 53332555702301) (lf 133050571571216)) (node (lf 123705863938193) (lf 1876181) (lf 1908841) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 128657222615126) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 15101206673) (lf 139104664330421)) (node (lf 10805715081) (lf 4094107701) (lf 48934106505241) (lf 3260741)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1135028616360984732) (lf 15369175064)) (node (lf 1466531) (lf 5973286983) (lf 59380809351242) (lf 128654538260526))) (node (node (node (lf 1138699) (lf 133055940280416) (lf 1138699) (lf 1138699)) (lf 3154427918) (lf 1089987672217763986) (lf 136905574121656)) (node (lf 12013756563) (lf 30790016974886) (lf 119311441666201) (lf 3211625)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 1013430876934635680) (lf 123155772080156)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 16980484331) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 133056611369066) (lf 13624500363) (lf 13624500363)) (lf 1417361) (lf 16443449557) (lf 16980476124)) (node (lf 1677910023) (lf 66524279136309) (lf 50583642456138) (lf 85771570872336)) (node (lf 121506572181645) (lf 614467) (lf 1941733) (lf 1597475)) (node (lf 8486322021408760414342) (lf 6241755149) (lf 64329148555347) (lf 13087801408)))) (node (node (node (node (lf 1105927) (lf 15704342595) (lf 1105927) (lf 1105927)) (lf 90068884478223274941366282) (lf 1712209) (lf 112434528969722038816768052)) (node (lf 96216999387275) (lf 133603213615283) (lf 14430134471) (lf 3162411)) (node (lf 1253401) (lf 136901614297241) (lf 105181121531399715324264476) (lf 10200834072)) (node (lf 123708011454617) (lf 6912811079) (lf 16712016103) (lf 16912769148))) (node (node (node (lf 7305658333200028598407) (lf 15033172058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 63227757764691) (lf 9298276040562678857908)) (node (lf 1812127763) (lf 12416622771) (lf 66526963769417) (lf 3342667)) (node (lf 7969822190145161560200) (lf 32989308665898) (lf 53332555800657) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 130307900334283) (lf 102266795671606))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 6241820755) (lf 2072701)) (node (lf 10182981059645553156114) (lf 101717107957927) (lf 136903762026649) (lf 3178861)) (node (lf 102265051635858) (lf 68723570810909) (lf 106994141352965631956762658) (lf 128653330300956)) (node (lf 96218610196615) (lf 7181393995) (lf 139104127639725) (lf 13087752250))) (node (node (node (lf 95117487743115) (lf 138554706460786) (lf 95117487743115) (lf 95117487743115)) (lf 1581201) (lf 16443416725) (lf 3195139)) (node (lf 3691175955) (lf 31339772715033) (lf 1810525) (lf 100065222246416)) (node (lf 990879889489084556) (lf 1663171) (lf 57181517660230) (lf 14362632278)) (node (lf 1384615) (lf 15906480331) (lf 63779392602162) (lf 12885729344))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136352327729216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384585) (lf 15906611405) (lf 133605898215603)) (node (lf 1171471) (lf 32439284424723) (lf 48934106488855) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 66524816023593) (lf 68725718605909) (lf 117657408552976)) (node (lf 213006) (lf 1679555) (lf 128108608643239) (lf 827427))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (lf 129205167038635) (lf 6510223377) (lf 136905641320629)) (node (lf 95667109314694) (lf 133603213598867) (lf 53332287348821) (lf 3309875)) (node (lf 101715094462613) (lf 136902151184553) (lf 139103322218653) (lf 105563317338136)) (node (lf 1335331) (lf 127008023060679) (lf 16712016073) (lf 13087653934))) (node (node (node (lf 110512261111943) (lf 16241279066) (lf 110512261111943) (lf 110512261111943)) (lf 15906218155) (lf 63228026183699) (lf 66528238960696)) (node (lf 10134659219) (lf 16443154581) (lf 123709622509781) (lf 3178845)) (node (lf 6107144219) (lf 12550815898) (lf 15101305049) (lf 100066027552796)) (node (lf 1482921) (lf 13490512009) (lf 1062978719843958954) (lf 12214550582))) (node (node (node (lf 11476770955) (lf 16644874360) (lf 11476770955) (lf 11476770955)) (lf 11745435793) (lf 6241820693) (lf 68727262249020)) (node (lf 117108525703317) (lf 101167352135830) (lf 8265118743802991411352) (lf 3277173)) (node (lf 51131384569883) (lf 4362567736) (lf 8929278099347788546210) (lf 11678277678)) (node (lf 100617059360903) (lf 129206375243915) (lf 9298226494919463764140) (lf 15369453626)))) (node (node (node (node (lf 1597575) (lf 737347) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 5436432399) (lf 1099011914909499570)) (node (lf 139279) (lf 92484965266054652776169490) (lf 48384350666774) (lf 3178789)) (node (lf 118207768879239) (lf 101717107974297) (lf 68725987057749) (lf 15369109520)) (node (lf 106113677893785) (lf 1876169) (lf 127558852821158) (lf 15704342563))) (node (node (node (lf 13355786375) (lf 14362124374) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 15101206729) (lf 139104933028053)) (node (lf 88520417992841) (lf 1482805) (lf 66526963769431) (lf 3178821)) (node (lf 101715094462601) (lf 9150449853405433594024) (lf 1008927826794610844) (lf 10201284632)) (node (lf 811043) (lf 1035937878814244998) (lf 9150634525732254580904) (lf 11677769774))) (node (node (node (lf 110512261243017) (lf 15369764960) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 133605092925651) (lf 136905641238713)) (node (lf 10403111059) (lf 31339772698647) (lf 136904298930391) (lf 3309923)) (node (lf 3959644171) (lf 35738222026797) (lf 15101272225) (lf 13087506460)) (node (lf 1876149) (lf 15638143177) (lf 68726792233005) (lf 126456051843126))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 1433745) (lf 16443416787) (lf 139104597410012)) (node (lf 954862087519248530) (lf 1515577) (lf 51133398278171) (lf 3187075)) (node (lf 86322065875085) (lf 12953518240) (lf 958565) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 1908945) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 1597541) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 5369315342) (lf 66528306159701)) (node (lf 3154239495) (lf 100617462112403) (lf 119311441748119) (lf 3309861)) (node (lf 819738705199775878) (lf 136902151184567) (lf 68725987057693) (lf 136349106503696)) (node (lf 123708011454621) (lf 1026937276964864194) (lf 66527500754985) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 133055269191766) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 1008921229187940496) (lf 9298276040563618513076)) (node (lf 7674566190327676371080) (lf 7852204085) (lf 66526426882073) (lf 3293509)) (node (lf 7969822190145161576596) (lf 33539064487963) (lf 1843415) (lf 126454038577176)) (node (lf 1859747) (lf 7047028807) (lf 59380809351210) (lf 133052584837166))) (node (node (node (lf 1812045835) (lf 136354475212896) (lf 1812045835) (lf 1812045835)) (lf 25841342136334) (lf 1089988771729391762) (lf 136905573990584)) (node (lf 14161240211) (lf 30790016974870) (lf 136903762043033) (lf 3228009)) (node (lf 102814874558611) (lf 68723839311925) (lf 1859683) (lf 10469810204)) (node (lf 56628003266567) (lf 1663051) (lf 15906726093) (lf 138550679928886))) (node (node (node (lf 7453250302387237781643) (lf 136355146301546) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953395345) (lf 14564368533) (lf 139104597410012)) (node (lf 3691192343) (lf 35737953558569) (lf 50583642456090) (lf 9663963152)) (node (lf 720662262378037388) (lf 680003) (lf 2007269) (lf 1335363)) (node (lf 3825541159) (lf 7315496973) (lf 64329148424243) (lf 117660629778496)))) (node (node (node (node (lf 4764803079) (lf 15705071722) (lf 4764803079) (lf 4764803079)) (lf 102816082665643) (lf 6510223437) (lf 112434676543674628493180980)) (node (lf 96216999387271) (lf 133602810945683) (lf 14430134423) (lf 3244331)) (node (lf 48929945346057) (lf 106115288703129) (lf 139103322218709) (lf 10939990040)) (node (lf 123708011454609) (lf 6912925767) (lf 15638257865) (lf 100067235512366))) (node (node (node (lf 1122313) (lf 827482) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 63228026200147) (lf 2039929)) (node (lf 3422740499) (lf 12148170901) (lf 53332287234073) (lf 3162451)) (node (lf 1269787) (lf 32989308665882) (lf 53332488683600) (lf 138548666662936)) (node (lf 1384611) (lf 7047159881) (lf 130307900334251) (lf 105565330604086))) (node (node (node (lf 2885902347) (lf 15705350250) (lf 2885902347) (lf 2885902347)) (lf 12953444525) (lf 7852433491) (lf 68727329366077)) (node (lf 86321931657363) (lf 101717107957911) (lf 136904298930377) (lf 3244397)) (node (lf 102265051635850) (lf 68723570745373) (lf 106994141370980030466244642) (lf 133051376877596)) (node (lf 127005338443943) (lf 6107521035) (lf 130307900154029) (lf 117660227125306))) (node (node (node (lf 95118293082253) (lf 138555109113976) (lf 95118293082253) (lf 95118293082253)) (lf 864786797510852752) (lf 9003002018649834406036) (lf 3227907)) (node (lf 5838659603) (lf 66524279136281) (lf 53332555817045) (lf 102264245534736)) (node (lf 990878240020267148) (lf 1728707) (lf 57181517660198) (lf 737315)) (node (lf 12416524455) (lf 13758980237) (lf 63228495937586) (lf 15369502784))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 1908905) (lf 14832738445) (lf 134156727894226)) (node (lf 1140973579) (lf 63225878470707) (lf 47834326425623) (lf 3277077)) (node (lf 100615582834835) (lf 66524816023577) (lf 51133398294557) (lf 9664413712)) (node (lf 180238) (lf 1745091) (lf 128108608413863) (lf 1335397))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 53331750363153) (lf 139104664576213)) (node (lf 1187857) (lf 6863008549520194945170) (lf 66526426882133) (lf 3211577)) (node (lf 119307280507029) (lf 136902151184537) (lf 139103053717661) (lf 10201096216)) (node (lf 319523) (lf 118210990497927) (lf 16712016041) (lf 117659421818926))) (node (node (node (lf 92919001391241) (lf 16643981402) (lf 92919001391241) (lf 92919001391241)) (lf 1417357) (lf 102157552558725185994768402) (lf 66528238829624)) (node (lf 10403094675) (lf 1098979476296319124) (lf 136903762043093) (lf 3244381)) (node (lf 50031738724379) (lf 12550750362) (lf 15101305041) (lf 102265050841116)) (node (lf 1876137) (lf 14564335817) (lf 129207784521898) (lf 123157516910646))) (node (node (node (lf 13624254603) (lf 16912449637) (lf 13624254603) (lf 13624254603)) (lf 1433769) (lf 7852433429) (lf 68727262117948)) (node (lf 117110136316053) (lf 828762948696850582) (lf 9150562459341049888920) (lf 3309941)) (node (lf 414364153013288980) (lf 532540) (lf 827491) (lf 12214255651)) (node (lf 127005875364007) (lf 112163810721930) (lf 15906709713) (lf 126456320278586)))) (node (node (node (node (lf 1204363) (lf 1597530) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 5436399631) (lf 133605831098546)) (node (lf 3154255887) (lf 92487031301390908245950482) (lf 47834259308566) (lf 3195173)) (node (lf 118209782161559) (lf 136901614297269) (lf 53332555767837) (lf 126453501706256)) (node (lf 123705863938201) (lf 1745101) (lf 127558852591782) (lf 15704809578))) (node (node (node (lf 10134610055) (lf 15369683030) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 123709085524113) (lf 139104933028021)) (node (lf 114908697059465) (lf 4094074931) (lf 53332287348761) (lf 3195205)) (node (lf 119307817394325) (lf 9150418326558640242840) (lf 1135030266232471708) (lf 123155503644696)) (node (lf 1368227) (lf 1646665) (lf 1925227) (lf 15369355310))) (node (node (node (lf 756688309946753158) (lf 126458870415456) (lf 756688309946753158) (lf 756688309946753158)) (lf 3154460710) (lf 133605092909203) (lf 136905641107641)) (node (lf 12013723795) (lf 30239992635415) (lf 123709622509721) (lf 3342691)) (node (lf 6107127819) (lf 35738222026781) (lf 15101206689) (lf 117658213859356)) (node (lf 1026919682631073954) (lf 14564270217) (lf 13429720636300764741676) (lf 128655075131446))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 12953428113) (lf 14295916693) (lf 16980541676)) (node (lf 1237015) (lf 35737953558581) (lf 51133398212635) (lf 3219847)) (node (lf 121506572230805) (lf 1597507) (lf 1876195) (lf 12885426211)) (node (lf 8486322024707362447522) (lf 6241787981) (lf 15839592656) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 1876163) (lf 1597587) (lf 1597587)) (lf 58827831861259) (lf 5369282574) (lf 68727329415253)) (node (lf 122887) (lf 133602945179827) (lf 14564384967) (lf 3326245)) (node (lf 963853893275631750) (lf 101717107875993) (lf 105180088500219139439820828) (lf 138548129792016)) (node (lf 106113677861009) (lf 1630279) (lf 13282128667113555558440) (lf 16644333688))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 1728595) (lf 9150688575524852891828)) (node (lf 1204243) (lf 7852236853) (lf 66526963769429) (lf 3342661)) (node (lf 7969822186296669536392) (lf 33539064422427) (lf 1835222) (lf 128653061865496)) (node (lf 434211) (lf 5973352521) (lf 59380809154602) (lf 136351119769646))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 11745452199) (lf 1744981) (lf 136904768684216)) (node (lf 14161436819) (lf 30790016876566) (lf 136904298930389) (lf 3260777)) (node (lf 102814874558603) (lf 68723839311917) (lf 63229100089443) (lf 15369207836)) (node (lf 88858040197222780681601030) (lf 6107537483) (lf 15906726061) (lf 105565599039546))) (node (node (node (lf 1155085) (lf 138554169589866) (lf 1155085) (lf 1155085)) (lf 1581225) (lf 16443482325) (lf 3162371)) (node (lf 5838675991) (lf 35737953558553) (lf 50583642390554) (lf 10939924496)) (node (lf 8117288054694580748428) (lf 811075) (lf 1892455) (lf 1597603)) (node (lf 7046766631) (lf 14027432139) (lf 63779392733266) (lf 12885639232)))) (node (node (node (node (lf 1543626759) (lf 16241279043) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 5436448785) (lf 112434676557187076642734132)) (node (lf 79174434898054) (lf 102816619585683) (lf 14430036119) (lf 3309867)) (node (lf 48932092846103) (lf 136902151184565) (lf 123709890928797) (lf 95667712540696)) (node (lf 1008894837687255184) (lf 5839052807) (lf 15638257833) (lf 102266258800686))) (node (node (node (lf 84122371432583) (lf 1876058) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 63228026216531) (lf 66528306077785)) (node (lf 5570224147) (lf 16443154611) (lf 66526963769369) (lf 3277139)) (node (lf 1946378259) (lf 32989308600346) (lf 6510313560) (lf 10469269532)) (node (lf 1417379) (lf 14027399367) (lf 129758144512202) (lf 12214362166))) (node (node (node (lf 5033385995) (lf 16241279077) (lf 5033385995) (lf 5033385995)) (lf 11745468561) (lf 6241853525) (lf 68727329235005)) (node (lf 99516071190675) (lf 101717107859607) (lf 123709622395033) (lf 3309933)) (node (lf 102264984453258) (lf 95509714816837451367415836) (lf 133606435250403) (lf 136349911810076)) (node (lf 100616656707719) (lf 7181262859) (lf 16980484301) (lf 12482986042))) (node (node (lf 112710479126669) (lf 1466419) (lf 1761367) (lf 3260675)) (node (lf 3691175943) (lf 35737953542169) (lf 53332555817037) (lf 105562780467216)) (node (lf 990879889489035404) (lf 1859779) (lf 57181517430822) (lf 1335386)) (node (lf 11342766217) (lf 14832771277) (lf 134706483716307) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94243fc3c70729 0x12fc39a48818116 0x22160a881829107 0x220e4378883109d) (w 0x162a443c13d0689 0x134c1ca48898abe 0x22360fe82e49117 0x8ac1a1488f85d6)) (q (w 0x224e17682e49123 0x96a44ac3f710fd 0x74c12748978456 0x226e10683469133) (w 0x61444ec251027a 0x42c0f282e8913f 0x228e15083429143 0x22961b2834f0ea1))) (q (q (w 0x229e1bd837f0b7d 0x942454c1510309 0xa9400c48ab8426 0x1bb435048ad8366) (w 0x6ec147868d0d43 0x22be17c82d2851f 0x18ea1b1c35106c5 0x221c0c248b18586)) (q (w 0x22d607a81869167 0x19ba45bc2bb054d 0x174c2f748b9848a 0x1b1c37586b09177) (w 0x163228bc5170702 0x135432b48bd83ce 0x23062708656917f 0x73a461c6210c15)))) (q (q (q (w 0x169432848c5863a 0x202c3bd8018918f 0x203c3bf80189193 0x1e6c41380188eff) (w 0x1fcc3b880189197 0x1e0c40980188ee3 0x1f6c3b680188f07 0xe0434286b68edb)) (q (w 0x14741ca48cd8d2e 0x92433948cf8a42 0x231619188c491a3 0x19ba445c4c91115) (w 0x23562b988d38aea 0x56e0ae800f02b5 0x19b20aec27f0679 0x6246bc5730aea))) (q (q (w 0x20da3b4c7c10ed2 0x23663fa87c305f2 0x195246dc1e705d5 0xbe442a48dd89aa) (w 0x73a46fc7c70ff2 0xe023bdc82f0ef6 0x6cc1a148e18d5a 0x235446248e38362)) (q (w 0x1e6c0e748e391c6 0x1a1434b479b90d2 0x1a412d46858376 0x34c16d80190d2f) (w 0x239610e83470686 0xd0a473c6210ca9 0x1bc1a148e98482 0x8ac2e148eb868a))))) (q (q (q (q (w 0x23be310860891db 0x1942478c55f0b81 0x166c41848f38c42 0x23de0cd836c91eb) (w 0x79c12d48f98626 0x21b421f884091f7 0xd441a7876091fb 0x24061ac836691ff)) (q (w 0x240e3fb843f1005 0x24163a183590f71 0x241e1bc837f0b21 0x1a5e1148697068d) (w 0x24263b287a50031 0x20ea485c2bd01d9 0x181a486c753028a 0x7c2487c56f0aea))) (q (q (w 0x15d432941f1835e 0xa7c17249118ae2 0x170c2b24913820e 0x1eda48ac01300e2) (w 0x20ea48bc7a7095a 0x24663a988570a16 0x246e0e181c9065d 0x179248ec20304f9)) (q (w 0xaec1a2491f8ae6 0x248e12081ce9243 0x1a34492c6ed0ced 0x854493c1bb000a) (w 0x18543234929841e 0x24ae25f86468c2b 0x24b643a82f91001 0x19de33c86770009)))) (q (q (q (w 0x8d233cc6130bf5 0xbe439d42358482 0x6bc0f7492f85ee 0x1e7417c87a083df) (w 0x24ce0e982549263 0x24d642382fd0e59 0x158a49bc2fd1255 0x171a2b1c1b50ade)) (q (w 0x171a49cc06f00e2 0xda2035c06b00da 0x174c2e0406d85f2 0x24f630886709277) (w 0x208a49fc5d30cd9 0x18da4a0c7f305f2 0xafc338494388e6 0x251e27d893c928b))) (q (q (w 0x16da4a4c2870679 0x1844337494b8426 0x253e2e48672929b 0xb4a4a8c59d0bdd) (w 0x17242f7495383a6 0x255e23b867292ab 0x1af635686ed0d79 0x20124acc62d0ce1)) (q (w 0xd4c3a4495b85fa 0x257e238839492bb 0x184430986511009 0x17bc10385ac92c3) (w 0x258e26e83948b5b 0x20024b2c1c30661 0xb0c31c49678b86 0x191a4b4c6510cae)))))) (q (q (q (q (q (w 0x155c400496b896a 0x81c32b496d8ffe 0xb940fe81f092df 0x624b9c2eb12e3) (w 0x1ab238ec7290e3a 0x1ab61c08005124a 0xa161408285124d 0xcba0dec1bd0031)) (q (w 0xe52197c36d0406 0x15d44b44925885a 0xa8417549758ca2 0x25e6150834892ef) (w 0x6ea4bdc31106d9 0x11cc33648cd919a 0x15862b7856092fb 0x12e0e3804b0729))) (q (q (w 0x14c24bfc3c10755 0xd12297c52f071e 0x11dc30345318542 0x16ac26886509303) (w 0x194410486549307 0x261e33887b8930b 0x262608881130031 0x119c1fa823f1199)) (q (w 0x199c3348301060a 0x59e1b2816702d2 0x183a0b4c0f70305 0xa54172423f8542) (w 0x23361a8833c87eb 0x13ca4c5c6130c8d 0xf74356498d8a02 0x5140b3498f87ae)))) (q (q (q (w 0xefc2c7499186b2 0x157c30349938792 0x265e1ac8364932b 0xdb22f2c4050bc9) (w 0x54427b4999831a 0x110421c86ac9337 0x137c26c8394933b 0x26861838368933f)) (q (w 0x24924b1c4d712c5 0x51427b49258852 0x9242f249a387b6 0xafc1a145e58bde) (w 0x269e0468184934b 0x13da4d4c1430305 0x7ec12d49ab8a02 0x26be04c8184935b))) (q (q (w 0xa9a4d8c2a10c11 0x26d615f89b3868e 0x73c32b85db0c75 0xafc4da81e105b6) (w 0x11442c686070c1e 0xeac4bf838b0786 0x73a4dac55f0b82 0x26e631589b78bae)) (q (w 0x18244ddc297136d 0x167410083951372 0x162c2c8820103da 0x157c3d287af0eca) (w 0x26fe2808662937b 0x270630886270f72 0xe9430387ab072a 0x26f44da849b0a6a))))) (q (q (q (q (w 0xf9403885c90f52 0x1ebc3b285c70b82 0xf96007855f0f4a 0x183c117862b054d) (w 0x1d942af83e50c0e 0x132438f49b5801e 0x26f607780f50942 0x1c7c25f82fd0245)) (q (w 0x73a4e1c79d137a 0x16f4315807500f6 0xb5203dc60f0c16 0x24c403d89c584fe) (w 0x23437c804706da 0x1e743d78765010a 0x13242508129030e 0xeb44de803d1386))) (q (q (w 0x14dc3ce87a5136a 0x89c03a403d8f56 0x154c0e780af0162 0x66409a847901ce) (w 0x231203dc4d9008e 0xaec30541298492 0x4a6094832d0586 0x11cc462c9c50c15)) (q (w 0x12324e1c0f50942 0x1e9c1ce89c7896a 0x3c08a80f51386 0x1c7c17e89b50f62) (w 0x16f44d949c38f3a 0x39c23d86070c16 0xd143cf49b38eca 0x272e0a281829393)))) (q (q (q (w 0x4ec0c589cd8e86 0x11dc46249b39366 0x4ac4e6807902ee 0x3c4d982ed024a) (w 0x4b401e41258f3a 0x270c26484a10a6a 0xf63d289b5075a 0x1be4095c08d030d)) (q (w 0x26f401e8125025b 0x270c3ce84c90942 0x1e944da83ad0f52 0x11c094807a807b) (w 0x1ee3d78765025a 0x49609980e51399 0x4b2094c5d30f71 0x136403d81250332))) (q (q (w 0x3c29b81190206 0x1ea44e1879d0c7a 0xf43d387a5075a 0xaec4db403d936a) (w 0x1c7a03dc655130a 0xe7424684db01f2 0x128c26387a7024b 0x1d94311860b00f6)) (q (w 0x4b63d8879d0f5e 0x1eda462c1030919 0xf64da812d007a 0x182a096c3490f3d) (w 0x26ce31184c700f6 0x60a4e1c9bd0305 0x1e9c09e89cd8206 0x104c1f784f6939f))))))) (q (q (q (q (q (q (w 0x273a4e8c99d131e 0xf409e879d1386 0xf64da87a5075a 0x2143a1807900e9) (w 0x269c0c285030df2 0x181c0a885bd0a7e 0x128429884730f3e 0x1d629a87ab0f52)) (q (w 0x1d24dac22f12f1 0x60c07784a10946 0x1ea44da879f02a2 0x1d601e87a5075a) (w 0x7844e1c59f0b19 0x89c31581cf139f 0x1d942af83e50c0e 0x10842a142278f5e))) (q (q (w 0x13fc35b838107cb 0x14341853f0d56 0x132438f80f301e2 0x1e8c07784a10946) (w 0x1ea422b87ad0ec6 0x4f40c185350f56 0x14c3d283ad00ea 0x4a203ac03d044e)) (q (w 0x14da094c53f0a02 0x1326305807b12c6 0xe3c3d787650c46 0x14da4e9c0750f4a) (w 0x13ec29f49d58a72 0x16042ca81d693af 0x1b3434c855d0af6 0x3f400286810d92)))) (q (q (q (w 0x1ea40a881830202 0x17c43d687630f46 0xe743cf80530b5e 0x26d44e987b70f4e) (w 0x89c3d880750592 0x1b2434c49b5807a 0x140fb81d70d02 0x40407e85810af6)) (q (w 0x1ea4451879f110a 0xb2402987630f46 0xe7403785c70aaa 0x26d411387b10f4e) (w 0x1d0a01ec03d00ea 0x198c285807582fa 0x189c23d84770f72 0x16ec3d486070c22))) (q (q (w 0x172401e806700e2 0x75e1ce848c807b 0x1ec3d884a30249 0x181c30587a70abe) (w 0x1d943d786231366 0x183c2de8348824b 0x1e7c09e8227915a 0x1ea44de88850306)) (q (w 0x16ee3d2803d075a 0x274234cc1290f51 0x123c04980970962 0x40c0a88189091a) (w 0x89c3cf839d0f52 0x115c3d687630f46 0x1d943d28019016e 0x89e3d387b10f6e))))) (q (q (q (q (w 0x26724dac5150a7d 0x25c25886630a12 0x624246848f0126 0x1ee41ce87a90206) (w 0x34c30586110c4e 0x16ec3d38227027a 0x1eb43b187a30f62 0x1e9401e80190b92)) (q (w 0x49609287b70eca 0x171c45682450461 0xeb425042278c1e 0x271c38f45bb9312) (w 0xa8c06c80ef020e 0x3663b287a50032 0xe7406c80cd12e5 0x11ec3db85bb0f4e))) (q (q (w 0xa8c30584730c46 0x157c3d881250f3a 0x1e9401e8019044e 0x1e9401e83e70eca) (w 0x14044c3403d871e 0x49609e816881b3 0x1d9431189b30991 0x89e1c787a50f5e)) (q (w 0x77c264c31705d1 0x36627d80d88b77 0xe42dd89bb05d5 0x128c25f84a10e3e) (w 0x1ebc3b289890d32 0x1eac01e80070f4a 0x9e40e746998a6a 0x150421286f90bae)))) (q (q (q (w 0x1ebc3b280d90536 0x22dc073813681b3 0x270430580d9054e 0x1c7c08684a1005a) (w 0x1a6409484a3097e 0x1d9429a87a90f56 0x36601e80090b92 0x8fc15085bd0685)) (q (w 0x4a635b838081cf 0x73a34cc1350e3d 0x3bc17485d703be 0x18ac323848d05da) (w 0x1ade3d787650c22 0x3dc38f85bb136d 0x182c14b848d01de 0x1ade3d787650d6e))) (q (q (w 0x92c332835300e9 0x11ec23b81cf0f72 0x1d94308862b0c4e 0x182a03ac5c90f5e) (w 0x1e7c0af80751376 0x1c7c08585bb01ce 0x1ebc3b286b7096a 0x20a03ac009000e)) (q (w 0x2d42a9824b0a3e 0x23437c8199007e 0x104c20c841b010a 0x12d4220871f131e) (w 0x123424784a30962 0x1ea403a879d0206 0x1e9c1ce89d50f56 0x1e8c11387b701b2)))))) (q (q (q (q (q (w 0x115c1c787ad0ec6 0x1ec401e801b000e 0x3663d283e680eb 0x39e0e781e31385) (w 0x26e2113c0390b19 0x181c31580e70386 0x1d9401e80750abe 0x43c38f403d8f5e)) (q (w 0x1ade042818680eb 0x261e08080970311 0x262607c82fd05a9 0xba24d9c2bb0ca9) (w 0x195a4dbc039006e 0x3dc24649b98632 0x26f601a81f09377 0xd024e0c2e305ca))) (q (q (w 0x7144de49c382a2 0xe524dec2e305ca 0x1ebc3d2803d0baa 0x271e1ce8488807b) (w 0x15ea4e8c20305d1 0x164c30489d38aaa 0x13e203dc65100f6 0x3f44c784190302)) (q (w 0x12c44ecc48f0202 0xe7403d87b70912 0x1eb43b287630f46 0x11b42348457086e) (w 0xe5422687a70f52 0xf43d787a50baa 0x344172407b8f62 0x164401b82ea93b7)))) (q (q (q (w 0x16340fe865693bb 0x8c42e349df8b46 0x189414b860893c3 0x1ac6358838093c7) (w 0xeaa4f2c10305a9 0x279e2c5858d0072 0x166c32849e98b26 0x27861f389e093d7)) (q (w 0x1c1d581ed0b21 0x73c14b829b13c2 0x18242af89e70b3e 0x17541ca844d08da) (w 0x1e943d787650bae 0xf603d855f007a 0xb9203dc6210cd9 0xc6c17449e18c9e))) (q (q (w 0x27be1cb84a093db 0x14fa4f8c5010a81 0x27d627d89f38946 0x182a4fbc08d0df1) (w 0x1c7a4fcc625052e 0xe024fdc48d01ee 0xafc31d46b58d6a 0x15ea4fec6070c1e)) (q (w 0x7dc2cc49ff873a 0x19ba500c57b0b02 0x140429f4a038c42 0xf450187b9140b) (w 0x28260468414940f 0x1be41ea8a0b884a 0x73c12082730b86 0x1ebc3b285ef0b4e))))) (q (q (q (q (w 0x18944d9860a941b 0x128c4f8841b141a 0xf450187b9140e 0x15341b649b38f56) (w 0x17043128922940f 0x169c2bd85550c0e 0x1e9c2f7839d0b26 0x1d944d985350852)) (q (w 0x1e941ca87b1007a 0x19cc3dc49b38f5e 0x24941ff87ab13e2 0xf44d985ad0836) (w 0x26ce3d787a5072a 0x283e37c808d082d 0x1ea235ec6bd0701 0x106c4f849b39366))) (q (q (w 0x1eac01e8a0d1423 0x131c32a82bb0a6a 0x28364d986230c16 0x26cc311803d0cdd) (w 0x284c50687b89427 0x27fa4eac9d5141b 0x1eac4b186510b26 0xe3c3d287af13aa)) (q (w 0x26cc31186070aaa 0x1ea43d88a0d0f4e 0x2836072847c93ab 0x17042df807307cd) (w 0x24c418380749427 0x147433640758f42 0x283a50bc627142b 0x16b4507c4330836)))) (q (q (q (w 0x140433687b89433 0x287629e8a1b89f6 0x1ec43d7839d1431 0x287e20d85429433) (w 0x1eac48b87af0b5a 0x275401e87a71432 0x288627d85409433 0x106c4f887b90cda)) (q (w 0x16b2511c7af0b5a 0x288c31387b91422 0x286429a87ab0f52 0xf43d789b313aa) (w 0x27561ce84129367 0x3661c7807301b1 0x190a50cc59b13cd 0x279c48b8a238b26))) (q (q (w 0x23c2512c7b70f4a 0xf42af85bf01b2 0x168c49140d99366 0x248e15f87af0eca) (w 0x644ef82a303d9 0x16344f38039092e 0x19cc4fe89230b16 0x23c430780730c0e)) (q (w 0x3641ca83f90eca 0x157c2df87af0f4a 0x17ba06cc9b3007a 0x51427a47658b36) (w 0x269a4d9c7431247 0xd41714a27828a 0x18145094a2985ca 0x28b618a86549457)))))))) (q (q (q (q (q (q (q (w 0x3643d2803d1455 0x12241de857a9457 0x18242aa839d13b2 0xe5422b846d1456) (w 0x1ebc3d687630f46 0x1e9c06c84370f4a 0x158a4ecc7a90f62 0x324485456386fe)) (q (w 0x15860da85609217 0x7b2155c1b30555 0xdf422841ed835e 0x18de2ba863688a3) (w 0x159231cc5750c71 0xde41d54565836a 0xaa60d982a88757 0x8c2229c37d08a5))) (q (q (w 0x6c411942318362 0xf9e1bd83e68467 0x7ca22ac37d08a9 0xde41d641f3835e) (w 0x18d62ba8634875b 0x22c2153c1b3054d 0x15d431d48b18aea 0x22561bd88948c77)) (q (w 0x250a45bc1b3116d 0x6c411a49438aea 0x25fe1bc897e846b 0x165a10dc1a90435) (w 0x15b430e45978ad2 0xe8e1b883a28c3b 0x16621f1c37307c5 0x15b430f45998ad2)))) (q (q (q (w 0x186e2b6861a8c3f 0xa32148c1ab0521 0x15ac2e8428d8356 0x173e2b585ce8ba3) (w 0x111a225c3750895 0xdd4224444786ea 0x8660d482188893 0x15622adc1ad0ab5)) (q (w 0x6b42ae4559835a 0x16ee08585ba8abb 0x2452147c1ab051d 0x6a44944915836a) (w 0x263e1b9898e9253 0x23924cec3751339 0x2c07348e5837e 0x1a06340800481cf))) (q (q (w 0x12341c6830009 0x19f4002467b8cf6 0x1633f80048cfb 0x6ea33fc68d0375) (w 0x1a440dd468d8d1e 0x1a4634981ba8d1f 0xe020ddc6950375 0x1acc1c046938d5e)) (q (w 0x1a5637686ca8703 0x19ea34dc6ed0d35 0x1bbc346467b8dde 0x1a4e37786928d1b) (w 0x19f2357c6eb0da9 0x1bac347467d8dd6 0x1ac637586b08d1f 0x12359c6e10dad))))) (q (q (q (q (w 0x1b8434840058dc2 0xe0637083808d23 0x1ad2340c6c90d01 0x1aac34146b58d92) (w 0x6be0d780188d07 0x620e0c1c10031 0x69400c41b5836a 0x6c60d88018834b)) (q (w 0x620d9c1b30031 0x1dd400c41bf837e 0x1b263c380188d57 0x62365c78b0031) (w 0x1d0400c46d58f26 0x1b863cb80188daf 0x62375c78f0031 0x2c0e740198dee))) (q (q (w 0x4600881ce8017 0x73a00ac015039d 0xddc2ad41cf8eee 0x15661bb85588ab7) (w 0x156a2aec3770ab9 0x159c2ac455b8ace 0x15762b3855c8ab3 0x1592376c37f0ac1)) (q (w 0xdfc0da45658ade 0x6963b981a4836b 0x1b22355c36f0d55 0x205c0e746c9902a) (w 0x1b2e40c86ca839f 0x1b5a36ac8210da9 0x208c37046d78e9a 0x1bae40e86ea8dc3)))) (q (q (q (w 0x245200cc7030031 0x15cc07346ef80de 0xe5422689d881cf 0x1bde3d787a501b2) (w 0x1062173c2e70f39 0x1d0627c848f0302 0xbac3ce8103091d 0x10a42f7820703e2)) (q (w 0x2406880d7073a 0xf429a87a708a2 0xe3c3d880d9086e 0xea422846f78dee) (w 0x22c23bac0d70366 0x7b4172864d0ce6 0xeac30485910402 0x114400480d101ae))) (q (q (w 0x279c1f3838f07f2 0x23c42df80730a6a 0xf406c86f70abe 0xf6c4ea46f78f4a) (w 0x1e1e124891e8eef 0xb7445b478b8b5a 0x1e4e01581f08f1f 0x1e5e008800b0365)) (q (w 0x1c7c40bc15102d1 0x3d416a4915831e 0x13e24eac2fd123f 0x28ae0a889d987b6) (w 0x265a517c34f06c9 0x13ca518c743060e 0xf6c4cd4a3387b6 0x114406b8608946b)))))) (q (q (q (q (q (w 0x28e62ef8672946f 0x1bc1194a3b8a42 0x28fe06a8344947b 0x28aa520c88709e9) (w 0x28ec3dc4a43886e 0x291634086a49477 0x2732523c0f70255 0x177c2d64a49828a)) (q (w 0x260623589809497 0x2936304846d0c1d 0x64c3d08a310e3d 0x1edc37c819d0332) (w 0x106c04685530f72 0x106423986270c46 0x1d0421b86070eee 0x28c61ce83db1302))) (q (q (w 0x148c527c9a30e85 0x1142528c7a909f6 0x27b438f4a3f947e 0x3bc07b81d10f6e) (w 0x12342bf86430f3a 0x26741db83b9118a 0x10643088093012e 0x1d0421b86070eee)) (q (w 0x1ebc518839507d2 0x1e942b087630f5a 0x14d43d3839d07b6 0x1bdc3d987a90f62) (w 0x1e1e3c385ee93db 0x1a0a0bbc06502ed 0x28c60c3810101fa 0x27aa342c3570d09)))) (q (q (q (w 0xe643564a538c46 0x27dc20a4a55873e 0x293a4fbc41b0866 0x268a527c4fb0a3e) (w 0x268438f4a578a16 0x6540c78a598f42 0x27dc2a98a570e86 0x27b452987b7149e)) (q (w 0xf6c3d287af072a 0x293e37b87b30f52 0x233c52dc6270ce1 0x1ebc1ca8a4f0f72) (w 0x198427b4a4f8f4a 0x28540a8833d0f72 0x16cc15085c90f3e 0x155413f89890f3a))) (q (q (w 0x181c305871f0f6e 0x11a426c896308e6 0x1e9c3d483db149e 0x1ebc3d283950a6a) (w 0x16ca330c6f70f66 0x15544f449898aaa 0x2856068845093d3 0x1be2527ca510f65)) (q (w 0x63c0c9871f148e 0x154c52b874314a3 0x14d43d38429149e 0x293e37b87b30cc2) (w 0x1b3a52ec1eb05d1 0xbb41b64a5f8d06 0x298e34186c094c3 0x4400a800b1211))))) (q (q (q (q (w 0xc8c18e827114cb 0x182a533c7af06da 0x299c2734a69886e 0x29ae2e4898889cf) (w 0x29b62cd85ef13ce 0xf6c2a687a509ce 0x1984214838f149e 0x1bdc3d989ed0a6a)) (q (w 0x164c0e8858e89cf 0x231432482d7072e 0x29be3ce89310206 0x25c04983991339) (w 0x29c60c3848b091a 0x18ec2dc820d1349 0x28fc4fe860b0aaa 0xc141474a3f8542))) (q (q (w 0x184431d8647055a 0x84421b84410c16 0xcf419f84f904fe 0x28fc3cf815106a2) (w 0x1ebc3db8a6f0592 0x196c3d985f10f5a 0x139c53687a10f4e 0x128c214853507b6)) (q (w 0xe3c4f687a5149e 0x84637b87b30cc2 0x191a147c6210ce1 0x148433944e785fa) (w 0x27b60a281688def 0x66c0ca871f0e86 0x19841088a3a947f 0x16162c282e28423)))) (q (q (q (w 0x224a330c59b0bc9 0x40c0c3489384fe 0x84610887a89477 0x263a527c4d714a5) (w 0x13d427b8a6d888a 0x29ce1cb841294df 0x60a53ac5c90cc5 0x10fc27a4a7781ea)) (q (w 0x29ee50987b294f3 0x1e9c53ec43f1245 0x147c3a184fb0a6a 0x1e943d783950f52) (w 0x1e9a53fc2110f6a 0xc945324a818a6a 0x17ea541c7af063e 0x29065208a8584fe))) (q (q (w 0x19c43a1847b02f1 0x1222543c13d028a 0x404208898f0962 0x13e40c1818501fa) (w 0x1d8c3d68a871513 0x5145444a8b88ae 0xc1c34c4a8d8e86 0x1a663d082ed00ea)) (q (w 0x128c547c0f70915 0x263a549c71f1523 0x16c453d4a958732 0x17dc4fb85c90aaa) (w 0x10fc30987a50cca 0x16c63d382110f6a 0x1e943d78a8b0729 0x2a3a53dc7a7087e))))))) (q (q (q (q (q (q (w 0x299c38f4a8b896a 0x14d43d3843f1516 0x18d254bc2110f6a 0x1154040847d0392) (w 0x5e40bf815502ae 0x24141a880e50f3e 0x2a2c38f865b0b62 0x10fc3d287af072a)) (q (w 0x14d43d385530866 0x1e8410887b514fe 0x1b622d8c7b7152e 0x16c43dc49058d06) (w 0x1edc53f853514f6 0x190a2d8c2110f6a 0x2a424f4c5f713d2 0x8443da87a7087e))) (q (q (w 0x16c426284d90e3e 0x13163d287af072a 0x1c7c2d8c18f1519 0x29ee3b187ad096a) (w 0x16c63b187ad0b61 0x16c4546ca8f0e3d 0x6122d8c43f14f6 0x1ad436f4a7b828a)) (q (w 0x2a4611e8a8f8b9e 0x2a0252fca5f0ab1 0x1ebc1ca84570b62 0x131410887b50f4a) (w 0x4f44d344c58f6e 0x2a2e545871e8b63 0x269a262c4c50f51 0x1be43a18a978286)))) (q (q (q (w 0x62254cc19d032a 0xe64242898f0296 0x1eb44fb8a0f073e 0x10cc37c808d0ec6) (w 0x283e1ce8416890b 0x2a6e01380fd1529 0x27dc24281870912 0x1be404687630f5a)) (q (w 0x10fc2a984570866 0x1ed429a87a70f52 0x131426b8a7f0422 0x12163d287af072a) (w 0x29443dc89010e85 0x14d43d38a3f0f42 0xe542628a7f12b2 0x1ea424287a50f5e))) (q (q (w 0x13163088654890b 0x26ca4acc66705da 0x10fc24284fb0a46 0x13d24fbc2110f6a) (w 0x154a528c1450a16 0x14d43d389f70852 0x289c37c49f7890a 0x2a2e0c78a8a94ff)) (q (w 0x26ce3a1850b1365 0x514544850709e9 0x10fc283ca8b0e86 0x1d8c3d685350f4e) (w 0x27dc10887b50f6e 0x9fc1a249f78f52 0x2a7618989989513 0x5fc0bd80c701d5))))) (q (q (q (q (w 0x175451185ee953f 0x27a43d84a238c26 0x1ecc1ed8741073a 0x152c3d3843f1446) (w 0x128c24287a50a6a 0x1edc10887b50c26 0x19cc2ef848493d3 0x27a43dc84850a42)) (q (w 0x19c24f4c9f70f52 0xfe42df49f789f6 0x2a8627d86729447 0x2a9629f8aa38bbe) (w 0x1b4c2b085770b2d 0x107421b86930c0e 0x27dc29e84f30772 0x2a941ca84570c4e))) (q (q (w 0xf6c323864303f2 0x1eb43d787a50f66 0x1b4e3da87a90f46 0x2872552c3d509e5) (w 0x157c2ff85ad0836 0x287606c803d0f5e 0x28742df8aa11549 0x1b4c01e80d9086e)) (q (w 0x1b4e3da87a90f6e 0x2a9e2d9823b0ba1 0x1ac42aa86dd0b72 0x10e4210841d0c0e) (w 0x251c279853d086e 0x1ee43d187ad07b6 0x288c5094aa98c22 0x1ecc01e8a1d127e)))) (q (q (q (w 0x1e9c36986111552 0x1ed43dc87a90f4a 0x286c53586068da7 0x2a8c1ca8627089a) (w 0x181a50ec7af0f4a 0x16cc1ca85550c4e 0x106c2f785c90bbe 0x2874279853d086e)) (q (w 0x1ebc3d286430b26 0x1ebc5324a1d87b6 0x296e52d839494cb 0x1ebc3d284fb1546) (w 0x2ab62ef866e9557 0x16ca35ec6bd0891 0x28743da4aaf8b92 0x16b41ff893e943b))) (q (q (w 0x16fa558c55f0bfe 0x2a845588aa5954a 0x36421b844d072a 0x1e9450e87b3007a) (w 0x28763da87b70f5e 0x15541ed8aaf0cdd 0x113406c86070f66 0x28743088aad072a)) (q (w 0x1ea43d787a50da6 0x1a0a369c7b50f72 0x16dc27c805d0176 0x102c29e4a1d87b6) (w 0xe8a556c48909e6 0x25c35643a38046 0x104c20c842100b2 0x190c2c9858b072e)))))) (q (q (q (q (q (w 0x2a1c27c84450be6 0x16dc1ca85570f62 0x1ebc2e485df0b66 0xf6c3b187a30f5a) (w 0x1e942f885af0aca 0x2a842f9c5d30f66 0x13f427f84fb0f6e 0x7e42cb4aaf8f56)) (q (w 0x14fa2cbc6470c86 0x2abe3dc87ab155e 0x1ecc1ed85570b65 0x2ab2558c5c90ba6) (w 0x2abc3694aad887e 0xe8a369c7a90f56 0x16cc20a84130aae 0x17242e987b307b6))) (q (q (w 0x14ec34986b91542 0x12ec3d187ad09fe 0x2abe3db84b7095a 0x2ace29385290729) (w 0x149c3a14ab58ce6 0xf6c27b89a3150e 0x177c2e983950f66 0x19ba293c7af0f4a)) (q (w 0x1e841b48699058a 0x9e413d827314ca 0x1a662a084250df2 0x2ad43a145278a4e) (w 0x2a1e3d787a5028a 0x2abc2934ab789ee 0x149e3db89170f52 0x3642af84371549)))) (q (q (q (w 0x11344c48606955f 0x1ecc1ca83db0c4e 0x1e942e4803d0bbe 0x245c3d486990f5e) (w 0x1ee429387b50f6e 0x189c2268a0c9313 0x2ae455183949573 0x262427d85030e86)) (q (w 0x12fc38f85270f6a 0x1ebc3d286d3122e 0x1ee43d487b70f56 0x13260f084c88a4f) (w 0x2722369c47112f9 0x1eaa4bec13d028e 0x16b24c4c4a30a7e 0x29924e4c7af155e))) (q (q (w 0x26242934aa384e6 0x1edc2f986729573 0x177c52d45f38946 0x1ee43da87af0f4a) (w 0x13fc27e85f30ce6 0x1eac2938ab909f6 0xe8a293c7b90f52 0x1a4c20a84130d72)) (q (w 0x198a1d1c4bb0a76 0x174c34c45f38c26 0x199c11e85ce8d73 0x1ee43098a5b8cc6) (w 0x107435886dd0d72 0x128c3d187ad0a82 0x1edc25b84bb122e 0x7c53746b98f66))))) (q (q (q (q (w 0x5140c18a6f830a 0x109437c818b0e86 0x2ae63b187ad0a82 0x162a2e7c6dd0b9d) (w 0x1a0a55dc3a50b3a 0xa4c4984abd812e 0x1e841a2836914ca 0x299c3cf827304f2)) (q (w 0xf6c27b813d02a2 0x150421286f90f6e 0x12fc38f8ab90d72 0x14fc3db84bb096e) (w 0x24c615f83448d73 0x29be0a88a6f1109 0x2ac43d983db0745 0x13fc3d187ad0ba6))) (q (q (w 0x12b428087b909fa 0x140455087b89573 0x2ae635c87b71572 0x1be40c5819114b1) (w 0x2aec2938543084a 0x174c55885650f62 0x1ee42f885390f4a 0x149e3dc86730f6e)) (q (w 0x17242e98a1d0f65 0x4a433987630f46 0x122c244839f0732 0x1eb429387a7087e) (w 0x13f427f84fb0f46 0x14043dc85030e86 0x162a293cab90d72 0xe2450946b9874a)))) (q (q (q (w 0x52c35f8448943b 0x150420e84f70702 0x1e8c3d683db1466 0x2ac62af8aba94b3) (w 0x26344d580c30891 0x1b342ae857b0816 0x10741c086b50d7e 0x1eb4331863f0a82)) (q (w 0x174c3dc85c90f46 0x1ecc01e8ab10f62 0x12ec25684b714b2 0xefc2f744498f6a) (w 0x18a433646bf8786 0x9cc0c58a650a5a 0x1be41c4838b040e 0x106c21289c90bde))) (q (q (w 0x1ed429c85410d32 0x12fc38f8a590f66 0x128c25d84ad096e 0x1edc29389170892) (w 0xd5c0dd46998f72 0x15f41b4836703ea 0x29942ae87a1055a 0x1b34139827b0f62)) (q (w 0x1be455885930b52 0x10944e485ef0d6a 0x1eb42a0841b083a 0x1ecc3da87630f46) (w 0x12ec25684b714b2 0x1edc29389170892 0x2ac401e44498d32 0x157c50e8aae8d33))))))))) (q (q (q (q (q (q (q (q (w 0x112429f49178f4a 0x27262af89fc8893 0xe7c246801f0831 0x13b405f8182943b) (w 0x29640a584f894b3 0x10541d080590d06 0xf6c2db83a30826 0x1d8c2e485d30f66)) (q (w 0x14ec25685010f72 0x1e8c3d684bb0252 0x16fa1d1c4fd09fe 0xe8c3394a598abe) (w 0x1edc28087b909f6 0xad430e43a38892 0x1134303461d8c92 0x155455d8aaa8c93))) (q (q (w 0x1a643d983db0b66 0x19cc28087b90b92 0x1ed428087b909f6 0x192234cc4490a4e) (w 0x187432146498c4e 0x2aae49e86468c3b 0x12409c4aaf8f72 0xc1c38f84d30316)) (q (w 0x9ec17687a100ea 0x104c21286f9155e 0xe04372861d0af2 0x16cc3248395075e) (w 0x177c3d9856107b6 0x1ebc3d285c90ba6 0x13ec3da87a30f5a 0x140c3a184fd09fe)))) (q (q (q (w 0x19cc3d885010f72 0x1ee427d87b70d32 0xe8c29384490a02 0xebc5548a2480eb) (w 0x15542ad86cd0d6a 0x174c3d983db0b66 0x13fc3d187ad0b92 0x1ed428087b909fa)) (q (w 0xe8c03a87a70f62 0x13ec33985270892 0xe0622485010f72 0x17242e985b70f65) (w 0x10844ce80590ce6 0x13ac50e84130832 0x1e9c1c0839d0912 0x13ec3b187ad00ea))) (q (q (w 0x112428087b909fe 0x18a430440758746 0xfbc1f684128703 0x123405f844a8747) (w 0x164c30e44498912 0x156c34a858b0dc6 0x1462293c5550f62 0x181a28cc6b10d8e)) (q (w 0x1b342ac461d886e 0x1ac62e986728d33 0x61203ac0750f51 0x1abc36e46c7881a) (w 0x27241c580d88d5f 0x1b7c52d46dd8f5e 0xf0c2c646df8d6a 0x22c44de46e38b22))))) (q (q (q (q (w 0xfe450946e58c76 0x19ba4dec55f14b2 0xf3445d4a258c02 0x55c1a34a5b878e) (w 0x2a32557c22f1553 0x123a546c4a309be 0xa2c4c7839d0202 0x17dc2fd84f90ab2)) (q (w 0x142428286b50d9a 0x27a41d7815109ea 0x16bc3b187a30f5a 0x1ea421f87b90c26) (w 0x1edc03a87ab0f4e 0x10fc515428b8f6a 0xa2c3d987a91563 0xa2e3cf87b50f4e))) (q (q (w 0xb9255cc35106cd 0x540f686090586 0xe42eb80d101ae 0x2224509845103f6) (w 0x157c36e859d0dc6 0xe2c1c487af0f4a 0x1c7c25189ba8dbb 0x1e8448a8a670aa6)) (q (w 0x26ee1a983510e86 0x27ee25184df13f5 0x1d0c3d0850b02cd 0x26ec2a989151532) (w 0x1edc3b187a30f5a 0x54403a87ab0f4e 0xf744c3899c82cf 0x13ec27b84f507ae)))) (q (q (q (w 0x1ec41ce89fb02ce 0x1d8c3d681510dba 0xebc3cf87a70f72 0x1ebc3d289250f52) (w 0x1eac14582110716 0x10dc4fe416780ea 0x16740a8856109f2 0x59c3d983db0f0e)) (q (w 0x1e7c3d787a5124a 0xa2c108838b0712 0x59e3d480750f56 0x26ca145c4fb1481) (w 0x1d43d587b71516 0x263a48ac7a7087e 0xa2c2a949878202 0x27a42168a8d122a))) (q (q (w 0x1ed430987a9087e 0x59c3d387b90f6e 0x199a145c0750f56 0x142c4c849158c82) (w 0x1c7c0c787431323 0x1eb451f87a11342 0x182a4d9c7630f46 0x1e7421b82a10dca)) (q (w 0x26ee3d388c50912 0x123c279814b130d 0x29d42f7498789ea 0x15542bd85930c7e) (w 0x129c4c3843713fa 0x26cc2a984fb1376 0x1ebc3d8839d13f6 0x1ee43db87630f5a)))))) (q (q (q (q (q (w 0xebc1c581670f4e 0x1ea41458211085a 0x1e1a0b3c0750f56 0x10b40b3859d0dba) (w 0x1eac14582110712 0x90451e416780ea 0x10fc520428b868a 0x1b7611283468c7f)) (q (w 0x261e1c4859d0f0d 0x1d43d5853502cd 0x284c2ce856282cf 0x162a4d9c5d31176) (w 0xe742a987b1079a 0x28cc3a084fb072e 0x26cc3d9856507b6 0x27a41c487a5085a))) (q (q (w 0x14d43d3843f02ce 0x1ed403a87ab0f52 0x1e9c3d4843f0a0e 0x1d8c3d687b50a6a) (w 0x141e03a87ab0f6e 0x274a4ddc2a105c5 0x16fc2c987b1073e 0x174c45d8917131e)) (q (w 0x1ecc21c844107aa 0x5144d184f509ee 0x1eb427d85250e86 0x14d43d383af0ec6) (w 0x274e108842d0f52 0x17241ed85270b65 0x17bc3d98439073a 0xf3452d8a8d13f6)))) (q (q (q (w 0x274c2a984a30782 0x1e9c2f8865b0f6e 0x84421687a90a6a 0x59c03a87ab0a0e) (w 0x4ec06280ec82cf 0x29fc3a140c58272 0x268438f818f0332 0x59c3db8a3f0f42)) (q (w 0x1eac3d485350f4e 0x106c2a0407580ea 0x1a3c34e821a82cf 0x162c01c81ec8437) (w 0xaec15545078b1a 0xda2293c2eb05d2 0x2a8c21a469d85da 0x123a3dbc5ef0406))) (q (q (w 0xe524e9c44301fa 0x1ae24f4c4d1098e 0xf044f346b98b42 0x136c1ca49fb8b16) (w 0x4f40c144db89c6 0x299e21b848a9483 0x21fe23883ff10fd 0x29fe1c585a512d1)) (q (w 0x2992545c5d50bdd 0x176c3394a8d8406 0x2a8e19386569533 0xda453282710f41) (w 0x61a55fc2ed0406 0x19ca055c0ab023a 0x18bc338411d8bc6 0x2b0e2ec86729583))))) (q (q (q (q (w 0x2b161a380d30551 0xf244b44ac78686 0x1a6c10c4ac98716 0x29d43db469b8cfe) (w 0x1ede3088631071e 0x166c4f589690cae 0xbaa53ac7b90f5e 0x18444f54acb853e)) (q (w 0x10fc2bb85590bee 0x1eb41eb86b50d9a 0x164c2bf4acd8f46 0x263c30880250ca2) (w 0x123c2e480bb0cc6 0x1ec42b1839d0b7e 0x26341ea84f5159a 0x10fc55684ab094a))) (q (q (w 0x1ed403a87630f5a 0x1ea43dc85010b5e 0x29fc53a4aad8f56 0x1eac3dc85010f5e) (w 0x128253ac0750f52 0x1954174846d0b0e 0x2b3618d810f0cae 0x1282567c30f0ca9)) (q (w 0xa4c1a24ad1886e 0xd1407a8a4095a7 0x299418782bb0f3a 0x1e7c32a89850986) (w 0x29bc2eb86110d86 0x115c50986df0d26 0x1e8c3d687a5071e 0x16bc03a863d0ec6)))) (q (q (q (w 0x1b7a261c7b50f52 0xda421e82ed098a 0x9ec1ea87a1131a 0x130c1ca85d50b7e) (w 0x1eb43d787a5140a 0x108428085af0f46 0x109437c87b5083a 0x29fc3d4807513e2)) (q (w 0x1ebc5568a750ac6 0x130e3d587b900ea 0x59a262c9df14c9 0x1ac42cd85ef09f6) (w 0x1a4e03a87ab0ba6 0x17dc532855513bd 0xe52361c6110c5e 0x1a4c26146df9586))) (q (q (w 0x1be62d189b88d27 0x169c3cfc2030cad 0x9043178a6494df 0x284c2e083f9127e) (w 0x1e942e98a6f0b7e 0x1d426186930ac6 0x1a4e120827c8987 0x1d0c51f81930b82)) (q (w 0x2a9427d850b0aa6 0x25a42cd85a70ac6 0x12141c785d50852 0x1d426187af14fe) (w 0x1ea43da843f0f72 0xe2c1c78484947f 0x130c51f8a8094eb 0x12144678ac2947f))))))) (q (q (q (q (q (q (w 0x284a556c7af0f4a 0x1b0c2fb85db0aaa 0xe242d086510c22 0x1d426187a5155a) (w 0x1ea43da843f147e 0x1c7c07c879c8d87 0x1954190830f0e3f 0x16ac5324a138c5e)) (q (w 0x2ab62ec85db090a 0x17ec13f82cf05cd 0x74407786110c9a 0x22e41ea85c485cf) (w 0x261427d8a6509e6 0x284c55682e70cda 0xb9e2c9857f087e 0x171618c83290e3d))) (q (q (w 0x149427a897d0e85 0x17145328a9909f6 0x195c30885fb04fe 0xb9c21f8a130ca2) (w 0x1ec42b1839d091e 0x1ed43d4843f0d86 0xb9e51f80750986 0xb9c3d385350985)) (q (w 0x130e49288ba85cf 0xe6c02e85cb0d59 0x15ec2dc85b30742 0x26ac2cd87b10aae) (w 0x1eb4519843d088a 0x1ed403a87630f46 0x1ea428087b307b6 0xe2c3db45c58b26)))) (q (q (q (w 0x1ebc4b486510cae 0x17143d4850100ea 0x1b0e17387ab0f72 0x2a8238fc59b00e9) (w 0x8623a1c5b30b92 0x174340869f02a2 0x1d0c51984f7088a 0x16e42d983a10476)) (q (w 0x1c7c3d885570af6 0xf6c3da87630f46 0x1b0c3d482e70f66 0x178426247b78b26) (w 0x162c20d8a72898b 0x131455048b98bde 0x1d0a4bec6510c5e 0x1ed44be87b10aae))) (q (q (w 0x1ecc1ed87a50aca 0x1d436187a905ce 0x131455b497d8f6e 0x28cc21f87a70d72) (w 0xf6c3d285650f6a 0x25f43d482e70f66 0x1d43db86510c5e 0xce409646b98d86)) (q (w 0x194430885f904fe 0x13dc2dc813d041a 0x25f435c87b10aae 0xf6c3da80750f6e) (w 0x4b63d482e70f66 0x1d43d7859b12d1 0x2a0219cc12d14ea 0x164c4ba46b9873a))))) (q (q (q (q (w 0x1ec42ab86b90af6 0xb9c3d987b50672 0xce60968a7500ea 0x178e2f18ac114c9) (w 0x1ed421f8a8709f1 0x1ea417387b307b6 0x1d42f18a810672 0x1ebc19c88cf090a)) (q (w 0x168c2d0812d0f4a 0x131445c448580ea 0xce424286510c5e 0x15943d987a907b6) (w 0x121603a87a505ce 0x8ec50086af0ba1 0x16cc2dc83b907e2 0x155c35c84130af6))) (q (q (w 0xce432d84850f62 0xb9c3d983db025a 0x1ea403a863d0f5a 0x10f4536412d8f6a) (w 0x4b42518a048477 0x1ac219cc7a905cf 0x1ebc3d288bb10fe 0xce43dc871f025a)) (q (w 0xee620d88ba8673 0x162a242c03712fd 0x15944fd84c5892e 0x4b43d2871f0672) (w 0xb9c3d543398f56 0x286c29f42e78f52 0x1ebc3d289e90bb2 0x192c3d487ab0946)))) (q (q (q (w 0x1d409682e70f72 0x1abe21f89c68bc7 0x155c3dc87430a7d 0x178c3d985c507b6) (w 0x1ec435787a70f56 0x1ed43d484a30672 0xee42a145c5825a 0x128c3d582e70f72)) (q (w 0x1eaa1dcc5c5025a 0x178e25185c5940a 0x1ee43a189890259 0x1ecc1ed855705ce) (w 0x1ea419c87b10772 0x249454542e78f6a 0x10fc2708a928673 0x1d417384cd0f4e))) (q (q (w 0x4b63d487b5025a 0x2b3a173c9e10c11 0x8941a143b98c4a 0x277c28346b98542) (w 0x1d0e0858a5c8d87 0x182a2f1c5e30f51 0x1ee23dbc6250536 0x27dc4c445e38bc6)) (q (w 0x1d409685e30c42 0x198c20d89548bc7 0x1844280853d1173 0x178c03a859b13d6) (w 0xecc20949558f56 0x116406186bd0842 0x28cc2e589699356 0x172448b87b307b6)))))) (q (q (q (q (q (w 0x1eb432886110cc6 0x1d409685f10f46 0x25543d585010bc6 0x187451949178e3e) (w 0x15863d985610c3b 0x15542bd840b0a81 0x10dc27983d50b7e 0x16942b080d9007a)) (q (w 0x140403a812d0f4a 0x1ee448b87b10f56 0x17fc552403d8b26 0x28ca06cc0d9086e) (w 0x3643d983db12d2 0x17242d2839507d2 0xf430886230cc6 0x1e8c3d687af0f4a))) (q (q (w 0x140403a812d0be2 0xf63dc85c50f56 0x4b403a8625157d 0xf4328840b8cae) (w 0x1ad201ec5e300ea 0x13cc25584a507ae 0x181c36684370912 0x15542f885af0aba)) (q (w 0x15c01086ac8abb 0x10e42208421083a 0x28cc3bb89ab0832 0x861ce850107b6) (w 0x198c2e485a501b1 0x843d9855d0c22 0x1ec41ce857b0afe 0x1e8c3d685930e3e)))) (q (q (q (w 0x140403a812d0ec6 0x194403a40218f56 0x102c03a40d98bc6 0xf401080d90bc6) (w 0xd541b240218f72 0x8601087a8807b 0x3662f785d71519 0x1582205c5e10cdd)) (q (w 0x1884328859b0f4a 0x1d4010812d0bc6 0x15862e9866e8abb 0x18842b0855d0f51) (w 0x27dc03a812d0042 0x1d409680210c42 0x157651b86068043 0x1e1a2e2c2a11381))) (q (q (w 0x194432b862501b2 0x1ebc3d289250b4a 0x84426e838914ea 0x36603a8021025a) (w 0x137406c8621118d 0x1d409680210422 0x1d612282308043 0x7c206cc6310ca9)) (q (w 0x187a096c5a70b36 0x8462fb85fd0562 0x1b0a158c5db0cdd 0x28c22f1c6570636) (w 0x199a2ffc1850282 0xe2c29646c38c26 0x1d8e1cb857a8e3f 0x186e35a86e70c35))))) (q (q (q (q (w 0x186a3d2c3f912bd 0x181a15bc2b708c2 0x198a3d6c44d0c46 0xe5215bc669056e) (w 0x19a62e98a5b0da6 0x142369c1031109 0x22c41b647b18056 0xa7614e860a8f67)) (q (w 0x178a3dcc6a30519 0x168432845e38b36 0x25562348452922f 0x25a62d183290cad) (w 0x122a4bec1fb03d9 0x10fc244497f887e 0x278645683449313 0x1b7a4fbc0f712fd))) (q (q (w 0x18bc32a46df919e 0x284e317866e9403 0x2a0c532862f0ca5 0x19b250dc27104ee) (w 0x18a43384a378bb2 0x29762cd858a947f 0x177c336864b0bdd 0x29ce161866e94db)) (q (w 0x13d253ac4730c71 0x8a41a34a81828e 0x2a1e18387d29507 0x2812545c22b0691) (w 0x157c2e34a8d897e 0x2a861ed84f69527 0x1502552c4bf0fa5 0x12fc29f4aad884a)))) (q (q (q (w 0x5240a68682956f 0xf6180803c957f 0xd541b282b50ccd 0x52c0a78680856b) (w 0x148c28f8394959f 0x17461f885d095ab 0x1f2c00a80110ed1 0x11a43034ad78016)) (q (w 0x8ac1a3447388e6 0x2b6e2af847295b3 0x96a56ec46908a1 0xce44b14235846a) (w 0x7742c6433989ae 0x28562348a1495bf 0xf9a570c3db0b71 0x2b8e2e385c107f6))) (q (q (w 0xdb256bc7cb15ad 0xa941a24ae5863a 0x3840aa817895cf 0x5ec063817e95d3) (w 0xa6c3128608818f 0xd1c069834295d7 0x2bbe20285ac95db 0x2bc618e832315ad)) (q (w 0xbdc46f84d50e5d 0x2bd60e8825295e7 0xa9a57bc3f70869 0x2be63078607057e) (w 0xba2493c239124d 0x6bc12d4afb83ce 0x8040f64afd8362 0x93a57fc58b0b22)))))))) (q (q (q (q (q (q (q (w 0xd3c1b34b018426 0x2bce57987c69607 0x1d62e380750b7d 0x19c433784050a59) (w 0x2c1e14385fa960b 0x19ba584c28705a5 0xcc2c84b0b857e 0x74c4274b0d8062)) (q (w 0x2c462cd858c961f 0x17e2589c58703e1 0x18844d84b158aae 0x2c662d285ee962f) (w 0x157258dc5d90cdd 0x181c58d837d13d2 0x19ba58dc4730c42 0x2c6e3108b1b0ae6))) (q (q (w 0xaec2b882b10f2d 0x2c6c32a89850ca2 0x1824303837d01ae 0xfec2e34b1b8c42) (w 0x2640c343fb8b82 0x2c7e0e98252963b 0x1f1a590ca050fed 0x40c2454b0f961e)) (q (w 0x2c960bf81589647 0x194a593c0990829 0x12442ae4b298406 0x1702595c60708e6) (w 0x2cbe1128b2d8bae 0x22dc15d85710f2e 0x2cac32a89850ca2 0x182430380d706fa)))) (q (q (q (w 0x2cc61a8833a9657 0x2184008800b0da9 0x98c12e800a9667 0x44005876c966b) (w 0x18da59bc0150fca 0x19cc59cc66f08ee 0x4400a87709677 0x22c23b8c7fd0016)) (q (w 0xcb259ec609149a 0x2cfe0fe82bb05b6 0x16425a0c6e30755 0xe743fa4b438abe) (w 0x157c2c64b458ffe 0x2d2606a860a968f 0x2ce62ed8b391531 0x18da5a5c46b08a1))) (q (q (w 0x88411a495792ae 0x176c2e04b4d84b6 0x2d4610e8346969f 0x18d25a9c2bb0685) (w 0x140c3b0495792ae 0x6bc1754b558a02 0x2d661c7843496af 0x2d6e3af84bf0e31)) (q (w 0x2d7642384bf0e59 0x10525afc3db0825 0x7941754b6187b6 0x2d96212854296c7) (w 0x2d543a885151091 0x2da6120834696cf 0x2672448c29b1121 0x2b8a5b5c3dd07ae))))) (q (q (q (q (w 0x18445344b6d8456 0xe241c5853294d3 0x24665b389188a67 0x1142573cb4915cd) (w 0x10bc1ca4b498a6a 0x233c296442b8856 0x10be23b8ab307fe 0x2d625b7c2211659)) (q (w 0x1bc1a24b598716 0x4ca5b8c2bf134a 0x261a5b9c1970092 0x2dd61c58383124a) (w 0x10be337842f0ce5 0x16d25bbc49905d1 0xc943294b798426 0xf341e0888896f7))) (q (q (w 0xeac004845096fb 0x2e0659e82e496ff 0xe525c1c2e9054d 0x1a8433f4b858b3a) (w 0x2e1e17b83688d43 0x1c8a5c4c5570b01 0x1c825c5c7ed096a 0x2a025c6c7d3096a)) (q (w 0xc5432b4b8f887e 0x12b425a872e9723 0x1cec25788549727 0x12fc3954b939726) (w 0x35c1554b959056 0x183a5cbc2bf0c06 0x2e5441b4b99886e 0xf6c43b4b939726)))) (q (q (q (w 0x2e6e15f82e2972b 0xba417180cf0555 0x2e7e1d684a0973b 0x19cc03184090101) (w 0xdb25d0c17902fe 0x9c456b4ba3864e 0x2640c44ba584ee 0x2ea6071813a974f)) (q (w 0x2eae09480910d05 0x15925d6c6330729 0x125450a456586fe 0x28561898af0892b) (w 0x1e92578c18d15c9 0x6345d147a586f6 0x1e5e00a8796975f 0x1bba5b1c11316c5))) (q (q (w 0xdf43ba46ef8ade 0x29fe1c68a7e8eeb 0x2ce2579c36115e5 0x243c4fe4b398392) (w 0x1af61ba86bc93fb 0x2b3230dc56d0c35 0xe0c4d94acd898e 0x28400380a29367)) (q (w 0x170403983e68143 0x73c3cb40a38b7e 0x2b9e1528ae68f2f 0x286a4d9c3891365) (w 0x23c20b4a1b84d6 0x2cda5d8c39d084a 0x18ec3044b378fca 0x7942934bb3949a)))))) (q (q (q (q (q (w 0x2ede0fe858e976b 0xeaa5dcc31f06d9 0x89e444855f044e 0x1c5a5ddc5570af9) (w 0x10943794bbd884a 0x2f061fb83e6977f 0xe445e1c5730145 0x29925e3c56f178b)) (q (w 0x21c25e4c3110616 0xbc1744bcb873a 0x2f3e06a860e979b 0xc2634686a70611) (w 0x17042df80730461 0x1a9e23d80ea8d1b 0xb925e8c59b0ca5 0xb8a5e9c653057e))) (q (q (w 0x2e3c3fb4bd5852e 0x5457e4b8f89f6 0x73c59a801117af 0x1b8259ac25d04c6) (w 0x21940058011002a 0x2d065a0859097b3 0x259e1ea83db12cd 0x214c41d897f1055)) (q (w 0x20d4309883897b7 0x2f7e066834497bb 0xb925f0ca3d0689 0xa8459e4be3821e) (w 0x2f9e21f85f697cb 0x2fa62f089570815 0x6ea5f5c2450685 0x7ec4dd4bed86ba)))) (q (q (q (w 0x184c4344bef8b8a 0x2cca5f8c86510c2 0x5437088cb0c26 0x1b865f8800b0022) (w 0x232e134809f1669 0x2c00880150369 0xa4c3cb4bf18ade 0x2fd600a81ae97e7)) (q (w 0x2fde3af850b108d 0x18434dc2390d35 0x23405440618352 0x1a4634886a897f3) (w 0x1f44354c6130fa5 0xd1c038815897f7 0x2e343e14bfd95da 0x50409f8682971b))) (q (q (w 0x2ffe07986828283 0xa844dd803505c9 0x300e25a897e9803 0x301637683a90b1d) (w 0x195a5e6c0311799 0x18e2603c3c9078e 0xb92604c2a10526 0x4441724c0b819a)) (q (w 0x303e0f382e2981b 0xb9417481e117e5 0x304e0f08b409823 0x199a60ac499022d) (w 0x1602534c4f514d2 0x29d432b4c17873a 0xa1c16a4c198ca6 0x2fc4138832a9837))))) (q (q (q (q (w 0x163c16181fd05be 0x127c32b89eb0b16 0x2fc216fc59b0932 0x2fc260ecb530406) (w 0x2dee3298b7b063e 0x307e187831917e1 0x1c72610c32b0ca9 0x2c3998011002a)) (q (w 0x2c3754c238e66 0x309642e80150022 0x309e18b81d905d1 0x2bb2614c08d1151) (w 0x2c0d84c2b843a 0x2fc45d94c2d802a 0x19bc2f48652985f 0x30ce14a82e29863))) (q (q (w 0x22a461ac1430ea1 0x155c4ff4c37830a 0x30e61718ba493ff 0x1b2a61dc59b0a0d) (w 0xb241438c3b162a 0x73c0d78bf11872 0x30941a1876d04e2 0x2c59981b11276)) (q (w 0x1e5c0e780150022 0x15d4310862f17e2 0x9dc1358c310c22 0x1884329476d84e2) (w 0x30e61ed883a9863 0x286a61ac1511869 0x155c5bc4a1b8bd2 0x2de41a18b3696f3)))) (q (q (q (w 0x286c12685070d96 0x23bc36a81b10bd2 0x1e5c00a800b184a 0x17845f881cf0022) (w 0xc7c2b985c90ba6 0x286e3b68325062a 0x2cdc5bcc1d31611 0x1b2c4778b330686)) (q (w 0x2b5c17681b30362 0xc940e78bf1062a 0x2a61ec76d063e 0xc9418f8c3d11a6) (w 0x4261eca1b0eda 0xc9450d8c3d11a6 0x5261ec76d063e 0xc7c50d8c3d11a6))) (q (q (w 0x93461d876d064a 0xc7c1928bf1062a 0x9ac53248d38eda 0x1db4192831f11a6) (w 0x3d4395476d84e2 0x2adc39148d38206 0x2c3c14a1b8fc2 0x20261ec011002a)) (q (w 0x30fe0bf817900c6 0x1f72620c1450e8d 0x1f0a621c72301ee 0x234e469872101ee) (w 0x31160e980f50e69 0x62623cb610f9d 0x213461e4c498022 0x312e1098898987b))))))) (q (q (q (q (q (q (w 0x210c3ef87c51082 0x2cce00a8b32989b 0x1f9c627c08b163d 0x2644554c518dfa) (w 0x4c00b815e98a7 0x315e04c841898ab 0x40c16b4c59873a 0x93c02c892698b7)) (q (w 0xa6c1c0424f84a6 0x2d3e1128b4e98bb 0xd9262fc09904a5 0x4340d84c6185ee) (w 0x2f7c0d741098212 0xb8c172803516e2 0x2c72631c2bf0586 0x29ec41d4c6581de))) (q (q (w 0x9443d54c678ea6 0x31ae048868098d3 0x1f82636c9970ea5 0x31a410683431152) (w 0x20ec3d582bf0132 0x2c1e21f8b068f57 0x142634c1430679 0x1942057c3cb015e)) (q (w 0x21aa637c5750ae2 0x105c20a839d07b6 0x1f3c0e9886a98e3 0x27f2639c2531156) (w 0x31d61bf837d070e 0x259263bc2a10c15 0x22c0c249658392 0x220263dc15118f3)))) (q (q (q (w 0x143435a4c7d8426 0x1a161aa868498ff 0x1436288850d0251 0x31fa1f2c4bb07c9) (w 0x17c45ce4c7f8a22 0x162c1df89e69903 0x321611483429907 0x20a2643c1551191)) (q (w 0x7ec2834c8982a2 0xd9448a853e9917 0x5360a68676922b 0x173a646c4e10ca9) (w 0x3bc0c345cf8d1e 0x99c130877a8d1f 0x324655c87f4991f 0xcf2649c4fb0aa5))) (q (q (w 0x32443ee4c959912 0x325e0a8833c9923 0x32663078a4d08a1 0x29a264dc1fb03e5) (w 0x249264ec1510a02 0x234c0c34c9f949e 0x32461358c909943 0x1952651c19506d9)) (q (w 0x19da652c625063e 0xd4c6344ca781fe 0x32a6036883698d3 0x18a407182c70642) (w 0x1f0c13082670ef6 0xb1e3fa8c911072 0x1fd2648c2ed06c9 0x1f74163874f1606))))) (q (q (q (q (w 0x1f0c630872a858f 0x60c19a82d49957 0x234c3e182f71956 0x1f743fa82c70e56) (w 0x117622e861e858f 0x3ec07f80590ced 0x54444288a90682 0x1f0c65487f48c3f)) (q (w 0x32b621985529957 0x9fc14382c71069 0x19fa163c7c30fba 0x20b440482f50c3e) (w 0xda43fa87c30ef2 0x32541a6834b1052 0xb1e3ee82c70fea 0x23da30fc42b0aa5))) (q (q (w 0x9ac16348f7863a 0x32562818540858f 0x15f42c083b50b31 0x32be16681868b03) (w 0x32c612a82cf0311 0x19fc0a6c1490299 0x32d664489ae9967 0x1e9a653c0fb194d)) (q (w 0x1f741638cb5996a 0x32de4698c1a858f 0xcea29ec4bb0a79 0x27ec4f5433b8426) (w 0x17e422e85fc9973 0x2c6e2af8b1a88bb 0x32ee26d8b870e55 0xa9a635c09518d5)))) (q (q (q (w 0x26412a4cbd81ae 0x33062af8b40997f 0x32760a8815d1939 0x330e12082490b85) (w 0x331613c82730ef5 0x2322663c5570bf9 0xdc1d54cc9820e 0x106c51086729997)) (q (w 0xe0614b83809443 0x7442bf4ccd8abe 0x33460478704999f 0x5ea669c0e302f1) (w 0x174c5014cd58316 0x1684271865699af 0x5444d744e38636 0x336e2d4839499b3))) (q (q (w 0x32244d3826d0e09 0xf6c4a54c898fba 0x1f746448cb49297 0x2e760ec8b9c9913) (w 0x270265ac0ef0311 0x337618a859b04d6 0x1d12590cb21100d 0x10fc33c4cdf85f2)) (q (w 0x2916522829099c3 0x338e43e8501108d 0xd12672c02b026d 0x26451d4ce79482) (w 0x33ae1148aa899d3 0x54005801116ad 0x5f25abcbf3039e 0x33b609e83470486)))))) (q (q (q (q (q (w 0x2a2416a4cef830a 0x19f434581529513 0x19f609e89ae82a7 0x612345c245068d) (w 0x17ea678c6830126 0x3bc0c14cf3887e 0x1a1e002868699eb 0x33de1b88375091d)) (q (w 0x29160d580c11489 0x2c740104cf9812e 0x33f617a836899f7 0x170a1afc69106bd) (w 0x26bc01045dd8bba 0x33fe4f986548d23 0x82680c2ef0cfd 0x25c0a94d0396a2))) (q (q (w 0x24642a04d058126 0xe64255848c9a0f 0x177611285dc9a13 0x342e1a280ef1481) (w 0x163a686caad0e2d 0x2640104d0f8b46 0x40c17c82d49a23 0x34560b583449a27)) (q (w 0x27c268bc12b0e11 0xf342724d19884a 0x346e2808666879b 0x8468ec8d31639) (w 0x348604c82509a3f 0x2a1e4978a870e41 0x24be497895b0e49 0x2c724adc47f11a5)))) (q (q (q (w 0x7644e84d2381ee 0x73c0088c2c9a4b 0x18bc1908654985b 0x34a6310855c9a4f) (w 0x2fc2241c48309e9 0x440ac4d2b930a 0x28e41ca4d2d802a 0xfac04a8baa9a5f)) (q (w 0x13dc53d844508b2 0x150429f83b709ea 0x1a2204ac1450a06 0x1e5a5d5c1050cf6) (w 0x1c42698c27304f2 0x1e3404a4d338ba6 0x21cc3ad885b1036 0xc5c1868b569a6b))) (q (q (w 0x14fc24181829a6f 0x34e6631866e8907 0x122a69bcd3705c9 0x34ee29f818309da) (w 0x2b160e482451589 0x2cca5f0cbe10685 0x30b42e04b3390c2 0xbe437d4d3d97e2)) (q (w 0xbe41b24d3f8e2a 0x191c4a3853e9a83 0x350e0d782e2928f 0x2cea6a2c00b0022) (w 0xd143cb82a10d16 0x14b446b4d4791aa 0x351a6a4c3910726 0x27c43fb4d478386))))) (q (q (q (q (w 0x19f40104d4b900e 0x1c5c28087069a9b 0x354623d890a9a9f 0x26d26a9c09914f5) (w 0x29ec3a44d558946 0x31b663687f89aaf 0x35663cb8c2d0691 0x9426adc13d1261)) (q (w 0x346437f4d5d841a 0x358661683429abf 0x32bc1294d638f2e 0x34b46ac4caf86d2) (w 0x356603687149a5b 0x3596423806d0f89 0x826b3cd5d068d 0x8e41af4d69913e))) (q (q (w 0x8404c8d688473 0x35a655686fe86bf 0x8e26b5c83d0a31 0xd9c12883050602) (w 0x140c4d1423986d2 0x144c28781289adb 0x2034519881a9adf 0x29ec3a2481b86ea)) (q (w 0x39467281f09ae3 0xba410084d5159a 0x339618d88bf021e 0x2e026b9caf505d1) (w 0x34da6bac2a10abe 0x50c0c24d7797e6 0x27326bdc0991af3 0x3bc6b94d7d8286)))) (q (w 0x360604c8d7f830e 0x35fa6c1c20704f9 0xcdc1284d8585da 0x15a43214337830a) (w 0xc6c6b94d878ada 0x362665787bb021e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,1425454),(30,68727597441077),(37,7822338328240803946633),(48,247610677466957843638193053736),(53,129207784038539),(54,8120705079),(58,8670987639222433071242),(61,1139547611231781084),(74,284756435760206043108948066333),(80,11678122127),(81,129758144512204),(85,400864348978946062),(87,941344690694856838),(98,534854176828936409132123234440),(99,990879889489027212),(108,1121515068766748853),(115,8744797146709144993927),(132,7932973744041330139274),(142,139102986543277),(146,10402586649),(148,15052993570294320398402),(149,180241),(150,1121524411998199942),(160,15089733908563463725062),(166,14351864159359312551942),(169,1825580289944514897476308764278790),(173,12483526811),(174,98410317701146),(179,14026547292),(180,5838684185),(187,66497229585940075653529739),(210,80273610948643),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(235,56630755123222),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981128999046),(264,112434676557185976996888658),(268,10994520702001000833034),(269,2150183021712667094620374800023562),(275,8966176093294126874824),(280,837765199746654346),(281,1053937981860438154),(282,8633913992245169733770),(284,2515318402567858022925915549564942),(285,284756435538809090376894529542),(287,1094498968359362743),(295,16616688737389691984191060295848968198),(322,16616688732438838669006218255830958086),(325,1053945129088696491),(326,11289668611578937106450),(327,139104933011676),(328,11289920815357093109778),(334,1099011913835520147),(339,837769598330101906),(340,1089971177462849682),(341,1089973376486105234),(344,139104597401773),(346,68725651284021),(347,20771621605574722358532351492748804162),(355,117660227911766),(367,1121523315237912727),(371,75264598406563314047271062),(388,2028399433919380983149711151349784),(407,9150454355355659141272),(411,33539064455182),(412,75264303285685782591512770),(413,481918149437308975),(431,1532078),(433,68723839295544),(448,1139544311555612853),(465,6241755206),(469,117661167575174),(470,126457260597382),(476,1121529912375042229),(486,8597191663976556691608),(497,12175328519691929477130),(498,8120967241),(499,13691871370),(506,828762948898046099),(509,129207784546474),(517,16980541613),(533,8412728724089973784721),(535,9335115476167445512386),(547,12470404365078758055954),(548,102158438020457321854566470),(549,12470512453668838203410),(552,117661972979858),(553,133055135768722),(554,133055269986450),(558,112434676557185976996626482),(569,133605831155925),(577,436899747497435162),(578,119311374540951),(586,14564352151),(609,76473229105300411766177986),(610,1044962122311344343),(612,1040432130579177622),(621,9187505488733100589209),(625,1121523314298642585),(627,544999332492271641),(643,8560329705972183711912),(646,123315045737123898500644930),(651,2028478672963555933725056765018140),(652,2515266406971510306941989988876316),(659,8929061901822569136274),(663,138553499295900),(664,133603213631642),(665,138553297805468),(670,544988887400448073),(684,194620672491619),(685,194621209362531),(686,1099011914909532372),(688,16980541675),(689,16242229475),(690,16242262243),(704,13282196221657587449894),(706,8597223194669492920498),(715,13282200732404309229640),(716,1621361843598065704),(726,9150648036531136757960),(728,1269777),(733,100616656593031),(738,73450729886136926427529384),(743,269902968788123804504984715298),(744,1639378441399312428),(750,1058458625931436205),(753,9187519004480590168217),(754,9298212983021070164176),(761,563016481593196636),(767,15089828501748160110606),(778,544998782736703544),(781,297140974714950986839901093940),(782,9003105606931707560027),(783,564568668109027014758045581457),(794,1135043461982863540),(795,1117027414004367540),(796,1135041812513849524),(797,1135043461982617780),(799,6899604764352240640087),(804,1139544311555875029),(816,76171514168239667063529680),(820,9335110972568355045570),(827,14351864145614343323654),(828,563016481592983602),(829,14499438098204019736582),(830,1269807),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617277192009961460531234),(835,10219793473103403761670),(837,130304678666394),(838,8707921672960638042284),(839,1237006),(840,1425434),(841,864786797443743888),(842,3187043),(843,102816082608267),(844,222108463186019),(845,2028392006581302911773276692037642),(846,1515585),(848,11326751249810657181730),(851,1103480874954039442),(852,9150404784419448447030),(853,80273610948675),(854,2028448957264014187361744988487686),(855,517970588104065111),(856,16980467932),(857,3285353),(858,14942313105852063088706),(859,1171478),(860,1094503914618151085),(862,282280555275775397087943393298),(863,15839338695),(865,563016481593065532),(867,5436432410),(868,80273610948709),(869,1035908187906162790),(873,50033618018359),(874,1089951383434608754),(875,702641815480746012),(878,129205167038618),(879,76473229087284363116740802),(880,76171477310752275358351477),(881,127008761258150),(882,623996742240588306150480822446),(885,1053922586415644778),(886,15705358563),(887,1090000867430719627),(891,139104060448973),(892,1121523315305275561),(910,684627416971264024),(911,1008927826257715356),(928,409875400350056518),(929,1040432681274515591),(945,109408387129442),(946,136905037242576),(948,819735405792378934),(950,16980582593),(952,864790096045736000),(954,8523350641186648252554),(955,481941791085092944),(957,963869287847886934),(959,80273610948698),(961,1008886590141939808),(963,1135035764528775372),(965,623996741834759945326641643720),(967,837771247530205330),(969,1035923583082487945),(971,1026919683100868776),(973,1135006073687965820),(975,136904768684201),(978,1026942225639629000),(981,1103505066156212320),(982,1121529913046393045),(984,900812295659192457),(985,9298276040561604960416),(987,1121529911972421813),(988,14757656497436332810258),(1035,50033618018329),(1037,15704227907),(1087,1026942225639678146),(1088,3154460689),(1089,9150621011629736509529),(1090,6107389974),(1091,12550815771),(1092,1094503917638443206),(1093,8412692696941886718105),(1094,824256599686439062),(1095,100617260703894),(1096,1094503914618134703),(1097,100615380738099),(1098,1026940026280878283),(1099,1058448728514674830),(1100,56628540203050),(1101,12550619179),(1102,102807491534862),(1103,12549742606),(1104,828762948495417479),(1105,133603213631658),(1106,702611024255606840),(1107,15839617219),(1108,6107389966),(1109,58827831894030),(1110,8965991420966902775942),(1111,544971292731129894),(1112,1135043461982617785),(1113,12550815758),(1114,3691192334),(1115,837771247731761298),(1116,1044903840812073041),(1117,139103993397456),(1118,1044962122311065775),(1119,1121523864993988761),(1120,1121523865665077401),(1121,1139547611231568050),(1122,48384350666807),(1123,136905573990601),(1124,963850593868234838),(1125,8412584591307429724294),(1126,562985691509047322),(1127,9335079445721964413122),(1128,16980345005),(1129,117659959230487),(1130,2072805),(1131,16980418780),(1132,9150548936445525671993),(1133,1040432131183337622),(1134,1121530462063755417),(1135,9150593972441799458873),(1136,14315123807345938333762),(1137,9334921798841869369497),(1138,58639802166859630468505734),(1139,1139547611231617208),(1140,12550815917),(1141,12550815883),(1142,1062978718233223343),(1143,1139547611231699122),(1144,1094504467595583658),(1145,1139547611231748312),(1146,1121524414682021974),(1147,123708011618457),(1148,123708011634841),(1149,1040432130981970062),(1150,1089997560506671187),(1151,1134992872366907451),(1152,8389140509),(1153,1089976668779077696),(1154,13318846477486608433158),(1155,15503745190),(1156,783706608773414958),(1157,116560246309013),(1158,123155772080155),(1159,16309330130),(1160,16711983288),(1161,842274297670213779),(1162,4612231007314788229180),(1163,1121530463137759433),(1164,138553498763357),(1165,1116994424628682904),(1166,864792844959056016),(1167,30790016974873),(1168,102816753819802),(1169,50583642456093),(1170,1026944424327389378),(1171,16616688737389691836617105506075492358),(1172,2170465435547780508135207559380998),(1173,544999333096259609),(1174,9150639008432972570679),(1175,1116998270905163831),(1176,134702725243034),(1177,463901001343385614),(1178,1116976276511858743),(1179,544999333096251417),(1180,129207784136843),(1181,139103993348266),(1182,16980344949),(1183,139104597401820),(1184,1116999922856960055),(1185,1117027414004408500),(1186,139102986346675),(1187,1139477232688496696),(1188,517946946456313882),(1189,486447589735489583),(1190,16980476021),(1191,16980344941),(1192,129757875929289),(1193,463901551636135983),(1194,133055471313042),(1195,1117027414004564148),(1196,9187451394952519974969),(1197,100065759387671),(1198,7084252354570109820987),(1199,8412710712439907877058),(1200,70125667395848190443806784),(1201,9187505493132019597506),(1202,1116998273120706712),(1203,8707727987383959380032),(1204,1121523315305160857),(1205,544999332425170969),(1206,8634112159971199967296),(1207,136903694680233),(1208,69519986937908557633470598),(1209,8486326530506415587462),(1210,9298280542513307254996),(1211,1094477526070509718),(1212,1094477526070542490),(1213,106115154387104),(1214,100067236438150),(1215,517963990832963606),(1216,133605831188693),(1217,1121530462063894697),(1218,136905573990569),(1219,1135035764461666505),(1220,517963990832963654),(1221,563016481593032760),(1222,563003285842837578),(1223,247615514018863101733507317766),(1224,2535600812172468987102537921609757),(1225,127007620407462),(1226,1099011915513651410),(1227,68723839270941),(1228,106115221397657),(1229,50583642390587),(1230,2028466291749516060052333485178886),(1231,8412728726838417309849),(1232,8120705049),(1233,58830046847005),(1234,134702725243050),(1235,213009),(1236,3959660566),(1237,563003285842771994),(1238,96218677321870),(1239,385050),(1240,1099011914909311159),(1241,1139543762403983561),(1242,68725987016733),(1243,109413756493959),(1244,1121523865061089449),(1245,1094477526137757862),(1246,8966180598543021744322),(1247,563013732344275035),(1248,8486331036855090659496),(1249,50031738896426),(1250,98410049232918),(1251,56630755123282),(1252,623996742166823858302160109778),(1253,6107144214),(1254,5838921754),(1255,127008761110697),(1256,100616656699542),(1257,63227757641747),(1258,66524144877593),(1259,14831853656),(1260,58829979664410),(1261,950360688727310483),(1262,8523413676186859257991),(1263,1121523315976634537),(1264,8965991420965225054342),(1265,1121529913046130869),(1266,47832514355250),(1267,8560329705974331408578),(1268,9187505488733838868674),(1269,136905574113496),(1270,50033617772569),(1271,972895731106103367),(1272,68725987041360),(1273,14563418204),(1274,14832836705),(1275,517963990832963609),(1276,1121529911972389045),(1277,8560329705974532849858),(1278,9298276039463033012434),(1279,517972787999858775),(1280,1139547609419415733),(1281,139104933011692),(1282,68725987041368),(1283,123709622329528),(1284,5369315345),(1285,6510166033),(1286,73752592536779443454320793),(1287,56630687957006),(1288,114907354505307),(1289,139104932954293),(1290,869296444452053046),(1291,1139544312227045589),(1292,9187519004480456163522),(1293,8264979098123574673466),(1294,48384350699527),(1295,14026547288),(1296,139104060317793),(1297,1062978719844114637),(1298,1139544312227061939),(1299,6107144209),(1300,101167352135815),(1301,58829979664443),(1302,1121530462130938039),(1303,35738087784477),(1304,15089828501748159987722),(1305,58830046847058),(1306,58830046847035),(1307,1139544861915709645),(1308,16980345037),(1309,5838921742),(1310,1053937981860438171),(1311,139104530170037),(1312,1269782),(1313,116005658124347),(1314,282270278373146871828672757766),(1315,5838675985),(1316,50033617985565),(1317,76473708711639127818870984),(1318,133605831123122),(1319,1121529913382019285),(1320,68725584314397),(1321,1121529913381945557),(1322,2028456387322249135360833805762570),(1323,68726658129949),(1324,1094504467595583690),(1325,139103993274569),(1326,136904701657286),(1327,262474119589653374185372729350),(1328,12953321529),(1329,12507189738243388162054),(1330,810743601982406702),(1331,116004383023126),(1332,73448811145479500027363354),(1333,130307362480202),(1334,9335174018565091754189),(1335,16711876777),(1336,30226503194151745571012630),(1337,139104060121269),(1338,1135041812513890484),(1339,3691200537),(1340,517964540790104090),(1341,6107144206),(1342,517964540790104093),(1343,1135044011537137865),(1344,414381199000559645),(1345,102816082509963),(1346,98414076256338),(1347,1116992773347090489),(1348,842257796472168470),(1349,1058448728716075162),(1350,563016480385097753),(1351,269902968788159846498022473772),(1352,269902968788159846498022473789),(1353,1094503917571096746),(1354,2028466291749552949036331521163270),(1355,3959660561),(1356,139103993299117),(1357,247615514129584100224161562647),(1358,106115154288793),(1359,66498742309027761852973196),(1360,58830046847002),(1361,1121523865061171353),(1362,9150404769024406110233),(1363,110016824859400576166346795),(1364,102815746990219),(1365,1139531660124684344),(1366,6510313489),(1367,129205166907531),(1368,517972787127312443),(1369,9335079443521531822237),(1370,9335115476166841483421),(1371,66526963793945),(1372,8389140539),(1373,127008761372873),(1374,15089733908562725429258),(1375,15089733922307694616582),(1376,139104932823221),(1377,139103993299149),(1378,8929291587603662266541),(1379,1089973926376145066),(1380,76171514204266814009647305),(1381,842273746773524627),(1382,9187518998433074962585),(1383,14942272563556993163270),(1384,972895730300797011),(1385,102816619602074),(1386,8412728729037172129949),(1387,819754099772031030),(1388,129205167055002),(1389,1094503917571219669),(1390,119311374639250),(1391,1044962122311000233),(1392,58830449500202),(1393,129207784259722),(1394,106115020095641),(1395,134156727574675),(1396,8117409665079062012051),(1397,1121529913046163637),(1398,12550750355),(1399,74961887345323140261191880),(1400,106115020071065),(1401,67707852753721205614714937),(1402,11207565326),(1403,1008921229120831632),(1404,8966135548799832473746),(1405,1040432681274695830),(1406,7158124910807975280774),(1407,8523413684433464967302),(1408,58827831894054),(1409,4362559517),(1410,1139544861177446556),(1411,4280162589091381600311),(1412,517946396499173414),(1413,139104060088499),(1414,127008760782983),(1415,8486511180284925698087),(1416,136904701657254),(1417,8597079050343285055622),(1418,522480785875066930),(1419,9335174031210079281335),(1420,136905037054153),(1421,1139547611231772903),(1422,385046),(1423,56628540203022),(1424,1135012665723912256),(1425,48384350765111),(1426,66496823735047507567280266),(1427,5369315375),(1428,136905574121641),(1429,9187577560622870315190),(1430,129207784284330),(1431,129207784399021),(1432,562985691509047338),(1433,1089970077414260850),(1434,1026926829993582734),(1435,837768498281513018),(1436,1139547061408850093),(1437,1139547061408858292),(1438,9298276039463032791218),(1439,1116998273120755879),(1440,1040455773099180166),(1441,1094503917571063974),(1442,1035945574924869696),(1443,1094503917638443174),(1444,123709286932626),(1445,121510397894802),(1446,6862977020473640075402),(1447,1139539913509134509),(1448,102816082665626),(1449,102816753819818),(1450,1134992874514653275),(1451,68915671624575129729958038),(1452,123159598211216),(1453,9150287705671201398812),(1454,1116976276981891161),(1455,58829979648070),(1456,58829979648014),(1457,968374537145409671),(1458,6510280721),(1459,138548934877277),(1460,12550774938),(1461,247615514129579596624601300998),(1462,1058470169796796554),(1463,129207784300717),(1464,134702725243019),(1465,65289410719586457463455889),(1466,9298212982471314383049),(1467,977399328988913830),(1468,4243215040154167599151),(1469,9187577554575019221164),(1470,1094503917571219657),(1471,963886882651439303),(1472,76171477315281164491440278),(1473,56221839824645732097507474),(1474,8597223195221127954626),(1475,4362526745),(1476,517972787932479526),(1477,9150422813659485626426),(1478,9150548930945954291766),(1479,66800235601394356569202717),(1480,1121523865061171383),(1481,1117015867252736089),(1482,1135035757280059467),(1483,134704335896755),(1484,133605830836307),(1485,1103483076057931942),(1486,73146875104243433854066857),(1487,69521204589670402100478086),(1488,76472675432724834878128272),(1489,136902150979737),(1490,106115087368246),(1491,3154329622),(1492,65288783476248604570755208),(1493,1744450650320982378149293051691014),(1494,76473598022154291630325941),(1495,136902150955161),(1496,463924093771964433),(1497,9298276039463032750258),(1498,73146875099735434166681735),(1499,1044962120432033961),(1500,136902151151776),(1501,517972787999858726),(1502,1134986279256858705),(1503,702640713217220636),(1504,14027415690),(1505,129207986045132),(1506,15772459234),(1507,1925349),(1508,7121276478999942758446),(1509,1135033558256771143),(1510,101167351849095),(1511,1094498966211616915),(1512,136905574113464),(1513,9187523484988258820246),(1514,1094475876803190950),(1515,4624869764775942602002249773301894),(1516,1116991675178483832),(1517,8929233055646141317142),(1518,9298249001915302977622),(1519,102816283811987),(1520,1053945129088696492),(1521,968375087236792473),(1522,76171477315281164759933111),(1523,522480785270988887),(1524,1139547061408399533),(1525,130304678707373),(1526,1000293334364073782189368819741),(1527,8966153550553824026798),(1528,124806650757288),(1529,8412557571359201657000),(1530,564559297457987292910505246854),(1531,1116978477884440669),(1532,5368848396),(1533,9150675031733708955702),(1534,111612980969628),(1535,123615100178949695544115210),(1536,1094477526137757831),(1537,4464630029828476837910),(1538,8634121186418619629703),(1539,136903225057464),(1540,9298262511619103187123),(1541,828762948696760467),(1542,968375087236792467),(1543,1040432681274720431),(1544,69823878640316744065187990),(1545,8523413693229625057414),(1546,977364692157743238),(1547,56631426211878),(1548,9298280542513306992820),(1549,517946396499173398),(1550,1022419932166848682),(1551,1121521114201645228),(1552,616567892008974100318041473176),(1553,810742502202212376),(1554,1053941280395296874),(1555,824254950418882710),(1556,6107389969),(1557,102816082665619),(1558,1026919682631098536),(1559,76171477315255875388407976),(1560,1139547611231748280),(1561,828762948898177171),(1562,10469466139),(1563,10469466126),(1564,123152483745867),(1565,9187519004478308466856),(1566,1008905284121591904),(1567,66498447125093785481150608),(1568,837755298705260571),(1569,963872585039691799),(1570,8486186851289478258711),(1571,8633895931661399801870),(1572,564555065922452710034360025104),(1573,481941788937347119),(1574,8634112156677161304111),(1575,56628540203025),(1576,8486340022605814620207),(1577,7181131823),(1578,13087752347),(1579,4966629423),(1580,56630687907887),(1581,47832514355238),(1582,1139544311555645621),(1583,385062),(1584,35738154885145),(1585,1103488573884522677),(1586,1237039),(1587,123155772080142),(1588,68723436568605),(1589,14942159963120948363279),(1590,8265006121920630620216),(1591,16711983320),(1592,8634112104443983560718),(1593,8634112154469883305998),(1594,138555110088899),(1595,1099011913835569335),(1596,3154329617),(1597,50031738871825),(1598,58827831894033),(1599,122408351372412926619615298),(1600,6863017558368784269427),(1601,8560329705974331482306),(1602,102816284008587),(1603,64684431138816591129526358),(1604,14362820694),(1605,8560329705972183711911),(1606,1121530462734844057),(1607,117659825201238),(1608,12415672380),(1609,1013428677374115933),(1610,53332421509149),(1611,50031806079026),(1612,1094498968627724434),(1613,126456052375686),(1614,8965680623108684742715),(1615,75264598429087362316902594),(1616,117659959230478),(1617,123708011643037),(1618,1121529912375124149),(1619,14351864157160289263626),(1620,1117010361103949879),(1621,1117010368218447958),(1622,1013430876934242449),(1623,35737819275278),(1624,2029371557530388611086),(1625,2028404386283927211470834052063238),(1626,10133651470),(1627,64684246648835860362362935),(1628,75264635327080758697967810),(1629,5050884557559301908366382370136119),(1630,950361788171845811),(1631,3154460710),(1632,8966176092743229816966),(1633,15772237997),(1634,117659824955478),(1635,517972787932577842),(1636,64684283546847403920375894),(1637,117661167575191),(1638,9335147005214604058805),(1639,91816201084998),(1640,963849490866233359),(1641,8117382631936224346265),(1642,8117274542246364061836),(1643,139104933011691),(1644,6107389999),(1645,8597209675625615868073),(1646,9187527993535688491176),(1647,6715317470896962609180),(1648,4612231017210325950514),(1649,1135043453593067613),(1650,75263565330329698854740121),(1651,12550815766),(1652,5838921775),(1653,102816082534539),(1654,8117409660680814100507),(1655,8117409660680814100494),(1656,15089733908563262324742),(1657,522480784801194034),(1658,1237018),(1659,5839020054),(1660,282270278373146871828672798730),(1661,1425430),(1662,4362526761),(1663,1121530459982667868),(1664,960671696029278924051612762146),(1665,102815948292142),(1666,222849156487367541195838472207),(1667,1135030261869453392),(1668,53332153016342),(1669,12550815895),(1670,1134986279256858716),(1671,1121523314097201318),(1672,1425423),(1673,544983388030165042),(1674,995398333932773533),(1675,123154966773782),(1676,68725987041297),(1677,563013731606028348),(1678,117659959230511),(1679,117659959410840),(1680,385066),(1681,5838856217),(1682,100617059377302),(1683,1139547609419391129),(1684,9335174031210079502548),(1685,9187577551825501847724),(1686,8412557569709464420508),(1687,9335079442972581363906),(1688,125356406628497),(1689,1139541007517171728),(1690,73148645865531383636254767),(1691,68915671624574030218207382),(1692,9335115457474271305909),(1693,436899197540294678),(1694,8707921674059747000488),(1695,9150404794861318774800),(1696,66524816048183),(1697,58639691477385238230941830),(1698,4624869765985163605556354891448466),(1699,76473708517959602951004314),(1700,139103590678684),(1701,1135012665723846720),(1702,1425563),(1703,1134986277444886544),(1704,134702188167317),(1705,6107291677),(1706,119305401016349),(1707,864776896469532686),(1708,1116971876787609616),(1709,134702725242907),(1710,11476000782),(1711,7084198311376796213312),(1712,8412557569709867106472),(1713,1026923531458674856),(1714,136351656394817),(1715,102814672347150),(1716,864770299802648640),(1717,307037240588872625725987373084),(1718,58830382391325),(1719,123314123386407213708361757),(1720,819740900195745806),(1721,828762946816827406),(1722,623996742166823858299408408726),(1723,68915671624570731414888598),(1724,3959660558),(1725,3959808029),(1726,47832715681821),(1727,101167351062542),(1728,12349530159),(1729,1049444277971943568),(1730,100609139531790),(1731,8121000024),(1732,616559126189801545118865809422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084366,get4 s2084366 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084366 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36243f689f10471 0x1f8c3ef86fd084a 0x6840b080990ed6 0x362e55c88488473) (w 0x32be6578cd90f89 0x32ba6c6ccd90e0d 0xe45894caf8132 0xba45cb82010942)) (q (w 0xc6c5f188bf0caa 0x8426a8caf021e 0x363e25b8d6a995f 0x36460e882ed05d1) (w 0x15042a183f31b1d 0x203421280a907ca 0x33644238d8b0cb6 0x94c6c8836887e7))) (q (q (w 0x32bc1f98d8c9b17 0xd7c01080990472 0x8e629b81a102c2 0x1f841f9ccd91075) (w 0xd7c0108239195f 0x1f7c6a987468473 0x363e04c8c369b1b 0xd7c6c6c0211b1a)) (q (w 0x1fda11cc2390316 0x1f5c6c9c0991152 0x8e61af80210472 0x1f126cac59b0cad) (w 0x1ab26cbc8290206 0xfc45484d998296 0x30b21f8c6630cce 0x1e5a548c34317d6)))) (q (q (q (w 0x2a4646a8a91158a 0x2b161bf83790b15 0x34f46cdc225158d 0x1952548cb1b1522) (w 0xa6c5f049319262 0x15041f584f69637 0x6d464c4d9d89fe 0xd1a6cfc2a11802)) (q (w 0x2fcc4e04da18446 0x321e0ab8c869b47 0x5626d2c07d02f5 0x17026d3c0070012) (w 0x242a345c68b044a 0x36a609c813108ea 0x36ae1a3824302e9 0x22b26d6c1190269))) (q (q (w 0x31226d7c345155e 0x61a624c00b002a 0xafc3cb4db1994e 0xba40158da89b67) (w 0x1b2a6d4c10b1452 0x545f880111876 0x5443dd4c3b8016 0xe542d286569b6b)) (q (w 0x14409d4db789b6 0x360e6c185ee9b73 0x35126ddc5290239 0x6cc6a14d458f2e) (w 0x36f60ff82e89a87 0xda26dfcdb30ce1 0x370604c8d859b0a 0x304244fc099113d))))) (q (q (q (q (w 0x4126e1cd77062e 0xa8469b41058d12 0xcde04c83368d13 0x34de1b387df0042) (w 0x8040158b130941 0x19541748139172e 0xae18d88bf17c6 0x34dc04c8cd91b11)) (q (w 0x2c4e010853706be 0xd7c58983370fd9 0xaa589c3670042 0x2f8a015c10f09aa) (w 0xd925cbc30d052e 0x1f7c3e282f9066e 0x336403687ba866f 0x846e08021066e))) (q (q (w 0x6c219bc35f1626 0x2c4e1a188eb1452 0xa4c69bc30d1381 0x1eac4ab4d89838a) (w 0xb940838c988f57 0x371609e818892af 0x82609c55f1825 0x30245f14dc79b82)) (q (w 0x135418d8ce50caa 0xba46d4812c9813 0x43c18d88bf1812 0x33961f385c29813) (w 0x36a610481fd0b19 0x2cea6e4c0470261 0x1ae43444b0b9616 0x14f6210853c8d13)))) (q (q (q (w 0x8ee27b823b09e9 0x19526e5c32912dd 0x373e1908dcd8c4a 0x1b5a66fccdf0ebd) (w 0x1b5e008800b002a 0x2b826e8c39d0fcd 0x7fc3c94dd38426 0x21dc280884283ff)) (q (w 0x182406b88b68f27 0x32f43044dd58c0e 0x16ec6094cbd8c0e 0x4c1bd80748b77) (w 0xfe43394c1386fe 0x10ba6ebc0a30b7e 0x1eac3374dd9980e 0x172451283428f57))) (q (q (w 0x15942dc85b3041a 0x36f409c4a258aaa 0x2bda6edc3171b7b 0x7441398cc31326) (w 0xbb41948b091876 0x174c3b285771bb2 0x2bde04c8b1e9327 0x1ffa61dc7ff0f42)) (q (w 0x1ef26ecc7bd15ee 0x1bfa61dc3371876 0x10546eec42504e6 0xf6c6938dcb0ee2) (w 0x1fe429b87f709aa 0x2bd42c84ddf8132 0x17446d886da9bc3 0x16e42d9820f042a)))))) (q (q (q (q (q (w 0x10641cb8de10aaa 0x1fc43b783db082a 0x196c3d088010f7a 0x17461cb8de0841f) (w 0x26461d820f0fed 0x178a107c3370f42 0x178e61d853709aa 0x1e842e8c5d10831)) (q (w 0x36c41ed87f69b63 0xcdc3d080991876 0x378e2e487649bc3 0x377414d859f0ee1) (w 0x172410683490bde 0x16e420d813d0fae 0x10544d5899b0b66 0x2643fc83db0a02))) (q (q (w 0x37842b287f70aaa 0x200461d820f100e 0x194a107c3370f42 0x264c3eb4de18c4a) (w 0x1ef43f987fd1522 0x1f5a4c9c9691a4e 0xc8414387711b36 0x200c4b088bf0bf2)) (q (w 0x201c2cd84d50f7a 0x14dc26a89691326 0x178c2af88030aaa 0x178e19b820f1876) (w 0x171a4b0c5010fed 0x1e846d883d51aba 0xa1c4a685f892d3 0x83465885f8929b)))) (q (q (q (w 0xd141a18611027a 0x25343eb8b0b0cde 0x1e8404c85d31006 0x62407f823a929b) (w 0x140429e8345027a 0x9fc14387d70fee 0x253440386130bf2 0x25a42aa855f1006)) (q (w 0x1ef43fc876f0ff6 0x178c40287a10132 0x83e1078c3b066e 0x7540fb89050b31) (w 0x2e242bd83df0842 0xe7462c8a0f13a6 0x377c60441f78aae 0x8e40fb87f50056))) (q (q (w 0x18f43fc87f10ede 0xcdc3d0820f0132 0x166604c87a083ef 0x20044558bef0fad) (w 0x7dc40185990f42 0x20043ff820f0636 0x10ec35641f7866e 0xf6421081d50bc7)) (q (w 0x274c5c4848907be 0xe742568c59141e 0x377413c8d7683ab 0x109410986ff0fae) (w 0x1fdc1ed8b610b72 0x2640ea87f5021e 0x1dbc3fd87fd0aae 0x1f5a0eac7a10fe2))))) (q (q (q (q (w 0x122421b823f1156 0x200c2cc84ad073a 0x83c37687f903aa 0x1e8440081f7100a) (w 0x1dc21ecc3370ffe 0x109437f82791bba 0x2e5c3fb83db082a 0x200c2cc83d90fea)) (q (w 0x7dc40287f903aa 0xcdc10787ff1002 0x36dc06c877083ab 0x175c2ea827909b6) (w 0x2ec41ea86ff0b7e 0x1fe43f987fd18b2 0xcdc10787a10636 0x82c5a78d4481b3))) (q (q (w 0x4e46c48c091226 0x1354087802b117e 0x8e418d80d90fea 0x1ffc10787f30ffa) (w 0x3662b1833703aa 0x1a0c6bb805300e9 0x16fc09485d704f2 0x108407781010876)) (q (w 0x12241ea86ff083a 0x2ec420b89d3091a 0x1dbc3fd87fd18b2 0x2641ce87a10fe2) (w 0x200c3ff87a1095a 0x26fa029c8050ac6 0x170440385c90c26 0x270c3eb41f79276)))) (q (q (q (w 0xc5c1868797044a 0x74417582e904fe 0x1fdc0fb820d04aa 0x14c3fa810f0132) (w 0x200c2b180d9100a 0x1e8410787f90ffa 0x34da029c33703aa 0x9cc13c8771052e)) (q (w 0x1ffc3d08bb10dfe 0xcdc10780530ff2 0x1fd40878d7281b3 0x1fdc66c87a08417) (w 0xf6435c87d687b3 0x1e8410583170ee2 0x26406c87f5172e 0xcdc10787a100a6))) (q (q (w 0x84c4e1405383aa 0x244c6dd80ec81b3 0xe5469381351822 0x2b3426a810f0056) (w 0x8e429b84e30636 0x14c19b87f30ffa 0x302401541d5841e 0x83c11c81d50a6e)) (q (w 0x7560778cfa8057 0x1634105c1d118bd 0x191c308840a8473 0x74462f87a087b3) (w 0xcdc107810f05d2 0x1dc46ee8b6087bf 0x1fdc1ef8317061a 0x83c3fc85370132))))))) (q (q (q (q (q (q (w 0xf7e19b87a11002 0x26341cb84a315a1 0x201440184191316 0x53c1f084f88817) (w 0x19cc3d285c287c3 0x201c44584d30bb2 0x17e421b86130942 0x7dc2aa85890bfa)) (q (w 0x9fc0e88255041a 0x1fcc3fe8be305d2 0x200c3fb8805021e 0x12b645487d683ef) (w 0x12dc33183d7151d 0x262c309840b0a7a 0x8dc59c88070a02 0xbb418b830d0ee2))) (q (q (w 0x43c04c87f703ee 0x1fc43fd88030a6e 0x14c10787a10ff2 0xf7c2d7802b100a) (w 0x176c6eb41f7866e 0x102e2af8ccd0ee2 0xd022ccc55f1659 0x9fc0a88599041a)) (q (w 0x1dc46ba8b810fae 0x2e5c3fb84c90816 0x7dc2af8537021e 0xf7c0158053041e) (w 0x904616402b866e 0x1d1a0fbc20700a7 0x69c3ec87e3012a 0x2bc404c825318e6)))) (q (q (q (w 0x36614380d8812b 0x25459b8ad7184a 0x21b46258872841f 0x1d1a19bc7eb0fa2) (w 0x2fa410743df9ada 0x227c19b809504ee 0x17243d540958eda 0x213c61c85570b66)) (q (w 0x1db404a885110a6 0x31ca04ac0210056 0x1f7a107cb370132 0x3132205c099186e) (w 0x25604a8021113e 0x1fa43e78b7910d5 0xf6c49485b88b33 0x1f8c3f680270b2a))) (q (q (w 0x15f41b882890506 0x2e241698b0905ae 0x1eea013c55703a6 0x9e2ab80271ba6) (w 0x9c3f380d90f99 0x1f7a013c3370b32 0x21043e281d31612 0x1f12013c027066e)) (q (w 0x84c2ab85b907b6 0xcdc57b87bb0f9e 0xd4c4cc875881b3 0x21b443882870676) (w 0xa0e3f387cd10d6 0xd042dc84f10bf9 0xa0a109c213050e 0x34d442140d981b2))))) (q (q (q (q (w 0x72415f8be08507 0xcde551865314ea 0xcee0e98bbb0505 0x1f543a28a570f89) (w 0x210219dc33b0f9e 0x1666438875914ae 0x211219dc33b10d6 0x21cc43d875d14ae)) (q (w 0x2ebc19b85930676 0x35b43b043378042 0x85434181290b96 0x16cc061843d0352) (w 0xf6c51984f70b72 0x2d541b885570742 0x8560e98b891332 0xd6c12a82891251))) (q (q (w 0x184c33380990bf2 0x21243a88b670b2a 0x155c2b483a1108e 0x8540e98b8906e2) (w 0x26640e98b89076a 0x23a45f042158ad2 0x1f5430985f904fe 0xcdc2ab82150fa6)) (q (w 0x3644cc82830676 0x1664010802b012a 0x8404a89990506 0x295c3ae40d98056) (w 0x21cc43d88451332 0x36604a802b01b2 0x2b1a10ac2711849 0x74c169827f0516)))) (q (q (q (w 0xc9c18e80270507 0xac01080d905da 0x28541208ac68517 0xc9c013831d0516) (w 0x8401580d905da 0x140445c8b608517 0x19142c988410132 0xa2c43788710c26)) (q (w 0xc741918095042a 0x8406c82ed064e 0xa0c43642158056 0xc7401382150fa2) (w 0xac06c82ed064e 0x2bc456340278042 0x16e43f08753041a 0x20ec61c821314ae))) (q (q (w 0x214c42788570aae 0xac01388510f8e 0x1fa2013c0950042 0x35b43a2409599b2) (w 0xf6c04c85d081b3 0x159401080950042 0x314c0104027804e 0x9e01388430fbe)) (q (w 0xf6c20a8d6d177d 0x9e1af8026812b 0x3262109caad0e0d 0x83a10ac797002a) (w 0x2bc44cc832304e2 0x30946b686d6841f 0xdb4191831d04e2 0x1fa463d87108507)))))) (q (q (q (q (q (w 0xa2c04c80948517 0x35241418197012b 0x83c205428b841e 0x83e01580210516) (w 0x2ad2145c27117e1 0x141c0e7859d0bd2 0x32f4191857504e2 0xa0a193caf11332)) (q (w 0xc9c010840b1a92 0xa0e0158027041e 0x2560cb80950815 0x9c01083270506) (w 0xa2a107c02b041e 0xa0e1b68323063a 0xa0c04ac18d0129 0x83e010802b041e))) (q (q (w 0x2f82141c1fb0b19 0xa2e13b82710f2e 0x2354193c2711636 0xac1078337804e) (w 0xcee3cb8c98841f 0xd7e24e84910269 0x1e5a21ec36d0055 0x2fc459e8dd50aea)) (q (w 0x10f4191831d04e2 0x83c013802b1746 0x256010802b012a 0x1e1a2ccc8a90fdd) (w 0xe341c88571086a 0xc9e0e683268ba3 0x1e5a3d5c797185d 0x9ec5f88bb30ba2)))) (q (q (q (w 0x9c41938ba304ee 0x1744145486d8056 0xac4368197064e 0x9e04a820f004e) (w 0x30f204ac4a30941 0x83e13b827115ca 0x83c0c68d7b0ea5 0x9c010802b0fc2)) (q (w 0x9c107802a8517 0xac19b828a841f 0x215c52b883a8517 0x83c0c687530516) (w 0x9e015802710a2 0x83e0e780151a89 0x2641898d7f0041 0x9e0158021004e))) (q (q (w 0xa2e0c68a970ea5 0x5400885070d95 0x15cc2f48b1f0016 0x102c53d8bbe866f) (w 0x170a2e8c0990a82 0x14b41fc886d9aba 0x19cc3378bf10c66 0x174c6eb827704e2)) (q (w 0x174244fc0210132 0x65c44f80211232 0xac013843d031a 0x1f8414587088ba3) (w 0xac21e81970ba2 0x2fc419b868c8517 0x8404c8271174a 0x9c145831d0646))))) (q (q (q (q (w 0x35744d2428b8056 0x174c33788d51a7a 0xa2c13b82710132 0xcde01580270042) (w 0x10f65f88bc51a59 0x2efc2128a7b0e0d 0x246463380990a82 0x9ec4cc83370132)) (q (w 0x30b219bc02b0042 0x17465f88ae3178a 0xcdc18e843d155e 0xac013827704e2) (w 0x41c0d740278516 0xa2e17282e31452 0x14dc087820b05d1 0xac01383130042))) (q (q (w 0xd144758158804f 0xcde26289de8057 0x10f625780f71a75 0xcee00a8bf10675) (w 0x54008800b0efd 0x131613d819e895f 0x20fc257477f86da 0x9c44a38bd8895f)) (q (w 0x22ae25f87ec913f 0x9c461184bf17b1 0xc2c18a8311113e 0x14e4126802705da) (w 0x1c5425f86f0913f 0x22e629f8541084a 0x1fda44fc89f1b01 0x13ec54c880116c2)))) (q (q (q (w 0x24163b88ddd0a82 0x19c440284fb156d 0x80c48282c3061e 0x9c44f80990e4a) (w 0x1fda482c539049a 0x61409e8ad3095a 0x95444d87d6895b 0xba43fb81d11152)) (q (w 0x61c0c280ef027a 0x226e44f8099120a 0x358244fc30f1401 0x3122482c8d517e6) (w 0x12fc43e470d8e1a 0x22ac39149138e7a 0x24a669187189157 0x150c29f85011779))) (q (q (w 0x244c28088b89277 0x83a4b4c93b129b 0x24441388cdd057e 0x128c4c9ca2d1722) (w 0x109438349bf9276 0x128c4c98b5c9387 0x93401389c30a86 0x25324c9c27b0a72)) (q (w 0x934013893b137e 0x24ee4c9827b0a72 0x2d7413d89c30a85 0xc5429c824d004e) (w 0x9ec4b4494d9276 0x14e41268027129a 0x1c1249dc93b062a 0x9dc49d494d98f2)))))))) (q (q (q (q (q (q (q (w 0x264e6a987609277 0x12b24dfcb5d0a7d 0x12b644d893b0132 0x15024b0c961100d) (w 0x12b43b889611bba 0x3aa256c89b1276 0x270e0ba817b08f2 0x201450ac5a71371)) (q (w 0x1c9459084a3097e 0x934013889b1276 0x2fa2256c4ad0a72 0x174c346489b8392) (w 0x24ee01789768d1b 0x2d92548c24702f9 0x22e44b48d4f16ba 0x16662cc88489173))) (q (q (w 0x212254bc3610959 0x14aa55ac7ef02a2 0x1f643434acd87fe 0x44c0da46878ed6) (w 0x10943894ad18222 0x21f4634875e9613 0x1740c24b218fda 0x262a048c09104aa)) (q (w 0x9c46d14b3985da 0x171a5a7c3151222 0x2c4b94b55845e 0x2c5fa4b678f2e) (w 0x27025bcc011039e 0xaaa5c0c2e303f6 0x7ec5f94b91857e 0x2e8e46a82e505d2)))) (q (q (q (w 0x1f7a5b3c31116cd 0x2ec63a38ba5828a 0x1d421fac10707e9 0x35fa4d4c9a9110a) (w 0x55438e4bbb8116 0x1b5e3ab86d68e3b 0x2f1609c8dbd00a1 0x2ba5faca1b0fd9)) (q (w 0xb244ad40298052 0x256e0ab8da0815f 0xcda5bac38d16e9 0xc3c5e943378b46) (w 0x2f7e0678bde97a7 0x2b22604c1c91a8d 0x6a434d4ac9871a 0x2a3e2b58a8e8d37))) (q (q (w 0x35aa2e7c56b0b9d 0x6ac1424c11901a 0x28962d78a24850b 0x10521e3c3c71591) (w 0x9146164ac9884a 0x19c451c8bac985f 0x1bf40478ac8975b 0x30ee185836c9593)) (q (w 0x2d9e46a8b671745 0x1f725d1c37d0c0d 0x5a439c47dd9716 0x312e0458a7a9893) (w 0x313638988450eba 0x1cf43f788171091 0x25fc1ce884098a7 0x6bc5a04c67891a))))) (q (q (q (q (w 0x73c0058011002a 0x12d439b4c6997e2 0x9044824c739066 0x1572482cc3b1146) (w 0x6ca63dc5750726 0x143dc4cb1853e 0x1ee61358020800b 0x82666c08d0e25)) (q (w 0x7145ce4cdd84ba 0x2ae20d80aa973b 0x1bf269ac6190519 0x312e3ef87471896) (w 0x1e5a69bc0ef0255 0x23438a4d3b84ba 0x351e14f8c0c9a8b 0x354e17182570685))) (q (q (w 0x354a6aec21d1859 0xa8c6064d6b97e6 0xa844b889769adb 0x6d45f28d4292e3) (w 0x35c2934d7598ea 0x43c6644d7b85d6 0x35fe18387389993 0x5d26c0c3070c8d)) (q (w 0x27643fb4d898316 0x2143474d9b9002 0xcf407788929b43 0x12ba6d1c18306ca) (w 0xbb45dd4db184c2 0x10fc6634bbb86d2 0x200c5c48800998f 0x292c1ca4db78ffe)))) (q (q (q (w 0xfc432083689497 0x12dc280854107e3 0x9b43894dbb8976 0x374e1fc83e69b7b) (w 0xcfa6eac30712d5 0x35c4ed4217842e 0xf041e2813693b7 0x16a402583d28783)) (q (w 0xf160d18c3e8097 0x228a6ebc3f90145 0x34c5e74ddd80de 0x2f3e2ab8ae081a7) (w 0x178a6efc9810a55 0x9fc5cc44438886 0x2e661a88c9c8bc7 0x327612d82031ab9))) (q (q (w 0x183a6aec3590e8d 0x379e1518de5889e 0x1e2a6f4c4cd18dd 0x17ba3c3c7870ae2) (w 0xeb23c5c5710ae6 0x9c46164deb8786 0xf4c102804e9bdb 0x37be1238082809f)) (q (w 0x7340e3832b1221 0x37ce2cd89fa9be3 0x183623584770c19 0xdfc1be801715f1) (w 0x4e416080ec9beb 0x174c0514df78266 0xdde1bb8a5e9bf3 0x212252fc92f0f79)))))) (q (q (q (q (q (w 0x2a826fdc8771542 0x1fdc3a48801028e 0x269c3794dfd8fae 0x61c04687069bff) (w 0x54427a4e01910a 0x1c9454687f89c07 0x2d645664e05900a 0x214461c899a96b3)) (q (w 0x381e07a812a9873 0x21aa704cab90fed 0x2212705c7cf15ee 0x5745344e0d81ea) (w 0x2f0e2b78bc294d3 0x383e1c4838b0a55 0x1fe2708c62513d5 0x357c3fc4d699ad2))) (q (q (w 0x29a26afce091572 0x384e1a884fb02a2 0x26f42af84051bbd 0x108415a861a9bbf) (w 0x28142a08461083a 0x10344cd42b59a36 0x27c468dc8a90c37 0x14d43fc84fb1c2b)) (q (w 0x25641b24e139c26 0x9e413984ae9c2f 0x245470b88469c33 0x384c41d87f706a2) (w 0x2b32709c53509f6 0x2142529c66114a6 0x10dc7014acd9542 0x2bbe1ff8aee9c2f)))) (q (q (q (w 0x5444d3827b0e11 0x38761fc8cc29c37 0x385429a8e1b1c25 0x37345f84e1589f6) (w 0x16fc13b827106d6 0x33c5cf436b880a 0x9ec3834b9f8012 0x13ec6e6c541084a)) (q (w 0x14d47098e151076 0x150430d85989c27 0x215c27d88490666 0x22da30dce130a6a) (w 0x182c5168655173e 0x29a245bc46b08ee 0xa9a1a9c353028e 0x33c3c74a69889e))) (q (q (w 0x19442c186068f1f 0x182418f8a689c27 0x28b651686550c0e 0x357a192c32512dd) (w 0x383c274802704da 0x25be30d84710a8a 0x2bc412e826317e1 0x13a44fe802712de)) (q (w 0x151470784910a5e 0x181a4b7c61b08e2 0x19842f786ed0c96 0x1244487887f121e) (w 0x11c42a2852b080a 0x1fe2534c96f0c36 0x182c13f853f1662 0x128c27d85ef0c96))))) (q (q (q (q (w 0x834487887f0a8a 0x1e94534896f0b86 0x10147078491121e 0x186c23885450a56) (w 0x9ac690802092df 0x29a42e1820d12de 0x383c29587a5080a 0x11c42488545121e)) (q (w 0x27d442b496f8c36 0x186e30d853512de 0x30da4b7c9bf1075 0x30e427b8541081a) (w 0x14d427d89bf82a2 0x243c24d858a94d3 0x1d42598c56f0ae2 0x9b40134d5f9606))) (q (q (w 0x10945ae87071c2b 0x20ec70dc5410a7e 0x19242964e1f8a6a 0x26f64de855f080a) (w 0x25c17c83071755 0x22a41b480bf07ba 0x5440c18e031336 0x20443c088550ff2)) (q (w 0x2eae27d847f0a6a 0x2eae5d585351075 0x1fda38fc3890e3d 0x10bc2d64d5f9abe) (w 0x346c2a04e218ba6 0x38963148bf09c47 0x388e5d584fb1c45 0x1094713c26d0e0d)))) (q (q (q (w 0x388c29c8e1a9c53 0x2c125d5c4fb1756 0x19245824e1b88d6 0x16944674e238dda) (w 0x16962d28ab29c57 0x1e3e24e878f1185 0x188470d8e130941 0x14d419988e70f1e)) (q (w 0x169429a86211c46 0x2eac310865118de 0x186c5d58cd70c36 0x26fc199840a8b4b) (w 0x14d427d826b0042 0x26f4710440b8b4a 0x1c7c30d8d490816 0x9ac2d2440b8a6a))) (q (q (w 0xd413b81ec9187 0x16741d284a10b1e 0x33c35f84a0937f 0x181c57c860f0cd6) (w 0x243c55989bf0dda 0x186c27d88c31c2e 0x387c199840b0b4a 0x9c471248c389f6)) (q (w 0x174c051866f04ee 0x102c29488c3137f 0x20ea461c5a50c36 0x34ec1724bab952e) (w 0x43c1898b97184e 0x13ec2568c389a77 0x9ac010853506c2 0x26fa709c5a51186))))))) (q (q (q (q (q (q (w 0x384c5d549bf8a52 0x186c1358021137e 0x102c46185350b4a 0x11ac3c784a08817) (w 0x10142d08583072a 0x2fc41588a030dda 0x19444c28a2d063e 0x102c31088e718de)) (q (w 0xac630d83330b4a 0x2bba205c4cb119d 0x19a2265c71f137a 0x132c53445839786) (w 0x14b4248890f0c36 0x357c158854508e2 0x1e3e52d8c388b4b 0x1e3a461ca8706d1))) (q (q (w 0x243c2d28ab313e6 0x186c15885450922 0x14a4445896f09f6 0x12442a2890f0b4a) (w 0x1696158861b09f6 0x13a43c7c26b004d 0xac423885450e3e 0x149461c45a58b4a)) (q (w 0x169630d84fb0b4a 0x132a2c1c5210b05 0x2134516c6690a52 0x186c15885a50b06) (w 0x160c4fa82b08b07 0x102c4fa883a8b07 0x186c1588583107e 0x160e2388b048817)))) (q (q (q (w 0x102c266861b0c42 0x235455945a58562 0x134430d85a513eb 0x14aa158c2b10816) (w 0xe161c283870a6a 0x19ac2df8aa11039 0x203c3038151070a 0xac41bf837d06f6)) (q (w 0x3d467d42b189f6 0x26c415086e48817 0x20044d1874889a3 0x186e13487068b4b) (w 0x1f4c372c14514ed 0x14ba52dc73b0ebe 0x23c499452f8a6a 0x1bf455687e09267))) (q (q (w 0x14ac1c8866094d3 0x2eae707847109d2 0x30e614d821d0f2d 0x27826afc3db1415) (w 0x31bc52949e199d6 0x1af40a58aa094a7 0x28cc25b84bb083a 0x1bf2709ca050a82)) (q (w 0x1f845058e1784da 0xac43f483db0a6a 0x1c543858e129c37 0x1f1a70fcd190e22) (w 0x387c711c85500da 0xd126b4c47f1ad2 0x35a261cc3471872 0x35a629a85f109f6))))) (q (q (q (q (w 0x35d44b282291839 0x26ec088810f17ca 0xa840f38b6305d6 0x35a46868856983b) (w 0x386c29a84fb183a 0x35a63c58660983b 0x307629a8b59183a 0x30726bac9150569)) (q (w 0x13ec1094c1d84da 0x14d460e826d1076 0x30765ba8ad48427 0x387e1398279166d) (w 0x13ec23f8e130fd9 0x1fbc3f487e30be2 0x14bc3f28c1d0fc2 0x21fc5294e138562))) (q (q (w 0x307470986618cc2 0x384e29782b10fca 0x27ba711ce230ff1 0xf6c5198419086e) (w 0x389625b86bc93df 0x27bc42d8dbb10e9 0x2c7440d84a301de 0x8471180990a7e)) (q (w 0x36ee27d82130a6a 0x14d46dd80271c09 0x107435e4dbb8426 0x2c7422c80bf0976) (w 0x21f4519853f0a82 0x36ec433887710ae 0x14d42f884fb08fe 0x25da109c2130042)))) (q (q (q (w 0x6c225dc1eb0226 0x228c298806f02aa 0x84c35ec4bb00df 0x2eaa109ce130a5e) (w 0x11c426a852b07fe 0x14d41098a5394a6 0x1f7c35e8d648427 0x20fc3fb8c1d0cc2)) (q (w 0x84e29782b10426 0x383c295839115dd 0x1bb44c085350cc3 0x27c57e4bab8426) (w 0x9b400580150022 0x14ac1c8826704c2 0x260470d8aeb0a6a 0x30765d582130dda))) (q (q (w 0x2c7c3dd89e31c3d 0x8429a809914d2 0x1bb415884fb0fce 0x29a660e8bab0426) (w 0xad425c823d151d 0x21dc42d8737056e 0x150440d8a33076e 0x2bdc3e342b58a7e)) (q (w 0x68c4e1481b909e 0x183c09e8b9f1a62 0xad425184371542 0x382c37685f10a7e) (w 0x13ec0138dd91036 0xe447078aeb0c7a 0x14d4295840707d2 0x26042978bab14d2)))))) (q (q (q (q (q (w 0x307401082130dda 0xb9e24a82e6856b 0x28542e2864d0bc9 0xa8411f89b105ce) (w 0x14ac1c883ff056a 0x2eac60e8a690a6a 0xad610986ed1302 0x14d441d8e290a81)) (q (w 0x8f4350440789f6 0x198c33382910b2a 0x2ecc30882ad0c8a 0xb5c13f80bd0c12) (w 0x1f1417c81d3115e 0x211c20387a909a2 0x20f44c085f109f6 0x1fdc3ef88490efa))) (q (q (w 0x169c6d8423d9082 0xa4620283ff0bde 0x61407d80ff02a5 0x74c04c8091163a) (w 0x2463be880d02c2 0xb9c50a88e9095d 0x2443e282a1047e 0x14d429582910f52)) (q (w 0x1f7c420823d15d6 0x84c3768981056a 0x2b22109c52f0562 0x8f629a87e104f6) (w 0xf6c109826b0042 0x1eaa148c2b10fd2 0x2cc41388be10536 0x227427a42b584ee)))) (q (q (q (w 0x27f421b80210132 0xa4415a86ed1302 0xa46109826b09f6 0x8f215ac53514a5) (w 0x8f63f4802107b6 0x1f1c3978e070e11 0x3bc4f7871085af 0x150458e84a3084a)) (q (w 0x8404c82d70a7e 0x14d413d8baf09f6 0x84c297829104d6 0xb5c13b8b4e85af) (w 0x9ac14882b5047a 0x20ea11ec2130562 0x84c11e85351b9a 0x5540da421389f6))) (q (q (w 0xa4624e8976847b 0x164215ac1dd1a1d 0xd0a16bc3a903d2 0xb9e45681550362) (w 0x8f2203cceb13c2 0x55c173423d82ae 0x13464ad801085cf 0x6c22cac0f51639)) (q (w 0x12dc1f845c58452 0x1f842a083e50a7e 0x16bc27d87d70a6a 0x1fb43ec87e30426) (w 0xfc613582b10fde 0xac43f680271435 0xfc61f8853509f6 0x23b225bc8b50e45))))) (q (q (q (q (w 0x1e5a2f2c40507f2 0xa6c350c26104ce 0x2f0c23584770c16 0x84c29a85e50a56) (w 0x3114169481b87e2 0x2a9429f489d85aa 0x2a1c44e87c70e42 0x1ef452f8952913b)) (q (w 0x9fc44ec89d0ffe 0x14ac23584770c16 0x13ec010802715de 0x14d46ef8e0f1036) (w 0x16f42d6495b8426 0x5ac0c8834716b2 0x2604305829b065e 0x9c295846b08ee))) (q (q (w 0xfc4297895b15de 0x14d46ef8e0f1036 0xe4c295481b8426 0x11dc63b495b8722) (w 0x377c33089c388d6 0x256c40d86618426 0x173a1f8c3f10a6a 0xd541ab82b719fa)) (q (w 0x15046ba841d0842 0x1eec3eb87e10a7e 0x1dac3f187d90fde 0xd561308bf0856f) (w 0x11dc4c087b7130a 0x179429589e908d6 0x261461045cf92b6 0x1f6623584770f6e)))) (q (q (q (w 0xfe42e1820d1a41 0xa6c443481b880a 0x1f6440d852a93c3 0x170c13c8c2c9037) (w 0x177420287b71b06 0x1e944f4887f0922 0x173c01380211036 0x14d415b895b1c1e)) (q (w 0x84c2d783f10c7a 0xade27d85f10562 0xfc429589e9116d 0x256c1098ddf1c1e) (w 0x8240dc2b70a6a 0x9ec13586fd1266 0x10141fc85c3041a 0xac43f387bb1036))) (q (q (w 0xadc10985351bbe 0x9dc5dc8bf09037 0xfe42df85dd06d6 0x1edc695436b880a) (w 0x14ac23584771302 0x9dc69e436b86d6 0x27a424884050f6e 0xdae4ad827106d6)) (q (w 0x14d41f882b71036 0xf9c66142b78426 0xb7425083ad000e 0x11ac23b86550c16) (w 0x285459b8e1d0a56 0x17761588e0f0772 0x27e42df85a717e1 0x12442028e1d0bde))))))))) (q (q (q (q (q (q (q (q (w 0x17743d289e910fe 0x84c6ef8e0f07e2 0x177629a82b712b6 0x38742df8c1f17dd) (w 0x1e962f283f9080a 0xfc42ee89c30a56 0xadc10985351bbe 0x9c48f872c856f)) (q (w 0x182c13f829b0d42 0x2bbc295846b08ee 0x377c70787c5107e 0x84c3fb82f90a6a) (w 0x211c3e282b10fbe 0x9dc3cb43f1856e 0x11ac23b860b0536 0x20fc57782710a56))) (q (q (w 0xfc429a8ddf1c1e 0xadc15887df0426 0x179404887a887e3 0x173c01340918fbe) (w 0x24429589e90fb2 0x14bc29a8ddf1082 0xac43ef883f0426 0x2461f882b70f8a)) (q (w 0xfc4048853506d5 0xac415b87df0426 0x377c3d286608123 0x2444e185350a56) (w 0xadc10982b10fbe 0x84e04686fc8123 0x150429f841d1c49 0x28cc29e8aa10186)))) (q (q (q (w 0x1f8c27d847f0fda 0x187215bc7e90fc2 0x27aa1b5c7e90dda 0x245a1f8c6210b06) (w 0xfc42948ab313d2 0x13ec15b862106d6 0x1f7c3f280910be2 0x1f7a15bc2b10a6a)) (q (w 0xdae3f087e907be 0x132a1efc2b10a6a 0xfc615880910fca 0xfc429684770ac1) (w 0xfc615b85350122 0x1fb43dd806d0fad 0x1f94710446b8562 0x11de04889bd0e3e))) (q (q (w 0x24423589bf07e1 0x27a446343f1856e 0x335c1f8446b9566 0x21d21f8c091056e) (w 0x13ec036875f1346 0x1fda265c4fb0b4a 0x132e265884700da 0x1f3c3e280d90f8d)) (q (w 0x26f206cc5350996 0x1c92265c0910a6a 0x1c7c710452b8b2a 0x132e26580911a92) (w 0x301206cc53501b2 0x101c0f482d70b3a 0x14f601388c28a5f 0x99c00545838a5e))))) (q (q (q (q (w 0x101c3768c5d04c2 0x149446a8ab30b06 0x16961f880d90122 0x22722e7c5950e6d) (w 0x1cb22eeca330bc6 0x1bb42e785dd0b2a 0x1f142ee87ce8b9f 0x169401080270b9e)) (q (w 0x149427d85830dda 0x3641f888d51566 0x99400545838122 0x14bc376825f18ba) (w 0x23b2297c8d5080e 0xf9c29e85a58ba6 0x14942948583155e 0x14f604880d907e2))) (q (q (w 0x840138abb0bb9 0x282c37f852f144a 0x14be3fc880107b6 0x169401080270a55) (w 0x1ef42978aaf07ce 0x2354559853d0fee 0x364292852909f6 0xaa06cc09107e2)) (q (w 0x2c6a295c44f0c06 0x246c262832f04d6 0xfc406c85350efe 0x131629a80d90f1e) (w 0xcba297c26b01b1 0x9dc6f64327864e 0x5ac68a83470536 0x2354262852f064e)))) (q (q (q (w 0xc9e04883f101b2 0x2664013825d11c5 0x3641f884c5064e 0x16fa193c5350122) (w 0x192429683f9080a 0xc9c29a84ca898b 0x31742de8a728997 0xc9c4df84ca8a5f)) (q (w 0x1f6206cc09101b2 0x14d43108b0508e2 0x34b41248a02864f 0xc9c26a8d27130a) (w 0x18841f885351a92 0x3643b6809101b2 0x235423543278122 0x36431083270a52))) (q (q (w 0x268c3f440d98122 0x29ac4a843278e8e 0x2cda1f8c4311576 0xe0413c802704c2) (w 0x1bf41f886ed1436 0x1f843f487ed1416 0x149455987e907b6 0x13ec3f287df07be)) (q (w 0xe0606c80910562 0x34b21efcddd0a61 0xfc61308c0f14e6 0x23ac1988d6d037d) (w 0xfc40138d391a5a 0x292c2f784bb0b3e 0xffc29a89c30542 0x352438f852d080a)))))) (q (q (q (q (q (w 0xe044e180910a6a 0x9c4b243f181b2 0xf7c5b18c010466 0xfc4292806f1146) (w 0x36404883810542 0xac429a84770703 0x2f8c30284a087e3 0xbb41838723021e)) (q (w 0xda451686bf0146 0x1f9406c80910ba6 0x2acc15885350fda 0x1f943eb83f10a52) (w 0xfc61c080910562 0x2b444bb81df12e1 0x170c69c822f1a5a 0x14b420283f90bca))) (q (q (w 0x270c6a484c5137a 0x14d404880d90d72 0x77c297833087f3 0x44c60089770d12) (w 0x14a45e1806f1146 0x2441c083f107f2 0x22ac29f438181b2 0x1f8425680211a76)) (q (w 0x1f941b084fb0a6a 0xfc606c83810562 0x1bb42c484e90941 0x4446f38acb0626) (w 0x1c7c015852b1a8e 0xc4e4e182a1160a 0xc4c68a897b1209 0xa8404883810a6a)))) (q (q (q (w 0x2d9a189c0d907e2 0x1af40378c3b0226 0x1ae411583f91a2a 0xfc415083430626) (w 0x44e06c80910702 0xade15b809119ae 0x2c5c25d83df0369 0xc4e3108c77089e)) (q (w 0x307c473849505c9 0x31dc18986ed0d72 0xc4e3108b170542 0xada1c0c4051405) (w 0x24406c81130626 0x191c07780948123 0x1da41bc894105aa 0x340098017047e))) (q (q (w 0x181c308860f04fe 0x256411837f06fa 0xf6c505827b0031 0x3642df881c81b3) (w 0x188404a85351026 0x1f6c1c286070cd6 0x4c00b837b101e 0x2441bf800d06fa)) (q (w 0x4440d840918562 0xb9204ac2eb16c6 0x3665ab8bf316a6 0x2e8a088cc9d0041) (w 0x177c1ca811386fe 0x1ee46b807b0c42 0x2492158cc510f75 0x85215bc37f0ade))))) (q (q (q (q (w 0x261210ac55d0c4a 0xe7424743138c46 0xc9e19387de870b 0xfc621485e70145) (w 0x20ca1fcc54d0ca9 0x20a21ffc3db18e2 0x3102235c841141e 0x2b1a238c183110a)) (q (w 0x2ff42e344778392 0x12f409444958456 0xb0c19544bb8972 0xc3c5cd8654898b) (w 0x13746658afa8997 0x13a637c8319056a 0x150214ac2951819 0x1a0a295c41d09fe))) (q (q (w 0x150420a850d00be 0x14be1018b9c8a5b 0x14f6003800f022d 0x1ab22c1cb0910a5) (w 0x1ab222dc45b0186 0x249a05cc4650172 0x2ec02e802503ea 0x61c0c2825304a2)) (q (w 0x9243b240258566 0xda4012836680bb 0xc8c18e8b3283eb 0x11966e48b32863b) (w 0x842d2c22b1359 0x4bc07545cf810a 0x5f40bd8475057a 0x3c1a3834500ca)))) (q (q (q (w 0x267c2a9412f82ae 0x1fda23ac19902af 0xa7c0d745dd92fe 0x178e17482e503ca) (w 0x1fe22f2c31905c9 0xc3417244ad895a 0x187637b80a28c0b 0x2db4330cceb0929)) (q (w 0xb9e1738dae8d73 0x44235ec1eb13b9 0x2ca2088c0850132 0x162c5a246bf8b4e) (w 0x13846e546f7872e 0x1c7e66d84c28df3 0x2f5a3bfc43f09f1 0x30b23d2c0110016))) (q (q (w 0x2b1a3ecc3290642 0x96c010481b96a6 0x22de2cd8ac4913b 0x1bfa461c2c31735) (w 0x2a1c52f48c79ab2 0x23b65a2841691c7 0x279a482c8a71039 0x246e2cd8917958a)) (q (w 0x123a493c9290e9d 0x11c43ef4929887e 0xfdc05144719352 0xcc44b43f78b7e) (w 0x16262c483bf0756 0x374a499cad50aa5 0x330c54c86dd00e2 0xd4e28583529283))))))) (q (q (q (q (q (q (w 0x195a4adc55f0d71 0x221c0b449a9940e 0x151451b8962910f 0x302c6cf49bd8caa) (w 0x74465f49bf8542 0x62424384189387 0xffe1ff841493bb 0x141427c83e11b31)) (q (w 0x28cc1cf83990a12 0x35aa1f0c3db0e82 0x279e0e6825d04c6 0x1b24355843f07c1) (w 0x17da0d2c6eb034a 0x16e2355c56d0ace 0xf822dcc1a9035a 0x10fc3a086ab06e2))) (q (q (w 0x30ea1f0c3db0b72 0x291c38c45b9832a 0x1aae0ce819b0de6 0x13e40c48411091d) (w 0xba424286568d93 0x2ea40b88920890b 0x27ae03f899f08ea 0xbc05a49ef816a)) (q (w 0x14c1a34a078266 0x289619189989437 0x267c03f854519a9 0x612516c80b105e) (w 0xfc05a8a37810a 0x1fc516813d190e 0xb1c0c5854b133e 0x32b2516c82f1016)))) (q (q (q (w 0x151c5034a4b8316 0xfc525817102de 0x14a0b7c18b190e 0xd1c1a28175057a) (w 0x1f44f5877a82e3 0x2b542a3804902e2 0x1f6417880b0316 0x5e42a980e50855)) (q (w 0x62c516816f00fa 0x9e4405882f058e 0x11e4076407d8a6e 0x1f603e872a82df) (w 0xbdc32b84e10e55 0xc7c6f0417185da 0x1944262865682eb 0x13160cd802688f3))) (q (q (w 0x183c52680d508a1 0x1f24f5c29b068a 0x24041b4874f05ee 0x313c382407d8f86) (w 0x28b64d2866e940f 0x2cea525c06d0f85 0x9ac3fa4a5394e6 0x136c32c4a5f9496)) (q (w 0x177c2f4872b14d3 0x18bc50982ed05ee 0x1f0c4058c8f06d2 0x20dc3b687f5105e) (w 0x202c65c4a6b94be 0x2862543c8370b36 0x20dc405864f14fe 0x28644fd8d949433))))) (q (q (q (q (w 0x166c535880b150e 0x23641b449fb906e 0x28661358caa91b3 0x19624fdca5f13f5) (w 0x2d4c4d285e91976 0x20bc40583fb0b82 0xb2c2c045c1991e 0xbd434285f90db2)) (q (w 0x20cc2ab836906ce 0xb2e4188779105a 0x20dc165822b0b81 0xb1c41a87c30fea) (w 0x297c4fd8a6b1072 0x19742da42cb84d6 0x8ac419855706ce 0x16d22c0c831041a))) (q (q (w 0xbd432e85b300c2 0x20cc2ab836906ce 0x9ac3fa85810b82 0xb2c3098619106e) (w 0x29ac41c89fb1062 0xb1c19987c3105a 0x2862030c24d106a 0x323c5a989a517a2)) (q (w 0x1842b2822b0ac6 0x28b45634061858e 0xb2e2b285d3058e 0x1fd43bd862f11b1) (w 0x29ba2c0c5d30cde 0x174c3398b3b10fe 0x158c2cf88bb038a 0x1604417880b0aca)))) (q (q (q (w 0x159416382cb044a 0x1544556882a8597 0x9c0cf455189f6 0x5ac2a88951119e) (w 0xafc13d83450e0a 0x19bc529836d1676 0x174c165876d0ce6 0x184417880b058e)) (q (w 0x34720b5c5630aca 0x2e4c273419f91ee 0x67c01382cb8e56 0x1f0c3b2883717ba) (w 0x5ac2b180610f4e 0x20dc5ee85f8833f 0xd0c4d28bd104fe 0x155441a85bd1036))) (q (q (w 0xb1c0b585650ac6 0x1d3c57882ca8aa3 0xb2e31e882b0a2a 0x23c20a83d510d9) (w 0x145620d84330e0a 0x15022dac13d1299 0x2f7428a882b0596 0x1392165c41b1072)) (q (w 0x26a46ca8631098a 0xf1c18f8b7b06da 0x67c16588370b36 0x1e9c3e181c90aa2) (w 0x5ac2b1856500c2 0xb2e13b877a833f 0x15940cf8ac7044a 0x29d46ca419f858e)))))) (q (q (q (q (q (w 0x1540a944c597a2 0x67c52587f480ab 0x139656382c682a7 0x159427282251239) (w 0x13141638061033e 0x158c0b58153106e 0x71413e4153998a 0x67c03081530392)) (q (w 0x5ac03e883882a7 0x54e0a9819f0fea 0x5ae13d8cd104a1 0x1c140cfc08f03e9) (w 0x16d41a3425180fa 0xb1c13d816b041a 0x29a20b5c0610f4e 0x18bc50984050bd2))) (q (q (w 0x23d42c644059582 0x94c58f81d11062 0x10146628705011e 0x20dc17682f70e56) (w 0x20bc405806d06d2 0x1843d381530f86 0x20e2047c16b0fea 0x5ac3fa808f04a2)) (q (w 0x1e9c4048779105a 0x174c51e406180c2 0x23e5398b531242 0x19c43058ae71695) (w 0x9c4165829b0c52 0x182a0a9c2c700c2 0x5ae573829b1696 0x2362128c3db0b6d)))) (q (q (q (w 0x54c3fa80610c42 0x1b435f88368597 0xb2c0a987f50f86 0x16045f042cb8ef6) (w 0x18416581c50536 0xb2e5358153058e 0xd1430780d308a1 0x178450188d8880b)) (q (w 0x54c3fa80610596 0xb2e2aa857c82a7 0x13961a1822b0dd9 0x1456647829b15d6) (w 0x281a165c2cb15d5 0x1e9c0e982cb198a 0x1f0c2cd88f50a2a 0x74e2c982c700c2))) (q (q (w 0x2264418855f13d5 0xa6c1a18be1041a 0x93465582710ef6 0x81c16380610f86) (w 0x286401042cb83a6 0x2b720e9c1d30596 0x384431287b715ce 0x184647826b1956)) (q (w 0x145465442cb858e 0x1f0c13587f50596 0x31fa165c2c700c2 0x128c29f8543084e) (w 0xd5c32b882b0376 0xbb40b882f505de 0xda41b38705106e 0x1de4416807d00da))))) (q (q (q (q (w 0x20e40e987c31012 0x2c6c3bd407d82a6 0x1f43fa827704e2 0x1f616582c700c2) (w 0x184418855f0a0d 0x54e03e82cb03a6 0x5c61a1820d1131 0x54c213c55f0505)) (q (w 0x1f40e980611062 0x1f40b882c680fb 0x54e16587a70f86 0x54c14d8d31140d) (w 0x1f0c16587a700fa 0x1861638061105e 0x62203ec9031b35 0x10fc4ec41539b2e))) (q (q (w 0x1f443e287cf02e3 0xb1e45287f683a7 0x2fc22c805b0d59 0x7c6ce8a811336) (w 0xedc0a18183030a 0x4a200fc5410a7e 0x1f1202dc4a50956 0x80c02942cb92fe)) (q (w 0x267424444a586da 0x14562af8ae28957 0x1232211c42311c1 0x1f5a2a8c9891b2e) (w 0x1f7a2bec7ed05f2 0x1d5401242c7858e 0x9612981a70e96 0x941ac8a7b1091)))) (q (q (q (w 0x355c012c36706d2 0x1f42012c0250fee 0xc2c4f345819476 0x1fac58088728b6b) (w 0xd3465981848b6f 0xd9c07f82ef05ea 0x19fa177c18706d2 0x604653833d0696)) (q (w 0xb540a68d008697 0x25c142834b0306 0xbbc1a682f50126 0x2cca142c36706d2) (w 0x5f2177c27104ee 0x81c45d42f588de 0x16f60858cc88697 0x4c409a83cf12bd))) (q (q (w 0x4dc05681348b83 0x136426f86de815b 0xc4418584ae89b3 0x196629a80268c33) (w 0x1a8232ec2610f2d 0xe7449446bf8526 0x17762ee87f48db3 0x1afc0ea47659006)) (q (w 0x210a16ec2dd1222 0x1c123d3c845162a 0x122a3e1c70f03ae 0x114a43fc1d711fa) (w 0x127c2c8446d88da 0x195245dcb41114b 0xd1a236c95508da 0x13140f848d99272)))))))) (q (q (q (q (q (q (q (w 0x169c60c44c585d2 0xda43fe48f58632 0x134404c802491fb 0xbb418a802111fa) (w 0xb7400388f5098a 0x10d2012c2930542 0xe44637878b0a96 0x9413686bf071a)) (q (w 0x1fd429a84ac804b 0x30f454b8a64898b 0x9c4149827704d6 0x16d40ec820e91eb) (w 0x1e0c54b89088b6b 0x28a417288eb17be 0xb8c47485b511ea 0x354c3d745b591ea))) (q (q (w 0x23d42da884d152e 0x2a5c1358bc88b6b 0x1ebe2da81cb109a 0xc44185825d1ac1) (w 0x30f454b8bc89207 0x240c47483110616 0x16d62da88f50f5e 0x18123d7c9810ab9)) (q (w 0x57417248e9852e 0xfcc01048f581de 0x2a5c13585b50fc2 0x1721f9c26b0042) (w 0x1bea2dac1cb193e 0x264046802104be 0x242604686fa9207 0x276c45885e50429)))) (q (q (q (w 0x3264526857501a2 0x85615089b1047e 0x2d32458c31b1181 0x79c5a08007161a) (w 0x23d647a81829183 0x24ea16ec2dd05d1 0xdf411f491d8062 0x2f7c49dc1b1036a)) (q (w 0x331c3fb494d9146 0x20043ff87f51006 0x103c221848892a3 0x35bc2ff8093012e) (w 0x4040b180548bff 0x23409580a90176 0xb741714055934e 0x58e0ef83190153))) (q (q (w 0xcba0efc573185d 0x2443d742dd8586 0xfd618683f48f5f 0x25322dac8b70b69) (w 0x15bc63d494d87be 0x16b63c585ac92ab 0x1c7a217c8d5085d 0x2b14641471f838e)) (q (w 0x1e960e787a492bf 0x2e7a10dc1a90435 0x72404740d781ae 0x262607b8c02811f) (w 0x116a025c38b0095 0x11fc2a8445b86ea 0x110e1ba84428aa3 0x12a202c60d0809))))) (q (q (q (q (w 0x22dc6f9404b8862 0xe541c086708863 0xea1c0c6210b42 0x40c1c2460d8142) (w 0x9940718052870b 0x4ca45bc18b02fe 0x5b4445c07f1116 0xfc1a18345116e)) (q (w 0x26438380210316 0x4344078185134e 0x2bc40c684a482db 0x266e5db8c30916f) (w 0x14d40ca86ab0e9d 0x1c144f686f28d57 0x51435549a98de2 0x291c38346ab934e))) (q (q (w 0x26a24ecc8290e5a 0x6540cd89d90d56 0x1aae1f98535033a 0x15cc43080910cd9) (w 0x2624611466d8aea 0x11aa4c4c77b095e 0xc445ec43ff87fe 0x262459943118616)) (q (w 0x2626046870c88d7 0x26401082631876 0x264010825d0d56 0xbaa4d4cd1104d2) (w 0x2de40058797022e 0x14d43c589e7802a 0x2cdc1a9846a93f7 0xc4430c86d70f36)))) (q (q (q (w 0x9c44bd836d0616 0x18661f985350d56 0xc445f8821508d5 0x1aac4bd836d0616) (w 0x18641f9853504e2 0x309210ac3f311f2 0x93459b868d18fa 0x23546b1430b97e2)) (q (w 0x30ec386830b0623 0x1ee413d897b042a 0x1ee210ac6ab04e2 0x16e413d870d18fa) (w 0x1aac4bd83f3042a 0x2f1c008430b84e2 0x8542dc846b8ba2 0x1aac4bd827107e6))) (q (q (w 0x18641858c248c33 0xfcc10a85b9166e 0xc2e13886ab12f6 0x1b844fd80ab0c8d) (w 0x2a741768be51846 0x2f64185831106da 0x8542dc870d17e2 0xfcc4bd827b04e2)) (q (w 0x2a02055c9a90d56 0x2e9210ac43f09f6 0x2ad44d3430b986a 0x76401043f38e2e) (w 0x18661128ae28b73 0x2646b9826b03a9 0x2ac18a826b0042 0x75604c83fe8157)))))) (q (q (q (q (q (w 0xc5648c8c37064d 0x30dc1b5468d8a6a 0x1ac2d2436b8a6a 0x167c56f406b96da) (w 0x1b865b7846b0d57 0x7dc2f748f98abe 0x7de1fd85d507ee 0x175c235859f084d)) (q (w 0x1282213c38f0146 0x25ee00383ad18ca 0x25ec11849a995c6 0x824bdc24d1352) (w 0xa844bd89a984ce 0xe2c5268427089a 0x28c2eb846b08e6 0x2c3c12a497b871e))) (q (q (w 0x1f1212ac6630a02 0x1f524fdc72d01ea 0x954503c73d01ea 0x83404c8b1d13f6) (w 0x236646c8ae284ab 0x8401385c904aa 0x28c2eb846b00d6 0x109c06b897b15f2)) (q (w 0x11cc1c7838b0a6a 0x181c3088a4d0c92 0x24dc3ea4255889a 0x109e42b887d0e7a) (w 0x1cb442389370f89 0x275442a497b8a02 0x284e3e389d58e5e 0x327409b497b92f6)))) (q (q (q (w 0x128401680330072 0x326c34b402d821a 0x35c013802d0366 0x25ec213402d8a6a) (w 0x150420d8786821b 0xb40868a13084f 0xe3c1c3839315f2 0x184429a87ad04fe)) (q (w 0x954226860708f6 0xe2c52680d70c92 0xd4464b402d88e6 0x215c41d87e10ff2) (w 0x2d746c087f681af 0x360440347878e5a 0x1e1c280873d1226 0x8d2213c42719c6))) (q (q (w 0xeb40198039000e 0x109c013810f0942 0xb405582a101ae 0x11cc1c7838b0a6a) (w 0x1844526827f0f5a 0x192412a844d0c0e 0x35e13087aa805b 0x19241c9810f0992)) (q (w 0xb429a80270f5a 0x2b4104832c884f 0x2b62c68235013e 0x219c3f7801f0ec1) (w 0x7e42488250f32 0x7c48a88ff1ab9 0x62c48c8b211bfa 0x2cfc09b813500a2))))) (q (q (q (q (w 0x3c06780ad03ba 0x9c16b842715f2 0x293413f84730716 0x181c23d85350f5a) (w 0xb43248255089a 0x25bc6988968803f 0x293413f8393021a 0x181c30885350f5a)) (q (w 0x2b600f8649089a 0x5fa086cab51bf5 0x18e0af815b00c6 0x56e010809906d5) (w 0x22f457d82070661 0x109e16b81e71176 0x1e1e4248cd90fdd 0x22ee39183070fd9))) (q (q (w 0x14fc4558cd916b9 0xb43d684270042 0xd8a455c0ad003e 0x140439687df060e) (w 0x8248ac4ad0f0e 0x22ac6718915084e 0x192429a801f015a 0x232a00fc02d0f5a)) (q (w 0x26418a40ad8726 0x8413b87ab1522 0x1eb41c98091015a 0x954303847b0a6a) (w 0x34c00780090c92 0x113400f80ab15f2 0x1d4c0c68178803f 0x1f1c06989d506a6)))) (q (q (q (w 0x2b63f080ab15f2 0x54405688cd0ff1 0x7c42b883b0fc2 0x1eb4526827f0122) (w 0x1134303847b0a6a 0x77406b401f8c92 0xb5c4568697015b 0xb43d683870726)) (q (w 0x35e3248a4d003e 0x776111867d068d 0xea42c880350941 0x167c0ee87aa84ab) (w 0x954456897d0b1a 0x7c15080d70042 0x192452687ad005a 0xe4c1c3844d08e6))) (q (q (w 0x16440568afe803f 0x2cc400f89fd0936 0x23443cb402d8542 0x1e5c2cf8282815b) (w 0xb4598809111a2 0x181c32584a0805b 0x1244301865481af 0x2bfc12e832b01ae)) (q (w 0x2cc419b87970b16 0x45615282a1022a 0x166c283825d08f1 0xcdc3cb8115092e) (w 0xb61508b31005a 0x9c59883370cb9 0x27f208ac535005a 0x68459f835f11a2))))))) (q (q (q (q (w 0x1a5c12f825d1216 0x9c00f809109a2 0x31d20eec7970a6a 0x1e5c0ee88ad11a2) (w 0x4540168b310122 0x14d401680270d56 0x1f1c2ca872e805b 0x6146768744822b)) (q (w 0x16543e2890314f6 0x1c620eec2a10122 0x1cb404c8cef14f6 0x7c075809103ba) (w 0x2cc40f18797054a 0x9c01083a90b22 0xb629a802d05ae 0x18ea0eecbeb0ce5))) (q (q (w 0x8045bc81dd0b36 0x182424d858b0b22 0x7c048802d0c1e 0x126c52e402d9662) (w 0x4745c241dd8c1e 0x162c1008b790b16 0x2ecc1be849b0b22 0x7c048860f03ba)) (q (w 0x363c625411d9662 0x74462f802083bb 0xa9c2c881e383ce 0xb408e849b089e) (w 0xa0e04888d084ab 0x1644326849f05d1 0x161c32b42d78b1a 0x35c2c54315892e)))) (q (w 0xb5c17082db062a 0x229417440d78c0e 0xa0c3cb8da903c2 0x2cc400f80d70c76) (w 0x35e12a8607023a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1094498968695120052),(16,1425454),(18,9298280512273448853643),(19,15033811097),(20,114910240563337),(21,102816283852946),(22,8966158075596008546484),(30,68727597441077),(37,65289521436104438704316561),(39,574469467897426504578755592326),(41,125356406562984),(42,222855504159721390574324170769),(45,123314123386405015691821122),(46,136904701509805),(48,14362787926),(49,8117405149934226931858),(53,1058470169796796585),(54,8120705079),(55,8965991420967171367046),(58,8670987639222433071242),(61,9335174031209676832968),(62,8929278079547182940186),(71,1139513522478555310),(72,16309264599),(74,532372856547274895651708911754),(80,11678122127),(81,129758144512204),(84,1121499123901980838),(85,1581239),(86,9335079442970433708200),(87,83568722632727),(92,16617236399593237087901235419493253126),(98,534854176828936409132123234440),(99,990879889489027212),(105,133605830647955),(107,8966158075596008513716),(108,68915671624570731549229206),(115,8744797146709144993927),(130,118477903405421912725274630),(132,7932973744041330139274),(134,1135035761441079388),(136,8412557572458780344335),(137,16376553667),(138,1008906382290452527),(142,8966158075596008489138),(146,10402586649),(148,15052993570294320398402),(149,180241),(150,1121524411998199942),(151,990911227583766667),(160,15089733908563463725062),(166,14351864159359312551942),(169,963870381855424526),(171,564568668108990981562980106393),(173,1053960522788356252),(174,98410317701146),(177,1121499123834757255),(179,14026547292),(180,5838684185),(181,9003105604190109917365),(182,37887460542353646487780311237611175962),(183,995394484165582994),(184,517972787127312410),(186,1121529913448865973),(187,66497229585940075653529739),(207,3689646088054599073809),(210,579400069269878818038765805655),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,124804368777350),(221,14905419600110310195234),(222,873791246241448070),(223,873793445264703622),(224,873797843311214726),(231,107214464712872),(233,8929278074049624719386),(234,1053968771003842607),(235,56630755123222),(238,102265051545647),(239,130304208887976),(241,15503646887),(246,819750800968704134),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981128999046),(250,3689646088054599073806),(251,1058471271925915828),(255,126455515504777),(261,1368111),(263,8412544060560386654376),(264,112434676557185976996888658),(265,102264245534735),(266,8153978844570387439645),(267,481918149437112331),(268,10994520702001000833034),(269,262473513392659557448776220682),(275,8966176093294126874824),(280,837765199746654346),(281,1053937981860438154),(282,8633913992245169733770),(284,127558852821039),(285,284756435575738605669514952710),(286,1022419930287661190),(287,1094498968359362743),(295,16616688737389691984191060295848968198),(296,59380809293866),(298,8966158075596008743092),(321,139104530129069),(322,3689646088055404552226),(325,7158165463548002771082),(326,11289668611578937106450),(327,139104933011676),(328,8966086009753754329254),(330,968375087236817043),(334,1099011913835520147),(339,837769598330101906),(340,1089971177462849682),(341,1089973376486105234),(344,8486340043502306934831),(346,1121523314097250473),(347,124809670983889),(355,864793393506238520),(357,6715132805171774930966),(366,74962440589999571635273880),(367,1121523315237912727),(371,8966176072400452690054),(375,133053860446322),(378,8117526775161846710412),(388,2028399433919380983149711151349784),(389,102265050603547),(392,1139513522142937256),(393,1121529912375287977),(398,8929093428119875035250),(402,136903694753961),(403,1053944577855815738),(407,9150454355355659141272),(411,1121523315976626345),(412,75264303285685782591512770),(413,8966144558197707735208),(421,139103993200809),(425,1094443435035156509),(426,124806650781864),(433,68723839295544),(437,1053960522788208654),(443,32040297801453765893636102),(448,626472924476840515309997293762),(450,56630687973431),(465,6241755206),(469,117661167575174),(470,126457260597382),(476,1121529912375042229),(480,7416487435122425118868),(482,4543804506497560867060990052827280),(483,1135044011537080521),(486,8597191663976556691608),(492,1139505821601431608),(495,133603213631627),(496,563013182521303127),(497,12175328519691929477130),(498,8120967241),(499,13691871370),(504,1058474020705149137),(505,138550948528252),(506,100617461899411),(507,129758144512209),(508,1121530462734844065),(509,129207784546474),(511,1053968771003842574),(514,8966135554849025515698),(515,8965991420966634496134),(517,11677392921),(529,117269494229780675877683217),(533,8412728724089973784721),(535,1139540462124204226),(536,1121523315976642774),(542,53332421566489),(545,2332724718724998253256490438705158),(547,12470404365078758055954),(548,102158438020457321854566470),(549,12470512453668838203410),(552,117661972979858),(553,133055135768722),(554,133055269986450),(557,2028471242300489109506482273075206),(558,112434676557185976996626482),(562,40212879281571180919325734689263722610),(565,129204697268392),(566,1121529362283692178),(568,12483526678),(570,564568668108990981562980049041),(571,1089973926376087722),(577,436899747497435162),(578,75264192524140601371189414),(586,1058470169796796572),(594,1026926829993549984),(597,16617195864489124568339110882378334214),(598,1008911881928704047),(599,98967590600794),(603,837753097467387918),(605,123314123386405014953541657),(609,76473229105300411766177986),(610,864791739540963375),(612,1040432130579177622),(613,1121515066753458342),(616,8412557569709195894923),(620,76473229087284363452235929),(621,9187505488733100589209),(625,1121523314298642585),(626,1035952721415782575),(627,544999332492271641),(628,75264155680200296123195561),(643,8560329705972183711912),(646,123315045737123898500644930),(650,1094503917570834570),(651,2028478672963555933725056765018140),(652,2515266406971510306941989988876316),(659,8929061901822569136274),(661,6510305357),(662,170157800778008366903696169689291595825158),(663,1089973376687399081),(664,133603213631642),(665,138553297805468),(670,117657945956491),(680,819718360006320198),(684,194620672491619),(685,194621209362531),(686,1099011914909532372),(688,16980541675),(689,16242229475),(690,16242262243),(702,9150449853946866901047),(704,1089971173032910862),(705,1089994264790581329),(706,8597223194669492920498),(708,581901642305997168734142685359),(714,3691372569),(715,13282200732404309229640),(716,138550948364302),(722,1058448728514699406),(726,1117022465396703432),(728,1269777),(730,1121529913382019245),(731,8929278076250459856934),(732,100616656707630),(733,73450914551752539801723033),(734,824242854582894678),(736,4624936620792319960538468557439124),(738,7158178969948368552070),(743,1058448728111038479),(744,1058444880022667402),(750,7896071217903967928342),(753,58639802162356030840946826),(754,1121496924475957398),(761,563016481593196636),(767,1282428977981055136912677754346740860418539549),(770,824258249557745814),(774,59848248285541806252294279),(778,544998782736703544),(780,1058470169796780170),(781,106114616868880),(782,1139540463869247713),(783,564568668109027014758045581457),(794,1135043461982863540),(795,1117027414004367540),(796,1135041812513849524),(797,1135043461982617780),(799,6899604764352240640087),(812,14429831321),(816,1058470169796796555),(820,9335110972568355045570),(822,139103590604914),(827,14351864145614343323654),(828,563016481592983602),(829,14499438098204019736582),(830,1269807),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617277192009961460531234),(835,10220333918252827754502),(836,73450914538226897512505494),(837,1058470169796780186),(838,9298212973672402223118),(839,1237006),(840,1425434),(841,864786797443743888),(842,3187043),(844,222108463186019),(845,247606446115881703097323814922),(846,1515585),(848,125356406628527),(851,1103480874954039442),(852,9150404784419448447030),(854,2028448957264014187361744988487686),(855,517970588104065111),(856,16980467932),(857,3285353),(858,14942313105852063088706),(859,1171478),(860,129207784399023),(862,1040455771018903687),(863,1026923531660058799),(865,563016481593065532),(867,5436432410),(868,409875400349663254),(869,1035908187906162790),(873,50033618018359),(874,1089951383434608754),(875,810742502202245148),(876,517970588104056854),(878,129205167038618),(879,76473229087284363116740802),(880,1058472921193152687),(881,127008761258150),(882,50031470288921),(885,1053922586415644778),(886,15705358563),(887,1090000867430719627),(891,8560307181377647337536),(892,136904298537113),(902,810742502202146832),(910,56523075042764573104979992),(911,76473229073766416872128681),(928,409875400350056518),(929,1040432681274515591),(945,109408387129442),(946,8929188007554702639126),(948,819735405792378934),(950,16980582593),(952,864790096045736000),(954,8523350641186648252554),(955,481941791085092944),(957,963869287847886934),(959,517963990765748250),(961,1008886590141939808),(963,138550948364335),(965,1876176),(967,15033966745),(969,1135035756072149085),(971,1026919683100868776),(973,1135006073687965820),(975,136904768684201),(978,8412526041763293757582),(979,8929278037766815039538),(983,134156727894237),(984,900812295659192457),(985,9298276040561604960416),(987,1121529911972421813),(988,1581102),(993,8486466123397393989648),(1004,9187505471138766872729),(1006,9150548933144977547322),(1035,50033618018329),(1037,1089973926577488042),(1078,1062978718232076302),(1087,1089997559567147030),(1088,3154460689),(1089,9150621011629736509529),(1090,6107389974),(1091,102816283287577),(1092,1094503917638443206),(1093,310373245569466249669661114908320040329352),(1094,824256599686439062),(1095,100617260703894),(1096,1094503914618134703),(1097,100615380738099),(1098,1026940026280878283),(1099,1058448728514674830),(1100,56628540203050),(1101,139104865894573),(1102,93469629595694),(1103,1139547609419407541),(1104,828762948495417479),(1105,133603213631658),(1107,15839617219),(1108,6107389966),(1111,544971292731129894),(1112,1121523865665069209),(1113,12550815758),(1114,3691192334),(1115,1026926829389455513),(1116,1135043455740936289),(1117,9150422813657874776121),(1118,1044962122311065775),(1119,1121523864993988761),(1120,69823804974938738677637293),(1121,134702456807590),(1122,48384350666807),(1123,1116998270368276496),(1124,963850593868234838),(1127,9335079445721964413122),(1128,16980345005),(1129,117659959230487),(1130,2072805),(1131,16980418780),(1132,129207784399018),(1133,1040432131183337622),(1134,1121530462063755417),(1135,9150593972441799458873),(1136,14315123807345938333762),(1137,1116998272919207993),(1138,58639802166859630468505734),(1139,1139547611231617208),(1140,1094475326912929942),(1141,12550815883),(1142,8486466149785136529422),(1143,1139547611231699122),(1144,1094504467595583658),(1145,1139547611231748312),(1146,828762940777127962),(1147,123708011618457),(1148,1094503917570916527),(1149,1040432130981970062),(1150,15369502776),(1151,1134992872366907451),(1152,8389140509),(1154,15839289450),(1155,15503745190),(1156,100065222246415),(1157,116560246309013),(1158,123155772080155),(1159,16309330130),(1160,16711983288),(1161,9298275989428407902297),(1163,1044962122311319752),(1164,138553498763357),(1165,1121523315976618184),(1166,1094477526070321287),(1167,30790016974873),(1168,102816753819802),(1169,50583642456093),(1170,1026944424327389378),(1171,963856092365185052),(1172,517963990765715478),(1173,544999333096259609),(1174,9150639008432972570679),(1175,1116998270905163831),(1176,9187451429043555442842),(1177,564568667961417026774280437917),(1178,1116976276511858743),(1179,544999333096251417),(1180,129207784136843),(1181,73449143448125039587704966),(1182,16980344949),(1183,139104597401820),(1184,139103993028781),(1185,1117027414004408500),(1186,139102986346675),(1187,1139477232688496696),(1188,517946946456313882),(1189,486447589735489583),(1190,1094477526070386822),(1191,16980344941),(1192,73148646198857136064692274),(1193,463901551636135983),(1194,16309330134),(1195,73450582433781526690152601),(1196,9187451394952519974969),(1197,1094503917570973871),(1198,7084252354570109820987),(1199,1044962122311319761),(1200,1135012665723953216),(1201,9187505493132019597506),(1202,1116998273120706712),(1203,8707727987383959380032),(1205,544999332425170969),(1206,8634112159971199967296),(1207,1117015863091495002),(1208,73450729886136376067539078),(1209,8486326530506415587462),(1210,9298280542513307254996),(1211,1094477526070509718),(1212,1094477526070542490),(1215,517963990832963606),(1216,133605831188693),(1217,1121530462063894697),(1218,136905573990569),(1219,1135035764461666505),(1220,810742502202146831),(1221,563016481593032760),(1222,563003285842837578),(1223,247615514018863101733507317766),(1224,2535600812172468987102537921609757),(1225,1134992876326576175),(1226,1099011915513651410),(1227,68723839270941),(1228,106115221397657),(1229,76473745663676270960492713),(1230,2028466291749516060052333485178886),(1231,8412728726838417309849),(1232,8120705049),(1233,58830046847005),(1234,134702725243050),(1235,213009),(1236,1384494),(1237,563003285842771994),(1238,96218677321870),(1239,385050),(1240,1099011914909311159),(1241,1139543762403983561),(1242,68725987016733),(1243,109413756493959),(1244,1121523865061089449),(1245,1094477526137757862),(1246,626472924513743009007202222264),(1247,73450139590326567721721994),(1248,8486331036855090659496),(1249,11207565354),(1250,98410049232918),(1251,56630755123282),(1252,623996742166823858302160109778),(1253,6107144214),(1254,5838921754),(1255,127008761110697),(1256,100616656699542),(1257,63227757641747),(1259,14831853656),(1260,117657945899098),(1261,116010826260627),(1262,391858802280054798),(1263,1121523315976634537),(1264,133603213615131),(1265,1121529913046130869),(1266,47832514355250),(1267,68916667748755110045745304),(1268,9187505488733838868674),(1269,1094498968627798197),(1270,50033617772569),(1271,2542591241326583023667394529524868770463596680),(1272,68725987041360),(1273,14563418204),(1274,1139532215182966941),(1275,517963990832963609),(1276,1121529911972389045),(1277,100065759412247),(1278,9298276039463033012434),(1279,517972787999858775),(1280,1139547609419415733),(1281,139104933011692),(1282,68725987041368),(1283,1135007171857055767),(1284,5369315345),(1285,6510166033),(1286,73752592536779443454320793),(1287,56630687957006),(1288,114907354505307),(1289,9150593966942228054066),(1290,136903694672041),(1291,1139544312227045589),(1293,1026923531458642074),(1294,48384350699527),(1295,14026547288),(1296,139104060317793),(1297,1062978719844114637),(1298,106114214764697),(1299,6107144209),(1300,101167352135815),(1301,58829979664443),(1302,1139540460647653546),(1303,35738087784477),(1304,15089828501748159987722),(1305,58830046847058),(1306,58830046847035),(1307,1171482),(1308,16980345037),(1309,5838921742),(1311,139104530170037),(1312,1269782),(1313,116005658124347),(1314,282270278373146871828672757766),(1316,50033617985565),(1318,133605831123122),(1319,1121529913382019285),(1320,68725584314397),(1322,2028456387322249135360833805762570),(1323,68726658129949),(1324,1094504467595583690),(1325,9150404801464227528795),(1328,12953321529),(1329,12507189738243388162054),(1331,116004383023126),(1334,9335174018565091754189),(1335,16711876777),(1336,30226503194151745571012630),(1339,3691200537),(1340,517964540790104090),(1341,6107144206),(1342,517964540790104093),(1343,1135044011537137865),(1345,102816082509963),(1346,98414076256338),(1348,842257796472168470),(1349,1058448728716075162),(1350,563016480385097753),(1353,1094503917571096746),(1354,2028466291749552949036331521163270),(1356,139103993299117),(1357,247615514129584100224161562647),(1359,66498742309027761852973196),(1360,58830046847002),(1361,1121523865061171353),(1363,110016824859400576166346795),(1364,102815746990219),(1365,1139531660124684344),(1366,6510313489),(1368,517972787127312443),(1370,138550948364315),(1371,66526963793945),(1372,8389140539),(1373,127008761372873),(1374,15089733908562725429258),(1375,15089733922307694616582),(1376,139104932823221),(1377,139103993299149),(1378,15571148995),(1381,842273746773524627),(1382,8634085085595334041626),(1383,14942272563556993163270),(1384,1022435325195247754),(1385,102816619602074),(1386,8412728729037172129949),(1387,819754099772031030),(1388,129205167055002),(1389,1094503917571219669),(1390,119311374639250),(1392,58830449500202),(1393,129207784259722),(1394,106115020095641),(1395,134156727574675),(1396,8117409665079062012051),(1398,12550750355),(1400,106115020071065),(1401,67707852753721205614714937),(1402,11207565326),(1403,6912663599),(1404,8966135548799832473746),(1405,1040432681274695830),(1406,7158124910807975280774),(1407,8523413684433464967302),(1408,58827831894054),(1409,4362559517),(1411,4280162589091381600311),(1413,1139547061408858291),(1415,8486511180284925698087),(1416,136904701657254),(1417,7158178974896976445586),(1420,136905037054153),(1422,385046),(1425,48384350765111),(1426,66496823735047507567280266),(1427,5369315375),(1429,9187577560622870315190),(1430,129207784284330),(1431,129207784399021),(1432,133606166798551),(1433,1089970077414260850),(1434,1026926829993582734),(1435,837768498281513018),(1436,833234658661392472),(1438,9298276039463032791218),(1440,1040455773099180166),(1441,1094503917571063974),(1442,1035945574924869696),(1443,1094503917638443174),(1444,123709286932626),(1445,121510397894802),(1446,6862977020473640075402),(1448,102816082665626),(1449,102816753819818),(1450,1058470170803527819),(1453,9150287705671201398812),(1454,1116976276981891161),(1455,58829979648070),(1456,58829979648014),(1457,968374537145409671),(1458,6510280721),(1460,12550774938),(1461,247615514129579596624601300998),(1462,1058470169796796554),(1463,129207784300717),(1464,134702725243019),(1465,65289410719586457463455889),(1466,1135035764461805769),(1467,977399328988913830),(1468,1026919682631073959),(1470,1094503917571219657),(1471,963886882651439303),(1472,1035929081647349934),(1473,56221839824645732097507474),(1475,4362526745),(1476,517972787932479526),(1477,9150422813659485626426),(1478,9150548930945954291766),(1479,66800235601394356569202717),(1480,1103514962096447634),(1482,1135035757280059467),(1483,1094492919233421465),(1484,8965680623108684783675),(1486,8929061902373466005673),(1488,76472675432724834878128272),(1491,3154329622),(1494,9335079442971776008373),(1495,136902150955161),(1496,102265050841115),(1497,9298276039463032750258),(1498,73146875099735434166681735),(1501,100609676402705),(1502,1134986279256858705),(1503,702640713217220636),(1504,14027415690),(1506,4381495706021814894946548746158214),(1507,1925349),(1509,1135033558256771143),(1510,101167351849095),(1511,517972787932651562),(1513,1121523862846480534),(1514,1094475876803190950),(1516,1116991675178483832),(1517,8929233055646141317142),(1519,12550594707),(1520,1053945129088696492),(1521,968375087236792473),(1523,522480785270988887),(1524,1139547061408399533),(1526,1000293334364073782189368819741),(1527,8966153550553824026798),(1528,124806650757288),(1529,8412557571359201657000),(1530,9150593969141251276858),(1531,1116978477884440669),(1532,5368848396),(1533,9150675031733708955702),(1535,123615100178949695544115210),(1536,1094477526137757831),(1537,4464630029828476837910),(1539,136903225057464),(1540,9335169496821240537242),(1544,37480131907821365445066780),(1545,129205704016046),(1546,977364692157743238),(1547,56631426211878),(1548,9298280542513306992820),(1549,517946396499173398),(1553,810742502202212376),(1554,1053941280395296874),(1555,824254950418882710),(1556,6107389969),(1557,102816082665619),(1558,1026919682631098536),(1560,1139547611231748280),(1561,828762948898177171),(1562,10469466139),(1563,10469466126),(1564,8966144543353965183130),(1566,1008905284121591904),(1567,66498447125093785481150608),(1569,963872585039691799),(1571,8633895931661399801870),(1572,1089954680358494234),(1574,1089956881395236911),(1577,1135009370880311383),(1578,13087752347),(1579,4966629423),(1580,56630687907887),(1581,47832514355238),(1584,35738154885145),(1585,1103488573884522677),(1586,1237039),(1587,1035891142120103958),(1588,8523422700428678496424),(1589,14942159963120948363279),(1590,8265006121920630620216),(1591,16711983320),(1593,8634040080387332194393),(1594,138555110088899),(1595,1099011913835569335),(1596,3154329617),(1600,6863017558368784269427),(1602,102816284008587),(1603,7896048723000072126550),(1604,14362820694),(1605,8560329705972183711911),(1606,1121530462734844057),(1608,12415672380),(1609,1013428677374115933),(1610,53332421509149),(1612,1094498968627724434),(1614,68915671633582329186009230),(1616,117659959230478),(1617,123708011643037),(1618,1121529912375124149),(1619,14351864157160289263626),(1623,123157785346095),(1624,7158178974346951868550),(1626,10133651470),(1627,64684246648835860362362935),(1630,9003105606937009897652),(1631,3154460710),(1632,8966176092743229816966),(1633,15772237997),(1635,4243233078744281964594),(1638,133050571571215),(1639,91816201084998),(1641,8117382631936224346265),(1644,6107389999),(1646,12953428014),(1647,9150404801458388541468),(1648,4612231017210325950514),(1649,1135043453593067613),(1650,1062978718367301770),(1651,12550815766),(1652,5838921775),(1656,15089733908563262324742),(1657,522480784801194034),(1658,1237018),(1659,5839020054),(1660,282270278373146871828672798730),(1661,1425430),(1663,1121530459982667868),(1665,102815948292142),(1666,222849156487367541195838472207),(1667,1135030261869453392),(1668,53332153016342),(1669,12550815895),(1670,1134986279256858716),(1672,1425423),(1673,544983388030165042),(1675,123154966773782),(1676,68725987041297),(1677,50583642447931),(1679,117659959410840),(1681,5838856217),(1682,100617059377302),(1683,1139547609419391129),(1684,9335174031210079502548),(1686,8412557569709464420508),(1687,9335079442972581363906),(1688,125356406628497),(1689,1139541007517171728),(1690,757657087291571744494617780242),(1691,1237009),(1695,9150404794861318774800),(1696,66524816048183),(1697,7158165463545855164550),(1698,136349106503695),(1699,968376736571383955),(1701,1135012665723846720),(1702,1425563),(1703,1134986277444886544),(1704,134702188167317),(1706,119305401016349),(1709,134702725242907),(1711,58830382391313),(1712,8412557569709867106472),(1715,102814672347150),(1716,9298280538115193675984),(1718,1094492919300546707),(1719,123314123386407213708361757),(1720,819740900195745806),(1723,68915671624570731414888598),(1724,3959660558),(1725,8929174493463661822102),(1726,47832715681821),(1727,8928908745346887721017),(1730,100609676402702),(1731,8121000024),(1732,5792971277609987088524),(1733,824241199543345166),(1734,12483674268),(1736,100615380738087),(1737,105557411717167),(1738,136904701575352),(1739,117659958722583),(1744,1237135),(1745,824194469963718682),(1746,8117346603139205382289),(1747,10470252679),(1749,6899861494274374975636),(1750,4381530368342877992106098368331910),(1753,1103507265045233832),(1754,837769592356388891),(1755,73148646198845033249505318),(1756,4381495706021261492624337325392006),(1758,133052651946000),(1759,9335079442970366541992),(1760,12281454639),(1761,69823878640316193571020950),(1762,10402054158),(1763,12282347585),(1765,136903694557337),(1766,106109382393946),(1767,1121529912375025817),(1768,1035930174715650106),(1769,14832722058),(1770,544999332425244697),(1771,1062978719844114635),(1773,7969817691493806317718),(1777,136904701509741),(1778,1094498968694833299),(1779,1094498968694874259),(1780,136904567431383),(1781,128108541304966),(1783,112160656171146),(1784,1121522214183026840),(1786,133603750527158),(1787,534854175943384603354314457224),(1788,139103993348300),(1791,85771570872346),(1792,9664159766),(1793,50583642456123),(1795,3691192337),(1796,105561505611835),(1798,50031738937369),(1800,1121529913381945525),(1802,15033639057),(1803,102266325909520),(1804,12080783450),(1811,11744788496),(1813,76473745618638075261067458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084366 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c0488abb1a5d 0xb406b8df51662 0x2c4413081ec85af 0xb5c4fe83370f2e) (w 0x95406b8af90012 0x7c598802d023a 0x213c44c87c6805b 0x1cbc70687e081af)) (q (w 0x3b208ec83b0f8e 0x16fa076cd511bca 0x61212ac40907fa 0x18ea16bcc371762) (w 0x379c4d8893b02c6 0x106c61f8d0685b7 0x35c02583d30346 0xe544f48045074e))) (q (q (w 0x2400680eb04ee 0x14d4013802d0122 0x8c416d820d0042 0x11ac2d3801f15c6) (w 0x2f1c0fb80a30bae 0x1da444c86ca808b 0x113c152860e862b 0x35c02588b8854b)) (q (w 0xe544fe83a70922 0xa9418a800d008a 0x2b8c118820d05b6 0x175c235802d003e) (w 0x9c5e381f70146 0x772022c0210a6a 0x126c13b804b078a 0x11ac0488af90922)))) (q (q (q (w 0xe5401080a30bae 0x3ac5e381f70026 0x14d4013801f001e 0x77206bc045045e) (w 0x776248849b0096 0x7744fe89e91371 0x8bc03280d702fa 0x3ac49c80210122)) (q (w 0x16a429a8027001e 0x7c0228013072a 0x7dc05185d708d6 0x106c20a4065978e) (w 0x126c0258099009e 0x14d401380210922 0x7c00983950b52 0x7dc05185d708d6))) (q (q (w 0x1942e383d5178e 0x1e7a027c045000e 0x16a402789fd13d2 0x7c0228013072a) (w 0x7dc05185d708d6 0x175c2358267178e 0x1165e381f70146 0xc6450a81fb16ed)) (q (w 0x1960fd89d0809f 0x13e02789fd093a 0x13a06bc291047d 0x18c0bc404f803e) (w 0x2640bf836a83bb 0x91c13980210346 0x2ac048853504c2 0x2cdc55c8770845f))))) (q (q (q (q (w 0x3ac11742918f36 0x8be29a8261004e 0xa420afc06902bd 0x2ac022801f045e) (w 0x35c148c04f1bce 0x8d410f825a81af 0x56e0ad868d010a 0x7941068cbf0041)) (q (w 0x13440d788a3043f 0x32140f8423583a2 0xdf411a81591b4e 0xa8411f85310aea) (w 0x13c06b82911362 0x7ba027c02d1bce 0x70c027802d04c2 0x7be4fd818681af))) (q (q (w 0x56e06b804502b5 0x27e004800f013d 0x7c607580c91bc9 0x68c0bc80d300c5) (w 0x7c4138815b0122 0x7c29a8261004e 0x56e5b4806384e6 0x8d60e584a5068d)) (q (w 0x96a148c1450e89 0x21404c8021043a 0x2e5442442db830a 0x56c09e82da862b) (w 0x9a031c06301ae 0xe8429640d784c2 0x1df4406883d1082 0x27c420b80bb0766)))) (q (q (q (w 0x2344d3812b16ca 0x56c6a7854082b7 0xc54505871682b7 0x1094133870c85b7) (w 0x30f20adc2db02b6 0x114016815b04ce 0xb6e29a802700c6 0x9a19bc2651879)) (q (w 0x183a1afc53504ca 0x263421b890f0f2e 0x30943cd84af07b6 0x9c16d833706be) (w 0xb6e03180450a6a 0x10dc042890f0f49 0x2c744c681870042 0x12bc61180f507b6))) (q (q (w 0xd7e56b8c250f36 0xe9e57b85950e69 0x18c16d827906bd 0x1bea1afc045009e) (w 0xff63e287d51a32 0xff41d3815b0041 0x13c022802d06be 0x82022c2db00c6)) (q (w 0x4ac58e8709066e 0x1143e3872f01ea 0x18c027853505b6 0x2cdc5218af8808b) (w 0x13e6128015095e 0x1fb2031c94f1295 0x18c39187bb126e 0x18e13380270042)))))) (q (q (q (q (q (w 0x1cdc0adc267004d 0x18c3e78875126e 0x24dc0ad872c80c7 0x14d403187c5108e) (w 0x2c3c58040638122 0x21443f082670042 0x19b429a804f00c6 0x11465e86210be2)) (q (w 0x11404888d1005a 0x379c00f822e809f 0x2ac198820e80c7 0x7c45d0836a845f) (w 0x43c01081a30132 0x244032826704f2 0x14d40558045003e 0x16f417542db80c6))) (q (q (w 0x2de43cb8011045e 0x114336847f05b6 0x8be02780630be2 0x188403d89830f2d) (w 0x13c031822f11de 0x114336801f0122 0x114048893d0be2 0x18e0488670809f)) (q (w 0x22143fb407b808a 0xb6e1b387d7045f 0x14d4013810f184d 0xd7e2be87ba866f) (w 0x34920fbc1f71bf1 0x3364442802101de 0x821b5c83b0fc2 0x7dc02743a79a4a)))) (q (q (q (w 0x13e02285f10cda 0x1140fbc091051d 0x56403489ac87fb 0x2740d040698692) (w 0x76c020803b0266 0x3b40348229037a 0xdf402782a5003e 0x1ec301849b093a)) (q (w 0xea034c535004e 0x76c020813d146e 0xdf40348407068a 0x14d4013849b093a) (w 0xee03d8603009e 0xa9401d8a250055 0xee03d8603009e 0x10602782a50055))) (q (q (w 0x177c1ca804b0789 0x1832025c6730386 0x64413181fb040a 0x23ac0de804b065e) (w 0x14d401d81f10082 0x114336801f0122 0xff402782a50be2 0x180c24d849d06fa)) (q (w 0x22344bb401f80f6 0x127403d8603003e 0x254c390401f809e 0x24ac3e9403b8e6a) (w 0x284c471803b123e 0x99c01dc02104ee 0x1844307827f0a6a 0xff4027823f0c0e))))) (q (q (q (q (w 0x14d40ad801f005a 0x99c013803a803f 0x181c11f827f0c22 0x14d400f84910c1e) (w 0x7e1fe804f005a 0x7c05680530685 0x17c4022866d009e 0x35341a3401f8122)) (q (w 0xb600f8bf104c2 0xee2a189f116b9 0x7c2b780530059 0x1c4451a86fc805b) (w 0x2ef45044041955a 0x1e4c2808d4f07b6 0x9745f840418082 0x27ec58e4045803e))) (q (q (w 0x22a425b87ba8097 0x26402580ab009f 0x11401380210156 0x211a022c02d0a6a) (w 0x35c5f840699a82 0x7ba03dc535003e 0x10604c8caf0082 0x2b615888a90095)) (q (w 0x264056855f0081 0xb400f83550042 0x12a020c53500f6 0x1cba025c099009e) (w 0x3182056c7c7116a 0x97c5f840d786a2 0x13a020c01f0082 0x12c01040ed8132)))) (q (q (q (w 0x10603d802d0082 0x264205804f0e59 0x33643dd404b8042 0xf62025c04b0f8a) (w 0x38343e9404f897e 0x13e02787ed108e 0x1c94390806d0e75 0xa3c471804f02b7)) (q (w 0x1ec020801f17e2 0x474048802d008a 0x106016853500f6 0x234010825f0e2d) (w 0x9cc5de404f8132 0x1ee55c804f082a 0x1ee03d8ab910ad 0x131408ec2610041))) (q (q (w 0x330c1ea807b037b 0x76e13986fc80f7 0x1f7a0f7c541084a 0x7ba0f8c8491c12) (w 0x1ec3f087ef0a02 0xa0c29a847f03e2 0x2ae40de407b8dda 0x357c0ed41bd88fe)) (q (w 0x157c0de87df0fd2 0x6f43c3811c837b 0x6f4657811c837b 0x10429a828300f6) (w 0x7c5f8802d008a 0x1062638312805b 0x1fdc37f8c290fad 0x1ee6a587f8808b))))))) (q (q (q (q (q (q (w 0xb208ec13d15b1 0xec48941bd84ce 0x27c4503403b8a86 0x22a45ae41db93f6) (w 0x180449f803a83df 0x157c5f78b8106d6 0x61a0f8c203004e 0x7c4358811503b6)) (q (w 0x7c01680910132 0x6f40108535004e 0x17bc44a886c83e3 0x195c04c89e90baa) (w 0x7c2b7837f0406 0x8401680410b4e 0x192020c1f1037a 0xb40de802118ca))) (q (q (w 0x8a610385ee83e3 0x128c44187630941 0x3bc4fd8a07140a 0xe5408a844d163a) (w 0xdfc2c985a70b52 0x842af856f0aaa 0xd2c29a81bd004e 0x8a40f885d5003e)) (q (w 0xa0e01680410836 0x195a08ac8b90229 0x80c13c811513d2 0x8a42ea81f10506) (w 0xdfc020841b0696 0x8400f802d0ade 0x10629a81bd004e 0x45601682671a21)))) (q (q (q (w 0x125c6ca88b90159 0x80c0fd82790b1e 0x19c2056c5350b3e 0x9c05688b30c02) (w 0x99c04881f10a6a 0xb4020801f0dda 0x14d4013804b022a 0x7c401682670042)) (q (w 0xb62e78186803f 0xb0404c8dc502f1 0x644134836d0042 0x10403687f88083) (w 0x3d43728d170ea6 0x9b468b40418e5e 0x6144f087e08097 0xfc44540ad86c6))) (q (q (w 0x734048840702fe 0x7c0718535004e 0xd8c3f041158316 0x3bc3fc8813022a) (w 0x1f1c02080270096 0x20ec6368091003e 0x2b2025c53510ae 0x237c0258709011a)) (q (w 0x215c42a801f0ff2 0x22443f0404b8a6a 0x2434550835310a2 0x12c57889190ea6) (w 0x2443e38041004e 0x20ec42b8855003e 0x79404a40418a6a 0x228c1ef806f0042))))) (q (q (q (q (w 0xd8c05687e10132 0x1fe414b881318da 0xc1c29a801f0156 0x2ac5cb87f90e5e) (w 0x215400f88570082 0x7c0488a3f0a6a 0x61c0a78cf88083 0x3d4706818305aa)) (q (w 0xc843e3872f0097 0x124432a83b905da 0x204415685f10c16 0x20ec020801f0c4a) (w 0x383439740958a6a 0xaec3f087c711ba 0x189404a829b052e 0x7c29a883b0082))) (q (q (w 0x256338887c8083 0x2b6312862910f9 0x272c38b81910ec1 0xdb455a80f5134e) (w 0x124426a87b70e7a 0x329418f88490faa 0x12a0dec01f03ee 0x212415685f105fa)) (q (w 0x9a438b41f1904a 0x9c5788919155a 0x19c43ea81f10e7a 0x24429a81bd012a) (w 0x343204ac041003e 0x6f657881971232 0x6f439e891309cd 0x18a405687d506da)))) (q (q (q (w 0x25430886250586 0x256020801f0a6a 0x6f613d865b1171 0x10429a878f0c4a) (w 0x38020f8c01f012a 0x27ec3ef89190322 0x1edc1b68a050a7e 0x329418f84a30922)) (q (w 0x10400f8535037a 0x1020dec0950cb6 0x7c57889191b9a 0xaa141c5350cb6) (w 0x26aa152c29b15ce 0x11c416b8181081a 0x246402082830a82 0x14d457882a50cb6))) (q (q (w 0x7c40de8095003e 0x6f6227802a812b 0x38520f8c29b0c16 0x126409d42838a6a) (w 0x127409c42a58262 0xb1415e860b0922 0x1bf2152c01f054a 0x10945df86ff1606)) (q (w 0x25402082b18a82 0x7c4189c5351232 0x7c6141801f00c6 0x2409a84d300a1) (w 0x2dc44d2802b0212 0xac416282bf038a 0x18943148c751232 0x10400f82a503e2)))))) (q (q (q (q (q (w 0x25429a82830342 0x182c0de831283e3 0x7c416182bb00c6 0xa72031c01f0506) (w 0x1c920dec01f089e 0x2d6c4cb8a5b097e 0x25bc471853f1226 0x246403180950082)) (q (w 0x7c0488a3f0a6a 0x1244648865483e3 0x7c400f86250c16 0xa0c15d8cfe8507) (w 0x246400f86250082 0xa0e29a81f103ee 0x23fc3a383590fdd 0xa7414d802a853b))) (q (q (w 0x18940de81f70506 0x1d220f8c01f03e2 0x1ef43fb87250dca 0x18e04a806303e2) (w 0x1cb44fd82f705a1 0x1a20f8c7c50fee 0x1f7c0f8835111ba 0x7c63e287f71092)) (q (w 0x7de3ea8b990f75 0x140468d4283915e 0x1ee40387d700f6 0xa0c43e8b990fd9) (w 0x29dc39e428380f6 0x128c50287d5156a 0x7c414188dd0caa 0x28fc04a80410a6a)))) (q (q (q (w 0xa6c15f827f0122 0x1fb20f8c01f0576 0x1954141c06d1572 0xafc15d8a050946) (w 0x7c51f829b00f6 0x14d402080950122 0x219c14287ee854b 0x7c40d382a5104a)) (q (w 0x7c51f829b00f6 0x25429a80410122 0x28fc14d807b03ee 0x10404a8091003e) (w 0x1a43e2407b8a6a 0x2374630872c80d3 0x21243ef835100d2 0x25403d87c50fee))) (q (q (w 0xa6c15f8091147e 0x27ea03dc01f0576 0x61420689ab02da 0x5b427b884882db) (w 0x6140c18541081a 0x7c64d0873c82db 0x353c08a89fb0a02 0x338c0c180ef134e)) (q (w 0x23ac63a81c102da 0x1ec1a2813d02aa 0x7c0318a3f039a 0x5b44b080410122) (w 0x4f40208095039a 0x24451f8c750382 0x7c1a2815511d6 0x13e208ac06300f6))))) (q (q (q (q (w 0x60c4fd81db0d8e 0x10dc24886550642 0x4f408a86250f6e 0x24451f807b068a) (w 0x77208ac01f0082 0x23841f280ad037a 0x353c65380e30316 0x60c4d380930e7a)) (q (w 0x2ad43f785991c1a 0x1f54412879910ce 0x45428084fd09fe 0x24400f8063147e) (w 0x237439640638082 0x1a463082ed0c4a 0x21243ef835106c6 0x24451f87c50fee))) (q (q (w 0x1a608a801f012a 0x10dc70184251c2d 0x1fba056c5410c16 0x346c3eb87bb0506) (w 0x820aac5410c4a 0x554056802701da 0x28fc03d806900c6 0x7c02080950122)) (q (w 0x1ba031c1150a6a 0x7240e280d9043e 0xbac0e8837d039a 0x7c0318297093a) (w 0x1ee0f7853e80d3 0x26404ac26d0041 0x2e5c5fa807b015b 0x18c00f84910772)))) (q (q (q (w 0x7c203dc0410a6a 0xec29d86470cbe 0x2e5c03d8ce306ca 0xb94161867105da) (w 0xee40488297093a 0x104031801f0922 0x201454687248077 0x10401d87f7100e)) (q (w 0x12441dc80ab172e 0x127417282c30ce2 0x24400f8063052e 0x7740d180690077) (w 0x2e5c055853500d2 0x127417282c1089e 0x24400f8063052e 0xac01d88b880d3))) (q (q (w 0xb94161867100d2 0x124424e844f0772 0x2e5c14b80410122 0x5f201dc063003e) (w 0x22e423880791482 0xb9458980ef15a2 0xb143148c751ada 0x182c4fc860f0586)) (q (w 0x18c14b8b970076 0x7e048801f0082 0x171a01dc2b317d9 0x1bfa020c5bf03be) (w 0x664031c749144e 0x375c2df4069831e 0x22846a140798aa6 0x1f3203dc30d07ea)))))))) (q (q (q (q (q (q (q (w 0x13406240918206 0x4564b1865681db 0x55631289e31655 0x2420b6c593199d) (w 0x6f62458489073a 0x14320edc1d70ffd 0x77e29f85430842 0x9420f7cc0100dd)) (q (w 0xc6c64641f1841a 0x87e469847083ef 0xc8c4cf80ed119d 0x147429281c5038e) (w 0x14d440540ed8a42 0xa0c21f8a328507 0xe544078821103a 0x147427d81cb0b42))) (q (q (w 0x92450188d10a42 0xa0c4ff8818854b 0xac62c98821103a 0x4f40a383470fd1) (w 0xa941588e2a8567 0x72c46882491406 0x16842b1861c854b 0xa942e1837b119e)) (q (w 0x92450182410396 0x170c43942a591a2 0x51c27b83d507b6 0x1d7442284fb0482) (w 0x92450188d10a4a 0x200c34e8656828f 0xac405584768563 0x280c12081470fd6)))) (q (q (q (w 0x1f120a3c2a50492 0x324432b42b19afa 0x23445c7834f054a 0x1d44583874485a3) (w 0x1844468852505a2 0x1c62168c2a50ca2 0x23442928751102e 0xb4615282d11162)) (q (w 0x854189c3690fed 0x1db432b82ed05a2 0x8564688147054a 0x1f7c3968125068d) (w 0x49615288b10482 0xf541ed85c30565 0x492159c4f509e6 0x49646884fb14fa))) (q (q (w 0xd0c168c43f1509 0x90409287470ea2 0xa9432886110a4a 0x11dc3a3412591a2) (w 0x10fc27d82b2863f 0x14941248a03063e 0xace092824111a2 0x49415984770fbd)) (q (w 0x280c1208147042a 0xda43fa41478492 0x195c17680610156 0x51e29a82a5028e) (w 0x226a02ac05506cd 0x14c46bb8845024a 0x3bc6cb813d1bb6 0xb5c61b8187030a))))) (q (q (q (q (w 0x20a42a285490a4a 0xaa092c83f0a6a 0x31409d890b01be 0x4960468124842b) (w 0xbb41a782150fbd 0x1fdc3a8836906ce 0x233c09287070092 0x1474292883f101e)) (q (w 0x4ca092c5450a92 0xaa152c1390582 0x259c27b42b397be 0x1d1c4908a1a8583) (w 0x80c09e814502a2 0x152465a82a485af 0xb0218fc0850a8a 0x14c1b487710492))) (q (q (w 0x13ec10182d7063e 0xbb41c681250a4a 0x37dc18681188583 0x37bc003800f0022) (w 0xb0405a8203048e 0x148428e85250a6a 0xe342a285490a8e 0xe5c49485b68583)) (q (w 0x9b42f4802107a6 0x46417181d10ba6 0x3bc05a8083000e 0x82041cc890392) (w 0x46404d82e315ea 0x20c042802f0382 0x85433784510c16 0x314162890b01be)))) (q (q (q (w 0xe0c160813b0272 0x148428e85250a6a 0x4942a285490a8e 0x4c12c80a48107) (w 0x73408c88cf05c6 0x31448580df005e 0x149429a813b0272 0x26e2a285490a3a)) (q (w 0xbb446783690fe5 0xbb447e80830136 0x20ba04dc0830136 0x1d5c4aa886114fa) (w 0x2d46f78013119e 0x13ec29a80830136 0x15242a385210a4a 0x269c00c4083824a))) (q (q (w 0x5140068013002e 0x1e9467a82a48033 0x264010826704c2 0x15142a4814514f6) (w 0x26e2a3878b024a 0x1d1c2b08a350eb5 0x4ec0628215058a 0x26c3a4836905da)) (q (w 0x15142a4851d09f6 0x37da04dc525024a 0x20c04d809f1b42 0x149428e85490a8a) (w 0x5445178dfe8107 0xc9a04dc2ed0a4a 0x269c37f40a58986 0x1fcc3fe88ce818b)))))) (q (q (q (q (q (w 0x1d5c3a688ce842b 0xa9651782598a4a 0xb063f287db119d 0x1bfa152c215054a) (w 0x124052809b1852 0xa941c1838d07a2 0x147429284fb05da 0x29204dc083024a)) (q (w 0x1f943ed82c107a2 0x20c28e852509f6 0x13dc5b584f4814b 0x1c2c37a88a9012e) (w 0x4940a884fb134e 0x32240418049075e 0x233a152c0a50a6a 0x9642a3878b0032))) (q (q (w 0xb0653c86d48033 0xc7e41088f51be9 0x233c191c95510c1 0x322427d8a79063e) (w 0x9641a781510a6a 0x29404d8125054a 0x85402480c48137 0x49405281510136)) (q (w 0x29e4599409b8106 0x7340e58955105e 0xcb46d640a58a6a 0xb0449d8d2913d6) (w 0x5641a383451216 0xdfc00980171016 0x11c01f80a5119e 0x147429284fb0a6a)))) (q (q (q (w 0x20c04d85450a92 0x640928259028a 0x6fc6964019824a 0x1a4c57640a58382) (w 0x2940248d2d1856 0xe0c1c6804d0086 0x1494041809b0032 0x2f7c34e8134818b)) (q (w 0x149405280c501be 0xe0c04d85450a92 0x64021804d071a 0x4642e040a58106) (w 0xac4858bf30576 0x228c44d402b8392 0x15142e086570232 0x34b4111816f07a2))) (q (q (w 0xe0c021800f0056 0x14d428e85210a92 0x641c68525009a 0x2fa2062c0830136) (w 0x134696831b1146 0x26c00c838d0a4a 0x23cc19640df8106 0x88c06280df08ee)) (q (w 0x294007802b1a5a 0x148428e85250a6a 0xe0c04d85450a92 0x10c1e8804d071a) (w 0x12403180830032 0x149409280830032 0x4640b78b728033 0x9c400a870d0016))))) (q (q (q (q (w 0x26240c2402b8156 0x14d401580a704e2 0x3b447b85450a4a 0xae46785490032) (w 0xc42021cc351761 0x13609e8043046a 0x3b4026878b0055 0x23dc2a485470a4a)) (q (w 0x29243e0402b8032 0x1494015880f0e9a 0x14d400c80ab00c2 0x7240a3832e8033) (w 0x13ec27a402b8156 0x10fc4e687d0809b 0x14d40558061009a 0x15240e6836d05ae))) (q (q (w 0x10dc02640638a4a 0x149416b80630c16 0xdb416182bb039a 0x9ac047404d8a92) (w 0x1343a882b10fbe 0x1524055806106da 0xcba026c5350a4a 0x2ac2578063864a)) (q (w 0x13405580628107 0x18e2a485450032 0x18c1888885166d 0x234c015804d0106) (w 0x15142a485350156 0x1494238402b8032 0x18e4e5875c809b 0x1b5c51986dd0eb5)))) (q (q (q (w 0x10fc27a813d028a 0x272c3a7406380c6 0x13ec29a804d00c6 0xebc11d40638a4a) (w 0x1cac467814501e6 0x1d3c4168779106a 0x13ec29a880b105e 0x20e03185250032)) (q (w 0x3dc39c8a7d0e31 0x149427d80630106 0x2d4402140638032 0x1ea4041c183027a) (w 0x12bc39680f7163a 0x6429a80631052 0x99438340638a4a 0x2c743d48187011a))) (q (q (w 0x14d4414872d01ee 0x16943ad408f8032 0x348c21f80211466 0x5143a787190eba) (w 0x1340c38183010a 0x149400c84fb0a6a 0x29ec493408f811e 0x194469409b8132)) (q (w 0x6429a808f01de 0x238c4e2406380c6 0x1014694876901ee 0x4c00b8729047e) (w 0x23e1bf800d06fa 0x234c58e80830041 0x149420282a10107 0x29629a801900c6))))))) (q (q (q (q (q (q (w 0x20c60483df137d 0x168447940838662 0x149405286ed0106 0x250404788cf0a8a) (w 0x147400c802b0676 0x20e29a806312aa 0x20c03082411145 0x18c29a89550676)) (q (w 0x1c9451787188107 0x60c047c0f71886 0x6401580a59912 0x149404180430a6a) (w 0x8846e985c2818b 0x180417289c10a7a 0x176c501866f0662 0x151c2ed80790abe))) (q (q (w 0x14d44aa833b0a92 0x151417688e711c6 0x314015801900c6 0x1c644d1873680f3) (w 0x3160c180f70e5a 0x20c644804300f2 0x149400c84fb0a6a 0x14d40628c8880f3)) (q (w 0x149400c84fb0086 0x114406889768107 0x347a062cc7703c2 0x157437680c504ce) (w 0x20c29a80190a3a 0x8a2031c06300f2 0x1e42a380630cd6 0x20e469804c80c7)))) (q (q (q (w 0x82016cd230059 0xd2c03140c595b2 0x1ce2031c54700f2 0x1f44422881f0096) (w 0x18a44d988ce80f3 0x151c2e98561120a 0x3462d78063039a 0x17243e282510f9d)) (q (w 0x9fc4718b0b05aa 0x37c4908a0081bf 0x4f41a28347041a 0x1cb206fc8d30306) (w 0x3124076c0f714f2 0x268c41941258306 0x4f4092874f1052 0x14d406f8293068a))) (q (q (w 0x64015854509f6 0x34606880630a4a 0x14d4068862902d5 0x10c05240d180c6) (w 0x182c22889db05da 0x14d410f8629052e 0xac00c851d0a4a 0x20a06fc0d100c6)) (q (w 0x18c00c8545113e 0x132031c53501a2 0x64015808f01a2 0x14d40688c890a4a) (w 0x10c0768c888107 0x149427d8535009a 0x200a026c0d10032 0x20c02688791afe))))) (q (q (q (q (w 0x6401580df00c6 0x14d40b48c888033 0x224c469402b8086 0x60c052833d01de) (w 0x1c9438c8723069e 0xae02185350056 0x84692860516f1 0x1eec04c80ef05d6)) (q (w 0x292453d827f0306 0x1fac3a3843f0bf6 0x2e72026c0430fbe 0x2c1c3a28063862e) (w 0x20e3a8875d0dae 0x1dc458380630f79 0x20c58187f71006 0x19c4308804d1b1a))) (q (q (w 0x235c29a8c890056 0x2c0c3a240638032 0x11c407781030c0a 0x4ea041c5351912) (w 0x136436f85530796 0x1fcc3fb807d00d2 0xb1431982c30106 0x1340218063128a)) (q (w 0x322401586710c22 0xae00c88d70a6a 0x1d443ae8ab10eb5 0x5c43f4404d9606) (w 0x1f402687df0fd6 0x64339802b0bb6 0xae29a8c890086 0x17da026c2ed11e9)))) (q (q (q (w 0x10ac23a40638aaa 0x20e124833a80d3 0x203c3ed894b1039 0x2961338d8c811f) (w 0x1bea068c43308e9 0x37e0c18103134e 0x235c2f08a3f0675 0x29401585350032)) (q (w 0x2342015c0190ce6 0x9dc19d40a58032 0x6451f88d7014a 0x87a076c02b0a6a) (w 0x9dc01541258156 0x1b2c1438cc6828f 0x2cdc2578c251682 0x4400a800b15ae))) (q (q (w 0x2ccc5bc8bf108d6 0x6446b88f711a2 0xac05585351912 0xaa076c14701da) (w 0xae0768535024a 0x12bc33882c502f1 0x1c1c0c982651b4a 0x544691812b0042)) (q (w 0x14d46448019027a 0x4960c180ed8056 0x4940a3c8850e59 0x5662ac85f6824b) (w 0x146c231845f0d5e 0x19dc34086c50d9a 0x13e470183d707ba 0x1ce40a8843f1456)))))) (q (q (q (q (q (w 0x3f4396871b0e4e 0x196c092810101ee 0x322401581610a72 0x2ac19741258a6a) (w 0x3dc076816882d7 0x19ca076c5351912 0x20e51f88d70106 0x3bc0418cd9074d)) (q (w 0x3b43968721028e 0x20e00c81250a6a 0x28fc0ca828f02d5 0x25ac43a40ed8032) (w 0xe8c4ce41258e6e 0xef42408093012e 0x191432381891542 0x1cc439d81511456))) (q (q (w 0x12c42341478e5a 0x33dc092814712d6 0x24bc16a82810356 0x12e2f8893d015e) (w 0x12342d183971335 0x261465e84a30dda 0x2bc164804b0c42 0x49600c8ac28097)) (q (w 0x4942e98a170e3d 0x37d4052833b0096 0x6446b8a3f01da 0x322404182c90056) (w 0xa0403c404b8a6a 0x1e616482d5050e 0x322404180af125e 0x19c2076c04b0a6a)))) (q (q (q (w 0x3b40ca836d05ba 0x20c164802b0032 0x4962f5855281db 0xdb433986710c9e) (w 0x1e20a3c019032a 0x5be64480af05da 0x17641ca8885101d 0x322404180af11ae)) (q (w 0x19cc076862d0a6a 0xbdc39c41718032 0x544583807d037f 0x1cb417b87f6842b) (w 0x2bc03c8215043f 0x14d46448171042b 0x3b40a3804b0106 0x11aa0b8c6110056))) (q (q (w 0x4542d582151532 0x5bc0b883830712 0x14d4644801911ae 0xac0a3804b0106) (w 0x5c6076862f0c22 0x87c3b2897f037d 0x5bc32a84a300f2 0x12c076814702e2)) (q (w 0x14d46448083015e 0x2b0459b404b8056 0x1bf40c98da504ca 0x61c010813d011a) (w 0xac00c8b1d0306 0x1e602585351886 0x2e2c3f688bb1555 0x322400c87d700f2))))) (q (q (q (q (w 0x5aa025c5350096 0xdb40a386710586 0xac00c804b032a 0x4cc02380148097) (w 0x3c066824b0102 0x3940ee817902fe 0x1e631b8943071e 0x5fc5d0807f00d1)) (q (w 0x12c0c7801911ae 0x24940ab40838056 0x172446b808f0bbe 0x63c33886270ce6) (w 0x26a401580190096 0x157c2dd8af8815f 0x3745a48535015e 0xac025818f1742))) (q (q (w 0x2be00c86710c4e 0x33661381270249 0x6446b85df133d 0x106c1ff40ed8096) (w 0x23c04c80ed0aa6 0x1bb457c80cd0042 0x2e8406e8b490b92 0x29419d80af0c4e)) (q (w 0x19cc33880790a6a 0x235c015804b031e 0x6433985d30032 0x99c0478020815f) (w 0x57a034c5c900d2 0x102405a817b018e 0x11c2e980690802 0x189c052833b015e)))) (q (q (q (w 0x235c339867100f2 0x12c0c785350032 0x36d43e240698056 0x3154319808280f3) (w 0x72466980e30ce2 0xac025818f0032 0x24946e581ce8107 0x63c270855311ae)) (q (w 0x19c4316802b0096 0x234404180690032 0x10fc1c2402b8032 0x235c6df8d608097) (w 0x20e088818680d3 0x26e4469865703fa 0x1a46e58535040e 0x6446b802b1582))) (q (q (w 0x7f44698082811f 0x2b0446b85350632 0x296270802b0032 0x30c44de83810dd9) (w 0x14d43108d290226 0x21fa057c01911ae 0x804054806111a6 0x2c742dc40c78b46)) (q (w 0x33643f80610152 0x20a4464812f0135 0x1ce435787348137 0x8404d80f70e5a) (w 0x58c054829f03b2 0x33407788d30bca 0x138426b80af0032 0x29429a802b0946))))))))) (q (q (q (q (q (q (q (q (w 0x258c2ec85648137 0x235c04d8ac5122e 0x2bc06384dd0032 0x128c27080a509ae) (w 0x6433985350056 0x645608069011e 0x9ac5f0408f8056 0x235c13b8dbe8137)) (q (w 0x26e015809b0032 0xb0c052c26700d1 0x203c128881c815f 0x1844e681d2818f) (w 0x83405780c70516 0x2f841a188eb027a 0x1724338802b068a 0x2be29a80190ce6))) (q (q (w 0x9444198cf310e5 0x21044e78d96818f 0x31c38387a70256 0x99c6a640c78aca) (w 0x31c1068347019b 0x251431b838701a2 0x235c057827f1b7e 0x19cc2e48a390056)) (q (w 0x23c00c86710c22 0x33403440af8a6a 0x19c401589a5068e 0x375439640c78032) (w 0x33641487f7108e 0x21cc63989f70e6d 0x31a068c8751066 0x34433985c903e2)))) (q (q (q (w 0x643388611019a 0x14d4047809b015e 0x344a04dc0190d62 0x8fc307876904fe) (w 0x5c40587f31046 0xdfc006837d0026 0x31e104858e815f 0x2c740818d711b2d)) (q (w 0x1d12068c09900c2 0x1ac206eca7b1476 0x26444e40ed8032 0xb640c481d1010a) (w 0x1ef413f813d0206 0x8344518343068e 0x1fdc076880104a2 0x26c01585350fea))) (q (q (w 0x44600c86730b92 0x19c4314827700d1 0x44e00c802b0136 0x49615082b3111d) (w 0x49e1a1860111b1 0x2641ed89dd09f1 0x18404c8153028f 0x21d468987ce82a7)) (q (w 0x1820a9c06102a6 0x54c010826501be 0x4f41a1827f0a6a 0x18a40348111068e) (w 0x44c07680190ce2 0x446015808f0136 0x54e38882510e0d 0x19c4314827900d1))))) (q (q (q (q (w 0x57e00c802b0136 0x2920a9c88102a5 0xac04d86710c52 0x57c0a980210032) (w 0x19cc2e48111041a 0x7ba052c0ed0032 0x2bc05281250406 0x19c431480690226)) (q (w 0x6429a808f0136 0x6600c88d10056 0x35da015c31b0e85 0xecc0944069984e) (w 0x26e2f88a7e811f 0xd141a3829b0949 0x2be1dd80b8814b 0x1ef205ccb450831))) (q (q (w 0x44651d80ed8a62 0x1fdc40083db0171 0x174c5118df88173 0x2b6c5be83948227) (w 0x217c5f3882c824b 0x54e2b68567107a 0x1c1c38a8ce10e2d 0x58e2a18bda82bf)) (q (w 0xba4175820917e5 0x2ac17489650ae2 0x211c4fb873a82d7 0x2ed20b7c83710f2) (w 0x35429841718012 0x5fe150823f1932 0xeb20dfc6bf17c5 0xba40f281bf071a)))) (q (q (q (w 0x9b40d041bf821e 0xe4c23784d1026a 0x12841be84530bc6 0x2ac0ec81bf0a6a) (w 0xa8408782e91a8e 0x68632c8be30526 0x222411286ef19c9 0xa741b241bf8bae)) (q (w 0x74e52782b6839f 0x7665bc8bf11621 0x263c366861702b1 0x5661ee83db0d02) (w 0x1e320f7c2971931 0x6a60d481ad15c2 0x7c628284391465 0x3d439c818d1899))) (q (q (w 0x1ed405587d1163a 0x1f44530891e831b 0x81402841fd8156 0x4c60988135079e) (w 0x1ce409882710639 0x2413f818d03fa 0xc72098c0c9019e 0x9bc232418d84de)) (q (w 0x1ed20c6c197031a 0x1ce40fec0f5163a 0x634102c0ab0fa2 0x33c14c80c90262) (w 0x2ac0fe87d0819f 0x1c4c0458d668263 0x4c439c836d032e 0x33c15482bb0f6a)))))) (q (q (q (q (q (w 0x19f43da408b8156 0xdb2045c3450116 0x1c4c0cb826f063a 0x22a067c7b518f2) (w 0x1f42045c0cf027a 0x812067c0ab116a 0xbc40dd408b8116 0x33e04c80ce8263)) (q (w 0x35e43ae8af105dd 0x1fac04c80cf0e72 0x4a2045c7b50116 0x14fc2a184fd0842) (w 0x24ca067c52b0976 0x7d20c6c4e114fe 0x217c40f87910132 0x22e04588030f6a))) (q (q (w 0x13e20fec1730275 0x2fe0a58183017e 0x225a102c3671005 0x156a104c035005e) (w 0x1a0447086cd0736 0x115c04380890cee 0x24945b08b5f0e26 0x207c3c8841b0866)) (q (w 0x21e410886110be 0x8ac5a989a50ca5 0x81613582048113 0x61210ac22b1349) (w 0x8140454221999a 0x22c1368220840b 0x88e18d82e48443 0x1fac302835102b9)))) (q (q (q (w 0x21ec43080691666 0x200c0458c270032 0x3f4364415d8156 0x2342c042358882) (w 0x9b4029871315a6 0x17242e580870452 0x8ac439825115c2 0x21ec0458861041a)) (q (w 0x4f400c8535106a 0x21140a887eb0296 0x4f40a887eb068e 0x97c0ae4087908a) (w 0x3bc38987390fa2 0x60c4d38169139a 0x22c29a8835010e 0x20e0818082810f))) (q (q (w 0x38c0be807717f1 0x1c4c0b28b330eba 0x13ec136820504ce 0x88409e808b0a82) (w 0x160a03bc08710a6 0x22c136815d810e 0x305432a407780ee 0xaf416282e51452)) (q (w 0x1f440bc887901c2 0x2e1c0d182ed060e 0x38639c836106d2 0x200c0558e070fa1) (w 0x5742a041a38e72 0x14ba0aec08710a6 0x38459981fb0152 0x57427d81650eba))))) (q (q (q (q (w 0xbb418387d110f2 0x68c1b38369170e 0x88409e808b014e 0x36f403b8739010e) (w 0x103c24640778116 0x1da043c543030e 0x236a03bc08b04c2 0x2fc341408b8576)) (q (w 0xf6c5b08093012e 0x1bfa047cb5f011e 0x2ac3d0826d1a6e 0x236c15d86a081c3) (w 0x1e843fe80e115f6 0x128c27340e18156 0xd8a0aec0ab0f8a 0x1da0b2c35112b2))) (q (q (w 0x13fc47041a39686 0x14fc509420589fa 0x8fe00c87c68443 0x10fc39684b5108d) (w 0x315a120c48d091e 0x1f5213bc37106e6 0x15d46d942818032 0xa6659e80768517)) (q (w 0x2062152c60f00ed 0x7c03b42a9958a 0xace4f48a008563 0x211a160cbb300ed) (w 0x76216bc87516c2 0x1c9216ec05d1c22 0x40c07b87bd0d12 0xd4c0c187d701de)))) (q (q (q (w 0x51400f87f50ffa 0xbbe00c88070fee 0x142c1778aa11001 0x643fb8807028a) (w 0x140c0a2848285df 0x40407e8cf08623 0x14fc0c1841d00b6 0x1fec3f8876f0a82)) (q (w 0x44404b8140862f 0x150429f841d00b6 0xc5c09e81430fae 0x4463fd87f10ede) (w 0x6040a08d091add 0x97c6bb4141812e 0x16c5a284488287 0x1ef434180e10d82))) (q (q (w 0x5040c189cd01fa 0x1dbc04c8093012e 0x143c3fa87fb0fe2 0x3b43eb41418a26) (w 0x6146bc8a3b027a 0x4443fa85f10282 0x7c3fa87490622 0x3b63a482ef0ff2)) (q (w 0x84692804f0675 0x1f5439e899311d2 0x27b40c180ef1202 0x7c0a28a4914f6) (w 0x2122027c3910032 0x6402781119202 0x1d1c02681ce809f 0x1bcc1328143053a))))))) (q (q (q (q (q (q (w 0x3bc3a287190042 0x27340b48147134e 0x14c406e404d8306 0x23c1db812881bb) (w 0x25c5388683011f 0x10c0a780dd0302 0x7c405f804d027a 0x1d443b0875b07b6)) (q (w 0x13c39f874b0eaa 0x641f4839101da 0x20e452b8828809f 0x7c027874f1066) (w 0x240443b404f8032 0x106c23a41418eb6 0x121c39e871716be 0x60c0b489a709f6))) (q (q (w 0x21a4413883909f2 0x295c1ed81451346 0x44600c801f0222 0x862047c08f14e1) (w 0x172c1b3825106ae 0x2b3c341869f011e 0x3740c08099012e 0x544021814b029e)) (q (w 0x1d8402681f1027a 0x1d543ab874f0ea2 0x504088873f0e96 0x6400f80ed009e) (w 0x14c1878bd4809b 0x8427481e711f6 0x13e00f80850132 0xda2047c90101d9)))) (q (q (q (w 0x4f4021853119be 0x97c19d40dd81da 0x1bcc0108c2711d2 0x3bc04c87450e32) (w 0x6144e68169134e 0x23c3a780dd0306 0x3760268bc7003e 0x8412f82650515)) (q (w 0x26437981f70446 0x3dc0c289a70e32 0x24043a7818301de 0x37606e80ed003e) (w 0x2c7409e80c50085 0x23c3a281030306 0x23e00f8061009a 0x1d844248a490fa9))) (q (q (w 0x7c0308019011e 0x4f42988042811f 0x8ac45140c5811e 0x25c2088c08f009a) (w 0x14c46d38111129a 0x368c3f74111811e 0x3b406e8111053a 0x23e062808f0032)) (q (w 0x81c19d82970d79 0x79c45e88c11982 0x5fc02189af0042 0x23c2af8bc7003e) (w 0x17a405140c5809a 0x2d1c22880dd871e 0x7c00481e915f2 0x3742ae40ed8abe))))) (q (q (q (q (w 0x7c2af88f9057e 0x157415f86e081bb 0x157c06e82270716 0x95c28a4111803e) (w 0x33040888c99001e 0x10c4d7802101da 0xcea076c55f003e 0x7c4f58b2f0b3e)) (q (w 0x7c06841118abe 0x314076895b0042 0x198a00fc04d011e 0x3232047c56d0ad6) (w 0x1e92062c3210c62 0x462076c26504be 0x4cc09d802f0636 0x752014c09f0052))) (q (q (w 0x106c29a856307ee 0xeac0f6858e813f 0x159466183e7000e 0x8413e809f1236) (w 0x27e29a85ed0bd6 0xa404f82610f49 0x2a8c328862308f6 0x3146e585ed1162)) (q (w 0x153c29a838b071e 0x1baa014c54b18de 0x203c1fb82a90eee 0x3400980170506) (w 0x249415b85ed0bd6 0x27e2a58c6f0836 0x1642062c6010b09 0x2d24062860f05c2)))) (q (q (q (w 0x1d0c1d58bc5020e 0xf242a7854b0a6a 0xb145148db8818b 0x206208cc1c5057e) (w 0x203c453881d0eee 0x24942f382830277 0xf2408c8639018a 0x6445881f70636)) (q (w 0x152c637854f0836 0x179c09d40c58052 0x31bc20d89250b36 0x152c32b81198a96) (w 0xa429a80c500c2 0x50608c89748277 0x184014854b0032 0xcea0a1c535018a))) (q (q (w 0x152c63781430b6a 0x4ec19483210a6a 0x37d40f980828287 0x31bc492800d0f82) (w 0x50429a80610a96 0x4ec19083290286 0x6401480c500c2 0xb1a014c54b0a6a)) (q (w 0x20e03b85f7087e 0x203c41380410349 0x34009801706f6 0xa2062c01906fe) (w 0x1ddc15440298866 0x5062f686508277 0x2c9c01041438a96 0x7c661825d07aa)))))) (q (q (q (q (q (w 0x1c40bd41a58836 0x330c038c2471782 0x170a0e7c54f0a8e 0x1c454f82430496) (w 0x1c62a78547034a 0x1c2093c225024d 0x3aa038c6230052 0x100c61f8081001e)) (q (w 0xc9400f8081953e 0x50c31180710676 0x31bc2a785470a6a 0x1c621980290a96) (w 0x7c2a3854f0101 0xcec19289850c46 0xa42a58c6f0a6a 0x74c37640eb8866))) (q (q (w 0xa429a832b02fe 0x9c407581c300e2 0x2c7466e40eb81d6 0x2ac014853511a6) (w 0xa8c23781dc834b 0x293c3768a4d0c0e 0x1c42a785470c46 0x694195801f01d6)) (q (w 0x20720d2c0290386 0x249408c880f0276 0x6942a58c6f0836 0x14d40758c8900e2) (w 0x7c311808080e3 0x1c419d8325130a 0x153c2a385350866 0x1c6014854b18de)))) (q (q (q (w 0x3442040c53518d1 0x14d420d83ff04c2 0x3ac2eb83f681d7 0x20a075c0710ac6) (w 0x257c2aa8565039e 0x50c308864d01d6 0x14d4644807105da 0x14d44f3832a8107)) (q (w 0x31bc041820301d7 0x1592041c0290a96 0x25cc096895f037e 0x2f7c1d583451596) (w 0xf1c29a8009053e 0x2c9208cc4290032 0xd0c328802508f6 0x14c12385ed068e))) (q (q (w 0x153c2a38119013e 0x98400c854b18de 0x20c101832b01d6 0x1c4014854b18de) (w 0x8435b8b3480e3 0x234c2a58c6f163a 0x14d403880ab0052 0x12bc1f08c248053)) (q (w 0x1c600c846b0f36 0x152c01482c30281 0xa42f686568053 0xadc2ae40298a96) (w 0xa429a80190c76 0x20c0e689248107 0x20e00c802918ea 0x203c3818c290fb5))))) (q (q (q (q (w 0x71c0e58070813f 0x27c49280eb839a 0x14d4644808300ee 0x15bc2ba855c8107) (w 0x2424623409f8a6a 0x30fa08cc1031b2e 0x3a61c781c901d2 0x4b62af83f1044d)) (q (w 0x2ac09dcab90089 0x4cc3d882ea8283 0x5041f941439bb6 0x2a6c0c341418032) (w 0x1bf40468417082a 0x5043ef87e30ed6 0x115c29a8c890836 0x28ec03c40838106))) (q (q (w 0x3224046814181be 0x1bea0d2c0830a6a 0x69438386fd0da6 0x20e29a8c890106) (w 0x1bfa0d2c06d0df5 0x26401081a504d6 0x122a0d2c0290e2a 0x6fe0a5898f094e)) (q (w 0x6241cc839f09e2 0x106c0d28417082a 0x1bd438580290e2a 0x18437d81030e0e) (w 0x2a5420a41a58a6a 0x1f044928457082e 0x40c08087670f92 0x6220e7c41b01fa)))) (q (q (q (w 0x2fec4c785fb0182 0x2494096845700ee 0x1f543e087cd133a 0x106c50787670f92) (w 0xe7c1cc81cf085a 0x3061eb83dd00c2 0x4b60d581a705b1 0x115c25388231249)) (q (w 0x263c047886683a7 0x52c277848b03a6 0xe7c1cc818909e2 0x10540e780c1025a) (w 0x13c4247841b00c2 0x2340e78189082a 0x14d40308029034a 0x23e5e380190836))) (q (q (w 0x6fa060c4a7131d 0xf5c0c4885b133a 0x6a41cc839f07ba 0x105c20a811916c2) (w 0x18420d808f05ae 0x69404680290a6a 0x23c6cb8186811f 0x23e0d28535011a)) (q (w 0x300c03b82a1110d 0x35422a411981ee 0x24940728a0d02f2 0x14d42a7854b0a8e) (w 0x6401481c90c6a 0x1d6c0318b2e81ab 0x2fdc491406394a2 0x35403186130ebe)))))))) (q (q (q (q (q (q (w 0x20c0e481c3018a 0xf8421f80eb0052 0x67c010406380ee 0x269c09e8ad9018b) (w 0x1cfc3aa874b01ab 0x20c52886f30eb6 0x4b603b83e1087e 0x11f46ed810708a9)) (q (w 0x3a407280710c6a 0x152c2a385350032 0x1dc04780290a9e 0x20745b680c481d3) (w 0xdbc3b988150e06 0x3a449282b70026 0xf840758083025a 0x3a2031c06300ee))) (q (q (w 0x5143b080e51b56 0x1c5c49289a7027a 0x1dc0758063104e 0x18e041854f0032) (w 0x6d411e817712f1 0x3940a1810b020e 0x152c2a3842d124a 0x640148c750a9e)) (q (w 0x15bc15080ab003e 0x23c29a808302fe 0x1df402a8706818b 0xccc20d8063101a) (w 0x20ca02ac0c50106 0x1c140468b6101aa 0x20a441688090ef2 0x14d4041841b00aa)))) (q (q (q (w 0xfdc2f386f680ab 0x106c2fb8555082e 0x14d43fa87f7087e 0x201c01488050c26) (w 0x200400c808f0156 0x1fdc403808d07c2 0x1dc02a87f50dfe 0x2ac00c8535018a)) (q (w 0x2c740704055811e 0x1c9404680f711da 0x18e05587f50dfe 0x22f42c785890ac9) (w 0xa429a897702d6 0x1a3c04781e70106 0x1cd2062c08d00aa 0x3140c380f7141e))) (q (q (w 0x31604680550836 0x31441b89a10e55 0x23c0318bbb0042 0x15429a841b0052) (w 0x1c5408c86f080c7 0x20c03185350e0a 0x276402a8029011e 0x17da014c53500aa)) (q (w 0x13e202ac43f0c26 0x8d2031c14f07ba 0x10cc01440838296 0x272431589948053) (w 0x3564788076818b 0x1da074c5f10555 0xa6c03b4119852e 0x50e3128076825b))))) (q (q (q (q (w 0x1da0b5c60700ed 0x157c03b41778c16 0x6262f8856482f3 0x1da0d2c5f108a5) (w 0x113c03b41b5889a 0x70e1508076837f 0x158a0e7c2a300ed 0x17c44a141d38be2)) (q (w 0x7b64fe807683ab 0x1da0f9c97700ed 0x272403b421993f2 0x89652780768447) (w 0x1da11ac88900ed 0x296403b424b9302 0xa0e2ae807684fb 0x149a14bc3b900ed))) (q (q (w 0x89c03b429b8be2 0xa7e6008076844f 0x1da150c9b100ed 0x26ec03b42a39146) (w 0xaae63a80768553 0x1da15bcc7700ed 0xa3c03b42c78f6e 0xb5e64c8076851f)) (q (w 0x1da16cca9300ed 0x17c46db42e192ae 0xc462f88d7a85df 0x1da069c0d300ed) (w 0x1bc03b4317880e 0xc7661c807680df 0x14ba18fc35300ed 0xcec03b43258be2)))) (q (q (q (w 0xca62f8881a864f 0x1da173c2e700ed 0x256c03b432b93d6 0xcbe5a38076865b) (w 0x1da0bac17500ed 0x17c44a843318a62 0xd0e3d780768677 0x11b21a4c5f11831)) (q (w 0x253403b434b8be2 0xd5648e807686a7 0x1da03ec5f100f9 0x55403b4361947e) (w 0x296052807682ab 0x1da0f7c1ef00ed 0x17c40a94125824a 0x5be2f8816e82a7))) (q (q (w 0x6320b8c5f102e1 0x17c45c8418d8be2 0x5fe0bf807686d7 0x1da0b1c5f102c5) (w 0x373c03b42dd85ba 0xe06474807686df 0x1da027c04f00ed 0x37403b404d809a)) (q (w 0x446088807681bb 0x1da00fc01f00ed 0x27c03b4127824e 0x1de0628076813f) (w 0x154a062cd3f0dfd 0x97c008408f811e 0x6245a0401184ca 0x7345d64383845a)))))) (q (q (w 0x1f14281853e870b 0xe6e6aa8744870f 0x128c29a83870f8d 0xf942ff43878e8a) (w 0x144c3df87670f92 0xe1c03087d30a86 0x19a21d3c4a30e8a 0x234c0eb43b994da)) (q (w 0x29b421884db0f9a 0x1f2c1d383b90312 0x13ec1c380610f82 0x27cc25185430836) (w 0x74f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682832212107),(10,1026919682631073939),(12,2072801),(15,123707944304754),(16,1425454),(18,9298280512273448853643),(19,15033811097),(20,1843409),(21,1121523313090437255),(22,8670811980688378765334),(29,1000293334364073784938147889181),(30,68727597441077),(32,1058470170803470504),(33,12483526683),(34,105565599694912),(37,517970588104056887),(38,1053966020749000818),(39,75264155693717142318759951),(41,125356406562984),(42,4612231017210795745367),(45,123314123386405015691821122),(46,136904701509805),(48,14362787926),(49,6107578379),(50,12282306710),(52,68915671624572380950765718),(53,1058470169796796585),(54,8120705079),(55,7158178974345475440754),(56,8301845575671500136535),(58,8670987639222433071242),(59,623996741871657937073822146674),(60,102266795638811),(61,7158160958848662446218),(62,8633940980852282884122),(64,8523422706475992449192),(65,6107619347),(67,53332220239894),(68,9187537022175688433839),(69,8523229028602338467990),(71,8302025743846790660240),(72,1035927976699158551),(74,1187886),(77,1135044009792184435),(79,125909182611570),(80,11678122127),(81,129758144512204),(82,8412584595154713919602),(84,1121499123901980838),(85,1581239),(86,1187855),(87,136128400686889749762659555718424179056646),(92,8634112172070994968590),(95,6107512851),(96,20106601902539206704209390424861851654),(98,9150449851753615007760),(99,1040440377990258854),(102,9150548936443512651866),(103,15052993577442152562713),(104,117659959263279),(105,124255217016946),(106,1062978720179241074),(107,562985691509088281),(108,68915671624570731549229206),(110,8671019180362273513586),(111,100065222516762),(112,127005874454574),(115,8744797146709144993927),(116,837768498751094899),(117,125909181816919),(118,1026919682832212110),(130,118477903405421912725274630),(132,7932973744041330139274),(134,1135035761441079388),(136,8671019180365561946226),(137,139103993348317),(138,75264192587205291147804856),(140,100617462112370),(142,129205167054875),(146,71032915325061543570718834),(147,1103511113872810098),(148,15052993570294320398402),(149,180241),(150,102816485367922),(151,990911227583766667),(152,1000285776991254174422194733081),(157,864793392701218875),(160,837769595913429006),(161,136905640812658),(163,481935193746563098),(166,14351864159359312551942),(169,14362239077),(170,1121525514999603314),(171,564568668108990981562980106393),(172,1393953121746632990587090987503092396695109638),(173,1116998272919207960),(174,8006756189246266753049),(175,76171476869363772042919952),(177,8265105178569961242646),(178,9187451394952520015931),(179,14026547292),(180,5838684185),(181,134155586912370),(182,128104312660038),(183,9150548914451132604504),(184,6863013050369096867955),(186,1121523863517569138),(187,134154512908402),(188,129208120270962),(191,1017931176080760946),(196,15705333875),(198,41875732751784826928611534471829856371),(207,3689646088054599073809),(208,69521204589657756643287193),(209,1058472919313989746),(210,116562393710707),(212,15704219683),(215,873790146729820294),(216,873792345753075846),(217,873796743799586950),(218,118211795902578),(221,14905419600110310195234),(222,1035927975759634514),(223,118211661160562),(224,873797843311214726),(225,102816619585650),(231,100617327632498),(233,15436898419),(234,1117027412326383731),(235,56630755123222),(236,9187519005577685860520),(237,8486367013419199496214),(238,8117405149934361149586),(239,15053106169082507100226),(241,15503646887),(246,9298276030116244635762),(247,8338892192254436458610),(248,563008783401017429),(249,842273746773524594),(250,3689646088054599073806),(251,1121530462734835865),(254,547234786147519752868272906376),(255,126455515504777),(258,117269494288334069109948482),(260,1058448728514551943),(261,1368111),(263,8412544060560386654376),(264,112434676557185976996888658),(265,102264245534735),(266,1103511113872875695),(267,481918149437112331),(268,1121511768218574962),(269,262473513392659557448776220682),(271,864774697379110967),(272,74961665777190731950784562),(273,623996741871657937073956601970),(274,1121523315909501042),(275,8671014676764995158130),(276,15839396009),(279,105557411717142),(280,837765199746654346),(281,1053937981860438154),(282,1058473471284658290),(284,127558852821039),(285,284756435575738605669514952710),(286,1022419930287661190),(287,139100435513398),(288,9150269670931055558678),(293,124259646742642),(295,16616688737389691984191060295848968198),(296,59380809293866),(298,129207784546445),(300,1139534415615557660),(315,548911),(318,1062978720179503218),(320,123707272953910),(321,1099002568255373426),(322,3689646088055404552226),(325,134702188298408),(326,11289668611578937106450),(327,139104932823154),(328,819740900195745819),(330,968375087236817043),(331,1121515066753458290),(332,9298276030114432434290),(333,6863013045421294633075),(334,1135009371148263485),(335,842274297670066290),(336,1099002566443196530),(337,102816619511922),(338,124258908258418),(339,837769598330101906),(340,842274297670320242),(341,138555109695602),(344,1761394),(345,626472923923357113459729170613),(346,1121523314097250473),(347,1098993770350174322),(352,9298276030114096889970),(355,1121511768487010418),(357,6715132805171774930966),(360,806208112691994711),(363,1017931175476478066),(364,1058472919582457970),(365,105565599006742),(366,75264155693712196194599026),(367,1121523315237912727),(368,68312204843453044755734642),(371,8670843515786073522290),(375,70730646814484068185931814),(378,8117526775161846710412),(388,2028399433919380983149711151349784),(389,102265050603547),(392,7785363769252576936051),(393,12885639224),(394,138554169589835),(395,7158178969947428929650),(398,8412557566960416800882),(399,563012631691485213),(401,15369683058),(402,837770147750289523),(403,8412679166899403423858),(404,842274847359058035),(405,1017931176080744562),(406,1058472918575865970),(407,1058473471284396146),(408,102816619380850),(411,118209782292633),(412,75264303285685782591512770),(413,70730646913605594205650994),(417,134155587002482),(420,9298280537012527595635),(421,1121512318041210995),(425,842273745766760562),(426,842273745229897842),(431,9150449853955188408377),(432,139102986346610),(433,68723839295544),(437,1103484175300837491),(439,1121515066619011186),(443,32040297801453765893636102),(448,824258247879999602),(449,571992982138325702267659927667),(450,1139531665427153077),(451,977399328854474806),(461,8006706668892423200822),(465,6241755206),(467,76472564797294187052277814),(469,117661167575174),(470,126457260597382),(480,7416487435122425118868),(486,8597191663976556691608),(496,563013182521303127),(497,12175328519691929477130),(498,8120967241),(499,13691871370),(505,138550948528252),(506,100617461899411),(508,1121530462734844065),(509,129207784546474),(529,117269494229780675877683217),(535,1139540462124204226),(536,1121523315976642774),(542,53332421566489),(545,2332724718724998253256490438705158),(547,12470404365078758055954),(549,12470512453668838203410),(552,117661972979858),(557,2028471242300489109506482273075206),(558,112434676557185976996626482),(565,129204697268392),(568,12483526678),(578,75264192524140601371189414),(586,1058470169796796572),(597,16617195864489124568339110882378334214),(598,1008911881928704047),(612,1040432130579177622),(613,1121515066753458342),(616,8412557569709195894923),(625,1121523314298642585),(626,1035952721415782575),(627,544999332492271641),(643,8560329705972183711912),(646,123315045737123898500644930),(651,2028478672963555933725056765018140),(652,2515266406971510306941989988876316),(661,6510305357),(665,138553297805468),(680,819718360006320198),(684,194620672491619),(685,194621209362531),(714,3691372569),(715,13282200732404309229640),(726,1117022465396703432),(728,1269777),(734,824242854582894678),(738,7158178969948368552070),(744,1058444880022667402),(750,7896071217903967928342),(761,563016481593196636),(770,824258249557745814),(778,544998782736703544),(780,1058470169796780170),(781,106114616868880),(783,564568668109027014758045581457),(797,1135043461982617780),(799,6899604764352240640087),(816,1058470169796796555),(827,14351864145614343323654),(828,563016481592983602),(829,14499438098204019736582),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,123617277192009961460531234),(835,10220333918252827754502),(837,1058470169796780186),(840,1425434),(842,3187043),(844,222108463186019),(845,247606446115881703097323814922),(846,1515585),(851,1103480874954039442),(852,9150404784419448447030),(854,2028448957264014187361744988487686),(855,517970588104065111),(856,16980467932),(857,3285353),(858,14942313105852063088706),(860,129207784399023),(865,563016481593065532),(873,50033618018359),(876,517970588104056854),(881,127008761258150),(886,15705358563),(892,136904298537113),(902,810742502202146832),(910,56523075042764573104979992),(928,409875400350056518),(929,1040432681274515591),(952,864790096045736000),(954,8523350641186648252554),(957,963869287847886934),(959,517963990765748250),(961,1008886590141939808),(963,138550948364335),(965,1876176),(973,1135006073687965820),(978,8412526041763293757582),(985,9298276040561604960416),(988,1581102),(993,8486466123397393989648),(1004,9187505471138766872729),(1006,9150548933144977547322),(1090,6107389974),(1091,102816283287577),(1099,1058448728514674830),(1104,828762948495417479),(1108,6107389966),(1114,3691192334),(1115,1026926829389455513),(1116,1135043455740936289),(1118,1044962122311065775),(1119,1121523864993988761),(1121,134702456807590),(1122,48384350666807),(1123,1116998270368276496),(1128,16980345005),(1129,117659959230487),(1130,2072805),(1133,1040432131183337622),(1134,1121530462063755417),(1136,14315123807345938333762),(1137,1116998272919207993),(1138,58639802166859630468505734),(1149,1040432130981970062),(1152,8389140509),(1155,15503745190),(1156,100065222246415),(1157,116560246309013),(1158,123155772080155),(1160,16711983288),(1163,1044962122311319752),(1164,138553498763357),(1165,1121523315976618184),(1168,102816753819802),(1170,1026944424327389378),(1174,9150639008432972570679),(1175,1116998270905163831),(1176,9187451429043555442842),(1178,1116976276511858743),(1180,129207784136843),(1182,16980344949),(1186,139102986346675),(1187,1139477232688496696),(1188,517946946456313882),(1198,7084252354570109820987),(1206,8634112159971199967296),(1209,8486326530506415587462),(1215,517963990832963606),(1218,136905573990569),(1219,1135035764461666505),(1221,563016481593032760),(1223,247615514018863101733507317766),(1224,2535600812172468987102537921609757),(1227,68723839270941),(1228,106115221397657),(1231,8412728726838417309849),(1232,8120705049),(1235,213009),(1239,385050),(1242,68725987016733),(1243,109413756493959),(1244,1121523865061089449),(1249,11207565354),(1251,56630755123282),(1254,5838921754),(1257,63227757641747),(1259,14831853656),(1261,116010826260627),(1263,1121523315976634537),(1266,47832514355250),(1271,2542591241326583023667394529524868770463596680),(1272,68725987041360),(1274,1139532215182966941),(1277,100065759412247),(1282,68725987041368),(1287,56630687957006),(1288,114907354505307),(1294,48384350699527),(1295,14026547288),(1296,139104060317793),(1300,101167352135815),(1301,58829979664443),(1302,1139540460647653546),(1304,15089828501748159987722),(1305,58830046847058),(1309,5838921742),(1312,1269782),(1314,282270278373146871828672757766),(1316,50033617985565),(1320,68725584314397),(1322,2028456387322249135360833805762570),(1323,68726658129949),(1325,9150404801464227528795),(1328,12953321529),(1329,12507189738243388162054),(1331,116004383023126),(1335,16711876777),(1339,3691200537),(1340,517964540790104090),(1345,102816082509963),(1348,842257796472168470),(1349,1058448728716075162),(1354,2028466291749552949036331521163270),(1359,66498742309027761852973196),(1363,110016824859400576166346795),(1364,102815746990219),(1366,6510313489),(1370,138550948364315),(1371,66526963793945),(1372,8389140539),(1373,127008761372873),(1374,15089733908562725429258),(1375,15089733922307694616582),(1376,139104932823221),(1378,15571148995),(1381,842273746773524627),(1382,8634085085595334041626),(1383,14942272563556993163270),(1385,102816619602074),(1386,8412728729037172129949),(1387,819754099772031030),(1388,129205167055002),(1390,119311374639250),(1392,58830449500202),(1393,129207784259722),(1394,106115020095641),(1396,8117409665079062012051),(1400,106115020071065),(1401,67707852753721205614714937),(1405,1040432681274695830),(1406,7158124910807975280774),(1407,8523413684433464967302),(1420,136905037054153),(1422,385046),(1425,48384350765111),(1430,129207784284330),(1431,129207784399021),(1436,833234658661392472),(1440,1040455773099180166),(1444,123709286932626),(1445,121510397894802),(1446,6862977020473640075402),(1448,102816082665626),(1450,1058470170803527819),(1454,1116976276981891161),(1455,58829979648070),(1457,968374537145409671),(1458,6510280721),(1460,12550774938),(1462,1058470169796796554),(1463,129207784300717),(1466,1135035764461805769),(1468,1026919682631073959),(1471,963886882651439303),(1473,56221839824645732097507474),(1475,4362526745),(1476,517972787932479526),(1478,9150548930945954291766),(1491,3154329622),(1495,136902150955161),(1509,1135033558256771143),(1510,101167351849095),(1511,517972787932651562),(1513,1121523862846480534),(1516,1116991675178483832),(1521,968375087236792473),(1528,124806650757288),(1529,8412557571359201657000),(1535,123615100178949695544115210),(1539,136903225057464),(1544,37480131907821365445066780),(1545,129205704016046),(1547,56631426211878),(1549,517946396499173398),(1553,810742502202212376),(1556,6107389969),(1558,1026919682631098536),(1561,828762948898177171),(1569,963872585039691799),(1571,8633895931661399801870),(1577,1135009370880311383),(1580,56630687907887),(1581,47832514355238),(1584,35738154885145),(1585,1103488573884522677),(1586,1237039),(1587,1035891142120103958),(1589,14942159963120948363279),(1591,16711983320),(1600,6863017558368784269427),(1603,7896048723000072126550),(1604,14362820694),(1605,8560329705972183711911),(1609,1013428677374115933),(1610,53332421509149),(1614,68915671633582329186009230),(1616,117659959230478),(1617,123708011643037),(1619,14351864157160289263626),(1624,7158178974346951868550),(1627,64684246648835860362362935),(1631,3154460710),(1641,8117382631936224346265),(1644,6107389999),(1651,12550815766),(1652,5838921775),(1657,522480784801194034),(1661,1425430),(1665,102815948292142),(1666,222849156487367541195838472207),(1669,12550815895),(1675,123154966773782),(1681,5838856217),(1682,100617059377302),(1683,1139547609419391129),(1686,8412557569709464420508),(1688,125356406628497),(1689,1139541007517171728),(1690,757657087291571744494617780242),(1697,7158165463545855164550),(1698,136349106503695),(1699,968376736571383955),(1703,1134986277444886544),(1709,134702725242907),(1716,9298280538115193675984),(1723,68915671624570731414888598),(1730,100609676402702),(1731,8121000024),(1732,5792971277609987088524),(1733,824241199543345166),(1736,100615380738087),(1737,105557411717167),(1739,117659958722583),(1745,824194469963718682),(1760,12281454639),(1761,69823878640316193571020950),(1763,12282347585),(1765,136903694557337),(1768,1035930174715650106),(1769,14832722058),(1777,136904701509741),(1780,136904567431383),(1781,128108541304966),(1784,1121522214183026840),(1793,50583642456123),(1795,3691192337),(1796,105561505611835),(1798,50031738937369),(1802,15033639057),(1803,102266325909520),(1804,12080783450),(1811,11744788496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084366 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa1dcc4e111a5 0x128c165423f874e 0x1f1a1d3c38700c2 0x1f543a284a3136a) (w 0xe1c11f83a70772 0x1b0c28587c4874f 0xd6c1ae83088773 0x1f2407b89010772)) (q (w 0x190c0fc87450ece 0x262c1c380610d52 0x8fc3ea83a70fa6 0xe6c3ea43098946) (w 0x574471435b847e 0x1f4c4c586a90e42 0x1f54184897f074e 0xe1c03084a3047e))) (q (q (w 0x1ad401d83b882bb 0x10ec0ae899f07d2 0xc24246848b076a 0x190c0fc835b0f8e) (w 0xe9c3e986a91316 0xe1c030823f0faa 0x1efc3b387c90e8a 0xee25187c10f96)) (q (w 0x128c4c582ed1331 0x85c2ac415d8076 0x85e34a8677029a 0xd4410b86d10b2d) (w 0x1a8c3598596842f 0x17dc2bc8217051a 0x1d9c24383b50cf2 0xc0430986430f7e)))) (q (q (q (w 0x3f408084a31316 0x8fe2a88060842f 0x4a428b86850d85 0x85c4bf848b0876) (w 0x5743de823f076a 0x133c4cf806107d2 0x1f2c3df87670f92 0x14e401d81610f82)) (q (w 0x262c309864303f2 0x328c471415d8946 0x18f44c582ed02ba 0xb2a01dc03b0946) (w 0x1334270806111a6 0xa04251803b0fa6 0x9bc5728d2c8077 0xc7c3dd415d84ea))) (q (q (w 0x7f42a941f98e8a 0x5cc30f41fd933e 0x2c40ab40e581ca 0x1260248ad500fe) (w 0x2d403f820303f9 0x3940994047808e 0xdba03fc07f133e 0x9fc0bb40b189c2)) (q (w 0x1ef44718368816b 0x46c691802104d2 0xfc04e89ee81cb 0x99412f8ad7062e) (w 0xa40c987c10f96 0x27455c87ba813b 0x643ea80e50e42 0x1ef204ec53500c2))))) (q (q (q (q (w 0x29204ec09d04d2 0x7d43de40e58f96 0x26bc3dd813d01ca 0x2743ce809919b2) (w 0x64c3df87670f92 0x2ebc3de409d8f8a 0x1f240c381f511a6 0x1e7404c87bf0ece)) (q (w 0x27629a809d04da 0x1eec04d86a90c7d 0x154c27d8ad51c06 0x18404e803b087e) (w 0xa429a87d50f8a 0x64c3e087cb0032 0x23429a8ca0813b 0x4ce04e80e58df6))) (q (q (w 0x39604e818f01c9 0x4043e980c109e5 0x26c041843f0d5e 0xebc3e2853500c2) (w 0x13ec2928ad5030e 0x274072808f1212 0x1f2c3b387c90f9a 0x15201dc03b0f82)) (q (w 0x63436787d30ab2 0x234c1f08a31031e 0xa429a87d500c2 0x1f2c3df87670032) (w 0x4ac01d85770f82 0x27437d89a7029e 0xee04e89090f8a 0x1eec454809d1211)))) (q (q (q (w 0x24240a040c18f8a 0x91c1194141813a 0x4bc0bd831d068e 0x16b42f782290222) (w 0x23c01d80c10f96 0x108a097c029013a 0x17543e78c4703e2 0x4f40a78677025e)) (q (w 0x61c06f80bb0202 0xfa448480190faa 0x133c26f899f00c2 0x1d9c3e4808f09c2) (w 0x1f1404e86fb0f7e 0x7b2047c7cb0f82 0x261c51986ed086e 0x129c094412f8f9e))) (q (q (w 0x4040a786830956 0x61c06f841f0176 0xcba06fca0f073a 0x167419681791916) (w 0x1f4c09780df0f9a 0x1bec3df87670f92 0x24943e283af09f6 0x18448487c10f96)) (q (w 0x92456b40df8a6a 0x37c1b78dcb1632 0xec060809d124a 0x2b5426f851f0a4a) (w 0x4cc3e587c1011e 0x644052403b81ca 0x27612c8674811f 0x2d2060c0cb0549)))))) (q (q (q (q (q (w 0x81c3d240b58c22 0x22604481888197 0x37e483838315f9 0x38201fc03f0271) (w 0x10c404d40e5895a 0x2574403409b9236 0x142c53c412f853a 0x4ce3ea87c50e8a)) (q (w 0x10d20abc97f107d 0xe441c685ef04f6 0x21a20b9c5730ae2 0xe341a8834f013a) (w 0xa8204ec5730aea 0xd9404e87e502ae 0x128c176877b01ee 0x31bc4888de90e66))) (q (q (w 0x1dc42ba856f03ee 0x55e0e681cb038e 0x15d42b780eb0541 0x71c0e681cb0ef6) (w 0x170c515885c81d7 0xcfc106877f07aa 0x5443b8809d0ae6 0x72c3bd843f0fca)) (q (w 0x3ac19181c7039a 0x10cc3c5409d907e 0x7340e389a70e1a 0x20fc3f281510396) (w 0x1ccc26781a081d7 0x3ac1b482ed060e 0x1dc40ab8865013a 0x2760e581cd038e)))) (q (q (q (w 0x842b8856f0471 0x15c42b7809d117a 0x37c42708c6e813b 0x71c036877081d7) (w 0x21943e581cb039a 0x17ba04ec09d01d6 0x21342b985711422 0x72c0e3879b013a)) (q (w 0x27646a883f039a 0x27604e853902e5 0x3ae04e85351099 0x27a0abc4a31189) (w 0x274426839300e2 0x7340e580eb0ef6 0x5c08b409d838e 0xa743eb400d801a))) (q (q (w 0x2740524017825e 0x29604e8394813f 0x52075c09d0445 0x2740054015813a) (w 0x4be04e83388017 0x35da0b9c09d17e5 0x274616418d813a 0x68604e820e8323)) (q (w 0x32720e3c09d1b85 0x27418e41cb813a 0x7c604e84d0839b 0x2b520fec09d1a61) (w 0x2743ec420f813a 0x36604e80d8842f 0xc9a111c09d0f49 0x2740294229813a))))) (q (q (q (q (w 0x8e604e8b7880a7 0x1a211fc09d116d 0x27408a4069813a 0x49604e8124822b) (w 0x4420ecc09d03b1 0x2740404111813a 0x3b604e80ec8103 0x1da027c09d009d)) (q (w 0x27416e4077813a 0x92604e82b2848f 0x572008c09d0021 0x274024415d813a) (w 0x11e04e80468093 0x23a03fc09d00fd 0x274065408f813a 0x60c0a8883a813b))) (q (q (w 0x30c531844a8197 0xe740eb848f08b2 0x61c0c18057012e 0x484057812284b3) (w 0x13ec14740af87de 0xa06166836884eb 0x31840b4833513c9 0x99c235428d85ee)) (q (w 0x20243a0880c853b 0x9b438042a18a6a 0xdcc1b88413084a 0x9de13b87a31022) (w 0xdd41b983710541 0x49c153427784ee 0x1d2150c2bf0516 0xa0c1c783e70222)))) (q (q (q (w 0x5e415882d70542 0x7a40f582350402 0x44600380090346 0x3760bc80dd05ad) (w 0x374007825715c5 0x8d40bc8aff0562 0x5f206ec1110346 0x9540e780d30182)) (q (w 0xdec1f38dd30362 0xac40bf807515c6 0x2d245a582f480eb 0x5f40c786a68183) (w 0x168431d40d382f6 0x5ac069824b041e 0x7bc02080670182 0x1d4009800f1272))) (q (q (w 0x5e41588019003e 0x2ac08882350402 0x4e0d180dd03ce 0x6407589df048d) (w 0xe941f3800f08a2 0x49416c80a5077e 0x4c1bc817907f6 0xeaa03ac22500cf)) (q (w 0xb640da83e7000e 0x19c1c5801307f6 0xac41d540c182f2 0x4c06a8b2d01ce) (w 0x1dc0bc80670716 0x19e00c80750182 0x89a03ac49316fd 0x5ac07585350c96))))))) (q (q (q (q (q (q (w 0x64009817900ea 0xdc3268b8280eb 0x49c15280090072 0xa0c5bf83ab044e) (w 0x5544ef85350452 0xde03a801302f2 0xb041d481bf0381 0xdc075877516fe)) (q (w 0xde40bc80a30712 0x9f403980190026 0xe3c051403980ce 0x89a01cc1790072) (w 0xe41c582b10bd2 0x3ac1588b7e80e7 0x1cc00c8013006e 0x5fc0078230806f))) (q (q (w 0x95c145850705ae 0xf0c1d2828303f6 0x91400981790dc6 0xdc03980670072) (w 0x1ecc32689168027 0xac400f853306da 0x83a01bc3430a92 0x92c1be803716ea)) (q (w 0x35a40f640378026 0x92c0148013006e 0x24c0a78184806f 0x9dc0788bfe8073) (w 0x61c0a58abc80cf 0x33c01c80670306 0x1fe43b787fb0e4a 0x29dc397407384ee)))) (q (q (q (w 0x1de158853680eb 0x28e29f80cb0fc1 0x29ba060c45b0915 0x1f7a065c5a7025e) (w 0x1be403b40d39572 0x3bc17488d281ab 0x784242858e81bb 0x33ea073c5a30632)) (q (w 0x7ec10180dd04ce 0x7d206ac2b101aa 0x94c0d382810f92 0x3ae13b8b1d0132) (w 0x1ab2088c1130d61 0x13cc27c80570746 0x12c4253898f0832 0x1e22089c277087e))) (q (q (w 0x4960d381ad182e 0x372c69382610e19 0x9e456081d8824f 0xecc5af412f80ba) (w 0x55613b853b040a 0x14dc00c83e110e1 0x5ae43588411062 0xc644dc82010151)) (q (w 0x97c132819082f3 0x5ee04c8021068e 0x2b604680ad0e1d 0x2ab439a8e150e1d) (w 0x2b429c87cd116a 0x74c08888710a02 0x142447040ad9082 0x19dc0ac84f308be))))) (q (q (q (q (w 0x18c2478399073e 0x10fc0de80910106 0x2b442785351062 0x21c442088590f12) (w 0x24613b81d30222 0x154a056c27714a9 0x3dc2518735031e 0x1424056848f0912)) (q (w 0x21643c484fb0a0a 0x29443ac80630106 0x32c2f9886e82b3 0x2b4c2df85d10b92) (w 0x1f9c1ea868b16aa 0x29e470184f3027a 0x14d4418843f02b2 0x21c442088190052))) (q (q (w 0x24604881d30222 0x2732065cc331901 0x8fc194411d823a 0x56605582b11332) (w 0x55a024c04900fd 0x14142848553015a 0x2a9c570407f89f6 0x9dc4c8415787b6)) (q (w 0x64613b868082fb 0x14620d1c2770d05 0x9dc35a41b184ee 0x6f613b88e0836b) (w 0x19da094c2770251 0x9dc33d41bf84ee 0x78613b8ace8383 0x93a0f4c277157d)))) (q (q (q (w 0x9dc28641ed84ee 0x7ee13b8c6a83df 0x532100c277194d 0x9dc522414d84ee) (w 0x89613b8d04841f 0xa120fac27703e9 0x9dc02d422784ee 0x77e13b81de80b7)) (q (w 0x33a0cfc277033d 0x9dc00240cf84ee 0x81613b8204800b 0x2ba118c27704b1) (w 0x275c14740af84ee 0x191c05a82d4846b 0x8fe6438c88816b 0x12b2122c2b10655))) (q (q (w 0x584185424b8156 0x39605580e4849f 0xb2129c2b105c1 0x3dc0eb402d81ee) (w 0x966145834484ab 0x86418789db15b9 0xda44034219852e 0xb9213bc2ed0156)) (q (w 0x9dc0e1829f06a6 0xb542fa848a84ef 0x9f617e80f909ce 0x1f54053827707e5) (w 0x25413b8786814f 0x29e16480a70e2e 0x1fdc4008151028d 0x98405041478fae)))))) (q (q (q (q (q (w 0xda402240a184e6 0x284101822884ef 0x2f34175829b0576 0x14d40048031005e) (w 0xc64428846805f 0x336442480ab1c11 0x2ae41f940a18032 0x284010826d008a)) (q (w 0x19fa050c0190156 0xd9c1b48357060a 0xe4101c1bf007a 0x1f5c3f680830036) (w 0x1f8c3b587ef0fbe 0x322400c80ab0142 0x63c09c40a18a6a 0x22841b581ff003e))) (q (q (w 0x42c2708a2905d2 0x2ac18d802b03ee 0x314a09cc0a10012 0x348c39141f79572) (w 0x322409c801903ee 0x88a0fbc0210a6a 0x34940b882eb0232 0x7dc00381e5169a)) (q (w 0x5c16d41ff805e 0x28a42a282bd03ba 0x230c18784cb07f2 0x28400c80090156) (w 0x2c19280d48013 0xbc0038b4d0012 0x7dc01a80ef0142 0x3dc117400983fe)))) (q (q (q (w 0x4e400487d70e4a 0x2629a80ab1912 0x5e056850909e5 0x177424784a9152a) (w 0x4f40a78331087e 0x2400d80f7174e 0x1fd404187fb0ede 0x6440387f70a6a)) (q (w 0xb4200dc0ab01c2 0x201417581f30c26 0x6c392802b0216 0x2ac40387f50fee) (w 0x7ac00485350032 0x1e541f083768037 0x184c04180630bfa 0x17f2015c43f19e6))) (q (q (w 0x1a942ac85f71a6a 0x1c6c0d181910d9e 0x348c1f0808300c6 0x3bc6c5402f887e) (w 0x18e6e0801a806b 0x26dc10481890b21 0x8434e81eb15f6 0x18e00d800900c6)) (q (w 0xaa417683690035 0x6e031800903d6 0xa8c0e8820d197d 0x18e632800903e6) (w 0x24175806502e5 0x2b8c10689c318ca 0x6c03181d3000e 0x8cc03280d88143))))) (q (q (q (q (w 0x93400480070142 0xda419d40a198ca 0xba417582ed04fe 0x14d40318c650156) (w 0x28430c820b0036 0x18c0e98009000e 0x1a7405c40638036 0x87412d8085179a)) (q (w 0x18c01081e50156 0x28600d85350012 0x99c0b98d0b05d5 0x8400480a103ca) (w 0x74c1aa40a180c6 0x7940508b6d112e 0x2400d80630042 0x310c36c4007800e))) (q (q (w 0x314c1b187df0fce 0x2fc402040099912 0x18e1ce84188037 0x28656085290491) (w 0xa72045c08b15f5 0x98411585d3145a 0x3664fa8384815b 0x33a085cad303e1)) (q (w 0x1d9c3e481398346 0x2c742ca80f301e2 0x52c0d140f18072 0x19c0c38183012e) (w 0xe43b387c9019e 0x1c2c37a813883d7 0x1cc0a582690273 0x22d417b8183012e)))) (q (q (q (w 0x840f580f51c0e 0x7ce08d803901e2 0x4ac10f861b0041 0x7cc4fd87c5163a) (w 0x9a403941f38236 0x25c14483690272 0x3d470388b505aa 0xe407881eb0042)) (q (w 0x9a43fb40f18236 0x4ac010870706d2 0x7cc07889fb163a 0x2ac18940f18236) (w 0x8941a6836683d7 0x2a0c12741f38efa 0x68414a81af03e6 0x203c0c881bb046e))) (q (q (w 0x99409e877d107a 0xbfc176812b0e0e 0x24c04b81eb0606 0x2ac3fb8183030e) (w 0x3c458e802103ca 0x1f7a0c8c53500ee 0x5240d787510216 0x7940c880b7027e)) (q (w 0x9940c1813d101e 0x2c74010812b0e0e 0x42e29a807701e2 0x52664084990995) (w 0x211c08580a905d2 0x1fdc0f582ed060e 0x14d403b80f10156 0x185420e8c108217)))))))) (q (q (q (q (q (q (q (w 0xd4455b854307ca 0x211c5ae87df049e 0xbb4187892106ca 0x4f405587f70236) (w 0x185420e81b08323 0x2adc2a183e51316 0x46c4238b5d060e 0x77c42441a1907a)) (q (w 0x68432a80a10946 0x1f7c021824f03d2 0x64417282930516 0x20f440781c50392) (w 0x3c405587f70efa 0x3cc077853500ee 0xfb42a040a18216 0xda2079c41d082a))) (q (q (w 0x2ac3fb8191823e 0x2d9470c87068343 0x1dc07880a10342 0x1c1a050c10b0a6a) (w 0x2844d389af012a 0x25c0a581be812b 0xe403381870306 0x4e4139846a80cf)) (q (w 0x261432a8aad061e 0x17e422e86110a02 0xc0db87950352 0x19c0d581ad0002) (w 0x33c0da81bd0dce 0x12fc25180390a56 0x12000c4bd0972 0xe40c38885012e)))) (q (q (q (w 0x17dc22281910007 0x159c0dc87850bf2 0x616480010ada 0x21640c2840f0af5) (w 0x17dc431812f09da 0x159c6c388670e16 0x106c27d856d0ad2 0x6a435887988143)) (q (w 0x28406781bd00ce 0x2d9427d84fd0842 0x4502853f0a86 0x2ac04a852b00e6) (w 0x46c29a807701e2 0x3640c48aba8003 0x19e29a80770d62 0xb7c5e9806503b1))) (q (q (w 0x8ea032c59b00ba 0x2b4c3f64073812e 0x61204ac13d02a2 0x2a40a4407380e6) (w 0x14d403b81e715f6 0x14d4013831b0143 0x166c5e98348819f 0x33c29a807705be)) (q (w 0x17ac21740d98cb6 0x36439e8065180e 0x36600080cf0e52 0x308c03285e11441) (w 0x406c8319061e 0x59c03240d9819e 0x1cb406c873d0a02 0x308a032c001019e))))) (q (q (q (q (w 0x4f4391827315a6 0x1bc4537807302ca 0x281455684210946 0x2ac392850113e2) (w 0x1062067c71b0e62 0x1b6c0df80970742 0xf6c2ab8157017e 0xe438d81110e6e)) (q (w 0x33c06cc73d0e5a 0x74c39687350a56 0x12844ed834a819f 0x228445f84d51bd6) (w 0x33c013810f0636 0x429a807700ca 0x4dc059805080cb 0x6941c5846f026a))) (q (q (w 0x3a2028c8a113b6 0x242c15e8d4303e2 0xeb41c583c10192 0x228402884a106f2) (w 0x14d4013807717c6 0x9da028c337021e 0x32611c80b384be 0x632067c0ab0536)) (q (w 0xbb406780e991ca 0xbba067c379061a 0x2ac565836903a2 0x10405580b3072e) (w 0x33c007801507ce 0x74c01383ad0712 0x72a007c30d05da 0x3c0b881e50066)))) (q (q (q (w 0x17f2007c30d004e 0x9fc597836912da 0x2ac5b181710016 0x74c19b810f004e) (w 0x1f5a005c53500ee 0xc42019c7f702a2 0x10dc00580e90192 0xc3400784a106fa)) (q (w 0x2ac03b805105da 0xcdc0878535004e 0xbb41b480e48017 0x14d4013810f15f6) (w 0x97c6a7400b8016 0x3e27d80270ce2 0x1a400a82390535 0x3e01381d5001e))) (q (q (w 0x24646a7818b03b9 0x181414982bd128a 0x109427d800f07ea 0x2c25185430a7e) (w 0x14d403b810f066e 0x9b445c400b80ca 0x1cb429580d90cb6 0x308a007c73503a6)) (q (w 0x1c64468806704ce 0x27c464a84fb0e7a 0x1cb4394800f0a82 0x429a807700ca) (w 0x9b4378400f8016 0x4005800f084a 0x8404c81f4801f 0x1c94398871b001e)))))) (q (q (q (q (q (w 0x2e00080ab0016 0x1c9413680eb0041 0x3e21286f104f6 0xf9439d8ac101d9) (w 0x8404286f1037a 0x26bc0c289a70402 0x14ac38d87310306 0x5622f84fb0072)) (q (w 0x8c1d981bf0409 0x52c2778413082a 0x150c39e80150083 0xe400789f10a82) (w 0x1c8439687310e36 0x5601c8040801f 0x1d440c58cd301d9 0x117c27d81bd0a26))) (q (q (w 0x62c084803e8083 0x1d4454185c505da 0x4fc3ef834705aa 0x6fc0a680b70512) (w 0x25c0c087070082 0x9c042808d0126 0x1dc000800b001e 0x203c09e84a30a6a)) (q (w 0x4a402f81a2807f 0x3cc20a80ff01f6 0x5422f803f030e 0x96201fc5410a86) (w 0x85c45f88dd040e 0x89c3ef8b51068e 0x23438382690fee 0xf941d98847082e)))) (q (q (q (w 0x9c09e8015007e 0x14d4000800b001e 0x246201fc5430a82 0xb1469381350316) (w 0x9c45f88dd013a 0x97c34e80418a6a 0x211a028c535004e 0x2c007805100da)) (q (w 0x150c25185410002 0x5640cb815c80a3 0x2c00780510fee 0x19c442440518002) (w 0x25242fd865f0c22 0x111c02887df050e 0x14d403b847f0e0e 0x150c2a0845f09f6))) (q (q (w 0x60c07d80ef134e 0x1463608185010a 0x18446a78d330cdd 0x15fc16785fb04da) (w 0x104c27582110ab2 0x5541f283b3077a 0x1ba402889f1040a 0x24c0d181bf0d9e)) (q (w 0x6144d380ff01f6 0x3c013803f0306 0x14d403b80010016 0xfe2a1854108be) (w 0x17ea028c1c10209 0x14405e8445127a 0x1f540c18185012e 0x1f144f88039002a))))) (q (q (q (q (w 0x1dc000800b007e 0x13ec2a1853508fe 0x23743ca40158a82 0x17e417686410c22) (w 0x69c0d6876705a6 0xfe29a80770356 0x16cc3f180ad10b5 0x27c4275828710ce)) (q (w 0x1f2441e85f70bf2 0x542b685670ad6 0x9c2a08543007e 0x1dc000800b001e) (w 0x9b437d40158a6a 0x4005800f004e 0xfe00a84250a6a 0x231a028c06d0dfd))) (q (q (w 0x3c013826d04d6 0x5421280010016 0x1bf201fc535007e 0x59403988dd1ab6) (w 0x1bfc6a787170642 0x1c2c37a81270e1a 0x9c130826d04d6 0x372c00a84250842)) (q (w 0x2c007803f09aa 0x389c29a80770002 0x3c0138015084a 0x629a80010016) (w 0x1f841368c290e11 0x1a4429a80011076 0x441d87e102a2 0x268442a400b8a6a)))) (q (q (q (w 0x1f1c0fa824a801f 0x9c04c872f0b2a 0x442587810042 0x2f3c42840158a6a) (w 0xd9c554869b092a 0x213c0f282570f06 0x351c05080a903a6 0x1dc176830305fe)) (q (w 0x93400583331096 0xe405587f9002a 0xda429a80011076 0x14d400080ab0ff2) (w 0x405587f9001e 0x16c4384400f8a6a 0x43c034825f16d2 0x429a800f0e5e))) (q (q (w 0x2b32007c0150016 0x2bcc02088dd042a 0x1b41b4885505da 0x9a412f80ed0ff2) (w 0x269c04280ef0e12 0x2c41d81850306 0x400787c7002a 0xafc02940278a6a)) (q (w 0xd1c1a288dd040e 0xda442a82ed117e 0x24340ac87f900da 0x1f1c0058027027a) (w 0x2e29a8001001e 0x345c1348b870ff1 0x1f1c005872f01ea 0x14d40008015001e))))))) (q (q (q (q (q (q (w 0xb0c15d81768003 0xc1c07088e28017 0x12341d88542801f 0x5628881ef00b6) (w 0x14da013c14b0305 0x94658403f8002 0x7c438e8344804b 0x14e49089308083)) (q (w 0x16e1878c630ca9 0x44058c8900c2 0x7ec17d813080cb 0x2d4413f802105aa) (w 0x28ec013813d068a 0x3e4425878100ea 0x19e11b80011056 0x60c58e813d1a05))) (q (q (w 0x5a404a884680e7 0x46448075896a 0x2561a88da280ef 0x1cb439280a182a2) (w 0x6462987dd00ee 0x1de01f80011912 0x1dc5c688e3196d 0x306a03bc0010fba)) (q (w 0x2e3446986d3126a 0x1f7464480770156 0x8fc56940778002 0x1fd4260817d0e9e) (w 0x20dc3bc88291072 0x6403a80ab0002 0x1c03b800102a6 0x4040024075807e)))) (q (q (q (w 0xe4001ccf30006 0x1cb439e86130106 0x1d438d873b0e56 0x415680190592) (w 0x1603b8333007e 0x446988e31511 0x9fc046815e80eb 0x1d41b68345033a)) (q (w 0x61c0c1813d1242 0x145c6806111a6 0x401f801900ee 0x12d407b8030800b) (w 0x2ac04a872480eb 0x22140a888d300ef 0x314c03a872d012b 0x6400087dd1912))) (q (q (w 0x26843fa4075807e 0x2b600088370e56 0x61c09e817b1a89 0x2ce25a80f702d2) (w 0x20c01c803d0005 0x1cb439e87250c26 0x2b4059871b0e76 0x1400c82c90156)) (q (w 0xe01f80750666 0x10440c9807f09e5 0x1e5452d8d450106 0x1a62002c84710fa) (w 0x78402a86d907c2 0x12d438d872d0e7a 0x15c2408023000a 0x234c0c381830482))))) (q (q (q (q (w 0x54c0018b8d00c2 0x401f80190052 0x1cc08f83648007 0xd1411f874f06b2) (w 0x1fd40bc80250ef6 0x1cac40580651072 0x6425180011912 0xfc00380ab0006)) (q (w 0x17341ab8664800b 0xc0c0df81bd0cfe 0x840f38009024a 0x2c740198057012e) (w 0x54c0558169030e 0x45c02d80b718a6 0xa2c17280ef001a 0xc3c26586550c22))) (q (q (w 0x40e281c9055a 0x1c00180190946 0x1425484b3007e 0x221407686fc8013) (w 0x840c3808d010a 0x64c649400d963a 0x343ef870702ca 0x61c2388033011a)) (q (w 0x2ac014816901ee 0xc00c84a318a6 0x360048005007e 0x3dc01ec07300e1) (w 0x128c004800d02f2 0x2601f80050006 0x102006c15100ed 0x1c8c0bc805b004a)))) (q (q (q (w 0x10fc5288719001a 0x24394872d0e7a 0x642518007000a 0x5a002c003007e) (w 0x20c247876b131e 0x5a402b843f1c1a 0xca004c187012e 0xa3460d819314c2)) (q (w 0x50400487df0e0e 0x5a40c38471011a 0x314c000806102a6 0x12cc01f88d30032) (w 0x400280610952 0x40b480608013 0xf415a8020802f 0x643ea8bcb0b2a))) (q (q (w 0x1061cb800100c2 0x8401682b510d5 0x348c01e86d907c2 0x10421f848f072e) (w 0x4030843f091e 0x3b4383402d80a6 0x1f142ca812b0042 0x14c0c38085005a)) (q (w 0x128c0048017027a 0x400288d30006 0x2b6439b4003807e 0xf84391813d0042) (w 0x1c843698183163a 0x234c001872d0e7a 0x64000800500c2 0x1bc00f4003807e)))))) (q (q (q (q (q (w 0x260558007000b 0xaac00080611912 0x5e01f80190006 0x7c11e8ad30165) (w 0x4055800702fe 0x6f42e58250805b 0xd1c0df8875041a 0x53c0108097023a)) (q (w 0x9c58e8187027a 0x1d40168b8d0306 0x21f4431879501ee 0x12d425984a9108e) (w 0xfc00c8001002e 0x202c00440178006 0xb600080611912 0x210201ec25f0df9))) (q (q (w 0x385a020c77d0462 0x2c740c38021011a 0x91c020405b910a 0xa425180f700b6) (w 0xfc00180d5005a 0x8f41a24041802e 0x1c0e1817f003e 0x14a02dc0010156)) (q (w 0x1cc0c18229027a 0xb407b80658002 0x5c020807381aa 0x5e001803f0946) (w 0x1d439480030011 0x56a004c03f002e 0x1c6409e86f1011e 0x234c52489cd0256)))) (q (q (q (w 0xc03a8009171a 0x5c39680010e56 0x404a87228013 0x5c00c873d0e5a) (w 0x234c0324017807e 0x2406a801700b6 0xc01f84a30002 0x234c13e82ca8007)) (q (w 0x10f43e2400982de 0x10653380b4802f 0x262c41c405b85fa 0x14032c0010032) (w 0x2ac00387f5060e 0x18441b8c891016 0x184c06640058002 0x244bf80ab1092))) (q (q (w 0xfc002816f0032 0x1407b80010006 0x21ba004c003007e 0x75c3e6407584aa) (w 0x12341b18dd080ef 0xc1c00c800318a6 0x76c00f800705ce 0x1dc00180130156)) (q (w 0x1d407b80130006 0x6400482ab0026 0x1de001803f000a 0x24009805b00e9) (w 0xc002807701f2 0x1bc0264005807e 0x1c3fa830700ca 0x20dc644880b0156))))) (q (q (q (q (w 0x21f2032c00100c2 0x1de423887507c2 0xaac55c806f0fd9 0x1f4c00387d310fa) (w 0x1fe02688050032 0x35c13f88870fd9 0x201403f892f05aa 0x3dc00c887d0012)) (q (w 0xc01f800500ca 0x2040e880c680ff 0x328c176800b18b6 0x122c38a843704de) (w 0x23141cb8a5b0256 0x3dc03f80ab0fa6 0x14032884700ea 0x2e0048003007e))) (q (q (w 0xc1c0ed8b1d001d 0x36c15b8686801f 0x7415c8467086e 0x48c090848d0916) (w 0x221401380570c22 0x5840c181870c8e 0x744d087f6803b 0x10401d401d809a)) (q (w 0x194005800f003a 0xfc004804d0006 0x1bc621400f800a 0x3a00ec8d306c6) (w 0x14001806501ee 0xa440c1400f807e 0x2402d803b0f8a 0xc00280650016)))) (q (q (q (w 0x400780ab11a6 0x7b410d4005807e 0x22a41a0834d00b2 0x70c3918151067a) (w 0x37417281d104fe 0x1cc417683050602 0x234c077873b0e36 0x14395810101fa)) (q (w 0x25fc00940098002 0x1cb4005c1d70e6a 0xb9413f802a801f 0x1cec00186af1672) (w 0x1439e80010e56 0x1ca4004801c804f 0x9c00f8001000a 0x3bc4698101000e))) (q (q (w 0xfc00c873d001e 0x439580030e5a 0x2600287250b5e 0x14da007c019007d) (w 0x1cac00188d30016 0x1cb400480ab0002 0x234c0434009800a 0x1bc44a281fc8017)) (q (w 0xbb421284fb05ca 0x150c29f80ef11a6 0x1cec0018087128e 0x6439780010e56) (w 0xf84396401d800a 0x2439b80010e56 0x1400e873d000a 0xe450e8202804f))))))))) (q (q (q (q (q (q (q (w 0xc39683db017e 0x1cac39d871b0e62 0x1cf439287370002 0x260048005003a) (w 0x13b404f81950441 0xbcc5918719041e 0x4f40a2814f0046 0x61c46280410e46)) (q (w 0x1cec00188850306 0x9c00287210e56 0x400480ab11a6 0x3222002c0050e5a) (w 0x1d3a004c00119ce 0xbb44cb8345047e 0x9400480ef05ca 0xc502882b000e))) (q (q (w 0x202c6448061000a 0x3c41480011072 0x302004c0010fea 0xec4011805707de) (w 0x12340c181870a7e 0x1df441e81631076 0x2a4065400f92fe 0x8447d81e701be)) (q (w 0xda46918c6705da 0x3c0c38007010a 0x25fc00280010fee 0x3e001800901ee) (w 0x1fdc3e2821f06d1 0x2407b897f001e 0xb429b40098006 0x7a007c0090002)))) (q (q (q (w 0x68c00a401d8076 0x13b43be883d1076 0x30c02b80a3156a 0x123401181830916) (w 0x410c4015830e 0x8412f87c2804f 0x61c04c808d009e 0x401382290006)) (q (w 0x3dc01f800501aa 0xd82013c009001e 0xae051801509f6 0x248423483cd0ca5) (w 0xb1c0b4813d00a6 0x3dc00180010056 0xb52015c0050286 0x25c14682f7041e))) (q (q (w 0x60c0c3803300ae 0x2b72016c01d01ee 0xb1c2a2854d15d2 0xac00f802d00e6) (w 0x240028001055a 0x52015c027001e 0x1f1a00ac0a304ea 0x2ba020c83b00ce)) (q (w 0x5c3be883d043e 0x10421e853f0a86 0x61c02b848d0046 0x8a400a80270306) (w 0x3dc06a80010056 0xc0028009001e 0xbc41b48032802b 0x3c07b802d0306))))) (q (q (q (q (w 0x240138015003a 0x90c5208346802f 0x15142a684d7153e 0x5400f801700e6) (w 0x406a802b0452 0x3c07b8009000a 0x166c044809a8013 0xc11a400f8002)) (q (w 0x2c743dc4015800a 0x24055800111a6 0x5d413882288013 0x5e06a80010b36) (w 0x40778bd311a5 0xc2cd8087000a 0x24000872b000a 0x308c50f805c8047))) (q (q (w 0x24002800301ce 0x1cac001800b0002 0x1cbc01180090002 0x17c031400b8012) (w 0x271c2218093030a 0x150c08083a30842 0x1cd41ce81d70a7e 0x1c6c39880030016)) (q (w 0x2439780010e56 0x281400a873c8017 0x2439780030e5a 0x9446d400b8016) (w 0x3401787230042 0x234c0818101000e 0x1ca4002897f01de 0x1abc39a80190e7a)))) (q (q (q (w 0x1cb400180010e56 0x16ca00ac0090016 0x68c367855b1bc6 0xc05f8039143a) (w 0x4395871b000a 0x1cdc1ed85770052 0x2c39680150026 0x3439140238012)) (q (w 0x75c469800700de 0x5400f80230e6a 0x439587290006 0x2c00c873d0e5a) (w 0x5400b400b8012 0x2ac46981d70e6a 0x14004872b0016 0x37a001c0010006))) (q (q (w 0x23ec3a18afb020e 0x61c1b4808505da 0x160f380030002 0x260298b510445) (w 0x464485bd00d1 0x2e00080610006 0x208c03d832517b1 0x5b4265400d8006)) (q (w 0x56001831b0cae 0x61c09e80850011 0xc0818dcb0306 0x22c07780048013) (w 0xfc13382610102 0x112002c24d01c2 0x71a00bc0991b0a 0x2c7409e80ef16d2)))))) (q (q (q (q (q (w 0x5c011c003135e 0x362200bc0050042 0x3bc60980e30092 0x2c74011813d0086) (w 0x2040cc8021135e 0x5c001827904e6 0x2a002c03f000a 0x2e0008c890cc2)) (q (w 0x44c2e3822d0019 0x128c08083d5002a 0x10fc35786d90e82 0x361ce89d316de) (w 0x1c400680d31091 0x40a98019064a 0x2a2a00acb6f0016 0x2db403581731272))) (q (q (w 0x1c400687f6802f 0x54c0488125002a 0x5c192800b0002 0xfc00281d316de) (w 0x63413c87048017 0x1de43fa8b2f033e 0x3600180011912 0x33cc1db8461131d)) (q (w 0xfac35d83e30d5e 0x404507805f0346 0x9fc006812518b2 0x26407780bb12e6) (w 0x1c04889af163a 0xfc0a981d30b5e 0x2c0108001000a 0x40f18b40800b)))) (q (q (q (w 0x140c4803f000e 0x1d3c11f83468017 0x20e45e78a57041a 0x464488331052) (w 0x389a006c0070032 0x1d0200ac6d90256 0x5e4248315087e 0x8e1f080a10fd1)) (q (w 0x1f7c5c48d9106c5 0x8e1ce80231086 0x5c011803300f9 0x14000816b073a) (w 0x1a200bc03f0032 0x54077801704c2 0x140b58003001a 0x3601f80010016))) (q (q (w 0x26458e80350171 0x4005800d0042 0x2ae470b4005800a 0x60c0958033156a) (w 0x4ca005c03f0032 0x2c081803b00f2 0x14030803f0032 0x1543e9400b8002)) (q (w 0x3c2aa87c50faa 0x20400586b9023a 0x18400c826704c2 0x3601f8001000a) (w 0x34404c8a3b0075 0x1840068021001f 0x3601f8001000a 0x21243ea86d30fdd))))) (q (q (q (q (w 0x1f540368806802f 0x1f3c1f087c48047 0xbe41f087f6804b 0x184c3228025125a) (w 0x1403080770046 0x164c01f80190002 0x6245ba809b122e 0xfc0008019001a)) (q (w 0x212402587d4801b 0x74c35c800a8047 0x3c030400b801a 0x40c012400f8002) (w 0x2c0b580150046 0x18400c800f0042 0x3401f8001000a 0x82005c25d000b))) (q (q (w 0x2c038400d801e 0x4055806104c6 0x14001819b15ca 0x2ac01f800d007e) (w 0x4641714005800a 0x1400181e7061a 0x2bc412e82288017 0x3e00280030002)) (q (w 0x5600281c50399 0x14122812d09c9 0x9600281cc8047 0x3bc0c38ab90425) (w 0xfc00180810992 0x984005824d01c2 0x9b401f801907e6 0xd7c17c80308017)))) (q (q (q (w 0x40c0c1803306d2 0x1400e80011912 0x2e0058027807e 0x51c644402b9b8e) (w 0x84015802d8002 0x1401f80130016 0xbe674801c8057 0x322400580210056)) (q (w 0x2e002803f0002 0x25c1578335041d 0x28ec4e689e50126 0xbb4308810d0cce) (w 0x168400e81150ca2 0x148c1bf80a509c6 0x154c27d80370a3e 0xa4009800b09c2))) (q (q (w 0x63c00c80011912 0xfc0018005003e 0x9841c0801a8017 0x106407783d504ce) (w 0x1bf41ce808d0256 0x322400280030fce 0x1141f98ab90002 0x9b401f80190016)) (q (w 0x6400280a68027 0x2646c5401b807e 0x2ae46c9402b8fae 0x2c74077801b0056) (w 0x4e00980318042 0x4640e780110365 0x10dc37e82a50023 0xf6c0318741011a))))))) (q (q (q (q (w 0x1f7c3f387e9073a 0x1c0008c89000a 0x4201ac03f0dda 0x4601f8007000a) (w 0x14001829904a5 0x4ea01bc03f0032 0x4600580350022 0x2c740778ab90055)) (q (w 0x6c0088021005a 0xdc01f80190556 0x1400580130dda 0x984018400b804e) (w 0x35400080b10452 0xfc0058003000a 0x59401e80208023 0x2640468033156a))) (q (q (w 0x8a400c81870306 0x154c27d80d50162 0x63c014800b09c2 0x3224081801f0006) (w 0x14008801d0002 0x7e46cb400b807e 0x140218471139a 0x2ac0008c89002e)) (q (w 0x4601f80190016 0x2c740108263001d 0x3224008803b0206 0x2c01f80ab0002) (w 0x5fc1bf806e8017 0xfc0028001000e 0x4ac0288d44800f 0x27406a8ac5008e)))) (q (q (q (w 0x4f45a880150452 0x40c0c38183010a 0x40038061003a 0x7c0c7800b0052) (w 0x3e002803f0006 0x46003802f00c1 0x2c000800f0042 0x3e002803f003e)) (q (w 0x9fc16a812b0189 0x9437680470582 0x60c042813d023a 0xc0c78029030e) (w 0x1c030801d0206 0x2c00f80230002 0xfc00c82ab001e 0x1384004400f800a))) (q (q (w 0x740308003001e 0x1401f801f000e 0x7a001c0010016 0x2c002803f0022) (w 0x600180210002 0x4055826b0019 0x7e 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h88 h94 h95 h109 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084366 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4074,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1000 82),(R u98 Z1943 98),Z2947⟩,⟨(R Z296 u66 66),Z1236,Z2172,Z3325⟩,⟨(R u15 Z530 15),Z1407,Z2332,Z3904⟩,⟨(R u15 Z735 15),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3999⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4098,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1053,(R u39 Z2016 39),Z2992⟩,⟨(R (R Z350 u79 79) u103 103),Z1274,(R Z2220 u123 123),Z3553⟩,⟨(R (R Z588 u16 16) u140 140),Z1436,Z2369,Z3923⟩,⟨(R Z827 u79 79),(R u39 Z1765 39),Z2681,Z4019⟩⟩,⟨⟨⟨Z175,(R Z4127 u109 109),Z175,Z175⟩,(R u88 (R u82 Z1103 82) 88),Z2077,Z3087⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2243,Z3706⟩,⟨(R u15 Z620 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3942⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z4037⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4148,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u120 (R u88 Z1212 88) 120),(R u34 Z2131 34),Z3197⟩,⟨Z491,Z1381,Z2268,Z3823⟩,⟨Z671,Z1606,Z2537,Z3960⟩,⟨Z952,Z1872,(R u120 Z2794 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 Z307 39),Z1251,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3424⟩,⟨Z542,Z1415,Z2337,Z3909⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2636,Z4005⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4114 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u120 Z2051 120),Z2998⟩,⟨(R (R (R Z377 u16 16) u24 24) u136 136),Z1285,Z2227,Z3602⟩,⟨Z596,Z1440,Z2375,Z3927⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R u120 Z2692 120),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z185,(R Z4132 u109 109),Z185,Z185⟩,(R u88 (R u82 Z1115 82) 88),Z2088,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z440 65),Z1341,Z2253,Z3756⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),(R u111 Z2465 111),Z3946⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),Z2753,Z4042⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4152,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1216 88),(R u98 Z2145 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z504,(R (R Z1392 u95 95) u123 123),Z2275,Z3849⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64) u160 160),(R u34 (R u18 Z2557 18) 34),Z3984⟩,⟨Z962,Z1905,(R u120 (R u88 Z2898 88) 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4085,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1032,(R u39 Z1971 39),Z2965⟩,⟨(R u15 Z314 15),Z1260,(R u111 Z2197 111),Z3491⟩,⟨Z554,Z1425,Z2343,Z3913⟩,⟨Z817,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,(R u120 Z2056 120),Z3007⟩,⟨Z392,(R u18 Z1297 18),Z2231,Z3635⟩,⟨Z612,Z1446,(R Z2379 u109 109),Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2706,Z4028⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),(R Z2112 u109 109),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R (R Z1362 u31 31) u155 155),Z2257,Z3793⟩,⟨(R u15 Z634 15),Z1504,Z2476,(R Z3951 u109 109)⟩,⟨Z917,(R u98 Z1841 98),(R Z2779 u56 56),Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u120 (R u88 Z1223 88) 120),(R u98 Z2154 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z513 15),Z1397,Z2294,Z3895⟩,⟨Z706,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3988⟩,⟨Z966,(R u34 Z1917 34),Z2912,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4092,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1044,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2972⟩,⟨(R u39 (R u15 Z320 15) 39),Z1267,(R u111 Z2203 111),Z3505⟩,⟨(R Z564 u79 79),Z1429,Z2354,Z3918⟩,⟨Z821,(R u39 Z1751 39),(R Z2673 u56 56),Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2065,Z3016⟩,⟨(R u1 Z411 1),(R u18 Z1308 18),Z2236,Z3644⟩,⟨Z616,Z1464,Z2435,Z3937⟩,⟨(R u18 Z898 18),(R u34 Z1811 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4033⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1161 88),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨Z455,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2262,Z3800⟩,⟨(R (R Z666 u79 79) u109 109),Z1516,Z2511,Z3955⟩,⟨Z948,(R u39 Z1855 39),Z2787,Z4051⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,(R u120 (R u88 Z1227 88) 120),(R u98 Z2161 98),Z3318⟩,⟨Z522,Z1401,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3900⟩,⟨(R Z720 u94 94),(R u98 (R u65 Z1689 65) 98),Z2597,Z3995⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u88 (R u82 Z1007 82) 88),(R u98 Z1944 98),Z2948⟩,⟨(R Z298 u66 66),Z1239,Z2174,Z3327⟩,⟨(R u15 Z531 15),Z1411,Z2333,Z3905⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1730 98),Z2623,Z4000⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,(R u39 Z2018 39),Z2994⟩,⟨(R (R Z351 u79 79) u103 103),Z1277,Z2223,Z3559⟩,⟨(R (R Z590 u16 16) u140 140),Z1437,Z2370,Z3924⟩,⟨(R Z828 u79 79),Z1770,Z2682,Z4020⟩⟩,⟨⟨⟨Z176,(R Z4128 u109 109),Z176,Z176⟩,(R u82 Z1108 82),Z2080,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2247,Z3726⟩,⟨(R u15 Z621 15),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3943⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z4039⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4149,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1213 88),(R u34 Z2134 34),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2269,Z3842⟩,⟨Z679,(R (R (R (R Z1628 u24 24) u31 31) u64 64) u160 160),Z2538,Z3981⟩,⟨Z953,Z1877,Z2799,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R u39 Z1959 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u15 Z308 15),Z1254,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3445⟩,⟨Z546,Z1421,Z2339,Z3910⟩,⟨Z814,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,Z2052,Z3001⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),Z1286,Z2228,Z3613⟩,⟨Z597,Z1441,(R Z2376 u109 109),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u103 103),Z2693,Z4025⟩⟩,⟨⟨⟨Z186,Z4133,Z186,Z186⟩,(R u82 Z1121 82),Z2089,Z3111⟩,⟨(R u65 Z441 65),Z1343,Z2254,Z3765⟩,⟨(R u15 Z631 15),Z1501,(R u111 Z2466 111),Z3947⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),Z2761,Z4043⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u120 (R u88 Z1217 88) 120),(R u98 Z2148 98),Z3220⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),Z2281,Z3854⟩,⟨Z701,(R u88 Z1649 88),(R u34 (R u18 Z2560 18) 34),Z3985⟩,⟨Z963,(R u34 Z1906 34),(R u120 (R u88 Z2901 88) 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1038,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2966⟩,⟨(R u39 (R u15 Z315 15) 39),Z1262,Z2198,Z3493⟩,⟨Z558,Z1426,Z2344,Z3915⟩,⟨Z818,(R u98 Z1742 98),Z2647,Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4119,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,(R u120 Z2057 120),Z3010⟩,⟨(R u88 Z396 88),(R u18 Z1299 18),Z2232,Z3637⟩,⟨Z613,Z1447,(R Z2380 u109 109),Z3933⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4029⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),(R Z2115 u109 109),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z449 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2258,Z3794⟩,⟨Z643,Z1510,(R Z2487 u128 128),Z3952⟩,⟨Z935,Z1850,(R u120 Z2781 120),Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4159,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u120 (R u88 Z1224 88) 120),(R u98 Z2157 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1398,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3896⟩,⟨Z715,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3990⟩,⟨Z967,(R u34 Z1923 34),Z2920,Z4066⟩⟩⟩,⟨⟨⟨⟨Z88,Z4093,Z88,Z88⟩,Z1046,Z2011,Z2989⟩,⟨Z329,Z1268,(R u111 Z2207 111),Z3517⟩,⟨Z565,Z1430,Z2355,Z3920⟩,⟨Z822,(R u39 Z1752 39),(R u120 Z2678 120),Z4016⟩⟩,⟨⟨⟨Z139,(R Z4124 u109 109),Z139,Z139⟩,(R u18 Z1083 18),Z2067,Z3017⟩,⟨(R u1 Z417 1),(R u82 Z1316 82),Z2240,Z3670⟩,⟨Z617,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2446,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),Z2732,Z4034⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3177⟩,⟨(R Z484 u2 2),Z1369,Z2265,Z3810⟩,⟨(R (R Z667 u79 79) u109 109),Z1519,Z2512,Z3956⟩,⟨Z949,(R u39 Z1866 39),Z2788,Z4052⟩⟩,⟨⟨⟨Z276,Z4166,Z276,Z276⟩,(R u120 (R u88 Z1228 88) 120),(R u98 Z2163 98),Z3319⟩,⟨(R u15 Z524 15),Z1402,Z2329,Z3901⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3996⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1937 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4077,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 (R u82 Z1008 82) 88),(R u98 Z1948 98),Z2958⟩,⟨Z300,Z1247,Z2179,Z3328⟩,⟨Z536,Z1412,Z2335,Z3907⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1731 98),Z2624,Z4001⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1058,(R u39 Z2020 39),Z2995⟩,⟨(R (R Z352 u79 79) u103 103),Z1280,Z2224,Z3560⟩,⟨Z594,Z1438,Z2371,Z3925⟩,⟨Z830,Z1780,(R u120 Z2690 120),Z4021⟩⟩,⟨⟨⟨Z177,(R Z4130 u109 109),Z177,Z177⟩,(R u82 Z1109 82),Z2083,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),Z2250,Z3742⟩,⟨(R u15 Z622 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u111 Z2462 111),Z3944⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R Z2751 u125 125),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4150,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1214 88),(R u34 Z2135 34),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),Z2271,Z3847⟩,⟨Z681,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2539,Z3982⟩,⟨Z960,Z1888,Z2804,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4083 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R u39 Z1962 39),(R Z2962 u123 123)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1256,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3488⟩,⟨Z547,Z1423,Z2341,Z3911⟩,⟨Z815,(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,(R u120 Z2054 120),Z3003⟩,⟨Z384,Z1288,Z2229,Z3632⟩,⟨Z599,Z1442,(R Z2377 u109 109),(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u103 103),Z2697,Z4026⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,Z1129,Z2093,Z3112⟩,⟨(R u65 Z443 65),Z1349,Z2255,Z3773⟩,⟨(R u15 Z632 15),Z1502,(R u111 Z2468 111),Z3948⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2773,Z4044⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u120 (R u88 Z1218 88) 120),(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1394,Z2283,Z3866⟩,⟨Z702,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3986⟩,⟨Z964,(R u34 Z1910 34),(R u120 (R u88 Z2904 88) 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2968⟩,⟨(R u15 Z317 15),Z1264,Z2200,Z3495⟩,⟨(R Z559 u79 79),Z1427,Z2345,Z3916⟩,⟨Z819,(R u98 (R Z1745 u66 66) 98),Z2656,Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4121,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,(R Z2059 u103 103),Z3013⟩,⟨Z401,(R u18 Z1303 18),Z2233,Z3639⟩,⟨Z614,Z1453,(R u127 (R u111 Z2414 111) 127),Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4031⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4139,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2116 u109 109),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2259,Z3795⟩,⟨Z650,Z1513,Z2488,Z3953⟩,⟨Z936,Z1852,(R u120 Z2782 120),Z4049⟩⟩,⟨⟨⟨Z244,Z4160,Z244,Z244⟩,(R u88 Z1225 88),(R u98 Z2158 98),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u15 Z518 15),Z1399,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3898⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3991⟩,⟨(R u18 Z972 18),(R u34 Z1924 34),Z2922,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4094,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1051,(R u39 Z2013 39),Z2990⟩,⟨Z332,Z1271,(R u111 Z2209 111),Z3521⟩,⟨Z574,Z1432,Z2367,Z3921⟩,⟨Z823,(R u39 Z1763 39),(R u120 Z2679 120),Z4017⟩⟩,⟨⟨⟨Z141,(R Z4125 u109 109),Z141,Z141⟩,(R u18 Z1094 18),Z2070,Z3071⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),Z2241,Z3697⟩,⟨Z618,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3939⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2733,Z4035⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1210 88),(R u34 Z2125 34),Z3195⟩,⟨Z486,Z1370,Z2266,Z3813⟩,⟨(R (R Z668 u79 79) u109 109),Z1520,Z2513,Z3958⟩,⟨Z950,(R u39 Z1867 39),Z2789,Z4054⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,(R u88 Z1229 88),Z2166,Z3321⟩,⟨(R u15 Z525 15),Z1404,Z2330,Z3902⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1694 65) 98),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3997 u109 109)⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u39 Z304 39),Z1248,Z2185,Z3417⟩,⟨Z541,Z1413,Z2336,(R Z3908 u109 109)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1732 98),Z2630,Z4003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4102,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,Z2029,Z2997⟩,⟨Z353,Z1282,Z2226,Z3582⟩,⟨Z595,Z1439,Z2374,Z3926⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,(R u120 Z2691 120),Z4023⟩⟩,⟨⟨⟨Z184,(R Z4131 u109 109),Z184,Z184⟩,(R u88 (R u82 Z1114 82) 88),Z2086,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z437 65),(R Z1337 u94 94),Z2252,Z3745⟩,⟨Z628,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u111 Z2463 111),Z3945⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z4041⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4151,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u120 (R u88 Z1215 88) 120),(R u34 Z2137 34),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z501,(R Z1391 u123 123),Z2273,Z3848⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64) u160 160),(R u34 (R u18 Z2551 18) 34),Z3983⟩,⟨Z961,(R (R Z1900 u103 103) u109 109),(R u120 Z2897 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4084 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,(R u39 Z1965 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u39 Z310 39),Z1259,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3489⟩,⟨Z548,Z1424,Z2342,Z3912⟩,⟨Z816,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2055,Z3004⟩,⟨Z386,(R u18 Z1293 18),Z2230,Z3633⟩,⟨Z604,Z1444,(R Z2378 u109 109),Z3931⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2700,Z4027⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4135,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),Z2106,Z3113⟩,⟨(R u65 Z446 65),Z1355,Z2256,Z3774⟩,⟨(R u15 Z633 15),Z1503,(R u111 Z2470 111),Z3950⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),(R Z2776 u56 56),Z4045⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1222 88),(R u98 Z2152 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z512,Z1395,Z2285,Z3868⟩,⟨Z704,Z1659,(R u98 (R u82 Z2577 82) 98),Z3987⟩,⟨Z965,(R u34 Z1916 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2971⟩,⟨(R u39 (R u15 Z318 15) 39),Z1265,(R u111 Z2201 111),Z3496⟩,⟨(R Z560 u79 79),Z1428,Z2351,Z3917⟩,⟨Z820,Z1746,(R Z2670 u56 56),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,Z2064,Z3015⟩,⟨Z406,(R u18 Z1306 18),Z2235,Z3641⟩,⟨Z615,Z1455,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3935⟩,⟨(R u18 Z887 18),(R u34 Z1810 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4032⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1156 88),Z2117,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z452 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2261,Z3797⟩,⟨Z652,Z1515,Z2499,Z3954⟩,⟨Z938,(R u39 Z1854 39),(R u120 Z2783 120),Z4050⟩⟩,⟨⟨⟨Z247,Z4161,Z247,Z247⟩,(R u120 (R u88 Z1226 88) 120),(R u98 Z2160 98),Z3317⟩,⟨(R u15 Z519 15),Z1400,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3899⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),Z2594,Z3992⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,(R u39 Z2015 39),Z2991⟩,⟨(R (R Z348 u79 79) u103 103),Z1273,(R u111 Z2214 111),Z3524⟩,⟨Z575,Z1433,Z2368,Z3922⟩,⟨(R Z825 u79 79),(R u39 Z1764 39),(R u120 Z2680 120),Z4018⟩⟩,⟨⟨⟨Z172,(R Z4126 u109 109),Z172,Z172⟩,(R u18 Z1095 18),Z2076,Z3085⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2242,Z3703⟩,⟨(R u15 Z619 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3941⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z4036⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4147,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1211 88),(R u34 Z2128 34),Z3196⟩,⟨Z488,Z1375,Z2267,Z3816⟩,⟨(R (R Z670 u79 79) u109 109),Z1525,Z2525,Z3959⟩,⟨Z951,(R u39 Z1868 39),(R u120 Z2793 120),(R Z4055 u109 109)⟩⟩,⟨⟨Z288,Z1235,Z2170,Z3323⟩,⟨(R u15 Z529 15),Z1406,Z2331,Z3903⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3998 u109 109)⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),Z2946,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
