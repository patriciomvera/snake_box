import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (lf 90119) (lf 8929043885775664726162) (lf 63779392602162) (lf 90119)) (node (lf 1204243) (lf 12953542837) (lf 3350935) (lf 1204243)) (node (lf 1812127759) (lf 120410282221707) (lf 100066027552796) (lf 1812127759)) (node (lf 90068884478223274941366282) (lf 106994141370980030466244642) (lf 126456320278586) (lf 90068884478223274941366282))) (node (node (lf 4765048839) (lf 30790016974870) (lf 139104933028053) (lf 4765048839)) (node (lf 954862087519248530) (lf 1135009372759752860) (lf 3342675) (lf 954862087519248530)) (node (lf 1466531) (lf 573454) (lf 12215148598) (lf 1466531)) (node (lf 1417357) (lf 57181517660230) (lf 14631329882) (lf 1417357))) (node (node (lf 2885804043) (lf 66524279136281) (lf 8389558380) (lf 2885804043)) (node (lf 101715094462613) (lf 1679561) (lf 3219847) (lf 101715094462613)) (node (lf 88859811120682653817520134) (lf 16443416787) (lf 16644333688) (lf 88859811120682653817520134)) (node (lf 4362477615) (lf 136904835670185) (lf 136354072559706) (lf 4362477615))) (node (node (lf 3154255887) (lf 136901614280857) (lf 3309861) (lf 3154255887)) (node (lf 6107389979) (lf 14027399367) (lf 100065759117336) (lf 6107389979)) (node (lf 11342766217) (lf 14698561738) (lf 102266795671606) (lf 11342766217)) (node (lf 32439284424723) (lf 8389501005) (lf 133056611369066) (lf 32439284424723)))) (node (node (node (lf 1335431) (lf 7852204085) (lf 134156727894194) (lf 1335431)) (node (lf 3422773267) (lf 12550840477) (lf 3260741) (lf 3422773267)) (node (lf 1745010702) (lf 981896882577490058) (lf 13087506460) (lf 1745010702)) (node (lf 102816082649227) (lf 8929278099347788546210) (lf 138550948364346) (lf 102816082649227))) (node (node (lf 11208351879) (lf 101717107859607) (lf 9298276040562678857908) (lf 11208351879)) (node (lf 3691192343) (lf 532528) (lf 3318163) (lf 3691192343)) (node (lf 1417385) (lf 1728595) (lf 12886237248) (lf 1417385)) (node (lf 26391433527334) (lf 128108608413863) (lf 15436636262) (lf 26391433527334))) (node (node (lf 10403045515) (lf 66524816023577) (lf 3187075) (lf 10403045515)) (node (lf 828746454143238280) (lf 1026937276964864194) (lf 102264245534736) (lf 828746454143238280)) (node (lf 100617059360903) (lf 1720470) (lf 102266258800686) (lf 100617059360903)) (node (lf 4362477585) (lf 59930565173291) (lf 15704342629) (lf 4362477585))) (node (node (lf 122887) (lf 136901614182553) (lf 3326247) (lf 122887)) (node (lf 120407060603027) (lf 14027399305) (lf 13087473688) (lf 120407060603027)) (node (lf 15637815465) (lf 120410617757850) (lf 12214640694) (lf 15637815465)) (node (lf 92484965266054652776169490) (lf 1925351) (lf 138554706460786) (lf 92484965266054652776169490)))) (node (node (node (lf 1335443) (lf 16443154611) (lf 66528306159669) (lf 1335443)) (node (lf 14161191059) (lf 16980074653) (lf 3211591) (lf 14161191059)) (node (lf 106113677861009) (lf 893005) (lf 126454307012636) (lf 106113677861009)) (node (lf 8633859947400709554314) (lf 893029) (lf 12885729344) (lf 8633859947400709554314))) (node (node (lf 7305658333200028598407) (lf 101167352037526) (lf 66528238960696) (lf 7305658333200028598407)) (node (lf 10268893331) (lf 614467) (lf 3342697) (lf 10268893331)) (node (lf 1876141) (lf 14698586323) (lf 1876003) (lf 1876141)) (node (lf 11879702699) (lf 8121032807) (lf 16643981379) (lf 11879702699))) (node (node (lf 86321394720907) (lf 106115288719529) (lf 3293443) (lf 86321394720907)) (node (lf 1946378259) (lf 12027736542807803314182) (lf 128652524994576) (lf 1946378259)) (node (lf 8486322024707295297670) (lf 991305) (lf 119858445107246) (lf 8486322024707295297670)) (node (lf 106114751783081) (lf 59380809154602) (lf 16643981413) (lf 106114751783081))) (node (node (lf 79174434898054) (lf 3959832602) (lf 3309867) (lf 79174434898054)) (node (lf 120409073868947) (lf 6107537483) (lf 126454038577176) (lf 120409073868947)) (node (lf 1400875) (lf 8389353501) (lf 133053121708086) (lf 1400875)) (node (lf 100617462112403) (lf 7315726385) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 1543626759) (lf 1499191) (lf 13724936103172250566708) (lf 1543626759)) (node (lf 12013756563) (lf 16980123821) (lf 3244363) (lf 12013756563)) (node (lf 417827) (lf 14027432077) (lf 138548935098396) (lf 417827)) (node (lf 7315234859) (lf 1941733) (lf 133053792796736) (lf 7315234859))) (node (node (lf 900812294115631238) (lf 66524279136309) (lf 136905574121656) (lf 900812294115631238)) (node (lf 12282159239) (lf 1663171) (lf 3178869) (lf 12282159239)) (node (lf 56628540203047) (lf 14698569875) (lf 15704809578) (lf 56628540203047)) (node (lf 35737416622125) (lf 8121032745) (lf 15369715802) (lf 35737416622125))) (node (node (lf 1140973575) (lf 136901614297257) (lf 3244315) (lf 1140973575)) (node (lf 3959644179) (lf 1035937878814244998) (lf 85772107743256) (lf 3959644179)) (node (lf 7046766631) (lf 1794139) (lf 128654538260526) (lf 7046766631)) (node (lf 1466419) (lf 8389501035) (lf 128658296356966) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 12550824091) (lf 3277107) (lf 6493974569610265067656)) (node (lf 1286173) (lf 7181262859) (lf 138548666662936) (lf 1286173)) (node (lf 58827831894059) (lf 1567320846086275100) (lf 13087752250) (lf 58827831894059)) (node (lf 133603213631667) (lf 852016) (lf 133603213631667) (lf 133603213631667))))) (node (node (node (node (lf 9518817198302440800262) (lf 8929061900174174208146) (lf 63228495937586) (lf 9518817198302440800262)) (node (lf 1812127763) (lf 12953542829) (lf 3178821) (lf 1812127763)) (node (lf 213014) (lf 129206375243915) (lf 102265050841116) (lf 213014)) (node (lf 90068884532266470469812234) (lf 133606435250403) (lf 128655343566906) (lf 90068884532266470469812234))) (node (node (lf 10134560903) (lf 30790016876566) (lf 139104933028021) (lf 10134560903)) (node (lf 1237015) (lf 1135012671294636188) (lf 3211609) (lf 1237015)) (node (lf 1859747) (lf 4966629390) (lf 12482723875) (lf 1859747)) (node (lf 1941677) (lf 57181517660198) (lf 1876035) (lf 1941677))) (node (node (lf 5033287691) (lf 35737953542169) (lf 16980549869) (lf 5033287691)) (node (lf 101715094462601) (lf 1745097) (lf 83572547584016) (lf 101715094462601)) (node (lf 100617059377319) (lf 16443416725) (lf 16912449571) (lf 100617059377319)) (node (lf 3288719377) (lf 1049465172316979368) (lf 138553095848026) (lf 3288719377))) (node (node (lf 3154239499) (lf 106115288604825) (lf 3326245) (lf 3154239499)) (node (lf 50031738707987) (lf 15638012103) (lf 102264782405656) (lf 50031738707987)) (node (lf 15637749927) (lf 14698561690) (lf 105565330604086) (lf 15637749927)) (node (lf 63225878470707) (lf 8389500973) (lf 136355146301546) (lf 63225878470707)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 133605831098546) (lf 1204363)) (node (lf 5570256915) (lf 16980074677) (lf 3293509) (lf 5570256915)) (node (lf 88521223381137) (lf 1053954476615417994) (lf 119857237147676) (lf 88521223381137)) (node (lf 129205167055019) (lf 1876069) (lf 12885450816) (lf 129205167055019))) (node (node (lf 11208417415) (lf 100617327796375) (lf 2039929) (lf 11208417415)) (node (lf 3691175955) (lf 4362534960) (lf 3309923) (lf 3691175955)) (node (lf 1482921) (lf 63228026183699) (lf 1597603) (lf 1482921)) (node (lf 26391433527310) (lf 15503777959) (lf 15705071722) (lf 26391433527310))) (node (node (lf 13624369291) (lf 94300641405253634983526424) (lf 3195139) (lf 13624369291)) (node (lf 828750302635278472) (lf 1630279) (lf 105562780467216) (lf 828750302635278472)) (node (lf 127005875364007) (lf 14094483606) (lf 105564793733166) (lf 127005875364007)) (node (lf 91880723694654925561987088) (lf 58830516477995) (lf 15705350250) (lf 91880723694654925561987088))) (node (node (lf 385039) (lf 1531963) (lf 3162411) (lf 385039)) (node (lf 102814874558603) (lf 15638012041) (lf 119856968712216) (lf 102814874558603)) (node (lf 15637881001) (lf 745549) (lf 15369420854) (lf 15637881001)) (node (lf 92487031301390908245950482) (lf 1925295) (lf 138555109113976) (lf 92487031301390908245950482)))) (node (node (node (lf 1597587) (lf 1515701) (lf 68727329415221) (lf 1597587)) (node (lf 10403111059) (lf 12953493661) (lf 3293511) (lf 10403111059)) (node (lf 105563922071704) (lf 14027432139) (lf 128653330300956) (lf 105563922071704)) (node (lf 8633913990596238000266) (lf 958565) (lf 15369502784) (lf 8633913990596238000266))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 16712106216) (lf 84122371432583)) (node (lf 10268893319) (lf 680003) (lf 3178861) (lf 10268893319)) (node (lf 1876149) (lf 16309199059) (lf 15435874339) (lf 1876149)) (node (lf 11745452175) (lf 7047274569) (lf 16644595832) (lf 11745452175))) (node (node (lf 95117487743115) (lf 106115288719513) (lf 3326211) (lf 95117487743115)) (node (lf 1946378251) (lf 15503794375) (lf 133050571571216) (lf 1946378251)) (node (lf 1384489) (lf 598041) (lf 11677769774) (lf 1384489)) (node (lf 97318524493969) (lf 58830449360938) (lf 16644874360) (lf 97318524493969))) (node (node (lf 95667176464522) (lf 3959767066) (lf 3326251) (lf 95667176464522)) (node (lf 120409073868939) (lf 7181279307) (lf 128653061865496) (lf 120409073868939)) (node (lf 32438747504683) (lf 1024077) (lf 136351656640566) (lf 32438747504683)) (node (lf 133602945179827) (lf 884840) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 31339772796951) (lf 139104933028083) (lf 2617368583)) (node (lf 14161240211) (lf 16980123805) (lf 3342667) (lf 14161240211)) (node (lf 811043) (lf 5033746447) (lf 11677319203) (lf 811043)) (node (lf 7315267629) (lf 2007269) (lf 136352327729216) (lf 7315267629))) (node (node (lf 900812294652502150) (lf 35737953558553) (lf 16712007864) (lf 900812294652502150)) (node (lf 819738705199775878) (lf 1728707) (lf 3342709) (lf 819738705199775878)) (node (lf 56628540137479) (lf 16309182611) (lf 16241279011) (lf 56628540137479)) (node (lf 3288719405) (lf 108807751456828358694338600) (lf 126458467762266) (lf 3288719405))) (node (node (lf 1140973575) (lf 136901614297241) (lf 3178789) (lf 1140973575)) (node (lf 6107127827) (lf 1646665) (lf 10200834072) (lf 6107127827)) (node (lf 3825606697) (lf 6107586635) (lf 133052584837166) (lf 3825606697)) (node (lf 32439284441139) (lf 7315742797) (lf 133056342933606) (lf 32439284441139))) (node (node (lf 7674638247921714299016) (lf 12550758555) (lf 3309875) (lf 7674638247921714299016)) (node (lf 10805813403) (lf 58829979607051) (lf 10469269532) (lf 10805813403)) (node (lf 58827026554891) (lf 63229100089443) (lf 119859250413626) (lf 58827026554891)) (node (lf 133602945163411) (lf 1990771) (lf 133602945163411) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 134706483585203) (lf 1138823)) (node (lf 3422740499) (lf 12953542813) (lf 3195205) (lf 3422740499)) (node (lf 213006) (lf 129207314768011) (lf 105563585773596) (lf 213006)) (node (lf 102816082665643) (lf 8634112179769926238370) (lf 133053390143546) (lf 102816082665643))) (node (node (lf 13355786375) (lf 30239925518358) (lf 9150688575524852891828) (lf 13355786375)) (node (lf 1677910035) (lf 1581121) (lf 3244381) (lf 1677910035)) (node (lf 10773348927599370633250) (lf 14027423888) (lf 12483584058) (lf 10773348927599370633250)) (node (lf 1433647) (lf 57181517430822) (lf 1876163) (lf 1433647))) (node (node (lf 2885902347) (lf 66524816023605) (lf 16980541676) (lf 2885902347)) (node (lf 6789122479188201341064) (lf 1745101) (lf 95667175669776) (lf 6789122479188201341064)) (node (lf 96218610196615) (lf 14161600663) (lf 16912769148) (lf 96218610196615)) (node (lf 4362477613) (lf 1925227) (lf 15435874405) (lf 4362477613))) (node (node (lf 122891) (lf 136902151184553) (lf 3211559) (lf 122891)) (node (lf 85232590957988797898440714) (lf 13490512009) (lf 105563317338136) (lf 85232590957988797898440714)) (node (lf 12416589993) (lf 14698496154) (lf 13087719478) (lf 12416589993)) (node (lf 63225610002451) (lf 110016824868412175078228012) (lf 138554169589866) (lf 63225610002451)))) (node (node (node (lf 1335435) (lf 1482931) (lf 2007157) (lf 1335435)) (node (lf 5570453523) (lf 12550774941) (lf 3342661) (lf 5570453523)) (node (lf 106113677893785) (lf 1679437) (lf 10469810204) (lf 106113677893785)) (node (lf 6862972516324592599178) (lf 827491) (lf 13087801408) (lf 6862972516324592599178))) (node (node (lf 13355901063) (lf 101167352135846) (lf 8121131113) (lf 13355901063)) (node (lf 3691175943) (lf 106115221553312) (lf 3342691) (lf 3691175943)) (node (lf 1876137) (lf 1522266157645053970) (lf 14630469667) (lf 1876137)) (node (lf 26391433494542) (lf 1044962122311188646) (lf 16241279043) (lf 26391433494542))) (node (node (lf 13624500363) (lf 106115288719541) (lf 3227907) (lf 13624500363)) (node (lf 828750302635262088) (lf 6912811079) (lf 119856431841296) (lf 828750302635262088)) (node (lf 6715398561535624495238) (lf 1622166) (lf 11677491246) (lf 6715398561535624495238)) (node (lf 106114751783085) (lf 59380809351242) (lf 16241279077) (lf 106114751783085))) (node (node (lf 96216999387275) (lf 32439015923739) (lf 3195179) (lf 96216999387275)) (node (lf 120407060603019) (lf 1044949476249747592) (lf 10201374744) (lf 120407060603019)) (node (lf 15637749897) (lf 1024091) (lf 126456051843126) (lf 15637749897)) (node (lf 92487031319405306755432466) (lf 1892527) (lf 92487031319405306755432466) (lf 92487031319405306755432466)))) (node (node (node (lf 873787397950750854) (lf 16443187381) (lf 68727597867061) (lf 873787397950750854)) (node (lf 12013723795) (lf 16980123829) (lf 3162443) (lf 12013723795)) (node (lf 319523) (lf 15906480331) (lf 133051376877596) (lf 319523)) (node (lf 1417261) (lf 1876195) (lf 126456722931776) (lf 1417261))) (node (node (lf 92918464454791) (lf 1515577) (lf 136905574121656) (lf 92918464454791)) (node (lf 12282175639) (lf 811075) (lf 3244397) (lf 12282175639)) (node (lf 1026919682631073954) (lf 14295916691) (lf 15436374118) (lf 1026919682631073954)) (node (lf 792729753094504590) (lf 7047274537) (lf 16913031292) (lf 792729753094504590))) (node (node (lf 918828892453707914) (lf 136902151184567) (lf 3350935) (lf 918828892453707914)) (node (lf 3959660571) (lf 13490512007) (lf 136349106503696) (lf 3959660571)) (node (lf 3288670247) (lf 991257) (lf 15369355310) (lf 3288670247)) (node (lf 106114751783057) (lf 1062978719843958954) (lf 16912449637) (lf 106114751783057))) (node (node (lf 95667176464518) (lf 32438948806682) (lf 3309873) (lf 95667176464518)) (node (lf 837755303000948874) (lf 7181393995) (lf 133051108442136) (lf 837755303000948874)) (node (lf 58827026571307) (lf 630813) (lf 138550679928886) (lf 58827026571307)) (node (lf 102816485367955) (lf 7248609328) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 4764852231) (lf 30239992635415) (lf 136905641320629) (lf 4764852231)) (node (lf 14161436819) (lf 16980025501) (lf 3162451) (lf 14161436819)) (node (lf 1368227) (lf 606278) (lf 11678277678) (lf 1368227)) (node (lf 1417387) (lf 1892455) (lf 138551351017536) (lf 1417387))) (node (node (lf 1138699) (lf 66524816023607) (lf 2072701) (lf 1138699)) (node (lf 1253401) (lf 1859779) (lf 3252619) (lf 1253401)) (node (lf 88858040197222780681601030) (lf 133605361344659) (lf 16241680498) (lf 88858040197222780681601030)) (node (lf 35737416622121) (lf 136904835915945) (lf 128657491050586) (lf 35737416622121))) (node (node (lf 3154255887) (lf 106115288703129) (lf 3195173) (lf 3154255887)) (node (lf 3959644171) (lf 598087) (lf 10939990040) (lf 3959644171)) (node (lf 7046832169) (lf 6107521051) (lf 136351119769646) (lf 7046832169)) (node (lf 63225610018867) (lf 7315742765) (lf 136354877866086) (lf 63225610018867))) (node (node (lf 7674638256168252850316) (lf 102816351084699) (lf 3326259) (lf 7674638256168252850316)) (node (lf 10537361557) (lf 99740291233316286277107722) (lf 10940022812) (lf 10537361557)) (node (lf 58827831861259) (lf 106993846205060452603936802) (lf 12483076154) (lf 58827831861259)) (node (lf 133603213598867) (lf 63779392733266) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 134156727894226) (lf 1204359)) (node (lf 5570224147) (lf 16980123835) (lf 3227973) (lf 5570224147)) (node (lf 180238) (lf 1053962173263995074) (lf 10469531676) (lf 180238)) (node (lf 96218878664843) (lf 8929260084949279064226) (lf 136351925076026) (lf 96218878664843))) (node (node (lf 10134610055) (lf 101717107957911) (lf 9298262528114529304756) (lf 10134610055)) (node (lf 1677910023) (lf 532536) (lf 3342685) (lf 1677910023)) (node (lf 1417379) (lf 14027391120) (lf 12885426211) (lf 1417379)) (node (lf 26941189349415) (lf 56631426072614) (lf 15435874371) (lf 26941189349415))) (node (node (lf 5033385995) (lf 66524816023593) (lf 3162371) (lf 5033385995)) (node (lf 828750302635278484) (lf 1876181) (lf 100065222246416) (lf 828750302635278484)) (node (lf 100616656707719) (lf 1720518) (lf 100067235512366) (lf 100616656707719)) (node (lf 4362477609) (lf 59930565173323) (lf 15436914790) (lf 4362477609))) (node (node (lf 3154239495) (lf 136902151184537) (lf 3309863) (lf 3154239495)) (node (lf 102814874558611) (lf 15638077641) (lf 10201096216) (lf 102814874558611)) (node (lf 11879653513) (lf 120410617757850) (lf 119858981978166) (lf 11879653513)) (node (lf 63225878437907) (lf 1067481769849749676) (lf 136355683172466) (lf 63225878437907)))) (node (node (node (lf 1597579) (lf 12148170901) (lf 68727597867123) (lf 1597579)) (node (lf 12013707411) (lf 16980074669) (lf 3162439) (lf 12013707411)) (node (lf 106113677893777) (lf 630859) (lf 15369207836) (lf 106113677893777)) (node (lf 8633913991695816810658) (lf 860261) (lf 119859653066816) (lf 8633913991695816810658))) (node (node (lf 13356032135) (lf 101167352135830) (lf 8121032761) (lf 13356032135)) (node (lf 10256632912558071889926) (lf 581699) (lf 3309929) (lf 10256632912558071889926)) (node (lf 1482925) (lf 1522279351784587282) (lf 14631067738) (lf 1482925)) (node (lf 25841342136334) (lf 1908841) (lf 16241942642) (lf 25841342136334))) (node (node (lf 7453250302387237781643) (lf 136901614297269) (lf 3260675) (lf 7453250302387237781643)) (node (lf 1269787) (lf 6912794631) (lf 126453501706256) (lf 1269787)) (node (lf 8486285992611741450374) (lf 14094483606) (lf 13087653934) (lf 8486285992611741450374)) (node (lf 97318524526737) (lf 59380809351210) (lf 16242221170) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 3959832618) (lf 3244331) (lf 96216999387271)) (node (lf 120409073885339) (lf 1663051) (lf 15369175064) (lf 120409073885339)) (node (lf 8560118009301034123400) (lf 745501) (lf 128655075131446) (lf 8560118009301034123400)) (node (lf 102816619602099) (lf 15705358510) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 1105927) (lf 2007221) (lf 13724918087124272316468) (lf 1105927)) (node (lf 14161207443) (lf 12953428125) (lf 3195211) (lf 14161207443)) (node (lf 352291) (lf 13758980237) (lf 136349911810076) (lf 352291)) (node (lf 3288703019) (lf 1908965) (lf 128655746220096) (lf 3288703019))) (node (node (lf 92919001391241) (lf 35737953558581) (lf 16712106168) (lf 92919001391241)) (node (lf 12282159251) (lf 1630403) (lf 3285391) (lf 12282159251)) (node (lf 1368103) (lf 16309248211) (lf 15704342563) (lf 1368103)) (node (lf 1450033) (lf 8121032777) (lf 14630559834) (lf 1450033))) (node (node (lf 1171471) (lf 101717107875993) (lf 3211543) (lf 1171471)) (node (lf 6107144219) (lf 15503777927) (lf 138548129792016) (lf 6107144219)) (node (lf 3825541159) (lf 189124053631000) (lf 126455514972206) (lf 3825541159)) (node (lf 106114751733905) (lf 1941613) (lf 16913309820) (lf 106114751733905))) (node (node (lf 1187857) (lf 12550824107) (lf 3162419) (lf 1187857)) (node (lf 981870491076804746) (lf 6107521035) (lf 136349643374616) (lf 981870491076804746)) (node (lf 58827831877675) (lf 1024029) (lf 105565599039546) (lf 58827831877675)) (node (lf 102816619585683) (lf 884784) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 2617434119) (lf 30790016974886) (lf 139104664576181) (lf 2617434119)) (node (lf 117108525703317) (lf 16979959965) (lf 3277139) (lf 117108525703317)) (node (lf 1400995) (lf 606222) (lf 12214255651) (lf 1400995)) (node (lf 1450157) (lf 57731273482311) (lf 14630469699) (lf 1450157))) (node (node (lf 1812062219) (lf 66524279136297) (lf 8389566573) (lf 1812062219)) (node (lf 84122774184073) (lf 1459221259950293058) (lf 3187075) (lf 84122774184073)) (node (lf 88859811084653856798556166) (lf 8929206032956583854226) (lf 16643981347) (lf 88859811084653856798556166)) (node (lf 3288719401) (lf 128108608430249) (lf 133055537627226) (lf 3288719401))) (node (node (lf 139279) (lf 136902151184565) (lf 3227941) (lf 139279)) (node (lf 6107127819) (lf 860233) (lf 95667712540696) (lf 6107127819)) (node (lf 12416524455) (lf 50033282596890) (lf 138550143057966) (lf 12416524455)) (node (lf 63225878454323) (lf 68726792478765) (lf 138553901154406) (lf 63225878454323))) (node (node (lf 7674638256168252850312) (lf 102816283967642) (lf 3211577) (lf 7674638256168252850312)) (node (lf 10537312397) (lf 129207314784459) (lf 95667980976156) (lf 10537312397)) (node (lf 90067113590792198824411146) (lf 106994141352965631956762658) (lf 15369453626) (lf 90067113590792198824411146)) (node (lf 6863008549520194945170) (lf 63779392733234) (lf 6863008549520194945170) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf922f6c337068d 0x7242a545ef8722 0x70426545f18386 0xf92262c5f1098a) (w 0xe441f983f90336 0xabc15a83a08997 0x45408d83a28be3 0x17d60e484d48be7)) (q (w 0xec42fbc35509e1 0x17ee07081028bf3 0x17722fec5c10b0e 0x3842c045f78bee) (w 0x8d411745ff8b76 0x121c25e84b48c03 0x6a21f2c2bf07ca 0x28c11744b58272))) (q (q (w 0x1816059834c8c07 0x6aa303c0e10209 0x10bc1fc460982f2 0x7f400a460b8556) (w 0x12fc23b460d8242 0x11de09281eb08b6 0x1102307c2150851 0xb841a64415882a)) (q (w 0x1846054810685c3 0x15ec07480ed0029 0x52309c5790a4a 0x3ac297c5a10a5e) (w 0x184e30980ef01ce 0x18562a285b50029 0x14a62c685290029 0x14962bc85250029)))) (q (q (q (w 0x118c15f84550919 0xae415d83608af3 0xe641cd84448c2f 0x159429080148c33) (w 0x186e0a582328a43 0x15142af81cd0269 0x7442af461d8bae 0x120c15f461d8c3a)) (q (w 0x175c2a281348c3f 0x49422a84628a8b 0x118e20d843688ab 0x18861ca839b0811) (w 0x188e08e81210465 0xd3e15b82bb069d 0xe92312c41b0811 0x153c00a46278762))) (q (q (w 0x188c00a451d8a3a 0x83c050434f869e 0xe541cd8406841f 0x53e08e814e8c47) (w 0x18a62c080d50a21 0x18ae1cb839b0869 0x18b62b381390b75 0x116c317c4bf088d)) (q (w 0x5ec318c1250006 0x5e40d7417582ea 0x178c11e859682f7 0x112422380028c67) (w 0x11262078400888f 0x18d611d823d09ed 0x18de2c381790ab9 0x18e62a3823d0a95))))) (q (q (q (q (w 0xe1e0918395070d 0xff41eb840d0889 0x18f607883628c77 0x127231fc1e304e1) (w 0x1906241849d897e 0x5ba24ac4bf0929 0x166a321c2e505c6 0xf641fb42418482)) (q (w 0x191e0ec82328c8b 0x10cc21d8215084d 0x16541bd8596842b 0x18ee31d83cc8c93) (w 0x192e1d7840d0865 0x10cc21b816b0785 0x8bc0af814e8c9b 0x137400a414f8466))) (q (q (w 0x6dc15644dd89d2 0xc317848289d3 0x8340ff4483857e 0xfb41f583848c5f) (w 0x76c0f086308c9f 0x7860fc823283b7 0x492328c1f904fd 0x67c15645798af2)) (q (w 0xe161ca83848ca7 0x10da32ac3370691 0x120a0b5c43302d6 0xc2a178c2f105ee) (w 0x195e1b183610096 0x19661e9826d0805 0x40a32dc3d90799 0xcc4184465d81aa)))) (q (q (q (w 0x412184c2b90592 0x7e4204465f80d6 0x198e1d983f28cc3 0xab2332c05f020d) (w 0xa4427f466783ae 0x19a61b6836f0abe 0x137a246c48d057d 0xec41d0466b818e)) (q (w 0x19be05a84de8cdb 0xd22338c2d9068d 0x10da016c347005a 0xb4338467384b6) (w 0x19d612c843a8ce3 0xc7233bc36d0abd 0x25c117467985de 0x10740f984088cf7))) (q (q (w 0x121e24382be8cfb 0x9d233fc41b0889 0xb2c1a5468181c2 0x58e0b183c28d07) (w 0x122c15f46858876 0xf960cd83e48917 0x19ba320c641057d 0x18e62a586390492)) (q (w 0x19be1b684450abd 0x412343c1370745 0xb2c190468980be 0x28c346c34d0d17) (w 0xe1a348c1070d1f 0x23c1074387857a 0xe160918384841f 0x532101c1210405)))))) (q (q (q (q (q (w 0x4740a8414d823a 0x10961cd842482a3 0xe22213c39b084d 0x48410043898246) (w 0xcfe15d833e8403 0x63a0c6c11f0319 0x47c0c9418f823e 0x64608f81908327)) (q (w 0x7fa16cc2b705b1 0xe6c30741ff8242 0x10a61cd84288c1f 0xc2a1ccc39907cd) (w 0xae4183430b8572 0xc1e1cb83c28573 0x6021e1c1230c9d 0xabc1684181822e))) (q (q (w 0xbf615882fc85a3 0xeea0c1c1170305 0xe4c20c43bb871e 0x105e1c9841687cf) (w 0x7aa0f6c11903d9 0x4640f441eb8232 0x4f608a813c83d3 0xcba196c2b30659)) (q (w 0x45c0bf432f8566 0x50608a814082ff 0xdfa09fc115027d 0x46c1be437f8236) (w 0xe0608d838086fb 0x11da20cc1210c5d 0x45c0ba44778232 0xbc615882f082eb)))) (q (q (q (w 0xa228c4510005 0x112c001445388a6 0x113622680028897 0x492001c44f0005) (w 0x1174092444f88b6 0x117622f812488b7 0xafa092c4610249 0x122415f445f890a)) (q (w 0x118625f848e857f 0x11b2235c4bf08d5 0x130424b446d8982 0x112e260844a890b) (w 0x117a22dc4c108b5 0x12f4226445f8982 0x117625e845c889b 0xa243c4bd090d))) (q (q (w 0x12dc15f4003896e 0x12262548492857f 0x122a228c4a908a1 0x1204234448b8952) (w 0x11ce240847288d3 0x114a23ec48108f9 0x47400a44538902 0x48e0918014823b)) (q (w 0x5208fc11f0029 0x49c00a41218242 0x120629a8014824f 0x52247c53d0029) (w 0x150400a449389fa 0x5629c8014892f 0x4d2004c0090269 0x4409a400d801a))))) (q (q (q (q (w 0x4d629581348023 0xdf21bfc2b506fd 0xad41c0437d856a 0xdfe1c6837e8703) (w 0xe021bec38d06f9 0xaf41c24381871a 0xe261ca8388870b 0x48a1e1c3950785)) (q (w 0x169409a4123857a 0x12062d48480826b 0x124a247c5af091d 0x16cc24b44938a12) (w 0x562d58014892f 0x12a600680090241 0x38425bc2f506bd 0x11ee228847a897b))) (q (q (w 0x12fe20483410815 0xe62260c65b0ab1 0x2428e43998346 0x10a227ec00d0022) (w 0x7643004509842e 0x14d619b83608a57 0xd8a29cc0ef0a91 0xb3c190453d8652)) (q (w 0x924335405b80b6 0x15062a582350c72 0xff22d2c1d90c05 0x122c25745a9881a) (w 0xb4049851c895f 0xd8c02585ab8692 0x180e198860186c2 0x18be1f183e10af1)))) (q (q (q (w 0xfca31cc235054d 0xe64222464f87b2 0x19ae17783608733 0x1102212c2170849) (w 0x1094222469387b2 0x13f62aa84fc884b 0xb42320c641065d 0xc7c18e8695803a)) (q (w 0x15240cb82728d2f 0x154c2088669024a 0xd6c1fe46998a36 0xbd41ae837d0d32) (w 0x122c24884ab0d2e 0xec41dc83b708be 0x15342a983f307ee 0xa9c2a5435b86d6))) (q (q (w 0xd0c14d85410d33 0x13fc2ae866f084a 0xf5c1ad434386de 0xd0e2ae83fb0686) (w 0xd7a1adc39f07e5 0x124434a45418cb2 0xd4422f831f063a 0xfe40ad84308cdf)) (q (w 0x131430546958772 0x137c086810b0a96 0x42e1b7835509fe 0x42c1b683430abd) (w 0x554092410b8aba 0xd1c04b833e8687 0xb5c30244c5869a 0x9bc07181ea8d37))))))) (q (q (q (q (q (q (w 0x8f4092819704e6 0x54c15382a9048a 0xa742a4854b09fa 0x146c334829f0536) (w 0xdb42af836f09fe 0xafc23c848b0216 0x15342a9855d06a2 0x2d41a640e386d6)) (q (w 0x7ae20f84088217 0x114a15fc30f0639 0xc8418e80430032 0x121c2528378883f) (w 0xff4046832c88f3 0xc142d544a587fe 0x14722d5c36106c6 0xd841b2833901da))) (q (q (w 0x1a7e149800c8d3b 0xc8418e804305f9 0x147416986048d43 0x153c17f83050592) (w 0x1a6c34e46a38aaa 0x154c2ab866f05de 0x1a6e1aa84df0a9a 0x16ac30283390a39)) (q (w 0x2cc34e46a5860a 0x1a84165834d0d4a 0x126434d837b0ab2 0xd442a68553090e) (w 0xdcc2a8835509be 0x1274252837709fe 0x154c1b9840f0c3e 0xb4234dc3510a9a)))) (q (q (q (w 0x126417e86a10002 0x117c243866f0922 0x181434e400186a2 0xdd415f84ff0596) (w 0x16ac19c86a30002 0x137c2a68553078a 0x15442ab860306aa 0xb4605181028003)) (q (w 0x79c20183cb04e9 0x3cc2a48103083e 0xd3416582d70a3a 0xca419c80cf05a2) (w 0x19bc177836106ca 0x146c2a68553091a 0x5fa1e5c55706a2 0x1004236812503be))) (q (q (w 0x12442448041032e 0xf44194842d0772 0xfcc1fb831f0d2e 0xc34188830f0cae) (w 0x153c00085590796 0x15741a8851b0aa6 0xf92000c0e30aa2 0xee61f983f90622)) (q (w 0x154c1e283cb8762 0xd321f2c55d0a9a 0xf3220fc3a10596 0xd0a188c311061e) (w 0xe8c1f983f907ba 0x12742528411085a 0xdec188848b0c3e 0x1a6c00083e50ab2))))) (q (q (q (q (w 0x38c28d854d0aa6 0x1802000c55d06a2 0x42ad4343866e 0x607185510686) (w 0x632071c4550961 0x19ac18e418d833a 0xd921f2c3470596 0x322208c0f3060a)) (q (w 0xb5c1a6420f841e 0x1226106820088db 0xdd4241449184fe 0xfca258c10500ca) (w 0xca420043e187c2 0xd922d5c1d909bf 0x7e4116460185de 0x117423781808cd7))) (q (q (w 0xdcc25783ba88bb 0xfcc1fb815d05be 0xca4177863a88df 0x80a257c36306ca) (w 0x82e11982310416 0xaaa31dc2d30699 0x794223466f846a 0x10fc2a3861f0802)) (q (w 0xca419c851d0172 0xb340328347069a 0xc7c18e82cb059e 0x15342a982ef060a) (w 0x9cc29c443f8a36 0x14e6067837709fe 0x14e234dc2670559 0x10fc1b283d502e2)))) (q (q (q (w 0xebc1f983e107ae 0x156c2af8555042a 0xe1c2a880010c06 0x9ca21fc3e90aae) (w 0x84c27e453981aa 0xe7c2d484328d47 0xd1c19483b9075e 0xbbc18e82cb059a)) (q (w 0xe7e1e2854d0aa6 0x12cc16f84cb0cc5 0x1a8424c8495090e 0x28c1a682cb057e) (w 0xe7c1b280cf0206 0x10f41e2854d0aa6 0x10ea1cfc0010aa2 0xe7c2ab448784ce))) (q (q (w 0xe7e21f855b07d2 0x10ac2a6855308dd 0x3a41b1443f873a 0x1a74180851d0672) (w 0x157c1ec843e81d3 0xffa21fc5590002 0x11540bf841303be 0x123428d855308e6)) (q (w 0xfcc1fb8197076a 0xbe41798663079e 0x15342a984c107b2 0x10fc2ab855906f6) (w 0xbce1cf855b0abe 0xb2c1fe864b0741 0x28c1a4834d0652 0x425780cf0206)))))) (q (q (q (q (q (w 0x152221fc55706f6 0xa7c14784ff0a72 0x108c1fe84fd0792 0xfcc1eb8445081a) (w 0x532237c3af077a 0xeb4015815f0452 0xb7c258414d869a 0xfcc27f81e5019e)) (q (w 0xf1c074854706ca 0xc74164823305de 0xb5c16983ab068a 0x10040ec814d0596) (w 0x10ec219840d07fa 0xf94034832908de 0x154c2aa86030d22 0xe24179851b0a9a))) (q (q (w 0x15441cf85590a9e 0x156c21f80010ab6 0x1544179839f0ab2 0x5361f4838681d3) (w 0x8a6227846b02fd 0x8ca16bc67701d1 0xd2a179c0b703ee 0x33c08143458652)) (q (w 0xe1e1de86748697 0xd74235818104e5 0x17bc18e84b305ee 0xebc1dc83f3059a) (w 0xaa411a81c50876 0xdac2a68553054e 0x19a42a4829b0a96 0x10f41e2836f09fe)))) (q (q (q (w 0x155c07482d70002 0x4ac213418187d2 0xa7c27e42f7860e 0xe7e1b784ff053a) (w 0x3a416b8001077a 0x5f419584528757 0x19a424685490a82 0x146c2a6855306d6)) (q (w 0xe8416782cd07a6 0x156c1d5855706f6 0x3a40c0855905ea 0x57c1d6432b875e) (w 0x10ec18e82cb073e 0x151c12a8698873f 0x103411a83ff03c6 0x19a42a484330876))) (q (q (w 0x156c1cf855706f6 0x156417a854f0712 0x416b80e90302 0xcf420540e98656) (w 0xb5e05481028303 0x154218ac31506c1 0xcae07486770686 0x10dc33f81a30d45)) (q (w 0x3a4195841b02d6 0x108432640018002 0x81c1f340e98586 0x10e2103c3fd0806) (w 0x422195c40d046a 0x28c083433d81c2 0x7140e384548687 0xe7e10284768713))))) (q (q (q (q (w 0xeae19d80b70691 0xfe21d6c24508a9 0x76411643b98762 0xf9e211843687cb) (w 0xdbc2ba82910a01 0x9242b9443986da 0x36406e8452887f 0x11de12282a688df)) (q (w 0x125606d80df08a1 0x6e60dc81bd0249 0x14820dec20d04fd 0x242b58011001a) (w 0x12c617a83d28933 0xa5c149856b0931 0x12ce0e181aa8933 0x1932260c0d70209))) (q (q (w 0x48210ac21505ee 0x8440ff42f7812a 0x1102265c40b080e 0xce41a443df87be) (w 0x13fe19b840a89fb 0xcdc20382110815 0x146c0ff840a8a37 0x624248451d866e)) (q (w 0x15060e184c88a73 0x87a2a3c62b0ba5 0xe34318454983c6 0x764224454d856a) (w 0x9bc09b83e48a9f 0x4dc32343e58352 0x154e1bd85be8aa3 0x41a2aac41b0cc1)))) (q (q (q (w 0x4e40d6455780d6 0x157e19b84068ab3 0x17be0bf845108e1 0x173c0068009091d) (w 0x7440e680088c07 0x7440e684a88c8f 0x64e0ce81928c97 0x15fc00680090a49)) (q (w 0x4429446698022 0x6140c480090ceb 0x3433a46778b26 0x183a2c9c5930012) (w 0x1112307c409097e 0x57c0da46758346 0xdbc28c415f82ca 0xf0c204416586da))) (q (q (w 0x145c1aa84d88d33 0x17041aa84ea89b3 0x1a8e1b785028d3b 0xc7a352c2f50639) (w 0xcec1a446a785ea 0x1aae0a482328d53 0x59428583770b85 0x1abe20785e08d5b)) (q (w 0x152358c37b0ad9 0x15603c807f0632 0xab203fc1d10269 0x1bc0da431984ca) (w 0x1a120a2c1d3028a 0x1a1621b84270586 0x1ace18280ed06c9 0xb0619282c1064d)))))))) (q (q (q (q (q (q (q (w 0x3d2192c3b107e9 0x99421a43278096 0x131400382d887eb 0x95411646b5867e) (w 0x1ae61bd83a68d6f 0x10ea35dc13d0745 0x94415646bd84aa 0x27410146bf83a2)) (q (w 0xc1a202c211080a 0xbd42f242e785ce 0x1b06108822c860f 0x1b0e1a382e30ce1) (w 0x8c411680950405 0x1b1e16c834c8d8b 0x58a1e1c2bd0785 0x442544163872e))) (q (q (w 0x1aae05c86aa8953 0x195a2a6c11b0a99 0xacc32046578c2e 0x3a616380e88c83) (w 0x18ba163c1170bdd 0x1403a45ef8722 0x4d4254407380e6 0x12a6005853880eb)) (q (w 0x102229cc57f0cd1 0x82a214c4bf0852 0x64c0da462f8292 0x1b261bd83a28cd3) (w 0x102a365c0270461 0xec42f546cd8136 0x119409e46cf8bbe 0x38e07183ba8da3)))) (q (q (q (w 0xeee2ed83b10bcd 0x1b4e2ec83b10bc5 0x191c00680110901 0x125a36ac1d1039a) (w 0x174c004800d0022 0x1b66175803a8daf 0x183a36dc0b5045d 0x103c2eb460f83f2)) (q (w 0x180a36ec5d30b9e 0x4424b8615081e 0x1b7e36e8009001a 0x2400680110245) (w 0x7bc03a4395872a 0x1b8e1a084268dc3 0x1b9628b83710b81 0xb2373c3b10861))) (q (q (w 0x34422946e9866e 0x29c22940d181a6 0x34e0778364814f 0x1bae13f828d0dc1) (w 0x8ba0a6c14d07a9 0xf560fc866b0056 0xac0a386e1045d 0x1bb61c4848c8057)) (q (w 0x109a365c0290d95 0x1b42213c1f903de 0xbbc1b4445b88b6 0x1b4605b822e86d3) (w 0x99613283bd0875 0xe52377c1e30441 0xfd621a83f504be 0x13bc006801109b9))))) (q (q (q (q (w 0x5221ac4ef0012 0x172c008800d0012 0x44004811e8de3 0x7c60f8822c8de7) (w 0x181c37ac0d50a15 0x38437a46f7820a 0x15840bc856e8deb 0x1bee06b85028df3)) (q (w 0x3400880090901 0x180a37fc5c70dfb 0xcdc1b146038022 0x1c0e17185ec8e03) (w 0xc2191c06b0645 0x70415440318596 0x55c10481248e0b 0x2cc08f47078726))) (q (q (w 0xe5c21947098162 0x4e42ec43978736 0xe6e0d686090ade 0x12ea219c05d0209) (w 0xdcc24644bb8712 0x82425d84168e17 0x12ee1b9848a882f 0x4fa386c3fb0d89)) (q (w 0x8e422a470f803e 0x19ec2054711847e 0xd442f7471383f6 0x1c5e06e84468e2b) (w 0x12f238cc3d9079d 0x12ec092471b8652 0x15c09b81b4824b 0x97c21b471d844a)))) (q (q (q (w 0x2b4223425f883a 0x37403484468e3f 0x103426f472181b2 0x1c960db82aa8e47) (w 0x892393c0ad020d 0x1c5a394c1af0202 0x2ac38f471781b2 0x1cae0bc826e8e3f)) (q (w 0xd5a0ffc09d03fd 0xe7a396c45f0946 0xe7e139826f0112 0x123417e82cd0639) (w 0x28c2fd42fd8936 0x1cc61bd87188e5f 0x1cce21b82110d09 0x7aa2d2c5a504e1))) (q (q (w 0x84c11641eb83e6 0x38432f4735841a 0x3ee07d83628e6f 0x140239cc1430d89) (w 0x11ec0f6473b847a 0x17ac1b685c083db 0x1cf602b810688f7 0x396226845901c9)) (q (w 0x7b608c808903d9 0x392226c237089d 0xe222cc06500d2 0x1ac0d542eb85d6) (w 0x18d421f84e08357 0x18d412084e4887f 0x4d400686f28483 0x108c13084368c6b)))))) (q (q (q (q (q (w 0xdc13480c88847 0x4400680f684d3 0x1bce31185ce81ef 0xa9a2e7c5cf0c05) (w 0x4741164603847a 0x1d06004800d0e7f 0xc823a1c36d0b1d 0xdb4266474580d6)) (q (w 0x16dc23c474789ae 0x1d2e1ba848c8e93 0x323a6c17904e5 0x3842b0474f8516) (w 0x1d0603a87408ea3 0x178a39fc1210e7d 0x11bc38546378c6e 0x2be22b80ae8ea7))) (q (q (w 0x115e08b8115035d 0x10da01bc0370189 0x145a062c261083a 0xdb42de42618e76) (w 0xca41b3441d8bca 0x1a060bc868086cf 0xbee06f82fb06bd 0x41239dc1390d91)) (q (w 0xa6c280875581aa 0xa541ca475780d6 0xf921dec3bd0532 0x443a043e582f2) (w 0x83c36d4135826a 0x24297420f816a 0x161a297c011001a 0x14ba3a0c5c101c2)))) (q (q (q (w 0xd542c3452f8b72 0xf9e12783e68b73 0x1d6627c83550bd5 0x145a2dcc5b909c5) (w 0xc623adc5eb06ee 0x13320ebc1d7021e 0x70c0d6431980c2 0x1b1218cc4cd0632)) (q (w 0xa4c297475d8e6a 0x1d4312475f852e 0x9e01381e08ec3 0x195e1b083010cad) (w 0x170a017c02f0699 0x1a7a3b1c58901c2 0x2741a4469f852e 0x1a3a3b2c22f0406))) (q (q (w 0x1d23b3c55700d6 0xdbc28b47698532 0x844101476b8b82 0x140c06b857a8423) (w 0x18ac34286c481af 0xccc0b0820e8a07 0x58605a83490462 0x1a4a107c3d90d5d)) (q (w 0x176c2ec86af881e 0x17ec285476d8bbe 0xdec257476f8cba 0x1dae079876a8ee3) (w 0x199a3b9c1110ca5 0x18425946678222 0x1f4174803a8967 0x5b436c403b80f2))))) (q (q (q (q (w 0x1f608a870680f3 0x38a174c5c70da9 0x45c11440e3871e 0x167e2cf87488453) (w 0x1a120edc11903b5 0x18ac39946858c56 0x5e40e184d08dab 0x145402e84c08db3)) (q (w 0x1b5a02ec4d30b7e 0xa0436b44c1852e 0xa042e745158506 0xa4c36b47078506) (w 0x1d261ec83248e67 0x23bac3ed0001 0xa04214477787d6 0x7440e687328853))) (q (q (w 0x1a1c1164733855a 0x1de63b380008d0f 0x1bc21a3c2b7068d 0x7440db82e90e92) (w 0x1d26141828105d3 0x28c3bdc73d0369 0x1df6116823104ee 0x50c37886df0d25)) (q (w 0xa0c3a482810efa 0x4840c4877a8e93 0x7bc32580a30172 0x4dc116823103ee) (w 0x177c367837b0746 0x17a42eb85b50bca 0x8b413c83648b6b 0xa1428a81430dca)))) (q (q (q (w 0x178c1bd865b05de 0x16d43a485e70bba 0x73417445b58ef2 0x10c41d886fe85d3) (w 0x93411a82830dbe 0x94428a85b504a2 0x7e421445158b6a 0x1de41f583850a2a)) (q (w 0x694174861c8853 0x27434183a485d3 0x1b1410181370456 0xa5c28943a5841a) (w 0x14562c186f10cba 0x145432e82930a25 0x28c0a1864f0b06 0xec41d2822f045a))) (q (q (w 0xe9434345158eda 0x17942ef86cf06f6 0xecc2bc43a58bd2 0x1d7409b83a3076a) (w 0xf3c209831102ee 0x178c1ec837b0882 0x16c42e885dd0b0e 0xe9428a85e70a7e)) (q (w 0x13d21d2c4290ef2 0x1d64218840f06aa 0xe9411a82530762 0x104c2bc45158eda) (w 0xed41d984410622 0xf642e885b10a7e 0x1b5c327819506f6 0x179c2f585dd0bc6))))))) (q (q (q (q (q (q (w 0xe9412682510a2a 0xe961d8864e832b 0x146c117872f0b85 0x16241c282e903e6) (w 0x197406a85a48827 0x146408687588a2b 0x162420982ad0a2a 0x8bc39785bc8827)) (q (w 0xe1417481f30a36 0xd5427941f38b06 0x1454289810d05d3 0xe942c181f3055a) (w 0x10a43b380010826 0xdb42dd41f3832a 0x1104206855f0827 0x7cc2ef85d907b2))) (q (q (w 0x157a0f9c195070a 0x11042dd8515881a 0xf94000437186e2 0x94c1d282e887cb) (w 0x17c26b42e983e6 0x94c1748758874b 0xa5c37e42e983e6 0x17641ec83710a22)) (q (w 0xe1417485df0b8e 0x7cc128824d032a 0x110428a86e483e7 0x170419b80fa85d3) (w 0x6dc1f240fb86da 0x161c07d82ad0e66 0x93412884c081f7 0x178c1ec82e901f6)))) (q (q (q (w 0xe140ca81f30bd6 0x1d9c3bb40fb8852 0x1ce207dc0fb032b 0x17bc220412b8256) (w 0x9361f6877883e7 0x94409540fb81f6 0xba614380fa84a3 0x100a0e8c1d10559)) (q (w 0x1b6c1a481d90652 0x138c1bd80b504a6 0xdc62c285810b06 0x19741bd80a3083d) (w 0xf9626c84f509e6 0x10a616581370c4d 0x2d4129834d0462 0xd3405186648983))) (q (q (w 0x43c1d084c30596 0x13d427983e506f6 0xf961aa83b10982 0xf9414c82950dfd) (w 0xfac128835506e2 0xdc617480fb0ef2 0xe9a1f2c0cf095d 0xca416584030aa2)) (q (w 0x1a721d3c349069a 0x2d42fd810307ca 0x161c1bd83a70146 0xdc42ee85e70bc6) (w 0x3ec3bc83eb05d2 0x58414c853886e3 0xf962718253021a 0x72c1e4805b0d75))))) (q (q (q (q (w 0x11d42188695073e 0x1114245840d08ce 0xfe41eb83db07ba 0x17c427984ed07e6) (w 0xd541a883e50982 0xfac0d282a50432 0x16e1d880fb07f6 0x43436d81610ed1)) (q (w 0x5862e385f704a6 0xb94325816f00e9 0xb6415b82990e06 0x188c1a482270456) (w 0xcdc27f86e90bda 0x13520e5c3ab03d6 0x145c18f810f00be 0x178c2e082f506de))) (q (q (w 0x5840e583eb00b6 0xe14174837103d6 0x16e07d877907d6 0x1b5c1aa84c10869) (w 0xa5414c86bf0dfe 0x16e07d877900b6 0x16a07dc1370d91 0x7dc368405b849a)) (q (w 0x72e165866c82c3 0xe9a0f5c2bb068d 0x11dc1c4425386f6 0x13941f0848d0552) (w 0x17e427684db09ce 0x16c1aa83510eb2 0xd242d5814e854b 0x16742cc840f016a)))) (q (q (q (w 0xade0e0860a829f 0xd3a0a7c001029e 0x16c0a742e9816a 0x1abc2cb414f854a) (w 0xdc62ce8599068f 0x16b42ed86ed0649 0x103c10783e10a76 0x83e1a88393085a)) (q (w 0x1c2a192c6930bc1 0x1b6c11a82ab0712 0x46c15a838d03b2 0xca419283fd0802) (w 0x11dc10780b50692 0x2d4129420f86a2 0x83c2ef85e90bca 0x53c02d83eb06e2))) (q (q (w 0x274105414f854a 0x1d0c2ce420f8466 0xcdc00087050467 0xa940a780b50692) (w 0xe24337425380b6 0xe3409b848d0462 0x17cc1d0862707c2 0x104c23b83b10be2)) (q (w 0x2d41a682cb06a2 0x179435285c2856b 0x94c1f58233056a 0xd2419b834d0596) (w 0x16c152814f016a 0x94e1e383a0829f 0x19da152c28f0e9d 0x19aa15ac27f0516)))))) (q (q (q (q (q (w 0x12407b814302be 0x9fc145828f01e6 0x2024c1f90312 0xd5427240f78e0a) (w 0x16042fd85ba82bf 0x16c15b815e864b 0x1d120afc0b50002 0xe7e1a683718596)) (q (w 0xf2a0afc00102be 0xec41af83f3078e 0x2d426e43a786a2 0x14f420143c98126) (w 0xdec1b7858f07cb 0x14142cc83eb0b2e 0x9fc0fc81d90b2a 0x8ac3bd44138312))) (q (q (w 0x189c37f442d8146 0x8c416581370286 0x10b41538235069a 0x104c0c482a9036e) (w 0x9fc148828b051e 0x72a209c05b0312 0xd24194834d074e 0x162c2fd80e10146)) (q (w 0x82a0e5c5770b22 0x1c04216c34d0852 0x163c1aa84e5016a 0x2c21e85950396) (w 0x16e42fd869c886b 0x8c223ac0a3016a 0x122e31381370c72 0x187c223808504e1)))) (q (q (q (w 0x181c070801906d6 0x17142c085bb064a 0xb2c24585330b4e 0xf41a88475069a) (w 0x13d41bd8658864b 0xc14194833709e6 0x40c1b2836305de 0x11d605180b50b72)) (q (w 0x122e1a682cb0915 0xc7223ac35508ea 0x2d41a682cb0c02 0x10d419284750bee) (w 0x57c0a7841300b6 0x14141b7858e8827 0x7842a985bc886b 0x4dc1c683a707d6))) (q (q (w 0xca416586270cda 0x17c41688349069a 0xdbc2dd43a78762 0x3ac07983a70a22) (w 0x10b21d3c0cf087a 0x163c0518349066e 0x2c2ca81cb0206 0x10b6168848a8397)) (q (w 0x14443a583ad054d 0x182c07681c7038a 0x17142d38533064a 0x16c06781cb085a) (w 0x53c21e83a706a2 0xbca0e5c41302be 0x14a40fb82b50286 0x8d40b0873e856b))))) (q (q (q (q (w 0x16c15a81eb054e 0xd34214820e856b 0x83e05b83ab0692 0xd5410782e909b9) (w 0x27431c86d0841f 0x12042fb80b50692 0x16c15a820f0b2a 0x53e0e5815f029e)) (q (w 0x57e1aa83c9069d 0x26e04d80930691 0x53e0a781cb02be 0x57e2cb84b70b1d) (w 0x15720b0c23502c1 0x53c02d859b0e0a 0xa94375875a8397 0x135403681b50286))) (q (q (w 0x174c15481b70392 0x6240a7805b0b36 0x584153420f8396 0x83c24b805b0b36) (w 0xaa42cd4161829e 0x1ea107c14f00b6 0xd3416c82e105ca 0x1b402885fd0146)) (q (w 0x83c0db81c909aa 0x166c2e0836f0a2e 0x53c0b081cb00b6 0x1a41a9875280a3) (w 0x2d4083810309ee 0x17442d8853f0146 0x8bc10687648397 0xa9c11a81cb0e02)))) (q (q (q (w 0x72e2c3805b0b36 0xcdc2f187710bcd 0x17ac1b28363060a 0x5842ee80510396) (w 0x7ec0c04051829e 0xb6c03482f082c3 0xb2c16c8321063a 0xce419a85c1098a)) (q (w 0x20405b83ab0692 0x174429f8051092e 0x3ac3b54051829e 0x14aa0c0c051029e) (w 0x40c15382710146 0x16c2cd85870397 0x144067814f0302 0x60404d84968303))) (q (q (w 0x1b1a028c14f00a2 0x100a04dc33f0586 0xd220a7c1190236 0x27433d409b8136) (w 0x26604c86cc8303 0x9fa0fdc37b0961 0x2dc27e420d8312 0xad619c863c841f)) (q (w 0xaf415d80130995 0x90612085628027 0x17ec083805f0999 0x15ac05484ee857b) (w 0xb8602f86108587 0x1b6a172c139035d 0xe5c32642e984b6 0x74613181d085e7))))))))) (q (q (q (q (q (q (q (q (w 0x1812192c2f50cb5 0xca4341433585aa 0xe9e0c4811e86ab 0x1d820d5c1c10355) (w 0x17ec37d41c1872a 0xd4c24643958206 0xeb638287748757 0xf2612786c1086d)) (q (w 0x1baa209c0a508a5 0x22c241442981de 0x98c12e85ce8117 0xde01b85ce885b) (w 0xd8a23ac17904e9 0x178a04bc0f1012e 0x10fc120448386f6 0x10fe03587768483))) (q (q (w 0xe6c2c085590ac1 0x1dbc1ca857a8737 0x122e04e8200872b 0x342230c4610d2d) (w 0x12be0828107015a 0x6b40d786d90a81 0x6be153858e835b 0x18c2260c66d0b29)) (q (w 0x9cc020801902ee 0x802261c103020a 0xd8a100c339066e 0x142193c361064e) (w 0x8f42bb44d987da 0x40413844db8b0e 0x88438b844c89bb 0x11360ed84dd0206)))) (q (q (q (w 0x1ea1dfc3bf05d9 0x48203cc07905ce 0xb9e05c81f703d6 0x67c03a81690875) (w 0x6d40f782270c56 0x1cf411582e70312 0xd0419f422b8146 0x8ae11580008683)) (q (w 0xe1c21b82a50dc5 0x18ac208836307de 0xd061a084368823 0x1d40d0873d009d) (w 0x28c15c83ef070e 0x9e413b84110c56 0x7bc173822b034a 0x10dc21382c503f2))) (q (q (w 0xfa43614075844e 0x10441a0800f00ea 0xb9c11581a504f2 0x10ec0fc81f703de) (w 0xc0c0a64075844e 0xe1c1e083ef0592 0x1d415284210886 0x18ac173800f03f2)) (q (w 0x10dc13b822b034a 0xea03ac2270876 0x4d201dc00500a6 0x4d621582550a8e) (w 0x40a0a6c05f098d 0x58a0d0c1070e42 0x1d411841638752 0x7de12a86b703df))))) (q (q (q (q (w 0x8b2013c029004d 0xcc41b1402983de 0x51c12c802883df 0x8ae20d8406844f) (w 0x19c201dc1290075 0x7ac361412983d6 0xa9608b845c845b 0x852045c2b30115)) (q (w 0x10ac0284215872e 0x836079820c8567 0x16a15cc1430001 0xb8c0b14135826a) (w 0x4d4231825082c7 0x94602d82550532 0x1de2140c2810269 0x94614a828704a2))) (q (q (w 0x94412a83c90a05 0x16c0fb877907da 0x6543238668852b 0x95421585470d96) (w 0x1de414a825f03ee 0x7dc334429980b6 0x73403f41f780b6 0x1c4087849280ff)) (q (w 0x1fc15681f706ee 0xa641f5873f0c2a 0x8c404a829504be 0x94402d82550d6e) (w 0x95438940718ef2 0xddc249407f80b6 0x4d414b807f0c2a 0x50c128805b04be)))) (q (q (q (w 0xfb41c280710292 0x85c21b407f8ef2 0xfb403f8685039b 0x95412880710ef2) (w 0x1c63bc83eb00b6 0x8bc1a48405086d 0x17c1a1805b04aa 0x193c1d786bc80ff)) (q (w 0x94426b84d100b6 0x1fc3b3800107d6 0xa0c0a1828080ff 0x1fc0fbc0290ef2) (w 0x7da03fc05b04aa 0x1af20fbc05b04aa 0x85c09a805300f2 0x1b400284370286))) (q (q (w 0x754156811100e2 0x14e03f805b04aa 0x1cd40da81870541 0x1b4156810f00a6) (w 0x94402d825503aa 0x1de40fb807f00e2 0x2a42b34053849a 0x44401c405b89d6)) (q (w 0x41201cc0c9018e 0x102a036c6f701ae 0x170a038c33b03fa 0x136c2b04079860e) (w 0x3260d1867e80ff 0xa9a09ac6030b81 0x48c20541878476 0xd241b182f70126)))))) (q (q (q (q (q (w 0x14d419b802d060a 0x7de16f870a8347 0x1140fec1970549 0x166a10bc27104de) (w 0x35a11dc5950772 0x106c0b540d78dea 0x9363a8856682d7 0x702128c2dd0919)) (q (w 0x118c0b583970426 0x706199834882d7 0x84e2c1837b0b01 0x12d212ac6b10add) (w 0x11c40c1426f82f2 0x5ae064816a8307 0x18ba0b6c16d05d5 0x1bc0004281800e))) (q (q (w 0x91412381f2852b 0x14c388850083e7 0x7cc220850507c6 0x13ec28683510e16) (w 0xdf214cc40f0a0e 0x127437384a50d26 0xd4425d861f0956 0x14340b283730532)) (q (w 0x145c207843d0a0e 0xa661de83f482cb 0x8ac204833b0831 0xdbc289422b8836) (w 0xa9619b83268543 0x45c08d84b10a6d 0xb8e39281b4858b 0xca419b84bd0b81)))) (q (q (q (w 0x40c05185e30692 0x79c0ad84c285cf 0x9c415482a703be 0x16c429f82e70bce) (w 0x178c029859b0ba2 0x38438085c083cf 0x1720f3c1e7019e 0x2a427a810d056a)) (q (w 0x156c02985710aae 0xb9e054855680bb 0xab2175c0530ae2 0xa0c216416782ce) (w 0xbac27a80c7055b 0x23c04a855b00ba 0xab4141803680bb 0x155c2ad40378222))) (q (q (w 0x14c2b884f50152 0x23c02e8037018f 0x14c244809503ea 0x10b43338706806f) (w 0x10cc269805d8506 0x12cc269408f8ab6 0x156c02e827f02e2 0x31c01b808f019e)) (q (w 0xc3c16e861e806f 0x1c5c035831f0e8a 0x1ac08380ad020a 0x15c42e685ad0a76) (w 0x156c01b858500a6 0x1664382855a806f 0xdac1d54037806e 0x23e12182a680bb))))) (q (q (q (q (w 0xd7a063c601063d 0x7d606d8103010e 0xa0e1b180cf0209 0x142156c3eb006d) (w 0xfb4248827f00ea 0x1400581890696 0x1222175c0a3006e 0x9fc17b80950172)) (q (w 0x28c2d78103019e 0xdfc16686a4812b 0x111c25583d30c3e 0x36c1b5849506ba) (w 0x17342d6853b0b7e 0xc4c03d42f78bc2 0xd9403dc30b062e 0xfc067802305ee))) (q (q (w 0x134c08380690206 0xbda181c0a30cca 0x1a4181848f012e 0x6cc0818107007e) (w 0xdc04a81710362 0xdc1f582eb0146 0x25612d822e807f 0x19403481f508a5)) (q (w 0x1a9412882f50d4e 0xdac2e685ad0a76 0x6d204bc2ad0bc2 0x104c1d541b382e2) (w 0xb7c1298662845f 0x1a4081822f0e5a 0xbbc17c8365019e 0xb2c18e8321057e)))) (q (q (q (w 0x16fc2e685ad0a76 0x9462ed842b012e 0xf6c15f835b0621 0xb740d0861e84a7) (w 0x28c2e685ad0a76 0xd9215fc03f0b0a 0xafc18e82ef0696 0x94c128834d0146)) (q (w 0x25c2df83ed0bb6 0xd3204bc5e1006e 0xe84165831b0686 0x6842c24251878e) (w 0xb2c1a680a3007e 0xfcc30f8251063a 0x14ec2ed83bb04a6 0x179c1a885cd0b5a))) (q (q (w 0x25c2f0803707da 0x1a4c10482a6806f 0xab401b403f8712 0x5240a582b2806f) (w 0x14c1f6854a812f 0x68617786588297 0x6a636483f10351 0x1992128c37b0649)) (q (w 0x100a129c05f0d1e 0xdac30f42ad8112 0xbae27f8036857f 0xf4a17bc40b006d) (w 0xda17cc17d05f2 0x1a9c2e04303897e 0x8041b143058bc6 0xb3422382be8403))))))) (q (q (q (q (q (q (w 0x16c418286a500d2 0x7d42ee853f0ba2 0xfac2e085e305ea 0x19440de827f0402) (w 0x1c740834201807a 0x6d403785f4860b 0x28c017806f836e 0x15cc15481b7060a)) (q (w 0x166c328827f03b2 0xa14143875a805f 0x9fc100860d005e 0x1bc154402f8b66) (w 0x1224029859b0292 0x17aa003c007005e 0xdbc28b829104a2 0x1be2ee802f006e))) (q (q (w 0x178c03783630b81 0xfac0038497013a 0x1bc26c84a880df 0x1e13f802f000e) (w 0x1672017c6a9006d 0x75434d406f868e 0x8062ab8000813b 0x85a128c3710001)) (q (w 0x85e0ad81e3046e 0x80a11bc337006d 0xe0c01b420387f6 0xc1e1fd833e860b) (w 0xda185c41b006d 0x7e401b43138666 0x7860f0803683f3 0x131218bc3fb0849)))) (q (q (q (w 0x17b401b432787f6 0xcde28e80368667 0xda105c3fb0415 0xfec10a433b8aaa) (w 0xcfe3128036842b 0xda1a1c699006d 0x1ba401b43478c1e 0xd6e1fd86dc8697)) (q (w 0xda1b8c3d5006d 0x132c01b437f8cc2 0xe1e38080368707 0xda1d4c463006d) (w 0xfec36a43b98cfa 0xef61fd87648777 0xda095c3fb0255 0xfec04d416182c2))) (q (q (w 0x12602480368137 0xda04cc099006d 0x4c01b43c18a6a 0xf1e32880368027) (w 0xda1e4c3fb0d69 0xfec1a0425f84be 0xf561fd84908683 0xda013c027006d)) (q (w 0x32401b43ef8c42 0x68e0d180368193 0xda038c071006d 0xa9401b422b8456) (w 0x79e0f38036854b 0xda140c3fb0501 0x195401b416b82d6 0x7060e0803687e3))))) (q (q (q (q (w 0x122a108c3fb0421 0x31401b43f587f6 0x31603581ac806f 0x6b62ca81fb0b1d) (w 0x321fdc40f0861 0xf3a0e7c1d3039e 0xec436441d386f6 0x160439d8560879f)) (q (w 0x78c23a44058b06 0x102606a863e880f 0xa9a030c0610ab1 0x87a03fc57700fe) (w 0x32205c2210e1e 0xe1a12ec25d04c6 0xfc204cc3370132 0x12c1a585210126))) (q (q (w 0x12e11b83c106c6 0x4cc1f781ff0de5 0x98e05c828083ff 0xfc0fb433780a2) (w 0x14c41c586450c9e 0x4cc09685930b46 0x172c30c85450262 0x4c4099812d07d6)) (q (w 0x4cc096859301ee 0x99c31541f78262 0xa1428743c183ee 0x18642a281f706ee) (w 0xfbe0998131025a 0x10541db83df0249 0x14c41c585d306b6 0xfcc322815d0b46)))) (q (q (q (w 0x7dc02983ef03fe 0x4b430c854507b2 0x1bba092c1330262 0x18ac1e082350586) (w 0x7fc2bf856b024a 0x4960fb805307de 0x8e421785ef07e5 0x15142b585a30a62)) (q (w 0x1a5409681330262 0xfbc0ff861906b6 0x174c1a881f700a6 0xfa42e3412d872e) (w 0x174c1ad812d0dce 0x7fc09285cb072e 0x18640fb805307de 0x1860e18060824b))) (q (q (w 0x131c267873b09a1 0x4c619e8540825b 0x4ce2dd836d0bbd 0x5762b3836d0ae9) (w 0x59a0e1c1670199 0x1405d80c3021a 0x49434f40c380a6 0x972061c0c302cf)) (q (w 0x43406180cd052e 0x49402980050176 0x5a434582ec8187 0x4b40d384b2819b) (w 0x1acc19980c50736 0x4c418c40c580d6 0x4b609985590272 0x5bc1d780c502ba)))))) (q (q (q (q (q (w 0x14c0a880cd0c86 0x59c14d80050146 0xb04142800100d6 0x31416983be818b) (w 0x13a062c2c102ce 0x3363598301031e 0x63c02782ef063d 0xfa4000806b00e6)) (q (w 0xb24066815d025a 0x4039806b018a 0xa6c00780a300a6 0x7440928285052e) (w 0x27c05f80c1021a 0x59c02980050176 0x59c33380c301fe 0x1405d80c30182))) (q (q (w 0x9740e1400f80a6 0x43414b816701fa 0x28c084404f824a 0x2ec027800e80e7) (w 0x1ca007c053000a 0x494164404f80d6 0x27e092830880e7 0x32008c1250021)) (q (w 0x494004400d824a 0x2fe09286e08013 0x18d2015c1250055 0x49421440c1824a) (w 0x12609280488187 0xaa2062c125039d 0x33634982a7082e 0x4bc127802b0051)))) (q (q (q (w 0xa9c10b82a88057 0xac4157831c81fb 0x4961e1834681ff 0x27e17f809f06c5) (w 0xae01582270181 0x4b603280df0209 0x29607f80a5014d 0x29e1e2864907a5)) (q (w 0x782097c2270011 0x4940a38001009e 0x13e1b8812f0012 0x39c06782d1069d) (w 0xa24146804f01d6 0x133a027c0cf0522 0xd5420140e78d12 0x5ac20e40eb8742))) (q (q (w 0x1ce1868072824b 0xafa04ec1110139 0x1a92097c12d0e3e 0x4c607f82bf05ba) (w 0x220a3c1f10e19 0x1ac3ba40098516 0x186c04a805082a3 0x4be07f812e812b)) (q (w 0x3fc0ba416786a2 0xe07f800282d3 0x114a0b7c0ff08a1 0x3fc1e5417581fe) (w 0x69e07f8478831f 0x12320e1c0ff0c3d 0x3fc22f41cf81fe 0x7c607f844683c3))))) (q (q (q (q (w 0x11ba0fbc0ff0895 0x3fc16341ff81fe 0x34607f80d0842f 0xbf2113c0ff0e15) (w 0x3fc38f425d81fe 0x76e07f81da8513 0x1d2a146c0ff0e2d 0x3fc07242af81fe)) (q (w 0x7b607f81ec81cb 0xeaa158c0ff08b1 0x3fc26142c181fe 0xb1e07f844c8587) (w 0x1cb2164c0ff095d 0x3fc0f942d181fe 0x17607f805c83e7 0xafa169c0ff0e29))) (q (q (w 0x3fc11742bf81fe 0x13e02783c681ff 0x1262100c3ed0401 0x2c007422f80a6) (w 0x51c1d780fa8017 0x1c404c400f8876 0x51e0cc821681f7 0x66617a84b1079a)) (q (w 0x4f609e81e108c9 0x86e138821b0205 0xfb40ce83e90321 0xaec13b82f68323) (w 0x74a091c11f0246 0x1ac172419d8352 0x40c8848102e2 0x14c0d585288353)))) (q (q (q (w 0x47c00081a90aca 0x185c2d041a982e2 0x541bd83d305ea 0x5c409181a907d6) (w 0x47e0c88481023e 0x63408f83eb0325 0x17540b3411f823e 0x5d2091c36d0a86)) (q (w 0x41c081806901b6 0x147c2b4805d014a 0xc3c18f4167825a 0x1a406d81f0831b) (w 0x4b405281070206 0x163c07085768323 0x6a60f882be8327 0xc7418f801d05ba))) (q (q (w 0xaee09680db06ba 0x17ec03481f7015d 0x70a057c12d0c0e 0x1462176c12d0512) (w 0x940b6416582ca 0x32012c0cb069a 0x2065c29f053a 0x103c220416d836a)) (q (w 0x10ec0b1820a853b 0x58e05a810b04b6 0x1792105c2350875 0x17c141429f86ee) (w 0x16f4088823709a2 0x994378836d0ca6 0x99c1d485e5006e 0x3ec0798014806f)))))))) (q (q (q (q (q (q (q (w 0x4941a583870132 0xde0298037070a 0x144c02fc287053d 0x144a14fc285024b) (w 0x2c432e80150016 0xca41a4802d0146 0xa7c2c181e30802 0x99c21b840d006e)) (q (w 0x5201bc0530ade 0xd2401680b10016 0x112414d85e4853f 0x160c0f1829f0652) (w 0x102428980530ade 0x178c029856f0b06 0xbfe14282fd806e 0xbfc289805f05f9))) (q (q (w 0x63e1a8818e80bf 0x3d2097c12f0bf5 0xe1c32b829f0162 0x4bc2de823707e2) (w 0x15bc2e4853706a2 0x17c01b85e300a6 0x2c09240f58b06 0x3d405980b1002a)) (q (w 0x40a005c05f07e2 0xd441b582bb05da 0x562de85c90a6e 0x15bc01b85e30016) (w 0x274000400b80a6 0x14011807a806f 0xc74165834d0176 0xd941b182ef0672)))) (q (q (q (w 0x15c26880cf03aa 0x2a430882e10206 0x2c27980530ade 0x8e03481fe800b) (w 0x14dc02e8191057d 0x13cc1a985bd0b92 0x15ba002c0050016 0x2c279805305ce)) (q (w 0x165a002c0050002 0x40a005c005054e 0x7435c405f81b6 0x11c1e9407b8036) (w 0x61400040b1808a 0x2ee0b784668167 0x37408440f5827e 0x4fc23281f700ca))) (q (q (w 0x78c3778225047e 0x62407980068213 0x5bc0dc4125892e 0x61638280fc827f) (w 0x159a0c8c3770a01 0xbb20dcc50106de 0x15f42c3856106a2 0xa2409841f786d6)) (q (w 0x15bc38d8348847f 0xdb40918574853f 0x1d8a15fc10308f6 0x15a40fe42e186da) (w 0xb9e15b877483fb 0x1dd217ec7370001 0x1cdc3ba42ff8cbe 0x38431f85728603))))) (q (q (q (q (w 0x4be1a8812e8613 0xbfa186c19305fd 0xc042be85230576 0xc0417385c08603) (w 0xc06301856085cf 0x1284197430f8b0e 0xb9c186431982ea 0x90c22a82c085cf)) (q (w 0x27c1b2424386e6 0x1a4163409f8d66 0x41c0e281c700ca 0x2ec0a0430d8552) (w 0x15d200fc155003e 0x18dc0d540bb8c06 0xfb400082b70002 0xe441f9414187d2))) (q (q (w 0x7c0bd4155871e 0x155c06e80d90c12 0x8640a582ff00d6 0x73a00fc527073a) (w 0x102a0bdc37306a2 0x1c44218854902b2 0xf7c395817b08d2 0xa220acc1e3081e)) (q (w 0x70c3aa865d00ca 0x5440c641ab834e 0x7c2b181590356 0xb9c1ac839d06a2) (w 0x166c2bb85910a4e 0x7e1f481410b2e 0x50606a821b054d 0x7c11b81510505)))) (q (q (q (w 0x1ac141401f85ce 0x8c0814151846e 0x2ac0ba4023820e 0x15ea0acc023015a) (w 0xa842de42e78d46 0x6be25e81ae8543 0x414081810135 0xa840d782350cbe)) (q (w 0x28c06b83490652 0x20c0c2e7072a 0x98c15941af8502 0x68619481a08543) (w 0x4051828100a1 0xa0638285fd0ae6 0xa842b68569031d 0x10f414082b70002))) (q (q (w 0xc242e042e7803e 0xb9c10c86030613 0xa342db844e85cf 0x194082432f81c2) (w 0xcdc07e85728667 0x161c2e887050002 0x63a19cc3c501fb 0x180c2b6433d8afa)) (q (w 0x63e0aa818e868f 0xadc00082a1068e 0x7c19c83c5087a 0xa8415b80008673) (w 0x7c10c8281056f 0xc2618485868503 0x73c09e82890045 0xe8418882cf0386)))))) (q (q (q (q (q (w 0xdec08a81c705f2 0xd1c1e7860b0762 0xd4418782e702aa 0x7c14087050612) (w 0x1c1419b80008503 0x56425342e7803e 0x50417c831106f2 0x17742f1857306f6)) (q (w 0x8409e43098a7e 0xfe43368311038e 0x15a412a83cf06a2 0x3aa09ec3b10ade) (w 0x884051800b06f6 0xec409e81e3047a 0x1c141878309068e 0x7c19c843d05ce))) (q (q (w 0x6ca005c28106b2 0x38415f413d836e 0x177c0c785ea8367 0x6142b34281878a) (w 0xadc07e42bf8b6e 0x7ca15bc3c5003e 0xa9c11e851f06a2 0xa0407e82b7081e)) (q (w 0x3f61e2800b003e 0x7a20f9c47d02f5 0xffc04681f30c06 0x84c20783fd08ee) (w 0x2362be85870b12 0xd12085c10b0eb1 0x8f411084030146 0xb2c085857503c6)))) (q (q (q (w 0x17ac2f2837b0cda 0x198c113410b8bbe 0x17742f1803f07b2 0xb4a01fc5d10a7e) (w 0x11dc22086af0a6e 0xa9c0ad803f081e 0x7c046810b0552 0x1dda005c0fd0016)) (q (w 0xf6c1f9403f8e0a 0x33c1b28192811b 0x16540c7859a81fb 0x42e00583c5003e) (w 0x64c1b181a101f9 0x158a07ec577019e 0xd4417680010542 0x2342c8852700d6))) (q (q (w 0x6862ca83b10b2e 0x415081ab0ac5 0x1644293806b06a2 0xec404681a10aee) (w 0x3f408281030b2a 0x166c08586490b2e 0x197a085c01f0016 0xcdc00b8001051a)) (q (w 0x73c38885630566 0xf841a883e30386 0x15dc2c88527053a 0x7c2ca86e70762) (w 0x2c2cd810b081e 0x148c2be82ba8017 0x180c126410b8af6 0x70419a80728343))))) (q (q (q (q (w 0xd4434e80b50386 0x16841598017051a 0x180c12685b70a5a 0x7c08580e10b82) (w 0x33c1c340738016 0x1ce00580730217 0xaca0d5c0970461 0xc435241c18172)) (q (w 0x16e40c780970066 0x13242c085870566 0x28c38286890002 0x15ec08280570206) (w 0xc600f807300fe 0x1c1400083eb03cd 0x71c0e282c68067 0x2b403fc2a900ca))) (q (q (w 0xcc2b981030c0e 0x2c2e8853f0b82 0x15ba019c03100e6 0x1dda0f3c567096e) (w 0x4f413a41e98cbe 0x1aac11a81d90556 0x15c15981ab012e 0x408180a3020a)) (q (w 0xc4019801f0cbe 0x4bc2dd409780e6 0x63c0aa85330ada 0xca430181e6825f) (w 0x40c051802f0706 0x25c09783c5070a 0xc4019800b003e 0x28c1f8403180e6)))) (q (q (q (w 0xc403980338206 0x195c09040318016 0x2c019409785ee 0x1cdc3bb407380e6) (w 0x5d2090c5870b82 0x4be159817b002e 0x148c2bd80df01b6 0x16dc09740db8afa)) (q (w 0x38406e80d90a5a 0xc409081e901b6 0x91c0fe40db803e 0xaa4153860304e6) (w 0xf1432f80650602 0x4840d0810508ee 0x10f417040db81b6 0xc641af40df8af6))) (q (q (w 0x6403282f503ea 0x160c06f8103020a 0x36c01885230af6 0x4fc00040318016) (w 0x2d415981ab002e 0x8d4122824909d6 0x14b42db82a9054e 0x38406e80d90b82)) (q (w 0x7e00f80310396 0x2d612680e10269 0x46404280af0acd 0x2d408182710436) (w 0xc41538241017a 0xac200fc073003e 0xc611081070112 0x1ce00f819303d1))))))) (q (q (q (q (q (q (w 0xc62044c2fb0511 0x149c0af8065010e 0x17ec30380190326 0x2c03985770b1e) (w 0x42c019401f803e 0x73a005c00b003e 0x6341bc401f811a 0xdb42c44033894e)) (q (w 0x1a8205ac57b00e7 0x78416e82df0c9e 0x1a439340bd890a 0x2de05b802e81b7) (w 0xb3c0fa812d03e1 0x160c35282f50262 0x37e2be85230b02 0xb6c16c80e9064d))) (q (q (w 0x12f42e4805c8217 0x20419480af02ea 0x194162809b0692 0x17ec30380a30032) (w 0xbf413180df0432 0x4661d6803f01be 0x16dc2e1810b034d 0xa9c1d7832a8217)) (q (w 0x42a090c64f0d26 0x2c131818101f2 0x16f41bd83110242 0x16ec3828001007e) (w 0x3e600583ad0232 0x2ba039c16b00e5 0x1a42fd81f501fe 0x150c18f836b00ca)))) (q (q (q (w 0x5ac1b680790baa 0x2c01f80730432 0x3342e140af81f2 0x14b42db842b02d6) (w 0x2bc005803f0b7a 0x18fc2ba403f81f2 0xf22057c0e106da 0xd2416880e905b6)) (q (w 0x40c05180a901f3 0x158415d836b016a 0x10ac2be85230af6 0x20416d82f08217) (w 0xc1c1e4831d029e 0xd341a482cb0652 0x2c057815501d2 0x17ec30380190146))) (q (q (w 0xeb4005810b057e 0x15ea040c3c5007e 0x150c03f407380e6 0xdb400c85750baa) (w 0x5ac057c5fb0c0e 0x1fc34640e980e6 0x159c18680ad0146 0x1cc074852d0b6e)) (q (w 0x20601f800b0102 0x17ec051863f053d 0xecc07540e981c2 0xdec18880a305a2) (w 0xafc0f1830d0152 0x16ec29685b70ace 0x2c215810b01d2 0x3a6040803f075a))))) (q (q (q (q (w 0x1cc1c2822b015d 0x33411585c2815f 0x2bc29685b70b7a 0x10ac040838501d2) (w 0xfe01f83ad0016 0x5d2040c3310251 0x40c034808b055a 0xc4416080a5020e)) (q (w 0xfac1a985830426 0x58c29284e3007a 0x148c2be820f04c6 0xf600587050002) (w 0x13406581430369 0x4aa026c0ed06ca 0x134089408b84b2 0xe24071801e809b))) (q (q (w 0xfac04783530bb2 0x714000816309e2 0x14cc1548705038e 0x7e107842b0b8a) (w 0x41c05186390779 0x314026803a815f 0x10341fe837b09a2 0x3432b86750652)) (q (w 0x8d4171400d87d6 0x3439f811f023a 0x80c17480af00ae 0x7c129820f07ce) (w 0x22c131803f075a 0xe24113400d8016 0x179404783530552 0xb0201dc53709e6)))) (q (q (q (w 0x150c27c80ff0046 0xec1bd81210622 0x1941f5815502c6 0x83c006869100d2) (w 0xfc1d6803d003e 0x360f580f70016 0x68c1c2834b012d 0xeb405b801f846e)) (q (w 0xfc30b803f001a 0xc60188102801b 0x36c03f81ff0209 0xbcc19485a88077) (w 0x294011403d8252 0xf416d81cf05a2 0x15bc12a831105f2 0x147c382800107d6))) (q (q (w 0x8e21585690ac2 0x69c16880d105ad 0xc4401e82db039e 0x41f585830426) (w 0x15f4291870501b6 0x8c21e83590856 0x2c01f800d075a 0xe8c1d7820a809b)) (q (w 0x45408d85330a92 0x1fc01d803280d3 0xee06d814102aa 0x1112045c43d06b2) (w 0x10341948399062a 0x22a047c3ff0806 0xfc011804d00d2 0x8e00583ad001a)))))) (q (q (q (q (q (w 0x150a01dc5430075 0x45c08d85370e32 0x9c4067809e809b 0x92c1ab81df05b6) (w 0x11fc25182430ade 0x56c0908501038a 0xddc1548373017a 0x158428f8575054e)) (q (w 0x1a61ac842b0ad2 0x852045c18705a1 0xdcc04582db0102 0x1a4215857d0b12) (w 0xec09081848103 0x1a41ac808102aa 0xfc0058023075a 0x24c1524023801a))) (q (q (w 0xfc41a583630c26 0x1fa01dc23706b2 0x36c141804d02aa 0xec182816b046e) (w 0x3401f804b0132 0x3d201dc00b0046 0x1d7a034c157022a 0x17ec1ca84cd03ae)) (q (w 0x8ac064829880ff 0x2d4040c0530616 0xaf403b807e8127 0x1d1c133877280ef) (w 0x12f402d852f04a6 0x97c13283490652 0xfa400280a300a6 0x206040809300ee)))) (q (q (q (w 0x5ec0ac81ff0665 0x170429685b70b86 0xa6c03640938366 0x24c1f6800100d6) (w 0x80404080ad00a6 0x148c0fb857a80db 0x204029820100da 0x1b412682fe80db)) (q (w 0x38431f406d80a6 0xfb4128834c8103 0x138a03bc0770146 0x5d4264805d013a) (w 0x155c02f86650002 0x17609685230afa 0x11b401c80910681 0x18ec13382650692))) (q (q (w 0x17405180a909c6 0x1b403b857b01b6 0x14b400d81088073 0x155c112874101b2) (w 0x78c08381030bf6 0x6340ff81ce80bb 0xfb4000806b0cbe 0x170429685b706a2)) (q (w 0xe7402e80ad0102 0x6a202ec03900da 0x36c09681f700be 0x148c2c3857b06a2) (w 0x14c01c805d0afa 0x6e414d81b28073 0x17602985610ace 0x994029822f0371))))) (q (q (q (w 0xc8a01cc03900ba 0x33c1a682cb0c02 0x28c1f680010cbe 0x89201cc2010072) (w 0x78c37780d900d2 0x1be438c857480bb 0x1caa02fc2550ade 0x17e02f806983c6)) (q (w 0x1d5a036c29b0a01 0x1ac019407780a6 0x35406e811502b2 0x1dc0f184070e52) (w 0x1402f843d02f2 0xce1ac80530072 0x17e029824d0e99 0x101c340862d0e51))) (w 0x14c019805f03c6 0xce00281790072 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(2,15705055338),(3,74961887160650264221007992),(4,1139513521606033543),(5,16644571322),(6,105565600014401),(7,616550361403957515835134533735),(8,98967590600851),(9,107214867447922),(10,1053962167693164599),(15,1035948323838771314),(17,105565599457345),(18,8597011488651286331536),(19,842273745229897842),(20,1121499123901980838),(21,9187320822454533054599),(22,1720455),(23,10067533938),(24,27202971015873524723318806),(25,8633945523486452047919),(27,1121502420356177966),(28,15503728826),(29,127006479433793),(30,1121522764475162722),(31,119859653853249),(36,76471457997163812218822770),(37,120408737988662),(38,16913350691),(39,842273747042017394),(40,136354878382214),(41,1581239),(42,435806883542358030672054009992),(45,981884784526180375),(46,2332729662021641504674329439322118),(47,65893578449938100431274031),(48,56628540203025),(52,517972784979566639),(54,1139516820811071516),(55,9298212961023656091712),(56,124257364500594),(57,1121516166465863738),(58,1121499123834839191),(60,1135035763588563019),(61,517972787932028935),(62,1819518574713471015),(63,75263675920723790113456144),(68,117571983970627110842941463),(69,4427668979439303663671),(70,7181500493),(71,9335106464014079377458),(74,6752310067928904155270),(76,1017933924792713330),(77,8486484141098331586675),(78,1121502421832638609),(83,69520318695538267999698986),(88,58830448975883),(89,102815948431406),(91,12282126450),(93,1135007169977983041),(95,842273747646120104),(96,98967590625448),(97,8080516178031825715357),(99,14698102798),(102,37783359595004040105697314),(104,1841990941238583302),(105,120410080764061),(107,119859250954267),(109,450567),(111,1053968769124884538),(114,222846737750257574251306500102),(115,126453501706266),(117,5534541193251530752050),(124,42041886256207583809526102187334795288),(125,1017933924523991154),(126,58035302048270407935983643),(127,30225949548601065989029894),(143,94018043199622),(145,1134973632658202647),(146,614087780800692631159679533176),(147,873793445264703622),(150,745483),(152,213312437256283),(153,138553901924454),(162,788223404620783751),(163,32945368614000418885812230),(165,127005874454574),(166,100065222246415),(167,7718191139),(168,14697775151),(170,101),(172,1842004686878818314),(174,138553096323126),(176,1017933924591100018),(178,1135043456009134108),(179,100061665476633),(180,264949393471234821048244518918),(181,16980582514),(182,792727004046802990),(183,1823976541990764550),(186,1841990940500246534),(189,224308761665636),(191,10994520702001000833034),(193,14905446625006609326090),(198,630798),(199,68177841963111),(200,100066028134454),(202,235),(204,264948790447220592726694248454),(206,4243233078741328805926),(209,129207314694258),(211,4575242939725829963804),(214,69521278273011672465014826),(215,6863013036624194723886),(220,119858982518838),(222,102816485294234),(224,126456119353465),(225,213311967297608),(230,16711614645),(231,224307083575368),(232,869290946692645017),(233,517973337956999210),(237,247605841542286926641138581510),(245,195),(246,34456525915544701768908806),(247,14698586266),(248,1751918947952836614),(250,6107512851),(251,74960263824607592638070807),(252,102816619585650),(253,517972787932651562),(255,1842004685469474822),(259,13724936103172116332626),(262,986391134678147211),(264,1103484175300837491),(265,8634112156672665083962),(267,17531121683048928624328710),(275,224308761493576),(276,247605539200129040543652315146),(277,9335174021861546049650),(278,15638249682),(281,138553096405056),(285,1117019164310503472),(287,32342455433363877276082186),(294,981886985562406939),(297,17),(298,8634112154473641828406),(302,123314344774361545485942794),(304,9150404801458388541468),(308,9187239741167089385617),(311,3948067134974747607087),(321,14698561550),(324,1751930493898776586),(330,79724190687278),(334,68727597850732),(343,224307083542557),(345,126456119214201),(346,14698373267),(348,100616656707630),(349,54981688573979),(353,264949393729511754428645064722),(354,15704219683),(356,1842002486446235662),(370,463901001343385614),(373,124259512238194),(385,124259109585010),(392,7181451341),(393,14295916658),(395,1139547061006008435),(402,68726658187355),(406,185823505571858),(407,539759690702924679678257225734),(413,9335174021861613166706),(414,6862747308301315006522),(415,1139547610090455154),(417,1098984973653106802),(419,1035927977974349889),(435,120410080493651),(436,120410617364555),(446,194620672491619),(447,1099002566443196530),(448,194621209395299),(449,8338874179505261527154),(450,15705358563),(451,14698102898),(452,15089887047994768236578),(463,1228847),(466,138548129792015),(467,7158178969948368552070),(476,1121520564311597170),(477,76171514150199426742018163),(487,544998784011919398),(490,6899902032168378056819),(498,986372988507799602),(499,139104932520117),(506,950359589014364275),(509,563016481593163832),(514,579425458483194323611368767535),(526,138554170359914),(527,82470352248930),(529,139104932503705),(538,119859653607488),(540,102816551755830),(543,1925135),(555,3154403342),(557,2028374673607142817089751238328326),(560,213861857312840),(565,3186987),(569,3350827),(576,1035908187906162790),(577,9150638968851158327395),(579,136904768495769),(587,1116972981198831736),(602,463901001410535466),(606,58829979664443),(608,8486367031561879601216),(623,116006262300722),(628,106115221422129),(644,138555110105300),(656,819735405792378934),(660,864771402066083904),(676,517946396499173414),(678,29922832695026112912244742),(679,806213060897169490),(683,385046),(684,463901001410535438),(719,8043338911974282559516),(761,6980165667),(763,136354878128230),(767,1035947773545725979),(769,8120705079),(773,8120705072),(787,66527366266918),(788,1035930179346415643),(790,8486484158686758821927),(793,9150639008432972570679),(796,1515585),(799,63225878470682),(800,4206308054403348234258),(802,8389484592),(804,8634112159971199967296),(807,8389484648),(813,68726658187338),(815,385050),(817,7248601161),(822,66527366496326),(825,136905573720217),(828,1663046),(836,213009),(845,1121502421899804825),(848,1486246157188956230),(850,7181393990),(853,100617260753031),(854,16913219740),(855,68727597850731),(860,517972787932479526),(873,1117021365884239977),(875,1116991675178483832),(887,517946396499173398),(895,1035926881885814886),(898,532527),(900,873792346222944394),(913,134704335314994),(916,2029367053930761338907),(920,563013182521401386),(927,7158165463545855164550),(928,1117012566838542363),(934,58827831894042),(941,138555109376120),(945,1135026965348057115),(947,47),(954,1892398),(955,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1de0df81bb03b5 0xe1400080330131 0x12019c03900a6 0x17e019800100be) (w 0x16dc394806700ed 0x374137813905ca 0x1d340bc85ff01c2 0x4002803900be)) (q (w 0xd9c20140338066 0x196c136805f85de 0x33c2b682550e62 0xe41c280050132) (w 0x15ca040c0530aea 0x43c1d884e10d36 0x193c1b980ff03aa 0x1cc40be814d0322))) (q (q (w 0x15a42b68033000a 0x6401c80530a3e 0x20408181050132 0xe402983850aea) (w 0x14c06a806c8103 0xb0c1da841e80db 0x954138808503be 0x147c2b480390ada)) (q (w 0x26408180a300a6 0x141c2808100da 0x574036c0530072 0x1b40dc829b00a6) (w 0x9421d406d80a6 0x1774012c267013a 0x13c41ec810d053a 0x20601c85df0c52)))) (q (q (q (w 0xdec048c32d0805 0x2a40ff84a10102 0x36407080a3015a 0x74a040c04d03c6) (w 0xffc03e83dd02ee 0x6c0b7805d06f6 0x20408386ef044a 0x36406e81a5009a)) (q (w 0xe14029809903c6 0xe40368033000a 0x1762db82268037 0x7403f86270e81) (w 0x2b409d810700b2 0xf64331805d03fe 0x6c2ff87630a5a 0xe4036800501c2))) (q (q (w 0x14c31f80988037 0x1660ba8226803b 0x164021804107a1 0xf641b686630b6e) (w 0x28c0124043820a 0x190404481c2804b 0x43401285eb06a2 0x13e41b5836f0a32)) (q (w 0x18fc02185c30baa 0x2b40558005009a 0x7409981030152 0x1b401983850036) (w 0xa6c314401b8072 0xdec1f240258072 0x33c029809903c6 0x9601c8385004a))))) (q (q (q (q (w 0x96012829b01ad 0xa5c08681d10dfd 0x13c41b785110526 0xabc2cf404d8b76) (w 0xd441d8808d02ea 0x14b42db85c100ca 0x8ac1c18329097a 0x74026863f005e)) (q (w 0x28c05580ad0152 0x10f40128103020a 0xe14029806d0036 0x6e01980050072) (w 0x137c141401d87d6 0x5cc0ad854d0412 0x4e417285590a92 0x12b4250809106fa))) (q (q (w 0x364080845703fe 0x2b41ac83c501ba 0x40f1801b0aae 0x74000865f003a) (w 0x4442748558804b 0x1334080805b046a 0x18b403082250a92 0x402980e10bfe)) (q (w 0x9432f81e30072 0x12d2012c01d0002 0x121a017c26d00ee 0x8e41d18741075e) (w 0x12b410f832f0702 0x7fc1368173037e 0x2b402d82e50ab2 0xe431685ff0202)))) (q (q (q (w 0xce070852d00a6 0x41c1128067005d 0x17fc31685b70066 0xe402980e101ba) (w 0xf1401281510cbe 0x6e00e80010036 0x33c126806b018d 0x14c000865f0002)) (q (w 0xaba00dc01b003a 0x37c072832105ba 0x2b40ba81010afa 0x84c05885610156) (w 0x51a00ec5230b06 0x100c1e983cd03ca 0xd8c1b2832905de 0x84c2b080df0af6))) (q (q (w 0x160c029810700f6 0x7401c801b0b02 0x14c2c182130162 0x33c0d2801b0072) (w 0x148c03981f6803b 0xe1c2bd40258af6 0x33c291857d0576 0x161a00ec01b003a)) (q (w 0xa2404e81c306a2 0x1a2403284c90622 0x4142c185230afa 0x7408180a909c6) (w 0xe410980530ac2 0x264012402f8036 0x74081802f004b 0x6c01c8053070a)))))) (q (q (q (q (q (w 0x7940ee8168803b 0xbe083822500ce 0xbc054848709c5 0xebc1da8587033a) (w 0x160c2be8405079e 0x160402985610272 0xe14012402f8072 0x401780530072)) (q (w 0x7b2012c01b003a 0x88c0338063040a 0x940818107044a 0x740008139005e) (w 0xe402985610b02 0x5bc0c1401d8036 0xb942ac8045032e 0x197c05580ad0202))) (q (q (w 0x741e285810a46 0x6c02985610072 0x11c0ba825c804b 0x40418f818d0576) (w 0xf142c085230afa 0x2ac0568039003a 0xbe029801b0ac2 0x2742c3817b0679)) (q (w 0x1a2403284c902ea 0x148c2be802f020a 0xe400e83c50b02 0x2a427180ab015a) (w 0x400d80530ac2 0x11c18f401b804a 0x41a012c065020a 0x6e00e801b087e)))) (q (q (q (w 0xf4a00ec4610261 0xbe201832906d2 0x2019c18b0001 0x62400040398292) (w 0x11e0d88000808b 0x2026c1450001 0x1aac000405b8686 0x186106800080bb)) (q (w 0x2003c0070001 0xe9c00040498092 0x19604a800080c7 0x2a000c1250001) (w 0x1c8c11640678036 0x87c11a843b086e 0x15dc2ca81e30272 0xe341ff406d8036))) (q (q (w 0x1c1403640778726 0x1b6033877702d6 0x1ee00d87050aed 0x1f600d80230aed) (w 0x941b6815904b9 0x1fe2ca859d06e6 0x1b41e2801b0a4e 0x8c03e81e300ee)) (q (w 0x68c03940818036 0x20410c80670026 0x149c2c8807e80e7 0x1b603683c50036) (w 0x4c00d81a3007d 0x1cc03680810432 0x1b600d82328027 0x1a82009c3e90025))))) (q (q (q (q (w 0x1ce24d81cf05ba 0x18fa03fc02502b1 0x6c2cb864901fa 0x1f400d80230026) (w 0x178c0c785d880fb 0x192402f865a8103 0x1f202fc59d0b2e 0x1a42cb407d8eea)) (q (w 0x4c03e801b0aee 0x8aa034c07d0e0a 0xe1203ec0690432 0x4c033807d0eea) (w 0x19c21580cc80fb 0x148c2be858300d2 0x162400d85770026 0xea03dc07b00fa))) (q (q (w 0x5ac033403b8036 0xb7c0e7406780d2 0x1ec327837300fe 0x16742cb85910a4e) (w 0x19e00d801300ce 0x86400d8099007d 0x4c1c2806700d2 0x158a009c0670076)) (q (w 0x8e009801b0046 0x6c2b1804b007d 0x3c10840138026 0x139412d867300ca) (w 0x28c00c81af01fe 0x149c07e8103020a 0x52c2ca800b0b22 0x192418880250036)))) (q (q (q (w 0x1d9c00d85970296 0x8c00681950046 0x58400f400f8036 0x341c2858d00da) (w 0x3c009801b032a 0x2c006814b02d6 0x1d9c00780130036 0x2a006c26b0017)) (q (w 0xa44005400f850e 0xc6c16482ae8027 0x141426083510037 0x149c2c88649014e) (w 0xc5a011c59b0ac6 0x177201dc1d307ae 0x7bc01d856d0c06 0x8c005817104f6))) (q (q (w 0x10f404081710026 0x5fa01dc777001e 0xfcc157819b08e6 0x941a883b10476) (w 0x16442ca80230a0a 0x116a011c00d0b36 0xa9c30181c7048a 0xfcc1c883dd0552)) (q (w 0xf3c33685f30042 0x1b5a01fc37b0762 0x426a804d0516 0x1c06780f10d12) (w 0xd1a000c00b051e 0x2040118001007e 0x60058291087a 0x182c157851f0711))))))) (q (q (q (q (q (q (w 0xfe1a8823d048a 0x1ddc007803b0001 0xee142800a8003 0x12e2ee87310bd5) (w 0x1794369863307f5 0x6a032c56f0bc6 0x19b41c885750a86 0xdec0e9873107a6)) (q (w 0xddc2ef401b86a2 0x12c00dc01b00cf 0x1a6002803b02ca 0x874017406d82e2) (w 0x8f41bd83cf0062 0xd642ba859d0bbe 0xca40a786af001a 0x6c0b280ef06c6))) (q (q (w 0x1b400580650096 0x2c410b402f82e2 0x15c08281070106 0x840db819702da) (w 0xf3c33683f9026e 0x19c006837b0762 0x5943ad801b8036 0x401780050076)) (q (w 0x2ec03740218eee 0x15e03280318d5e 0x17ac077837702c9 0x2c0178057000e) (w 0x63bb80010042 0xf4c177827b06c9 0x2c0b885df06f6 0xbe1bb85108043)))) (q (q (q (w 0x5c401080578e62 0x1ddc002800f0076 0x81c14484b88043 0xd8406783290206) (w 0xdec1e982ef06ca 0x15d42a185df004a 0xd8a02bc05700cf 0x2c0de827f07ea)) (q (w 0xe9401b84f880db 0x16201bc5750152 0x64280850d0156 0x198c017405986ee) (w 0x45c02083d900b2 0x414081803700ae 0xec007806d019e 0x10ac3bb80050042))) (q (q (w 0xa2c00540218002 0xce019800a805f 0x2a01bc0f30015 0x3bc005405981e2) (w 0x1ee13e800a80df 0x2a03ec2790015 0x340bf407f84fe 0x2260fc800a8107)) (q (w 0x2a046c0b30015 0x9dc0054045808a 0x24e147800a8123 0x2a04ac27b0015) (w 0xcec00540978872 0x27600682168133 0x2a04fc0bf0015 0x3411440a586fe))))) (q (q (q (q (w 0x2be069800a814f 0x2a058c0c30015 0x18400540b3856a 0xa6014800a80c3) (w 0x2a03ac0750015 0x9c00540b587aa 0x1c6038800a804f 0x2a003c0070015)) (q (w 0x12400540bb837a 0x18e031800a8093 0x2a015c02b0015 0x24005404f809e) (w 0x2e00681988013 0x154089870904d1 0x4c02380350142 0xa54046802f0182))) (q (q (w 0x2cc08f802d0662 0xb3433c400d808a 0xdcc289808b015e 0x134400685e506ee) (w 0x15bc2ec85c904a6 0x421587770b2e 0x2541b2402f8042 0x5c41bd83d305de)) (q (w 0x72400684ce806b 0x8401a85950552 0x2ba006c001005e 0x19c1ec83d105de) (w 0xbc006802180ae 0x360b880010856 0xdd4055817500e5 0x33c06d80250206)))) (q (q (q (w 0x14dc2e4851300da 0xbe00983590ade 0xc6c35c821d011d 0x40c082837b07a6) (w 0x1bfa01ac06d019e 0x39c278804d0846 0x24c05480350902 0x33c0818059006e)) (q (w 0xb5401e403580da 0xd412a8521069a 0x40c0518059006e 0xfda01ac06d019e) (w 0x100a01bc3dd032e 0x2ac042808704aa 0xde01b809c808b 0xbc01a80418082))) (q (q (w 0x40c02281050032 0x144a017c06d019e 0x8201ac5e506ee 0xbc21580350082) (w 0x114082801900de 0x3403680cf0206 0xe1a000c7770002 0x7a006c2eb00f6)) (q (w 0x43bb838501f6 0x95c1bd85f68003 0x8c40ec809f0806 0xd8c02e80b90652) (w 0x7e0288039011a 0xca4040854f0bc5 0x1441b1801f00ba 0x7c03d805c803f)))))) (q (q (q (q (q (w 0x1ddc1c2800d00a2 0x24c004400d8002 0x7e02e80508013 0x100c11a82a70c91) (w 0xd8c0e083290462 0x76403e8053000e 0x7e0288039003e 0x3400f808905d5)) (q (w 0x363bb8001070a 0x7e12c82b90051 0x234060824f0399 0x86000800d003e) (w 0x14c29486390e7d 0x1fc030805900ba 0xa2017c0010042 0x17c15382350776))) (q (q (w 0x27c0ec80530126 0xbc3bb807d003e 0x5b2014c001001a 0x49c0cf8039004e) (w 0x5841dc80610546 0x2c401480890132 0xe14006801f0042 0x600080530eee)) (q (w 0x125a006c4830bb9 0xfc2e040218566 0xa9c130836f02aa 0x10f404081ad0026) (w 0x1ddc0078171004f 0x9405340298002 0xaa41538197048a 0x1dc04080270046)))) (q (q (q (w 0x4400981d902a6 0x2ec03f80b50126 0x1ddc0078029000e 0x592011c001087a) (w 0x1ddc03440278076 0x194018804a8053 0x8c3bb81710052 0x1c00d80268053)) (q (w 0x1a002c777000a 0x143bb80650062 0x159a002c0230052 0x4c21a8603012e) (w 0x6e000800f0027 0x9415d823f0205 0x174429f85730b82 0x10f400080810036))) (q (q (w 0x4c003401b8066 0x6e00d8001001e 0xc4c048850900b5 0x140388063005a) (w 0x1600d8033070a 0x6c000803b0d59 0x8c30182328047 0x1c00d800102ba)) (q (w 0x9411f4005800a 0x14fc2b985c10206 0x10f404081550026 0x140678777001e) (w 0x48c2e140078002 0x2ac1d885f30086 0x17aa007c103015a 0x2ac007853f0086))))) (q (q (q (q (w 0x178a007c103015a 0x574099800f002a 0x33c0008777000e 0x3440d34005800a) (w 0xc4401e82db039e 0x16ec2de80db06f6 0x1e2b3852d0b6e 0x1c0aa82c50575)) (q (w 0x81a003c777087a 0xdec25c849f065a 0x16f401282890006 0x1142b3852d0b76) (w 0x28c21580f88007 0x3e0aa836b0206 0xc00780a902cd 0x1c08181050032))) (q (q (w 0x5ac3bb843d0856 0x2a001c001000a 0x11ac041400783ea 0x191433181970386) (w 0xdcc012873107b2 0x2e2db85bb0b7a 0x198c045803b0465 0xddc1b983d90a16)) (q (w 0x10ac2dd85bd0b86 0x7c4098400f82aa 0x1e409680db03ea 0xdb40aa85430bca) (w 0xc3bb815d001e 0x1a001c0050002 0x177c2f2807906f6 0x7640754005825a)))) (q (q (q (w 0xdec1d881c100ba 0x3e02885c10b76 0x7ec01281f5006d 0x4e028801705ea) (w 0xd4400982f50039 0x94003401382aa 0x5c009800d05ea 0x204003c00f00a2)) (q (w 0x1c20e400d887a 0x1ddc0018001001a 0x13c0248508800f 0x17405b802100c6) (w 0x1c04480a50606 0x1e0018777070a 0x36046802b00c5 0x1d408180cf00fd))) (q (q (w 0x2404d400f8146 0x2600f800d001e 0xf9c00480930021 0x2c2e14009803e) (w 0x1a9416780048017 0x1074005837b064a 0x1ddc00080090266 0x1ab2002c003000e)) (q (w 0xcfc05b800d009e 0x2240008777070a 0x1dd40018007000a 0x41c051839f0003) (w 0xf5800100d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h79 h94 h95 h107 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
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
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1285,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u1 Z8 1)⟩,⟨Z406,(R u94 Z1527 94),Z3613,Z406⟩,⟨(R u15 Z735 15),Z1887,Z3944,(R u15 Z735 15)⟩,⟨Z1046,Z2513,Z4059,Z1046⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z3003,(R u1 Z104 1)⟩,⟨(R Z510 u66 66),(R u94 Z1551 94),Z3706,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z3984,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4084,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u1 Z206 1),Z1404,(R (R (R (R Z3199 u30 30) u61 61) u64 64) u190 190),(R u1 Z206 1)⟩,⟨Z594,(R u98 Z1735 98),Z3868,Z594⟩,⟨Z941,(R u98 Z2151 98),Z4014,Z941⟩,⟨(R u56 Z1191 56),Z2693,Z4131,(R u56 Z1191 56)⟩⟩,⟨⟨(R u39 Z310 39),Z1436,Z3495,(R u39 Z310 39)⟩,⟨(R u15 Z634 15),(R u98 Z1826 98),Z3923,(R u15 Z634 15)⟩,⟨(R u82 Z999 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z4034,(R u82 Z999 82)⟩,⟨Z1247,(R u56 Z2767 56),Z4159,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1303 18),(R (R Z2960 u123 123) u125 125),(R u65 Z26 65)⟩,⟨(R u1 Z423 1),(R u94 Z1532 94),Z3637,(R u1 Z423 1)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z1900 u103 103),Z3948,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1063,Z2539,Z4064,Z1063⟩⟩,⟨⟨(R u65 Z126 65),Z1375,Z3017,(R u65 Z126 65)⟩,⟨(R u15 Z518 15),(R (R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64) u160 160),Z3756,(R u15 Z518 15)⟩,⟨(R u82 Z906 82),Z2064,Z3988,(R u82 Z906 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2630,Z4092,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,Z3318,(R u65 Z231 65)⟩,⟨(R Z615 u108 108),(R u98 (R Z1745 u66 66) 98),Z3902,(R Z615 u108 108)⟩,⟨Z960,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z4018,Z960⟩,⟨(R u56 Z1202 56),Z2707,Z4143,(R u56 Z1202 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1440,Z3506,(R u39 (R u15 Z318 15) 39)⟩,⟨Z651,(R u98 Z1838 98),Z3927,Z651⟩,⟨(R u82 Z1009 82),(R (R Z2328 u111 111) u125 125),Z4042,(R u82 Z1009 82)⟩,⟨Z1256,(R u127 (R u119 Z2843 119) 127),Z4166,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1323 82),Z2969,(R u65 Z31 65)⟩,⟨(R u65 Z441 65),(R u94 Z1536 94),Z3644,(R u65 Z441 65)⟩,⟨Z820,(R u46 (R u34 Z1922 34) 46),Z3955,Z820⟩,⟨Z1072,(R u34 (R u18 Z2560 18) 34),Z4071,Z1072⟩⟩,⟨⟨Z139,(R (R Z1392 u95 95) u123 123),(R (R (R Z3093 u59 59) u64 64) u188 188),Z139⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1666 1) 34),Z3800,(R u107 Z542 107)⟩,⟨(R u82 Z912 82),(R u107 Z2091 107),Z4002,(R u82 Z912 82)⟩,⟨(R u119 Z1159 119),(R u56 Z2652 56),Z4099,(R u119 Z1159 119)⟩⟩,⟨⟨Z275,Z1425,Z3325,Z275⟩,⟨(R u15 Z619 15),(R Z1770 u43 43),Z3913,(R u15 Z619 15)⟩,⟨Z969,(R u48 (R u44 Z2240 44) 48),Z4024,Z969⟩,⟨Z1213,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4149,Z1213⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z3524,(R (R Z348 u79 79) u103 103)⟩,⟨Z663,(R u39 Z1854 39),Z3934,Z663⟩,⟨Z1023,(R u46 Z2339 46),Z4047,Z1023⟩,⟨Z1264,(R u56 Z2872 56),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1341,(R Z2991 u42 42),(R u1 Z99 1)⟩,⟨(R u65 Z449 65),(R u94 Z1541 94),Z3665,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),Z3960,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2586 82) 98),Z4076,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1398,(R (R Z3121 u108 108) u123 123),(R Z190 u66 66)⟩,⟨(R u107 Z558 107),(R u98 (R u65 Z1692 65) 98),Z3842,(R u107 Z558 107)⟩,⟨Z935,(R u107 Z2103 107),Z4008,Z935⟩,⟨Z1184,(R u56 Z2665 56),Z4126,Z1184⟩⟩,⟨⟨(R u15 Z305 15),Z1429,Z3445,(R u15 Z305 15)⟩,⟨(R u15 Z630 15),(R Z1795 u103 103),Z3918,(R u15 Z630 15)⟩,⟨(R u18 Z974 18),Z2276,Z4029,(R u18 Z974 18)⟩,⟨Z1235,(R u56 Z2755 56),Z4153,Z1235⟩⟩,⟨⟨Z400,(R u94 Z1479 94),Z3559,Z400⟩,⟨Z671,(R u39 Z1868 39),Z3939,Z671⟩,⟨Z1038,(R u46 (R Z2354 u42 42) 46),Z4052,Z1038⟩,⟨Z1274,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184),Z1274,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1286,(R (R (R Z2938 u59 59) u61 61) u185 185),(R (R u1 Z18 1) u2 2)⟩,⟨(R u1 Z417 1),(R u94 Z1528 94),Z3632,(R u1 Z417 1)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1888,Z3945,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1048,Z2525,Z4060,Z1048⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z3004,(R u65 Z116 65)⟩,⟨Z512,(R u94 Z1552 94),Z3726,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3985,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4088,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u1 Z207 1),Z1406,(R u94 Z3221 94),(R u1 Z207 1)⟩,⟨Z599,(R u98 Z1736 98),Z3895,Z599⟩,⟨Z948,(R u98 Z2163 98),Z4015,Z948⟩,⟨(R u56 Z1192 56),(R Z2696 u120 120),Z4132,(R u56 Z1192 56)⟩⟩,⟨⟨(R u15 Z314 15),Z1437,Z3496,(R u15 Z314 15)⟩,⟨Z637,(R u98 Z1828 98),Z3924,Z637⟩,⟨(R u82 Z1000 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z4035,(R u82 Z1000 82)⟩,⟨Z1248,(R u56 Z2768 56),Z4160,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),(R (R Z2964 u123 123) u125 125),(R u65 Z28 65)⟩,⟨(R u1 Z424 1),(R u94 Z1533 94),Z3639,(R u1 Z424 1)⟩,⟨Z814,(R Z1901 u103 103),Z3951,Z814⟩,⟨Z1064,Z2541,Z4065,Z1064⟩⟩,⟨⟨(R u65 Z128 65),Z1381,Z3071,(R u65 Z128 65)⟩,⟨(R u15 Z524 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3773,(R u15 Z524 15)⟩,⟨(R u82 Z907 82),Z2083,Z3992,(R u82 Z907 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u119 Z2639 119),Z4094,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),Z1418,Z3319,(R u65 Z238 65)⟩,⟨(R Z616 u108 108),Z1746,Z3903,(R Z616 u108 108)⟩,⟨Z961,(R (R (R u107 Z2220 107) u108 108) u123 123),Z4019,Z961⟩,⟨Z1203,Z2719,Z4144,Z1203⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1447,Z3517,(R u39 (R u15 Z320 15) 39)⟩,⟨Z652,(R u98 Z1841 98),Z3930,Z652⟩,⟨(R u82 Z1011 82),(R u48 (R u46 Z2331 46) 48),Z4043,(R u82 Z1011 82)⟩,⟨Z1259,(R u127 (R u119 Z2847 119) 127),Z4167,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 (R u82 Z1325 82) 94),Z2972,(R u65 Z32 65)⟩,⟨(R u65 Z443 65),(R u94 Z1538 94),Z3649,(R u65 Z443 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1932 98),Z3956,(R (R Z826 u79 79) u112 112)⟩,⟨Z1074,(R u34 (R u18 Z2561 18) 34),Z4072,Z1074⟩⟩,⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R (R (R Z3118 u108 108) u123 123) u128 128),Z172⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1668 1) 34),Z3810,(R u107 Z547 107)⟩,⟨(R u82 Z914 82),(R u107 Z2093 107),Z4005,(R u82 Z914 82)⟩,⟨(R u119 Z1171 119),(R u56 Z2653 56),Z4100,(R u119 Z1171 119)⟩⟩,⟨⟨Z276,Z1426,Z3327,Z276⟩,⟨(R u15 Z620 15),(R u107 Z1780 107),Z3915,(R u15 Z620 15)⟩,⟨Z970,(R u48 (R u44 Z2241 44) 48),Z4026,Z970⟩,⟨Z1214,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4150,Z1214⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z3525,(R (R Z350 u79 79) u103 103)⟩,⟨Z664,(R u39 Z1855 39),Z3935,Z664⟩,⟨Z1025,(R u48 (R u46 Z2343 46) 48),Z4048,Z1025⟩,⟨Z1265,(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1344,Z2992,(R u1 Z100 1)⟩,⟨(R u65 Z450 65),(R u94 Z1542 94),Z3670,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1971 39),Z3981,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1089 18),(R u98 (R u82 Z2587 82) 98),Z4077,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1400,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z191 u66 66)⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1694 65) 98),Z3849,(R Z559 u79 79)⟩,⟨Z937,(R u107 Z2106 107),Z4011,Z937⟩,⟨(R u56 Z1186 56),Z2671,Z4127,(R u56 Z1186 56)⟩⟩,⟨⟨(R u39 Z307 39),Z1430,Z3488,(R u39 Z307 39)⟩,⟨(R u15 Z631 15),Z1799,Z3920,(R u15 Z631 15)⟩,⟨(R u18 Z981 18),(R u46 Z2281 46),Z4031,(R u18 Z981 18)⟩,⟨Z1236,(R u56 Z2756 56),Z4155,Z1236⟩⟩,⟨⟨Z402,(R u94 Z1481 94),Z3560,Z402⟩,⟨(R u94 Z700 94),Z1872,Z3941,(R u94 Z700 94)⟩,⟨Z1039,Z2499,Z4055,Z1039⟩,⟨Z1277,Z2912,Z1277,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2948,(R u65 Z24 65)⟩,⟨(R u1 Z420 1),(R u94 Z1529 94),Z3633,(R u1 Z420 1)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1898,Z3946,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1051,Z2537,Z4062,Z1051⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z3015,(R u65 Z118 65)⟩,⟨(R u15 Z513 15),Z1606,Z3745,(R u15 Z513 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3986,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4090,Z1129⟩⟩,⟨⟨(R u1 Z211 1),Z1407,(R (R (R Z3224 u110 110) u125 125) u128 128),(R u1 Z211 1)⟩,⟨Z612,(R u98 Z1739 98),Z3900,Z612⟩,⟨Z949,(R u107 Z2211 107),Z4016,Z949⟩,⟨(R u56 Z1197 56),Z2700,Z4141,(R u56 Z1197 56)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1438,Z3500,(R u39 (R u15 Z315 15) 39)⟩,⟨Z643,(R u98 Z1829 98),Z3925,Z643⟩,⟨(R u82 Z1007 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z4037,(R u82 Z1007 82)⟩,⟨Z1251,Z2778,Z4161,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u94 (R u82 Z1319 82) 94),Z2965,(R u65 Z29 65)⟩,⟨(R u1 Z426 1),(R u94 Z1534 94),Z3641,(R u1 Z426 1)⟩,⟨Z815,Z1905,Z3953,Z815⟩,⟨Z1070,(R u34 (R u18 Z2551 18) 34),Z4066,Z1070⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1389 u95 95) u123 123),(R u44 Z3085 44),(R u65 Z129 65)⟩,⟨(R u15 Z529 15),(R (R Z1657 u95 95) u128 128),Z3774,(R u15 Z529 15)⟩,⟨(R u82 Z909 82),(R (R Z2086 u42 42) u43 43),Z3997,(R u82 Z909 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R Z2644 u123 123),Z4097,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1421,Z3321,(R u65 Z239 65)⟩,⟨(R Z617 u108 108),(R u39 Z1752 39),Z3908,(R Z617 u108 108)⟩,⟨Z964,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z4020,Z964⟩,⟨Z1210,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4147,Z1210⟩⟩,⟨⟨Z329,Z1464,Z3519,Z329⟩,⟨Z653,(R Z1850 u108 108),Z3932,Z653⟩,⟨(R u82 Z1012 82),(R u48 (R u46 Z2332 46) 48),Z4044,(R u82 Z1012 82)⟩,⟨Z1260,(R u127 (R u119 Z2850 119) 127),Z1260,Z1260⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1329 82),Z2978,(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z446 65),(R u94 Z1539 94),Z3661,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3958,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,(R u98 (R u82 Z2577 82) 98),Z4073,Z1076⟩⟩,⟨⟨Z173,Z1394,(R (R Z3119 u123 123) u128 128),Z173⟩,⟨(R u107 Z548 107),(R u34 (R u1 Z1669 1) 34),Z3813,(R u107 Z548 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2094 107),Z4006,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1176 u95 95),(R u56 Z2654 56),Z4102,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),Z1427,Z3328,(R Z298 u66 66)⟩,⟨(R u15 Z621 15),(R u107 Z1781 107),Z3916,(R u15 Z621 15)⟩,⟨(R u18 Z971 18),(R u48 (R u44 Z2242 44) 48),Z4027,(R u18 Z971 18)⟩,⟨Z1216,(R Z2751 u125 125),Z4151,Z1216⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3550,(R (R Z351 u79 79) u103 103)⟩,⟨(R Z665 u79 79),(R u39 Z1866 39),Z3937,(R Z665 u79 79)⟩,⟨Z1027,(R u48 (R u46 Z2344 46) 48),Z4049,Z1027⟩,⟨Z1267,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1355,Z2995,(R u1 Z101 1)⟩,⟨(R u65 Z452 65),(R u94 Z1545 94),Z3697,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z3982,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2594,Z4078,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z194,Z1401,Z3177,Z194⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),Z3854,Z565⟩,⟨Z938,Z2109,Z4012,Z938⟩,⟨Z1187,Z2682,Z4128,Z1187⟩⟩,⟨⟨(R u15 Z308 15),Z1432,Z3489,(R u15 Z308 15)⟩,⟨(R u15 Z632 15),(R u44 (R u34 Z1801 34) 44),Z3921,(R u15 Z632 15)⟩,⟨(R u18 Z983 18),(R u46 Z2285 46),Z4032,(R u18 Z983 18)⟩,⟨Z1239,(R u56 Z2757 56),Z4156,Z1239⟩⟩,⟨⟨Z403,Z1490,Z3561,Z403⟩,⟨(R u94 Z703 94),Z1877,Z3942,(R u94 Z703 94)⟩,⟨Z1043,Z2511,Z4057,Z1043⟩,⟨Z1280,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),(R (R Z2959 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u1 Z421 1),(R u94 Z1530 94),Z3635,(R u1 Z421 1)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1899 u103 103),Z3947,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2538,Z4063,Z1052⟩⟩,⟨⟨(R u65 Z125 65),Z1370,Z3016,(R u65 Z125 65)⟩,⟨(R u15 Z517 15),(R (R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64) u160 160),Z3749,(R u15 Z517 15)⟩,⟨(R u82 Z902 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3987,(R u82 Z902 82)⟩,⟨Z1130,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4091,Z1130⟩⟩,⟨⟨(R u1 Z212 1),Z1412,Z3317,(R u1 Z212 1)⟩,⟨(R Z614 u108 108),(R u98 Z1742 98),Z3901,(R Z614 u108 108)⟩,⟨Z951,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z4017,Z951⟩,⟨(R u56 Z1200 56),Z2706,Z4142,(R u56 Z1200 56)⟩⟩,⟨⟨(R u15 Z317 15),Z1439,Z3505,(R u15 Z317 15)⟩,⟨Z650,(R u98 Z1837 98),Z3926,Z650⟩,⟨(R u82 Z1008 82),(R (R Z2327 u110 110) u125 125),Z4040,(R u82 Z1008 82)⟩,⟨Z1254,(R Z2802 u120 120),Z4165,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1322 82),Z2966,(R u65 Z30 65)⟩,⟨(R u65 Z440 65),(R u94 Z1535 94),Z3642,(R u65 Z440 65)⟩,⟨Z817,(R u46 (R u34 Z1910 34) 46),Z3954,Z817⟩,⟨Z1071,(R u34 (R u18 Z2557 18) 34),Z4069,Z1071⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1390 u95 95) u123 123),(R u44 Z3091 44),(R u65 Z130 65)⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1663 1) 34),Z3799,(R Z536 u43 43)⟩,⟨(R u82 Z910 82),(R (R Z2088 u42 42) u43 43),Z3998,(R u82 Z910 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2647,Z4098,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z244,Z1424,Z3323,Z244⟩,⟨Z618,(R u39 Z1765 39),Z3912,Z618⟩,⟨Z966,(R (R (R u107 Z2222 107) u111 111) u123 123),Z4021,Z966⟩,⟨Z1211,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4148,Z1211⟩⟩,⟨⟨Z332,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z3521,Z332⟩,⟨Z654,Z1852,Z3933,Z654⟩,⟨Z1021,(R u48 (R u46 Z2333 46) 48),Z4045,Z1021⟩,⟨Z1262,(R (R u119 (R Z2855 u103 103) 119) u120 120),Z1262,Z1262⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u82 Z1332 82) 94),(R Z2989 u42 42),Z88⟩,⟨(R u65 Z447 65),(R u94 Z1540 94),Z3663,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z3959,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),(R u98 (R u82 Z2583 82) 98),Z4074,(R u18 Z1077 18)⟩⟩,⟨⟨Z184,Z1395,(R (R (R Z3120 u108 108) u123 123) u128 128),Z184⟩,⟨(R u107 Z554 107),(R u98 (R u65 Z1689 65) 98),Z3823,(R u107 Z554 107)⟩,⟨Z917,(R u107 Z2102 107),Z4007,Z917⟩,⟨Z1182,(R u56 Z2664 56),Z4125,Z1182⟩⟩,⟨⟨Z300,Z1428,Z3424,Z300⟩,⟨(R u15 Z622 15),(R u107 Z1792 107),Z3917,(R u15 Z622 15)⟩,⟨(R u18 Z972 18),(R u44 (R (R Z2247 u42 42) u43 43) 44),Z4028,(R u18 Z972 18)⟩,⟨Z1225,Z2753,Z4152,Z1225⟩⟩,⟨⟨Z353,(R u94 Z1478 94),Z3553,Z353⟩,⟨(R Z666 u79 79),(R u39 Z1867 39),Z3938,(R Z666 u79 79)⟩,⟨Z1032,(R u48 (R u46 Z2345 46) 48),Z4050,Z1032⟩,⟨Z1273,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2998,(R u1 Z102 1)⟩,⟨Z498,(R u94 Z1546 94),Z3703,Z498⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z3983,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2597,Z4083,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u1 Z205 1),Z1403,(R u46 Z3194 46),(R u1 Z205 1)⟩,⟨Z593,(R (R u34 (R Z1729 u2 2) 34) u42 42),Z3866,Z593⟩,⟨Z940,Z2115,Z4013,Z940⟩,⟨(R u56 Z1189 56),Z2683,Z4130,(R u56 Z1189 56)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1433,Z3491,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z633 15),(R u44 (R u34 Z1813 34) 44),Z3922,(R u15 Z633 15)⟩,⟨(R u82 Z998 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4033,(R u82 Z998 82)⟩,⟨Z1242,Z2762,Z4157,Z1242⟩⟩,⟨⟨Z404,(R (R Z1499 u95 95) u125 125),Z3582,Z404⟩,⟨(R u94 Z714 94),Z1886,Z3943,(R u94 Z714 94)⟩,⟨Z1044,Z2512,Z4058,Z1044⟩,⟨Z1282,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1282,Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
