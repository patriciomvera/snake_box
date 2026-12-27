import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369355310) (lf 90119) (lf 90119)) (lf 1384489) (lf 5973286983) (lf 1941613)) (node (node (lf 1140973575) (lf 133056611369066) (lf 1140973575) (lf 1140973575)) (lf 26391433494542) (lf 133605361344659) (lf 2039929)) (node (lf 118207768879251) (lf 16443220149) (lf 977398781112287384) (lf 3162411)) (node (lf 990895282651873428) (lf 4094124085) (lf 1053968771944571042) (lf 128652524994576))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 7181393995) (lf 16040911023)) (node (lf 97316510998665) (lf 3288719377) (lf 14832836821) (lf 136904768684216)) (node (lf 31338296188951) (lf 101167352135846) (lf 122610245066955) (lf 3293509)) (node (lf 270365) (lf 139100906021037) (lf 57181517660230) (lf 128653061865496))) (node (node (node (lf 92919001391241) (lf 16241279043) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 15906480331) (lf 134706483716307)) (node (lf 5570453523) (lf 63225610002451) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 1269787) (lf 8120639513) (lf 8389369941) (lf 3342685)) (node (lf 1417379) (lf 3758489632) (lf 1071983720075411622) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 136354072559706) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 63227757764691) (lf 112434528969722038816768052)) (node (lf 99516339658901) (lf 8929061900174174208146) (lf 48934106505241) (lf 3277079)) (node (lf 14698111123) (lf 32439015923739) (lf 1135028616763637916) (lf 3342709)) (node (lf 56628540137479) (lf 5839069255) (lf 58830516477995) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 14564270279) (lf 68726792478797)) (node (node (lf 9961448974183116652550) (lf 138554706460786) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 97318524477583) (lf 1089990970819895442) (lf 66528238960728)) (node (lf 100615582834823) (lf 31339772796951) (lf 51133398278171) (lf 3162419)) (node (lf 14966546575) (lf 33539064504349) (lf 827491) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 129207314784459) (lf 7248609328)) (node (lf 936828446616682632) (lf 401449) (lf 14832803989) (lf 68726792364093)) (node (lf 101715094462613) (lf 1515577) (lf 999920078253867210) (lf 3293511)) (node (lf 270353) (lf 851282596235411612) (lf 131407277777123) (lf 10469269532))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 14027432077) (lf 134156727894226)) (node (lf 12013707411) (lf 102816619602099) (lf 122609976631495) (lf 3187075)) (node (lf 50031738707979) (lf 101717107875993) (lf 8389369885) (lf 3260771)) (node (lf 1876137) (lf 680003) (lf 7047274537) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 15704342629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685025453) (lf 63228026183699) (lf 136905641320661)) (node (lf 954862087250813074) (lf 7852171315) (lf 8120901705) (lf 3277083)) (node (lf 120409073868947) (lf 32438948806682) (lf 1827031) (lf 83572547584016)) (node (lf 96218610196615) (lf 5839052807) (lf 58830449360938) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 15638077641) (lf 139104127639757)) (node (lf 96216999387271) (lf 792729753094504590) (lf 7852433491) (lf 136905641238745)) (node (lf 14429642899) (lf 30790016974870) (lf 50583642456090) (lf 3309881)) (node (lf 14899429526) (lf 4094074909) (lf 1876195) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 128657491853515) (lf 64329148555347)) (node (lf 936845489248239752) (lf 97318457409704) (lf 48934106587159) (lf 68726725247036)) (node (lf 101715094446217) (lf 3825655833) (lf 999919527894007962) (lf 3293515)) (node (lf 417827) (lf 1135011022027194524) (lf 128108608413863) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 133055269191766) (lf 2885902347) (lf 2885902347)) (lf 8633913990596238000266) (lf 5033746447) (lf 2007157)) (node (lf 14161207443) (lf 133603213615283) (lf 972895731106496662) (lf 3285391)) (node (lf 10537361547) (lf 136901614182553) (lf 139103053766861) (lf 3342697)) (node (lf 1026919682631073954) (lf 1679561) (lf 108807751456828358694338600) (lf 12483584058))) (node (node (node (lf 112710479093899) (lf 16643981413) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 120410953392339) (lf 134706483601589)) (node (lf 30238247673863) (lf 12416622771) (lf 136903762043093) (lf 3227941)) (node (lf 103914386186389) (lf 102816351084699) (lf 753696) (lf 95667175669776)) (node (lf 127004935774343) (lf 127008023060679) (lf 130307900334251) (lf 16912449571)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 15638012041) (lf 1067481769849749676)) (node (lf 783705509597364358) (lf 1071952929991475342) (lf 14564368595) (lf 136905574121688)) (node (lf 14429905047) (lf 101717107957911) (lf 122610379350219) (lf 3178821)) (node (lf 2214830105) (lf 95509714816837451367415836) (lf 1892455) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 14630469699) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 6241755211) (lf 63779392733266)) (node (lf 3422740499) (lf 63225610018867) (lf 48384350765078) (lf 139104597410012)) (node (lf 972861642219094152) (lf 3825639449) (lf 8389369947) (lf 3293523)) (node (lf 1466531) (lf 3825606689) (lf 1071984270166999238) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 15369715802) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 4966629390) (lf 68727329415253)) (node (lf 7748434236364146507923) (lf 133603213598867) (lf 5973401685) (lf 3293449)) (node (lf 102814874558603) (lf 1531963) (lf 139103053652125) (lf 3342701)) (node (lf 56628540153895) (lf 1876173) (lf 1049465172316979368) (lf 14631067738))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 26941189316623) (lf 120410819158163) (lf 9298276040563618513076)) (node (lf 10256632912558071889926) (lf 12685090997) (lf 136903762043033) (lf 3162407)) (node (lf 121508719730843) (lf 103366643761306) (lf 106993846205060452603936802) (lf 119856431841296)) (node (lf 127005875298439) (lf 126458200129735) (lf 1071986469458690218) (lf 11677491246))))) (node (node (node (node (node (lf 155655) (lf 126455514972206) (lf 155655) (lf 155655)) (lf 3288670247) (lf 7047028807) (lf 8389501035)) (node (node (lf 3154255887) (lf 136355146301546) (lf 3154255887) (lf 3154255887)) (lf 25841342136334) (lf 1089990970954121427) (lf 66528306077785)) (node (lf 10268893319) (lf 16443154581) (lf 1117012018828214424) (lf 3195179)) (node (lf 990895282651873420) (lf 4094124077) (lf 1089997568963535010) (lf 133050571571216))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 6107521035) (lf 131407344877742)) (node (lf 114910844559501) (lf 401455) (lf 16443449557) (lf 1121530463204868280)) (node (lf 2066179465188917542920) (lf 101167352135830) (lf 122610245066907) (lf 3342661)) (node (lf 2214797329) (lf 139100906021021) (lf 57181517660198) (lf 133051108442136))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 13758980237) (lf 134706483716275)) (node (lf 3025491222364862709779) (lf 63225878437907) (lf 119311441748119) (lf 1958111)) (node (lf 32437539397651) (lf 94300641405253634983526424) (lf 6241820701) (lf 3318163)) (node (lf 1482915) (lf 32989107322912) (lf 1908841) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 138553095848026) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 63228026216531) (lf 112434676543674628493180980)) (node (lf 117108525703317) (lf 8929061901273685835922) (lf 66526426882073) (lf 3293463)) (node (lf 12550627467) (lf 32989308665898) (lf 1135028616360984732) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 6912811079) (lf 59380809351242) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 15638012103) (lf 8389501005)) (node (node (lf 9731956875) (lf 138555109113976) (lf 9731956875) (lf 9731956875)) (lf 96218744414351) (lf 1744981) (lf 66528238960696)) (node (lf 118207768879239) (lf 31339772698647) (lf 51133398212635) (lf 3277107)) (node (lf 14966513807) (lf 68723570860085) (lf 860261) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 120410282221707) (lf 884784)) (node (lf 7674638247921714299016) (lf 401425) (lf 16443416725) (lf 68727262249052)) (node (lf 119307280507029) (lf 3825655861) (lf 999920078253867162) (lf 3342663)) (node (lf 1335331) (lf 1135011022429913260) (lf 128108608643271) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 15369683030) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 15906611405) (lf 134156727894194)) (node (lf 14161191059) (lf 100617462112403) (lf 118211661586583) (lf 3195139)) (node (lf 10404224881745549475850) (lf 136901614297257) (lf 68725718556701) (lf 3309923)) (node (lf 1482925) (lf 811075) (lf 66527500755017) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 11879686285) (lf 102157552558725185994768402) (lf 136905641320629)) (node (lf 954862087519248530) (lf 4094107701) (lf 5973286937) (lf 3326235)) (node (lf 120409073868939) (lf 103916399648939) (lf 6241853473) (lf 85771570872336)) (node (lf 127005338443943) (lf 6912794631) (lf 131407546245347) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 119858981978166) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 14027399305) (lf 139104127639725)) (node (lf 11745239183) (lf 1071953480082866342) (lf 6241853525) (lf 136905641238713)) (node (lf 118209782145171) (lf 30790016876566) (lf 50583642390554) (lf 3326265)) (node (lf 14899429518) (lf 8389107765) (lf 1908965) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 119860459298954) (lf 64329148555315)) (node (lf 1204243) (lf 97318323159184) (lf 48934106488855) (lf 139104664527037)) (node (lf 119307280490633) (lf 8120639543) (lf 1810525) (lf 3342667)) (node (lf 811043) (lf 4094107697) (lf 131407143526599) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 136353804124246) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 606278) (lf 68727597867123)) (node (lf 12013756563) (lf 102816619585683) (lf 999917878962077846) (lf 3293443)) (node (lf 12550643867) (lf 833265998702641304) (lf 121510733389981) (lf 3178861)) (node (lf 1368103) (lf 1745097) (lf 136904835915977) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 16644874360) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 133605092925651) (lf 139104933028053)) (node (lf 47832447000599) (lf 12685058227) (lf 119311441764505) (lf 3260709)) (node (lf 121506572230805) (lf 846779546229620890) (lf 720928) (lf 100065222246416)) (node (lf 100617059360903) (lf 118210990497927) (lf 131407411962059) (lf 16912769148)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 1663051) (lf 1135037413527748780)) (node (lf 1187857) (lf 1450033) (lf 14832804051) (lf 136905574121656)) (node (lf 118209782145159) (lf 101717107859607) (lf 122610379350171) (lf 3195205)) (node (lf 2214830105) (lf 103916399665309) (lf 57731273482311) (lf 10201374744))) (node (node (node (lf 92918464454791) (lf 1876035) (lf 92918464454791) (lf 92918464454791)) (lf 129204361732267) (lf 7315628109) (lf 63779392733234)) (node (lf 5570224147) (lf 63225878454323) (lf 48384350666774) (lf 139104597409980)) (node (lf 972878684850667668) (lf 8120639541) (lf 6241869853) (lf 3342675)) (node (lf 1859747) (lf 4026990640) (lf 1071984270166999206) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 126458467762266) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 14027423944) (lf 68727329415221)) (node (lf 15944596496403) (lf 6863008549520194945170) (lf 5973401673) (lf 3162383)) (node (lf 120407060603019) (lf 33539064487979) (lf 1135028616763703500) (lf 3285391)) (node (lf 30239724199943) (lf 1876181) (lf 1117020815994978472) (lf 1876003))) (node (node (node (lf 918828891648401546) (lf 133056342933606) (lf 918828891648401546) (lf 918828891648401546)) (lf 25841409253391) (lf 133605361377491) (lf 9150688575524852891828)) (node (lf 10256777027746147745798) (lf 12416622741) (lf 136903762026649) (lf 3211559)) (node (lf 121506572181645) (lf 846779546229620890) (lf 106994141352965631956762658) (lf 9664503824)) (node (lf 6715398561535624495238) (lf 117661167575174) (lf 1071986469458493610) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128654538260526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 7047159881) (lf 7315742797)) (node (node (lf 3154239499) (lf 138554169589866) (lf 3154239499) (lf 3154239499)) (lf 97318524510375) (lf 981902380739747986) (lf 66528305946681)) (node (lf 12282175639) (lf 1499191) (lf 1794139) (lf 3244331)) (node (lf 990895282651824268) (lf 4094124061) (lf 1089999767986790562) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 7181262859) (lf 7315726385)) (node (lf 114910844559497) (lf 401453) (lf 14564368533) (lf 2072701)) (node (lf 3246879176145877778452) (lf 101167352037526) (lf 122610245001371) (lf 3162439)) (node (lf 2214797329) (lf 139100905971869) (lf 57181517430822) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 14832771277) (lf 134706483585203)) (node (lf 10134659219) (lf 92487031301390908245950482) (lf 122610110881991) (lf 1949918)) (node (lf 50031738724379) (lf 101717107974297) (lf 8389369933) (lf 3162467)) (node (lf 1417385) (lf 581699) (lf 8121032807) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 11611234445) (lf 50033618214931) (lf 112434676557187076642734132)) (node (lf 117110136316053) (lf 3825639475) (lf 8120901717) (lf 3326231)) (node (lf 14698111115) (lf 32989308665882) (lf 14967070935) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 59380809351210) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 13490512009) (lf 8389500973)) (node (lf 96216999387275) (lf 131403384971431) (lf 5973385299) (lf 66528238829624)) (node (lf 118209782161559) (lf 30239992635415) (lf 50033349713947) (lf 3309875)) (node (lf 10335993998) (lf 33539064438813) (lf 893029) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 129206375243915) (lf 852016)) (node (lf 936845489248256140) (lf 97318524526737) (lf 1761367) (lf 68727262249020)) (node (lf 119307280507017) (lf 66524279136309) (lf 999920078253801626) (lf 3162443)) (node (lf 319523) (lf 1135011022429913244) (lf 128108608643239) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 126458199326806) (lf 2885804043) (lf 2885804043)) (lf 8633913991695816810658) (lf 14832738445) (lf 134156727763122)) (node (lf 10403111059) (lf 133602945179827) (lf 999917878962176198) (lf 3227907)) (node (lf 10404368996933625331722) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 1876141) (lf 630857) (lf 8121032777) (lf 12215148598))) (node (node (node (lf 112709673787531) (lf 16241279077) (lf 112709673787531) (lf 112709673787531)) (lf 15906250925) (lf 102158438002440724053245970) (lf 139104664576213)) (node (lf 1237015) (lf 7852204085) (lf 8120901657) (lf 3178789)) (node (lf 8043618171440365453450) (lf 103916399648923) (lf 753752) (lf 9663963152)) (node (lf 100616656707719) (lf 56630687883271) (lf 131407546245323) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 12214640694) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 15638143177) (lf 130307900154029)) (node (lf 11745222795) (lf 1071953480082866318) (lf 7852466261) (lf 136905641107641)) (node (lf 12282159239) (lf 30239925518358) (lf 50033282596890) (lf 3277117)) (node (lf 14899396750) (lf 8389107757) (lf 1941733) (lf 10201096216))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884532266470469812234) (lf 128656552321162) (lf 64329148424243)) (node (lf 3422724115) (lf 1466419) (lf 47834326425623) (lf 139104664395965)) (node (lf 119309428007061) (lf 66524279136297) (lf 6241869909) (lf 3162451)) (node (lf 1368227) (lf 4094107681) (lf 131407143526567) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 138552827412566) (lf 5033517067) (lf 5033517067)) (lf 3288703019) (lf 606222) (lf 66528306159701)) (node (lf 14161240211) (lf 133603213631667) (lf 999917328870719638) (lf 3326211)) (node (lf 14698127515) (lf 1116994424628740264) (lf 139103053766813) (lf 3244397)) (node (lf 30239724216359) (lf 1876169) (lf 136904835915945) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 118211795902611) (lf 139104933028021)) (node (lf 47832446984211) (lf 12148170901) (lf 136903762043081) (lf 3309861)) (node (lf 103914386186381) (lf 103366643826858) (lf 1859683) (lf 102264245534736)) (node (lf 127005875364007) (lf 127007083520135) (lf 131407411962027) (lf 100067235512366)))) (node (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 6107537483) (lf 16040943847)) (node (lf 79724190736521) (lf 3288719405) (lf 16443416787) (lf 136905573990584)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 121510733439179) (lf 3227973)) (node (lf 2214830097) (lf 139100906021045) (lf 57731273482279) (lf 15369175064))) (node (node (node (lf 92919001325703) (lf 15435874371) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 14027432139) (lf 63779392602162)) (node (lf 3422773267) (lf 32439284424723) (lf 47834259308566) (lf 139104597278908)) (node (lf 972878684850667656) (lf 3825541145) (lf 68725718605901) (lf 3211609)) (node (lf 10773348927599370633250) (lf 4026990624) (lf 1044962122311188646) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 128657491050586) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 1728595) (lf 68727597867093)) (node (lf 86321931657363) (lf 8929061901273753084066) (lf 8120901719) (lf 3162391)) (node (lf 120409073885339) (lf 33539064487963) (lf 995415378645057692) (lf 3277173)) (node (lf 56628540203047) (lf 125358554317000) (lf 1925227) (lf 1335397))) (node (node (node (lf 918828892453707914) (lf 136354877866086) (lf 918828892453707914) (lf 918828892453707914)) (lf 26391433527334) (lf 120410953375891) (lf 9298262528114529304756)) (node (lf 10268893331) (lf 16443187381) (lf 136903761928345) (lf 3309863)) (node (lf 846763051944411276) (lf 102816283967642) (lf 106994141370980030466244642) (lf 15369109520)) (node (lf 8486285992611741450374) (lf 126457260597382) (lf 1062978719843958954) (lf 119858445107246))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 14027399367) (lf 7315742765)) (node (node (lf 3154239495) (lf 136355683172466) (lf 3154239495) (lf 3154239495)) (lf 97318524510351) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 14429659287) (lf 31339772796967) (lf 51133398278219) (lf 3309867)) (node (lf 14966546583) (lf 8389107771) (lf 1876069) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 99740291233316286277107722) (lf 884840)) (node (lf 792713258540826760) (lf 3288670225) (lf 16443482325) (lf 68727329366109)) (node (lf 84122774184073) (lf 100617260679318) (lf 120410684874907) (lf 3211591)) (node (lf 270361) (lf 139100905906333) (lf 56631426072614) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 119861129461846) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 15906513101) (lf 133605898215603)) (node (lf 10403094675) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3162371)) (node (lf 50031738707987) (lf 136901614297269) (lf 6241755165) (lf 3228003)) (node (lf 1482921) (lf 614467) (lf 7047274569) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 15906218155) (lf 63227757748243) (lf 139104933028083)) (node (lf 117110136348821) (lf 4094074931) (lf 5973385241) (lf 3244315)) (node (lf 14698373275) (lf 32989308600346) (lf 1827035) (lf 3219847)) (node (lf 100617059377319) (lf 6912925767) (lf 59380809154602) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 14564335817) (lf 110016824868412175078228012)) (node (lf 9731956871) (lf 131403384971407) (lf 6241820755) (lf 66527433523256)) (node (lf 12282159251) (lf 30790016974886) (lf 50583642456138) (lf 3211577)) (node (lf 122056126677134) (lf 68723570860061) (lf 958565) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 129207314768011) (lf 1990771)) (node (lf 936845489248256136) (lf 97318524493969) (lf 48934106587207) (lf 68727262117948)) (node (lf 119309428007063) (lf 3825655849) (lf 990912328639266970) (lf 3244363)) (node (lf 352291) (lf 1135011022429847708) (lf 131407277777095) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 128657222615126) (lf 5033287691) (lf 5033287691)) (lf 8633859947400709554314) (lf 15906480269) (lf 133605831098546)) (node (lf 12013723795) (lf 102816485367955) (lf 999917878962176150) (lf 3260675)) (node (lf 10537361555) (lf 136901614280857) (lf 139103053766869) (lf 3309929)) (node (lf 1876149) (lf 11953940565911115726914) (lf 8121032745) (lf 12482723875))) (node (node (node (lf 95118293049483) (lf 16242221170) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 102158438020455122562727954) (lf 139104664576181)) (node (lf 30238247673875) (lf 7852236853) (lf 103972048106303450790821912) (lf 3195173)) (node (lf 86322065875085) (lf 103916399583387) (lf 6174736416) (lf 10939924496)) (node (lf 127005875314855) (lf 98531217821732469624815622) (lf 131407546245291) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 14564270217) (lf 139104127393965)) (node (lf 11745222791) (lf 1071953480082833550) (lf 7852499029) (lf 136904835801273)) (node (lf 14429642887) (lf 101717107957927) (lf 122610379350227) (lf 3350935)) (node (lf 122056126677134) (lf 8389107741) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 9740205152083120300038) (lf 14362001475) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082665643) (lf 1679437) (lf 63228563054643)) (node (lf 1812127763) (lf 32439284441139) (lf 48384350765126) (lf 139104127525053)) (node (lf 828746454143238280) (lf 66524279136281) (lf 6241869901) (lf 3277139)) (node (lf 1400995) (lf 4094042145) (lf 131407143297191) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 14630559834) (lf 9597722763) (lf 9597722763)) (lf 4094009387) (lf 573454) (lf 66528306159669)) (node (lf 14161436819) (lf 133602945163411) (lf 1777753) (lf 3350935)) (node (lf 102814874558611) (lf 1116994424494424216) (lf 139103053717661) (lf 3309933)) (node (lf 56628003282983) (lf 1745101) (lf 136904835670185) (lf 14630469667))) (node (node (node (lf 112711552868493) (lf 16913309820) (lf 112711552868493) (lf 112711552868493)) (lf 26941189349415) (lf 133605361361107) (lf 136905641074869)) (node (lf 47832446984199) (lf 16443154611) (lf 119311441666201) (lf 3326245)) (node (lf 121506572230797) (lf 103366643826842) (lf 63229100089443) (lf 117657408552976)) (node (lf 127005338427527) (lf 127008023044231) (lf 1071986469458690250) (lf 102266258800686)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 7181279307) (lf 16040943791)) (node (lf 114908697059469) (lf 3288719401) (lf 14295916693) (lf 1121530463204868280)) (node (lf 1253401) (lf 828762948696850582) (lf 121510733439131) (lf 3260741)) (node (lf 2214830097) (lf 103916399599773) (lf 56631493189671) (lf 126454038577176))) (node (node (node (lf 110511187370119) (lf 15704342595) (lf 110511187370119) (lf 110511187370119)) (lf 129205167038635) (lf 14832738507) (lf 63228495937586)) (node (lf 5570256915) (lf 63225878470707) (lf 122610110882003) (lf 139104060407996)) (node (lf 972878684850651272) (lf 8120639529) (lf 68725718605853) (lf 3244381)) (node (lf 1384611) (lf 4026925088) (lf 1071984270166769830) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 133055537627226) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 50033618231379) (lf 68727597867061)) (node (lf 99516339626131) (lf 8929043885775664726162) (lf 5973401625) (lf 3211543)) (node (lf 12550627475) (lf 33539064422427) (lf 1135028616763703452) (lf 3309941)) (node (lf 56628003266567) (lf 1630279) (lf 59930564976683) (lf 1876131))) (node (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 26391433527310) (lf 133605092909203) (lf 9298276040562678857908)) (node (lf 100615582834835) (lf 12685058197) (lf 1117012018962530504) (lf 3326247)) (node (lf 990878240020267148) (lf 1548349) (lf 133606435250403) (lf 126453501706256)) (node (lf 8486322021408760414342) (lf 1646665) (lf 1071985919098699946) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc2446c58d0c1d 0x1682447c2ab0546 0x168a448c3c50796 0xf72449c1ad0366) (w 0x13b43cf4895881e 0x21f244cc5c5112f 0x15fc2dc4897912e 0x227627b83dc9137)) (q (w 0x176a44fc5c50d11 0x10f444a48a18426 0x1c743b187549147 0xa62307c3cf0c1e) (w 0x77413e48a5848a 0x4240f98324914f 0x22ae15183c09153 0x134a456c1a50ae5))) (q (q (w 0x8ac13f48af8216 0x22ce343862c9163 0x4a45ac3c10ae6 0x1c2245bc1b905b2) (w 0xb1437687098eca 0x4640cb48b9837a 0x22f6199830e9177 0x19fa45fc3870775)) (q (w 0xe2c35648c185fa 0x9402348c38cbe 0x101c20784d2918b 0xa5403085fa918f) (w 0x1b142db84d29193 0x232e17882da8b6f 0x233613182670d75 0x1932467c1f50b75)))) (q (q (q (w 0x41c0ca48d18cce 0x2356083819091a7 0x41c40848d78ff6 0x4a46cc191020a) (w 0x237604a88db8faa 0x4e246fc56911a9 0x4a470c10709ee 0x1fcc00947d98fb2)) (q (w 0x1f463e8801291c7 0x1c8a472c14f02a2 0x239e37b83cf0dae 0xa4a44ec4f31139) (w 0x1f7c00948e983ea 0x59400947df87ba 0x165c35c48eb82c2 0x1f3400948ed8b2a))) (q (q (w 0x204419988528f9b 0x23c60fa832691df 0x207a479c55107b9 0x74247ac81109ba) (w 0x1d9c37748f78426 0x1c2a377c1bd0e1e 0x1b4637982c70da2 0x1c3e42587d503a1)) (q (w 0x1aea3eac719079d 0x74247cc5950b2e 0x1bda3f9c8770fe6 0x64a36bc1bd0dae) (w 0x3f40c846f7812a 0x1a7247ec15f11f7 0x19ac47b48ff8cce 0x6d434e86a10b2e))))) (q (q (q (q (w 0x24062cb864a91ef 0x18c1ba49038b22 0x17c1be490586ee 0x24260b38196920f) (w 0x242e0da81b9064d 0x59c0b1815f0fb1 0x243e1228292921b 0x58c488c095032d)) (q (w 0x245612285fa9227 0x17e248bc6670c95 0x5840c849198afe 0x247623185109237) (w 0xa6248fc6670d31 0x118c42d492183ea 0xe143e2492390f6 0xe5c1df4925870e))) (q (q (w 0x20b41c287bc924f 0x1f041c288309253 0x24b62e285a49257 0x1bbe43886ef0685) (w 0x4a497c7c90025 0x5cc075490b9216 0x3aa498c0c70952 0x165c324493385ea)) (q (w 0x6d40fe49358b22 0x164c2cb869a83fb 0x24e61698322926f 0x17ec2c2493b81fe) (w 0x1374404493d80ca 0x9c42fd493f8ff6 0x17c053494184c6 0x72c1aa494380b6)))) (q (q (q (w 0x77442d4945838a 0x44400949479026 0xbe41bb4949822e 0x1d94363494b85e2) (w 0x6f400286ed129b 0x89e113822d129f 0x1a324a8c5c30d15 0x23c3bc49538caa)) (q (w 0x1a324aac167121a 0x74c2d3495789da 0x256e25280ea92b3 0x124aec4170089) (w 0x942363c6c90d8e 0xccc3d246c984c2 0x8ac404495f8662 0xccc3fa49619066))) (q (q (w 0x255e19b895692c7 0x160a4b2c1dd0b4d 0x17fa2c1c1bb0b22 0xc3a4b3c06300ca) (w 0x1842ff49698b3a 0xccc1e0496b80be 0x25be2e2868e92db 0xef24b8c6510d71)) (q (w 0xdfc35e4973870a 0x1fc13f49758ca2 0x153e2a788f292ef 0x25c2479c0d10321) (w 0xde24b8c6390c02 0x194435e49798a3e 0x5a4295497b8a66 0x1afc18086b892fb)))))) (q (q (q (q (q (w 0x98c134829492ff 0x260e10682949303 0x1afc35c83010cf5 0x261e15f8364930b) (w 0x1afa4c4c22b0bcd 0x774187498b8c02 0x263e25386be931b 0x1c6439ac7650e69)) (q (w 0x1cb63b2872c9323 0xc4a4c9c6730d79 0x180c358499583a6 0x26660178196932f) (w 0x18aa4cdc47b0a61 0x12841ee499d8c06 0x268620484ce933f 0xaca4d1c43f0a55))) (q (q (w 0x9a41d449a58396 0x26a615a8326934f 0x19f24d5c1c506ad 0x26b634c86a105fa) (w 0xdf24d7c2f30751 0x25c42f149b1856a 0x26ce2e186a092e3 0xbc41a949b58652)) (q (w 0x1a7410e85d8936f 0x91c14c49b98d32 0x26f610781fc9377 0x270619389bf8646) (w 0x270e087819101a6 0x1c623c6c78d0025 0x1c661e78005129a 0x2536310861f0b01)))) (q (q (q (w 0x271615b82bd129d 0x271e35a83010cfd 0x64a0dfc1bf0025 0xb5419349c98116) (w 0x27362e1869a9397 0x6f24e7c2d506f9 0xdfc35f48e791ce 0x274e25186b893a3)) (q (w 0x16024eac6670d71 0x10241fd45818b22 0x157c1eb856093af 0x158623d84ce8abf) (w 0x27662a884290a59 0x19224edc89d115d 0x13d434c49dd894e 0x87434e49df8bae))) (q (q (w 0x268426a49e18d32 0x278e35e880a9343 0x2462368c6d10379 0x268c29849198c3a) (w 0x279616a864e9347 0x1a32165c2cb0645 0x14e428749e78ca6 0x1074211871893d3)) (q (w 0x27b62bf864893d7 0x14ac29480650869 0xbe413881d093df 0x27c634e89e10d72) (w 0xdda4f9c3970779 0xd8431f49f582ce 0x194434449f78bd2 0x16e432485c313f3))))) (q (q (q (q (w 0x204c231881093f7 0x178a4fec5670ad2 0x117c38c49ff8c06 0x17240f14a0188ca) (w 0x17a2501c5a70b42 0x8e40e84a058842 0x281e0fb81eb0026 0x282617b830106e9)) (q (w 0x282e1ee84710865 0xa62506c5390a25 0x18442fb49839306 0x284616a864a941f) (w 0x284e2b883b70d61 0x64a50ac5c70c4d 0x1acc30d4a1782aa 0x7ec16d81c506f2))) (q (q (w 0x184c33f4a1985ee 0xc5c0e886a11437 0x193c17b8a1903de 0x102c24285bb0c92) (w 0x17e41fd89d707a6 0x176a50cc57f0d86 0x1a742ed4a1d8cd2 0x19243258499062e)) (q (w 0x287e10983dd143a 0x742510c5690909 0x192432782f71436 0x287c1e985d31442) (w 0x16e42e0821303f6 0x15fc36188010f92 0x286c2b48a189437 0x17e4217842d00ca)))) (q (q (q (w 0x1b0c40087c90bfe 0xc4250cc00d0afe 0x22c0c64a1b856a 0x288603f818c943f) (w 0x1a6a511c45b0151 0x2896023821f0436 0x289e33484f11371 0x544514c1a10f59)) (q (w 0x66c0a887ac9457 0x19a44f68a26945b 0x28be12489ce944f 0x1924120866d0c35) (w 0xf5c400857f1432 0x2866276856e8483 0x1eb4045806b1445 0x15cc0d2819b0ee2))) (q (q (w 0x135c27d878f144a 0xf5c40086691372 0x14cc2b74a238482 0x28c62b387fc944b) (w 0x634519c07f08ad 0x1fec1f384bb01da 0x288c51ac93f1006 0x1ff2511c2410ad2)) (q (w 0x28b42b94a3791d6 0x26e426b84fb0f1e 0x90612088010cd2 0x1ff43d6853b0add) (w 0x28ac49f856702a2 0x9062b48a230482 0x3cc511c3e70975 0x200c26b84fb0f1e))))))) (q (q (q (q (q (q (w 0x19243fd857f1372 0x289e4008669144e 0x28dc515c5390d55 0x1944336880b0f92) (w 0x15a451a80d30c9a 0x1f2412080130c02 0x99c1254a27944e 0x1b0c32785ff116e)) (q (w 0x202c5158a30946b 0xb5c32686510cda 0x28d42bf8a270fea 0x1f2412080130c02) (w 0x289c2b38432944f 0x1eb2120c24107ae 0x14e429d880b0746 0x278e29c89e3144f))) (q (q (w 0x1e3c51ac1a70ae5 0x26e426b84fb146f 0xc9251cc8010cd2 0x28f60f68a3b8692) (w 0x278a51fc5390add 0x28ac40549e38a66 0xf3a520c6510cda 0x27ac22947238e46)) (q (w 0x12dc2d084650b96 0x1fe452086490aea 0xf9c24587ff0f8e 0x290e09d878e8b97) (w 0x5430085cb0ff9 0x202449f85670ff6 0x200c1208a390ad2 0x16e401985ba8b97)))) (q (q (q (w 0x19b430d81c5143a 0x172c1eb857f0c92 0x90640086c30482 0x1e3a2e5c5c50b41) (w 0x17ac3624a1d821a 0x3cc25d4a398c92 0x284e509862a948b 0x28e2523c5c50c4d)) (q (w 0x22da520c6011482 0x29043fe4a498492 0x341254a418482 0xff42664a4b85b6) (w 0x293e3e488ea949b 0x133a528c5ed0d89 0x15ba529c4cd0062 0x23c3b84a55834e))) (q (q (w 0x29661a6869c94af 0x28e252dc38f06c9 0x29041208529094e 0x1a82120c24114a2) (w 0x293251cc5c309ae 0x19443554a4194a6 0x29464058649149b 0x297601980310649)) (q (w 0x15b252fc34b0d41 0x20044dc8a6189ae 0x2996523880894c7 0x200c528864314c6) (w 0x1844300880b0a72 0x2946400824107ba 0x14e45288a4d0c99 0xf74308880b0c02))))) (q (q (q (q (w 0x7f2528c8010482 0x299e1908323005e 0x14a2534c5c30c4d 0x29443fe8a6b8ace) (w 0x9041ee844b0882 0x29245254a519002 0x16e42dd803303de 0xbdc0e8867f0baa)) (q (w 0x1874324864f0bfe 0x184430a8a510afe 0x1f2412083dd0882 0x191453142419002) (w 0x293436285eb0c96 0x202c29c82410c02 0x12744dc4a4b8c22 0x200452583dd0932))) (q (q (w 0x18043134a4b8482 0x292c40485c5149b 0xf9c25b4a4b9006 0xd4453486a094a3) (w 0x26e43c7866b03a2 0x12dc26b8a6389be 0x180440087c907ce 0x1854401824108ba)) (q (w 0x1fec400847707ba 0x90452587fd08f6 0x15a4401860114ca 0x135c531893e9497) (w 0x1f2430a83e7096e 0x90422e86011002 0x292e52587fb1006 0x126424e89b914c9)))) (q (q (q (w 0x18044008a4b07ba 0xc92525c8030482 0x83c3504a63842a 0x742532c5d50b76) (w 0x127433583dd0c2a 0x18742bf8a650d3a 0x29be53485b894db 0x7bc2dd4a718992)) (q (w 0xb343254a738baa 0x27c435e4a758cd6 0x199c1ee84990936 0x106c28749f18c22) (w 0x186c13385ff14ef 0x18743624a7987ae 0xf3a53eca4b14f7 0x1944515471d8e3a))) (q (q (w 0x9044f8880b0c02 0x1212515c7c91002 0x192c06b8a7114f2 0x15fc22e86011456) (w 0x141453e8a4b0c3a 0x9044f8880b0a72 0x29ba4f8c7c91002 0x117430084b707be)) (q (w 0x904525861d0afe 0x1e3c1a781d09457 0x135c26f8a6514da 0x1fec1ee86151456) (w 0x27c43fe847b08ee 0x15fc12088010f92 0xfea4f8ca4b0c3a 0x16e4515c5bb0066)))))) (q (q (q (q (q (w 0x16e445085c094db 0x1fec49f84b69143 0x90422e8a7d0992 0x18744f888a107be) (w 0x9064008a4b0afe 0x15b2264c30106ed 0x14cc2b649f18a72 0x202c33386b91497)) (q (w 0x290426b824113e2 0x29c63e4894894df 0x14a42998a611481 0xf7453787fd0852) (w 0x652537c5691002 0x12f253cc07f01da 0x78450089eb01ea 0x1d0c3a5857d0b4e))) (q (q (w 0x136421183cf0e42 0xf9c2b6845309b6 0x1ffc3e387f914fb 0x20041ee84370bba) (w 0x14e43fd87f51006 0x2a0601c80a894ff 0x1fc3c7877111d6 0x15c422b84df033e)) (q (w 0x1eb41f387c90ada 0x14cc2a9844d088a 0x1ff44d184290a52 0x1fec40083dd14fe) (w 0x154e537862f1006 0x14cc2a78a7d0ff9 0x1fd42a9880b13aa 0x18bc3ff87c70ff2)))) (q (q (q (w 0x20041ee84370bba 0x200c1208a6f0ff6 0x280c00c85a68aa7 0x1d0c3a586fd0afa) (w 0x136c26c83cf0e42 0x1f1c3fc856d08ae 0x176237ec3e70ffe 0x280e35088eb8426)) (q (w 0x29fe1a68105064a 0x15b426b84df0f1e 0x2a0e29c87fb1002 0x10a429485330df9) (w 0x17743178a830ffa 0x1fec40083dd086e 0x154c182880314de 0x1bf632886ae8aa7))) (q (q (w 0x14cc5304a839372 0x199c4ea89b9150b 0x20042a98a879016 0x29f43fa45538482) (w 0x29fc3ff87c70ff2 0x15b426b84df0f1e 0x1fec40188010a72 0xf7421b85dd0c5e)) (q (w 0x154c5188a6f1002 0x154e4008241150e 0x133426a810d0a05 0x1c8639083ce94df) (w 0x19fa53ec5750c91 0x29fe324864f05ee 0x2a1e2e283e70b41 0x17142ba89f90c91))))) (q (q (q (q (w 0x172c40149f99006 0xf7c08384d49513 0x135c28189f91512 0x2a2e2a988091482) (w 0x24fc1f389f91511 0x27e63fd88091006 0x183a545c5531516 0x15a44fc4a8d84ba)) (q (w 0x4a2a9c5531516 0x25240ca814f011e 0x235c3d6877102a2 0x12b43e481a10352) (w 0x27e62b386c49293 0x202a4c8c991079d 0x12844ea8a8b93e2 0x90440089b909ae))) (q (q (w 0x14a2547c5530cd2 0x2a462f989b90942 0x1b12549c16b0a61 0x200454787fd1522) (w 0x2a462a986690c92 0x2a3e5488a8f1461 0x2a3c520893f13e1 0x154c336880b0946)) (q (w 0x2a5644f88029523 0x1fec54bc3e708a5 0x1ff4294841b1482 0x129c25188031522) (w 0x182c3134a918aa6 0x14a44f887fc9533 0x135c32486c50be6 0x154c25086b91016)))) (q (q (q (w 0x1fea54dc2411522 0x15d44048803150e 0x2a3c5208a878c92 0x10ca548ca9b1522) (w 0x2a6e2fc85f700ce 0x28764b183411439 0x14e454ec6b91015 0x2a3c5434a9f8a66)) (q (w 0x15d420d85f6950f 0x28c43368a8a9543 0x154c5488a87127e 0x14cc2b84553951e) (w 0x2a442b485529463 0xdac131824a8aa7 0x24fc2e18688950f 0x10ca545c80914da))) (q (q (w 0x24641eb806713f2 0x1874120857f0bee 0xe1c3574a8f8aa6 0x74411f87f71523) (w 0x194440087c90baa 0xb5c0fd4aa385ee 0xcc262801314ca 0x2a8c2dc85bb14da)) (q (w 0x1afc4058a7f0a72 0x193c0338a870c92 0x1ff421f87c91232 0x200454783dd0852) (w 0x1874120857f0bee 0x154c30e86c50aa6 0x1f260a081908aa7 0x29960c8805d0329)))))))) (q (q (q (q (q (q (q (w 0x2992543c11709a5 0xf7c22b4a8f8d86 0x2a9619883c09547 0x2a9e191802f0641) (w 0x24ca462c2111189 0x6ec2c049338192 0xb860dc82e08b03 0x19ea0fdc1b503f5)) (q (w 0x165c33e467b8b2e 0x16160dd85848cfb 0x92a16fc1b905bd 0x6dc126424b836e) (w 0x9460db8250849b 0x7fa127c1b7049d 0x6e417141ff836a 0x19e62cb867885c7))) (q (q (w 0xb6a16ec1b905b9 0x165c46042db8372 0x19fe2cb867e9183 0x176230cc5950c31) (w 0x164c2ed45d98b26 0x186e2ca861a8bb7 0x266a465c1b91195 0x6dc364499b8aca)) (q (w 0x25360dd894c8d93 0x8ca4e3c4a7138d 0x163c3314233835e 0xfbe1e283ee8cc7) (w 0x8d2213c3c7084d 0x162c2e84235835e 0x19962c786648ba3 0xb1a330c58f0cc1)))) (q (q (q (w 0x6c416242c78362 0x78e0d681e2858b 0x11aa237c3c908dd 0xf24236446b8792) (w 0x8c60d7823088db 0x15ea0f2c1ad03c9 0x6cc2bc457b8366 0x15f60d9857c8af3)) (q (w 0x28f24ddc0951375 0x6c445c4a3d8212 0x1bbe3f686ee9173 0x24f2503c1b7140d) (w 0x6bc113493d8376 0x27ae1e389ea844f 0x2912500c3c91401 0x1b4c0024a4589be))) (q (q (w 0x1b5636a80048da7 0x12365c6cb0009 0x1b3c00246cd8d9a 0x1b3e37681bc800b) (w 0x6f2376c6f10379 0x1bd40de46f18de6 0x1bce38d83ce837b 0x1d121e7c71f079d)) (q (w 0x1d9439246f58eca 0x1b6e3b286da8e37 0x1be236ec7650db9 0x1d9438046f98eca) (w 0x1c0e3b387028e03 0x1bca365c7670d95 0x1d8c3a346f38ece 0x1b363b186cc8e3f))))) (q (q (q (q (w 0x1c72376c7630dd9 0x1d6c3a4471d8ec6 0x163ad80048e4b 0xf3a378c75b0de1) (w 0x1d0c36c43cf8eb6 0x1b8e3a186e28db3 0x1cc2394c7430e51 0x1d0c39c47318e86)) (q (w 0x1b4e3a186d28e73 0x1b92390c7430e41 0x1c5c37546e58e2e 0x1bfe38b86fe8dd7) (w 0x1b52389c7170e25 0x6d400946d58e2e 0x70e0e18012836b 0x4a0ddc1bb0025))) (q (q (w 0x6dc00941ab8356 0x6e60dc8012836f 0x4a0e0c1c10025 0x1f8c00947178fba) (w 0x1d163f580128e87 0x4a3a3c7ab0025 0x1f9c00947498fde 0x4e3b780128eb7)) (q (w 0x742005c00b03a1 0x440e8400f801e 0x7461e5857a8023 0x15f22bcc3cb0af1) (w 0x16240e8457b8796 0x15e62c4857883a3 0x16122bdc5890af5 0x16444a6457d8b22)))) (q (q (q (w 0x1d8e2cb89c68b0b 0x24f23b2c61f1375 0x108454b476780c6 0x1eae0a28a5a8edf) (w 0x1a2a3eec3191195 0x1f8e31486ad0766 0x6e23f3c0d70c95 0x12123f5c00f0016)) (q (w 0x14523f3c6490fce 0x5143d647ef8842 0x2536210850e927b 0x27024ddc0290239) (w 0x93a4e3c00901a2 0x296e1be837704c6 0x1c32554c00d01aa 0x126c4ee470d8da6))) (q (q (w 0x192c24e864e93bb 0x13342d986c49557 0x2abe0a38230955b 0x1b1a558c9ff1009) (w 0x1c843ea8707155e 0xfa41f082590876 0x17a42878515009a 0x1ffc22a84530bc6)) (q (w 0x2abe21087c70ff2 0x1af4559c2710c31 0x2ade0a98376956b 0x228255cc3950dad) (w 0x43c0dd4abb87be 0x117453e4abd822a 0x2afe2ba85e294fb 0xc92560c0d10909)))))) (q (q (q (q (q (w 0x17c1274ac383f2 0x44005892e958b 0x11743264ac7801e 0x2b2e004816c9593) (w 0xc8a566c4211009 0x24ba567c2d7021e 0x11fc26a4ad187ee 0x2b561fb84d495a7)) (q (w 0x4440db4ad7822e 0x2041f5845695b3 0x2b6e50e83bc8103 0x1aba56eca7b1009) (w 0xd045214adf8c6a 0x200a50ec329143a 0x3cc25c4a439142 0x2b8e52686b895c3))) (q (q (w 0x1452572c02b0369 0x7f2573c4550096 0xf844f54ae98056 0x18e2576c3e915d7) (w 0x1c843a74aef8ca2 0x1d5e390875695e3 0x14b2579c08f0329 0x3344974af582ce)) (q (w 0x19457bc4cf14a6 0x11c457cc5290a56 0xf7c1f38a4295f7 0x182c4734a439002) (w 0x3b40c84afd8c1a 0x189a580c14115ff 0x2ad435c4b038c06 0x14a2582c673156b)))) (q (q (q (w 0x12f4229845d0836 0x19443298a9c960f 0x271e06b89c6953b 0x1352584c3010cf5) (w 0xc2431e4b0b805a 0x1ae458486be961b 0x1af41208ab29613 0xf743368533153e)) (q (w 0x201c2b68ab39002 0xfa40268a00961f 0x2abc2f4845308aa 0x2abe3e387ff0842) (w 0x20142bf861d1515 0x1c843a581d1155e 0x1a242b685cd0a6a 0x20243fc87ff0ff6))) (q (q (w 0xfba545c599100e 0x173400d86f30e4e 0x2c46344845308aa 0x10dc3fc87ff0a6a) (w 0x12b44048a950b32 0x2c3c2b687fd0842 0x10b45684b138ffa 0x187423f85f71142)) (q (w 0x201412085530afe 0x200454a8a8b1626 0x2c3c21b88071012 0x1fc22a4a8b8ffa) (w 0x223c2108ad1815a 0x111c31588050536 0x2a7c300844f0c22 0x15a42664b138ada))))) (q (q (q (q (w 0x19445894b1588ba 0x2a2e3fe8b0f1516 0x289c1d3824b0bf1 0x2a7c35f87ad0c82) (w 0x2afa587c5330a76 0x20045634abf8c02 0x2c5e0d0856e958f 0x17da236c99108d9)) (q (w 0x2a7c5878641085a 0x2a2e545880a9323 0x289e2998a270d7d 0x200c2bf861d1485) (w 0x154c22e84b707ce 0xad419189629487 0x2a74346863d0652 0x2c3e3fd84b901da))) (q (q (w 0x14458cc0b70da9 0x2c6e21085e70a2a 0x2e44f58ae70da9 0x180458d85790c7e) (w 0x1c84391874b161e 0xfa429985370a6a 0x12e42b683e707c2 0x1f1c3fc87ff096e)) (q (w 0x2024573c7fb08c6 0x2c6e00d83ee961f 0xd9a58ec45508a6 0x6f43fb837f04aa) (w 0x194432b89e30d7a 0x278e29987c70ffe 0x15e44f185070c71 0x1d2c58e84210a16)))) (q (q (q (w 0x173437987210e4e 0x189c31585c50b9e 0x14d429b87f90ffe 0x12ac50e868c93c7) (w 0x180454f8b09153a 0x12b4404862f13c6 0x15a43624b1f8a66 0x15b458f8b0e9643)) (q (w 0x2a2e3fe8a8b1016 0x12ac1bf8a1d0779 0x202454f8b090d7e 0x18044f14a1d8a66) (w 0x15ac404862f143a 0x287640484dd127e 0x1cae00d86d50e55 0x115458e846900a2))) (q (q (w 0x25342f3851308a6 0x12c3954b0f8842 0x114c22a8b1d08d2 0x133a395c50f0a26) (w 0x117458fc569020e 0x1d2c2bc86391647 0x2c3c395841d0e42 0x1ffc31386830b8a)) (q (w 0x137427487c70ff2 0x2c3e276878f09ca 0x2c962ab855907b9 0x115c0a0807f031d) (w 0x134c22e83df0a22 0x2c9e2b48107163e 0x2532594c4ed0f1e 0x2cb64028b2b9646))))))) (q (q (q (q (q (q (w 0x2ca2597c9490ae1 0x202449f87fd143a 0x1e3c1208b2c9653 0x29dc2fb4b2d89da) (w 0x154c2bf861d08ba 0x1e3c59387fc94ef 0x2cc6404893f09da 0x114c599c59b0c4d)) (q (w 0x108459ac5e3163a 0x13a43008241100a 0x2b6c2694b3789ba 0x1b0c30e8a8907be) (w 0x17742a9857b1322 0x1afc1bf88071566 0xcec0de49918a66 0x108459a8607077a))) (q (q (w 0x2b1c1008991100a 0x1afc337837f074e 0x13743e38b37153e 0x1eb42b58533100e) (w 0x1d2c37987270a76 0x1fe43ff85370e42 0x2ca459884e909ca 0x1ff44048a8b127e)) (q (w 0x12b457349919016 0x278e40484d713c6 0x180454f84a31611 0x278e299862f13c6) (w 0x2c4c52386511621 0x108440587f90ffe 0x20243008241100a 0x2462523c807095a)))) (q (q (q (w 0x142c40283670446 0x1fe43ff8b110842 0x2a2e2cc85350a6e 0x2a5251dc1ef1475) (w 0x1fdc328837f1516 0x291c5138a9f0d7e 0x2acc1eb84ff095a 0x14dc29a89e3100e)) (q (w 0x202c4048a610a66 0x12844e949e389ae 0x1ff44f1899093a7 0x278e4fb85149323) (w 0x115422987271635 0x1e3a4fbc4e90de6 0x69c1de4a47834e 0x201c32986aa9517))) (q (q (w 0x1a2a54fc6010482 0x2ace2e7862d040e 0x18ec34585c50af1 0x2acc0de82e705d6) (w 0x183430587210e96 0x13a427286ab0d5e 0xc4256dc6530ada 0x6f405b80bd065a)) (q (w 0xfac10181e313d6 0x18b454485a30c1a 0x1d2c2e2857b0c4e 0x1bcc39088030df6) (w 0x139420e8a770a22 0x2a7c2b689e909d2 0x2b6c403855308ba 0x1ffc3fc87c70a72))))) (q (q (q (q (w 0x1aaa54fc809100a 0x194c56d8ae78c06 0x25243c74adb8a72 0x118c28389f69293) (w 0x195c19d86390d1a 0x1c843a581bd0af2 0x17142e785cd054a 0x14d429b86270c56)) (q (w 0x2b6c28289909623 0x1ffc3fc87c71012 0x2c3e26b8b0e9627 0x18e458dc45d0999) (w 0x1a0c401857907e2 0x223412e862d0b8a 0x1c7439087550e96 0x135c1ff87f90ffe))) (q (q (w 0x2c6e1ef8b1a8eab 0x1d5420e84530a1e 0x24fc2b484e509ae 0x1f1c56d8b2b1012) (w 0x135c58987ff0ff2 0x24fc58784ed0f1e 0x202a3aac8090ada 0x1fe43e38adb143a)) (q (w 0x135c3aa88090ffe 0x2c243008b10943b 0x14cc58983d30c5e 0x202456d880b0eaa) (w 0x2b6e3ff87f90f8e 0x195c587c2030379 0x15dc44f85a30c5a 0x2cd458e86070b8a)))) (q (q (q (w 0x14540258b189623 0x6c58884630972 0x2b6c210845308aa 0x1c843918727143a) (w 0x1d5429b85350de6 0x1fe43ff8b1307fe 0x12223aac8090f8e 0x287626984cd01a2)) (q (w 0x16e24a4c1a71291 0x2b6e2bf861d07e2 0x189c2e185c51006 0x2cb4588cb2b100a) (w 0x13b43c784d70c02 0x2c6608384d29627 0x15fc54483df0ad2 0x2ca659588050aea))) (q (q (w 0x2ca454d86c3165d 0x2cac402899107a2 0x13b43c784d70a0a 0x1d54403893f1626) (w 0xcb43454b139012 0x80c0f181bd0cbe 0x17141f585a30c5a 0x1f1c3ff88031512)) (q (w 0x15fc30e8a9a865b 0x1bec3a5857b065a 0x183430586f30e42 0x2a7c1e88b110c02) (w 0x1fe43ff8b2b100a 0x139427484d70a0a 0x1e3c3aa8807127e 0xcb6589880909da)))))) (q (q (q (q (q (w 0x22ba37dc3d11535 0x187444d48af87ee 0x15fc37d8a769137 0x15b237dc5050c3a) (w 0x1b0c4a4432d865a 0x29de2bf8a7e9293 0xfa425d801708b1 0x2c4644d8804953f)) (q (w 0x200c4fb83f10842 0x2cdc31385c30b8a 0x13a4379872709ba 0x14d429b87f90ffe) (w 0x15fc2fb4b138c02 0xefa595c61d1653 0x51c1624b2d8536 0x6f412a836706c6))) (q (q (w 0xef41df833b0666 0xe943fb8ac70402 0x1afc513837f074e 0x1eb429987c71626) (w 0x15ac29c880b0a76 0x1c843aa8807127e 0x202427483cf0e16 0x14d429b87f90ffe)) (q (w 0x2b6c12042c5865a 0x1c9c58e8421100a 0x189c2e185cd0de6 0x12b43fc87ff0c02) (w 0x2aec229470b9006 0x17dc54d841b07a2 0x2c74566861d0afe 0x202440088030e16)))) (q (q (q (w 0x1bcc39384ad0a0a 0x198a385c7f90ffe 0x227c55dc68f05da 0xf3c3ae870b0b8a) (w 0x1fe43ff899107fe 0x14d429b85051012 0x1d54403832d0a72 0x11cc324470b858a)) (q (w 0x2aec34449918cda 0x2b3628384529577 0x2abc5884adb896e 0x1d2c403880303a2) (w 0xf9c3fc87ff0e42 0xf3c3ae8abb0b86 0x1ffc56d83df07c2 0x14d429c85370ff2))) (q (q (w 0xcb4404870b0ff6 0x134a162c2c50eaa 0x19bc325432d821a 0x1d5621c84528e17) (w 0x114c02780170da9 0x2ec2374aaf88ae 0x2aba588c4b70976 0xf8425b84bb08ce)) (q (w 0x153439f87410e3a 0x159c0aa818e8e83 0x11bc557873a9627 0x11be25b84bb0176) (w 0x1fc5894b3187c2 0xffc1e74b1381da 0x2c4422e87370aa6 0x201c3fc87ff096e))))) (q (q (q (q (w 0xf7423b85528e6f 0x5542954b119002 0x2cde068892e966b 0x1834315825b0d59) (w 0x15e431d82e5037a 0x1a242e687210e96 0x2ace32989e71566 0x2ce631386a70d11)) (q (w 0x201c39b83df1135 0x1fe43ff85dd1566 0x279a59dc8030f8e 0x230c1184b3d8772) (w 0x17942128255037a 0x18ac59e81d11562 0x1ffc59d88050c06 0x1c142e2874b0f8e))) (q (q (w 0x173c2e6871d0e42 0x15142a08b390b86 0x230e2b987f90ffe 0x10ec558c3b90c55) (w 0x1ffc0d087411673 0x1d0259dc7c70ff2 0x1f1c3fc87ff0342 0x2cfe1d28ac68e83)) (q (w 0x194454e86bd0c26 0xc443fa85bf03de 0xf7c58984b90c6a 0x10e43aa87ad08aa) (w 0x1d0430e85330a8e 0x2cec346868f0b86 0x18d640585730ffa 0x484194813d0f1d)))) (q (q (q (w 0x105425c868f01da 0x16e422e85c30832 0x15fc1ef8a4313f6 0x187431a880708de) (w 0x230c2b987c70ff2 0xb1440487fb127e 0x2c4c31884b88243 0x10e43d684550bc6)) (q (w 0x1a343a085470876 0x18d62b987fd1676 0x153638e873f0a99 0x1ffc39fc1a11672) (w 0x6842a647418ff2 0x19224fdc7f90ffe 0x15d425c8a4388ba 0x1eb422a85e31626))) (q (q (w 0x27ec2a3843b0872 0x2cc43a0868d0ca2 0x4844028635100e 0x15cc3e387f91006) (w 0x20243fd893f1186 0x11ba090c2c50ffa 0x227c54484b70c62 0x1fe4090859907ce)) (q (w 0x1fec16288090f8e 0x159c2964121927e 0xc944b181f9149e 0x115420d832912c6) (w 0x2a5434680ed1626 0x123c24b87ad0972 0x1fec49f81210a86 0x14cc16287fd1012))))))))) (q (q (q (q (q (q (q (q (w 0x18e4060846a8243 0x227457b448f8c76 0x14a4295842f0852 0x1b12318c5651002) (w 0x56c49746358aca 0x1594294852d08fa 0x114c02784268e83 0x11ec59a48c388ae)) (q (w 0x15243d685650a66 0x180c59e862a92c7 0x194c2b9889f1566 0x15142a08963100e) (w 0x20243e387f90ffe 0x27ee09082c50ffa 0x1a3434485cd0e7d 0x1cfe2b987f90ffe))) (q (q (w 0x6f42e287291639 0x6842a68439054a 0x189c31585cf0b9a 0x1cfc32b8a9d0c02) (w 0x14cc3e387f90ffe 0x1804558473f8ae6 0x1cfc24589531612 0x14cc404862f0ae6)) (q (w 0x27ec4058121095a 0x29c426a448b858a 0x106c032845307be 0x201c23d85290a56) (w 0x4842b285330916 0x2b52245c2c50ffa 0xfc44ed473f8236 0x10a421783dd125e)))) (q (q (q (w 0x1d024a9c5651002 0x200c4fb841b115e 0x159425687f90ffe 0x135c276878f09ca) (w 0x11f449748af8a66 0x1594400863113b6 0x1d024fdc42f0852 0xf7c26989fb0216)) (q (w 0x22bc2bb88051186 0x1ffc38e872f0aca 0x1e3c27484e50ff2 0x1ff429984d709da) (w 0x123c2a487ad0a8a 0x151432987d50e6a 0x13a425687f90ffe 0x41f7410b89ca))) (q (q (w 0x1c9c39784271186 0x13a4379871d13ee 0x276c3a0400189ca 0x151c3aa87ad07be) (w 0x11f44a98001086e 0x1ffc40085dd0c62 0x13b43c784ad0ff2 0x159426b880315f6)) (q (w 0x293a000c5330ffa 0x14b408384d307ee 0x1fe43ff89f70836 0x135c2b284ad0a66) (w 0x200c276878f09ca 0x6f415d823087df 0x13412a863d0e06 0x1a0c2e787270e52))))) (q (q (q (q (w 0x115458e85e708ba 0x10e44f786270c56 0x20141f784370876 0x12b43e387ff0002) (w 0x202424584e90aca 0xb143fe85330242 0x18b421d8a8c8003 0x109e2e283ef8c4e)) (q (w 0x20243fc87ff0bba 0x10ec21c85e28c63 0x18b43038b0e8e07 0x195c34185a30c4e) (w 0x1c843ea8735091e 0x18c440285770e06 0x1fe43ff810b0002 0xb1409084ad0f8e))) (q (q (w 0x202424584e509d2 0x159423d8af88003 0x42c00088068217 0x14cc090848b09ae) (w 0x15b4000c2c50ffa 0x122e36b87508243 0x1aba318c4291621 0x158a393c68d076a)) (q (w 0x13320adc99b02b6 0xf4c0ad456387e2 0x11ec2a9842f07a2 0x24fc2b28b2e82b7) (w 0x13b43c782c50ffa 0x600088090242 0x24ba090c65315cd 0xf4430d42c58052)))) (q (q (q (w 0x2ca42ff824104ce 0x16ea394c61d0afe 0x93a3a0c5c10816 0xdda3a8c37d0742) (w 0x2a6a35ac64d0d6a 0x22be2bf8b29087e 0xb7a49fc3f709a5 0xdf41bc895385e6)) (q (w 0x27de0ac83789337 0x35424349fb8492 0x34c1914a898a5a 0xaa419f88be952b) (w 0x2ac61c383be953b 0x2aa2559c6850d5d 0x180c4024aa981ae 0x2be644d880295ab))) (q (q (w 0x2bf419f82a90775 0x1ac4357865f0cba 0x17dc11f861a95f7 0x8fc1bc4b098bfe) (w 0x2c4e2ba8638961f 0x14b2594c45d0c79 0xb541904b2f886a 0x4fc06280ea966b)) (q (w 0x25d41de4b39827a 0x1b5c3b04b3b8d1a 0x2d0610485d0967b 0x1fc0c78103166d) (w 0x14b420d842f08aa 0x1eb43c781550a56 0x2cde2b381a1034e 0xf9c5838a7908ad)))))) (q (q (q (q (q (w 0x29e62b38a7b1006 0x293a583c56714f5 0x1fc0c981950206 0x2c1c40183e708ae) (w 0x14cc2b684df0f1e 0x8ca53cc56714f2 0x24fa376c6ed0e0a 0xfcc5434705822e)) (q (w 0x282e2178a0b125e 0x14ac296847d0852 0x152426b87ad02aa 0x159c40085710ae6) (w 0x10bc5384a879016 0x2d0e2b3852d0322 0x1eb40ca819f14ad 0x2d0c5278155022e))) (q (q (w 0x28c452bc567150e 0x1dc2543ca790ff6 0x29c43c7808b034a 0x1fec0c888d70326) (w 0x147c5298a4e91af 0x2a1c2b684d711ae 0x29e43fd8a570a66 0x1cb43ea4a578ace)) (q (w 0xf9c21c872d9186 0x29e62498a9709b6 0x14b44ec847d1415 0x27662b388010a56) (w 0x194436682c30c79 0x230c4dc804f0e5e 0xf7c1f9845308ae 0x151c3fb84d308ba)))) (q (q (q (w 0x1eb40b3811714a6 0x27645278155002a 0x15cc26b8a790ff6 0x200458388030ae2) (w 0x201c3e387f90ffe 0x42ee87fd0ace 0x15c24ecc7fd166e 0x15543d68a0b8342)) (q (w 0x295c4ec8a878a66 0x2bc42e849d98ffa 0x10142a0854514af 0x18ac2b885730412) (w 0x5540c84af18c4e 0x180c5784b078ace 0x1a043fc87ff0b32 0x2bc640588050002))) (q (q (w 0x106c31c86a70bc5 0x554295852d08ba 0x15c42b385490f5a 0x1ff457888030aee) (w 0x15c2353c80b100a 0x1a9c4034af18a92 0x18416246a793b2 0x14ac296819301a2)) (q (w 0x28a42b38155160e 0x2cde03f8192858b 0x1a9e3fe82c50d4d 0x25c25a1c03303f5) (w 0x14ac296845d0836 0x16ec5a185b892e3 0x106c59b84549687 0x2cde3fe85670a5a))))) (q (q (q (q (w 0xc9c19282f105c1 0x2d1e08a81f9168b 0x18ac104840511cd 0xe2435f86010c4e) (w 0xafc1b2837f071a 0x1eb42a38b470fea 0x293c0b081550fee 0x124c59b814102ce)) (q (w 0x1fe43ff85710ae6 0xe263fe88070f8e 0x169c26983e70ff5 0x45419381d30066) (w 0xe3615a82bf0fea 0xe341b289750c75 0x59c52784d70fee 0x15dc4b885730282))) (q (q (w 0x159c40383891006 0x1a9c16287fd100a 0x284a162c9d90ffa 0x202c29988050c06) (w 0xe361f38a328713 0x1a72353c8d70326 0x25c619488d789ae 0xf02509c3bd0ade)) (q (w 0x2a1c1c44a338652 0xb163fe89d9058a 0x65c269807f1545 0x13d427883dc8713) (w 0x150426c856c93b3 0x16e42048a6c949f 0x13f427d83dc950f 0x12842228894966f)))) (q (q (q (w 0x2a265448528912b 0x2b1a5a4c2f9158d 0x1a64350867506a2 0x136c3c783ef0b86) (w 0x15c42b9849309be 0x2d2e35287f90ffe 0x295a5a6c3870779 0x1a445714b4f8412)) (q (w 0xd1c34d4ae38b86 0x10a45074b518cea 0x184c1d086be941f 0x19d41ce86bc96a7) (w 0xde406982de96ab 0x160a5acc37516af 0x106c5444b5b8c3a 0x1b3c380823096bb))) (q (q (w 0xf9c57f84bc8463 0x14440a08a7b1006 0x201c162853908c6 0x28b43c74aff9016) (w 0x144422e8b1f15ee 0x200c2b886a70282 0x202c162853914f6 0x114a516caff0ff6)) (q (w 0x2bfe2668af787be 0xc9a286c45d0a1a 0x2abc25e4b5f85a6 0x18fc05e89eb07d2) (w 0x118c3e385990af2 0x1074390874b0e46 0x16925b0c7f90ffe 0x194400e86990b86))))))) (q (q (q (q (q (q (w 0x180405b86ab13d6 0x160c1f385f7097a 0x106c2888b611006 0x15b426d84d913d2) (w 0x43e387ff08c6 0x202c29c85dd100e 0x2d8e51686c3058a 0x13425b2c3470d39)) (q (w 0x15a43fd4b6788ba 0x1afa516ca2d16c6 0x2bba5b1c613074e 0x170c3a586990af2) (w 0x2b6c1f083ef0e42 0x1eb45b18b4b0ad6 0x14cc29b85350a76 0x1a942ee87f90ffe))) (q (q (w 0x2d825a5c4630b32 0x144428784db09b2 0x42318b4b0ada 0x28b42ee8807058a) (w 0x1af44f08b3e9697 0x2d862b48a7a967f 0x2b1a5a5cb4b0ff6 0x170c3508b510696)) (q (w 0x2da630086130c4e 0x2cfa5b5c5d514bd 0x2abc05c863d0ca2 0x12dc25e84db0e46) (w 0x1fe43ff846307ce 0x14d429b85330f8e 0x18ea5b6c53b0f5a 0xef40de82e712d2)))) (q (q (q (w 0xd443c781a7054a 0x1c842e186a10652 0x285431586270fea 0x1fe43ff860116d2) (w 0xd9a4b4c2010f8e 0x108c28587010466 0xf8c44684530ea6 0x1a842e183ef0c4e)) (q (w 0xef41df8329054a 0x14d429b87f90ffe 0x1d4e020813c87df 0x1e3c3b8810706a2) (w 0xdfc1f781a70352 0x25a451386bf0fee 0x2cfc3288675158e 0x1eb45b18b6d0ff6))) (q (q (w 0x14cc29b85350a76 0x28b400086a50bba 0x2d2c4018807058a 0x1074557872287df) (w 0x12f426d84d9016e 0xf9c2b685110a1e 0x1f1c3fc87ff08c6 0x291a3b8c807058a)) (q (w 0x2cfe563896986a2 0x170c34c86a10cea 0x2da630086130c4e 0x223427384eb0ead) (w 0xf7412e878f086e 0x175c3168627164e 0x1fe43ff88010b86 0xb142b680010d4a))))) (q (q (q (q (w 0x1d5c4b486a08eaf 0x19d43398571158e 0x1b0c50e47578002 0x17641e8840b1536) (w 0x252454d49698b06 0x282c3d68b630ab2 0x15c45b485dd0eae 0x1dc43fd85050b06)) (q (w 0x2d2c40182c507de 0x25a23abc001145a 0x1a644f089b907a6 0x1fec2b88b690eae) (w 0x2d2c40183ef0ee2 0x14140008801145a 0x106c2fe43ef858a 0x1dc658188048eaf))) (q (q (w 0x194457348018b86 0x20144a4c0010d32 0x202c40082c50a72 0xe9c563496987de) (w 0x1eb435f8a2d874a 0x1caa593c5330a76 0x25342b684630802 0x114c3138601164e)) (q (w 0x1f1c3fc85990baa 0x170c4b484210002 0x201c16283ef100a 0x8bc23486d48e57) (w 0x289c39187f713c6 0x1fe43ff85370a6a 0x178c30085e90f8e 0x11a458a894c88d3)))) (q (q (q (w 0xf9c1f583e30ff6 0x200c2bb85a107be 0x201421088070e56 0x170c4b482c507de) (w 0x143c2b4850c88d3 0x100c5a7450d8a26 0x1804229862b0c4e 0x166434087f90ffe)) (q (w 0x2c9c10785bc8e57 0x1a84395845307be 0x1e3a395c5350a6e 0x1fd41a689e39516) (w 0xca431d835b057e 0x1fdc34c86a10ca2 0x178c2f48601144e 0x201c39588030aee))) (q (q (w 0xfbc40284210afa 0x11a40008969058a 0x118c28687fa88d3 0x20142108807129a) (w 0xfbe23482c507de 0x11a6162853914c2 0x13e43c784d71469 0x14ec5b187ac8a1b)) (q (w 0x28b4360472b8a66 0x14cc29d86010f5a 0x1a442ea856d0c4e 0xfbc26b82c50b86) (w 0x25a600084691016 0x14361f7850d0001 0x118c25c8b010a29 0xb141f784d70ff6)))))) (q (q (q (q (q (w 0x13e451b4a27900e 0xfbc26b8a27146f 0x108456e4a278002 0x275a513c2c5144e) (w 0x7bc2df83250062 0x15b43958ac70696 0xfbc26b82c50ad2 0x25a45a88a270d86)) (q (w 0x11a600084691016 0x11a42be850d150d 0x289c361896907de 0x14360a0818c88d3) (w 0x145403f872b81da 0x27aa4b4c4550972 0xfa41f08add81ea 0x14d44b48adb0972))) (q (q (w 0x15a43fd84630ada 0x201c16287c70ffe 0x1fd451383ef09ae 0x118c528446988d2) (w 0x25a451b87fa92d3 0xb1426b84691006 0xb161f78001100e 0x102454384c10aa5)) (q (w 0xfbe44d857f0c3a 0x11a62a9840b09a1 0x13062a9840b0999 0xdd2268c66b16c9) (w 0x1fdc513c2d5047e 0x2b1c357837f070e 0x15942604a378696 0x18c439444c188f6)))) (q (q (q (w 0x153c4ea46318ba6 0x2a1e13886bc8e53 0x28a2580c6010d75 0x11042944a29945a) (w 0x15444ea4a2d8896 0x2b0e0848ac28aa3 0x11ec2b28a2d13b1 0x2c9e2e18b02962b)) (q (w 0xdda400c8011015 0x135c4f84b4b85aa 0x1e3c4b18a5496cb 0x1ff426b800109f2) (w 0x200a4b1c2c516ca 0x11742148b2b14a2 0x1ff42a982411622 0x135c2e184150ee2))) (q (q (w 0x258c3fd82c516ca 0x15b42a0846e8483 0x1f1c3fc846f87ce 0x200c5b284d70c5e) (w 0x1fec162824107de 0xb44326424192c6 0x2cc45a743ef8cd6 0x15b4527862b0a8a)) (q (w 0x2c463018b0308de 0x258c3fd8241100a 0x1fe43ff880b16ca 0xb1431786810f8e) (w 0x1542120c4d70002 0x278a2a8c9d9162a 0xca417c8ac706a2 0xdfc1388ae30d36))))) (q (q (q (q (w 0x298429989d50d7a 0x416282410cce 0x201430086fa8483 0xb142e18b030c4e) (w 0x100422949638a72 0x283424680bf08da 0x2014210894d0c12 0x194435586010df6)) (q (w 0x18bc3fc87ff0d32 0x14e41208001058a 0x1fd24f1c96313e2 0xad407683190622) (w 0xca4120864d08d2 0xd3c5234469858a 0x60c49e49f1958e 0x250411f82650fee))) (q (q (w 0x1a9a3fbc1410bf6 0x27c43fb86a78d86 0x144428781410836 0x156c300846908ba) (w 0xf4c5348571100a 0x14142ec8b0307a2 0x278c40187fb0a72 0x278434e85c31016)) (q (w 0x15c2234c0010482 0x1abc316893d876e 0x14e423489f18ca2 0x17da234c80b0b86) (w 0x143c0a0841b0d4e 0x180422e86410a22 0x1aac30188050ae2 0x1a9e16285390ca2)))) (q (q (q (w 0x11b406080bb0621 0x29c4267446d891a 0x2cfc3fb806f0d86 0x143c0a0841b0306) (w 0xffc2ad846d0a22 0x1fd4353855307a2 0x15c43d68805146e 0x15b450586030c16)) (q (w 0x141431787f90ffe 0x1a84194866b0cd2 0x1abc1bf86ab0c02 0x90423486990ca2) (w 0x14e400087fb058a 0x11a640589e31006 0x136c26c841d0e41 0x1d2c22e84b70a1e))) (q (q (w 0x18bc2ee857b0c92 0x1dbc40289f10aea 0x258c40183e70b42 0xb143fc87ff0b86) (w 0x1a64000446d8a72 0x172457e448d8482 0x1d2c2bd85a10726 0x182c52784db0e42)) (q (w 0x1f1c3fc87ff0ada 0xf9c2ee86af0c5e 0x180416286fb1006 0x11b424686510d56) (w 0x19443558ad50a72 0x11a42368539091a 0x130440044699016 0x56c088892e88db)))))))) (q (q (q (q (q (q (q (w 0x15942678a530216 0x90423487fd08f6 0x19443558ad5058a 0x904000846d0d32) (w 0xb1423487fd1016 0xf9c318880282b7 0x136c38e872f1186 0x17742b68a99149e)) (q (w 0x202c00087f90ffe 0x1fec16284690ffa 0x170c3b885c302b6 0xf9c57c446d9016) (w 0x182c396448d87be 0x136c34c86510d56 0x1fe43ff856d149e 0x11a440582410002))) (q (q (w 0x1fec236848d0bba 0x25220adc2c502b6 0x2014236880b0482 0x29e4237415b82b6) (w 0x2c0c40286311006 0x18bc3e387f90ffe 0x14cc08587fb1016 0x11a43fe800102b6)) (q (w 0x11b62e18241058a 0x1cdc39784db0e39 0x1ffc2ee848d1186 0x1b5a237c62f0ff2) (w 0x1944356825b0726 0x18ac39182090d32 0x2c0c3018b11080a 0x1fe43ff846f100a)))) (q (q (q (w 0x150431786810f8e 0x42c3fd880b0a8a 0x1ff4000815b0a66 0x11b412082c508d2) (w 0x56e03980a68217 0x15c43138a291601 0x1aec1d1855c84b7 0x96a234c66713aa)) (q (w 0x199c34c85c313c2 0x408582c50482 0x1af41388b4884b7 0x1a7412d853313aa) (w 0x904085866713c2 0x1b4a000c001058a 0x8642ec410b816e 0x96e133824a8483))) (q (q (w 0x26e2162c395129d 0x1992236c3d30ce6 0x11be31c863f05d2 0x11ba246c67307b9) (w 0x1cc0be44c18af2 0x1a9e26f8ae08c63 0x1a7a37dcb0507b9 0x1a8a38ec6510652)) (q (w 0x85c02246a38ca2 0x1cde32986ae8e5f 0x1b5a3b8c3d30ab9 0x22e23d6c2a50552) (w 0x1d7c33047c785ca 0x10fc4cf47f78e42 0x1ffe59e86608ff3 0x200617784950fed))))) (q (q (q (q (w 0x200e23f8113099d 0x200635888010d55 0x1b1a402c47f099d 0xf5c27f480b817a) (w 0xbcc16d44ff87a2 0x252616c837c925f 0x1d7a4b1c5d30d31 0x11e429549e38e42)) (q (w 0x202e025880a88f3 0x1a824f8c6510c79 0x7ea514c5d506a2 0x7442f44a37841a) (w 0x29c61eb8618948f 0x2c6253cc4630971 0x53c0c74ac7913a 0x2b8623184b695ab))) (q (q (w 0x642571c8b706ed 0x1c241634af9821e 0x2c0633a869c8e13 0x1aea582c66f0d79) (w 0xbf435d4b1184da 0x2cc6251867c962b 0x2a5a59fc5c90dad 0xc0434d4b498836)) (q (w 0xc9408782e0969f 0x4140ca4b658642 0x2db611185e496d3 0x197632f865d15f9) (w 0x17da5b7c9b30c59 0x5142884b719692 0x2dd62e1862c96e7 0x6d25bbc57f1141)))) (q (q (q (w 0x65a5bcc02f01a2 0x1c0411a4b7b822e 0xe8c3d74b7d8d9e 0x2dfe29c853b1042) (w 0x1f325c0c24306f1 0xd0440f4b83829e 0x2e1e122837c970b 0xa525c4c57f0bfd)) (q (w 0x10842894b8b8446 0x2e0e0a88b82971b 0xef25c7c24906f9 0xe4c1de4b918682) (w 0xa7c3674b938676 0xce41de4b95853a 0xa7c0de43398702 0xbcc1be4b97853a))) (q (q (w 0x1f325cdc3791733 0x2e7640b8011001e 0x28da5cfc15d06f1 0x144251bc02b0512) (w 0x2c5ce4ba18a76 0x128c24c8648973b 0x2e9604882969747 0x2e8a5d3c24506f1)) (q (w 0x3f40cb4ba98afe 0x12642424bab82c2 0xa5c3648298975b 0x14b406a8528975f) (w 0x2ece0f585ba9763 0x2b025dac1530325 0x57c3e64ac18932 0x11042194bb782c6)))))) (q (q (q (q (q (w 0x2aea5dcc5ff0bf2 0x205c5ce49e393c6 0x2e7616c83769577 0x2eee0c180c70309) (w 0x192a5dec21303fd 0x134a5dfc2d10cd6 0x27fa5e0c195005a 0x7ac1494bc394fa)) (q (w 0xde40698374978b 0x2f260e98298978f 0x18aa5e5c2bf0c75 0x2f3e2fd8bcd8c02) (w 0x2f462668b7909a5 0x2f4e06780290371 0x6e25eac31d06f9 0xbdc16d4bd7819e))) (q (q (w 0x2eba5ecc64f0c92 0x246a5edc29900c6 0x10241fe491b8222 0x2f7e26a84cf17bb) (w 0x193a5f0c29b0521 0xbdc3274be388f6 0x253a5f2c47b0c92 0xb6c3274be784ae)) (q (w 0x266a5f2c47b17ca 0xaac5584be98486 0x2fb60fa832497d7 0x2fbe0db81b50531) (w 0x2fc608b81110fb1 0x9f25f9c1a70f31 0x45c0ca4bf58456 0x2fe606e813a97ef)))) (q (q (q (w 0x17da5fdc5750bd1 0x64212dc5ff04b6 0x10542df4bfd8222 0x1e5c088878c97ff) (w 0x83c17083229803 0x300e5a281fd038e 0x75e0ef81d7129d 0x1aec0efc44b0ab9)) (q (w 0x192c1b68c058d7a 0x302615f863c980f 0x302e20d86010bf5 0x21ca4d8c2231361) (w 0xafc1874c0d926e 0x304617b86ba981f 0x134a609c2a31549 0xd8a60ac4150816))) (q (q (w 0xca434e4c1784ee 0x133c0168bdc9833 0x112c2fe4bdd89aa 0x2d1260dc4290a5a) (w 0x170260ecc030056 0x1a2a60fc02b005a 0x3440cb4c218ca6 0x15542964c2382c2)) (q (w 0x43c46d4c2582aa 0x1d441bb4c27822a 0x121c24d852c8ea3 0x3408e4c299526) (w 0x88c4bb4c2b800e 0x30be1368618985b 0xc94190811517ad 0x30ce24d84869863))))) (q (q (q (q (w 0xd8a61ac1d304f9 0x1f621c5c2b70716 0x1afa61bc0fd0206 0x74c4d44c398c2e) (w 0x30f63338a109877 0xbcc2fe836b05b5 0x184435c86bb087e 0x14741b585fc987f)) (q (w 0x25e228ec6b90d76 0x1b0c29649798d6e 0x14843624c418bfe 0xdb462045ed8bda) (w 0x1af24bcc9790d7a 0x17bc1b586c50a2e 0x232c28e85ed12f2 0x276420a87e70d36))) (q (q (w 0x192406b8c3f07ba 0x17be5d186670c96 0x165416d851d08d1 0x30fc5d185ef039e) (w 0x199c325864901ae 0x184c1d086ba8a3b 0xbc42c987eb0bdf 0x1a744f086991196)) (q (w 0x192c32480d70a3a 0x11042ff451d8cce 0x159c3f344418bf2 0x2e8c3628979897e) (w 0xf9c22b4c3f8c92 0x45c08185009883 0x1b0c5d18191082a 0xb6c1b88a49187e)))) (q (q (q (w 0x35c20a85d9038e 0xec261fc64b0c92 0x7741404c4382fe 0x112c2278c42988b) (w 0x10fc2218c42988f 0x13e40748c470bfa 0x147460d83790fce 0x17640e382db038a)) (q (w 0x1104361864b01ae 0x19245d1841507ba 0x223c31644438b26 0x65402e81b9011e) (w 0x35c5d187e70986 0x170c0b3864b0c92 0x71c16d84430d86 0x187c2ec864b01ae))) (q (q (w 0x10541ee8c3f0882 0x110e2c986491746 0x1fac30a823f0bf9 0xf64214850106a2) (w 0x14b2214c2f107a2 0x17f436183711496 0x64260dc5950bee 0x4bc60d85210a4e)) (q (w 0x10a426b850107ba 0x294260dc0d71196 0x26343fd4c3f89ae 0xca44c6cc3f1022) (w 0x2064353879e987f 0x187c61f8c43909a 0x117415a85210d8a 0x187c4c68c428a43))))))) (q (q (q (q (q (q (w 0x306c27e85211612 0xad428e847b0852 0x232c1948ba308ba 0x192406b84430d36) (w 0x25540ca44298c96 0x14863cc88ad0322 0x1f144aac1530321 0x15b429085390a76)) (q (w 0x69c60945219196 0x130c25f8520931b 0x1a6c21487e709f2 0x192406b851d0886) (w 0x10a65d184d70c96 0x2e8c324897914f5 0x19421944298852 0x9c42ff844386f2))) (q (q (w 0x11041ee84770bf2 0x278417887eb047e 0x192c06b869d1196 0x192421486990b26) (w 0x19242f687e688ef 0x148423d84428a43 0x17e4138847707a6 0x232c11f84410bfe)) (q (w 0x278434e82f10fd6 0x35c21486990b26 0xd4a221c64b0c92 0x26e460a8477820e) (w 0x278434e82f10c3a 0x10a434c85930c96 0x4e2290c4430d86 0xd4c1cf89330206)))) (q (q (q (w 0x149c21783790372 0x164c17887eb047e 0xde2293c0d71196 0x17f413885ed82ce) (w 0x106429087e70a4e 0x110c30e89b907a6 0xbc42c987eb047e 0x1a744f086991196)) (q (w 0x192c32480d70852 0x110e1c383628853 0x21bc007800b0e89 0x3c00587d08a43) (w 0x59c1be45279056 0x2c2604b819492f3 0x58447d4c1b8206 0x6dc0da8292987f))) (q (q (w 0x2b92621c00f0016 0x2b9614a829300ba 0xde2293c0110a4d 0x2f1c5724c4782c6) (w 0x310e0088c429893 0x8dc624cc4906f1 0x1aec253867a9897 0x7cc0848326989b)) (q (w 0x192c55588c0989f 0x314601581949183 0x70a629c4d70271 0xc9a62ac095012e) (w 0x15a40ca4c5781a6 0xdf4131837698b3 0x31763a083fa98b7 0xdd262fc57f0b81))))) (q (q (q (q (w 0x3543264c6185f2 0x854107829298c7 0x184c6268b5298cb 0xf7c2e04c4d8742) (w 0x31a61d08b5898cf 0x1934635c49b0909 0x10d2636c5690d7a 0x19ea21ac5311346)) (q (w 0x112c30c498f931e 0x1862637c6bd0d76 0x2a1c35c4c7184ce 0xa6411d8bae950f) (w 0x31d630985f898e7 0xde263bc61f0476 0x1b1263cc2371302 0xbc46304c7b8c3e))) (q (q (w 0x854107829098c3 0x19e64c7867898fb 0x263e29c853b0f89 0xc9a39fc73f17b9) (w 0x15a460d4c7f836a 0x320e2c2864a9903 0x13b43c44c858d8a 0x13b43cc4c878f86)) (q (w 0x18843624c8990c2 0x32363108bde9917 0x7fa647c53b0f61 0xa541498097041e) (w 0x324e21084529923 0x2f7a64ac14f17f9 0x57c5fe4c9788fe 0x2540094bfd8ad2)))) (q (q (q (w 0x65a64cc0970126 0x242a64dc117012e 0x7cc1934c9d8232 0x328630f8bb8993f) (w 0xdf2651c1630321 0x23c4854ca581ae 0x16fa653c1190116 0x15244314ca98c3a)) (q (w 0x22024c7c98f0f6e 0x17c1bc4cab8ca6 0xdda656c1630326 0x1aea5e9c19317a6) (w 0x15dc40c4caf8cce 0x2bc224807c9963 0x32b45e9407d814e 0x4f44ad813697a7))) (q (q (w 0x32b6081803d12b7 0x32ce211841d1401 0x4da65ac4ff0275 0x3f40c64cb7842e) (w 0x113403d4cb982be 0x328203dc17d0302 0x187c4524ca1848a 0x32ee12285fe914b)) (q (w 0x2b2265ec02f1149 0x23cc21a4ac98ca2 0x2e72479c00d0ace 0x147c6354c6398c6) (w 0x33060f48ba4997f 0x7a4661c0910521 0x104422d4cc5855e 0xbc14b4cc7888e)))))) (q (w 0x2f5c3618cc98052 0x1572665c3250642 0x2c942228ccd8a9e 0x10544754ccf894e) (w 0x280a475c69b0d3a 0x23ac33e84a307a6 0x99c13682929407 0xcd18d86))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(61,56825859908998741122744458),(62,53199082445646305766228104),(64,6912352263),(133,122406174359336165880971270),(144,563016481593188444),(173,6494033123002691993736),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194621209362531),(235,17115838850114959986196219847254360074),(239,1067474622353146012),(241,10846928735012546469894),(242,10847144907794660253702),(253,819750800968704134),(254,1035923583082487942),(255,1035927981128999046),(275,2170465435547780508135207559380998),(280,2028384577127457100133599765872650),(281,10994736874783114616842),(282,10994736881380184383498),(288,128108541313201),(293,837765199746654346),(294,1053944579064430763),(295,1053937981860438154),(296,1053944578930204810),(301,71939757254709658328088714),(354,20771215838526198904225245767401553926),(355,11289920815357093109778),(357,828762948898046099),(365,837769598330101906),(366,1089973376620331187),(367,1089971177462849682),(368,1089973376486105234),(369,1089973376620322962),(406,8191327264457341984921),(412,32439150051353),(452,999917878961717398),(453,562982392705753130),(454,9597411415),(487,14794739153262386675778),(503,1121529911972421813),(531,2515318404382648894073937710350402),(532,9187577560622870315190),(538,8634076146023963771018),(544,1071985919098724522),(545,68723436568618),(564,626472924476854018960980017339),(565,12470404365078758055954),(566,9335174024063388156117),(567,112434676557185976996888658),(571,7932933217693809836183),(572,8191345281055881117843),(581,13318999609771288756258),(582,9335174032309725266120),(583,102158511920029105136517204),(608,7545932871587363591546438876299346),(612,1103484725191131290),(616,1121529912375042229),(639,136354006221005),(646,10067492891),(654,9335174031210683580598),(656,8929034874177625145458),(659,8412553066109837049914),(678,2515266406971510306941989988876316),(679,1139536064883155144),(680,76473745663674071132086487),(681,8966176081197418266670),(687,138553297944732),(688,8966117539351138853014),(689,8523395679932775022793),(700,194620672491619),(701,194621209395299),(702,16242262243),(704,15705358563),(705,16242229475),(706,16040878255),(731,8523395679932774670486),(741,66527366496326),(744,13282196222757367775272),(748,128108541313192),(749,136355079848104),(758,120409141239978),(759,1139544861915439277),(775,2515288693821595292415957181939756),(780,130307833036972),(781,138554371571884),(792,6936754980772325261457),(794,15973703895),(814,2535600817311067929355453626384418),(816,13724918087124272185396),(817,13724936101522781667380),(818,13724936103172250435636),(828,9150688575525389566132),(829,1117027414004367540),(830,1135041812513849524),(831,1135043461982617780),(849,1121523865061097589),(851,47834259185689),(858,76473524203656097062863002),(867,14351864145614343323654),(868,1053944579265749130),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,2312442300355490579888528234397714),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,3318025),(877,3186959),(878,3186967),(881,3318039),(882,3350807),(885,3350811),(886,2150183021712667094620374800023562),(887,614054529363309102598229131288),(888,14794739135668052885538),(889,14499591248083033849922),(890,3187043),(891,122057535996043),(892,3186983),(893,76473745623141674552754376),(894,134698563764284),(895,3350823),(896,3186987),(897,58830449516621),(898,1040453574210543751),(900,14352080331592878678034),(901,1139544311555596466),(902,11326598117525976858630),(903,963869287847886934),(905,3350841),(907,80273610948709),(908,2028448957264014187361744988487686),(909,3187015),(910,1121523865060548665),(911,3252579),(912,14942313105852063088706),(913,15052993570294320398402),(914,3285347),(915,4612231017760148881441),(916,76473745663678469782593736),(917,9529679895),(918,262473514794783261430674669634),(919,900817241917956230),(920,3318091),(922,3187027),(923,563016481593065532),(924,3318099),(927,67103316034420151432634503),(928,1071983720075436198),(929,1035908187906162790),(930,1089951383434608754),(931,702641815480746012),(932,1116972981198831736),(936,76473192009122789901680778),(937,7969822195092963901585),(938,6241755206),(939,1062978719843696715),(941,1053922586415644778),(945,136355885326525),(946,129204361674891),(947,73148793799839022436278411),(951,58830785044567),(952,995415378108162204),(966,684627416971264024),(981,562999985160208413),(982,1842027226665984034),(995,282280554205729115229634494482),(996,14899396635),(998,819735405792378934),(1000,837749804301860922),(1002,14315123807345938333762),(1004,981864992377716826),(1006,837771247530205330),(1007,7822338331537795268742),(1009,563016481660305512),(1011,9003105606939157643476),(1013,8412526043962317013138),(1015,58829979664410),(1017,1135006073687965820),(1019,2434178864865468816033824912195636),(1020,1026942225639629000),(1023,2434178864865468816020628893401122),(1024,20771621605574722358532351492748804162),(1025,8966117537701804040339),(1026,8966117537701803770003),(1029,117570471157442691406618630),(1094,13429788191944845393964),(1095,11678122033),(1096,6980165699),(1097,6980165667),(1098,125359158403281),(1099,1117019161626460249),(1100,1035911485299957849),(1101,1094503917638443206),(1102,1026940026482163865),(1103,66528238952536),(1104,74962182506742967994745030),(1105,1026940026280878283),(1106,1058448728514674830),(1107,463901001410535466),(1108,828762948495417479),(1109,3758481440),(1110,5905784849),(1111,73451025254746528289628378),(1112,481917598943272974),(1113,66526426636336),(1114,8120565792),(1115,1094477525801844870),(1116,282280554095039643588122443794),(1117,999917327058419854),(1118,66524144877606),(1119,68723436617776),(1120,9298276039463032791218),(1121,1486246157188956230),(1122,109962371203209),(1123,999917328803635350),(1124,71939794188715908004135051),(1125,837771247731761298),(1126,139104596893867),(1127,8781695141208057634991),(1128,1139547611231568050),(1129,122060220342414),(1130,122060220350617),(1131,136905573728345),(1132,999883789939949622),(1133,963850593868234838),(1134,7895994673756424421462),(1135,14429667481),(1136,968384431072116872),(1137,1134987379708313724),(1138,837755852756664378),(1139,2028448957264014187371642338213922),(1140,8781690611216795689130),(1141,9187577553475574628519),(1142,16980418780),(1143,1117010367546572857),(1144,1040432131183337622),(1145,128657558552723),(1146,1117010367546597430),(1147,9187573042176412975271),(1148,16980418748),(1149,122056126701715),(1150,122058341294227),(1151,1139547611231617208),(1152,133606032556210),(1153,16309330098),(1154,103366643826827),(1155,842270997189091467),(1156,999919526350078094),(1157,824241204979908742),(1158,102814740168794),(1159,8781708627814328426662),(1160,999895334879674507),(1161,999901933358727307),(1162,8781713157803979792559),(1163,1139547611231699122),(1164,1094504467595583658),(1165,122060489285779),(1166,517964540790104090),(1167,1139547611231748312),(1168,8781690611216728539278),(1169,8929260079443331440723),(1170,138548934582331),(1171,68722698223645),(1172,1035930179346415677),(1173,1089973374874959933),(1174,66527366266918),(1175,851282596369686674),(1176,121508115734677),(1177,116560246309013),(1178,16309330130),(1179,16711983288),(1180,842274297670189203),(1181,842274297670213779),(1182,6174515249),(1183,8523395679932774531207),(1184,1071985917487980717),(1185,792727552393306248),(1186,136351858475181),(1187,8486484158686758821927),(1188,1094477525197996179),(1189,102816753819802),(1190,58830046847058),(1191,2028404384168011861222355525255174),(1192,128101225758776),(1193,1089975025887764626),(1194,122058341326998),(1195,66528238559257),(1196,91816133935174),(1197,55617229232785142051913864),(1198,977373487780929670),(1199,136349642858551),(1200,9150422825756194070571),(1201,1121530463137759433),(1202,463924642386993199),(1203,1071985919098314891),(1204,517970588104065111),(1205,1071985919098216587),(1206,66524144861216),(1207,66527366414392),(1208,136905572950073),(1209,32439351377949),(1210,139102985822269),(1211,78618302996522),(1212,120409074057386),(1213,139100838338653),(1214,8191345281055680061587),(1215,139104060407989),(1216,1071960626908471438),(1217,1071952929991499918),(1218,76473708765686722736128212),(1219,517946946456313882),(1220,486447588594638895),(1221,139102986403949),(1222,3691372569),(1223,138553096110173),(1224,1139544311555875029),(1225,1139547609688088764),(1226,91812979466262),(1227,68726658138172),(1228,999890936833097863),(1229,8929066404872709161106),(1230,8389484592),(1231,1026942225639637192),(1232,999917328870744214),(1233,999919527894032538),(1234,99517681959056),(1235,851282596235452572),(1236,100616455241779),(1237,1116994424494465176),(1238,76171514204269013838266580),(1239,851282596168302748),(1240,102814672379947),(1241,136903694680169),(1242,136903694032953),(1243,833265998635532440),(1244,9187577553475574890696),(1245,7896026202252887867535),(1246,1035929630799093894),(1247,69519986937908557633470598),(1248,8486326530506415587462),(1249,8486502173640662081670),(1250,16616688732438838669006218255830958086),(1251,1035943925054292115),(1252,122056126636171),(1253,1094477526070509718),(1254,136905573728361),(1255,1094477526070542490),(1256,139104060407869),(1257,139104060383445),(1258,1139547611231781084),(1259,119311374540934),(1260,1121521666105204940),(1261,68916963040788673358667911),(1262,133605831188693),(1263,1121530462063894697),(1264,136905573990569),(1265,20605488388510002600252167781001789506),(1266,1094498968359362743),(1267,563016481593032760),(1268,68725584314442),(1269,247615514018863101733507317766),(1270,1099011915513651410),(1271,8634076146574324023500),(1272,134697892593714),(1273,68723235094557),(1274,120409141239986),(1275,846779545692643467),(1276,1949915),(1277,1058449279075721355),(1278,1004402780179947574),(1279,68726658187338),(1280,2028466291749516060052333485178886),(1281,623997044361362754161677336743),(1282,58830449500202),(1283,69823878608786598065922194),(1284,134702725243050),(1285,753693),(1286,68725584248858),(1287,9335124487216131956941),(1288,1099011914909311159),(1289,1121530453808349216),(1290,7248601161),(1291,122060488810638),(1292,66526627758105),(1293,98410049232918),(1294,73148203422957272563351750),(1295,84672462856331),(1296,10335993871),(1297,56630755123222),(1298,14831779872),(1299,8966176069101918019757),(1300,1121523315305160857),(1301,71939646596776410226426055),(1302,1067475172176052429),(1303,8966176068551893532811),(1304,1810464),(1305,12415533088),(1306,720921),(1307,100067437764751),(1308,136901546549337),(1309,1040432130579177622),(1310,100616656593031),(1311,68725584363552),(1312,8486502191785355919560),(1313,134156727894099),(1314,47833453879321),(1315,13060808273374600577066),(1316,8966176068551625236614),(1317,1810520),(1318,1941608),(1319,8389320789),(1320,56630755123282),(1321,999917878962176135),(1322,6174736409),(1323,2434149150677748508063339809095720),(1324,1121530462130856089),(1325,8633918497494601515146),(1326,109413756493959),(1327,1121523865061089449),(1328,1777756),(1329,824256049930616982),(1330,14899396747),(1331,8486331036855090659496),(1332,1908844),(1333,120960977617098),(1334,8781695141208057888968),(1335,614085362801592058547415859383),(1336,130307833110700),(1337,9187550532427431993513),(1338,1121529913046130869),(1339,623996742166823858302160109778),(1340,517963990832963606),(1341,15772475614),(1342,134156726853715),(1343,76171477315282266889027794),(1344,7674534665130284777607),(1345,616563661211435403167929172028),(1346,1810649),(1347,139104597278893),(1348,73148203431966121018425546),(1349,4026990617),(1350,2515288693821595292415957181939761),(1351,16040247435),(1352,68727262117947),(1353,8191340772507713495179),(1354,828762947153215635),(1355,6912925770),(1356,8389460045),(1357,8781713157805590659276),(1358,68727597391913),(1359,48384350699527),(1360,1071986469457649739),(1361,1630222),(1362,30239791251481),(1363,101167352135815),(1364,1053958323832209555),(1365,133605831123122),(1366,8523418201229513908434),(1367,15089751940554494763026),(1368,68723436552224),(1369,4612231004565807792185),(1370,1139544861848600780),(1371,103366643826845),(1372,123617277192007761833295906),(1373,819754099772031030),(1374,124806851911818),(1375,130307362480202),(1376,981904030141407383),(1377,1040432681274515591),(1378,1053937981860438159),(1379,8412715214940023603353),(1380,133602609111123),(1381,8043618171440365387911),(1382,51133398278214),(1383,133603012305043),(1384,936845489248239690),(1385,8966117537150907105427),(1386,999885439006564494),(1387,1040453574143393927),(1388,968367938263400582),(1389,418884799030812742),(1390,16617195862012337758510142966942851078),(1391,4612203982967640916019),(1392,517963990832963654),(1393,8965964399367460831366),(1394,8781442908838840983698),(1395,68727262240860),(1396,1035923583082487951),(1397,2028466291749552949036331521163270),(1398,247615514129584100224161562642),(1399,134697892724818),(1400,8388870173),(1401,122055858200711),(1402,999920078253801659),(1403,1630282),(1404,122058072866963),(1405,309521583517151596751792603170),(1406,2535571101611267883558907536539682),(1407,999917878962176074),(1408,1139547609419415733),(1409,8389484648),(1410,1139544311153000629),(1411,14698127510),(1412,122057535963271),(1413,8191322758105713991815),(1414,4280162584141565976599),(1415,1058449279075852442),(1416,1139544858761240749),(1417,124802355322962),(1418,1139540460714795189),(1419,6174736413),(1420,999917878962077849),(1421,999917878961135687),(1422,1468229559387766856),(1423,118761685926041),(1424,1949911),(1425,118761685459027),(1426,1139536064882999453),(1427,15637389419),(1428,116006262300722),(1429,1094504467595583690),(1430,11878760480),(1431,70730351792736861997449354),(1432,1135041812513890484),(1433,59380540923975),(1434,1094477526137757862),(1435,1121521666105114777),(1436,65289816507438526236926088),(1437,9335043359741414146080),(1438,13761721467540317995042),(1439,123616539335777052810117154),(1440,13282196222757367775281),(1441,71939646596776408078729384),(1442,8929061901822569136274),(1443,8929264565456209068167),(1444,13623943255),(1445,1094478076094898330),(1446,68723436617760),(1447,1121523863249158325),(1448,1139547610493149365),(1449,1139539913106481325),(1450,1139547609687875765),(1451,73146948904729977818603690),(1452,8929070911221921120426),(1453,133056947904739),(1454,73148203431966121018425419),(1455,842273746773524627),(1456,15772475607),(1457,1139539913106366621),(1458,8929061902373466046630),(1459,972895730300797011),(1460,122058072858766),(1461,1121523315305275561),(1462,94015492808802),(1463,136903694680112),(1464,8781713157805589717079),(1465,414381199000559645),(1466,1908784),(1467,614091710510798857079403118790),(1468,116009685147786),(1469,999917325112164487),(1470,2150183023526277184971203076702218),(1471,6973711533054328791094),(1472,846779546028163211),(1473,819741454247182390),(1474,1116992766971658265),(1475,1058448728716075162),(1476,8966189605742276329642),(1477,1071953480082636843),(1478,58830046847002),(1479,1058448728715903115),(1480,66524480274457),(1481,68727597342752),(1482,14315123789751940145186),(1483,14905419600110645796898),(1484,851283146058317978),(1485,102816485294234),(1486,1094478076094660755),(1487,986391685037899933),(1488,50033282228250),(1489,133605831155925),(1490,8781442908838572466311),(1491,1058449279075868826),(1492,1094503917571219669),(1493,999919524068352142),(1494,981904030141407378),(1495,71939720181062681064751242),(1496,999920078253801619),(1497,8781695141208057569449),(1498,122058341326990),(1499,842273196279382070),(1500,8781708649257623699594),(1501,990895282651816076),(1502,1049465169229701254),(1503,1121529913046163637),(1504,999917878961684615),(1505,9003105551406370283594),(1506,8781690607368437842089),(1507,103366643761299),(1508,1071952929991278631),(1509,522480785270726711),(1510,1941552),(1511,1071985917487824944),(1512,8191327264457341853834),(1513,999902483919880343),(1514,6899906535768877908119),(1515,98416425255046),(1516,8966135548799832473746),(1517,71939720181062681064857742),(1518,8486502191235264069775),(1519,8486502191235264069766),(1520,788223404419432497),(1521,1094498968963571890),(1522,73450582456316567458594962),(1523,16616688737389691836617105506075492358),(1524,73146911988719982226849931),(1525,68723436421137),(1526,1040432681274695830),(1527,8781438389294415822982),(1528,981902926401323098),(1529,119856968712225),(1530,481917598943272998),(1531,122060220252295),(1532,7969822188495894134931),(1533,124801751007274),(1534,14429937811),(1535,8781690629910171271334),(1536,5608490317826732245016),(1537,599232499111764944048062873734),(1538,9335151499467107565724),(1539,5132053817913626334644123978662043),(1540,522480784196984887),(1541,1071985915339841611),(1542,15369437304),(1543,517946396499173414),(1544,1139540460714762419),(1545,30239724142617),(1546,1049460773398061206),(1547,2213875028714240466983),(1548,136905573990457),(1549,122057535987847),(1550,599232499111764944048062873743),(1551,1071983720074961031),(1552,563016481593163832),(1553,999919527960666254),(1554,1139532766213914781),(1555,963870935705796694),(1556,4908892835657731691631724427624587),(1557,963870386017198219),(1558,94017841135663),(1559,130307833036977),(1560,101167352037514),(1561,1089992620221554834),(1562,91812442529834),(1563,981868841540862042),(1564,1139531665762648237),(1565,100615380688935),(1566,9335174031210079281335),(1567,122060488777875),(1568,6912925710),(1569,71939498793112749145948328),(1570,463901001410535438),(1571,103366643761291),(1572,8781496958631842013354),(1573,8781496958631842013357),(1574,76473708765686170228523181),(1575,824256600088977543),(1576,122056999092359),(1577,689133216292995161),(1578,99517547561103),(1579,824250001677009043),(1580,14429634702),(1581,102816283992218),(1582,71939609680763666593792134),(1583,8966189605742276296870),(1584,102816753819818),(1585,9003105586046356045971),(1586,1071958427885191337),(1587,1071983720075149383),(1588,76473487157030168680571050),(1589,995415378779332754),(1590,626471413319520953877744992402),(1591,1139544861848338604),(1592,130307833036971),(1593,71937949244090909535092874),(1594,9335124487216131580074),(1595,1139539913509036205),(1596,8781492448434943377550),(1597,15772401839),(1598,833262149740863630),(1599,6752310054184538947718),(1600,118209245290631),(1601,1099011915781652655),(1602,1099011914640801967),(1603,1116978479696125980),(1604,1117012564556595289),(1605,15503966383),(1606,72241509044732200580464774),(1607,837755298839748666),(1608,71939572602610340723024042),(1609,7181393990),(1610,122060220375187),(1611,73450730043779953600913542),(1612,96217066496016),(1613,999917326521548935),(1614,968374534997622918),(1615,824256600088952967),(1616,8670987648018593210506),(1617,122058341269643),(1618,950362337122140307),(1619,968374534997680271),(1620,1058473471284658342),(1621,8929278042715825545322),(1622,55617229291333586676498567),(1623,1139547611231781052),(1624,8486321992267675230262),(1625,247615514129579596624601300998),(1626,74961296945909645469466772),(1627,6789199049178161004692),(1628,102814606057614),(1629,8781708649256550097071),(1630,8670811983991209574535),(1631,995413179554291858),(1632,8781442908838773792903),(1633,6494042137350181625991),(1634,788223404620783751),(1635,15906709713),(1636,1071953480082710663),(1637,67404403669590202182320266),(1638,76472970801334986428973212),(1639,9335156008564897226952),(1640,1067475718978773158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334e14b805f04a1 0x85410781c518ca 0x335e2e2862899ab 0x4e266cc6430b05) (w 0xe8c5cf4cdb8086 0x1aec66786be973f 0x33762108454999f 0x337e33a839d0d75)) (q (w 0x1792670c3a50d79 0x102444d4ce38456 0x17542dd4ce5882a 0x33a629986be99cf) (w 0xeba675c5d307b9 0x1b021d6c3ad0396 0x2a921d7cb25074e 0x15dc2d34aa5834e))) (q (q (w 0x1e34271874899db 0x33be0da8c3089c7 0x33c626e84df0f49 0x2be2679c4ed0f2d) (w 0xb8262bc10f18ae 0x33d617b864501ae 0x176267bc3e70b49 0x33cc4294cf98822)) (q (w 0x10844424cfb99e2 0x2486310892099fb 0x33fe266840b1481 0x1e8a680c4df0f41) (w 0x17c1494d0389be 0x34161fe84d280bf 0xa5a464c2471191 0x84c14b405f80be)))) (q (q (q (w 0x57c4854d078432 0x46445d81631a13 0x133420586a09a17 0x24e608789389a1b) (w 0x33ea687c2cf06ed 0x310a688c4d70d42 0x344e2c8858103d6 0xf6c2c985010d31)) (q (w 0x2f5a68ac3d50b2e 0x345e1bb83790486 0x162c1e283e114ad 0x14e43938a3e94af) (w 0x14cc4c5862a8e4f 0x144a68dc56d1a33 0x19dc1ee4d1d8a76 0x3486070813e9a3f))) (q (q (w 0xe14691c1a1077d 0x2cdc1a78d209a4b 0x3f408187cc9a4f 0x1d41d486be9a53) (w 0xf5c2804d2b889e 0x130c5604d2d87a2 0x245630f89149583 0x22ea613c119184d)) (q (w 0x159c61248bb8ad2 0x33ce26e8cf2984b 0x2eaa694c1051a51 0x159c50b4bab8ace) (w 0x246e2b4891a942f 0x308a3f5c0110fd5 0x18845e24c238ace 0x34be0818af2978b))))) (q (q (q (q (w 0x327a61fc567187d 0x16443b34c9f8236 0x32363618c8c8ecf 0x2322626c1cb1899) (w 0x13d468648c98c3e 0x29fe49a8a7e89eb 0x2d1a236c3db08d9 0x163c3fb4b478012)) (q (w 0x2b1e2b48ac68fef 0xeba475c93711d5 0xa439f43af839a 0x32b60e38cac8e7f) (w 0x295a479c16111e5 0x73c6934a5787ce 0x2bf62c68afc9a1b 0x75a32ec58d0cb9))) (q (q (w 0x1dc69541d7835a 0xe262b4838880ef 0x2fa2631c2d918c5 0x246564be9801a) (w 0x342e2b48d0a995b 0x2e42457c61d115d 0x18745bb4b91834e 0x31b62b38c6c96ef)) (q (w 0xefa03bc44d00ed 0x20c22b4d27870a 0x20ac2934d2b87ce 0x2aac33f864a8a4f) (w 0x2c2e0148b0a8cff 0x27aa698c1f31689 0x14cc2954d3388be 0x226c2bf8a2a9a6b)))) (q (q (q (w 0x34de3108b209457 0x2b2a69cc5770b45 0x34ee0cb8acb800e 0x16c601985b11779) (w 0x942010c02103c5 0x34f6149805f04ce 0x2a6a69fc43d0865 0x16446a0c3d90b2a)) (q (w 0x1ed457888549a87 0xb8400481fc9a8b 0x351e1f3887e83fb 0x2be26a4c0290649) (w 0x7d44754d4b829e 0x353e06a864e9a9b 0x354608782d7064d 0x2b926a9cd4d0649))) (q (q (w 0x1d042ed4d5580c6 0x43c0db4d578b76 0x21fc2e2888a9ab3 0x43c54a8af89ab7) (w 0x357e0a881929abb 0x18c0c64d61812a 0x1f9a6b1c095052a 0x4140c84d6593ba)) (q (w 0x17dc033824a9acf 0x122c2e840678bf2 0x30c40f981b48917 0x35ae04981949ad3) (w 0xb343358d4d0641 0x17e4220861a9a9b 0x21ec2e288869adb 0x21e42e288829adf)))))) (q (q (q (q (q (w 0x35ce1d486bc9ae3 0x1d226bac01117dd 0x35de005800f0022 0x31742e04d7990e6) (w 0x2a560878a9498bb 0x2540b285670325 0x35f60b281929af7 0x35fe428865310a9)) (q (w 0x2f7a6c0c0ed0319 0x10640234d838ad2 0x361e0f3831e9b0b 0xc8a6c4c0cd06ed) (w 0xb544604d8b821a 0x363623186389183 0x21da6c7c26706e9 0x3646439886f0ca6))) (q (q (w 0x1d2447186530a41 0x3644005800f0022 0xa4418b83749b23 0x3c00881ba9b27) (w 0x1faa6cac5910016 0x440da4d978592 0x1c5637887149b33 0x19226cdc5c50d15)) (q (w 0x11ec5294d9d88f6 0x2a4e2178a929b3f 0xdf41bc839f1b2d 0x17ec5ad85fc9b43) (w 0x368e16a837496b7 0xb5459a802f0645 0x7b46cb83229b4b 0x1eb43914da7805e)))) (q (q (q (w 0x36ae33c86ba9b53 0x133c26a8409133d 0x36ac538867a9b5b 0x1a72538c2fd18de) (w 0x35226d7c6730942 0x103c3504d498056 0x187c4b5440f8822 0x9b42fc4db1914a)) (q (w 0x8646ab4db39ada 0x36de08983229b6b 0x34d26dcc1f50641 0x2b243574d3588ba) (w 0x2b926ddc5111593 0xf9c2d3416982d2 0x1a6c59886a09b7b 0x370608c8bec9b7f))) (q (q (w 0x36526e1c2bf0621 0x36526e2cc6118ca 0xdda6e3c3470696 0x13245084dc9873a) (w 0x372e2b283fa8993 0x30026e6c3530d39 0x1e32600c4ad022e 0x1e326e7c10f022a)) (q (w 0x2c3ce800f0022 0x2aa43264dd18f3a 0x3c005875a9553 0xc926e9c86b0022) (w 0x2f1a6eac34903ce 0x2c0db4dd7846e 0x199c34d4dd98022 0x209c4b488249bb7))))) (q (q (q (q (w 0x7fc02f4ddd905a 0x88c1494ddf8382 0x28643c94de183a6 0x1d1c29d87d89bc7) (w 0x1d1c0cf80129bcb 0x67c0cd87689bcf 0x37a60078012833f 0x3c008800b0e85)) (q (w 0x442904deb90ce 0x207c0ee887c8a43 0x268c6d6852a9bdb 0x2f9a4d1c56508f6) (w 0x2f9e140827d009a 0x1c2a6d6c0970531 0x8fc63a4def85a2 0x37c6014819098eb))) (q (q (w 0xc526f9c2a3077d 0x37de05b8df5857a 0x6040be80750ab5 0x37ee151827e9bf3) (w 0x1af2604c4631811 0x215442387b50aaa 0x235e32888d69bfb 0x37fe2cb85930d31)) (q (w 0x11541f3842110f1 0x22fc4424e0188ae 0xac610a82b09c07 0xa4a702c00d05b5) (w 0xb543264e07862e 0x382e02f8c309c13 0x33424d5c1cb1355 0x9b40564e0d83ea)))) (q (q (q (w 0x7a414b4e0f84e6 0x384e081818c9c23 0x9146244e15812e 0x38662a087209c2f) (w 0x2ae270dc56b0d5d 0x54446d4ab98726 0x2f4c0c84e1d8326 0x15c270fc15317a7)) (q (w 0x388627284e9084e 0x388e27284e90e41 0x198c712c7ad0ec1 0x1a3c34584e505de) (w 0x18147114e27877a 0x388e0de86270ae6 0x38a615682af0e1d 0x38ae2a285410e45))) (q (q (w 0x38961768e250cc1 0x15ca716c42f0bfd 0x151470c4e2f89d2 0x38c63178b649c33) (w 0x36d2719c8ef0779 0x7926dac8cf03ea 0x341c6ab4e35803a 0xc462e4e378b76)) (q (w 0x55c46d4e398b82 0x38f60a788fa9c77 0x64a71fc48112f9 0x842d14e418126) (w 0x792010c5c50b96 0xe0400e86cf0df2 0xafc18883bd181e 0x183e21d860e9c87))))))) (q (q (q (q (q (q (w 0x25ac722c2470529 0x170460f83fa9c8f 0x14e42b84e498e82 0x39362a487b49c97) (w 0x2722559cab30add 0x2acc1de4e4f82a2 0x394604b88da9567 0x339a729c1f311b5)) (q (w 0x187c2bf8ce783d6 0x179272bc70f1cab 0xaac3164e598c06 0x1e5c71e87b49cb7) (w 0x1ddc46d81a3033a 0x39760498097012a 0x1e5a72fcb4d1049 0x1ed446d81991836))) (q (q (w 0x2aac2428a1702ca 0x6540c980cd0c9e 0x31ec2c08e5f1cba 0x6344648b789cbf) (w 0x19340498581052e 0x194430087770c96 0x1abc35881a90282 0xa6c29c83bd1b76)) (q (w 0x1b0c2b388bf108e 0x2de641283871cbe 0x194472fc6030d59 0x398630f8c83109e) (w 0x1944731ca610d39 0x14e4733c6af1ccb 0x39844fc88471cd3 0xe1c5bc832911de)))) (q (q (q (w 0x53c0c64b79904a 0x2aac2424e6181fa 0x2b244f44e6b8c9e 0x213c2108ac98a72) (w 0x24c7308e6b0afe 0x1e5c736c7770f6a 0xef40d381a90342 0x18844fc8847070e)) (q (w 0x6a40d08e6c9cdf 0x39bc19887971c96 0x2de431089f9108e 0x2de641283871022) (w 0x2ac4111829b0529 0x29a434d4e6d8886 0x180c2bb8bcb0ca2 0x211a737c61f109e))) (q (q (w 0x39bc36285671c96 0x21445a6832911de 0x39be42688251022 0xa54081820d03fd) (w 0x1ddc049818d0532 0x88c0d381a90f2e 0xe1c1b284430282 0x39c64128811057e)) (q (w 0x64c739c14106c9 0x39bc73886c31cba 0x204442882bf070e 0x74c18a4e5d904a) (w 0x39be0c6829901da 0x392c0d487770126 0x110c42381410446 0x1884362856706ca))))) (q (q (q (q (w 0x2de442882bf1cba 0x2de641283871022 0x28542e48e190379 0x1dda70cc6031606) (w 0x2545eb4e5d8126 0x39c660d81910326 0x39b4423807f19b9 0x8cc73886c30ace)) (q (w 0xcbc19586cf0e02 0x9540a08051077a 0x212455883650886 0xe1c15a82750fa6) (w 0xcc45454e6d9022 0xe1c4088e6d0f2e 0x2f5a736c82516f2 0x39c460d819502a2))) (q (q (w 0x5041118e6e9ce3 0x1b0c1c383650886 0x1e5c3bb80931ce2 0x6840d381a90f6a) (w 0x2de415a8811104a 0xe9c3874b799cda 0x18046744e6d874a 0x254632889509ce3)) (q (w 0x2cdc10986111a79 0x39d61a889e11bb6 0x4ec09b802512b9 0x1c3a73bc2f905fe) (w 0x33ec3464e798c26 0x39b4582870e9cf7 0x39f629d8b72960b 0x1b3a73fc4910cc9)))) (q (q (q (w 0x135c2b94e818df2 0x864742c6a11d07 0x3a2633a870e9d0f 0x2132745c5370ae1) (w 0x3a362bb86c50c42 0x26ba747cb370d41 0x3240c049af84e2 0xb8e1718e9181a6)) (q (w 0x190c67a8e9117b1 0x2ca2171c2e30d7a 0xabc5824b298ca2 0x39d47364b05855a) (w 0x199c4ea86bd1906 0x18446d4cf59096 0x309461f8a171836 0x33d44774e758ace))) (q (q (w 0x21541df83bd0536 0xafc42882b516f2 0x3212748c8251022 0xcc41de4c858cce) (w 0x3a4474ac7971d27 0x3f446e4e919022 0x116246ec1910326 0x74c2108315003e)) (q (w 0x1b0c14a829300fe 0x1b1c119801511ba 0x88c12a86cf0e02 0xef41b1832f0656) (w 0xd940a08149028e 0x39d44238b2d077e 0x20943e98849106e 0x2de442a82751022)))))) (q (q (q (q (q (w 0x8ce4088e951d22 0x1c060708e730301 0x1c04748c1a70f2d 0x2144736870f057e) (w 0x1ddc58282ad055e 0x306c70e47018352 0x1cac1894b059cc2 0xad467a88ef06ce)) (q (w 0xa5c0e982950446 0x1ddc0498b050d86 0x215411987010352 0xd8c412881116f2) (w 0x2c1436182950446 0x1c040d487770126 0x215441288110466 0x1cae1198e9116f2))) (q (q (w 0xa5470ec22306c5 0xafc7488b050d86 0x24c380872b10a2 0x209411981a90eee) (w 0x8ce5bc88551022 0x237404a814f11b5 0x1c3a380cc1b160a 0xca4743867504da)) (q (w 0xa6c4b688530782 0x215435f86bd1022 0x1cae119837f16f2 0x82436b8e8b0e45) (w 0x1a3427484e50d16 0x33d442988ef12da 0x20443e98849106e 0x209417183810706)))) (q (q (q (w 0x1af43288e75108e 0x2154119837f0e56 0xecc721472b96f2 0x114c31582090b36) (w 0x18f42b886270a0e 0x1cac42882bf0c76 0x1af435f86510c02 0x1f4c4248e75108e)) (q (w 0x2de442a82751022 0x2094119838306fe 0x1cae14d83c08b37 0x214a582c7970662) (w 0x1af432886671cf6 0x394267acb7910aa 0x390e0c88195029e 0x88c728c14906d1))) (q (q (w 0x1b0c2b38293108e 0x1b3c36380491c86 0x3c460781d30406 0xc4455280ed01de) (w 0xcc43e98849106e 0x2c1467a8851057e 0x20442cd87970662 0x8cc1c0838306fe)) (q (w 0xbf409b40ef904a 0x61435e81870142 0x1c3c38080e10302 0x1ddc74882ad055e) (w 0x17c468940f18352 0x166e1338e6b0cde 0x74c2cd8c0f10a1 0x1af435f8297052a))))) (q (q (q (q (w 0xb8c3808e610d86 0x285c5bc88551022 0x24c0788e91104a 0x3bc0d483b50eee) (w 0x2de442a823306fe 0x32144d789d481df 0x2de442a8e3301e3 0x209407787b5070a)) (q (w 0x306c73988dc8467 0x1e5c19889728b37 0x8cc42882bf0b36 0x3bc3da83851022) (w 0x199c7194233904a 0xe145bc88550d7a 0x8cc41280ef0f6a 0xcc42cd87968467))) (q (q (w 0x8cc42882bf077a 0x3bc3da83851022 0x199c35e4233904a 0x1ed40d082328b37) (w 0x14ec505423381de 0x26be2b3884711bb 0x3be07787b50466 0x1e5c119c1a70ae1)) (q (w 0x2c1607785330e02 0x1ed407785331415 0x6a41e04b05960a 0x34843008b14990b) (w 0x135c67d80430c56 0xabc736870f0ada 0xa6c6428777055a 0x5dc6c08312962b)))) (q (q (q (w 0x10c14b80a703a6 0x15c40d487770126 0x2c9458a856d19f6 0x1ed258ac5331096) (w 0x23bc58a8c859416 0x14cc5bc88551022 0x2c1658286c301de 0x1c3c33a8bcd0d75)) (q (w 0xa6c15682af1cda 0x33d60d48570962b 0x32142998b150eee 0xd443874b158a66) (w 0x29c686840f00e6 0x1e5c0498043015e 0x15c40d481a70eee 0x14cc4258b250ab2))) (q (q (w 0x14cc5828b15190a 0x3be5bc885501de 0x18b2582c53b0ae1 0xa8c55849cd939a) (w 0x169c115857a962b 0x3ec00b801f0506 0xaf45ca86f50dba 0xc3c1898c0f056e)) (q (w 0xa8c45f401f83ba 0x1fec47788550dbb 0xd925bcc82501de 0x1b1c42382bd028e) (w 0x1fc04386cf142e 0xcbc1958229044a 0x20dc45f827d0502 0x7741c387d31092)))))))) (q (q (q (q (q (q (q (w 0x32141dc801e990b 0x21240d081a70f6a 0x32164268b150fa6 0x37de15e8df706c9) (w 0x100c2b685391185 0x1b5c24584d70e66 0x170c306860b0d42 0xcbc195862d0c56)) (q (w 0x1f4c42488bf0652 0xa8c2ee85990d02 0x9f2642c855190a 0x39d645f8e43860e) (w 0x8ac1518e7b8886 0x2de442a8c85109e 0x3bc3fd8811104a 0x2f2e3288bca96f3))) (q (q (w 0xcd619a81d5061d 0x15b2642c57b0b45 0x8ac1b14e9189d2 0xc5403f8d809d2b) (w 0x7c1dd4e978502 0xa8c1dd4e999722 0x214c4778e989d37 0x3a6640887d31092)) (q (w 0x3a761dd8a8b003d 0x245c42782b51d29 0x168c2ba8e9f8a3a 0x774333869b0b86) (w 0xa8c1404ea19022 0x6f436980171d47 0xd8c18a8229044a 0xcac7508851057e)))) (q (q (q (w 0x37dc74e8329065e 0x7743e98849106e 0x1fec4128e991022 0x1fea6fbcb7901de) (w 0xeea74cc0ef1d36 0x23bc74c427784ee 0x3a86151827c9d3b 0x3a7c2bf884f0456)) (q (w 0x184448c4e9f909a 0x3a541118b37109e 0xc1c1b188ff0f2e 0x212c74c83290662) (w 0x2de44268e9f1022 0x3a6641280ef0ff6 0x39fe31d8e7f0c7d 0x1b5c37a87610af2))) (q (q (w 0xcbc1958e9f8d9e 0x3a9413b830e9d4b 0xafc74a8363044a 0x1f4c4248e9910a2) (w 0x3bc3fd8811104a 0x9de3408b790d4a 0x3a7274cc57f0a39 0x198a13bcdf704ee)) (q (w 0x13b44ab8a55092e 0xa7c36b8761003e 0x22f4607835b04fa 0x7e1c0838303ba) (w 0x5c14f80851389 0xc4c1ad828304fa 0x1f4c4248837117a 0x25442dd49578706))))) (q (q (q (q (w 0x254630e857f0c96 0x17a402782a31161 0xd6c4e28951109e 0xe0c4248837056a) (w 0x2c941714df78fa6 0x18742bf89510e82 0xe143da837f1096 0x23bc429882504ee)) (q (w 0x14c08542e396f2 0x213c11585e906d2 0x7446fb831105c6 0x7540de86cf0dea) (w 0x18bc4ab81d303b6 0x7c42683810706 0x1a9413b885311de 0x204407787fb16f2))) (q (q (w 0x20dc42487d3104a 0x1b4c1148e508217 0x18fc32a80bb08d6 0x3ea171c7390c76) (w 0x8ac1b480b7131a 0x1b8c37a82e30af2 0xcd40ed81bd0d9e 0x214415f8311181e)) (q (w 0x212441b801f0216 0x3bc3fd88110fa6 0xe041c18b790d4a 0x23bc429882504ee) (w 0x2cdc5528796803f 0x168c2e186990546 0x15642aa87e70aea 0x212c333859b0aae)))) (q (q (q (w 0x125c28840fb83ba 0x18f432886651bfa 0xd7c00b86d30176 0x9f414087610452) (w 0xcbc1d981bd0dae 0x214415f8c0f062a 0x212441b81dd01f6 0xe0c1bf86a50fa6)) (q (w 0x1a041c287b50702 0x15fc671884e81f7 0x155c2aa87e70aea 0x199c657859b0c02) (w 0x2fd4752410b909a 0xafc1c1830f0766 0x179c2aa898a85c7 0x14e0a48053108e))) (q (q (w 0x51c05f89f11bf9 0x8ac1b480530da6 0x1bd43b08e7f0af2 0x7540de86cf0dae) (w 0x214415f82e303b6 0x212441b80fb0216 0xe0c1bf86a50fa6 0x1a041c287b50702)) (q (w 0x20444128277003e 0x7e5bc80ef0ff6 0x6f42bc86570c75 0x277437d40538e96) (w 0x9f2077c3d307ae 0x35c16d40fb844a 0xb8e33686bc84ef 0x1c043da81a11565)))))) (q (q (q (q (q (w 0x211c29c8b910f2e 0x2c0a32ac825070e 0x213442786e38b8a 0x19544fc8c8b0c3e) (w 0x394c14b465590a6 0x18040498e611192 0x68435887770f6a 0x22fc559829b0352)) (q (w 0x20941c38b910f2e 0x32645c54739803e 0x6a415a82d70886 0x22fc5598ac90536) (w 0xe1c39c884f0842 0x211c29c801f104a 0x214c32a86c30ace 0x5440a7890a8cab))) (q (q (w 0x34bc08288d90f6a 0xef43bb87970342 0xc1445f82a11722 0x1ce600f8825070e) (w 0x63450f808f11b5 0x195436e87fa92a3 0x209232ac82510aa 0x2a2c3cb49579522)) (q (w 0x255c3808e4c931b 0x211c29c873692af 0xe1c42889570ace 0x159c4234957904a) (w 0x1cdc39c853913e3 0x35fc4c689570ff6 0x21541c3865510a2 0x317232ac853104a)))) (q (q (q (w 0x55446c47398afe 0x14e42a488470f6a 0x23c02e890a92af 0x6a446c81950eee) (w 0xe1c18289571566 0x263600f8105104a 0x6a43bb8e7312a1 0x159c42385391566)) (q (w 0x41419182b5131a 0x21541c3801f159e 0xd043cb8329104a 0x255a4c6c8530caa) (w 0x1cdc4abc53913e2 0xd043cb898d10a2 0x7c18288530caa 0x19564128855070e))) (q (q (w 0x26361a3834b0e1d 0x13be379873d09dd 0x1bce130826d0bf5 0xd9c1b180bd0f8d) (w 0xa5411c870e8e7b 0x382c6b48c9903ce 0xa6c1558d4d159e 0xe1c1de8ab10652)) (q (w 0x215400f8655104a 0x27c658a87fa8f8f 0x1f1e42a88250f8e 0x64c548c1511ad1) (w 0x35141de8d4b0652 0xe1c5f587770126 0x1b0c00f882510aa 0x209442a89f10f8e))))) (q (q (q (q (w 0x254415a8e728f8f 0xd340828acf0646 0x69c0d487970eee 0x209442a83870f8e) (w 0x284a3e3c01f0caa 0x33245eb46fd8dfa 0x7d45f6832100be 0x1bf61c386fc9427)) (q (w 0x21544fc88470a72 0x1ab2559c8250caa 0x2ac41528e190cb6 0x213442786030dfa) (w 0x212441b86210c3e 0x27c442883870fa6 0x195442a88251566 0x2a440c6465b8f8e))) (q (q (w 0x1bf608280931cc2 0x399a286c07f0a19 0x1e5c1a68957070e 0x215432a865b034e) (w 0x195600f8305104a 0x196e17e82f90d75 0x18fa3e3c05f1995 0xdfc1df49578aee)) (q (w 0x2a46194872a93e3 0xd1435e8cfb1449 0x2ace00f82fd05f2 0x1a3a564ce270781) (w 0x20dc42685c51c42 0x177419486a51092 0x33ec2b94b7990a6 0x2acc38783491717)))) (q (q (q (w 0x2de40fa82930476 0x109a559c01f1522 0x15c42b9853509d2 0x214c4248837109a) (w 0x2fd607f88da96f3 0x1aec3218327189e 0x9442be89ab04c6 0x17c1498d3d1aae)) (q (w 0x351600f8cd503ea 0xa941c08e810041 0xf041de85770552 0x212442685c51592) (w 0x214c00f83050fa6 0x2a446a24021904a 0xca4559884f0042 0x2a463fd86550d4a))) (q (q (w 0x17742b38b79108d 0x284c14d88b49567 0x7c3fd86c51566 0x388a559c6a510a6) (w 0x212441b8ac9854a 0xcec19f85c50fa6 0x1a944268021116a 0x15646174b7990a6)) (q (w 0x1ed41bf86bd0d76 0x190c14d8d27077e 0x284c1908db50afa 0x2de400f81f5104a) (w 0x19545488ab3109e 0x23242194a918ff6 0x27541348519087e 0x184c11d85fb195e))))))) (q (q (q (q (q (q (w 0x7d439582929193 0x8ec2fc88c90b06 0x1b14194898d0c26 0x34642b84ab3803e) (w 0x30be1df837f16f3 0x10541204d198536 0x2c92120c8ff1bb6 0x23fc6ed859b082a)) (q (w 0x23ac11d8e889a8b 0x35fe14b829503ce 0xa2c33a8e790bf1 0x25ac66581e711d6) (w 0x1f1a665cd7f0d8a 0x160c3338d7f91d6 0x7c3628d191996 0x232472b4ccb9566))) (q (q (w 0x3332464c6c51a9a 0x1af43088daf164a 0x19d417985d30d76 0x36e44648b6516a2) (w 0x212c5598ccb03ea 0x233470348c9803e 0x1afa559c667122e 0x17943008ccb9462)) (q (w 0x1d8473f835b199b 0xef419c87ad06fe 0x2acc42885770782 0x1a0435287d31092) (w 0x2634395834d0f2e 0x16044128329003e 0x3922559c84f109a 0x34f41318caf0afa)))) (q (q (q (w 0x7d439582970526 0x7c194898d1566 0x176420a869c8e57 0x168a559cb510cea) (w 0x2d940e985731472 0x15dc7438ab31473 0x213400f824110a2 0x199c6bf86c49a33)) (q (w 0x213451c801e9a7b 0x28e40e38ab29473 0x346469e88510aee 0x23fa68cc01f109a) (w 0x15f471c4d3d9d06 0x34640fa8bed1a7a 0x2a44464884f0e56 0x1cae32a801f0ff6))) (q (q (w 0x212c5928d270f69 0xa8c45a88529193 0x198a68cc72b1523 0x349e345868f092a) (w 0x27c269ec2a31169 0x35fe3958d4d8546 0x35142c18bcd00cd 0x26341df83850f6a)) (q (w 0x36d600f88251096 0x9d46da86131995 0x10242df4ccb8546 0x174c0f78b6b1b6b) (w 0x1afc33a88c90e1e 0x37de412801f0d76 0x2cdc0f78db50a01 0x1a6c350870f0ce6))))) (q (q (q (q (w 0x26364c6884b16a2 0x174c1ee8b251325 0x1ed46fb8611131a 0x209442583bf070a) (w 0xa8c519498d803e 0x1a8426b856e9327 0x14cc46485d31326 0x332c4c686130d7e)) (q (w 0x346415188251afe 0x39fa464c72b0caa 0x75c36b82c30ec2 0x22c413e8205009e) (w 0x21442bb83c10bd2 0x8ac3e98849106e 0x166c2aa87e683af 0x1ed40eb866701de))) (q (q (w 0xefc1c183850702 0x1a94425884d0b02 0x75e42782a30d02 0x174c5928a4d0d81) (w 0x1c3c5a886750b86 0x1ed4085857d14e6 0x16644258df3070a 0x209400f8d4d03ae)) (q (w 0xa8c61a85ba931b 0x2d4661a8b6494e7 0x29cc2e983af0d26 0x42c0e582a3003e) (w 0x18a2665c8250b32 0x9f40e985bb0b86 0x42c2be8ccb0c02 0x26346f983850f6a)))) (q (q (q (w 0x8ac6a681d70b32 0x346415188c9109e 0x42e32a88250e56 0x4dc06e817112a1) (w 0x41473683490082 0x7cc714829683af 0x54437e88db068a 0x4140498e61031a)) (q (w 0x1cae2e2862c8dfb 0x314a464c853109a 0x19ec2b6804301c2 0x22bc29984a7164a) (w 0x2f3442586bb0d7e 0xa8c46486c50ace 0x1bf43fd81d7020a 0x26a41b448c9803e))) (q (q (w 0x1fc0e9818d0282 0x263611588b104fa 0x654697805d11b5 0x4141828d4b11b2) (w 0x213c151898c91b3 0x1fec08288251192 0x1e5c0d487770dfa 0x7c0d087b5034e)) (q (w 0xb8426b8bf89193 0x351447586751a36 0x26a6425801f069a 0xd342e984fd0d41) (w 0x2d8c74486bc979b 0x26a40f78bcd164a 0x26a600f884b0546 0x29325fcc5770bd1)))))) (q (q (q (q (q (w 0x2c9453686bf0b86 0x10845fc884d179a 0x26a4427857d0456 0x3514192832310a2) (w 0x159c42388c9069a 0x75c37e87fb11b2 0x1ed43cb8777020a 0x42c0d081a70352)) (q (w 0x195400f88251096 0x1fec1518c2e8217 0xcec56441d78c3e 0x842e283bf067e) (w 0x20dc3fd8621109a 0x2a4442987d31092 0x841d988b4867f 0xcfc42987fb0c42))) (q (q (w 0x1e5c46c87768043 0x214c69e8020867f 0x860eb884f0d4a 0x3a3451c86751399) (w 0xca43da8d4510a2 0x27c41df83c1070a 0x1ca237ec8251096 0x170c20a86270c02)) (q (w 0x3bc47f8ddb0fce 0xd2c0f38b650cce 0x7c4258e6d074a 0x3a3433a8a3881df) (w 0xca4428869d0e53 0x14cc26b83bd01e2 0x213c36185710ae6 0x1614077837f0c42)))) (q (q (q (w 0x195408581d70042 0xca4394885081df 0x14cc1de859b0d7a 0x285439140f18ae2) (w 0x1c0c35f87ad0c02 0x3c429984930702 0x214474685710ae6 0x20943e98849106e)) (q (w 0x28c42cd40f1909a 0x188437e80ef01e2 0x840eb884f0d86 0x1fea077c6550216) (w 0xdfc07780f19be6 0x1ca626b8b6e8dfb 0x19d45a848c99a36 0x351451882a30d7a))) (q (q (w 0x22ac1c283290f6a 0x8ac37e82a3077e 0x213c01080ef0ff6 0x7c412884b03ae) (w 0x1ed2010c10b0caa 0x6840d381a9067e 0x7c08586c30042 0xbcc17c83208043)) (q (w 0x42e210898881df 0xeaa0ebc1e716c9 0x194c3e2433f81c2 0x20c13f46558f82) (w 0x236619987ae8dfb 0xb1a4c4c2690761 0x14e443042c78e1a 0x90c4fb470d9116))))) (q (q (q (q (w 0x27de0ac8da09353 0x31fa51cc57f1cd5 0x365c008800b001e 0xdf413183b0949b) (w 0x99c1bc4a9186ee 0xf2425e4ac984e2 0xa5c0004b51878a 0x1fc0e9827917f3)) (q (w 0x2f41634c2f8536 0xa9c1e042c78362 0x1c541cc42a7865e 0x1c562bf84408733) (w 0x259230ac6150bf5 0x3545d64c7f87ce 0x191432384289997 0x35fe2b387b69a33))) (q (q (w 0x12ea6dacb370d39 0xa0a6fbc3e109b6 0x235c31e4dfd80a2 0x235e18883290972) (w 0x16fa703c4190089 0x10542804e0b8baa 0x386634e869b0942 0xa52710c5390d5d)) (q (w 0x389e11b8e23855a 0x2e164af8b850f21 0x38e615781e7052d 0x39360f38a63052d) (w 0x1a726ecc00f1bb1 0x1f9a728c675069e 0x77c6574e538cce 0x27846ca41df8b36)))) (q (q (q (w 0xd241a28a4c9caf 0x363e1d08d8e9ccf 0x21ba733ce670645 0x99c5ab4e6d926a) (w 0x93c5e34b578396 0x31bc33a82df001a 0x21bc2904e7396ae 0x36546ec85f88a43)) (q (w 0xe845874e798d86 0x3a263088b36961f 0x13ec2ea87e70b02 0x1fac1a889e11bb6) (w 0x3a362ca866705a2 0x1dca74ec4631299 0x15ba752c7850666 0x2742753c68d12f6))) (q (q (w 0xa8c31549d18a66 0x3c0da83209d53 0x15744764eab8016 0x3aa756c3d907b6) (w 0x1de2757c0c70956 0x24ca758c7870a72 0x22ac0004eb38956 0x1fac6ec837c9d6b)) (q (w 0x151c2a187229d6f 0x20e44a6883e9d73 0x363c7334ebb8792 0x3afe6cb8e669d7b) (w 0x39c2760c2b506c9 0x14d44734e7186fe 0x163c2c586889d87 0x74c19483248d13))))))))) (q (q (q (q (q (q (q (q (w 0x1d0a762c2810782 0xa0a763c87913f6 0x363c6ec4ec98446 0x2d5c3f54ecb86ea) (w 0x2d625abc8f91d96 0x3a645ab8e79047e 0x2d5e47c8a291ca2 0x9840db8039014d)) (q (w 0x1cc1bc8b9d047a 0x13ec0ef4e79873e 0x6ec73541df91fe 0x1f02765c2d51b4a) (w 0x56471d4ecd8a76 0x3b3e03981829c77 0x4f409b84a51265 0x3c6cb8dc8894b))) (q (q (w 0xddc4fd88b69267 0x3b4e55c8e2a9da3 0x37a600580111bd1 0x3ade1ce83a11d6d) (w 0x129276ac2f70fd5 0x4245538325004a 0x10c68f869c894b 0x5f403a8d0d166e)) (q (w 0x3b3a553c0e1069e 0xcfc0bf4d0d874e 0x1fac533433f8306 0xd3449b8bcd0bae) (w 0x3b3e07081369a3f 0x1064533831d0279 0x1a7433983dd179a 0xd3449b8b370d42)))) (q (q (q (w 0xe9c2ac8c388833 0x1a7468f848c979b 0x24dc59b8e510d42 0x84c5b2448d869a) (w 0x6d261cc6a111fe 0x30e45b2800f0016 0x3aaa68fc93711fe 0x84c6ed4eab8fd6)) (q (w 0x4ac191832505c2 0x28f40df807102fe 0xd3449b8d1f1d56 0x84409b40718ab2) (w 0x37407f8011064a 0xe940c0407180e2 0x35145b24d1f81c2 0x7141d38bcd0832))) (q (q (w 0x10661a689370396 0x1c61a6893700e1 0x29a755c53711cd 0x25844414ed780d6) (w 0x3b6600383fc92c3 0x1d4a76dc3a1144d 0xb5473347538692 0x184c1d38cae9ccf)) (q (w 0xd14070813a9dbb 0x35de43987531aee 0x3b7e1bc822304fd 0x1ab2770c2a312d9) (w 0x25ec2884ee385da 0xf724bdc4630c7a 0x10cc2fd4ee5979a 0x87410785ba9dcf))))) (q (q (q (q (w 0x3d41134ee98d86 0x2172775c32f0656 0x30dc0c64eed933a 0x249a777c15313f6) (w 0x3bc63db89278342 0x209c4318eed1dde 0x10409b4eed80fe 0x3bb62b38eec9de7)) (q (w 0xddc50dc0ed1435 0xeea77ac153031a 0xc4432f80f5058a 0x3bc2162c3330d1a) (w 0x9fc111837902a6 0x3bb42b3882710c6 0x3dc7754eed8002 0xdd415a8315061e))) (q (q (w 0x1efa775c27d0446 0x16241bc8eeb02a6 0xf9c13e85a70446 0x1b9c0a54ef183ba) (w 0x283423286cd8d9a 0x21e43f08421129a 0x3bde28285391d76 0x3c0be812b1451)) (q (w 0xb7c5eb8e7900d6 0xddc0c68aa70206 0x1e043df886b02a6 0x1c7c5234aa79972) (w 0x52c1bc86e70446 0x283423184650282 0x3bdc5538421129a 0x14e42828ebb1de2)))) (q (q (q (w 0x58c21946e7924e 0x15d41bc85ff0882 0xf9c13e85a70446 0x3b1a220c6c303ba) (w 0x32e43de81531c26 0x6ec0e98c5c8e3f 0x63415a81031d2e 0x1b0c0a989fb06ee)) (q (w 0x136c2b64a479972 0x144450684651a66 0x40c3a34aa78a72 0x5041bc818d0492) (w 0x291c3d487b9154e 0x1b9c2ee84410e3e 0x249c04280870106 0x1b9e03f8cb90a0a))) (q (q (w 0x253450680bf0d99 0x34ce2108539124e 0x39e63e98837109e 0x2544763c10311b5) (w 0x1ed24a8c15313f6 0x1ddc73c8951124e 0x1b9c04280870106 0x1702373c07f1972)) (q (w 0x17a443f857515ee 0x3bac0e9827b03ba 0x211443a86c30842 0x263c50587c484f7) (w 0x110443f8a471cf3 0x1b9c42a827b110a 0x34ca13dc07f0a0a 0x1b9e410880f0f96)))))) (q (q (q (q (q (w 0x54c4fd8d290319 0x3bc449387ae9de3 0x21404386e71036 0x9ee03f827b1042) (w 0x49c2ad84450151 0x1ac0be818301c6 0x5040c681030fa2 0x1dd43d88aa71cc2)) (q (w 0x20d40438083124e 0x9ec01087cf1052 0x1fc77685050002 0xccc699888284f7) (w 0x3b474b8311035a 0x3aec1bb818d056a 0x1efa373c5050a72 0x5040a98a0d0842))) (q (q (w 0x1b9e49386e71def 0x195477cc1031491 0x1c9c1bb8379031a 0x1f0c55384dd0282) (w 0x1c7c52387a90f72 0x21c37385dd0882 0x1fc4938505010a 0x3bc4699881a9df7)) (q (w 0x203c3d78085010e 0x3bf6493807f0f96 0x1ed437389510eed 0x3bec04280870106) (w 0x1fc65c89271dfa 0x68477a87c48dcf 0x222c410833312da 0xb12373c07f0dce)))) (q (q (q (w 0x197c55382c7066a 0x1374199872713ce 0x20d44198085010e 0x1f3c4118829101a) (w 0x413d86e70042 0x40c471427b9dda 0x32e40a989fb031a 0x88c77b8378858b)) (q (w 0x1f02163c92704fe 0x2834231841b1712 0x1ed41bc81410a22 0x1c7c13f8a470446) (w 0x311429c86c3124e 0x40c76846e78bba 0xb1a38fc153031a 0x62476f46e78dce))) (q (q (w 0x1eba373c6e70e4f 0x1c9c49382c71de2 0x9ec77680010dce 0x14141628e78858f) (w 0xb1c3938cdd110a 0xb1613d8eed0002 0x20c2116c22d1a65 0x144420d84631712)) (q (w 0x3922163c539141a 0x235c41846e78d86 0x106c26e8b891066 0x3d405e89e90972) (w 0xb1c02886cd08ca 0x88c0ed822d105e 0x20b4493827f0502 0x208c4068835188a))))) (q (q (q (q (w 0x9ec16280210f9e 0x8b600086c31dda 0x32bc13dc6011d51 0x15f45ba85ba858b) (w 0x74c0ee885b058a 0x215c42386c31dd6 0xb162b3885d1072 0x383c59b8cc70d31)) (q (w 0x32bc6368e8d0c2e 0x32e42b388f90cce 0x15bc3088ce8858f 0x216c5ab84d7166e) (w 0x11062b388f90882 0x1102393c6c31771 0xb1477787b70342 0x11062b3884700fe))) (q (q (w 0x35fa46bc0ed0621 0xccc1e081a11dea 0x42b3844110c2 0x159c409444180fe) (w 0x17c4746837492a3 0x2836657851d0c26 0x291e66f8e891ca1 0x37645abc3511959)) (q (w 0xddc11f890d1713 0x32e477782df06ea 0x3bcc04c4bb98ace 0x376400480c906a2) (w 0xde458782df0492 0x2ee40c4818b06ee 0x23e41628a0d148e 0x54c76f42c58ace)))) (q (q (q (w 0xccc1e081a11afe 0x11042b382c510c2 0x1daa162c00112a2 0x3ad4220c1a10352) (w 0x54c0ef8329058e 0x32e46368e8d1592 0x3a320efccaf0cce 0x77c0c483771592)) (q (w 0x23743df41df995e 0x144c2318ecc858f 0x54c16384210a2a 0x337c16f4a0d8282) (w 0x32e450683771ce6 0x13ec2ae4ac980fe 0x337c7288b550896 0x2ee61bc8b5902a6))) (q (q (w 0x213c2e0842115ed 0x77413f8ac9109a 0x1b0c2be827d03a6 0x291c5c481b69593) (w 0x2bde11f824902a6 0x2bdc1bb8a4705bd 0x2d5a57bccb911f2 0x291c0c68dd902a6)) (q (w 0x2bda523c23f0206 0x2ee41118ac912ee 0x4162850503be 0x2bde0d0896c9593) (w 0x194426e83330d19 0x14cc29d86bd0f86 0xb1e16384210a26 0xb1c4298af70f69))))))) (q (q (q (q (q (q (w 0x3172163c14102a6 0x220c43e842117f6 0xc440e981dd0666 0x3b408186c304fa) (w 0x9fc111807f031a 0xddc1bc82b50446 0x128409c42c7858e 0x24c4005855d007a)) (q (w 0x1aec35e86130896 0x58c39381bb0c86 0x2f1c168818702a6 0x2bde47c837506f2) (w 0xf42ae84ff0271 0x17c40dd8dd90d7e 0x39ac337866d1d5e 0x23e40c3837118da))) (q (q (w 0x13fe57b823f0492 0x13fc1bb8ef90319 0x141457b8cb90e3e 0x41628ac9058e) (w 0x1af42f88d6489ff 0x25dc27f471f8d76 0x14141638af70446 0x13fe5648001058a)) (q (w 0x112c250803f07b9 0x1af409d81370376 0x282463087270d76 0x2d640c3816305ea) (w 0x23e41ba8379178e 0x221c29d891c807f 0x29e217ac8530f86 0x1f0426e897b061a)))) (q (q (q (w 0x9f44b681a10f6a 0xbd60a0815305ea 0x63416f81030385 0x88c65c82f506ee) (w 0xb1c282803f0492 0xc366088daa85eb 0xfc111897705e9 0x456484ff058e)) (q (w 0xb7a01fc2c50a0a 0x25341bb853316aa 0x20744fe881b141a 0x92452387cc858f) (w 0x9fc03f8cb9058e 0x23e40ef8bb90446 0xfc40882c50a0a 0x23d468d42c58002))) (q (q (w 0xfe01f82c5058f 0x14cc2f18a7d1299 0x199c657859b0c02 0x113c30c42c58842) (w 0x50435f818304e6 0x253428a8533191e 0x1084162883108c6 0x395a162c827105e)) (q (w 0x184c3088b371ca2 0xbd63338caf0a3a 0x14cc31c8aa10a1d 0x9ec35d86bf0ca2) (w 0xb1417a883108c6 0xb16413882b0d86 0x1a34328827b0d75 0xb14419833309ba))))) (q (q (q (q (w 0xfc010880d0ace 0x1c9a01fc001045a 0x2a9a116c4a50376 0x35fc3e287a90f72) (w 0x129419483c10342 0xb160a98141002a 0xb1447189270e8d 0xb160a9815f02c6)) (q (w 0xbd61bc8c2d0319 0xb143da892710a9 0xb1608282f502a6 0xad42998ebd0d7d) (w 0x118c47c897b0a22 0x24343a288db09ff 0x5040a98163094a 0xd340ef893b05ea))) (q (q (w 0x40828567058a 0x16040fc81ba83bf 0x24140af8e6b0bc7 0x159c16a89cb06ee) (w 0x12941948ea68c33 0x1edc3ec84dd0342 0x108468e44a590c2 0x13fc44087c112ef)) (q (w 0x25dc3da44a5894a 0x58c2528847109e 0xbd40a0815302be 0x77c2b381050c32) (w 0x8b2252c001058a 0x159c0a9816306e2 0x8b608283231276 0xbd227fca271ccd)))) (q (q (q (w 0x313475f8349045a 0x41425281df09fe 0x77e00082c511f2 0x20cc116c4dd1a35) (w 0x6340a08aa6858b 0x74c140807f010e 0x20a43e7834d064a 0x159c4138835020a)) (q (w 0x129626e856c85eb 0x14e417a84ff9066 0xbd62b38827106a 0xb1430cc34d1191) (w 0xfc0ef802105ea 0x1a7201fc5690002 0x33da0efc34f0cd6 0x137434742c583ba))) (q (q (w 0x23c0c642f58666 0xa8c01f48c98206 0x1ccc461403f8002 0x18343058a570dae) (w 0x3aa4316832f0656 0x25ee4ce8a4f0776 0x25ea506c3330775 0x38824bdc8570fae)) (q (w 0x39a44bd4a479cca 0xeec19486810ace 0x2dfc523497b86fe 0xeec194897b12a2) (w 0x26c474b497b86fe 0xc2c25d49b184fa 0x14dc29a8a571362 0x170c35084d70ada)))))) (q (q (q (q (q (w 0x1f1419781530c5a 0xca44bd882110c6 0xdfc1df81a10776 0x1c9a185c6810ace) (w 0x6a41df497b9b2a 0xc2e1858000948f 0x194426b8b750d31 0x215429c8e210ada)) (q (w 0x159c1bf830b108e 0x1c3a185c0010546 0x3c4bd4a7d8736 0x1f0a4bdc5671bb2) (w 0xccc43048d991b2 0xccc6bc4aa192a2 0x122c3164aa79576 0x7742b6860d09b6))) (q (q (w 0x26c619989b10fda 0x26c4564c8f50ad9 0x3884358858f05da 0x68446c81530a72) (w 0x222a4d8c3bb077e 0x26c457bc8210666 0xe6c5508aa70402 0xeec47788d9073e)) (q (w 0xa8c1bf83bf0342 0xfc000830b0ace 0xccc73188328617 0x14e432883bb0652) (w 0x209c41a82a31c42 0x42b3830b101a 0x35fa185c03f06fe 0x2c3453c49b19a46)))) (q (q (q (w 0x1f0432884d708c6 0x170c6ed869b0d42 0x6841dd83290c5a 0x6846f94b0d877e) (w 0x2dfe1bf87af16af 0x2dfc5868b570f69 0x26c61d1837f1362 0x2dfe69188d90775)) (q (w 0x41d1837f1362 0x2c00887469363 0xa8c4d84b89801e 0x1ca42b649b18002) (w 0x275457088309773 0x3aa4316860114ae 0x14cc29b85350ad6 0x1a041a88df31772))) (q (q (w 0x20ca5fdc201104e 0xe942938bfb141a 0x2836406837f074e 0xdfc5068b0d16fd) (w 0x2c5a506c827101a 0x283258bc7b1191e 0x26c401082a30ace 0xc2e185803f0002)) (q (w 0x26c61a885d50d35 0xa02185c5690615 0xdb40e9818d00fe 0xeea1b6c323064a) (w 0x4141bf836d0652 0xc2c01f80010546 0x14e41a68e6286db 0x159c4138e210ca2))))) (q (q (q (q (w 0x209c29c84ff06fe 0x2d5c3d844ff8ace 0x29a20cc37f0832 0x10403b80710312) (w 0xea43f5848d041a 0xdfc52387750832 0x8427f88351056 0xc8c17983250002)) (q (w 0xc2c1b68105069a 0x1c600082a3007e 0x1de1d383a50a4d 0x3240b88a1f037d) (w 0x28f40208323026e 0x1dd458b80770692 0x209c082837f148e 0x20cc26e82a30ace))) (q (q (w 0x8427f883500e2 0xc2c01f800106da 0x54450f403f8ad2 0x13ec071813a80e3) (w 0xc2e2aa86be82e3 0xdb62b98a330e51 0x27a4231845f0cc1 0x1b3c5a886c68833)) (q (w 0xaf4184845f802a 0xd940dd81af0452 0x54416d8e6b06ce 0x60c5dd8b310282) (w 0x170c039869b0d42 0x18b42c685331d62 0xcbc1958ea91772 0x159c1ac8329076a)))) (q (q (q (w 0x94c0e5836d0352 0x13fe1158a04891b 0x10f430a8a0d9c06 0x29c054857504c2) (w 0x4cc0c482db1cd6 0x2cdc0c281831776 0x1a6c35085331662 0x159c1ac86c31772)) (q (w 0x170c03981cd0396 0x12bc4a64a478c5a 0x106c3794b179926 0x5040c48513014e) (w 0x1b0c0c281830262 0x2cfc391451380e6 0x156c457843710fe 0x19a458b8e030a26))) (q (q (w 0x1a643288c091112 0x15b426b84db09b2 0x211443a87f104a6 0x144e2e1856710c6) (w 0x31fc43f89191419 0x29c5ec82610aea 0x4d40c48485135a 0x60c5dd80e30262)) (q (w 0x291c2898533030a 0x1cc31686010b86 0x218c3c383811d52 0x8424688bf0776) (w 0xdb40d4856706b2 0x117c0dd4073839a 0x8a411282bd0612 0xd9433e8bd9035e)))))))) (q (q (q (q (q (q (q (w 0x544070848506ce 0xcfc0c28bbb0282 0x1a842518b3700ea 0x14cc75885c30d36) (w 0x3aa45dc862d0b1a 0xed4197832b126e 0x159c1ac80210652 0x380a098c36d0352)) (q (w 0x228c52b85fb1926 0x1fcc054824b0402 0x19ac0c481510266 0x1d4444833f030a) (w 0x19442518b371812 0x1a84299843b0a6a 0xd643618bb90d36 0x180443188770d02))) (q (q (w 0x4ce2b3862d0b86 0x4cc1a783510fe5 0x4c445f87871d52 0x6a41ac802100e6) (w 0x1ce000803f06da 0x14e4098c3291771 0x1cc4a88821117e 0x136c2b94073807e)) (q (w 0x415180728267 0x249409883ba80e7 0x4039898f0546 0x1062039c03f0ace) (w 0x220c3ae85fb0836 0x88c11582250de2 0xcbc73d8333035e 0x3884176858f0d86)))) (q (q (q (w 0x1ac43008ac9070e 0xe1c45f8aa10a72 0x173429b8ec28497 0x18fa19fc56d0b9e) (w 0xcfa1b6c2bf08c6 0xbd41dd83830702 0x218c445833309ba 0x20843f88875108a)) (q (w 0x842b380730496 0xa8c000803f06b2 0x9ec35f40738002 0xd6c18744198a66) (w 0x136c245445f84fa 0x3aa468d862d0b1a 0x117c0d681dd03aa 0xe041c186810262))) (q (q (w 0x15ac68d41318832 0xefc1dd83291772 0x27f458941318262 0x2f34328881d1536) (w 0x2aec35d8caf1036 0x346c1a88601162e 0x159c3618bb91d52 0x1aec35f86750a66)) (q (w 0x4c44a887af04f6 0x4c6000803f1a4a 0x215c3eb883911cd 0x415181308833) (w 0x1cc01f83590042 0x15d463f887c8263 0x220c4438a9b115e 0x14cc58b85591812))))) (q (q (q (q (w 0x1afc43087c30ca2 0x346c30084dd0d76 0x117e69286c31d52 0x9f4246c30706c5) (w 0xa8c22f82c68a27 0x42b380730262 0x1ce01f83590042 0x6e45618cd911d5)) (q (w 0x249444281510e4e 0x50454a8365070e 0xa04111807f031a 0xc940e9898d04fa) (w 0xd340828323056a 0xfc00082a30ace 0xcfc316413180e6 0x218c44584dd058f))) (q (q (w 0xe1c3f88875108a 0xcfe2b383830702 0xad4140850d06c9 0xca4192832303a6) (w 0x41419f845f8776 0x8400081310546 0x4c6039803f06b2 0x218219fc2a30c31)) (q (w 0x2ba4193422d845a 0x24c432188af031a 0x10c0e581390cf2 0x2a6c3c28d770ea6) (w 0x15c42ac8b250352 0x220c30786bb0d7e 0x163442188730f86 0x137426d84d90c02)))) (q (q (q (w 0x1b0c68d8ea909ae 0xe0c08285670d4a 0x414692898d08be 0x1cc098833f0546) (w 0xfc1ac80210002 0x221429c885c80e7 0x9f4183873c8263 0x94c098822b1d2a)) (q (w 0xc0459883ab0c5e 0x170c105869b0d42 0x2ee4754862d0b1a 0xdfc1dd832906b2) (w 0x106c21e8ad0867f 0xeac03c82691282 0x1a6c3508301166e 0x2ee43168eb10b86))) (q (q (w 0xcfc49b83ad0d86 0xca41df81a906b2 0x1c4203cc37f0776 0x8141a1880f0da6) (w 0x6c417280bd060e 0xd9c13e8085010e 0xcfe11588b11d2a 0x9be1d5826f02fd)) (q (w 0x4151856700f1 0x414151845e80f3 0x92c57b83ba875b 0xeb42b3837f0546) (w 0xd64010800100f2 0x1e6039837f007e 0x92e1158e431d29 0x24dc35986111b69)))))) (q (q (q (q (q (w 0x27545708880875b 0x14d429b860114ae 0x3aa431685330e52 0x206c42e832f1772) (w 0xdfc1dd83290d02 0x1ae45e5885e8a1b 0x2ee442d85331d32 0x2b6a30cc95118fe)) (q (w 0x1ca429a853714ae 0x18643408bb90c5a 0xd6436180670aea 0xe9c1d2897b0402) (w 0xeb61d689370ace 0xeb46bf8b0d0f5d 0xeec194833f0a1a 0xdfc000811f1a4a))) (q (q (w 0x117a19fc6810ace 0x419f83ad820a 0x98c033433f86fe 0xcfa22fc6c30bf2) (w 0x41ac80210546 0xafc60b8c0e867f 0x186615180008a1b 0xeec199824b1105)) (q (w 0x19e63038ea88497 0x207c40d833b058e 0x20543e5880f11ea 0x21f2125c3bb0496) (w 0xdb463f88871232 0x3aa4300845f0aea 0x144a22fc3590666 0xdfc1dd845f0446)))) (q (q (q (w 0x524043871888bf 0xd9c13f85cd028e 0x14d429b82250c5a 0x207c2b6833b058e) (w 0x20543e5880f11ea 0xeb4550824b08be 0x18642b3837f0776 0x840398079067e)) (q (w 0x15a401f83590002 0x2cdc03680a6807f 0x524369406d825a 0x1e613885f880e7) (w 0x31d2039c14700e5 0xe843f5412d8d86 0x106c299852e8497 0xcee335869a858f))) (q (q (w 0x319a19fc3d116ed 0x118438c43ad83a6 0x144e26b8b6688bf 0x34e2297c2611bb1) (w 0x44735461983ba 0x366c44146b38fd6 0xbc09c471190f2 0x1ca63f58e6a8e33)) (q (w 0x1ace2b385690d65 0x1cf617983010c95 0x19a359cd950d65 0x36546a047538b2a) (w 0x35046ec480f92f6 0x21166ca86c30e4e 0x228e0e5866f18dd 0x1ca60088d950e51))))) (q (q (q (q (w 0x44007800b0fb1 0x13b441948e790b2 0x26361a38b009263 0x1daa3bec77d1bd1) (w 0x67e0cf8789034a 0x26b66e8819b1711 0x28363d384ed1115 0x1f0a498c9310f25)) (q (w 0x137c42a4a478a92 0x291c4454a958f4e 0x2a8626f879e948f 0x1e9a561c0830ef1) (w 0x3ac40d287990a72 0xde20d2ccfb0ada 0x66c3dd4ac982a6 0x3a20cdc9ad1ba2))) (q (q (w 0x3a60be81830952 0x1402254c7eb122d 0x376c47f8ba30bae 0x2b4601489ca935b) (w 0x2b6e089811b0375 0x1954574c89f0f79 0x20d411588848cab 0x2d140198c0295ef)) (q (w 0x133c26989c7938e 0x3c0058d98961b 0x2c465888c6e9627 0x133c26a84090a05) (w 0x2cfe33388ea962f 0xc825a8cc8f104d 0x3fc1654b57986a 0x24dc5018b648597)))) (q (q (q (w 0x299c0fe8b649407 0x299e3018caa83fb 0x16ea5b2c0dd026d 0x34044274b678432) (w 0x6960d2857296ef 0x2dfe3c984df1049 0x2e263c484df0f69 0x6540a88d4919dd)) (q (w 0x4546774bb98322 0x35f25dccacf1772 0x7e46184bbb8116 0x4545794bcb99de) (w 0x300e329889e97f7 0x329c608c1190329 0x30c66f18832982f 0x29c0568413008d))) (q (q (w 0x1d0c4b787488827 0x31360a88190986b 0x3612633c0830f09 0xc0c7574c6d843e) (w 0x32ae2b28d9e994f 0x373a600c1071801 0xe8c03b4cc7820a 0x233e31088ce80ef)) (q (w 0x2eea674c6c31c99 0x18745154bbb8ace 0x33de0678d889457 0x3712264c2c90991) (w 0x18845094d1d8b0a 0x348e0e38e769427 0x305a3e3c6c30f8d 0x162c2454c178ad2))))))) (q (w 0x8c60d782308917 0x2aa2689c5851a25 0x16343074aa985b2 0x30e61a58c388c1f) (w 0x377a4e2c1b11389 0x1a244f14d33838a 0x30e60e38c3893c7 0x614c0611851)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,117660227911766),(16,14362820694),(31,14966702233),(41,67128468243458542767206983551720685602),(47,1071953480082833547),(51,71939794188743396533059756),(54,5050884557557899726109563908374667),(56,86321730297995),(57,122407096840672632358789126),(59,1139514620849135674),(60,8781708649255677567146),(61,56825859908998741122744458),(62,53199082445646305766228104),(64,6912352263),(116,56826155056903920744022156),(119,103916131229862),(120,963865983540756512),(125,265738769448411174),(133,486447589735489583),(144,563016481593188444),(150,9335110971469245931693),(152,1135035763588415581),(153,5839069216),(173,6494033123002691993736),(180,71939166783244619765596315),(184,9187437916593593720982),(205,6641602578040793268257),(207,85772108693537),(210,76171477202684574656757848),(213,80273610948643),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194621209362531),(235,73146875104243433854066857),(239,1121529912375025817),(241,10846928735012546469894),(242,10847144907794660253702),(253,819750800968704134),(254,599232499111769452597506064552),(255,1035927981128999046),(275,2170465435547780508135207559380998),(278,76473708657573934138056752),(280,247605539200129040543652315146),(281,753689),(282,10994736881380184383498),(288,9335174031210347692209),(293,76472970657206052846985384),(294,1053944579064430763),(295,1053937981860438154),(296,1053944578930204810),(301,71939757254709658328088714),(311,623988277693617491513252724884),(315,950361788171845811),(317,1941551),(339,30239321489425),(344,101716705263788),(354,468430991934283823),(355,986403777450582091),(357,828762948898070675),(365,837769598330101906),(366,1089973376620331187),(367,1089971177462849682),(368,1089973376486105234),(369,1139544311153205436),(378,66527433515063),(389,1139540462795194525),(390,9335169527061367193779),(406,8191327264457341984921),(410,544965794837422121),(412,32439150051353),(413,1121529913448792245),(415,74962366992199753001443526),(438,4243192539750297198647),(452,118761685467286),(453,562982392705753130),(454,9597411415),(460,2515266397298923014271456770277404),(470,1071983720074371111),(471,9335151509361906786461),(487,14794739153262386675778),(503,1121529911972421813),(519,136903225057464),(521,53198934853679317580349574),(524,539769061058762446553242501160),(531,2515318404382648894073937710350402),(532,9187577560622870315190),(538,8634076146023963771018),(544,10470162465),(545,68723436568618),(559,156546505898354161178027518096747805097990),(564,626472924476854018960980017339),(565,12470404365078758055954),(566,1139547610359202005),(567,112434676557185976996888658),(571,7932933217693809836183),(572,8191345281055881117843),(581,297137347494716228791800496162),(582,2213875032562933776423),(583,102158511920029105136517204),(594,8120926295),(596,626472924476817994559859818664),(608,7545932871587363591546438876299346),(612,8966135536155247419546),(616,1121529912375042229),(625,74959009283906837427200087),(631,2434136767347830231678982132613144),(634,9187478466036227449016),(639,481939042305794095),(646,34758831188952601950822447),(649,968382781602865235),(654,9335174031210683580598),(656,1089970077414260850),(659,837768498281513018),(663,1026919682966642856),(678,2515266406971510306941989988876316),(679,1139536064883155144),(680,76473745663674071132086487),(681,8966176081197418266670),(687,138553297944732),(688,8966117539351138853014),(689,8523395679932775022793),(700,194620672491619),(701,194621209395299),(702,16242262243),(704,15705358563),(705,16242229475),(706,16040878255),(717,1139547611231649980),(728,128106460790951),(731,8523395679932774670486),(741,66527366496326),(744,13282196222757367775272),(748,128108541313192),(749,136355079848104),(753,8634098644228005576842),(758,120409141239978),(759,1139544861915439277),(775,307042076882487431396084695084),(778,8781708637711677890730),(780,4243233079294842822703),(781,138554371571884),(792,6936754980772325261457),(794,15973703895),(810,76171255895766997752545308),(813,139104060121269),(814,309521584144417456451582492706),(816,13724918087124272185396),(817,13724936101522781667380),(818,13724936103172250435636),(828,7181033517),(829,1117027414004367540),(830,1135041812513849524),(831,9298276039463032750258),(836,8121000024),(849,1121523865061097589),(851,47834259185689),(857,8966144563145510060200),(858,76473524203656097062863002),(867,14351864145614343323654),(868,1053944579265749130),(869,14499438098204019736582),(870,163425615864559321056148537350),(871,14315123789751604543522),(872,2312442300355490579888528234397714),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(876,3318025),(877,3186959),(878,68723436617775),(881,68727597785191),(882,3350807),(883,8523413698179507732623),(885,3350811),(886,2150183021712667094620374800023562),(887,614054529363309102598229131288),(888,14794739135668052885538),(889,1071985917487882413),(890,3187043),(891,122057535996043),(892,3186983),(893,76473745623141674552754376),(894,26391433527313),(895,3350823),(896,8191318235265102979158),(897,58830449516621),(898,1040453574210543751),(900,14352080331592878678034),(901,1139544311555596466),(902,1135043460169924701),(903,963869287847886934),(904,9150639029324364988472),(905,3350841),(906,8966189605742276354218),(907,80273610948709),(908,7969745625102869921927),(909,3187015),(910,1121523865060548665),(911,626471413319574997075018350763),(912,14942313105852063088706),(913,15052993570294320398402),(914,3285347),(915,8670987650769452613770),(916,73450656238788712510881960),(917,8121016368),(918,262473514794783261430674669634),(919,900817241917956230),(920,3318091),(922,3187027),(923,563016481593065532),(924,73451025250240728497700998),(926,133605830926517),(927,8191322758107928584327),(928,1071983720075436198),(929,1035908187906162790),(930,1089951383434608754),(931,702641815480746012),(932,1116972981198831736),(936,76473192009122789901680778),(937,71939757268233651349733548),(938,6241755206),(939,1062978719843696715),(941,1053922586415644778),(945,136355885326525),(946,129204361674891),(947,8929296118144344219787),(951,58830785044567),(952,995415378108162204),(958,810742502202146832),(966,684627416971264024),(981,562999985160208413),(982,1842027226665984034),(995,8228076619823022727334),(996,14899396635),(998,819735405792378934),(1000,837749804301860922),(1002,14315123807345938333762),(1004,981864992377716826),(1006,837771247530205330),(1007,7822338331537795268742),(1009,563016481660305512),(1011,9003105606939157643476),(1013,1026919683100868776),(1015,58829979664410),(1017,1135006073687965820),(1019,297140974714950986839901093940),(1020,1026942225639629000),(1023,2434178864865468816020628893401122),(1024,20771621605574722358532351492748804162),(1025,8966117537701804040339),(1026,8966117537701803770003),(1029,117570471157442691406618630),(1031,71939757241207655136329896),(1058,71032620132100024831377546),(1094,13429788191944845393964),(1095,11678122033),(1096,6980165699),(1097,6980165667),(1098,125359158403281),(1099,1117019161626460249),(1100,1035911485299957849),(1101,1094503917638443206),(1102,1026940026482163865),(1103,66528238952536),(1104,74962182506742967994745030),(1105,1139544312092524725),(1106,1058448728514674830),(1107,463901001410535466),(1108,828762948495417479),(1109,3758481440),(1110,5905784849),(1111,8966180598543021744346),(1112,481917598943272974),(1113,66526426636336),(1114,8120565792),(1115,1094477525801844870),(1116,282280554095039643588122443794),(1117,118209782169742),(1118,66524144877606),(1119,68723436617776),(1120,76171477315281164759933111),(1121,1486246157188956230),(1122,109962371203209),(1123,999917328803635350),(1124,84672664182919),(1125,837771247731761298),(1126,139104596893867),(1127,1044962122311065775),(1128,1139547611231568050),(1129,122060220342414),(1130,122060220350617),(1131,83016886444082),(1132,1116992773615460380),(1133,963850593868234838),(1134,745501),(1135,14429667481),(1136,968384431072116872),(1137,1134987379708313724),(1138,837755852756664378),(1139,981883686357368922),(1140,8781690611216795689130),(1141,1121530463070388391),(1142,16980418780),(1143,1117010367546572857),(1144,1040432131183337622),(1145,15705268371),(1146,1117010367546597430),(1147,9187573042176412975271),(1148,16980418748),(1149,122056126701715),(1150,122058341294227),(1151,1139547611231617208),(1152,133606032556210),(1153,16309330098),(1154,103366643826827),(1155,842270997189091467),(1156,999919526350078094),(1157,824241204979908742),(1158,102814740168794),(1159,8781708627814328426662),(1160,999895334879674507),(1161,999901933358727307),(1162,1062978718233223343),(1163,1139547611231699122),(1164,1094504467595583658),(1165,14698602643),(1166,517964540790104090),(1167,1139547611231748312),(1168,1040432130981970062),(1169,8929260079443331440723),(1170,138548934582331),(1171,8389001245),(1172,1035930179346415677),(1173,1089973374874959933),(1174,66527366266918),(1175,851282596369686674),(1176,1116994972370542650),(1177,626466575550026989830371754123),(1178,16309330130),(1179,16711983288),(1180,102816686727315),(1181,842274297670213779),(1182,6174515249),(1183,8523395679932774531207),(1184,1071985917487980717),(1185,792727552393306248),(1186,136351858475181),(1187,8486484158686758821927),(1188,1094477525197996179),(1189,102816753819802),(1190,58830046847058),(1191,2028404384168011861222355525255174),(1192,122607761047606),(1193,1089975025887764626),(1194,122058341326998),(1195,517972787932577842),(1196,91816133935174),(1197,55617229232785142051913864),(1198,977373487780929670),(1199,136349642858551),(1200,9150639005139001606187),(1201,1121530463137759433),(1202,463924642386993199),(1203,1071985919098314891),(1204,517970588104065111),(1205,1071985919098216587),(1206,66524144861216),(1207,66527366414392),(1208,136905572950073),(1209,32439351377949),(1210,139102985822269),(1211,58829979230234),(1212,120409074057386),(1213,8670996657966157234344),(1214,8191345281055680061587),(1215,139104060407989),(1216,1071960626908471438),(1217,1071952929991499918),(1218,76473708765686722736128212),(1219,517946946456313882),(1220,1135011022027235484),(1221,139102986403949),(1222,1139547609419407541),(1223,138553096110173),(1224,1139544311555875029),(1225,12415524896),(1226,91812979466262),(1227,68726658138172),(1228,999890936833097863),(1229,8929066404872709161106),(1230,8389484592),(1231,1026942225639637192),(1232,999917328870744214),(1233,8966144560948835467414),(1234,99517681959056),(1235,851282596235452572),(1236,846779546028187787),(1237,136351858401432),(1238,626472924476808980763803721880),(1239,122609908498461),(1240,1121530463137374361),(1241,136903694680169),(1242,136903694032953),(1243,833265998635532440),(1244,9187577553475574890696),(1245,7896026202252887867535),(1246,1035929630799093894),(1247,69519986937908557633470598),(1248,8486326530506415587462),(1249,8486502173640662081670),(1250,2028404386284037923462673126735878),(1251,599232500034174211926862971030),(1252,122056126636171),(1253,1094477526070509718),(1254,136905573728304),(1255,1094477526070542490),(1256,139104059367485),(1257,139104060383445),(1258,1139547611231781084),(1259,119311374540934),(1260,1121521666105204940),(1261,68916963040788673358667911),(1262,133605831188693),(1263,1121530462063894697),(1264,136905573990569),(1265,2515318406800537372743199611224130),(1266,1094498968359362743),(1267,563016481593032760),(1268,68725584314442),(1269,247615514018863101733507317766),(1270,1099011915513651410),(1271,8634076146574324023500),(1272,12683968544),(1273,68723235094557),(1274,120409141239986),(1275,68915671624569631903293579),(1276,1949915),(1277,1058449279075721355),(1278,1004402780179947574),(1279,68726658187338),(1280,2028466291749516060052333485178886),(1281,623997044361362731071933178036),(1282,58830449500202),(1283,69823878608786598065922194),(1284,134702725243050),(1285,753693),(1286,1135043455740772441),(1287,9335124487216131956941),(1288,1099011914909311159),(1289,1040432681274704047),(1290,7248601161),(1291,14698127502),(1292,66526627758105),(1293,98416424583223),(1294,73148203422957272563351750),(1295,84672462856331),(1296,10335993871),(1297,56630755123222),(1298,14831779872),(1299,8966176069101918019757),(1300,1121523315305160857),(1301,8966176093294126874824),(1302,1067475172176052429),(1303,8966176068551893532811),(1304,1810464),(1305,12415533088),(1306,720921),(1307,100067437764751),(1308,73450914551754740905427090),(1309,1040432130579177622),(1310,100616656593031),(1311,68725584363552),(1312,8486502191785355919560),(1313,134156727894099),(1314,47833453879321),(1315,1135043456009175133),(1316,8966176068551625236614),(1317,1810520),(1318,68915671624575129729958038),(1319,8389320789),(1320,56630755123282),(1321,999917878962176135),(1322,6174736409),(1323,36271648796553706417479720),(1324,1121530462130856089),(1325,8633918497494601515146),(1326,109413756493959),(1327,1121523865061089449),(1328,1777756),(1329,824256049930616982),(1330,14899396747),(1331,8929278042715825545325),(1332,1908844),(1333,120960977617098),(1334,8781695141208057888968),(1335,614085362801592058547415859383),(1336,626472622319213121990771024044),(1337,8781695141208056520746),(1338,1121529913046130869),(1339,623996742166823858302160109778),(1340,517963990832963606),(1341,15772475614),(1342,64684505060910222651138134),(1343,9298276039463033012434),(1344,7674534665130284777607),(1345,616563661211435403167929172028),(1346,1810649),(1347,139104597278893),(1348,73148203431966121018425546),(1349,4026990617),(1350,2515288693821595292415957181939761),(1351,16040247435),(1352,9298001285247925452954),(1353,8670969634171383144587),(1354,1135024764043100249),(1355,6912925770),(1356,8389460045),(1357,8781713157805590659276),(1358,68727597391913),(1359,48384350699527),(1360,1035911484024758359),(1361,1630222),(1362,3691380761),(1363,9150404814659709632569),(1364,9003105611335123452051),(1365,133605831123122),(1366,8523418201229513908434),(1367,15089751940554494763026),(1368,68723436552224),(1369,76473745605103084304244904),(1370,1139544861848600780),(1371,103366643826845),(1372,15089999657227509891106),(1373,819754099772031030),(1374,124806851911818),(1375,130307362480202),(1376,119861331779735),(1377,981863889644150799),(1378,1053937981860438159),(1379,1026938926232289433),(1380,103366643761309),(1381,981886983818403975),(1382,51133398278214),(1383,133603012305043),(1384,8965959893569615552647),(1385,8966117537150907105427),(1386,999885439006564494),(1387,1040453574143393927),(1388,968367938263400582),(1389,1022435325195247754),(1390,16617195862012337758510142966942851078),(1391,4612203982967640916019),(1392,517963990832963654),(1393,8965964399367460831366),(1394,8781442908838840983698),(1395,68727262240860),(1396,8486204901976502370332),(1397,2028466291749552949036331521163270),(1398,247615514129584100224161562642),(1399,134697892724818),(1400,8388870173),(1401,122055858200711),(1402,999920078253801659),(1403,9298212957725321977899),(1404,122058072866963),(1405,309521583517151596751792603170),(1406,309517956149306867213540851746),(1407,999917878962176074),(1408,1139547609419415733),(1409,8389484648),(1410,6107168797),(1411,14698127510),(1412,122057535963271),(1413,999917328870269063),(1414,4908912643605128467949636879237270),(1415,1139539910891774106),(1416,1139544861848338609),(1417,1026919682631073959),(1418,68723436544032),(1419,74961592138866218084008086),(1420,999917878962077849),(1421,999917878961135687),(1422,1468229559387766856),(1423,118761685926041),(1424,1949911),(1425,118761685459027),(1426,1139536064882999453),(1427,15637389419),(1428,134704335314994),(1429,1094504467595583690),(1430,11878760480),(1431,70730351792736861997449354),(1432,1135041812513890484),(1433,59380540923975),(1434,1094477526137757862),(1435,1121521666105114777),(1436,65289816507438526236926088),(1437,9335043359741414146080),(1438,13761721467540317995042),(1439,9335174031210347692199),(1440,13282196222757367775281),(1441,71939646596776408078729384),(1442,8929061901822569136274),(1443,1089998115900416135),(1444,13623943255),(1445,1094478076094898330),(1446,68723436617760),(1447,1121523863249158325),(1448,981886983817895994),(1449,1139539913106481325),(1450,1139547609687875765),(1451,6789226075716680278058),(1452,8929070911221921120426),(1453,1090000867967975594),(1454,73148203431966121018425419),(1455,842273746773524627),(1456,15772475607),(1457,1139539913106366621),(1458,6789108968389319221384),(1459,8781690634856362746022),(1460,122058072858766),(1461,1121523315305275561),(1462,94015492808802),(1463,136903694680112),(1464,8781713157805589717079),(1465,414381199000559645),(1466,1908784),(1467,1053959970750283865),(1468,139100837773344),(1469,999917325112164487),(1470,2150183023526277184971203076702218),(1471,963872585039945786),(1472,846779546028163211),(1473,819741454247182390),(1474,136351656902713),(1475,1058448728716075162),(1476,963856092365529116),(1477,136353804386336),(1478,58830046847002),(1479,1058448728715903115),(1480,8120664089),(1481,68727597342752),(1482,14315123789751940145186),(1483,14905419600110645796898),(1484,851283146058317978),(1485,102816485294234),(1486,1094478076094660755),(1487,1139531114798727325),(1488,50033282228250),(1489,133605831155925),(1490,8781442908838572466311),(1491,1058449279075868826),(1492,1094503917571219669),(1493,120406792102030),(1494,981904030141407378),(1495,71939720181062681064751242),(1496,999920078253801619),(1497,8781695141208057569449),(1498,122058341326990),(1499,842273196279382070),(1500,8966117520107470299274),(1501,14698029195),(1502,1049465169229701254),(1503,1121529913046163637),(1504,999917878961684615),(1505,9003105551406370283594),(1506,1040428282691272873),(1507,103366643761299),(1508,1071952929991278631),(1509,1040432681274458250),(1510,139101979648157),(1511,1071985917487824944),(1512,8191327264457341853834),(1513,122058408681626),(1514,6899906535768877908119),(1515,98416425255046),(1516,8966135548799832473746),(1517,71939720181062681064857742),(1518,8486502191235264069775),(1519,8486502191235264069766),(1520,788223404419432497),(1521,1094498968963571890),(1522,73450582456316567458594962),(1523,136123914136696357036982884273683326713862),(1524,8929066404873044705419),(1525,68723436421137),(1526,1040432681274695830),(1527,8781438389294415822982),(1528,981902926401323098),(1529,119856968712225),(1530,64684283546847403920375894),(1531,122060220252295),(1532,1071953479478657070),(1533,122058072793223),(1534,14429937811),(1535,8781690629910171271334),(1536,118207634554904),(1537,563016481593155672),(1538,9335151499467107565724),(1539,5132053817913626334644123978662043),(1540,4280162589091381600311),(1541,1071985915339841611),(1542,15369437304),(1543,517946396499173414),(1544,122060220588174),(1545,30239724142617),(1546,1049460773398061206),(1547,118209782104209),(1548,136905573990457),(1549,122057535987847),(1550,599232499111764944048062873743),(1551,1071983720074961031),(1552,563016481593163832),(1553,120410684416142),(1554,139102919409821),(1555,100615448510550),(1556,4908892835657731624059587538313355),(1557,963870386017198219),(1558,94017841135663),(1559,130845172359183),(1560,9150422813659686715424),(1561,1089992620221554834),(1562,74961886975982336117243960),(1563,981868841540862042),(1564,9335174016363987919017),(1565,100615380688935),(1566,9335174031210079281335),(1567,14698094739),(1568,6912925710),(1569,71939498793112749145948328),(1570,463901001410535438),(1571,103366643761291),(1572,8781496958631842013354),(1573,8781496958631842013357),(1574,122056328003723),(1575,824256600088977543),(1576,122056999092359),(1577,689133216292995161),(1578,99517547561103),(1579,122058072965267),(1580,14429634702),(1581,102816283992218),(1582,8781690634858845749382),(1583,8966189605742276296870),(1584,102816753819818),(1585,1099011912359174291),(1586,1071958427885191337),(1587,1116971880478531599),(1588,76473487157030168680571050),(1589,995415378779332754),(1590,128103306305670),(1591,1139544861848338604),(1592,130307833036971),(1593,71937949244090909535092874),(1594,9335124487216131694765),(1595,1139539913509036205),(1596,8781492448434943377550),(1597,15772401839),(1598,833262149740863630),(1599,463924643527843887),(1600,118209245290631),(1601,1099011915781652655),(1602,13060808272824979218470),(1603,1116978479696125980),(1604,1117012564556595289),(1605,15503966383),(1606,8818512056613516525702),(1607,837755298839748666),(1608,71939572602610340723024042),(1609,7181393990),(1610,122060220375187),(1611,73450730043779953600913542),(1612,96217066496016),(1613,999917326521548935),(1614,968374534997622918),(1615,968374537145409671),(1616,8670987648018593210506),(1617,122058341269643),(1618,950362337122140307),(1619,134700644655253),(1620,1058473471284658342),(1621,1094495120471548039),(1622,828755250638954631),(1623,1139547611231781052),(1624,8486321992267675230262),(1625,247615514129579596624601300998),(1626,74961296945909645469466772),(1627,6789199049178161004692),(1628,102814606057614),(1629,8781708649256550097071),(1630,8670811983991209574535),(1631,995413179554291858),(1632,8781442908838773792903),(1633,6494042137350181625991),(1634,788223404620783751),(1635,100615448510488),(1636,1071953480082710663),(1637,981904030141407387),(1638,9334899236857427869728),(1639,9335115476167445512380),(1640,1067475718978773158),(1641,589330187723269991831885406374),(1642,8781704123665549222057),(1643,66527702081584),(1644,134705611301043),(1645,7969898747490334834833),(1646,7181393934),(1647,1139547610761617589),(1648,1139544860908757149),(1649,486447590205251631),(1650,1094503917571219657),(1651,9187550532427431927977),(1652,8228072111824878878862),(1653,9187528014429429596364),(1654,517972787932479526),(1655,828762946549137542),(1656,136349643120727),(1657,117657945710681),(1658,753681),(1659,103366643605651),(1660,128108541386920),(1661,136353804386393),(1662,1135035757280059467),(1663,8597218688323234226386),(1664,1053925882802675799),(1665,1089954680358510679),(1666,69521425955105635021537414),(1667,1071984816164249742),(1668,6899906527521399718022),(1669,968376736503939206),(1670,9335043388333347782801),(1671,846779546430816403),(1672,1044952773643403353),(1673,70730536080009972552138919),(1674,136904567341208),(1675,6936818041062713122950),(1676,9187573052623585460403),(1677,139100838101040),(1678,8375664084311025746090),(1679,9335043392731394293913),(1680,7969822201690302128264),(1681,6973684503214254375056),(1682,3959816221),(1683,112434676561689027270869044),(1684,84122774093878),(1685,56630687686673),(1686,119311374590104),(1687,122056059527303),(1688,73146875099735434166681735),(1689,589328978649876424613101191302),(1690,999919524135018579),(1691,15503909039),(1692,517972787999858726),(1693,67103426606783359226069127),(1694,8120557600),(1695,119860794843274),(1697,130857656164570),(1698,76473745663674069051441309),(1699,1135033558256771143),(1700,101167351849095),(1701,122058072891539),(1702,12683960352),(1703,1094498966211616915),(1704,133602945056915),(1705,9187577528183787217046),(1706,8781442908837834277003),(1707,9150657044280012767398),(1708,824252750187544710),(1709,1135043460975263849),(1710,122058140213395),(1711,122056327938187),(1712,122057536020619),(1713,1071953480082702475),(1715,122058072866969),(1716,828762948495360138),(1717,122057535963281),(1718,9298230999068712468650),(1719,1117025763930816617),(1720,1117021365884239977),(1721,76473561092627450245251228),(1722,4827778040735130712100415426609286),(1724,1116991675178483832),(1725,14698274955),(1726,122060488687755),(1728,10335928343),(1729,1035946125889290374),(1731,6789226075725204103318),(1733,968375087236792473),(1734,522480785270988887),(1735,1139541010403442861),(1736,76171477310752275358351477),(1737,465521978879489530049099808910),(1738,124806650757288),(1739,8412557571359201657000),(1741,66528238952504),(1742,1099011914909573335),(1744,68915671624569631903293594),(1745,1094478076094898346),(1746,1094477526137757831),(1747,68915671629080378624761991),(1748,247613398103517356856889974818),(1749,9335169527061367193780),(1750,1071952929991475335),(1751,1139547609755197624),(1752,8670987630975357599883),(1753,9298230999068712509610),(1755,968375087236792467),(1756,1040432681274720431),(1757,73448811145479500027363354),(1758,56631426211878),(1759,9298280542513306992820),(1760,1040449723772100783),(1761,517946396499173398),(1763,1121521114201645228),(1764,1139513522210095258),(1765,1004423126850265222),(1766,75264635254996223537774744),(1768,810742502202212376),(1769,1053941280395296874),(1770,824254950418882710),(1771,846779546028318867),(1772,1026919682631098536),(1773,1139547611231748280),(1774,69521278372129897467019322),(1776,1071953480081825831),(1777,6862873409089941487648),(1778,8043483057952845250653),(1779,5756041755717075517473),(1781,1035926881885814886),(1782,9150620988537844391975),(1783,1139544311555645621),(1784,122056126619783),(1785,4026916896),(1786,265742617134940179),(1787,5839069206),(1788,623987674079266906143974391953),(1789,3154460686),(1790,211690075019395083),(1791,16711983320),(1792,1053968762749509646),(1794,837769598330101899),(1795,1049431081818857606),(1796,1099011913835569335),(1797,9187550532425552830630),(1798,8744797145060078903469),(1800,8781442908838773768327),(1801,84672664158343),(1802,96217603448967),(1803,8781708628364822446255),(1804,9187577548526832779416),(1805,563013731068903457),(1806,94012271190066),(1807,122058408681629),(1808,68727262109756),(1809,8781438404139701903502),(1810,297140974715023048830978760738),(1811,8781492448434943303822),(1812,7896017208799139078230),(1813,15053106169082238533698),(1814,8781708649257690808459),(1815,8120770592),(1816,6863017558368784269427),(1817,9150548930941524869152),(1818,10847144907794660253719),(1819,74962182506741865060286606),(1820,8781474434036165386382),(1821,7896048723000072126550),(1822,122056328028307),(1823,8966117539901095764115),(1824,122057535996049),(1825,2103176550423162380330),(1826,8781708621766947094667),(1827,8781708649254805168267),(1828,8781690634858845749391),(1829,8389353504),(1831,122056327962763),(1832,1139547609419391129),(1833,76473745663672971553325268),(1834,9187573052624927580329),(1836,68726658187306),(1837,851985),(1838,963866537121988624),(1839,68727262240828),(1840,86321931640974),(1845,8966135553199758000274),(1846,15369650290),(1847,71937543393192842816315442),(1848,139095536541757),(1850,37781108826483879710154794),(1854,50033282474013),(1855,112434676557185976996626482),(1856,10884029392041627942946),(1857,1777696),(1858,136904768421920),(1859,1121497474164662304),(1861,6107537440),(1863,9187523509178923942041),(1864,8120926281),(1865,32989040082969),(1866,481918149437308975),(1868,9335174031210683621558),(1869,4026990639),(1870,517972787194454103),(1871,168799994745461830155495944966730982686754),(1872,3154460710),(1873,3154427918),(1874,1116992772810154000),(1876,884783),(1877,16617236436735065265426545372020670498),(1878,139103590629532),(1880,1135026962529230864),(1881,134702188167317),(1883,9335079425928473149594),(1884,15052993575241854238749),(1885,128657490935875),(1887,68915671624570731414888598),(1888,98410317701146),(1890,6752183897313234911246),(1891,7895895597313602699350),(1892,94011398602766),(1893,601704753445912548736354107530),(1895,6789217056979600720008),(1897,309515236398254127625273671714),(1898,1103507265045233832),(1899,6493961058811382947976),(1900,126457260597387),(1901,9335147005211651268781),(1902,9335174031210683146397),(1904,66524144853024),(1905,563009331076210741),(1906,9335079438573729325213),(1907,71939794188738999694475402),(1908,1040455773703315625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cba6a0c1151ab1 0x10d4243849b07ae 0x99e1338dd8965f 0x188a6acc65118dd) (w 0x17ac2c04d6584ea 0x2f7469d8bde9aef 0x35746a4890a9a77 0x4640c8819500ba)) (q (w 0x35fe6ae8bca9a93 0x356a271c4e31869 0x216a6c2c68f13ce 0x362625d8a7907ce) (w 0x243a6ccc2711ad9 0x6e26cfc1e70c3e 0x18846ab4db585a6 0x13744124dc583ea))) (q (q (w 0x373e30f8e16904b 0x36163478d851add 0x21526efc61f0bf1 0x4641914de989ba) (w 0x15602a82309c07 0x14a20ebc1c703ad 0x158c1ee423188f6 0x383e4ee8a7e8ac7)) (q (w 0x385e42d8cd710c1 0x35e2669ccd30525 0x20ca726c70f09ba 0x14ec4304825904a) (w 0xf7c0e9892c9caf 0x18fc61d85a69cc7 0x133c269845d07be 0x39961698db69877)))) (q (q (q (w 0x30ea733c2371bb1 0x300c4184c3b8aee 0x3912734c835105a 0x17146104e73811a) (w 0x13b444b8a0d0f46 0x6dc6b64c219b0a 0x19342518b169cef 0x11fc40182d70226)) (q (w 0xa541328412962f 0x39ee1a0878c9cf3 0x1e8a744c15f15f1 0xd043d3879f1806) (w 0x361667d83419b0a 0x1e32746c1a91931 0x3a340c98163034e 0x69c3c94e899d12))) (q (q (w 0x2cd41468a089d2f 0x161464188c10cfe 0x132433f428d85aa 0x132616a8a2f0b02) (w 0x26fe16a89bf1395 0x188a264c1630991 0x39ec2714c83885e 0x13240d38cc689c7)) (q (w 0x692264ce89137e 0x15b20d2ccfb0116 0x6946af8e7b931e 0x117425c41a599f6) (w 0x320c547853101da 0x33ec0d286c502ca 0x270c2714c838042 0x361426480211906))))) (q (q (q (q (w 0x35f40d24c839716 0x24c0cf41a5812a 0x138c0878d4b032a 0x13240108c83034a) (w 0x27020d2cd851716 0x1e82264c2d30226 0x1a1c2768a0d1606 0x242a1a0cc210682)) (q (w 0x1b142648119151e 0xd060d2834118f6 0xb5414681191381 0xd060d283410d8a) (w 0x270c08c8a651215 0x3545ee4687834a 0x4640ca81911d1a 0x6960d286870ae6))) (q (q (w 0x15ac5588b930f59 0xe1c54c8afb0e46 0x22643cd878b0f2a 0x13942748931141a) (w 0x6961a081a509da 0xd060828e8d0329 0x1d143a18c0311c5 0x24ec4de8b5e8d0f)) (q (w 0x226465186869133 0xd0244cc1a5020a 0x6942b9893b91fa 0x20fc57e48999132) (w 0x34f4000483f8fca 0x2706086890a937b 0x1f8441e8ab90e45 0x356c2e7860b0e6e)))) (q (q (q (w 0x18ac2c58d6f0b8a 0x26f42b582a30c5a 0x226400084e909ca 0x21ec6d48cd68e6f) (w 0x299c54c87e91082 0x13942c786830ca6 0x180c3f1483d89d2 0x213442785c50fc7)) (q (w 0x35bc3f1888094cb 0x1eb471581208fc7 0x362c19483c10e22 0x6cc1e58589056a) (w 0x11743f186390c7a 0x20f4532810d099e 0x13a426e84d71726 0x22140868c3a8243))) (q (q (w 0x48443f88891bd2 0x1cdc49d84d718f6 0x26fa1e5c1a51132 0xf2c362828d020a) (w 0x174343428d834a 0x4146a58191032a 0x39a41518d250caa 0xf2e1468001034a)) (q (w 0x1374010810d1619 0xa340d283cb09ae 0x19546a583408797 0x6941e585730342) (w 0x48663d81208cab 0x1a1e19380d71689 0x4841c386531c35 0x24b443f882d10f6)))))) (q (q (q (q (q (w 0x1a1c0e984d307be 0x8408684d7099e 0xa3432a81a509ba 0x393c3a141218796) (w 0x1cac3de877f1386 0x15cc1e5c1a10352 0x1caa32ac0010546 0x35aa388c96f0772)) (q (w 0x6a4388877f020a 0x19560d286550ae6 0x469e82a30795 0xc943d68a328797) (w 0x2a642c481d30e46 0x224444985a1125a 0x265a388cb930b8a 0x21e41c387378a72))) (q (q (w 0x1c423f1c82d10b6 0x13a427287e30682 0x43426b84d307be 0x218a388c4dd0042) (w 0x31ec38888851926 0x134c1ef88030796 0x8408684cf08f6 0x48432a84d709ba)) (q (w 0x24ca090c1a5051a 0x1bda0d2c3790742 0x24ec744428d82c6 0x195604581968797) (w 0x6960d2823d1265 0x1e34651811919f5 0x15cc2768cfb0992 0x1c461d18e1e8993)))) (q (q (q (w 0x13240d081a70f12 0xb4c0db44c98242 0x13223f1c37906ee 0x22460b1883d9ace) (w 0x20f444881051a11 0x4345fa44c98992 0x57c0a98746907b 0x2e2a44cc1631123)) (q (w 0x13742b9492d8232 0x24b408680211267 0x223c45a44c98992 0x132626481970116) (w 0x69c6b389c90ed1 0x1caa264c4c90352 0x24ee000892d8546 0x132449d8af90e85))) (q (q (w 0x6041d280108993 0x1040218b251a1a 0x359c3c64a6581ba 0x1374267802094cf) (w 0x3542b98a8f89ae 0x309c4854a99819a 0x20f43c64b0d82c2 0x4143c44b5f819a)) (q (w 0x69c0d0819502a2 0x2e4e264805d137a 0x24b43a1814f0f79 0x26f40008b930342) (w 0x4145c544c98992 0x132404a81971176 0x211c58287b4937b 0x2fd61238e2c9727))))) (q (q (q (q (w 0x15cc26e8c110041 0x26f64de805d02c6 0x361a601c4730c99 0xe841de80110652) (w 0x1f8c41e8dc906fe 0x236c3cb884b05a6 0xca47328cee9823 0x30443f1837f077a)) (q (w 0x30462b984dd09da 0x2a3c2698e630d0d 0x1e32610c1131006 0x8461089c19382) (w 0x15cc26b84dd09da 0xdfc318877e9843 0xef46f587bd0556 0xca41a28e7d0782))) (q (q (w 0x11f40f38db710b6 0x1a1c22e80cb01ae 0x840868803151e 0x15cc26b84dd112e) (w 0x30446108743105a 0x4864de84c90242 0xd5a318c1b706f9 0x33bc0df81c3023e)) (q (w 0x2d7c48548039382 0x225e2b984dd09da 0x270609089bd02be 0x27040908a99112d) (w 0x15542954121937a 0x1bdc0d38a66912f 0x26f609084c915f2 0x27060d081a70f11)))) (q (q (q (w 0x299e006834102a2 0xd06264834109c5 0x138e09d895d026d 0x6540f38093033e) (w 0x3340638d4b063e 0x25bc194834101a6 0x4844de8a6709ba 0x352c69d431f8992)) (q (w 0x309c4018b0d01aa 0x352c3de43418042 0xd0418f87430342 0x4844de8a670796) (w 0x267444141218992 0x249c1bf87c313f6 0xc7e151888b1be6 0x179473f86071679))) (q (q (w 0x92444388830aee 0xbac15a82d50446 0xdfc455837706f2 0x80443887ed1be6) (w 0x21cc18f86a5034a 0x2d5a18fc80910fa 0x22ac1b983290446 0x1d241698df306fe)) (q (w 0xc7e40482a3063e 0x3aaa1a0cb151115 0x15c424985c90b8e 0x21841b9c5730c5a) (w 0xe0c43888430fda 0xa8c4198df30702 0x167c13e43cb9012 0x220c4b084530bd2))))))) (q (q (q (q (q (q (w 0x1554296841b085e 0xa8c69287c30796 0x21f41a088331012 0x48418f88331012) (w 0xc7c57c8748863f 0x3684523431f8242 0x15c414881e7034a 0xa6c1558785011a)) (q (w 0x21cc1bc837f077e 0xc7e18f82430242 0xdfc1de83291271 0x48418f87490fc6) (w 0xe0c1c08372863f 0x21c442187ed077e 0x218418f883310fa 0x393c3c243418242))) (q (q (w 0x2c143e183410556 0x821a0c12110c2 0x106c0308a971176 0xef21b9c5330a5a) (w 0xdcc2b843cb9dc6 0x48418f887d0682 0xd0604a88ba863f 0x141c4f580170979)) (q (w 0x310454b857109b2 0x21842b9813307ce 0x1d2405988710fda 0x48443e8853063e) (w 0xb5c240864e8267 0x33ec03f8baa86e7 0x214c09985731882 0x48418f874910fa)))) (q (q (q (w 0x15cc26b83888267 0xc7c3a481330226 0x187c73941138242 0x2c140a887c28267) (w 0x484089816510c2 0x2c140a787c2863f 0x44c18f874910c2 0xc7c3a481610242)) (q (w 0x1d22089c1130242 0x1d2218fc15f02c6 0x1f0c3c28d4b1c9e 0x48408981a10352) (w 0xf4c24c8d048227 0x6cc31f41218912 0x118c4ab41b18362 0x4860908bde8713))) (q (q (w 0x1f8a264c43f0865 0x2564192459f9702 0x1d460dc87508fc7 0x236a404c40d07f9) (w 0x34c6a748039006 0x24e611d8ee6924f 0x1da24abc4a11481 0x22423b4c1a9034e)) (q (w 0x1d1a448c1630342 0x15dc50249598342 0x26f64ee855a92bb 0x35ca22fc46708bd) (w 0x85473349fb950e 0x300a523c2970532 0x11fc327466d8cda 0x10ac29442d785ae))))) (q (q (q (q (w 0x11e60b084788857 0x33bc193810506ad 0x70c0df81b50372 0x6ec56d8ad294cf) (w 0x11f44be4a8f8afa 0x10ae21589ee92fb 0x342c16a8163120d 0x20fe301883e920f)) (q (w 0x2bca4f7c16717a5 0x41c6b54a99822e 0x2016088880495a7 0x355a56dc1c11ced) (w 0x2b6a579c1b5037e 0xaac3154adb8376 0x2c361cb899695f3 0x192a4a7c1e1129d))) (q (q (w 0x26de34e89e1136e 0x215259ece5b0ee5 0x2c363da884f161a 0x4e409e82fb01d5) (w 0x22145c6886296af 0x2e0621f843096bf 0x134a5e9c99710b9 0xff4014c02d0052)) (q (w 0x46445d84d31807 0x30461c389969177 0x1e02610c1a90ef1 0xd7c4cb4c278352) (w 0x108430185e7171a 0x320e0d387a09877 0x2f5a651c38717a5 0x53c3e84cd7822e)))) (q (q (q (w 0x1dd40c880711a5e 0x341674b81a9020e 0x156a684cec11b75 0x262685c3d107a6) (w 0x6440ca81510052 0x2662b48769020e 0xa0a67accf50f0d 0x112c4de428383ba)) (q (w 0x383a4dec8af0afe 0xe1c6844d3b8aea 0x1e0615587809a9f 0x309a2b1c9350ac5) (w 0x2bea49ac5711822 0x16343f288831d22 0xe1c35886030d62 0x2f041fe4c119d76))) (q (q (w 0x30462998c109783 0xe3e1c781451a11 0x15b457386831605 0x134c601818e8d07) (w 0x357e2b48c03820e 0x1f8432ece910cb9 0x1714449865c9ae7 0x117428783c71ae6)) (q (w 0x1abc54e85691482 0x1e9232ec3870d62 0x34240d381411abe 0x26f432e83871c96) (w 0x197660885331a16 0x216c39883e31185 0x183432f88af037a 0x1ac435783cd0c02)))))) (q (q (q (q (q (w 0x17742998a9d15f6 0xe1c3eb88571072 0x183632e8c1110c2 0x63c32ec08b0eb5) (w 0x69c3d08107127e 0x1ac440286031c96 0x50449a8569070e 0x197e4de85331a9e)) (q (w 0x15a433588d501d1 0x1134541837f1372 0x14442ad814107b2 0x2014520845d0936) (w 0x342c2af85330ad2 0x2306c60d0cbe 0x33c3ee465f9916 0x4645e084d28d5f))) (q (q (w 0x37fc4dc47318ad2 0x1c162b487049127 0x133434c85ab0c91 0x14cc4de8ca2926b) (w 0xa4540493f8c1a 0x2fcc08384d307fa 0x111422685711842 0x14cc520849b0ab6)) (q (w 0x15a43068d0b127e 0x63c08387a68c1b 0x33d42b8808b034e 0x201438288e302a2) (w 0x15a430685330abe 0x1e9c0a08c02927f 0x14cc2b881a70a22 0x218c6858a4108ba)))) (q (q (q (w 0x18362b4893f0c1a 0x183249fca431299 0x1a44324460d950a 0x290e21089fe9373) (w 0x2a064a68b730f7d 0x2014267811917b1 0x276e1f989da9507 0x4640b68ed909a5)) (q (w 0x28643d048bb9176 0x14cc50cc94d1106 0x1e646448a54953b 0x2a744a68c8295f7) (w 0x197254ec53315f6 0x2c94613818f07e6 0x2534288886b0282 0x117457f465d8a66))) (q (q (w 0x320a57fc4211502 0x2a0457f845d163e 0x2bfe0d087b69503 0x2a0629985711502) (w 0x15c41f88ac71905 0x14cc4a6886b164a 0x155c2b1845d0ab2 0x2b1c57d45638ab2)) (q (w 0x158c42c8b2507e2 0x183454085590a66 0x134c32e8a3087e3 0x20143068a9d020e) (w 0x1604541845d1502 0x2a21f8c35907e2 0x1f64610817b0116 0x10341f9857111c2))))) (q (q (q (q (w 0x2c945638107118e 0x15641f8885915f6 0x183429988051502 0x374080813882f7) (w 0x5ee2b4817a8203 0x15fc22589910ab9 0xf443b843f1915e 0x165c16d864a8ac7)) (q (w 0x1cc459281cf0b22 0x189c546862c8cbb 0x3a442b685c509ca 0x1f0c3dc87b30f7a) (w 0x157421b8aff16e6 0x158c520845d0936 0x1774352853307e2 0x1cc6306817b1462))) (q (q (w 0x165445788050cb9 0x4e43c6465d964a 0x64420683f302e6 0x2647278c0109a6) (w 0x1cc432e8805034e 0x5ec63d860d1462 0x134a04cc56906b2 0x5ee08c86c50b5e)) (q (w 0x301426982f908ed 0x232c48b866d0b56 0x278434c88ff02f6 0x192a0bdc8050cce) (w 0x5ec2c088bb1196 0x158c47f8667100a 0x5ee306809906b2 0x33fc325847f0fb9)))) (q (q (q (w 0x2c942e98c150b02 0x37fc47f835902f6 0x183404c86670d32 0x1b142f5865a82f7) (w 0x11de08c851d06a6 0x29ec33385631125 0x305456384768b57 0x16ac2ac8b250816)) (q (w 0x27846ff88ff02f6 0x183404c86670d32 0x289204cca850ad2 0x15a463d417b89ae) (w 0x25343288bc28817 0x383a23bc42115ce 0x242a2d5c4cd0b66 0x37ca2d7c119120e))) (q (q (w 0x7743b945eb872e 0x254034460d8efe 0xb4411b87ea8cbb 0x1cc64d48ae28cdb) (w 0xdda3b8c56915a5 0x2e92336c3790cda 0x135c59147b383ee 0x20bc618856f129a)) (q (w 0x1f7645b8a5a8f73 0x20160fc811b1395 0x22be22e88df1539 0x352245dc15311bd) (w 0x34ec52148c78ad2 0x20bc41a894d08ba 0x2b140c948cb8a66 0x2adc0bc839f06fa)))))))) (q (q (q (q (q (q (q (w 0x34dc36285ab0c8e 0x16ae04c855f1196 0x1284470c8bb0a05 0x157c4658d0b0b56) (w 0x1e322d5c5690132 0x1da40d389079c9e 0x238445d87051432 0x29fc22e847f0ad2)) (q (w 0x232c68585ab13ba 0x16ae2af80990a66 0x365232ec1530cb9 0x7ac7054705873e) (w 0x6dc1ba48cb8c42 0x26a439888b702ae 0x23863108ce68e63 0x28664178a431069))) (q (q (w 0x296e0dd815901d1 0xfbc52d81571739 0x16444ec844d09f2 0x15d450c8aad15ae) (w 0x296e04c855f0b56 0x286452d8647156d 0x15a404c855f0aea 0x191c55184cc94b7)) (q (w 0x64c03f8ac506fa 0x2a062ba80991432 0xb546e381ef0641 0x29842b48a809507) (w 0x286452d839f02f2 0x14cc04c855f0aea 0xa8c4ce4a199a6e 0x20bc41a800114b7)))) (q (q (q (w 0xefa540ce1f14c3 0x2a361518a858ed2 0x2b141be88b71c9e 0xdfc00088bb0326) (w 0x17542de4a9d873e 0x1c1fb800b17a2 0x2a040bc839f153a 0x15a45308bbf07b2)) (q (w 0x13144dc85b89503 0xa0225fc6c3097e 0xa8c2ea85bd03a6 0x1f7403f84c7001e) (w 0x12fc5df81930322 0x7c42de44c58002 0x13141fb800b0baa 0x12fc70f8179073e))) (q (q (w 0xf645308bbf1502 0x34dc50c89dd0ab6 0x7c62af80990b56 0x218c299868310c1) (w 0x54c33644bf90ba 0x216439883f71196 0xfdc1bf8bd287ef 0xfdc75487fc87ef)) (q (w 0x209c42e8603097e 0x26429981f110c6 0x253441741f18abe 0x54c5bd43f78a66) (w 0x13160a98c9a897f 0x5e445744c78ad2 0x11741fb84c70e62 0x277404c855f14fe))))) (q (q (q (q (w 0x2c820bcc1f10b02 0x7c40bc83f78c46 0x2184371885a82f3 0x7c40bc886310ba) (w 0x20bc299847682f3 0x90c0db4477906a 0x16ae121865c898f 0x16ac45b8bfd0c61)) (q (w 0x11345c08153098a 0x11dc2c089dd0ab6 0x15a42af81f10132 0x20021fbc1f107ee) (w 0x20e42b68b030b8e 0x156c21b860310ae 0x1a044ee862f0a66 0xfdc42d885d10c6))) (q (q (w 0x5e60f8858102f2 0x3a5c6f141f18816 0x26f4496882c87ef 0x7c4000883302f2) (w 0xdfc62441f18132 0x2452205c3bd0536 0x255a21bc44b087e 0x17d433f44778936)) (q (w 0x13161bb837d0736 0x292425fc029097d 0x290426286470bfa 0x54c45d86c50a06) (w 0x156c225843f08ee 0x342c0f8855f08ee 0x7c62b48179137a 0x131624d84a71c11)))) (q (q (q (w 0x2642998d050ae1 0x12fc0db45038abe 0x11fc32085fd0492 0x2a1225fca411126) (w 0x45c0dd8e4f111e 0x25242fe837f0322 0x37ea2d5c15306f2 0x16ac1118bb500fe)) (q (w 0x157c25f84f90002 0x10dc21f844b03e2 0x26f423b855b0a06 0x37320bcc1791a16) (w 0x126c25383ef13c2 0x5e62b4817883e3 0x2c7a21fc1a10f71 0x10fc3d88559113a))) (q (q (w 0x20cc4a683f708ba 0xfde417882b0a66 0x10fe4178581127d 0x5ee3d881a102f5) (w 0x129e2998a0b0f61 0x156459289d912c5 0xfdc333843f094e 0x209c41581790a66)) (q (w 0xa8c31643f78132 0x20cc63d893a887f 0xfdc04c8a7b105a 0x5ec44944bf8ad2) (w 0x15c20bdc6670ac6 0x365447f834f1d2e 0x2c9476e89d913be 0x20ac299817b0ab2)))))) (q (q (q (q (q (w 0x12fc74c851d0cce 0x5ee0bc809907ee 0x197a281c2231409 0x6422afc5691dc2) (w 0x2e340a086b51436 0x16ae299894d08ba 0x16ac320c1a10f7d 0x157e2b483330abe)) (q (w 0x1eda32eca0b0f85 0x14cc32e855f1416 0x1eba2afc17b02f2 0x14cc2af865d9416) (w 0x41c5ee81948abf 0x25342d5845d12be 0x2bfc2b486410a66 0x5ec2af81790ae2))) (q (q (w 0x157e299865d0a66 0x1e722d5c3f102f1 0x102c1e0465d91aa 0xa040ee87ae8817) (w 0x1ef43c488d300fe 0x415181a1034e 0x16ac518856918f6 0x1c440bc455f8abe)) (q (w 0x157e2b4817b0abe 0x64232fc2150481 0x301c44986839582 0x322c2c089910c92) (w 0x157c2b1866702f6 0x1a0c4db46b582f2 0x7c2341c649180e 0x23c0df41f18942)))) (q (q (q (w 0xac410d80ab0116 0x2ae2d48d951bb6 0xac626b819f0add 0x199c2d480ab0d32) (w 0x1b1455486830c46 0xe841ce86b50a66 0x11342228667180a 0x157c0bd81f10aba)) (q (w 0x92c60240ab82f2 0x5ec2c08477122e 0x158c0bc855f0cce 0x92e6ca84a883e3) (w 0x24d424d8c050742 0x23fc4f0834f03e2 0x5ec05584f91bfe 0x15a40bc855f0cce))) (q (q (w 0x2c605882b08157 0x11342228533043e 0x376c10d80b083e3 0x1114299865f03e2) (w 0x278427c855d089a 0x30141ce83a11b2a 0x5ec2d5856308ee 0x5e433380ab0a3a)) (q (w 0x5f2055c5690abe 0x276c09481b902b2 0x312401f40b1982a 0x26dc16c80b10d86) (w 0x31c42c08273122e 0x174c6a28c6f1622 0xe8c47c89d90d32 0x31846ca40b18cce))))) (q (q (q (q (w 0x2c428e86130be2 0x199c2ac8d4513be 0x11a41d188f9164a 0x157c05585590aae) (w 0x129a055c17902f6 0x18c6d140b18132 0x20142d741299696 0x200a0acc0ab097e)) (q (w 0x284464f87630252 0x12b40ac85810c46 0x2ac25f86c505aa 0x2a3c2d98bde82b3) (w 0x2c5c23f80ff05ae 0x1b140ac8009001a 0x26fa07fc5690156 0x10dc08c89cb18a2))) (q (q (w 0x5e426283f10aba 0x3fe05584bf01fe 0x3fc1d181531695 0x15a40bc80ab097e) (w 0x277c268852681ff 0x156476e8b2513b2 0xfdc058882b0cce 0x5e407f80ab0132)) (q (w 0xe845418d948133 0x20140dd8129073a 0x199c704847f187a 0x23fc56083228163) (w 0x2c42c08edb1b8e 0x199c61e82d51c12 0x5e405580ff0132 0x365c63083228133)))) (q (q (q (w 0x319419240ab949a 0x2ae36180ab03ce 0x12f2058c3231039 0xac0ff40ff87ce) (w 0x1084700884e82b3 0x216c620884682f3 0x18ac12f848a82f7 0x1ac0bf41f18c5a)) (q (w 0x139c27587228563 0xfc617e835285af 0x21fbc6210001 0xef4194829b1426) (w 0x15f2234c3bf1be6 0x1ecc1498c5d0476 0x16f223bc621055a 0x129e2ea8b6b13ae))) (q (q (w 0x12a62b8843b0c55 0x176225fc9b30c51 0xc0c70c44c5982a 0x3a40c1817d068e) (w 0x1b5c55c83ca81d3 0x82c24543cb9c56 0x1aa435f88888abf 0x16ae299837f0c02)) (q (w 0x16be0c8814f0e89 0xeea2d9c0711a5e 0x1b4c0de832b0702 0x7540ed82250452) (w 0x1e0a2dec28104fe 0x6843e081a90b66 0x1d12341c1a70f46 0x1ad607e81031c9e))))))) (q (q (q (q (q (q (w 0x1e8c3e087830d06 0x1a0e0d381a10352 0x1b8e08180fd0e89 0x2a23dbc4a5110d) (w 0x58c5c7417782ee 0x16ce35a85b28f73 0xd9a35ac00d1aa9 0x5440bf48018446)) (q (w 0x9144c1480380d6 0x105c02348058c3e 0x20e61158368808f 0x223e0d3803f0f45) (w 0x340c26e8e51110d 0x146c21948af89ae 0x2c3c48a84370ece 0x1b0c3098b53025a))) (q (q (w 0x146e0688434825b 0xc8c0f982d30369 0x260c0074767864a 0x64a469c24318f2) (w 0x74c5f048d58d86 0x24d61a28322922b 0x1b0c18a83ad0979 0x24ee2318514875b)) (q (w 0x1a7449fc2f90d79 0x2d5438749578cea 0x3acc09d49638042 0x3c0058d749323) (w 0xd441a78dd8936f 0x26f66308b589373 0x1a624dfc2bf0629 0x58c0d249df99fe)))) (q (q (q (w 0x284e23184bc9417 0x11e61ee854f08f1 0x286600481151689 0x1f1a50dcc610d39) (w 0xf023e3c34b03ce 0x14fc1c748b39166 0x1b9c68385ba871f 0x388a524c6c31aae)) (q (w 0x1b0c38a4a4d8476 0x5e60bc84548e2b 0x298618082f30c99 0x1e6361823b00f1) (w 0x6761df819d1cb9 0x236a53fc2a1077d 0xfc6978e4f11fa 0x345c1cd88d29503))) (q (q (w 0x634730810311b6 0x54c38080930d86 0x1ed40d387971502 0x1c0642580210342) (w 0x1c0638081a90eed 0x7a541c1530041 0x14e442a4a859ace 0x60c57a83a3108e)) (q (w 0x1c042b84a8f8a66 0x236c02b8061151e 0x23f40c881930206 0xd5202bca83150a) (w 0x29f2541c69505fa 0x3a0c09f4a7d873e 0x83c12188db01ba 0x1c0414b82951c22))))) (q (q (q (q (w 0x38a4361801f0082 0x5fa542c1c7007e 0x24c5424a8f81ba 0x15e00f80571502) (w 0x26a47308ec70319 0x29f40a98a810126 0x2d3a02bc01f00ae 0xe8465749a985f2)) (q (w 0x2a06300860310aa 0x2a163808a330d39 0x2a0442a8cdf0e1d 0xfea540c6010c06) (w 0xfc2804a9d805a 0x1a641f886a09553 0xb445b6837487e3 0x15fc4278a810aea))) (q (q (w 0x2ab600f81c7177e 0x414d8b6d0525 0x16a42d68df3077e 0x2a04556837f1352) (w 0x2efc2ba857f109e 0x16a6380801f038e 0x1ab4195854b0ffd 0xefc15489f3161a)) (q (w 0x94c1d087b510aa 0x21243878a7d1502 0x1a0431787010fa6 0x2f122a5c84f06fe) (w 0xefc14d85e50446 0x2a7452347ff8c06 0x215448f8ddb0812 0x7ac46585750ffe)))) (q (q (q (w 0x213c2a585d511c2 0x18841bf884b0e02 0x91403c8d6c8a97 0x322c2a5857f1d32) (w 0x16a400f88110c42 0x1e6380837f01e2 0x3c642a866718dd 0xa8c1e083291d09)) (q (w 0x17922a5c5d50e02 0xe4c1ca89ff00aa 0x410086030ffe 0x2384427857501e2) (w 0x21242a580011caa 0x7c0e283590e02 0x19a4675405580f2 0x8fc2148b430e2a))) (q (q (w 0x3c62bf8a7b0c3a 0xe5647f8b371c31 0xd4a2a5c6671096 0x112c2a58a85166e) (w 0x2154333859b195e 0xa8c078884f14b6 0x1e4425801f0ff6 0x3c62d480550e1e)) (q (w 0x213c2a5c99d10a9 0x9b448c8715995e 0x375c11b8ae50536 0x1c3c07886210cda) (w 0x212c2d4807900aa 0x1c044b64055803e 0x1c041bf8e3280f3 0x1ecc39840f180aa)))))) (q (q (q (q (q (w 0x43bb87b50c42 0x23bc15182ab13e6 0xa6c02a801f0e02 0x154429807901e2) (w 0x314a03cc8551022 0x1a345ce80cd018e 0x1ecc3288041036e 0x1ddc4518c6f0e1e)) (q (w 0xaac31082370486 0x3b844b680010536 0x2a8c2df40f18e02 0x2f1414c821900fe) (w 0x3c22d4c1eb0c42 0x33ec1de840b06fe 0x214c38086210ae6 0x3c477087fa81e3))) (q (q (w 0x2044380807911de 0x1e602a8853003e 0x3c6380803f1715 0x2aac06a85230909) (w 0xb4439e83770c9e 0x29ec02a80f08a47 0x9b46e7405580f2 0x2d9c5e240f184e2)) (q (w 0x2464078870f03d6 0x18742918055048a 0x7c03c857f14f6 0x1e6477840a80ab) (w 0x1c041228d6d0a3a 0xf023ffc6c3003e 0x152a4f9c70111de 0xa6c10a89f30482)))) (q (q (q (w 0x28541e585708483 0x1f4c424899d054a 0x180c1008701106e 0x1ffc427884d10aa) (w 0xa4a2a5c055038a 0x31bc1b58c65167e 0xdae0e28667122e 0x35624f9c2ab13e5)) (q (w 0x17141de868b06fe 0x152c1b5885311de 0x7143ff884f0482 0x1b0c02a884d0e02) (w 0x1c0403c4241803e 0x148c120870f046e 0xa4a1b5c01f0d86 0x1c520acc29502b2))) (q (q (w 0xa6c134826d0bf2 0x1c3c11b836b02b2 0x15400f85230482 0x392c42a42418d86) (w 0x149466c88470bde 0x9a4379866d06ea 0x914361884b0e02 0xdd21b5c01f0b02)) (q (w 0x91438082d113e2 0xdac3874525803e 0x190c0c48b8686d7 0x8644f988a50d36) (w 0x1ddc1b58c65041a 0x1b0c14d85251c52 0x1541208581048a 0x14fc6dd436b803e))))) (q (q (q (q (w 0x2e1c0a08169108e 0x9143618c4906fe 0x5a471d87b482d3 0x214c4758643170e) (w 0x15d442685a30b8a 0x1604122829303a6 0x2cfc03c41698d86 0x83c380816910aa)) (q (w 0xdac0ac829303d2 0x7c1208581048a 0x311203cc0550d86 0x1c046a641698546) (w 0x387c4f78b928483 0x2a941208797007e 0x20443fd82a30e02 0x35c16f436b803e))) (q (q (w 0xb9c05c86d08a4b 0xa941de830f0626 0xca42a5c3c10552 0x204438087d31092) (w 0x102a2d1c01f06b2 0x152a2f7c2450c3e 0xd6438087d31092 0x1b463808e828a97)) (q (w 0x23fc3508b2710a9 0x1b1430f884f0da2 0x1e42d1854b11de 0x7c1b5881110a2) (w 0x1a74504870e8a97 0x168e6b685831452 0x5642fc85ad0d41 0x2d6413482710526)))) (q (q (q (w 0x187c2d181cb038a 0xca400f836b048a 0x2044198879711de 0x1ab41d984be8b47) (w 0x213c301869d0ca2 0x215447783290b46 0x12fe368854b0c5e 0x258c6768a291099)) (q (w 0x1afc3ac83a1111a 0x18b4300825d0f5a 0x13bc20284010c4e 0x14cc2a185470ae6) (w 0x20dc3e98849003e 0x1a9419583330e02 0x1e5c2a584bf0da2 0x15c447788110662))) (q (q (w 0x396a12ec7b50e02 0x97402b87771366 0x23bc19887970da2 0x145212ec8110652) (w 0x211c2108a050c6e 0xdd40a0822302ce 0x213c18782b506ee 0x1c041de85ef06fe)) (q (w 0x20441b5854b04ba 0x1524586425d803e 0x39fa25fc7b510aa 0x28a4428884d0aee) (w 0xe74368870f11fe 0x15c25f86a50742 0x1eb43cb87770ec2 0xccc19583070556))))))))) (q (q (q (q (q (q (q (q (w 0xefc19488ef0662 0x212400f837f077a 0x97440887010fa6 0x2a7414b45438bba) (w 0x18843a085c11c52 0x21442bb884d1ca2 0x33322a3c5dd0afa 0x7c3808b590446)) (q (w 0x72c33a8c6e8a97 0xdac2a3854a8bdf 0x17bc368825d03a6 0x147c33645478bba) (w 0x11b41a88c63090a 0x166c33385810c92 0x1b442a3805511fe 0x7c2ee836b1096))) (q (q (w 0x1b5c75c857080ab 0xaa415284e90722 0x23bc4b68573077a 0x20dc3e9884910a6) (w 0x15ca274c8110e02 0x15c475c854789d6 0xaa415283910dae 0x1e5c1988aa5077a)) (q (w 0x1f4c42484e900aa 0x150c4088701106e 0xe46049818c80ab 0xb9c18880ed02a6) (w 0xef415482a50732 0x15c3cb8331154a 0x1f4c42480550f6a 0xdac1ac88110e02)))) (q (q (q (w 0x2de202ac6a5003e 0x1c0402a87770556 0xaac4ce40558a86 0x15c42a383ca89d3) (w 0x1e5c55282a9054a 0x180c274877700ae 0x212402a8855097e 0x204438088370fa6)) (q (w 0x6743da40558bba 0x376c5ac837f0746 0x2d544b182150432 0xa4c14d88a516a6) (w 0x9740e9801f048a 0xdac02a884f0c3e 0x168c26b8a3e80af 0x159c42388550e02))) (q (q (w 0x213c30f86c500f2 0x1c041e0836b00aa 0x7c12282930536 0x213c30f825d03a6) (w 0x275a0cec36b00aa 0x174c65486a107ea 0x4b468e8daf07ba 0x74c122884b0b06)) (q (w 0x67402b843704ba 0x7c1b58055109e 0x36c428c84c8825b 0x187c122812d0bfe) (w 0xdac00f8055109e 0x67402b825d03a6 0x213c1b58c7b00f2 0x25b4408405780aa))))) (q (q (q (q (w 0x74c12282930536 0x15c429861f04ba 0x1c041b58055109e 0x32fc326401f803e) (w 0x318c0e382d10cda 0x15e21085e680ab 0x126c28f80d50909 0xdd4122858080f3)) (q (w 0xe7c1cd8c42825b 0x97623187ee833b 0xdae26c84db0e45 0x7fa1e5c4df0ae5) (w 0xefa1fac2991306 0x2e0c0c844378556 0x13a66948190897f 0x12da28cc3870d61))) (q (q (w 0x15fc39345439402 0x1b0c31081128a8f 0xa6404682b28a97 0xccc419408d80be) (w 0x1b4615f83688b47 0x146435684970cc1 0xe8c5644715870e 0x1d66084883c8e83)) (q (w 0x267a3bbc03f17e5 0x1ed609b813b082e 0x311a3e9c3a3156d 0xd1447342498492) (w 0x187c65d47ef8692 0x15bc69a84b88fff 0x20f61f38a129023 0x1ff2427c1151b69)))) (q (q (q (w 0x1fee40387fb14f2 0x1ff651189230971 0x22363fe8701077d 0x18ec31e85771245) (w 0x344444648eb9a06 0x1402477c29b0432 0x1a6c11084a3082e 0xf5c37d42218d42)) (q (w 0x105e3488aa91c32 0x128e3fd82a31119 0x2ddc00088eb0481 0x105c34e86510946) (w 0xdfc47782210bae 0x9062e1843e8443 0x346a20bcd110002 0x88420b87fb0546))) (q (q (w 0x15f400386c318ba 0x105e38085728443 0x884505443f8ffa 0x34442e18b03152a) (w 0x234c62e843f16ee 0x1c07686c30316 0x15f40b181050232 0x2ddc5818a948443)) (q (w 0x128e0d383ca887f 0x170c4fb843f1cf5 0x282c3f58dbf047a 0x1c3628623094e) (w 0x8842be81050232 0xb2418c831d109e 0x88437b82b505aa 0xc6416482d5056a)))))) (q (q (q (q (q (w 0x8864278163063a 0xf6c2c985010d3d 0xc6411083d50b2e 0x2a32110c1050232) (w 0x37ca11ec24906fe 0x170c68842c98e02 0x223c5f98a790c5a 0x8f41648df31392)) (q (w 0xdfc0b180010546 0xb5411087650492 0x46418e831901da 0x64a110c84f020a) (w 0x58c11085671852 0x213c16982d50232 0x8f62168b5a8443 0xb2649b834d1a29))) (q (q (w 0x262169c2451bbd 0x1f9a216c6c30c6a 0x10fe4ee86490a2e 0x3762253c2cd1269) (w 0x365228bc20f1296 0x371c0f785ad0676 0x1c60f8c728baf 0x188e0fa862118ba)) (q (w 0x272a31ac2210649 0x2b42348c0330062 0x365448047fb8056 0x273c13185170ffb) (w 0x145e17c820f05aa 0x213e6d18cf7036d 0xc8c19385171695 0x72c634451785aa)))) (q (q (q (w 0x23ae26e889e911b 0xc82477c38d1a0d 0x4540cb46358c6a 0x18d2480c167012e) (w 0x99a0f6c1ed0696 0x1ff46ec42678b2a 0x248e5dd875a8ffb 0x8c24b1c61f17e9)) (q (w 0x199c32442318aca 0x267e2b38af48c93 0x10fa4bec56512f9 0xd14165442d885a) (w 0x10fe31087b28597 0x27ba3d9c88f0d05 0x15a44d7488f8ace 0x213e094884e935f))) (q (q (w 0x276a4d9c6211765 0x3c416949db87a2 0x277647c8cce81e3 0x1bb24e1c0091385) (w 0x58c46946ed835e 0xf261e4845e91a7 0xa5222fc1c51cf1 0x44a4f7c2450c3e)) (q (w 0xf544ed49f38d02 0x27de1a38ab293b7 0x11e2469c09511a5 0xab422f44798ace) (w 0x284e2ea858088bf 0x365253ec0ed0971 0x1af4540c3a1073a 0x2a3615a8e6a950b))))) (q (q (q (q (w 0x1ae254ec9eb08a9 0x165c2ca886f0132 0x5e60bc817a9553 0x10c20bdc6c3101d) (w 0x1abc3264431887a 0x1abe26f8a3e887b 0x137c54a85390f31 0x203e25685730ae2)) (q (w 0x2aae650896b1009 0x31dc2a38e050cfd 0x5ec6e2823b01e2 0x186c54d4aad8afe) (w 0x25ac6d982948c37 0x9be137818092d7 0x2f12559c3a30e61 0x1afa4d9c9b30432))) (q (q (w 0x1e1a55bc3a11b1e 0x562560c7751562 0x1b0c0bd8ac98476 0x1b0c4b5872695a3) (w 0x298e1068a6292d7 0x1b0c5d782390531 0x2b5e67e886295a7 0x9c43f54ae388aa)) (q (w 0x2bd648b859b13aa 0x2032459c2ab1165 0x9c44ea45a38b46 0xccc5a64afb8b36) (w 0xabc3618cc0961b 0x2c4644e8100961f 0x79c6cf82151669 0x940118296962f)))) (q (q (q (w 0xe5c41a4b238d86 0x3382492c9250f62 0x30cc2984b278cde 0x99c2ff4b438a5a) (w 0x22a467745f78bee 0x22225a5c3450596 0xd9c1b48387057e 0x19ac53a8428969f)) (q (w 0x3340dd864e96ab 0x10bc267852b17ae 0x15a4118847b14a6 0x40c04b803494a7) (w 0x2d9e01c813896b7 0x114c21c83c70e59 0x236123808c8873 0x64c08181650385))) (q (q (w 0x1bb25b6c567032a 0xd941b1805104aa 0x2dce1948e0284ab 0x4a6094824f1b45) (w 0x246048803902b5 0xdd2127cc410efd 0xe7416888a30e3e 0x4f417d81388e3f)) (q (w 0x2dee03084c896f3 0x27825c5c4c90bf5 0x8ac1b34b8f8cce 0x261c4ba8c089727) (w 0x2e965c7824a92eb 0x1e7a5d9ce5b0f05 0x2ed63cc87a312d2 0x24fa574cae90f85))))))) (q (q (q (q (q (q (w 0xfc6b3493f85fa 0x2f0e0d487849783 0x325a5e8c18d0126 0x3afa5e9c0090ad2) (w 0x3ec3674be19baa 0x3ee195832f172a 0xa0e11480850505 0x92a5cac0f51be9)) (q (w 0x23fc5c78dff05f2 0x15fc493424b8b36 0x11cc27984ce97eb 0x257c5454c038ad2) (w 0x155c1714a8b8f4a 0x8ac73a8e9485c7 0x6843c44c07870e 0x20bc2bb882c9823))) (q (q (w 0x30a6658881a982b 0x317a618c22b114d 0x22dc5c34c338c3a 0x92e57d824a987b) (w 0x381a1cac6670729 0x37409c4c47843e 0x2ea467283dc9893 0x314629c84a49753)) (q (w 0x129238cc0390e31 0x40c0c74c538a66 0x37c450b4c5f811e 0x4e2634c1550ace) (w 0x36344244c718932 0x163c2c4885710da 0x28e051817c9913 0x3b3a64bc0091a61)))) (q (q (q (w 0x127c6384c9b868a 0x61413986c098e3 0x34428b4273874e 0xb544f28e6b01aa) (w 0x328e2f886ba93cb 0x38da4d2c1c71349 0x355a60fcc1f03ee 0x325a654c5bb043a)) (q (w 0x36642fc41098212 0x24bc3b1864c9963 0x19560a886548ec7 0x32ee0a8814f0e91) (w 0x345c46982431731 0x13c42398a409733 0x24ba278c56907a6 0x199c324864b08fe))) (q (q (w 0x32fe155878688ff 0x1a7a23fc47f0b35 0xbc4297443d887a 0x333e04b81ba999b) (w 0xc41218ad918b9 0x2b6631085c10532 0x33660dd8097175d 0x35a41938a631999)) (q (w 0x2b2c0c64ccd850a 0x3252565c0970206 0x15a45fb4c958ad2 0x6cc50287e497ef) (w 0x2c8400f4cdf835e 0x1c563b087149643 0x179422187ad0c66 0xe1c72f86030716))))) (q (q (q (q (w 0x1c563d687148c67 0x12ea2f0c5e108a5 0x11ac3698457002e 0x18fc4ff8507017e) (w 0x1c8c20184050bc2 0x125c43888430fda 0x180c28c83871cbe 0x2fe39d8833045e)) (q (w 0xf3438185770915 0x1c543d68519017e 0xa940de88330c06 0x2c0c43882a90fda) (w 0x18cc38a82bf130e 0xe1c43887ed133a 0x2fe41988830c06 0xf36076814117a1))) (q (q (w 0x25845a6831106ca 0x2fc1c5832b056e 0x1e9205fc833070e 0xefc5e881a301fa) (w 0x68e04b80950e92 0x187c6588db31b9d 0x7dc6d6438b848a 0x11ae11987a28807)) (q (w 0x37cc40385ab1d51 0x11ac3d181a7100e 0x3a2c16b857288d7 0xa7c19e83c085af) (w 0x122e37185ae853f 0x16ae235803f0b65 0xe5c4188e1f0f81 0x11ac01f837f070e)))) (q (q (q (w 0x16ac53f8782872f 0xe5e1cb87b3100e 0x1ecc1cb8af10f81 0x201c3d98df2872f) (w 0xe5c4c5888888d7 0x3aa4299846b06fe 0xe5e40387b30ae2 0x3584245446b98f6)) (q (w 0x32f2245c3971836 0x340c2b945ab812e 0x1b8c341811710a2 0x22b472087828b5f) (w 0x57c08888511a06 0x1b8c3d185af0e8a 0x21bc5cc45af872e 0x16ce0b18007072e))) (q (q (w 0x266c1be82210225 0x3400385b30c42 0xe5c2d7824302c6 0x1d14066851a8b5f) (w 0x16ce1a78e8e8a37 0x9146308a090d35 0x18ce1228a088bc3 0x2c239dc38706cd)) (q (w 0xca415a80ed0612 0xc261a683228163 0x24c50b82d710bd 0xf0415587ad0f06) (w 0x21b442087e90662 0x1ece1ac892b072e 0xdac73887ad0c55 0x217c2b985711d16)))))) (q (q (q (q (q (w 0x122c2b4856710a2 0x201e43688410fd2 0x222449587b30f46 0xf023d9c3590e76) (w 0x2c445c88ad8552 0xda058c86d0172 0x494091885109c2 0x2cc00180b5182e)) (q (w 0x1e0c0de88b90db2 0x1fa41d982ab0552 0xe40e82e710da 0x46406080ff10a1) (w 0xca419e83231172 0x1e8c05880030782 0x20741c1892b100e 0xd6443682e70f66))) (q (q (w 0x1cec444887b056a 0x217a001c36906ce 0x115a01bc56711ba 0x28cc35040b18966) (w 0x2c60588572816b 0xe5c15682af0a41 0x3fe17888f08183 0x2d2091c10517d9)) (q (w 0x170c2b9888709ae 0x2ecc15581a9116a 0x28d43d141258136 0xcf62b488511a06) (w 0xc45783b71a35 0x33040fb888912f6 0xd9c3a2837f070e 0x6343e08141029e)))) (q (q (q (w 0x88c3718831006e 0xa5414b813313de 0xcf42b4885110de 0x1e0c1cb8093149a) (w 0x2dc201bc6c3024a 0x2144361887b0b06 0xa6c31586010ad2 0x16cc3db44e1806e)) (q (w 0x1d14401823d0a66 0x21444378e6101c2 0x30419e80930ad2 0x18b42e181250f06) (w 0xa1414d862b0c02 0x13841cb81f7006e 0x4dc32d8b4e847b 0x63440e80390282))) (q (q (w 0x2d2c3a282231062 0x23414c88a50dc6 0x1f0473080e1047a 0x304315860111ba) (w 0x293401b829b055e 0xe5c049885f0d86 0x159c0928783067a 0x136429a856c806f)) (q (w 0x28140e8874b0e42 0x181414d82950446 0x16e42e186270c5a 0x324c43d83df07c2) (w 0xdc2be88810ede 0x214409287830126 0x1b0c2b3856910be 0xde1cb886d1082))))) (q (q (q (q (w 0x142c22a408d88d6 0x16642368a1c8183 0x10846498b1d07be 0x221c3ea871b0a0a) (w 0x340c27684eb10a2 0x234440848b0f46 0x14dc29d88890f82 0x135c43688410a72)) (q (w 0x1a0c2b985710926 0x88c148408d806e 0x20c43a280030066 0x1a0c1cb899f02ca) (w 0x2ec42968141006e 0x114c22b841b00fe 0x1a0c2b8853307be 0xe046885f006e))) (q (q (w 0x18143aa8b330e05 0x36c15e80c2824b 0x146c02486c70286 0x153408c8117103a) (w 0x10041f584ef0faa 0x124c43688410fd2 0x3b4428885f0d4a 0x12601b85af1062)) (q (w 0x14b408b81650a35 0x117402484530836 0x214400184d3099a 0x1a04299857309ae) (w 0x1b14310887b024a 0x22041cb808d10be 0xe01b86830ae2 0xc2568b5d152d)))) (q (q (q (w 0x1b14310887b08da 0x14cc2b984d7072e 0x217c01b86830ae2 0x11c44c24003811a) (w 0xdc437841b0a52 0xf7c58c40498c02 0x35bc313804908a6 0x217c2b8853309ae)) (q (w 0x1e8c26e8851011a 0x1a0c2b9888709da 0xc1cb8c8b006e 0xbb41de4003806e) (w 0x1263d68ab91cbe 0x15c42b984051c56 0x267458182091082 0x1a0c44080031112))) (q (q (w 0x11ac3f4886d006e 0xcc4f94003806e 0x4342698bed064a 0x25b41e0881d0652) (w 0xc14d84d7072e 0x13b43d184dd10a2 0x221c01b86830ae6 0xca414d8b6e811b)) (q (w 0xc14d808d0782 0xdc341857309ae 0xde04982968007 0x36e41ba82691a39) (w 0x23631081f50526 0x9f2061c61d0e71 0x397a06dcd390c4a 0x29ec3d0410d8ca6)))))))) (q (q (q (q (q (q (w 0x50e2bb8a42824b 0x18d2104c3a31315 0x257c189423d83ea 0x3b4087879107e2) (w 0x11c636814f031a 0x844012806b0f1a 0xa5c05780ad03a6 0x1da404986c31822)) (q (w 0xaf61d28d0a808f 0x53c06f817d02fe 0x248454b879e81bf 0x1a40c6841b1856) (w 0x231406f878d02a2 0x1e5c2b380a1004a 0xabc6e880930ad2 0xa06fc285055a))) (q (q (w 0xca45c285c30676 0xc54189862d057e 0x3b40878e970f22 0x1e340a7818d1736) (w 0x374414d80931822 0x74c3b482ad055e 0x2f3c3d0433b850a 0xcec0fb879f0ede)) (q (w 0x2a403a806b0866 0x1b0c608828501be 0x15a43cb856717e6 0x11c14d87690126) (w 0x1c2c3378ca281bf 0xdfc1c382b50f4e 0x1b44001836706d2 0x333474b86c90f22)))) (q (q (q (w 0x1e740a0818702a6 0xab41578dd11822 0x37c14c8223008e 0x1c3b480930d86) (w 0x32cc25e433d8012 0x1e7c1f38a970b8e 0x1e2c31685c30b7e 0x3b401883978f36)) (q (w 0x1b0c00a833d031a 0x15a43cb856717e6 0x11c14d87690126 0xe6c67b433d81be) (w 0x135c1f88cf087d7 0x11c6619800288d7 0x12ec53c879f07be 0x18b42e1846b1446))) (q (q (w 0x30ac08e83eb0d92 0x159c5f98c1101da 0x122e2b487970536 0x13360a8814f036d) (w 0x3a40c18c530f49 0x331c08780ef00b6 0xcf4266818d0916 0xabc6e880df0532)) (q (w 0x1b0c6088047055a 0x1da404985690f2e 0x1114637855a808f 0x28c0c180e70606) (w 0x1ac2b3876501de 0x1e7c6888a228147 0x7d418d8cf901bf 0x38e42098dd10146))))) (q (q (q (q (w 0x30443c6811d00d6 0x117c02385690f2e 0x3b436187690126 0x29e400140a3830e) (w 0x101c208889b08d6 0xfac03a825108b6 0x30446e881ff0826 0x117c023856717e6)) (q (w 0x15a43cb810f01da 0x28c006833b052a 0x39e36187690126 0x341c0f5820f01bd) (w 0x24c2b4879701ce 0x37e07686c30ed2 0xa5c157848b1ba1 0x28c08780df0532))) (q (q (w 0x1b0c3b4809308be 0x5440a7878c8147 0x24c60880a3031a 0x111c59540a38ed2) (w 0x1b4422d83f90006 0x333401a8791080e 0xa5c5d78223014a 0x15a4361879d0532)) (q (w 0x1c69f80090126 0xdac2a140a58ace 0x13c20e85c70daa 0x2e546208a970b4a) (w 0x7dc3c8879f07ce 0x3a5c05281d303e6 0x1e2c0c6814102a6 0x2fcc608879b0f2a)))) (q (q (q (w 0x24c2b487970ace 0x28c00a80470ed2 0xc414d8396808f 0x11c0768cc9005e) (w 0x2fcc36180a3002a 0x11e2b487970ace 0x136c027ccb308a5 0x28e1f38a23097a)) (q (w 0x16fa052c9eb0a1d 0x28c3cf80df8482 0x1e2c076802f0062 0x159c5f986c30f36) (w 0x11c3c785690f2e 0x2a345da4031802a 0x170c07d846b061e 0x16945ca86c70aea))) (q (q (w 0xf9c0ee828318fe 0x1e2c18280df0f3e 0x1e5c361879b0f2a 0x24023878f0ad2) (w 0x6340a98e97002a 0xd401d85671822 0x39e3b48031011e 0x1e841c38edd0f4d)) (q (w 0x1acc1ab883906ca 0xc9c5a282b505e2 0xec0738791064a 0x11c3c7879d006a) (w 0x54c74b81410012 0x1da40478031031a 0x88c2a340359822 0xee41c83690f42)))))) (q (q (q (q (q (w 0x15fc073c4ff0f41 0xec15a8e6b0aea 0x3a62b5891c8077 0x1e7c01d800315c2) (w 0x15a43cb856717e6 0x2ed2077c18d0282 0x1442074c00301d2 0x294218dc56b0962)) (q (w 0xfe41ff831b009e 0xf7c07785990146 0x2fcc3cd878b006a 0x11c3c785690f2e) (w 0x50400a8009000e 0xc40c681531d2e 0x159c6088769011e 0x1b84392857a806b))) (q (q (w 0xc1415a80f91072 0x11742328bd91cd6 0xc6c2d38a510aea 0xf9c05180e90c5e) (w 0x1e5c3cd878b0b32 0x303c1da8986809f 0x7e43c8803b0006 0xd40e9804f0f3e)) (q (w 0x6340a081531d2e 0x2400a808f0062 0x2fcc3b48c11000e 0x11c3c785690ace) (w 0x24ec51c80028063 0x8ac03487a10836 0x104c14d827d0446 0x63408e81ef063a)))) (q (q (q (w 0x1e340a8808b00d6 0x1e8201ac1d30f2e 0xee111822b0a8e 0x13e1b383b704f9) (w 0x15ac1b680f914f1 0x1c9c36f891d0aea 0xec3d086cb0006 0x13c111822b0452)) (q (w 0x1e2c01a800d0166 0x1e5c2b38bf30f2a 0x1d0201ac1d30ad2 0x2b843d384511d92) (w 0x24ec48e856b0a72 0x22dc6158a1e8077 0x3a82027c37d139e 0xec001804f0446))) (q (q (w 0x74c01a8e9702a6 0x15a43cb856717e6 0x140c3d040358f1e 0x1e9a01dc0c3009e) (w 0x18fc29c82b50fa6 0xec0018463123a 0x2b82074c79702a6 0x15ac29a82c315d6)) (q (w 0x118c49d891d0c7e 0xc06180e681df 0x15d40748e9701de 0x1e6c3c5803518ba) (w 0x1e5c2b38bf30d86 0x11c018878f0ad2 0x115a01ac7691822 0xd4073c08707d2))))) (q (q (q (w 0x11c3c785690f2e 0x31742ba803a806b 0xec0e98ea08077 0x13c111878f0d86) (w 0x37f201dc1410ad2 0x2dc0c686cd00fe 0x2b8453c83e901da 0x2f431f404f8282)) (q (w 0x1bac37a814b0af2 0x1074211836b0faa 0x13642b5894d0a1e 0x3a623181a109b6) (w 0x13c1ef81d301bd 0xec00180e915c2 0x1e6c3ca878b06b2 0x2fcc36187690342))) (q (q (w 0x11c3c785690f2e 0x1e7c01a85670062 0xfa413c8a9c8077 0x12f41dd84db09b2) (w 0xc84076832914f2 0xad41ae8791064e 0x31742ba863f06da 0x51c3cd878b03a6)) (q (w 0x13e3cb800308c6 0x15ac28780e713d5 0x303a06fc4db09b2 0x1b2c36f80f901f6) (w 0x2b8453c83e90d8e 0xc231804f01be 0x1e5c3cd87950f16 0x27c149028e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1982578),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,14362787926),(16,14362820694),(20,999917878961627271),(24,1004386288847298584),(26,8523400148335814983704),(27,1071953480082833553),(29,8228090113574507388952),(31,14966702233),(35,1004398934371868696),(36,1012672735015357640706493792288),(39,2698714156221313323861940646470733643508834328),(41,67128468243458542767206983551720685602),(42,4949509651067026421044859769364655),(43,59380809293866),(47,1071953480082833547),(51,71939794188743396533059756),(54,5050884557557899726109563908374667),(56,86321730297995),(57,122407096840672632358789126),(59,1139514620849135674),(60,121510397894811),(61,56825859908998741122744458),(62,53199082445646305766228104),(64,6912352263),(70,69823841746828046554751146),(72,53199193202678539496857735),(76,133605495619799),(81,31133529613766840287412230),(82,2028468768838557370937257641525254),(85,564568062428483459448483168406),(88,47830903480334),(90,1121523865059983392),(95,9150639005135713271863),(96,51133397819406),(97,8966176092743229816966),(109,34760639186070445586989094),(111,2028466292354126570820091618009106),(116,19109721492803252346760051480368259099),(120,1058470169796796589),(125,960671695807917995167299452962),(127,8523229028602338467990),(128,7969961800084342595720),(132,8929061901823173140615),(133,486447589735489583),(134,563016481593188412),(137,1117019166324744326),(144,599232500440088165882096926854),(145,1040432681274695833),(146,1040453569914683416),(148,73450877464594764998754476),(150,8486524694388450672815),(152,1135035763588415581),(153,1058442681200550027),(161,563013182521401435),(172,71939572589096243238879400),(173,6494033123002691993736),(180,56628540203022),(184,9187437916593593720982),(187,66800826086393288456257672),(188,1053968771273375758),(189,8670974137219241312424),(205,6641602578040793268257),(206,589328374445270574476238848157),(207,85772108693537),(209,614071155672398011800339480593),(210,76472970648196653763477643),(213,80273610948643),(216,7718191139),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(232,194621209362531),(235,8929061902373466005673),(239,1121529912375025817),(241,10846928735012546469894),(242,10847144907794660253702),(246,1121499123834757255),(248,297136439693497333801713729570),(253,819750800968704134),(254,599232499111769452597506064552),(255,1035927981128999046),(260,1139531664554434669),(272,1121499123834839191),(275,2170465435547780508135207559380998),(278,76473708657573934138056752),(280,1094495670428688586),(281,753689),(282,10994736881380184383498),(286,9187518983037966016687),(288,1908783),(292,129205234262155),(293,1139547611231650008),(294,1053944579064430763),(295,1035907084971016206),(296,1053944578930204810),(298,2150183024130998385228195511517224),(301,71939757254709658328088714),(302,517972787127312410),(307,130304208887976),(311,76170444040882567483965588),(313,9335151500564001693844),(315,950361788171845811),(317,1941551),(321,463903200903553035),(326,122058341474443),(335,25841274978329),(339,30239321489425),(344,8117274542246028517515),(350,8154442775811992232093),(354,468430991934283823),(355,986403777450582091),(356,136904567341239),(357,100617461899411),(361,1062978719843836079),(363,15052993574141939679257),(365,837769598330101906),(366,1089973376620331187),(367,1089971177462849682),(368,1089973376486105234),(369,1139544310683238557),(378,66527433515063),(388,1121496924475826326),(389,1139540462795194525),(390,9335169527061367193779),(397,3357708289612944982039),(399,1116995522328051832),(406,8191327264457341984921),(410,544965794837422121),(412,32439150051353),(415,74962366992199753001443526),(416,968374536943911051),(437,15052993573043837698114),(438,4243192539750297198647),(441,1094498968963309715),(452,4243233078744281964594),(453,1135036313881764015),(454,9597411415),(455,1094443435035156509),(456,96217603424401),(458,626472924476817991813362712760),(460,2515266397298923014271456770277404),(470,571996610686293628677475680278),(471,9335151509361906786461),(484,2332724718724998253256490438705158),(485,5838733337),(486,9150373256467639918615),(487,14794739153262386675778),(503,1121529911972421813),(504,9187523502580377649304),(506,71939572589095693147291782),(507,16040910894),(513,1071983716652630151),(517,8781492448434741248032),(519,136903225057464),(523,14362017878),(524,539769061058762446553242501160),(531,2515318404382648894073937710350402),(532,9187577560622870315190),(533,8634076146574324023435),(534,1099011914909606109),(536,128657491894475),(538,8634076146023963771018),(539,4026794001),(540,32040223987486664046477382),(542,616567893005278442977163165847),(543,1040428282691068039),(544,10470162465),(545,68723436568618),(564,127005874421792),(566,1139547610359202005),(567,112434676557185976996888658),(568,1058472919313989746),(571,73148535446313658018480273),(572,9335079442422288679059),(575,626472924476808984064419119286),(582,2213875032562933776423),(583,102158511920029105136517204),(593,712729),(594,8120926295),(595,1094475326912929942),(596,5167775776),(607,8191174110180952555574),(608,7545932871587363591546438876299346),(610,8597218688323166732438),(611,842269349062525062),(612,121510666264714),(614,94018781536390),(616,1121529912375042229),(625,55616786497414924738887814),(628,999883789940375606),(631,2434136767347830231678982132613144),(632,1121529913314828501),(634,9187478466036227449016),(646,34758831188952601950822447),(649,968382781602865235),(651,1094477526070411414),(652,68726725247035),(654,9335174031210683580598),(657,8966135555948537143477),(658,1089987120515678387),(659,837768498281513018),(663,1026919682966642856),(677,1117024111509758086),(678,2515266406971510306941989988876316),(679,1139536064883155144),(680,76473745663674071132086487),(681,8966176081197418266670),(687,297137347494716231541116469282),(688,8966117539351138853014),(689,121510666248348),(700,194620672491619),(701,194621209395299),(702,16242262243),(704,15705358563),(705,16242229475),(706,16040878255),(717,1139547611231649980),(719,6936818045462168944774),(721,1116994974383554617),(724,127005338452137),(725,1058448728514551943),(728,128106460790951),(731,8523395679932774670486),(734,2028404386284037909953523109478414),(741,66527366496326),(744,13282196222757367775272),(747,75264598429086809742213287),(748,128108541313192),(749,136355079848104),(752,9187537022175688433839),(753,8634098644228005576842),(757,68722631114781),(758,120409141239978),(759,1139547610627408053),(763,8781708649256550039720),(774,8486322008206566809616),(775,307042076882487431396084695084),(778,8781708637711677890730),(780,4243233079294842822703),(781,76171108344370895630467244),(785,69823804974938738677637293),(792,6899884008973238616198),(793,1103511113872875695),(794,1121499123901980838),(800,128653330300961),(804,1139547611231699154),(810,999885439006548107),(813,139104060121269),(814,1031446374888194072),(815,9335174031210347634857),(816,13724918087124272185396),(817,13724936101522781667380),(818,13724936103172250435636),(822,73450656103665879947215002),(828,7181033517),(829,1117027414004367540),(830,1135041812513849524),(831,9298276039463032750258),(835,8929174493463661822102),(836,8121000024),(840,1094484123408851079),(849,1121523865061097589),(851,47834259185689),(855,562999987039109145),(857,8966144563145510060200),(858,1071953480082743435),(867,14351864145614343323654),(871,14315123789751604543522),(872,517946396431958042),(873,14942159955973048975366),(874,15089733908562725388294),(875,15089887040847405711394),(877,3186959),(878,68723436617775),(882,3350807),(883,8523413698179507732623),(886,262473513392659557448776220682),(887,614054529363309102598229131288),(888,14794739135668052885538),(889,1071985917487882413),(890,3187043),(891,122057535996043),(892,3186983),(893,76473745623141674552754376),(894,26391433527313),(895,3350823),(896,14362001441),(897,58830449516621),(898,8375673092610127626397),(900,14352080331592878678034),(902,1135043460169924701),(903,963869287847886934),(904,139103120613533),(905,3350841),(906,2535598340524258100388636762972194),(907,80273610948709),(908,7969745625102869995655),(909,3187015),(910,1121523865060548665),(911,76473561196227836142641333),(912,14942313105852063088706),(913,15052993570294320398402),(915,8670987650769452613770),(916,73450656238788712510881960),(917,8121016368),(918,262473514794783261430674669634),(919,900817241917956230),(920,8965964399368870273158),(922,3187027),(923,68726658129980),(926,133605830926517),(927,8191322758107928584327),(928,139100771664029),(929,1035908187906162790),(931,702641815480746012),(932,1116972981198831736),(936,626468388938715869480406302854),(937,71939757268233651349733548),(938,6241755206),(939,1062978719843696715),(940,824242854582894678),(941,1053922586415644778),(945,614091709883496945490031198354),(946,129204361674891),(947,6899911046515867697290),(948,10201727009),(951,58830785044567),(952,118209245290641),(955,1004422575348727841),(958,810742502202146832),(960,128652524994609),(966,684627416971264024),(981,562999985160208413),(982,1842027226665984034),(986,68916926097749931902288020),(988,129205167079563),(995,9187482952041386860713),(996,14899396635),(998,819735405792378934),(1000,837749804301860922),(1001,139100771729565),(1002,14315123807345938333762),(1004,981864992377716826),(1006,73450877460084016599351430),(1007,7822338331537795268742),(1009,6789226060327208894534),(1011,9003105606939157643476),(1013,1026919683100868776),(1015,8043613682685285965914),(1017,1135006073687965820),(1019,297140974714950986839901093940),(1020,1026942225639629000),(1021,1094477526070321287),(1022,8965928365623847772328),(1023,1058470170803527855),(1024,94012271190042),(1025,990878239617589387),(1026,1058448728514699406),(1028,126457192980614),(1029,117570471157442691406618630),(1031,1135026963066052640),(1032,67103463356118930945212438),(1042,1117010367815032890),(1052,481917599077490714),(1054,517970588104056854),(1055,70726772624412777812230184),(1058,71032620132100024831377546),(1063,8965964399369407094918),(1094,9335142475223409205418),(1095,14698381499),(1096,102814740168737),(1097,1121530463070650568),(1098,125359158403281),(1099,9335052420824926757018),(1100,102814740168732),(1102,1026940026482163865),(1103,66528238952536),(1104,74962182506742967994745030),(1105,1139544312092524725),(1106,1058448728514674830),(1107,463901001410535466),(1108,828762948495417479),(1109,3758481440),(1110,3758432288),(1112,481917598943272974),(1113,66526426431505),(1114,8120565792),(1115,1094477525801844870),(1117,118210050629785),(1118,66524144877606),(1119,68723436617776),(1120,76171477315281164759933111),(1121,1486246157188956230),(1123,14429913271),(1124,84672664182919),(1125,1121523314097250473),(1126,139104596893867),(1127,1044962122311065775),(1128,1139547611231568050),(1129,8781677102617205268619),(1130,16040280206),(1131,83016886444082),(1132,1116992773615460380),(1133,963850593868234838),(1134,745501),(1135,14429667481),(1136,1121523315976298665),(1137,1134987379708313724),(1138,837755852756664378),(1139,981883686357368922),(1140,8781690611216795689130),(1141,66528238952535),(1142,16980418780),(1143,8781699614017533567063),(1144,1040432131183337622),(1145,15705268371),(1146,1117010367546597430),(1147,9187573042176412975271),(1148,16980418748),(1149,122056126701715),(1150,122058341294227),(1151,1139547611231617208),(1152,8191340759862054609031),(1153,16309330098),(1154,103366643826827),(1155,67101175950878481436426264),(1156,999919526350078094),(1157,824241204979908742),(1158,102814740168794),(1159,8781708627814328426662),(1160,999895334879674507),(1161,999901933358727307),(1162,788223402808057895),(1163,1139547611231699122),(1164,1094504467595583658),(1165,14698602643),(1166,517964540790104090),(1167,1139547611231748312),(1168,1040432130981970062),(1169,8634062595088545005674),(1170,138550948626493),(1171,133605830647955),(1172,1035930179346415677),(1174,8121016367),(1175,851282596369686674),(1176,1116994972370542650),(1177,8120885280),(1178,824258249557745814),(1179,16711983288),(1180,589330793994149885497478324362),(1181,517963990765748250),(1182,6174515249),(1183,139102986379445),(1184,1071985917487980717),(1185,792727552393306248),(1186,136351858475181),(1187,8486484158686758821927),(1188,1094477525197996179),(1189,102816753819802),(1190,58830046847058),(1191,140212951860149181358312424294993061101578),(1192,122607761047606),(1193,1089975025887764626),(1194,122058341326998),(1195,1139547609688113333),(1196,702641815480746017),(1197,55617229232785142051913864),(1198,517972787932651562),(1201,1058470171944280203),(1202,463924642386993199),(1203,1071985919098314891),(1204,517970588104065111),(1205,76170997623372407459143850),(1206,66524144861216),(1207,66527366414392),(1208,136905572950073),(1209,32439351377949),(1210,626464155041642236055568965658),(1211,58829979230234),(1212,120409074057386),(1214,990912328974688403),(1215,139104060407989),(1216,1071960626908471438),(1217,1071952929991499918),(1219,517946946456313882),(1220,1135011022027235484),(1222,1139547609419407541),(1223,138553096110173),(1224,74054676273596627674144918),(1225,12415524896),(1226,91812979466262),(1227,68726658138172),(1228,999890936833097863),(1229,8929066404872709161106),(1230,8389484592),(1232,999917328870744214),(1233,8966144560948835467414),(1234,12148154512),(1235,851282596235452572),(1236,136904768463029),(1237,136351858401432),(1238,626472924476808980763803721880),(1239,14965981213),(1240,1121530463137374361),(1241,1040455770481967273),(1242,136903694032953),(1243,71939498793112199188775054),(1244,9187505471138766872729),(1245,7896026202252887867535),(1246,8929070911222122463402),(1247,517946396431925270),(1248,10470228001),(1249,1035949972368244883),(1250,2028404386284037923462673126735878),(1251,599232500034174211926862971030),(1252,122056126636171),(1253,1094477526070509718),(1254,136905573728304),(1255,1094477526070542490),(1256,139104059367485),(1257,139104060383445),(1258,1139547611231781084),(1259,119311374540934),(1260,1121521666105204940),(1261,999917328266371207),(1262,1139540462124204220),(1263,75264635318068610969821394),(1264,136905573990569),(1265,2515318406800537372743199611224130),(1266,8966135553199758074039),(1267,563016481593032760),(1268,68725584314442),(1269,247615514018863101733507317766),(1270,1099011915513651410),(1272,12683968544),(1273,1035949972367917177),(1274,120409141239986),(1275,9335174024060367970472),(1276,1949915),(1277,9335151500564874297500),(1278,1004402780179947574),(1279,68726658187338),(1280,2028466291749516060052333485178886),(1281,623997044361362731071933178036),(1282,58830449500202),(1283,69823878608786598065922194),(1285,9335079424828693086347),(1286,1135043455740772441),(1287,9335124487216131956941),(1288,1099011914909311159),(1289,1121524965713928361),(1290,7248601161),(1291,14698127502),(1292,1089973376687325319),(1293,9187577545776241746090),(1295,84672462856331),(1296,10335993871),(1297,56630755123222),(1298,14831779872),(1299,8966176069101918019757),(1300,1121523315305160857),(1301,8966176093294126874824),(1302,1067475172176052429),(1303,8966176068551893532811),(1304,1810464),(1305,12415533088),(1306,720921),(1307,100067437764751),(1309,1040432130579177622),(1310,100616656593031),(1311,68725584363552),(1312,8486502191785355919560),(1314,47833453879321),(1315,589328374371474593181169139854),(1316,74961924229805188339589286),(1317,1810520),(1319,8389320789),(1320,56630755123282),(1321,8966176086696251818199),(1322,6174736409),(1323,36271648796553706417479720),(1324,1121530462130856089),(1325,8389484591),(1326,109413756493959),(1327,1121523865061089449),(1328,133604757184693),(1329,100617193595030),(1330,626466574443091730571835089033),(1331,1116993322700849286),(1332,1908844),(1333,120960977617098),(1334,8781695141208057888968),(1335,614085362801592058547415859383),(1336,626472622319213121990771024044),(1337,8781695141208056520746),(1338,1121529913046130869),(1339,623996742166823858302160109778),(1340,517963990832963606),(1341,15772475614),(1342,83019034189906),(1344,1139535512979595432),(1345,1103501218134016168),(1346,9335151504415446753448),(1347,139104597278893),(1348,73148203431966121018425546),(1349,1116976278525149239),(1351,8117274542246364078220),(1352,9298001285247925452954),(1353,8670969634171383144587),(1354,1135024764043100249),(1355,6912925770),(1356,122060220276871),(1357,8781713157805590659276),(1359,48384350699527),(1360,1035911484024758359),(1361,1630222),(1362,3691380761),(1363,9150404814659709632569),(1364,1139536614437609586),(1365,71939757254718454488228009),(1366,5030639291597622262496612872216744),(1367,15089751940554494763026),(1368,68723436552224),(1369,9335146978822566682758),(1370,1139544861848600780),(1371,1139531664554606765),(1372,15089999657227509891106),(1373,819754099772031030),(1374,124806851911818),(1375,130307362480202),(1376,9297996761848363614224),(1377,981863889644150799),(1378,1053937981860438159),(1379,1026938926232289433),(1380,589330491578065396123341004968),(1381,8043618181885793083527),(1382,51133398278214),(1383,133603012305043),(1384,4766935776681871868239871544254632),(1385,70730388533078430749868174),(1386,999885439006564494),(1387,1135035763588563019),(1388,69823804853335500283633806),(1389,9298230999063343480966),(1390,16617195862012337758510142966942851078),(1391,4612203982967640916019),(1392,517963990832963654),(1393,1135035763588562958),(1394,8781442908838840983698),(1395,68727262240860),(1396,9150620974243925131292),(1398,247615514129584100224161562642),(1399,134697892724818),(1400,8388870173),(1401,74962182506741863113900166),(1402,626472924476817994562544238760),(1403,9298212957725321977899),(1404,884753),(1405,1139547611231649965),(1406,309517956149306867213540851746),(1407,119857237147681),(1408,1139547609419415733),(1409,8389484648),(1410,6107168797),(1411,14698127510),(1412,122057535963271),(1413,999917328870269063),(1414,563016477834666016),(1415,1004398935513636999),(1416,68916704736806203980669064),(1417,1026919682631073959),(1418,68723436544032),(1419,8966176068551893704873),(1421,999917878961135687),(1422,1468229559387766856),(1423,118761685926041),(1424,15973400662),(1425,1004399485672038535),(1426,1139536064882999453),(1427,1139544311152943261),(1428,134704335314994),(1430,11878760480),(1431,599233709365912283561411625098),(1432,1135041812513890484),(1434,1094477526137757862),(1435,1121521666105114777),(1436,65289816507438526236926088),(1437,9335043359741414146080),(1438,100065222656054),(1439,9335174031210347692199),(1440,13282196222757367775281),(1441,73148203427459771806204050),(1442,8929061901822569136274),(1443,1089998115900416135),(1444,13623943255),(1446,68723436617760),(1448,981886983817895994),(1449,1139539913106481325),(1450,1121529913650462901),(1451,65289816381322892860866696),(1452,8929070911221921120426),(1453,7305698874393506152583),(1455,9298212975317508390938),(1456,15772475607),(1457,1139539913106366621),(1458,6789108968389319221384),(1459,7969682573058819367047),(1460,122058072858766),(1461,1121523315305275561),(1462,986387834465304718),(1465,118209782366265),(1466,1908784),(1467,1053959970750283865),(1468,972877035583225992),(1469,121510666264719),(1470,2150183023526277184971203076702218),(1471,963872585039945786),(1472,128657693294795),(1473,819741454247182390),(1474,136351656902713),(1475,1058448728716075162),(1476,963856092365529116),(1477,71939794188740649901441162),(1478,58830046847002),(1479,1139547611231617193),(1480,8120664089),(1481,481918149437284378),(1482,391845606865551379),(1483,14905419600110645796898),(1484,589328374371429542889633439878),(1485,102816485294234),(1486,1094478076094660755),(1487,1139531114798727325),(1488,50033282228250),(1489,133605831155925),(1490,76473745663674070930456748),(1491,1058449279075868826),(1492,8966176092744169758924),(1493,120406792102030),(1494,981904030141407378),(1495,71939720181062681064751242),(1499,842273196279382070),(1500,8966117520107470299274),(1501,14698029195),(1502,1049465169229701254),(1503,1121529913046163637),(1504,100616992145561),(1505,136349106503713),(1506,1040428282691272873),(1507,103366643761299),(1508,1071952929991278631),(1509,1040432681274458250),(1510,139101979648157),(1513,1094501167717859475),(1514,6899906535768877908119),(1515,98416425255046),(1516,8966135548799832473746),(1517,71939720181062681064857742),(1518,8486502191235264069775),(1519,8486502191235264069766),(1520,68915671624572380950765718),(1521,1094498968963571890),(1522,73450582456316567458594962),(1523,136123914136696357036982884273683326713862),(1524,8929066404873044705419),(1525,68723436421137),(1526,1040432681274695830),(1527,8781438389294415822982),(1528,981902926401323098),(1529,119856968712225),(1530,1094503917570711699),(1531,14429569159),(1532,1071953479478657070),(1533,122058072793223),(1534,14429937811),(1535,8781690629910171271334),(1536,118207634554904),(1537,1094492921246458006),(1538,9335151499467107565724),(1539,4612167936026800947247),(1540,4280162589091381600311),(1541,1071985915339841611),(1542,15369437304),(1543,517946396499173414),(1544,85772107784216),(1545,30239724142617),(1546,8634112156672665083962),(1547,118209782104209),(1548,136905573990457),(1549,122057535987847),(1550,599232499111764944048062873743),(1551,9150657044280012824711),(1552,119856431841313),(1553,120410684416142),(1554,139102919409821),(1555,128652524994593),(1556,8634112154473641828406),(1557,963870386017198219),(1558,94017841135663),(1559,130845172359183),(1560,3948067134974747607087),(1561,1094503917571063974),(1562,74961886975982336117243960),(1563,981868841540862042),(1564,9335174016363987919017),(1565,563008783468159035),(1566,73450914353572713774268550),(1567,14698094739),(1568,6912925710),(1569,71939498793112749145948328),(1570,463901001410535438),(1571,128102769434758),(1572,7969700589106730524808),(1573,8781496958631842013357),(1574,122056328003723),(1575,824256600088977543),(1576,68727597654103),(1578,99517547561103),(1579,122058072965267),(1580,14429634702),(1581,102816283992218),(1582,8781690634858845749382),(1583,999883789940433031),(1584,102816753819818),(1585,1099011912359174291),(1586,1071958427885191337),(1587,1116971880478531599),(1588,14698127495),(1589,995415378779332754),(1591,1139544861848338604),(1592,959382729375531144),(1593,71937949244090909535092874),(1594,9335124487216131694765),(1595,1139539913509036205),(1596,8781492448434943377550),(1597,15772401839),(1598,833262149740863630),(1599,463924643527843887),(1600,118209245290631),(1601,128653061865505),(1602,13060808272824979218470),(1603,1116978479696125980),(1604,133055538446437),(1605,15503966383),(1606,8818512056613516525702),(1607,837755298839748666),(1608,71939572602610340723024042),(1609,7181393990),(1610,14429692051),(1611,8929061901823173116039),(1612,96217066496016),(1613,6752323568832181616776),(1614,968374534997622918),(1615,968374537145409671),(1616,8670987648018593210506),(1618,950362337122140307),(1619,134700644655253),(1620,9150657044280012906662),(1621,1094495120471548039),(1622,828755250638954631),(1623,1139547611231781052),(1625,247615514129579596624601300998),(1626,74961296945909645469466772),(1627,6789199049178161004692),(1628,102814606057614),(1629,1116979029653635192),(1631,138548129792049),(1633,6494042137350181625991),(1634,788223404620783751),(1637,981904030141407387),(1639,1022413332479598730),(1640,1067475718978773158),(1641,71939720181063231424790694),(1642,8781704123665549222057),(1643,118209513709706),(1644,589330189235948041871939485834),(1645,7969898747490334834833),(1646,7181393934),(1647,15704219683),(1649,486447590205251631),(1652,8228072111824878878862),(1654,517972787932479526),(1655,828762946549137542),(1656,136349643120727),(1657,117657945710681),(1661,136353804386393),(1663,8597218688323234226386),(1664,1053925882802675799),(1667,1071984816164249742),(1669,138553297944777),(1670,9335043388333347782801),(1671,846779546430816403),(1672,1044952773643403353),(1673,70730536080009972552138919),(1675,6936818041062713122950),(1676,9187573052623585460403),(1677,139100838101040),(1679,9335043392731394293913),(1680,7969822201690302128264),(1681,6973684503214254375056),(1682,3959816221),(1683,112434676561689027270869044),(1684,84122774093878),(1685,56630687686673),(1686,119311374590104),(1687,122056059527303),(1689,589328978649876424613101191302),(1694,8120557600),(1696,100616790794378),(1697,130857656164570),(1699,1135033558256771143),(1701,122058072891539),(1702,12683960352),(1704,133602945056915),(1705,9187577528183787217046),(1707,9150657044280012767398),(1709,1135043460975263849),(1710,122058140213395),(1712,122057536020619),(1713,1071953480082702475),(1714,131407344877615),(1715,122058072866969),(1716,828762948495360138),(1717,122057535963281),(1718,9298230999068712468650),(1720,1117021365884239977),(1723,131407546204387),(1724,1116991675178483832),(1725,14698274955),(1727,1040453572062797962),(1728,10335928343),(1729,1035946125889290374),(1732,8486484121852985401366),(1736,76171477310752275358351477),(1737,465521978879489530049099808910),(1738,124806650757288),(1741,66528238952504),(1742,1099011914909573335),(1745,1094478076094898346),(1746,1094477526137757831),(1747,68915671629080378624761991),(1749,9335169527061367193780),(1752,8670987630975357599883),(1753,9298230999068712509610),(1754,842273747645841542),(1756,1040432681274720431),(1757,73448811145479500027363354),(1758,56631426211878),(1760,1040449723772100783),(1761,517946396499173398),(1763,1121521114201645228),(1765,1004423126850265222),(1768,810742502202212376),(1769,1053941280395296874),(1770,824254950418882710),(1771,846779546028318867),(1772,1026919682631098536),(1773,1139547611231748280),(1774,69521278372129897467019322),(1776,1071953480081825831),(1778,8043483057952845250653),(1779,5756041755717075517473),(1780,1135024762164027481),(1781,1035926881885814886),(1782,9150620988537844391975),(1783,1139544311555645621),(1785,4026916896),(1787,5839069206),(1788,623987674079266906143974391953),(1791,16711983320),(1798,8744797145060078903469),(1801,84672664158343),(1802,96217603448967),(1803,9150621008328248737840),(1804,9187577548526832779416),(1806,94012271190066),(1807,122058408681629),(1808,68727262109756),(1810,297140974715023048830978760738),(1811,8781492448434943303822),(1813,15053106169082238533698),(1815,8120770592),(1816,6863017558368784269427),(1818,10847144907794660253719),(1822,122056328028307),(1823,8966117539901095764115),(1824,122057535996049),(1825,2103176550423162380330),(1826,8781708621766947094667),(1827,8781708649254805168267),(1828,8781690634858845749391),(1829,8389353504),(1830,9150548929847785488473),(1831,122056327962763),(1832,1139547609419391129),(1833,76473745663672971553325268),(1834,9187573052624927580329),(1835,1117012562409136157),(1836,68726658187306),(1837,851985),(1839,68727262240828),(1840,86321931640974),(1845,8966135553199758000274),(1846,15369650290),(1847,71937543393192842816315442),(1853,138553096110168),(1854,50033282474013),(1855,112434676557185976996626482),(1856,10884029392041627942946),(1857,1777696),(1858,136904768421920),(1859,1121497474164662304),(1861,6107537440),(1862,96217066496033),(1865,32989040082969),(1866,481918149437308975),(1867,102264782405665),(1868,9335174031210683621558),(1869,4026990639),(1870,517972787194454103),(1871,168799994745461830155495944966730982686754),(1872,3154460710),(1873,3154427918),(1874,1116992772810154000),(1876,884783),(1878,139103590629532),(1880,1135026962529230864),(1881,134702188167317),(1883,9335079425928473149594),(1884,15052993575241854238749),(1890,6752183897313234911246),(1893,601704753445912548736354107530),(1895,6789217056979600720008),(1897,309515236398254127625273671714),(1898,1103507265045233832),(1899,6493961058811382947976),(1902,9335174031210683146397),(1904,66524144853024),(1906,9335079438573729325213),(1908,1040455773703315625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39e29a85370fa9 0xf841f486c70ada 0x1e5c3cd87950f16 0x15b2077c149028e) (w 0x52e2b38bf30a12 0x39ac0c6831d1855 0x15fc12d800d0116 0x106c21087a10186)) (q (w 0x3bc0a584b683df 0x159c2b48bf30f2e 0x114c257850e81df 0x13c0f780ef0ad6) (w 0xd40a0803b1d2e 0x2fcc36187690f3e 0x11c3c785690f2e 0xc6a018c5670062))) (q (q (w 0x294406f84bd016e 0x21c051403587ce 0xee01a84b11882 0xec027cacd0ad9) (w 0x1e3c01883e7006a 0x15a45f98797008e 0xc63cd878b0ace 0x28a01ac3e7009d)) (q (w 0x6543c680ed002a 0x35847208093029e 0x1da4608879b0f16 0x32543c640158062) (w 0xc4023ca991c9e 0x1da460880350f2e 0x28e4e18c16809f 0x540ca8c010f2d)))) (q (q (q (w 0x30443b48d610126 0x11c3cb40158062 0x13c00a878f0076 0x1da4608879b0f16) (w 0x11c60840158062 0x195201dc0310ed2 0x14dc2b6404f9856 0x52e042845481df)) (q (w 0x1e340178c33175d 0x18840a9814f032a 0x52c3c78e410126 0x12bc65980ef1402) (w 0x1e2c1ef83e107d2 0x52e23180030f36 0x52c22984210249 0xc43b48c11009e))) (q (q (w 0xec3cb80150f3e 0x2fec6a58906802b 0x2cc06f84b88077 0x1e5c076808f0f1a) (w 0x1e2c02381910326 0x393c720878f0f36 0x65453e879681bf 0x23c288856b008e)) (q (w 0x5040a8814f0f1a 0xc401d801501be 0xa00ac7691822 0x31043cf40df8a3a) (w 0x3443cb843514f6 0x31a450b807f0f1a 0x6443b4803b009e 0x1e64608803102aa))))) (q (q (q (q (w 0x30440188047002a 0x2f8c00140318ed2 0x13e5388c6e8077 0x4962b48bdd032d) (w 0x133a0a5c5971da9 0x193c00141ef8ad2 0x9e63178daa84b7 0x96a18ec9c506c5)) (q (w 0xcee22e85750c6e 0xa19ec53312e9 0x10942f4435d91a2 0x19fc001422f845e) (w 0xfae3258002872f 0x101e5cd887311a5 0x10464418cdd10c1 0x101e20386c30ded))) (q (q (w 0x260414886c31331 0x260a148c09704d2 0x25c1488d7911aa 0x2e6c1bc8407116e) (w 0x2ac0cb440786fa 0x254c04b81150522 0xde4004840710e6 0x2ac5e387488157)) (q (w 0xe2409288528523 0x2ac3a480d717ae 0xad4203800310fa 0x108e2b384348827) (w 0x35c441841310c2 0x222a209c0ab0e92 0x25f429986b70d62 0x1fc22c83e710a6)))) (q (q (q (w 0x18041388d79100a 0x1ffc65082d30836 0x101c2c1887d0826 0xdfc0558749059e) (w 0xe2c44142718522 0x50e430888b0286 0x220c1c4834110a5 0x50c0d281e71b62)) (q (w 0x2fa42c1887310c2 0x101c43e8003056a 0x2cb402f414384e2 0x1f0c0f3854b0342) (w 0xdfc4398b9f034a 0xb1c4ff41a586f2 0x11740d2888b132e 0x258c44185770c7e))) (q (q (w 0xde45f4837f0286 0x21f415a80ab04e2 0xdf420385830006 0x250420d84548157) (w 0x31e403f84110c42 0x2ac6bc862106f2 0x9140558b9b0b52 0x6962b38c7a8287)) (q (w 0x25c18f41438286 0x10420a1c14304e3 0x108c208429193ea 0x68a148c29101ae) (w 0x1fc148837f0556 0x25c3a4814304e2 0x50e0498785012a 0xa0d1c9490005)))))) (q (q (q (q (q (w 0x2b7c288427197a6 0x346460f429186ca 0x1b0c0048e6b17b2 0x2282163c57f0ad2) (w 0x2ab417b87e707a6 0x7ac2bf86c31a86 0xb3e2b480c30b62 0x186a1a0c23b12d5)) (q (w 0x15fc3618d43067e 0xe5401f8352867f 0x1aec13686171896 0x1b0c6ca8a81150a) (w 0xc2203c5690b22 0x69c018441381e6 0x1fca223c03f086b 0xa6c1568dd3133a))) (q (q (w 0x54c14a89830882 0x117e081818d06e2 0x110471383b11a2d 0x1cdc43543b18d86) (w 0x234c1bf887710b2 0x27e416888b70e62 0x22440c683b10d86 0x10d43618e8d08be)) (q (w 0xec6168844705b2 0x87c4eb85bf02f1 0xa2c06e81370276 0x2a443fe89b900fe) (w 0x252465c80fd18b6 0x240c2b4800902be 0x32b222fc6c313f2 0x291c0c6852f02a6)))) (q (q (q (w 0x7dc08182970532 0x39ac74685810376 0x1b0c4fc88d308be 0xec61d889030ad2) (w 0x318c049839b0881 0x1b0c4fc8bad1972 0x19ac1f781df0ad2 0xec622384350762)) (q (w 0x88c3e8844311c5 0xad415682950d6a 0xc246ea818d136e 0x4145678093094e) (w 0xec41a688a90d86 0x15a41648435088e 0x117e0d480128593 0x2b3c746818d02a2))) (q (q (w 0x22a41648441020a 0xb2621a8447069a 0x1dd43c38eb11875 0x27e40d48c271842) (w 0x1a82235c3b10d86 0x6d42c085ad00da 0x63407e802f1cd6 0xad449b83670282)) (q (w 0xc4c18a8329076a 0x74c36189f90ad2 0xad419d894c80db 0x209c18a8539140a) (w 0x88c0368835105e 0x10d414b829503a6 0x24c36189f90762 0x20ba036c44708d6))))) (q (q (q (q (w 0x2672245c835133a 0x19ac4e644e18536 0x77a27fc7f3069e 0x4c46e9856d09ae) (w 0xabc15684ff09c2 0x111c21a846b0536 0x39aa270c6c313f2 0xad47308a050aea)) (q (w 0x20344a884430f5e 0x1b40d0881b1042 0xa5411189f90ad2 0x11ac27080930d86) (w 0xb241d88447086a 0x263c18d856c80db 0x29c59184cd15fe 0x50435a825104ca))) (q (q (w 0xa5403680ed031a 0x11ac4fc809309c2 0x1c0436183b1088e 0xab44db406d8ad2) (w 0x23a2164c6c3055e 0x194c31c431b8d86 0x182c355444788c6 0x2bb422a446b8a7a)) (q (w 0x13fe1cd8d9489c3 0x140e3f0886513d5 0x142653b867113d9 0x81c15f832b04a9) (w 0x5046c08310840f 0xa12ac6d1057e 0x15fc5aa450b9232 0x14765d58b6c8a37)))) (q (q (q (w 0xb8223dc47b0005 0xb3400142e18c5e 0xb461688002859b 0xa290c66b0005) (w 0x193400145298cde 0x14f62bf80028a5b 0x19f22a1c62f0cf5 0x22dc00145478c5e)) (q (w 0x15f6317857c8a97 0xa2bfc6430005 0x18bc16f45a98c8e 0x1226317848885bf) (w 0xa2d7c6670005 0x18bc241447388e6 0x121e31784868907 0xa240c4810005))) (q (q (w 0xb5400145b18c8a 0xb7631782dc85ab 0xa2d9c6690005 0x23dc00142d985b2) (w 0x160e31785828c2f 0xa31bca2f0005 0x272c001464393aa 0x191e56780028c8b)) (q (w 0x2d1a2a9c5530005 0x1544001464b8c5e 0x19363178a888aa3 0xa327c7e70005) (w 0x2e8c00144d189a2 0x19a65f280028ccf 0xa335c62f1689 0x2efc00144298852))))))) (q (q (q (q (q (q (w 0x19c63178be88cdf 0xa33dc62f1839 0x245c001467d973a 0x1a0e46080028cff) (w 0xa358ca2b0005 0x367400146b59956 0x1b266d280028d6f 0xa365c62f1b21)) (q (w 0x368c00146cd9422 0x1b7e59a80028db3 0xa370ccaf0005 0xfbc00146e39bb6) (w 0x1bae5ec800287df 0xa385ca270005 0x37bc00147259346 0x1cde3178b308e63))) (q (q (w 0xa2cdc59b0005 0x29d4001473991fe 0x1d1673580028e77 0xa3c1cdbb0005) (w 0x38fc001478d9d32 0x1ece72a80028f47 0x2d623dbcecb0005 0x1cf400147c18c5e)) (q (w 0xc36317830c8e7b 0xa359c6b30005 0x18bc50147e79146 0x7f631781fc8fd3) (w 0x271a3fec9ed0005 0x2ee400148078c5e 0x20c64d68002903b 0x75a420cb3f0005)))) (q (q (q (w 0xdcc00141d78c5e 0x1a1e317868686e7 0xa090c62f0241 0x2640014851924e) (w 0x8c611880028133 0xa336c66d0005 0xe3c001485f9dba 0x21b668c8002871f)) (q (w 0xa3eec7dd0005 0x18bc50c465f8cbe 0x21ee4e7800290df 0xa440c62f165d) (w 0x18bc4de47298e52 0x22267298002910f 0xa324c6490005 0x18bc23b489b923e))) (q (q (w 0x148e291800288ef 0xa02ac0550005 0x175c00148a194c2 0x10b621680028baf) (w 0xa28bc5170005 0x18bc4cd484f909e 0x1fee3fd80029147 0xa457c9030005)) (q (w 0x18bc44646918d22 0x22de3178b42911b 0xa45ccafb0005 0x2acc001471f8e3e) (w 0x23165d280029183 0xa468ca530005 0x2bd400148d5964e 0x23de556800291d3))))) (q (q (q (q (w 0xa094c1290005 0x2c5c00148ff971e 0x11fe23f80029207 0xa171c2e30005) (w 0x2fd40014395872a 0x245e5d48002920f 0x32223b1c7630005 0x18bc64b49198c5e)) (q (w 0x10f621e8002923f 0xa084c62f0211 0x30f4001424b8496 0x15862b08002924f) (w 0x1492495cc030005 0x13c400145258c5e 0x25264f2800289e3 0xa4a9cd510005))) (q (q (w 0x18bc02740c38186 0x77e0ef8002809f 0xa253c4a70005 0xb3c00142c7858e) (w 0xcfe19f8002859f 0xa203c4070005 0x1b400143b18762 0x1426284800280db)) (q (w 0x229a001c51b0005 0x1d3c0de85d104b2 0x18b421d84050e42 0x21c442187ed1d52) (w 0x164c2dd42598546 0x10ee36187eb1b2a 0x17ec0308ccf0bf1 0x7d411d829919a2)))) (q (q (q (w 0x11041e140618d86 0x34c064817d124a 0x9a413580611bae 0x8ec149829b055a) (w 0x2fb419481f50d86 0x34e11d814a80c3 0xc5c06780c90275 0x24e2135c98d05c2)) (q (w 0xd244228bcd0c26 0x110461f8d4b068a 0x134a170c61f0ed2 0x25c5fb43178ad2) (w 0x19f426383788787 0x14fe29f8b8c8a37 0x50412d845d0a29 0x32843ad890d0842))) (q (q (w 0xf0c0dc81bb02ce 0xef22e8c15f02c6 0x30045db83310332 0x59c44c81210232) (w 0x57c0b1837f0ba2 0x15a464583c30ad2 0x57c26381b906ea 0x18c20ccc1630786)) (q (w 0x17461e181990372 0x18be1478ca51919 0x1b12318c4d70d3d 0x4442b481970c5e) (w 0x17461e181990ba2 0x6642e885690ded 0x25412383f48333 0x24422e8c61f000e)))))) (q (q (q (q (q (w 0x281c14a462f82a2 0x91c2be8c5c8cfb 0xb6c68987448d3f 0x17962bb85e485b7) (w 0x206a37bc4dd10c1 0x39f43e147eb80ae 0x33b441648439066 0x71c4fb4845905e)) (q (w 0x20b430c880c9223 0x69c00a4619905e 0x257e3ae8e7e9273 0x12fa41cc2bf1071) (w 0x51448e44bf9a52 0x223611b888c92c3 0xda4b1c0970001 0xde0f58621055e))) (q (q (w 0x1f324bdc1a70f21 0x13dc080865513b6 0x4060218569020e 0x195466d80dd0f99) (w 0x26167278d2892fb 0x25f640b8b2512fa 0x317c081817319b5 0x25f640b8b2512fa)) (q (w 0x262e62f808f02ed 0x2a44ccc06b1a51 0x22c274499b831e 0x22544c58b831336) (w 0x205c592804312fa 0x2a44cc818c89d3 0x394440f417782ee 0x1ac05382c9094a)))) (q (q (q (w 0x24c40b818d1a52 0x5cc0c38cda894b 0x24c0bb8895094a 0x40400f84e9007e) (w 0x205c59280430a66 0x6843d781a90ee6 0x2a3c3e6410192f6 0x27c045808f1706)) (q (w 0x34bc5c1409f8326 0x2a0a04fc09f02e7 0x2d9c09b86bd042a 0x2e0c0b781751a52) (w 0x2bc054899b00d6 0x23c25f409f813e 0x2aea04fc09f0116 0x1045c18d0d1a3e))) (q (q (w 0x3b5c694416f8072 0x24c68f818d0592 0xb240ad8aba82eb 0x24fc767415b902e) (w 0x2e0c0c38b0f02b6 0x27c01f809302ea 0x27e40b810102de 0x27c080c1a10f5d)) (q (w 0x6a43b9409f92f6 0xeea04fc09f02b7 0x34a409b416f8536 0x4040b9819282eb) (w 0x22c04787cc82e7 0x5cc252c0dd02ef 0x5cc0458174897f 0x5d60808173094a))))) (q (q (q (q (w 0x25543fa86dd1019 0x40404f88211ad6 0x4be0ba812f0652 0x4e20bac9850201) (w 0x4040978175097e 0x5dc5c188fa825f 0x4be09780390202 0xf7413484450159)) (q (w 0x1d8c18085b31576 0x5d649788170a5a 0x4be0ad812f02e5 0x207a0adc91d0a59) (w 0x16b42ba89a9088e 0x1d9412385d11b66 0x27f44a6881b0266 0x342c635817d02ea))) (q (q (w 0x287c401806b1732 0x1b0c40b8b830f9a 0x14e42b4801f0ace 0x398404f882112a2) (w 0xfc0d487730126 0x5ce08080e1025e 0xbc45d6814102b5 0x4dc09c818d1506)) (q (w 0x3840b980390206 0x14e42b4801f0ace 0x398404f882112a2 0xfc0d487730126) (w 0x34ca04fc101025e 0xa5c14a815b940e 0x5ce4db82c90122 0x39843618817013e)))) (q (q (q (w 0xfc0d487730126 0x1f3204fc101025e 0x2c3c4c182af1286 0x24c730809f0082) (w 0x40401f81a90ee6 0x10b204fc12f0d86 0x27c4bd41018a7a 0x27c5a68820813f)) (q (w 0x170c59e412f901a 0x5de29e838a82eb 0x1ec21c5c1a10f85 0x118c31e44458342) (w 0x20cc618887c888f 0x24cc72b87c2894b 0xdfc1de44bf8ae2 0xc4471a830e89d3))) (q (q (w 0x1d8e2e9889a8b67 0x2ffa3b2c4dd12dd 0x5440c644098812 0x187462a8e448feb) (w 0x70c0e381ff03f6 0x22560d087bc83f7 0x4ea47dc03f0061 0x32c12d492f994e)) (q (w 0x12ac1818eb301d6 0x2144067872481d7 0x15ca01dc6690076 0x214626b8669813e) (w 0x5843e649438d6a 0x8c429580651286 0x15c2032c47b0ad2 0x1942998231813e)))))))) (q (q (q (q (q (q (q (w 0x250e3aa872c80cb 0x1992358c3d30d61 0x51c31e836505de 0x15a454c42c38586) (w 0x25ee68389b68ccb 0x308460481a90ee9 0x88c5e4830e92fb 0xafc4c386d1076a)) (q (w 0x262e0d48eb0930b 0x62c3618e1d0531 0x3a42884999857e 0x209c2b580e988c6) (w 0x61c6fc499b9046 0x2c0433b83010276 0x19de34e856701c2 0x5ca0adc6c302b5))) (q (q (w 0x24c6838e610cee 0x5ce01f86c30d42 0x3f42a380eb0275 0x116c1eb8a0713ba) (w 0x1a8449b803f0b5a 0x264418440eb8d3a 0x24bc0c64547820a 0x49c1818b388cef)) (q (w 0x3ac05641278956 0xa5c1328267177a 0x26dc1648981052a 0x1b0c3508d07126e) (w 0x4fc02181030a8e 0xfc0498677024e 0x302422240438d3a 0x7c2b8809f15fe)))) (q (q (q (w 0x19442b3898f0ad2 0x2c0418083770d3a 0x61c021852105ee 0x24c34e85470cee) (w 0x164c5364043807e 0x3a746e940ad87aa 0xcdc4f340eb91ce 0x3cc53c886310c2)) (q (w 0x99629d8960824f 0xc063c487990f26 0x20a41e0899b1a35 0x39840ad8294866f) (w 0x1dd4049843f08ee 0x1dc19b829b0556 0x166429388dd0f62 0x20ac2b480210d86))) (q (q (w 0xcde01f8567104e 0x20cc255c1a91265 0x151e01b83510eea 0xd3c49f88251495) (w 0x3417085728cef 0x209433584770afa 0xd3408281f50c46 0x151c33b83370a4e)) (q (w 0xfc2b480210652 0x15b40748e4a85c3 0xb8441a80e98a72 0x20a441188270f26) (w 0x15a401085670b32 0x24744f383cc85c3 0x2fba19bca790ade 0x10fc09983cd9cc2))))) (q (q (q (q (w 0x22fc5e1829b0126 0x1eac3e18883169a 0xcdc26e88f5057e 0x253401f85690d86) (w 0xd141a7813388c6 0x1842be45478652 0x7d44788c5d0876 0x1b0c3258349020a)) (q (w 0x27a2030c03f0ad2 0x118c66885fb0836 0x4ba33bc6c30476 0x5ec33b81d3181e) (w 0x4be2b480210ace 0x196407b84db13d5 0x3884188856d028e 0xafc1c3891d13d2))) (q (q (w 0x4bc40d87e510d2 0x15a40108463129a 0x151c030813306a2 0x15a4010803f0652) (w 0x51c07b80a4825f 0x247418884db09b2 0xca415f84630ada 0x182052c8750fe2)) (q (w 0x14e40974061868a 0x4ce0308821025f 0x7dc14c822304a9 0x1640a781890386) (w 0xbe417d81850302 0x263c29983290d86 0x1662b3803f014a 0xa5c774852f0531)))) (q (q (q (w 0xdb40e985750dce 0x4bc43b8059061e 0xca43618133057e 0x16601f85690042) (w 0x3b40a083911841 0xe1c1888365077a 0x1644098863057e 0x18401f83290ace)) (q (w 0x11dc156867c80b3 0x15a436180931cc2 0x2d343d34061807e 0xb8419480590062) (w 0x15cc3d6836a80b3 0xf041c08e8b014b 0x1e543c5879b077a 0x8419480310f32))) (q (q (w 0x30241ad87ea825f 0x194430086130c7a 0x118c1bf86bd0d7e 0x4cc299893c8267) (w 0xedc61780b08267 0x4cc4098c0f1b86 0x25f404f40b18042 0x1afc32885330ae2)) (q (w 0x18ac2e186010d32 0x23e40308b370c5a 0x2f342b385690042 0x1b9c11d857c80c3) (w 0x4ce36182970526 0x25444fe8e7d0f5d 0x18409981d3181e 0x159c3618c430162)))))) (q (q (q (q (q (w 0xdfc47c803f0ad2 0x2c6607823080c3 0x16ec5bd86f30af9 0x14cc05881d30532) (w 0x9b435d86bf0d26 0x14bc01f85670d86 0xd3c194834d00c2 0x2c61bf88f906a2)) (q (w 0x2c44db80930565 0x1b0c1bf88f900c2 0xd3c1a6803f0652 0x37841b1406186a2) (w 0xef2058c2bf181e 0x1840b780b1013e 0xd3401f83290d86 0xb842b48567025e))) (q (q (w 0x23d4334406180b2 0x24741af82550163 0x14cc04983bb045a 0xd1417c893f134a) (w 0xfc19485670ad2 0x9a413c412f8536 0x7d4478843b1c1a 0x8540978355020a)) (q (w 0x4cc621412f807e 0x5be361834903ea 0x2f1466a85f104f1 0x23e40b783551dd2) (w 0x275c624416f8d86 0x16fc04b818b036e 0x86c5e2829700be 0xd541d4820f043a)))) (q (q (q (w 0xfc2b486c3128a 0x23c4099843a8437 0x86c1a4810503ea 0x4ce01f856902de) (w 0x1b0c14985f11491 0x86e24d848282df 0x158c2f885db14d9 0x3640c4814f052a)) (q (w 0x3f42b485670d86 0x31bc0b781f703f6 0x72c0e3803f0ad2 0xbc432d82fb0436) (w 0xd1417c893f05fa 0x842b3812f0266 0x289459d412f8ad2 0xc467d87a50267))) (q (q (w 0x15a41948061025e 0x15f202cc05905c2 0x8547748bc5048a 0x14cc49f898e80c3) (w 0xbe40e5804e825f 0xcda027cc61048a 0xc7c471890d09ba 0x4bc0278c1f02be)) (q (w 0x24140a982450afa 0xbc44a58c61003e 0x1b0c1a2834f05f2 0xfc19485670ad2) (w 0x23c41b88920809f 0x8dc12280ea82df 0xa544c4888681d7 0x26da075c98f01d6))))) (q (q (q (q (w 0x7c0758ead111a 0x54c0c3818902de 0x1842b485670d86 0x3ada0b7c04f007e) (w 0x11042b841fb9d5a 0x7ec4c780eb0126 0x1841bc85670d86 0x7c0b7803f009e)) (q (w 0x2b400840eb8ad2 0xb7c075839f1b2a 0xfc03085690d86 0x5bc1bc837d009e) (w 0xc6c134843a8023 0xdf41bc801103ea 0x5bc027803f00c2 0x36540568dd88023))) (q (q (w 0x1840278011046e 0x462b486c3007e 0x252c0a9812f0ae1 0x22ac3c7404f8ace) (w 0x2742030c32900c2 0xef43d385711c1a 0x166445580e90002 0x37443cd879506b2)) (q (w 0x1e5c027806106a6 0x16400880310f32 0x462b385690652 0x174c5a98bcd0df5) (w 0x33ec68885330f12 0x15cc2b888dd0f4e 0x1e741ac859901d2 0x443cb879b0f2a)))) (q (q (q (w 0x15a42b387990062 0x166407487a6809f 0x1e5c3cd87950f32 0x2c042ea8dd080b3) (w 0x15cc030c4d71a22 0x2f1c5e540e98062 0x15f42f882490f82 0x9e42a183d314da)) (q (w 0x1e22075c5690d86 0xddc3e981411742 0x29a417b80ea825f 0x18042b785330d7a) (w 0x3a467d812f061a 0x13c3cb879908c6 0x441ac803100b2 0x15ba074c5670ad2))) (q (q (w 0x3ae29d803119f6 0x14ec07580610add 0x16407483a30f12 0x15a40188799009e) (w 0x13e1ac80110ace 0x10e49b81730085 0x310a02cce5b0ef1 0x14cc15a8675156e)) (q (w 0x15c431e8eb10536 0x19443618e5b0c5a 0x7c2e1805908c6 0x28a402185670ad2) (w 0x15cc26b869d0d42 0x3a601f89370246 0x275c2be80971009 0x15a451488cb11c2))))))) (q (q (q (q (q (q (w 0x58c33840eb807e 0x7dc452857c825f 0x5be3618097183e 0x24c1348cb70565) (w 0x91436188a50526 0x32d42194173807e 0x5cc0f58b131282 0x2f1c5cd837d0192)) (q (w 0x32840dd815f01fa 0x159c3618d43048a 0x50a064c03f0ad2 0x15a400f803f1266) (w 0x6d40af80fd031a 0x5bc064857d1492 0x48c097856901d2 0x32e40da40e9807e))) (q (q (w 0x2f1a0a1c03f025e 0x28dc7468441033a 0x7dc0a180930516 0x15f4056803f03d6) (w 0x39ea0a1c5690d86 0x329c07284d7180a 0x4dc09e815306de 0x3ac013818d0a5e)) (q (w 0x2b6462e82970532 0x50c3738a490b82 0x159c361857d015a 0x3a42b4803f0246) (w 0x2e9c0758704804f 0x6240648441134a 0x229414980970126 0x328412280e90d86)))) (q (q (q (w 0x48c0978567004e 0x3adc39b40e5807e 0x2f1c34d86a10bc2 0x7dc0da80c902be) (w 0x328407281eb0b5a 0x1b0c0138d43048a 0xfc091812f0ace 0x162013c011009e)) (q (w 0x218426b86a10b86 0x13e61089330ae6 0x24cc26b804310c1 0x2662064c5670ae6) (w 0xc546e181d3076a 0x26140a0818d01da 0x8436180930192 0x9c41382bf0ad2))) (q (q (w 0x4401f81231026 0x159c0278567023e 0x47c01380210022 0xcbc0f8404f8ad2) (w 0xf041df84db0656 0x3262cc857312da 0xa6c01087a90f5e 0x634076831481cb)) (q (w 0x7dc0da815101d3 0x1b0c14c8e6103a6 0x269416e40eb807e 0x3640b884828287) (w 0x15a42b380fd01ba 0xa240dd8c5c81b3 0x15a43618097012a 0x1b0c06c8e6f02df))))) (q (q (q (q (w 0x9c01f81230286 0x3aa06cc11f0022 0x39206cc0d90312 0x48c2b4802104ca) (w 0x47c0138011007e 0x1cba072c441009e 0x37409d81370812 0x25c0c5828902de)) (q (w 0x4a075c03f0d86 0x3a40a88cbb0956 0xa6473081d303ee 0xafc07280d901d6) (w 0x84008803f0d86 0x4e2b4811f004e 0x15a405881750d41 0x4401f812310a2))) (q (q (w 0x322009c013023e 0x6a440687cf0536 0x8400980c98eea 0x4401f81230ad2) (w 0x2fba009c11f004e 0x48c06440d98d3e 0x47c01380210022 0x14ba064c03f0ad2)) (q (w 0x4ec09e80e1007a 0x3963688850807b 0x31c0b6803d01b1 0x9446a180e50276) (w 0x1b0c0c6814100c6 0x9c00881230ace 0xa141118569023e 0xf6130803f050e)))) (q (q (q (w 0xf407e810301b1 0x4c14282870192 0x4e01f85690d86 0x5f40bf82bd0089) (w 0x8e400780e11a42 0xafc1d6400f80b6 0x159c0078d290376 0x8402784630022)) (q (w 0x3b42b4811f004e 0x7ac081818701fa 0x1b0c009818b052e 0x135c53c400f807e) (w 0x1162c880ac807b 0x118c73e89bf0f5d 0x10c4df80b0815b 0x11401e80ad001e))) (q (q (w 0x9c076804f0042 0x74c08f80110246 0x3f40c5810301b2 0x3e01f86c30ad2) (w 0x20944f48e511069 0x20bc53c842109ae 0x3c3e88a07048e 0x3f40c5810301b2)) (q (w 0xfc361804501da 0x9c010804f08c6 0x311a007c569023e 0x1a84009813d1646) (w 0x4401f81230086 0x1b0c6b140ad823e 0x37426e88428193 0x4c09d80c9036e)))))) (q (q (q (q (q (w 0x13c2318011007e 0x15a408f80270042 0x4f206cc00f015a 0x7dc14b80130072) (w 0x4401f86c3012e 0x11042b940e5823e 0x3240db80dd01d3 0xfc00980d90276)) (q (w 0x3c072811f0022 0x18c06381b681b3 0x364049818d0276 0x47c008803f01ca) (w 0x1b443e840c7801e 0x1b445a8851081b3 0x50403180d9029e 0x16fa06cc22308c6))) (q (q (w 0x24c1458137188e 0xfc3618e6101ba 0x3641c880e881cb 0x13c06384d710a2) (w 0x4409185690042 0x3c2b3811f004e 0x3940dd40eb807e 0xa2c37380eb0192)) (q (w 0x3641c88013031a 0x9c010856713ae 0x2144007804f0ad2 0x4401f8123018e) (w 0x3b3c56540c7823e 0xa5c00982c90072 0x3c063809703ee 0x1b0c2b480450ace)))) (q (q (q (w 0x47c0138011007e 0x39840a881b4801f 0x263c4ba87ae818f 0x24742998c8f0a76) (w 0x6340a080c70193 0x1ebc46c8dc2818f 0x36601e8043028a 0x3642228b510ae1)) (q (w 0x15a401085670192 0x106c299850e8193 0x2845f7806902fe 0x84231803d1a42) (w 0xfc36182950ad2 0x3f40c380c901c2 0x4c16480c701da 0x1142b38299052a))) (q (q (w 0x8402780110246 0x100c2b4811f004e 0xf6361803f001e 0x72c69180e100f5) (w 0x310c06e81c080f7 0xa4c0c4809500f6 0x24c0c584e30d86 0x24cc421407b807e)) (q (w 0x1ec2208e83015a 0x24c0c58013178a 0x118c0078403007a 0x440138021009e) (w 0x15a4022811f007e 0x379448e400f8d86 0xf60418ec48027 0x28d2027c98f0ae1))))) (q (q (q (q (w 0x1084260407b99f6 0x15c47258b1d0a0e 0x1f543ae86f50e36 0x105c27584e7079e) (w 0x20dc34085991d16 0x2d4a050c7011092 0x1c3c11f86131716 0x2b6010898d1416)) (q (w 0x3c03d80a1108d 0x1ee25185670ad2 0x174c3398ee500c1 0x33ec688869d101e) (w 0x1e5c180857309ae 0x1ec00880270062 0x1b0c2b480450ace 0x1884362800f801e))) (q (q (w 0xccc1de40118002 0x5840b287d0804f 0x2a6c3b7886a808b 0x21642ca83d90b22) (w 0x1ee5a485f680c3 0x38f46348e4f0fbd 0x31e29986c08143 0x40fe83291d35)) (q (w 0x73c0e4861f0c3a 0x36649b8aa68193 0xea2072c5671211 0xca460640eb8aaa) (w 0x22bc13b8e6c823f 0x2f043ce4143839e 0xafc0a081a7102e 0x474a8b93077e)))) (q (q (q (w 0x1554554864e828b 0x73c35c88f90752 0xf6c0e685970b22 0x3ac47641738b2a) (w 0x3ae0e681cf11f2 0x1eec3be81551c81 0x73c0e481a10352 0x46c48f4175839a)) (q (w 0x1644467811302ff 0x1dc43be419d8b26 0x73c0e481a91272 0x28c447641fb839a) (w 0x3ac42c884b03f6 0x3c0308dea83fb 0x1b140e681c9039e 0x1860b980eb03fa))) (q (q (w 0x2164000822b12b9 0x7f4539886683fb 0x411585930b22 0xdfc2aa86c083fb) (w 0x7f469281450f76 0x403382a310d6 0x16542cb859100c2 0x1860b9882b039a)) (q (w 0x21ac19480c901b1 0x415181450776 0x20ac0e681cf0392 0x18447c837f02e6) (w 0x1dbc0fd884a80cf 0x18844358deb0ae2 0x14cc42c80670c3e 0x73c03088ed01d6))))))))) (q (q (q (q (q (q (q (q (w 0x24e2030c1cd0392 0xa442b8814111be 0x1843f983870a72 0x73c0e481cd1056) (w 0x3260d3865c80cf 0x419487e90339 0x1843f98b15169a 0x19c42c85651056)) (q (w 0x3660e781c9039a 0x6a40ba80a30ef9 0x7340e781c901b2 0x28e03388590aca) (w 0x63c000807f02d1 0x69c0ba879d020e 0x9c08f40d98aca 0x261c0a080d9169a))) (q (q (w 0x19c42c80a3102e 0x20ac03087f3070e 0x73c0e481cd1bd6 0x12450a8e2a80cf) (w 0x20ec3ed85870c06 0x187c03d40a38552 0x2ac400080a310d6 0x20ac2c88571162a)) (q (w 0x7340e480610fe6 0x5ec720407b839e 0xa444cb814110d6 0x24c50b88590a72) (w 0x1eec03087f3070e 0x1ec0d4877d0342 0x37ac41580670e1e 0x28e0e781cd0392)))) (q (q (q (w 0x24dc60686cb11d5 0x28c0008e9b0652 0xe1c6f580670e1e 0x73c0e480610fe6) (w 0x1d4a033c82b039a 0x19c2c8861d039a 0xca434d8aa68147 0x7340e48597061e)) (q (w 0x18742dd81d3039e 0xafc40b85910b26 0x164405188cf102e 0x28e033882b0b26) (w 0x5d419486310ae5 0xcc6e582bf061e 0x16ec2dc881703a6 0xf542c88621119e))) (q (q (w 0x21cc03385930b2e 0x265c29c8859021a 0x20ac1c380a310d6 0x7340e480610fe6) (w 0xa8c0a24033839e 0x28c43580330002 0x72403087f3070e 0xce41581cd039e)) (q (w 0x37ac03d8e8d142d 0xad474a8001119e 0x50c457870f06e6 0x152442c87bb0d6e) (w 0x165c2c889970a72 0x1843f983870b26 0x20ac0e681cf0392 0x32442540678066))))) (q (q (q (q (w 0x106c0008a97162a 0x17f46f586c30c3e 0x88c0a0850b1ada 0x22bc15a844306ca) (w 0x1644019806710d6 0x1843f983870b2a 0x20ac0e681cf0392 0x1e7445d87ba8067)) (q (w 0x18601981a70342 0x15c2033c1990065 0x1aa4754407b80c2 0x19c00080611be6) (w 0x1b0443b40a380f6 0xdfc03d85330146 0x18403380011be6 0x292030c5950b2e))) (q (q (w 0x161c1de83bf05da 0x184387883b0fb6 0x7340e487f30a8a 0x19e29988ed039e) (w 0x397c033856702e9 0x16542c882d310d6 0x1fcc29c88590066 0x7340e4853311da)) (q (w 0x23ec0504067839e 0x69c0d4879d0efa 0xf5403380011be6 0x14e442c83db07b2) (w 0x23b43f985490f76 0x73c0e681c90a66 0x19c1bf888e80cf 0x23b43f9853910b2)))) (q (q (q (w 0x73c0e680330a66 0x37fc72640338392 0x734030856d09ae 0xce01981c9039e) (w 0x1c22030cde91115 0x2f407382e506c2 0x14542878313062a 0x122404c40678bd2)) (q (w 0x1a3c329806080f7 0xcc1ee40a18d16 0x296019889c8147 0x2a05ec0330a9d) (w 0xcc4ec400b8066 0x36601986fa8193 0x2cda075c0330aa1 0xcc563410d8066))) (q (q (w 0x50e0198b24823f 0x310a0a2c0330ff1 0xcc6d341738066 0x676019872482eb) (w 0x1aca0e4c0331bb1 0xcc52341cd8066 0x7ee019866c839f 0x26da0fec0331371)) (q (w 0xcc394421b8066 0x8b601988d2843b 0x14ba118c03308f1 0xcc3da423f8066) (w 0x156019805484ab 0x2f82132c0331625 0xcc46242798066 0xa1e01988e8850b)))))) (q (q (q (q (q (w 0x245a144c0330729 0xcc5cc42918066 0xb2601982c8857b 0x2992169c0330a11) (w 0xcc58842dd8066 0xee019803a85bf 0x56a170c03312f5 0xcc056415b8066)) (q (w 0xefc24b8e248067 0x2b672f8997077a 0xad425c845d06b9 0x115a172c0f30622) (w 0x14cc12542ed89c2 0x5d431a42f789ae 0x2ac20bac1cb068e 0xbe61c38b4d040e))) (q (q (w 0x114a17dc25716f9 0x355a180c3c7078a 0x1cc463a89b304ca 0x18840bb82450f1a) (w 0x59c28b41778a7a 0xc7e333864e861b 0x7220a5c14b0611 0x5f20bac17503da)) (q (w 0x343a02dc06300b6 0x19444b840638736 0x7b631e831114f2 0x330a19bc4ff03f5) (w 0x444471435b855a 0x20140ff435d822e 0x2e6c10d41ff914a 0x187c122880518f2)))) (q (q (q (w 0xd8664a8c1686bf 0x15bc0188cfb14a9 0x714564436d99f6 0x1a84477885a86df) (w 0x1e6401f83511452 0x1b0c2b984d709be 0x243a1b9c569108e 0x112422d43958d86)) (q (w 0x24c1578041014e 0xea61a8840f1842 0xabc0208093015d 0xdcc5f983a91842) (w 0xa5a1b9c3730eee 0x314361803f1d1a 0x87c10c813f027a 0xd440e286170d42))) (q (q (w 0x112408640c5886a 0x10404980af014e 0x29e21a80c5007e 0xfc746818b16c9) (w 0x2fbc12382da815f 0x260c73081e9098e 0x71c2b486c3052e 0x11340be413f838a)) (q (w 0x7140e383ab04de 0x7a41ca806c83d3 0x37462382110dc6 0x3a3404b8189015e) (w 0x110405187c7027e 0xfc27e8351014e 0x29e21a80c509f6 0x6fa0f4c10514c5))))) (q (q (q (q (w 0x1ecc2e883f916b6 0x1b8c73081e900da 0x85c10c8441015e 0xfc053820d055e) (w 0x10d41a880c509fa 0x62449340a78ad2 0xd440538e86815f 0x24c09f807c818b)) (q (w 0x4f203ec1c50082 0x1a8414b821f0316 0xd440e286c30c2e 0x135c05385728317) (w 0xfc062818b03d3 0x20c450986e2818b 0x140425080d88317 0x23fc69686c30812))) (q (q (w 0x15a4062818b041e 0x15a4333888881b3 0x83406c8580841b 0xca41de40d991fe) (w 0x166c1bf80a70423 0x154a10bc8ff0942 0x85c42082931be6 0x274c2cd85f106fe)) (q (w 0x1b0c1e984a10932 0xa4432f820d014e 0x15a40628d2d01b2 0x13a435d421791fe) (w 0x22ac0008c650be2 0x140420a86e30652 0x16bc10680d9042e 0x29c2b486c311fe)))) (q (q (q (w 0x15a418f40d9818a 0x1edc3dc8580842f 0x191c2b4894905aa 0xa8c5588b7e843f) (w 0x288a123c001147e 0x91c43f826f952a 0xc9401080ed0f8e 0x1a8430b82190dbe)) (q (w 0x7142b4834b16d6 0x36406280a706e6 0x2a542b9421983d2 0x29c06280d90ad2) (w 0x15a4357801e81b3 0x2ae4235836a848f 0x1e6c3c5856f1c42 0x27843288201048e))) (q (q (w 0xc0429c8569003e 0x29c06281e90432 0x1b5a053c37301b2 0xef414f829d05ce) (w 0xcc455282d70622 0x2ba062c301034e 0x2aac10e4097812e 0x15a429186c301e2)) (q (w 0x207c3958818815f 0x124c12c40d98546 0x3b8419785730ae2 0x37cc45582eb01b2) (w 0x21c04286c681b3 0x51430a40878602 0x23341448581082a 0x22e421686e30e72))))))) (q (q (q (q (q (q (w 0x39a0a2c6c30b5e 0x145466e81ed1016 0x206443287e110fa 0x324c3b783e90966) (w 0x136c26e894d0842 0x111a0f4c30108c6 0x7f415f869d0ca2 0x1c9c650823b105a)) (q (w 0x1e7c43c887d0ba2 0x7c2b3800f0b06 0x6c44f541ed8ad2 0x3d407b891908a6) (w 0x135c0f683e7097a 0x136426f84db09ba 0x3c2b381e908c6 0x3e20f6c569003e))) (q (q (w 0x1b9422380810172 0x10c39186510ee6 0x8ec0fe8e8b0d3a 0xf9c2e88727097a) (w 0x23d43c888191036 0x7a40f68815013e 0x135c231800f0b06 0x136426f84db0ace)) (q (w 0x3e61808569003e 0x6b400e8add03c5 0x15ec2d085a70b92 0x1c8c39086ff0e96) (w 0xc0420e842107ce 0x162c2c485a0803b 0x136c25e8453003a 0x7c13a83e709b2)))) (q (q (q (w 0xbb20f1c0f90ad2 0x2b4411f829900fe 0x6b434c86a105fa 0x169c2c585c303a6) (w 0x159c36185750b42 0x15a400f83e70b32 0x96c069872683db 0x16642e881ed0852)) (q (w 0x2212069c567014e 0x19240368c931c96 0xf9c2cc80d30b02 0x220a069c569003e) (w 0x7c0f6c3e71926 0x8144a741fd8ad2 0xc5417583830292 0x88c1b183690622))) (q (q (w 0x96c3938825056a 0xc042b48567015e 0x7844f584528403 0x174410085750b4e) (w 0x207c43887ed03fa 0x117423284b101a6 0x135c2cc83e703c6 0x7c26c84db09ba)) (q (w 0x1ff2069c0f90ad2 0x4ea0f1c2d30a52 0x16c4181874501a2 0x7f62b4856705fa) (w 0xfac32782cf0d61 0x7ac47b81e303fa 0x14f405782c718ba 0x1e942b386c309ae))))) (q (q (q (q (w 0x15a400f84df09ba 0x19c15381e4815f 0x1be402581d10112 0x12cc20886f50db6) (w 0x14542b580e707d2 0x21c426d894d08a6 0xc0426e88830842 0x226257845280cf)) (q (w 0x2bc441842100ce 0x9d42b3881f10fa 0x3e42b4801f09ba 0x174c0a1406781a6) (w 0x1efc057c89b0496 0x141c2b888dd00da 0x12bc26b84530842 0x20d20f1c569003e))) (q (q (w 0x73463c86c7028e 0x77c03f804b01ce 0x92c4078cdd10ea 0x14cc2b583e90282) (w 0x25344f484530a2a 0x136c36184d70842 0x51e1808567014e 0x796299824b0261)) (q (w 0x7942b880af00d9 0x337c0a388dd0f7e 0x15a400f84d703c6 0x2be07c80670ace) (w 0x21e42108089028d 0x15a400f80af0fc2 0x22607c806701a6 0x14f400183410399)))) (q (q (q (w 0x2be2b380a70f1a 0x1dfc0d48e4b10fd 0x9a413682ad0dc2 0x1e7c0ef81cd15a2) (w 0x19c0538089015e 0x135c26f80f901a6 0x19e2b4801f0ace 0x1c82044c65107d5)) (q (w 0xae41e08b971d16 0x194419480a7088e 0x90434c86a107e2 0x23ec3c8879b0f16) (w 0x33ec26d84df09b2 0x135c0338001007e 0xc042b4801f0ace 0x15dc4a1857080cf))) (q (q (w 0x10c2e18c210b42 0x7c1f388570d42 0x159c2b4800f10b6 0x73c56940438602) (w 0x217403f8ced03a6 0x39444738c7702f2 0xd4442d85830d86 0x1aac76986ac81a7)) (q (w 0x170c34c86030ca2 0x15dc67685a103b2 0x3e618088570fae 0x217411d8db306dd) (w 0xd3c473886301f2 0xf9c021835101a6 0x1b0c007858310b6 0x159c4098569003e)))))) (q (q (q (q (q (w 0x176405a4043807e 0x1bcc610843307a2 0x17441b7829b055a 0x159c1b986c3015e) (w 0x209c1bf8c4a816b 0xf045a683bd0536 0x151435540d38d86 0x1a7420c86510c12)) (q (w 0x34c194832f0656 0x2174129886300da 0x16b40498ad281a7 0x10b42c0840700b2) (w 0x226c12585af0b86 0x239c40980b501a6 0x10c0ef856706e6 0x13644308799007e))) (q (q (w 0x19c26e84db09be 0x135c2b38569003e 0x16623688888087 0x6b40d98dbd0fc1) (w 0x1a45c0818280cf 0x1b0c04a81511302 0x1be01f823900de 0x316c1bf81410f05)) (q (w 0x213205ac2d50e16 0x259c33840d39542 0x15a07cc6c31942 0x5240288ddd0412) (w 0x39c43f87bd0d8e 0x21943f089e90a76 0x24ec231894d0a66 0x2b841f08421153e)))) (q (q (q (w 0xc04426887910b6 0x15c259845280af 0x2134210893b016e 0x337202bc87910b6) (w 0x7a406981051442 0x24ec0a080571b12 0x21e442d8421109a 0x297c109863480af)) (q (w 0x384c5f740b78696 0xfc3de85d11cc2 0x143c3cf81410a76 0x1b0c02b86a71276) (w 0x15a442684631032 0x136428140e790b6 0x12dc07b80f509b6 0x20640738451097a))) (q (q (w 0x15a4426846300fe 0x10c2b640e790b6 0x5260fa8952828f 0x120c1c301044d) (w 0xc0436940058602 0x78e18086d4839f 0x15320f2c301084d 0xc041e741e98602)) (q (w 0x806180872083fb 0x1c8a102c3010fa9 0xc0436342098602 0x8661808aae8427) (w 0x1cb2113c3010fed 0xc0457e42418602 0x96618089e2848f 0x38aa136c30117cd))))) (q (q (q (q (w 0xc044e242918602 0xa7e180860e853b 0x1ca153c3011d71 0xc042de40738602) (w 0xb3e18084ee855f 0xb5a169c30106d5 0xc0476942d78602 0xb9e180831c85b7)) (q (w 0x16215ec1630579 0x16042b4806d041a 0xbb62b4852280b3 0x31aa180c5650ac1) (w 0x3c057407b80f6 0xc0e294871e815f 0x3a9215ec0070579 0xc761df83bd0556))) (q (q (w 0x20344108beb0ee5 0x20bc5868882863f 0x14aa1a8c8851036 0xfcc471436988f6) (w 0x32e07180cb0146 0x1c2a150c2a10df9 0xdbe194836b89d2 0x1fcc1a28a0d0add)) (q (w 0xc340a9898f06de 0x20d428b8645041e 0xca42748128841f 0x90c6a088f08253) (w 0x57c2f1408d811a 0x414322851702c6 0xb5404681291356 0x23641a86830b02)))) (q (q (q (w 0x2343dc8abd041d 0x23641a82d50d06 0xb54364884f0645 0x175c5c8888a8253) (w 0x4141bf8c5b0f4e 0xc8c094821f030e 0x15a44a482d50dbe 0x178c322420f8ace)) (q (w 0xdac0b1815f030e 0xca40468dc718b6 0x15a42b38949041e 0x134a107c2d506b2) (w 0x1a4436689490d2a 0x58c0af88e30bc6 0xdac10786450a2e 0x2341a583470fe6))) (q (q (w 0x2a42107c32906b2 0x213c471839f02c6 0x87e16a810f022a 0x1fcc10f830d041d) (w 0xd6404683470696 0x90c6f98000811b 0x238c1bf816306fa 0x23432386c90252)) (q (w 0x69c3d3408d85aa 0x4a60468517020a 0x4a40a981a10f89 0x9bc42a408d811a) (w 0x21543d380f30253 0x87e0218572841f 0x238c2e8816515ad 0x306c0ca819301fa)))))))) (q (q (q (q (q (q (w 0x166410f8d2b0002 0x3104229807f060a 0x83e107885507ce 0x106c07287ff15ad) (w 0x3104229800100fe 0x166404685831a56 0x83c410885507ce 0x2eac0b28d68811b)) (q (w 0x222c54a8197069a 0x2b5c49985730ace 0x200414c426f90aa 0x554471892503e6) (w 0x65c0a0816102ca 0xb0a0b0c8350ace 0x8640fe801d0eba 0xb4c26d84d90962))) (q (q (w 0x218c20e89330ae6 0x1fc137861f02c2 0x34ac62084530002 0x21d4076808d106a) (w 0x208442a83e70fe2 0x1774137401d841e 0x32cc000807f0482 0x310404084530eaa)) (q (w 0x13642b884bd1a56 0x4a46fb8a23020a 0xf9c1078821003a 0x7642a87f110ea) (w 0x12cc10c875505a5 0xe040f8408181ea 0x18b41e083bf0416 0x43e0878270811b)))) (q (q (q (w 0x247c19382cd0435 0x1c0f98c7319d2 0x1441b241298d86 0x84c367405186c6) (w 0x370c1da836282c3 0x36c2f241f1857e 0x83e202855e81b7 0xefc1e0857305d6)) (q (w 0x9be2ce863a8483 0xde2161c6c31c8d 0x2fb2130c26104d2 0xe844d340ff81fe) (w 0x23341d786bb0636 0xd02186c1f519a2 0x97c120431b98ee 0x30e21a0c62d0c56))) (q (q (w 0x19447104359816e 0xbf4178852c86d7 0xbf62b5868c85e3 0x6ec288845d04b5) (w 0xdce0d4878686df 0x1174610898b0a21 0x15a40c881411616 0x23c2208117160e)) (q (w 0x309c53d860c872b 0x117428a84210352 0x1fc2b482811616 0xa0600082a31842) (w 0x16c4239807b04e5 0x21bc01481350016 0xc9451e83270e7e 0x2c1c45d83950502))))) (q (q (q (q (w 0x23c60d80090882 0x45c0c881410056 0x113c360400b8ad2 0x50c09b8a83030a) (w 0xe540708c9b074a 0x2de427b80a50882 0x23c08b800b038e 0x6a43bf400b8046)) (q (w 0x15a400581948047 0x23c3b4400b822e 0x2e08b800b18b2 0x8fa014c2230bf9) (w 0xae14b8299042a 0x2c1a03dc107160d 0x1da209ac1a71802 0x1ee09a807b1776))) (q (q (w 0x41c0c7808b12b1 0x15a403d89c10882 0x256203dc91b0016 0x246c03d816502aa) (w 0x76c45e407b8016 0xcd42cc8053039e 0x13e41c5868917be 0x4005856909ae)) (q (w 0x20e40d782250452 0x50408386d1057e 0x1ec0b680d50166 0x2a8c53740538002) (w 0x35ac2228053013e 0x13e403f81070ad2 0x35458f84f709e6 0x2704220807b02da)))) (q (q (q (w 0x1164210864080a7 0x9c448384d507be 0x41c2b4807f00a6 0x2bfc0b680d51382) (w 0x41c2b4819500f6 0x41c2b481911382 0x22c0ca40539382 0x2704083844100a6)) (q (w 0x20e449540538ad2 0x1f643ad80150002 0x50447281a71d1a 0x15a40c88195192a) (w 0xd8404f807b0016 0x24e45f8401580a6 0x29a434c40b3820e 0x70c2fe83550c02))) (q (q (w 0x11d424e81bb036e 0x4e409d8b1f0082 0xd8400584f301c6 0x35605983d70866) (w 0x354071c93917e5 0x14c03d80b3002a 0x5602985691c9e 0x38a059c1070869)) (q (w 0x53c54740d580f6 0x2a9c17e836e81c7 0x8ac3ad41358e92 0xff41c3836716c2) (w 0x13e433f831711c6 0x400581bb026a 0xd8404485691ad6 0x70c0dd87d907a2)))))) (q (q (q (q (w 0x38c0df81c10372 0x15a4005865500ea 0x13e430e8d568113 0x48441c8b1f0eb6) (w 0x27c03d80890912 0x1f440da81bb06c2 0x195403a80e3037e 0x15a46b580010016)) (q (w 0x1d6a044c5690f92 0x17f415f83871d2a 0x6ec0db87d111c6 0x2642ac844b192a) (w 0x35ac00080890992 0xd8404f800b01aa 0x1ec00a80b30caa 0x3a5a044c0530ad2))) (q (q (w 0x28a06ac7d101c6 0x1224090c5691342 0x1b74065413580f6 0x336c1948355050e) (w 0x6fc052840d027a 0x47c09080a30386 0x24e46b58001026a 0x2c64a87d90376)) (q (w 0x15a432a836100f6 0x2b5404e82de8147 0x28c3e88e9701aa 0x5405986550016) (w 0x276044856900a6 0x4d40a782dd05bd 0x27404c855b086a 0x14c03d80b30112)))) (q (q (q (w 0x325422f4015802a 0x262c2b6407b8016 0x15a4626807a8113 0x14c00a8769020e) (w 0x14e05f888a802b 0x1ee4c383b51b85 0x2a204ec5690659 0x642020c0410862)) (q (w 0x15a44e081071122 0x10d2005c0150016 0x2e00a800b1176 0x400ac0c50fb1) (w 0x2ff40d587170332 0x29666b89788147 0x22ec02380ed0145 0x6dc05283610f9a))) (q (w 0x393c4aa811717fa 0x5460040a38ad2 0x15a40ca8a1701da 0x5664a81ab0e2e) (w 0x52054c1690e85 0x2a664a80a900fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425454),(1,1121525515335147634),(2,1805962143481282566),(5,1761313),(7,15503974515),(8,15503089710),(9,4421951575019205511910156113993754),(10,64985555721512485321629743),(14,9298122851646504697873),(15,14362787926),(16,14362820694),(17,126453501706273),(19,66524480462880),(20,1062978719843958827),(21,8781483443984602022030),(24,10200817688),(25,42041886276019764882015142779836235862),(26,463920795304517715),(27,127005338443921),(29,8338914727845095194738),(30,6752183897313234911249),(31,14966702233),(32,579421832332866252328286666892),(33,14966767705),(34,986390583378493498),(35,8191322728968790089752),(36,1012672735015357640706493792288),(39,138553096110112),(40,32989308665867),(41,9298276034512545579063),(42,604181540218852525506794217586),(43,8634112174271495037030),(44,75264266383187686667993121),(45,846770748727132299),(47,1071953480082833547),(48,1135043459901522009),(49,842272646657949843),(50,986406528108871734),(51,15435751459),(54,9298280538114655928353),(55,70730388677192518240247947),(56,86321730297995),(57,14942272559708702466054),(59,1139514620849135674),(60,121510397894811),(61,4243016879569996300310),(62,37056652398461499514409124310803366002),(64,30226576985631638627303447),(67,1751926095852224527),(68,1135026962529189921),(70,36271538048521523974914080),(72,53199193202678539496857735),(75,71032619992485685657419890),(76,121510666362994),(78,972895730301067417),(79,12214255649),(80,76171477184619046373228600),(81,118210050629777),(82,8080642281020415205514),(83,1121518917392867442),(84,69521167434933889445322799),(85,74961887160650264221007992),(86,309521281802273096545536852000),(87,9187537021628348547247),(88,136353804632118),(90,581888342498483235556864786523),(91,1121515067021910185),(94,139103053766856),(96,51133397819406),(97,8671010163816297185394),(99,1139544861982556253),(100,136903762043084),(105,1035945572240769113),(106,544749838129087620180164952097),(108,1117019163639275552),(109,4243233078741328805926),(111,9335174026812032729202),(113,990878239953150092),(114,120409073827982),(115,69521462857582834048876559),(116,10470162520),(117,9335174018015335997554),(119,6107627597),(120,1058470169796796589),(124,581900131001166700160738517107),(125,960671695807917995167299452962),(127,1040432131384664214),(128,9003069580891253350514),(132,6863013050369298194547),(133,486447589735489583),(134,136903761952921),(135,1035946124077326450),(137,1117019166324744326),(145,1040432681274695833),(146,1035946125889323158),(147,623996741243946144036853047321),(148,67404477456565945586794631),(150,8486524694388450672815),(151,842273197621600371),(152,1135035763588415581),(153,1139477232084254752),(159,37056652398461499514409126510363525234),(161,139103053611165),(162,626472923997180124048473301106),(163,14966767708),(164,1040432130981781618),(165,75264671999860084890083478),(172,71939572589096243238879400),(173,37055922226764007897150365405751165062),(176,247603725516224686323537100806),(183,8523400162089240772751),(184,9187437916593593720982),(185,8781460923787441963176),(186,9187320822454533054599),(187,8671010148973964288114),(188,1053968771273375758),(189,8670974137219241312424),(191,7932937721842857205875),(193,264949393471234821048244518918),(197,626472924144713527747822157938),(204,14429937839),(205,6641602578040793268257),(206,986406526230118514),(207,85772108693537),(209,842266599142613106),(210,15772377263),(213,80273610948643),(216,7718191139),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,95117554827398),(225,99515601338502),(228,98967590625448),(230,1004401684494221426),(231,1823976541990764550),(232,194621209362531),(235,6863017558368448749683),(239,1121515066619011186),(241,1841990940500246534),(242,307045703659991320077384974408),(244,307039356319764441765379637276),(246,9150638968850352922711),(247,118761685926038),(248,4243016879570600337430),(253,6936818041063652671602),(254,1805998431794724936),(255,71032878246906568029356166),(256,1824012830304206920),(258,1747451636638908488),(259,2332739577933629964770504813715502),(260,1837523629186318408),(262,76473745587110128620609650),(263,297137347494792792734781767714),(264,12415631392),(265,1751918947952836614),(267,9003029044096224927858),(268,1842010732783394834),(269,8781460923237484789902),(270,8043744285425212391538),(271,14966767648),(272,1121499123834839191),(275,36272091640008665385730100),(278,1071959527732404363),(279,58830449238027),(280,1139531115939823763),(281,753689),(282,10994736881380184383498),(286,9187518983037966016687),(287,98967926169768),(288,36271648864087907470950432),(291,37782953631507184999530530),(292,129205234262155),(293,1139547609688113266),(294,1053944579064430763),(295,1035907084971016206),(296,1053944578930204810),(298,8154379716068944035988),(300,307045703955143722258691358792),(301,124258908258418),(302,517972787127312410),(304,102816216883354),(306,98967590600871),(307,130304208887976),(309,5132066189152294008878099034480755),(310,16616587303057544092882480982233595910),(311,4280162596789036662823),(315,950361788171845811),(316,6899906538517992513686),(317,1941551),(321,463903200903553035),(322,9335174016363585175666),(323,76473745587108476802629746),(324,76473745564587181741637746),(326,122058341474443),(328,1837537374155546696),(334,247605841542286926641138581510),(335,37480722275694266527842348),(336,3154460689),(339,1837523629790265373),(343,247605841542273417491121324046),(344,8117274542246028517515),(350,1071959527396663435),(353,8670987650766634082443),(354,468430991934283823),(355,4766938252561950457015919296176242),(356,8228058602125911007374),(357,100617461899411),(358,100617462112370),(359,297135835857889432578000748568),(360,102816485367922),(361,1837523629521952844),(362,102816619585650),(363,1837523629655719961),(364,102816350888050),(365,37782621630646255477915682),(368,8781699616766715854990),(369,1139527816330846322),(370,626472919716927443170583044121),(371,2028389531003566467373077434023942),(374,1017936123883069554),(376,115461137539186),(378,66527433515063),(379,1139547602573566041),(380,309519770349819125342000234528),(381,2150183024433192946639856491315210),(384,986407080079573106),(385,9335034403676094898290),(388,1121496924475826326),(389,1139540462795194525),(390,5132053814286738114255057516355757),(395,118761685827734),(397,8670987650769452654765),(398,1116992772810178592),(399,9297996782745527173152),(411,562081301574764766021884788850),(412,32439150051353),(413,97863179329587),(414,626432419927220612796512657434),(415,5111781309412621797995152076537970),(416,4427677978390610329632),(424,76171477274726777544851488),(428,1139547609419407529),(429,6457139642003507781767),(430,1135025313731919996),(431,1058448728514576526),(432,118209782194321),(436,8191345281056015335538),(437,134698563756092),(438,136353804386396),(441,138548129792033),(452,4243233078744281964594),(453,136349911810081),(454,9597411415),(455,563012631691485213),(456,96217603424401),(459,9298276030114096889970),(460,2515266397298923014271456770277404),(472,76171514168235266264678433),(481,14429839495),(484,2332724718724998253256490438705158),(485,5838733337),(486,71937543334645497905365126),(501,134155586650226),(503,1121511768487010418),(506,71939572589095693147291782),(507,16040910894),(513,1071983716652630151),(515,42041886290872627686137295575790714994),(517,8781492448434741248032),(521,684594975807381527),(529,1053962723422060682),(533,8634076146574324023435),(534,1099002568859426930),(538,1245217),(539,4026794001),(540,32040223987486664046477382),(542,616567892599378012461369319538),(543,1040428282691068039),(544,10470162465),(545,68723436568618),(546,102265050841121),(559,657604719695413281),(564,127005874421792),(566,1139547610359202005),(567,112434676557185976996888658),(568,1058472919313989746),(573,120410953375858),(575,626472923849592661209804882034),(576,120410684416114),(579,963886882650996851),(581,1135035761440538672),(582,2213875032562933776423),(583,102158511920029105136517204),(594,614087779582905743730312347695),(595,824258247879999602),(596,5167775776),(607,1117012564825006112),(610,8597218688323166732438),(611,842269349062525062),(612,121510666264714),(614,94018781536390),(616,1121515066753458290),(628,12684034080),(632,1121522765482598514),(634,9187478466036227449016),(646,34758831188952601950822447),(649,968382781602865235),(651,842273745968218226),(652,68726725247035),(653,6936818041062712983666),(654,120408671199374),(656,136905640812658),(658,950359589014364275),(659,837768498281513018),(660,139104664068210),(662,134154512908402),(670,129208120270962),(671,563008783400542234),(677,842271545871089778),(689,121510666248348),(700,194620672491619),(701,194621209395299),(702,15705333875),(703,134705409581170),(704,15705358563),(705,15436898419),(706,16040878255),(717,1139547609687883890),(719,6936818045462168944774),(721,1116994974383554617),(724,124808731189362),(725,1058448728514551943),(727,139104933027954),(729,88859811129698100147765288),(731,8523395679932774670486),(741,66527366496326),(744,1058472368484507787),(748,128108541313192),(753,8634098644228005576842),(757,68722631114781),(758,120409141239978),(759,1139547610627408053),(780,579425458483194323611368767535),(781,76171108344370895630467244),(785,69823804974938738677637293),(791,999895335081001099),(793,1103511113872875695),(794,1121499123901980838),(795,8670811988389457387634),(801,1139547610761887858),(802,842273746773524594),(803,101167351881842),(804,1139547610090717298),(805,1040433780785995891),(806,67103500542410331765948531),(807,9003029041347177382002),(816,13724918087124272185396),(817,13724936101522781667380),(818,14429593735),(820,12214534198),(821,6863013045421294633075),(823,1121520564580032626),(824,6899902034917157068915),(828,7181033517),(829,569508639874179046496250486899),(831,1139547610090455154),(835,7785363769252576936051),(849,1121523865061097589),(858,986407080079450226),(871,14315123789751604543522),(872,517946396431958042),(875,15089887040847405711394),(876,846779546565165170),(878,68723436617775),(879,842274297670320242),(880,1139547610761625714),(881,1139547610493157490),(885,8338874179505261527154),(886,262473513392659557448776220682),(887,614054529363309102598229131288),(888,14794739135668052885538),(891,1117012560395837527),(896,14362001441),(897,58830449516621),(902,1135043460169924701),(903,963869287847886934),(904,139103120613533),(905,3350841),(906,2535598340524258100388636762972194),(908,7969745625102869995655),(910,1121523865060548665),(915,8670987650769452613770),(922,3187027),(924,1139547609419415666),(925,1121520564311597170),(926,124257498996850),(928,139100771664029),(929,1035908187906162790),(930,8338910223695174844530),(931,702641815480746012),(932,1116972981198831736),(936,626468388938715869480406302854),(938,6241755206),(939,1062978719843696715),(940,824242854582894678),(941,1053922586415644778),(945,9335174024612338540658),(946,66527366406200),(947,6899911046515867697290),(948,10201727009),(951,58830785044567),(952,118209245290641),(960,128652524994609),(966,9335174026812368273522),(977,8191345281054136230002),(982,1842027226665984034),(985,9187537021625127215218),(988,129205167079563),(998,819735405792378934),(1000,837749804301860922),(1001,139100771729565),(1004,981864992377716826),(1006,70729060313450380912541810),(1009,6789226060327208894534),(1011,1139539361203134578),(1012,623997043918442713819720876147),(1015,8043613682685285965914),(1018,86321730273419),(1021,842273745229897842),(1025,990878239617589387),(1026,1058448728514699406),(1027,569516196250901509626647462003),(1028,126457192980614),(1031,1135026963066052640),(1032,67103463356118930945212438),(1038,8191183131674328252530),(1042,1117010367815032890),(1052,4243233054552609906714),(1054,517970588104056854),(1055,70726772624412777812230184),(1058,70730646787462470421659686),(1063,6936818045460558168178),(1064,14564114486),(1071,9335174026808475754610),(1078,9187537010630480781426),(1085,842273747041992818),(1088,579423041849184339849221587059),(1096,102814740168737),(1097,1121530463070650568),(1098,126454307012641),(1099,9335052420824926757018),(1100,102814740168732),(1101,1139547610493419634),(1103,66528238952536),(1104,115461405974642),(1105,6899902032168378056819),(1107,463901001410535466),(1108,828762948495417479),(1109,3758481440),(1110,3758432288),(1112,481917598943272974),(1113,66526426431505),(1114,8120565792),(1115,67103463626397585247453299),(1116,1139547609687761010),(1117,118210050629785),(1118,66524144877606),(1119,68723436617776),(1120,9334894770645156020338),(1121,1486246157188956230),(1123,14429913271),(1124,84672664182919),(1125,1121523314097250473),(1126,139104596893867),(1127,1044962122311065775),(1128,8670960626972531286130),(1130,1139531664151781490),(1131,83016886444082),(1132,1116992773615460380),(1133,963850593868234838),(1134,745501),(1137,1134987379708313724),(1138,837755852756664378),(1141,66528238952535),(1145,15705268371),(1146,1117010367546597430),(1147,5030619483347772706353516765315186),(1150,122058341294227),(1151,1139547609419292786),(1152,8191340759862054609031),(1153,8670811988390866919538),(1157,824241204979908742),(1158,102814740168794),(1160,1139547610358931637),(1161,999901933358727307),(1162,788223402808057895),(1164,119861129666661),(1166,517964540790104090),(1168,1040432130981970062),(1169,8634062595088545005674),(1170,138550948626493),(1171,71031291772857637833588850),(1172,1035930179346415677),(1174,8121016367),(1176,1116994972370542650),(1177,8120885280),(1178,824258249557745814),(1181,517963990765748250),(1182,6174515249),(1187,8486484158686758821927),(1188,8338910223695779127410),(1189,102816753819802),(1195,1139547609688113333),(1197,55617229232785142051913864),(1198,517972787932651562),(1199,120897157294488381219569714),(1201,9597673518),(1202,463924642386993199),(1203,1071985919098314891),(1204,517970588104065111),(1205,76170997623372407459143850),(1206,66524144861216),(1207,66527366414392),(1209,32439351377949),(1211,58829979230234),(1212,120409074057386),(1215,139104060407989),(1218,589312354443842414208321069082),(1219,517946946456313882),(1223,138553096110173),(1225,12415524896),(1226,91812979466262),(1227,68726658138172),(1230,8389484592),(1234,12148154512),(1237,136351858401432),(1239,14965981213),(1240,1121530463137374361),(1242,136903694032953),(1245,7896026202252887867535),(1248,10470228001),(1252,122056126636171),(1257,139104060383445),(1259,119311374540934),(1263,75264635318068610969821394),(1264,136905573990569),(1272,12683968544),(1273,1035949972367917177),(1274,120409141239986),(1277,9335151500564874297500),(1279,68726658187338),(1282,58830449500202),(1286,1135043455740772441),(1287,9335124487216131956941),(1291,14698127502),(1293,9187577545776241746090),(1295,84672462856331),(1297,56630755123222),(1298,14831779872),(1300,1121523315305160857),(1302,1067475172176052429),(1304,1810464),(1305,12415533088),(1309,1040432130579177622),(1312,8486502191785355919560),(1314,47833453879321),(1316,74961924229805188339589286),(1319,8389320789),(1320,56630755123282),(1323,36271648796553706417479720),(1324,1121530462130856089),(1325,8389484591),(1326,109413756493959),(1331,1116993322700849286),(1333,120960977617098),(1341,15772475614),(1344,1139535512979595432),(1346,9335151504415446753448),(1347,139104597278893),(1349,1116976278525149239),(1353,8670969634171383144587),(1354,1135024764043100249),(1355,6912925770),(1360,1035911484024758359),(1362,3691380761),(1368,68723436552224),(1370,1139544861848600780),(1372,15089999657227509891106),(1374,124806851911818),(1375,130307362480202),(1376,9297996761848363614224),(1377,981863889644150799),(1378,1053937981860438159),(1387,1135035763588563019),(1389,9298230999063343480966),(1393,1135035763588562958),(1394,8781442908838840983698),(1395,68727262240860),(1396,9150620974243925131292),(1399,134697892724818),(1400,8388870173),(1401,74962182506741863113900166),(1403,9298212957725321977899),(1404,884753),(1407,119857237147681),(1409,8389484648),(1410,6107168797),(1411,14698127510),(1412,122057535963271),(1418,68723436544032),(1421,999917878961135687),(1424,15973400662),(1428,134704335314994),(1430,11878760480),(1440,13282196222757367775281),(1446,68723436617760),(1451,65289816381322892860866696),(1455,9298212975317508390938),(1456,15772475607),(1457,1139539913106366621),(1460,122058072858766),(1465,118209782366265),(1466,1908784),(1467,1053959970750283865),(1469,121510666264719),(1471,963872585039945786),(1474,136351656902713),(1475,1058448728716075162),(1476,963856092365529116),(1482,391845606865551379),(1485,102816485294234),(1494,981904030141407378),(1495,71939720181062681064751242),(1501,14698029195),(1505,136349106503713),(1510,139101979648157),(1514,6899906535768877908119),(1515,98416425255046),(1517,71939720181062681064857742),(1526,1040432681274695830),(1527,8781438389294415822982),(1532,1071953479478657070),(1533,122058072793223),(1534,14429937811),(1536,118207634554904),(1539,4612167936026800947247),(1541,1071985915339841611),(1543,517946396499173414),(1545,30239724142617),(1546,8634112156672665083962),(1548,136905573990457),(1549,122057535987847),(1552,119856431841313),(1553,120410684416142),(1554,139102919409821),(1555,128652524994593),(1556,8634112154473641828406),(1558,94017841135663),(1560,3948067134974747607087),(1562,74961886975982336117243960),(1563,981868841540862042),(1567,14698094739),(1568,6912925710),(1570,463901001410535438),(1575,824256600088977543),(1576,68727597654103),(1579,122058072965267),(1581,102816283992218),(1582,8781690634858845749382),(1587,1116971880478531599),(1588,14698127495),(1589,995415378779332754),(1591,1139544861848338604),(1592,959382729375531144),(1597,15772401839),(1598,833262149740863630),(1599,463924643527843887),(1600,118209245290631),(1601,128653061865505),(1602,13060808272824979218470),(1603,1116978479696125980),(1605,15503966383),(1608,71939572602610340723024042),(1609,7181393990),(1610,14429692051),(1612,96217066496016),(1614,968374534997622918),(1615,968374537145409671),(1616,8670987648018593210506),(1620,9150657044280012906662),(1628,102814606057614),(1629,1116979029653635192),(1631,138548129792049),(1634,788223404620783751),(1637,981904030141407387),(1641,71939720181063231424790694),(1644,589330189235948041871939485834),(1646,7181393934),(1649,486447590205251631),(1654,517972787932479526),(1655,828762946549137542),(1656,136349643120727),(1657,117657945710681),(1661,136353804386393),(1663,8597218688323234226386),(1664,1053925882802675799),(1670,9335043388333347782801),(1679,9335043392731394293913),(1681,6973684503214254375056),(1683,112434676561689027270869044),(1686,119311374590104),(1687,122056059527303),(1689,589328978649876424613101191302),(1694,8120557600),(1696,100616790794378),(1699,1135033558256771143),(1701,122058072891539),(1702,12683960352),(1705,9187577528183787217046),(1709,1135043460975263849),(1710,122058140213395),(1712,122057536020619),(1714,131407344877615),(1715,122058072866969),(1716,828762948495360138),(1717,122057535963281),(1720,1117021365884239977),(1723,131407546204387),(1725,14698274955),(1727,1040453572062797962),(1729,1035946125889290374),(1732,8486484121852985401366),(1737,465521978879489530049099808910),(1741,66528238952504),(1754,842273747645841542),(1756,1040432681274720431),(1760,1040449723772100783),(1761,517946396499173398),(1763,1121521114201645228),(1768,810742502202212376),(1769,1053941280395296874),(1770,824254950418882710),(1779,5756041755717075517473),(1782,9150620988537844391975),(1785,4026916896),(1788,623987674079266906143974391953),(1802,96217603448967),(1803,9150621008328248737840),(1804,9187577548526832779416),(1807,122058408681629),(1808,68727262109756),(1811,8781492448434943303822),(1815,8120770592),(1816,6863017558368784269427),(1822,122056328028307),(1824,122057535996049),(1825,2103176550423162380330),(1828,8781690634858845749391),(1829,8389353504),(1830,9150548929847785488473),(1831,122056327962763),(1832,1139547609419391129),(1835,1117012562409136157),(1836,68726658187306),(1839,68727262240828),(1840,86321931640974),(1853,138553096110168),(1855,112434676557185976996626482),(1856,10884029392041627942946),(1857,1777696),(1858,136904768421920),(1861,6107537440),(1862,96217066496033),(1865,32989040082969),(1866,481918149437308975),(1867,102264782405665),(1869,4026990639),(1870,517972787194454103),(1871,168799994745461830155495944966730982686754),(1872,3154460710),(1873,3154427918),(1876,884783),(1880,1135026962529230864),(1890,6752183897313234911246),(1904,66524144853024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32541b080150f99 0x5633285691c9e 0x15cc046840108ad 0x5403f8ee10546) (w 0x2c00080a90b32 0x393c0d587d10f9a 0xd843328c950ad2 0x3b448a8312802b)) (q (w 0x11c0ca8331154a 0x6dc00a87710126 0x199464a8e4f0f9a 0x5605183610ad2) (w 0x11e194800b1d09 0x248a046c6110c85 0xaf401f40a398d2 0x54c7278a1f0d86))) (q (q (w 0x23f4049803e8153 0x2324054875b1972 0xe4401f40a982a6 0x31ac45040b38322) (w 0x384158817d017f 0xdc007806f1ba6 0xfc0218a2310f2 0x28c3ad8e4f00d6)) (q (w 0x2cc07680fd020a 0x5440a7875a818b 0x31c424240c5818a 0x21e44b486eb0197) (w 0x2ebc42e81f70b02 0x1b0c01f81290086 0x34bc0478c690072 0x31400380090206)))) (q (q (q (w 0x2c065408f8152 0x3ec112848c8153 0xed415780870d9e 0x3161dc832f0656) (w 0x309c0d0808f0f7d 0x23e00587011906 0x133a065ce830601 0xc4208fc47d0222)) (q (w 0x8043af866305d2 0x6400d8cec8243 0x14cc21a85708033 0x18ac5a086268037) (w 0x1afc30086390aee 0x2d8c1d3874f1a02 0x14ec29b87890402 0x33cc3cc84630ae2))) (q (q (w 0x1e5c26d84d90f36 0x19442b48cfb0b5e 0x2a542b3801b0062 0xd6402141298ad2) (w 0x374426b856919f6 0x2a5467d86750252 0x2a1c6e841298ad2 0x4a400d89e112ae)) (q (w 0x135c2b48cfb152a 0xd1c13386d88037 0x252c03c83ee8253 0x2a0435d8129080e) (w 0x392a094c42d0ad2 0x6e00d87990062 0x6a09ac2370001 0x2bc45c4401b8ace))))) (q (q (q (q (w 0xb542b48c5b02ba 0x1d044d78b888273 0x34c5bb895d0446 0x1b0c54a800f0066) (w 0x8400f8cfb09ae 0x6c26f8569108e 0x137c2b488471c96 0x8405b85670036)) (q (w 0x33ec26b84df003e 0x34a019c01b0ad2 0x137c00d413b87ce 0xce2b480330e02) (w 0x4a639c85af0251 0x2dc268870f1172 0x4f62b4801f0042 0x58c32280b50bc5))) (q (q (w 0x252429c815f030e 0x13443878c5b108e 0x8400f82d5016e 0x6c26f813d152a) (w 0x4e42b484d719f6 0x2dc387813d152a 0x1c0400f802109a2 0x15a467d84d709be)) (q (w 0x92a00dc0330036 0x174c05e40338252 0x205ac24b1136 0x18cc50d40b79196) (w 0xad419d40bd848a 0x4a60ee8c7f062a 0x206200dc01b0ae5 0x6a09cc81312d2)))) (q (q (q (w 0xe0c1df413d834e 0x15a429e8a48829f 0xd7c000415d83ea 0x5b61cf81fa82d3) (w 0xc400d4185866e 0xe1c234401b827a 0x2e1c66580bc827b 0xb441f7866f0b02)) (q (w 0x188c00040bd8ad2 0x4e40798d88831f 0x4e61d9820681e7 0x15a4010875904f1) (w 0x55c03141ab8036 0x55e1a6823c80c7 0x6ae2b481ab003d 0xfc07c810504f1))) (q (q (w 0x8562b382078036 0xb0c4b38a1f0565 0x6c0828dd50d86 0x8a40db87268453) (w 0x4146ea817b0596 0x160c18d81090036 0x42600d803f001e 0x8520bdc567043e)) (q (w 0x6c01f817b01e2 0x75a0bdc00f0b06 0xe2210ac01b0692 0x39344418935056a) (w 0x8542b4802109ba 0x2962114c01b007e 0x25a426b82290296 0x41401f82150042)))))) (q (q (q (q (q (w 0x1f8a0a5c01b0ad2 0x21743f783e70aee 0x15a408280210296 0x5ac055414b8036) (w 0x1bda055c7490486 0x1fa20b5c4dd03da 0xd341848e3104d6 0x15c00d84d702d6)) (q (w 0x72c2b985690042 0x15c00d81050296 0x102a0a5c5690ace 0x8dc36187670652) (w 0x1d9a10ac01b04f2 0x6c01f816b069a 0x72c11682148453 0x1b0c082814b04f2))) (q (q (w 0x5ec007801b007e 0x159c084414b843e 0x42407882068213 0x160c00d803f0ace) (w 0x2f6c0c640f1801e 0x115c676807f03a6 0x1c0401f86c307ce 0x6c082814b011e)) (q (w 0x3c2b4856700ae 0x389c610410981e2 0xf9c22b896900fe 0x9e40e5822d0452) (w 0x159c08280570212 0x3c00d803f0d86 0x3c42b4814b0e02 0x4264b48c2081e3)))) (q (q (q (w 0x39c2b680c10da1 0x2ca060c82d10b6 0x1c02073c9850282 0x10c2b4814b12d2) (w 0x39c413417b81e2 0x424049817b186e 0x3e439382230182 0x1b0c2b380430ba2)) (q (w 0x3c2c1801b007e 0x3c404f85690e02 0x171c10440c18296 0x119c230841f0432) (w 0x29446c48a970b42 0x24642bb806707ce 0x3c2b3804300ae 0x23c07885690e02))) (q (q (w 0x12f2007c14b0182 0xb3419040578792 0x3c00d81f5068a 0x39e0158bec8183) (w 0xe9429481010fcd 0x1d8a078c00f11aa 0x22e45e68143021a 0x2b207cc00f0036)) (q (w 0x31445e14101870e 0x1af2084cc2106e6 0x3c39e8529085a 0x186c1e883fa8297) (w 0x14f4163814b067e 0x72c00785690d86 0x108455f417b8182 0x23c57f897f0296))))) (q (q (q (q (w 0x15b42b98533131e 0x7dc0e1418d8086 0x1b0c059807117b6 0x2ce00d80931cc2) (w 0x117403588a102f9 0x40c0c384b917de 0x24c73080b301da 0x15a4010800f0d86)) (q (w 0x15ca035c01b01c2 0x3c403580b38212 0x304021817b031a 0x15a4010801b007e) (w 0x17c0b7802a80d7 0x48c0a48ca919b2 0x6c361815d03ea 0x7ac06140f1801e))) (q (q (w 0x3c2b488f7058e 0x1f0c46c868c8187 0x2bfc4fd88dd0ca2 0x15b42b98533131e) (w 0xfc03580f10086 0x3c410f415d8036 0x5be00d803f00d6 0x398421f806f0381)) (q (w 0xdc04982c9039a 0x5ee00d803f001e 0x7dc132806f0369 0x9642e185bf03d6) (w 0xf8403f85351cc2 0x15b435280ef07be 0x30845e18c9319ba 0x1b0c0b7808f0166)))) (q (q (q (w 0x5ec2b480210086 0xfc07880c302ba 0x1ae035800f0036 0x3c00d8105094d) (w 0x23643b287c28167 0x842b988950342 0x2cc021856900d6 0x40c17882548187)) (q (w 0x24c73083f5090a 0x1f9c2f88159134a 0x52c35d85590aae 0x1b0c29488d5074a) (w 0x2cc0e3800f0ad2 0x4da077c01b01c2 0x40c01c80a905e2 0x16a01cc00f0036))) (q (q (w 0xfd45f78803017e 0x4240498e610072 0x38401086c30ae6 0xfc00780c301de) (w 0x10c2b4806b0036 0x23743e140398166 0x16e01086f709ba 0x194457481a10ae5)) (q (w 0x16c2b6853313f6 0x2a601c806b0ad2 0x1f604982c900f9 0x2a44c7805b0ad9) (w 0x184c2fd405b8ad2 0x2a5c0b5841b0476 0xfc36184dd10fa 0x1ac2b480210036))))))) (q (q (q (q (q (q (w 0x2dec3fa84c88153 0x8ec3098b630bf6 0x7b443e40b38d86 0x227c3a140bf90c2) (w 0x1a3419488a90c8e 0x1bc3278651017e 0xb8c05480b30b02 0x4146ea81cd074e)) (q (w 0x8400d803f001e 0x1ac2b4805b0072 0xd601a8a508153 0x6a059c86110fa) (w 0x308203ec00f00fa 0xd62b98023006a 0x4fc0b980911a65 0xd404982c91cc2))) (q (q (w 0x1b0c05480c38086 0x1ac010803f001e 0x6c02d80390ad2 0x2a5c11d8c0a8153) (w 0x1c3443e80bf0a32 0x1b0c41284dd00c2 0x2a4010801b007e 0xf32054c06b0ad2)) (q (w 0x24c16480710122 0x37540e680a9006a 0x8401f86c3020a 0x16c01c856900d6) (w 0x1b0c061800f0036 0x1ac010803f001e 0x6c02d80390ad2 0x1b44c7856e8073)))) (q (q (q (w 0x4ac45085ef1bf2 0x2f6c0068a1f090a 0x334c4d28093175e 0x13ec34d82170b5a) (w 0x14841a780030086 0x1b0c0e580c103be 0x15a400d803f001e 0xc340a340038072)) (q (w 0x22e429980f90ac6 0x73400d803f0b5e 0x3c01c80a70006 0x16e1a681228007) (w 0x15ca035c0431cf5 0x10c007800300da 0x6c01f805b015e 0x176437140038072))) (q (q (w 0x6c0ef834f09fa 0x3c01c8003014e 0x10c156803480db 0x23340a2834d1922) (w 0x1b0c2d7806d039a 0x15a4010801b007e 0xc0078039014e 0xd3c2ec869a80db)) (q (w 0xc05384fd0a42 0x6c007803903be 0x1f641c788e280e3 0x22a432387470fa2) (w 0x2a6007801b069a 0x238c327838706d5 0x191c0b887d10fb2 0x3c1a681051152))))) (q (q (q (q (w 0x2cb2061c01b0ad2 0x15fc4b5829500b2 0xc246a980950472 0x1b0c1a681050152) (w 0x1c40e6801b007e 0xc0078039014e 0x263c0a3806d124a 0x1bc061405980da)) (q (w 0xc246a9857f0636 0x6c01f834d020a 0x29c03881cd00da 0x1b602c800f0072) (w 0xa5c730815b0529 0xd404982c90122 0x73402c806d0086 0x6c01f86c300e2))) (q (q (w 0xe405385690042 0x2a12001c003001e 0xbb41ce852900aa 0x304035800f0ad2) (w 0xc00d803f038e 0x7040af81a28073 0x15a410e82370806 0x156361822d001e)) (q (w 0x16600d81051475 0xdc0d58441097d 0xe41168055038a 0xc00d803f0d86) (w 0x71c0c282ec8073 0x15fc637406d801e 0x1be00787d30746 0x5dc03780890ae5)))) (q (q (q (w 0x7ac02c8a490086 0x1b402a81c5006e 0x3c2b4803902a6 0xde001801b007e) (w 0xcc2d784070419 0x15ba019c00f014e 0x3c181898f0762 0xc0ab80af0ad2)) (q (w 0x39ea01cc01b007e 0x55c02180390066 0x6c001803f006e 0x18c5d681de8073) (w 0x3c00d856907de 0xe7c0a981fa80ab 0x29c01c8055043a 0xfc0078569006e))) (q (q (w 0x160201bc0030036 0x3c2b489491206 0xbfc5d687188073 0xdd429681bb1a46) (w 0x57c0c481870532 0x1ee45c382450c66 0x1b0c17682d10b02 0x156007801b0ad2)) (q (w 0x313c43d815f0375 0x6c2b4894905aa 0x944ad4059801e 0x6240c383f50532) (w 0xd540ac826102be 0x15a410e823700b2 0x154116800f0036 0x25c40240258d86)))))) (q (q (q (q (q (w 0x3a2031c00f0b02 0x8b401c804300fa 0xdc02a80250d86 0x9600d803f0006) (w 0x8b402c803300d5 0x29c05e821d046e 0x3c2b486c3004a 0xdc001801b007e)) (q (w 0xb441cd812c804b 0xe5a019c00f05da 0x87201cc2d91182 0x10e007856902da) (w 0x6fa02ace150035 0x29c03180550072 0xcc0a9822d0086 0x3c3618037004a))) (q (q (w 0xe001801b007e 0x16ca007caf10f5d 0x159c001401b9d02 0x15ec0f1874c8007) (w 0x7d407f80e6804b 0xde0018c7a8067 0x18b201cc2ab1169 0x1884019403f8482)) (q (w 0x10e58d8c928067 0x18a202ac00314f5 0x1c1a02cc58b0b1a 0x25b44194063839e) (w 0x1b601b800080d7 0x6a037c0030d89 0x1c61c183810552 0x1a1a03ec14f007d)))) (q (q (q (w 0x163431340898996 0x1c401340918b16 0x25e0d68ea080e3 0x792053c33300a5) (w 0x15cc2b88e2f09ca 0x1c2057c0910153 0xafc4b683331dc2 0x1c643287e11032)) (q (w 0x283205ec01d0f0d 0x15cc26b8061013a 0x284076851280c3 0xccc188863f0ae6) (w 0xf7c0308821057e 0x22142bb8d5b0b96 0x822030c87f1116 0x1d84693409d8802))) (q (q (w 0xb3401540a18dae 0x187c0f98c9f064a 0x10ac0dc40c18236 0x2342061c00304b6) (w 0x15cc2b884d70a66 0x163c2c686ac81c3 0x21f441e886081cf 0x209c725883481d3)) (q (w 0x3c60018c8a81df 0x1c7207cc32f1159 0x2c0c72f8b4d0b86 0x32412540ff870e) (w 0x130c19240c9811a 0xa1c324834b03ce 0x3c400041098496 0x22604485c081e3))))) (q (q (q (q (w 0x75a05ac0eb0169 0xdc2c0411b8696 0x1ad406140378c92 0x38426b85330b02) (w 0x48e23d85730ae2 0x11ec2d780eb13bd 0xbe444240eb8006 0x110c43f412b90d2)) (q (w 0x4de1a083be825b 0x2904449845d15dd 0x28b435c413f8006 0x18fc328845d156a) (w 0x39643f841458c76 0x51e0d781b30fca 0x23a0a5c7550411 0x6cc012414f9162))) (q (q (w 0x36c1f68182804b 0x21142e482c10572 0x20a40ee8619062a 0x36e417880d105a) (w 0x15c41f380910871 0x20abc4db09b2 0x306c3a44159834a 0x59421788b682b7)) (q (w 0x1c32006c003001a 0x277a0aec5711266 0x2c0c23741658006 0x59434c845d0b86) (w 0x10c247416d8d02 0x1d740b686510c72 0xffc10281fd0e6a 0x135c2498703027e)))) (q (q (q (w 0x20a460a85730ae2 0x15a021c003095a 0x2043aa84250032 0x2a5c620857109b6) (w 0x20a4416857307ce 0x55c010405780ce 0x17745828e5701c2 0x17440ad416d8ae2)) (q (w 0x4a425e415b8006 0xa0c5ca802501ee 0x774012c3e718fe 0xbdc2b8416f8bba) (w 0x392c40941718ae6 0x5de2bc863e82e7 0x19220a2c0030289 0x16da0bdc67f04ee))) (q (q (w 0xc298417d8006 0x61e0018194830b 0x6420c4c003032d 0xc0c9418d8006) (w 0x64e00188fc8323 0x306a0cac0030c99 0xc69741978006 0x6960018cfe8347)) (q (w 0x2a4a0d5c00318ad 0xc27a41b58006 0x6fe0018d5c8373 0x1e8a0e0c0031a95) (w 0xc6bf41c38006 0x71e001881c838b 0x2fea0e5c0031c9d 0xc4f941cd8006)))))))) (q (q (q (q (q (q (q (w 0x44e0018112839f 0x359a0ebc0031391 0xc44b41e38006 0x7b6001891283d7) (w 0x39020fbc0031c3d 0xc44041fb8006 0x83600184c4840f 0x204210ac0031c79)) (q (w 0xc48042178006 0x8a60018d6a843f 0x2da2116c0031ac1 0xc38842378006) (w 0x8f6001828c8477 0xda2120c0030c5d 0xc58442558006 0xe001811e84b3))) (q (q (w 0x47e41a8af10f61 0x194c607826f0d15 0xcf448e4261857e 0x51615f814484cb) (w 0x187c6bd819715b5 0x1d5a133cc3f0002 0x1fc0c8426f8c02 0x9ce0dd8af284e3)) (q (w 0x20f3c1e70001 0x91400042778c3e 0x7ce0f98000848b 0x93213cc2930001) (w 0x90c000424d84ea 0x7d60fa80008487 0x204ac0950001 0xa3c00040938126)))) (q (q (q (w 0xa0e14580008503 0x211cc2390001 0x2fbc000428b8b0a 0xa3e3388000851b) (w 0x2149c2750cf5 0x33140004197832e 0xa5e5728000852b 0x214ccca10001)) (q (w 0x31f400042ad9902 0xac664f8000855f 0x2159cc990001 0x35a4000405f80be) (w 0xaf66a980008573 0x2161c9210001 0x370400042c7919e 0xb2e3d980008593))) (q (q (w 0x216ec275100d 0x9d456242df9b26 0xbb62cf800085c7 0x2178c2750ea1) (w 0x9d43ee41ed83da 0x7ee0fd800084eb 0x210dc21b0001 0x1dc400042f7970e)) (q (w 0x87e10f800085fb 0x217fcdb90001 0x385400042298452 0xc0e1fa80008603) (w 0x2186ccd90001 0x8b4000431b924e 0xc862d58000845b 0x2192c8c10001))))) (q (q (q (q (w 0xb84000432d898e 0xcd628d800085c3 0x219bc5d10001 0x8f400041998332) (w 0x4be0978000847b 0x2120c2410001 0x2f6c000433b9d1a 0xcfe1ad8000867b)) (q (w 0x20ffc1ff0001 0x16c00041498292 0xae015800080b7 0x212cc2590001) (w 0xf0c00040ab8156 0x46e08d80008683 0x2084c1090001 0xcc000415b82b6))) (q (q (w 0xde01b80008067 0x20bfc17f0001 0x30400043459af6 0x30600587008003) (w 0xa34511810319e1 0x6440c380ed019a 0xa360608c4100fe 0x2eec61f81a30e85)) (q (w 0x1e4c08180448693 0x1fc5228191030e 0x1164168c4107ce 0x67e0cf81971bcd) (w 0x642093c4df024d 0xd3e005818d1376 0x30fc5dd81a315b5 0xd6607a816086ab)))) (q (q (q (w 0xd6e3b280c10151 0x385a1afc7651059 0x17fc300841b1276 0x261c11183b70bf2) (w 0x3b40c681410da2 0x30419985830622 0xa6c5fc4367857e 0xda660783c103a6)) (q (w 0xccc414835b1059 0x163c0f2893c86b7 0x25bc6cd83ff092a 0x9e44b181b70462) (w 0xcdc14d8a0f06d2 0x25b4013807104ee 0x1a942ee830501b2 0x22f40e983330b06))) (q (q (w 0x30fc22f4027857e 0x22520f2c2590452 0x340f281dd160e 0x9c00580c10826) (w 0x22f4199831101da 0x163c054400d857e 0x177418280711b36 0x992013c3330d4a)) (q (w 0x9dc0c689470282 0x3401380c106ce 0xafc18880ed117a 0x1774182833306b6) (w 0x24c3c2400d8d4a 0x9e1e083690556 0x18ac1c185c7053d 0x2a609c83bf0c5a)))))) (q (q (q (q (q (w 0x15c413b8493004e 0x177418280d90ae6 0x862013c87d10e2 0x3a420e82d301ea) (w 0x106c61288610166 0x3041c58a9707ce 0x1fb4438887d004e 0x36352800d1066)) (q (w 0x3b84013c2fd0ee9 0x30400f80391262 0x20cc416835f12de 0x282059c3050b46) (w 0xef415482a50702 0x2c82050c33312da 0x3a613b83051266 0x3f461f82290069))) (q (q (w 0xc401ac197186a 0xccc06081a709ba 0x3a6182833701d2 0x61c67d81031975) (w 0x1e14049801503f6 0x97c14f41398f86 0x18b457c831d0b8e 0x124c09c809b0556)) (q (w 0x17742b9857102da 0x3840ab801e8137 0x34352809a81c3 0xa34074887d060a) (w 0x9dc19b80e910fa 0xc1406c409b860a 0xa7a09cc09b01d3 0xe0c754856d092e)))) (q (q (q (w 0x1a3426e85cd1d36 0x137419980b30d1e 0x4e406086a502db 0x30209cc5dd0136) (w 0x21f46f680e9004a 0xc1404d81391066 0x21fa006c00d0bba 0x2cc1de8387015e)) (q (w 0x9600685dd0666 0x5b201ac3370069 0x137401880350dba 0x3042ee8305034e) (w 0x9605980250666 0xc7413b83550e19 0xe1c1828b150ae2 0x2e5406240359116))) (q (q (w 0x39840ad81dd1d36 0x6843e18c4100fe 0xe1c54580350182 0x1fb4438888b10fa) (w 0x3418280251066 0x9610a8440801b 0x1a8434e8b290349 0x217c0ef8284806b)) (q (w 0x32407580988137 0xc4c07682288193 0xaac5fc877503a6 0x9b2074c3c10536) (w 0xc545ca81af01ee 0xbea075c1dd114e 0x20b462288a7009a 0x1f8474f41398f9e))))) (q (q (q (q (w 0x4e415f838301d6 0x37cc07c88ab05d6 0xa242cd40eb8546 0x37cc455837f0652) (w 0x163c2c4863a82b7 0xa8c5ba804682db 0x162c1628864808f 0x22ac023801f01d6)) (q (w 0x11e3528681060a 0x56c1bf86110dc1 0x177402380c91be6 0x18a023c00d00da) (w 0x6bc12b82350172 0xc3c189804d002e 0x77462288a7181e 0xe040ea8e9e809b))) (q (q (w 0x1f8415f8383181e 0xa8c74d804d105a 0xd8c1128e9e80c7 0xca417280308173) (w 0x226c37184d7021a 0x13474d415b8182 0x9bc54b404d8546 0x160c45382231d52)) (q (w 0xcac05c41a58546 0xafc03183b5065e 0x69441687e110ca 0x1a9400686810bba) (w 0x2e6023806d0182 0x50a0d2cc7f0181 0x180404d864309fa 0x22540d38ea90062)))) (q (q (q (w 0xc1406f8575034a 0x1b402380b9001a 0xaac0498774808f 0x4e204dc3c101d2) (w 0xa8c6f980f90656 0x84a05cc8291156 0x31145ca8315002e 0x89474f86cf03ba)) (q (w 0xcac0288363035e 0xa8c03183b5065e 0x5e15f816d0182 0x169431e85c30d45) (w 0xc5c0f783df08ba 0x3ba074c31501da 0x26c198879304ce 0x1e1a04dc277008e))) (q (q (w 0xf041b482ab0126 0x15cc2b884930152 0x17740b682f910fe 0x26c15f8277008e) (w 0x7c27c80e88137 0x3ac3d381dd0153 0x2c54609832910fe 0x5b434083051156)) (q (w 0x26c05c80e9857e 0x26e023800d0bba 0x7ea09cc45d14d5 0x6a40cb877511ca) (w 0x39820d2ce97088a 0xdcc3e288e30126 0x3f419d41e5832e 0x504181818d0433))))))) (q (q (q (q (q (q (w 0xe1c22189870446 0x69c018819703ca 0x79615f83050342 0x6340c882190ed1) (w 0x7940d2421983f6 0x11c1828277066e 0x171c12341e58136 0xcac1628ea9149e)) (q (w 0x20b441a804d065e 0x30402385dd0f9e 0x632118c1e50136 0x119c0bb423581da) (w 0x1b5c36782130e9a 0xcbc19581dd03b6 0x50411a8311062a 0x261c02881af044a))) (q (q (w 0x5b400b83870886 0x3040f28231057e 0x3434085dd0136 0x5de0a082348137) (w 0x2e5407b80510425 0x15ca07dc0fb062a 0x14142ee887f01c2 0x26c1828047162a)) (q (w 0x3862ee806d0172 0x20c00f80151d61 0x31140b785710f8a 0x21fc151886311ba) (w 0x2e40708b15060a 0x26c02385dd00da 0x2e402280c08173 0x3860b7887e808b)))) (q (q (q (w 0x304036816f0089 0x12ea0f2c09b0172 0x91c52b80f5080a 0x182c197832b018a) (w 0x3aa474d8a4f0c5a 0x39c0f287e10546 0x1a0402280e1070e 0x2e4060809b008e)) (q (w 0xa2022c06d001a 0x3a84300841b0aea 0x7747548a9718fe 0x1b405c80c1105a) (w 0x3160b780c08053 0x182c19584db044d 0x14e47108a4f0ada 0x31442d8ea91d36))) (q (q (w 0x3841c380c10d02 0x3403680450052 0x2e4060809b008e 0xa6583811e801b) (w 0x303c1c181d90dad 0xb5c1988e930672 0x1d0a022c2bf02da 0x1e9a023c197042a)) (q (w 0x1ba204dcab1154a 0x3d407b814d000a 0x16188836500a2 0x9ca05cc9251d25) (w 0x3161a0822d192a 0xe0410181ad0035 0xef41e08c0f0706 0x238a00dc2bf02da))))) (q (q (q (q (w 0x3861168197042a 0x47e1c3850d117d 0x53607b81db0629 0x320b7c10d1ca1) (w 0xa8c09b400d80aa 0x230a0f2c7cf03b3 0x80e39982090802 0xc1402b8043003d)) (q (w 0x10e059800d105e 0x15e44180af10f1 0x512038c07110f9 0x1c42bb80af9462) (w 0x10c352830500ae 0x28c3df4145801a 0xca41e089730f02 0x55c00f8003006a))) (q (q (w 0x141443c857309ae 0x1e7c1a4877e8007 0x6c03e83310556 0x1a0405781b30aee) (w 0xafc18281450006 0x582001c043001a 0x78405d82a50702 0x370c1e083bd035a)) (q (w 0x3e415f816d181e 0xb3c1f18c92806b 0xd4342833110c2 0x12440b68573045e) (w 0x1c0c15f863b0c7e 0x28e18280710aee 0x28c057c933017d 0x1d6a02bc0570ae2)))) (q (q (q (w 0x1efc1168197042a 0x217402288dd0f42 0x1d7a022c7e510f2 0x7c73f84db0402) (w 0x1c0c01a81650656 0x15cc2b8822f09ae 0x18ec22e84910ca2 0x5b418285770c7e)) (q (w 0x272051c681057e 0x1eb47458c930a6a 0x1f442d832b0ae2 0x28c3f0801b0ae6) (w 0x11434082bf02da 0x34352800300ae 0x98402940038086 0xc14053806100e2))) (q (q (w 0x306401a4045801a 0x18fc2b9822f09ae 0xafc2bb863b0ca2 0x2c0c152820e806b) (w 0x15cc43f807d0656 0x4ac0a380350036 0x3400180450d02 0x3b403d40038086)) (q (w 0x81c0c3801b8282 0x2c1a288f30676 0x61c00d8190806b 0x6c03f81788037) (w 0xc0d280350016 0xb044af4003801a 0x95c00c81830de2 0x37cc1958ea31d42)))))) (q (q (q (q (q (w 0x22ac0ee85c50b92 0x20b460a8619105e 0x3418287cf1052 0xca405440198006) (w 0x18c3d080eb03ba 0xafc0b6830510f2 0x1a0400680030032 0xc7708c131106)) (q (w 0xecc607401b801a 0xafc74a81dd1862 0x1cc1858946806b 0x18ac0de81db0c02) (w 0x24a415180f91d42 0xdfc1c08383006a 0x8ac41c8e95012e 0x6415f816d0036))) (q (q (w 0x663528003060a 0x60c31f82e90c71 0x3dc07a8ea1096a 0x36c0ee89650b92) (w 0x20b460a8619105e 0xc00683051052 0x5c199804c8037 0x1a94001800d10f2)) (q (w 0x5e00c80c10036 0x8ac41c817703e1 0x64060801b002e 0x114475140178006) (w 0x20d40ee896513fe 0x344168c15105e 0xd4200cc0170006 0xc006830501d2)))) (q (q (q (w 0x4b200dc019002e 0xd615f822b006a 0xe1c0ee80fb0181 0x221443c801b023e) (w 0xafc0b680350fca 0x3400180170032 0x1da200bc0f10007 0x66049833b004a)) (q (w 0x1e9c03e82fd197d 0x1eb415387c48037 0x15c403e80e109b6 0x25a012c7a70ae6) (w 0x16640f24035835e 0x10e00b80031dc2 0x16641518ee1007d 0xc6f98383006a))) (q (q (w 0x121a01fc0170086 0x7ac0c0849f01ba 0x19e41cc40438aaa 0x3a6c34685cf0cae) (w 0x20cc2d1882505ea 0x344178829060a 0x1a40f58040808b 0x149c12684870116)) (q (w 0x347c68680e301aa 0x2c1eb855900ea 0x10674b88c9088a 0x5040aa825d104d) (w 0x14cc74e404d905e 0x149c0218d0d104e 0x5bc0868a2900ee 0x1dd4022804d0082))))) (q (q (q (q (w 0x3a5c22281a10352 0x20bc35280c10016 0xd401f8003001a 0x7540b04003802e) (w 0x3a841c0838301ea 0x20e474a804b03e2 0x5b4047814f0456 0x30400682bf029a)) (q (w 0xd400180418546 0x122a001c03f002e 0x3400b80030546 0xd4020803e8007) (w 0x24c2001c003002e 0x15cc01c8825004e 0xbcc2f740179066 0x34182867f02f6))) (q (q (w 0x3c42c040278006 0x3400b803f804e 0x15bc24a86608083 0x1014581404395ce) (w 0x1d8402182db0ae6 0x1a0405683931572 0x3e441487cf002e 0x20bc02088350006)) (q (w 0xa8c0354017801a 0x9ec3704041802e 0x104021cdf306fe 0x20d2020c0170006) (w 0x34417804114b6 0x265419e4017802e 0x69400b404181da 0x9c4ce8af6808b)))) (q (q (q (w 0x20b40ee80b304fa 0x20bc02282a30b02 0x94c637404b801a 0x1361bf86a50732) (w 0xbbc026899d1069 0xeec34685cf0ca2 0x20cc2d1882505ea 0x2c41487cf060a)) (q (w 0x20bc0d080450546 0x13600b80c1001a 0x50c2ac85d302b5 0x16bc4d880770b36) (w 0x1114025804d0916 0x5c00680031d2e 0x115200bc0450546 0xa8457c80830bbe))) (q (q (w 0x12e2e280a0808b 0x1f946b880a11105 0x1db4025404d90d2 0x25b4155877f0ef6) (w 0x5464385728097 0xccc4b9804b05fa 0xb3c1558aa48097 0x324c00a83e30f0a)) (q (w 0x237474585350f86 0x21f42b988610ae2 0x7c01d804b10e2 0x1a941828581009a) (w 0x12e0068003002e 0x20420d81390979 0x15c41f38a970a66 0x21f43f6857302d6))))))))) (q (q (q (q (q (q (q (q (w 0x34025893310e2 0x2252025c30501b2 0xfac50b865111d6 0xccc18882b50e8a) (w 0x30400585810006 0x61c06680ed001a 0x2fa026c0190322 0x64026838b142e)) (q (w 0x13602580c1001a 0x3aa42b68601018d 0x1a3474d865106fe 0xa8c25284dd0666) (w 0x12c047804d0182 0xfdc062404b801a 0x15e078804a809b 0xd41518ee100f9))) (q (q (w 0x12c2cc801700ae 0x179c20f81e880c3 0x21a031c22b0216 0x48410288b101ea) (w 0x125c03186050c4a 0x15b4347868d0b9a 0xe14031c4dd0122 0x1a9401a83331d36)) (q (w 0x2182034c08f0182 0x17a420d8c25140a 0xe0c36b874d03a2 0x1ae3f688710702) (w 0x1ac74d83071d29 0x1a41c58ea103aa 0x166400b80570456 0x18404780030096)))) (q (q (q (w 0x3401f404b801a 0xc021403f8096 0xeea02bc03f0096 0xdfc74a82a31c86) (w 0x8ac67186010dc2 0x15d401f8057011e 0xc006804b004e 0x356c0504027802e)) (q (w 0x29c0298b4d10ea 0x5c00681470006 0x24cc00f403f804e 0x14c1de8925009a) (w 0x9c182803f014e 0x29c455403f801a 0xfe0068027007e 0x1d1428e81551381))) (q (q (w 0x33418882b5072e 0x640c3819101da 0x2c0018581014e 0x12e0068027007e) (w 0x640c380410321 0x12c1fb80a7001a 0x10601f800d004e 0x14c1518c0700c5)) (q (w 0x68401a80a70182 0x9c006808f0082 0xfe01f8003002e 0x21e40f083e50b49) (w 0x1bb4173883f0c4a 0xa9438a81010a82 0x39c55881470ae2 0x2d34197832b070e))))) (q (q (q (q (w 0x5465f809a8083 0xc1401d804f01c2 0x342c080170006 0x23cc061403b804e) (w 0x12f456b81a308ba 0x351c54b80810f0e 0xec00f801d152a 0x21d42b985710a66)) (q (w 0xc182887f0fe2 0xee00680270b02 0x1d3443c83071909 0x1eb408080510c4a) (w 0x2ac40a380410e2a 0x2d34195838701ce 0x9c00b80030076 0xee01f8681001a))) (q (q (w 0x1fc400d80150171 0x20419583128037 0x6c00f84df004a 0x1e1c0498bf903a6) (w 0x1f42b8829b0556 0xc143f888750ae6 0xfc3408027002e 0x6e01d83f70b32)) (q (w 0x14e42a282030ae5 0x15c43d681010a82 0x39c5588681028e 0xc1de832b070e) (w 0xe1c01f800d004e 0x21fa00dc0170036 0xa8c58a88851862 0x3400d8027002e)))) (q (q (q (w 0x5c0a3807c804b 0x3401f8681004e 0x6c15180250b32 0x9607087c48037) (w 0xee438a82b70009 0x180c4cb8539133a 0xe1c07381a1028e 0xc401280058182)) (q (w 0x9604781a70342 0xed41c083590621 0x21430382e7053a 0x53c0ea81db1d52) (w 0x8ac43a82a31d42 0x940608035011e 0x5c013803f0d02 0x1400d800d0006))) (q (q (w 0x5c01f8681011e 0x6c00680270006 0x1626e81328007 0x15c2006c22d008d) (w 0xc18f40178262 0x2eb4635824a8037 0x203458a8820804b 0xbf43c840278006)) (q (w 0x19a401c84ed0ee6 0xe6001881f0162 0x240f981150cd5 0xe601c80110226) (w 0x6e201dc1731041 0x11bc1e0845d0652 0x7f419c875d0f5a 0x4fc1ff82cf0412)))))) (q (q (q (q (q (w 0x1f2c3408c290e06 0x12b440d8851102a 0x3c4001880d0926 0xe4334857101fe) (w 0x1b440d8851101a 0x54007403f8006 0x3e00188210036 0x204c00dc41b0329)) (q (w 0x2064236876f152e 0x3fc41080f110a2 0xfc01085710a66 0x2034428806d1036) (w 0x1e1a01fc0390006 0x1e9c00e81050452 0x34550401d90fe 0x392c57881570f7a))) (q (q (w 0x362b983cb003a 0x16c54a813d16fd 0x1060108573001a 0x162415d87ad0295) (w 0x18f41e0884507fe 0xca41ef83fd0c72 0x1a6435083170ca2 0x15c426b84930362)) (q (w 0x4646c1845d0ae6 0x360c106868703a6 0x5fc03680390236 0x7ba023c03f0232) (w 0xb2416380890d2e 0x46402383f703ea 0x1b42be8039007e 0xc241358e30808f)))) (q (q (q (w 0x8a2025c34d020a 0x6c3cc404d820a 0x2ddc069876f152e 0x44488846d0096) (w 0x12200dc4d70042 0x744ce82910552 0x136c299801b001a 0x15cc2b880910796)) (q (w 0x11c010801100ce 0x4601f803900da 0xa8c45589b50c59 0x34f440f88510037) (w 0xb7201cc0030022 0xc5c0f7868702fa 0xe408c857309ae 0x24946f940398022))) (q (q (w 0x137c1c186ee807f 0x18b410582eb104a 0x22ac6f985731a7a 0xa8c01c80210006) (w 0x1fb409b40478022 0x1664024c2a31a7a 0x172438983428097 0x18b41e5813705a6)) (q (w 0x37cc17584a90ae6 0xd415180591156 0x84023868100a3 0x4600880030072) (w 0xe603f82a31d89 0x22cc3d780150ee5 0x194409866911ba 0xc40f80030022))))) (q (q (q (q (w 0x3242c0847e802b 0x3c400180650132 0x560088015001e 0x26ac1ab8251055d) (w 0xac415c82cd055a 0x44c00389630002 0x2541864047821e 0x52416480331952)) (q (w 0x11c1fb805503ea 0x5c407740478232 0x14e008810f0246 0x4400a81190195) (w 0x24442c0810880af 0x2ac456b405980da 0x114c15589630002 0x9041ef8eb1193a))) (q (q (w 0x135c4c7831706c2 0x26402c85730ae2 0x11c08c805300ae 0x60088015021e) (w 0xcc4b180951215 0x46400081490067 0x2082000c011002a 0x20543e5810102e2)) (q (w 0x1b440d8933103e 0x840088003101a 0x5543e140158002 0xef441980bf070a) (w 0x5540ae4005800a 0x9dc1de8005124a 0x62419482cd0056 0x4544b182b9064e)))) (q (q (q (w 0x44c003800903e6 0x4400a80010042 0x147c0c6400581e2 0x16bc15e834b050e) (w 0x62c70c82868057 0x9401581050632 0xdc2c083eb01ae 0xae03685af1222)) (q (w 0x1401585dd0081 0xde0088001002a 0x135c00e80ff0051 0x842b9800d0796) (w 0x400a80050056 0x3fc00e40298022 0x5c2b983cb09ae 0x14015802101de))) (q (q (w 0xdc0088001002a 0x3fc54a401d8052 0x15cc00684d716fe 0x4002802b0042) (w 0x5400e81050022 0x1cec724821a801b 0xfdc29e82cb031e 0x275c05b401d83ea)) (q (w 0x15fc11f82e1087a 0x371c17f82cd0b52 0x25402f82c30472 0xcc08a8c5d061a) (w 0xfdc0fa8149003a 0x400a8005001a 0x10c41040018022 0x203415180d91562))))))) (q (q (q (q (q (q (w 0x3a0c18b40058006 0x464455832914ba 0x4400281130002 0x3594037400d8002) (w 0x2b0200ec0c9002b 0xa601f8361007a 0x14006801d0232 0x1600082a30022)) (q (w 0x15cc013804311e9 0x1400080110006 0x33ec0d18c66801b 0x454762857309ba) (w 0x8400081130546 0x142006c00d000a 0x3400ec6810006 0x1600080050042))) (q (q (w 0x142cc80490001 0x14021800e800b 0xa2006c0110002 0xa8c00681190086) (w 0x360088001000a 0x34010801d0009 0x45412c40018002 0x1dd4022882e800b)) (q (w 0x27c0e68112801b 0x62007c0030002 0x2f0c0118237125a 0xc000809f0ed2) (w 0x13344e0400f801e 0x6402681fb0586 0x74c7514011839a 0x1fc02e8a670356)))) (q (q (q (w 0xc04f81e3046e 0x72c533401d8002 0x744e040218382 0x3c0e680210022) (w 0x460018001013e 0xa8c238814f0019 0x1fc32581f9005a 0x41411b845f0066)) (q (w 0x1da40e081e302a2 0xc000809f0882 0x33ba006c011001e 0x78c11b81bf00ba) (w 0x73421a800f869a 0x71c0e282928023 0xd3408282370572 0x1da40e081e302a2))) (q (q (w 0xc04f80110882 0x1e7a000c001001a 0x21fa001c799107a 0x94324400d817a) (w 0xa3c2928422803b 0x860008b9b06fa 0x2012c2d10001 0x9140004027873a)) (q (w 0xae2a580008053 0x2016c1670001 0xdc4000403382c6 0xf60a98000806f) (w 0x201fc15f0001 0xdec000404186f2 0x1161bb80008087 0x2023c37d0001))))) (q (q (q (q (w 0x4d4000404985aa 0x1461218000809b 0x2029c2d90001 0x243400040578326) (w 0x16e31b800080b3 0x202ec66f0001 0x17b4000405f851e 0x18e14c800080c3)) (q (w 0x2032cbfd0001 0x1b640004067836a 0x1ae36f800080d3 0x2038c3ef0001) (w 0xb7c00040738386 0x1de176800080eb 0x203dc2f10001 0x2264000407d83da))) (q (q (w 0x2160fb80008103 0x2043c8bb0001 0x1ee4000408984ea 0x25e17b80008123) (w 0x204dc7410001 0x2a04000409d8492 0x28e10f80008143 0x2053c6350001)) (q (w 0x145c00040a98442 0x2ce4278000815b 0x205bc8a30001 0x1fec00040b993ea) (w 0x2f654280008177 0x2061c31b0001 0xc8400040c59292 0x32e11d8000818f)))) (q (q (q (w 0x2066c9790001 0xc9400040d59122 0x36e196800081af 0x206ec3350001) (w 0x8f400040e18332 0x39e097800081c7 0x2074cdb50001 0x2f5400040eb82ea)) (q (w 0x396072800081df 0x207ac1ff0001 0x2ac00040f782d2 0x605280008157) (w 0x2961a581e7014d 0x18a07cc1cf0e91 0x18a07dc27712ce 0x17e2c180fb00be))) (q (q (w 0xa0c0e48347014d 0x36a031c0a5009a 0x1ba07dc04d01d6 0x81c07fcc230502) (w 0x39c01684230042 0x7a080c0e102b2 0x404070805f015e 0x2bfc26e8968815f)) (q (w 0x2fe06580bf112a 0x1f40c6803d1bcd 0x3b4114819700ae 0x27c0938d890062) (w 0x3a72018c0e1003e 0x2fc01886f70ad6 0x17c057808f003e 0x3da018c10101c2)))))) (q (q (q (q (q (w 0x27e19b80c312c6 0x137467d83010155 0x1cc2b9802d01c2 0x38400f85710a66) (w 0x23cc19d40738062 0x27c03981910157 0x112039c031005a 0x2e1446b82b509d2)) (q (w 0x1164b183010312 0x7c02280d7097d 0xc6039803101c2 0xc601880e10161) (w 0x218444189770f85 0xc40a0803d1266 0x1b403980e1003e 0x11607e80da8063))) (q (q (w 0x1cc018815d003d 0x65c06a403181c2 0x32c00c89c10322 0x2be10c80308033) (w 0x162058c0c701e9 0x2060a080810a7e 0x2d7c040819706d9 0xf44c7814101c2)) (q (w 0x24c0c380b1011e 0xf4019803f033e 0xc400c8073015e 0x4544b181888033) (w 0x1407c40318226 0x640188033007e 0x2dc067818c8033 0xb4014809f012e)))) (q (q (q (w 0x36c07f84228053 0xa4016802101ce 0xc601681908043 0xac24080db0199) (w 0x8401880950846 0x85a010c029005a 0xc600f84bd0276 0x108c072845d01da)) (q (w 0x8400389630602 0x1e01680e10052 0x3ca010c05f013d 0x114023405f89be) (w 0x6340768bd70006 0x7c003805f01ce 0x397c00b404581c2 0x19fc1f58ae30ca2))) (q (q (w 0x1f40c4802b00fe 0xaa00bc0dd06fe 0x38407e874501c6 0x14c068825a80e7) (w 0x11400b8073023a 0x842c080e10032 0x17c0014017800e 0xc00e880e8007)) (q (w 0x258c180818901da 0x842c080170012 0x1c070801f0032 0x5040098058802f) (w 0x4e01f8033007a 0x96407681030005 0x1c00b80038026 0x13a010c0e1003e))))) (q (q (q (q (w 0x1b42c08021003a 0xf400380e10032 0x2aa003c017007e 0x1c01681910052) (w 0x7c0018218802f 0x864003400381c2 0xbc19f819a803b 0xdc0158295032e)) (q (w 0x2c42c0805d0e8a 0x3840cf8093030e 0x6400380170006 0x7401f8033007a) (w 0x18c6a080e48007 0x1f4074400780a2 0x28c00380cd0152 0x3ec0778188800f))) (q (q (w 0xaac0df80a70566 0x5e1de83bf0652 0x10403b804d01d5 0xc00c801706fe) (w 0x760df82b8802f 0x1d44b1801311b5 0xef41e0837f0536 0xca401f803301c2)) (q (w 0xa2c13482968043 0x840628069043a 0xfc00e80fb068e 0x29407080170066) (w 0x1e00c8003000e 0x44002800f0ed1 0x3c400c8003000e 0x1601385ee8007)))) (q (q (q (w 0xc0c8808b00f5 0x15cc26b801a800f 0xd40ec400f8006 0x5e34085990006) (w 0x13a00cc0150005 0x264c191401b807a 0x45401c8188803b 0x9fc11180b68043)) (q (w 0x9e0c8807f0546 0xc01380570869 0x4a014c00f004f 0xf422089c10346) (w 0x1da2009c0c1005a 0x63401481050022 0x362007c00f0026 0xc00780118096))) (q (q (w 0xbe00880028053 0x3c001804b0225 0x88c03040358052 0xde6f9827f06fe) (w 0xa400180210069 0xd651988c68043 0xd469e84bf10a5 0xf401480030546)) (q (w 0x3e0078021005a 0x860078013004d 0x84013c1e30869 0x1e42007c00f0026) (w 0x85c06984df0252 0x238a009c01f0062 0xfc019875b0102 0x17c403c80428043)))))))) (q (q (q (q (q (w 0xd4c35d802500e2 0x1ce447f824b0142 0xa1a012c0df0b5e 0x16bc0c58e19017a) (w 0xc600780b48053 0x75c1a780090111 0xc4e08769007a 0x35040564009801e)) (q (w 0x3c024802d019a 0x45c0db8000806b 0x11ec032819d00ce 0x14e41194001805a) (w 0x45c3ec8c0106ba 0x353404e40398222 0x11a01cc00b0072 0x1060018189185a))) (q (q (w 0xc151812510da 0xe400d800f16c2 0x2d84064800b0006 0x33200dc00f0002) (w 0x1574016818510da 0x34b44e986430136 0x942f98d770bea 0x963c6806f01be)) (q (w 0xdfc21a8df30005 0x4c00140398172 0xe4067834f005a 0xb40c680ed005a) (w 0xe600d80550027 0xe4021c435101d 0x3c00d801f004a 0x10d406c80028037)))) (q (q (q (w 0x1af200dc01b00aa 0x16bc018809913e2 0xc00782a30016 0xb45188254804b) (w 0x22aa018c00b001e 0xcc401d40398016 0x296c3d0403b8016 0xc401c803b0f4e)) (q (w 0x5400d80250006 0xa200ac01b0006 0x3c00180051326 0x1600d80150012) (w 0xa8c1e5878b026d 0x16640098042804b 0x1a040048005004a 0x5400f80030036))) (q (q (w 0x2e1400488aa800b 0x16001801b000a 0x642004c21100d5 0x2e402d826305c6) (w 0xc0168035019a 0x4e00780050092 0x1240018b731155 0x740014015801e)) (q (w 0x6e002800f0092 0x160403785b50011 0x2cc55e837f0122 0x54062801b022a) (w 0x4c00780050092 0x270401e80268013 0x1b82002c0050012 0x23fc14280a10c26))))) (q (q (q (q (w 0x37c002800f03be 0xa8c01b4009801e 0x5c01740138106 0x840eb8088802b) (w 0x1400780030346 0x5c52d8372802f 0x1a00bc08f0006 0x32c22081a301aa)) (q (w 0x154002801500ae 0x1e00a8055002e 0x135c0868a250119 0x359400780050012) (w 0x26003800300de 0x75c0c8838d0e85 0x7c00280570346 0xac0dd8744802b))) (q (q (w 0x5e0078033005a 0x6da004c009005d 0x14020804701fa 0x2d5a00dc00f0056) (w 0x13e427883171012 0x68c0078107010e 0x6a00ec00500ae 0x68c00e801703ae)) (q (w 0xc151800500ae 0x21c000804e802f 0x6004800f000a 0x93a009c0130ed5) (w 0x285c1bf807f086e 0xc2f58013010a 0x216c5618c408027 0x7c0068e4b0026)))) (q (q (w 0x2400b80030002 0x60018011000e 0x600080070031 0x1c0d180d50029) (w 0xe00280010016 0x1104620803d04e1 0x406080030046 0x2ec11b4001800e)) (w 0xc24019803f14ce 0x40248105015a 0x5001e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h32 h39 h48 h55 h56 h59 h61 h79 h80 h95 h96 h97 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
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
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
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
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4027,(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,(R u34 Z1801 34),Z2753⟩,⟨⟨(R u39 Z307 39),Z4159,(R u39 Z307 39),(R u39 Z307 39)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2109,Z3071⟩,⟨Z542,(R u82 Z1332 82),(R Z2271 u112 112),Z3517⟩,⟨(R Z720 u80 80),(R u32 Z1501 32),(R Z2537 u97 97),Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u39 Z1866 39),(R u127 Z2850 127)⟩,⟨Z391,(R u32 Z1190 32),(R u98 Z2154 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z571,(R (R Z1389 u95 95) u123 123),Z2313,Z3639⟩,⟨(R u48 (R u32 Z793 32) 48),Z1535,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨Z184,Z4097,Z184,Z184⟩,Z1059,(R u98 Z1937 98),Z2946⟩,⟨(R u1 Z426 1),Z1251,Z2198,(R Z3229 u128 128)⟩,⟨Z618,(R u32 Z1413 32),(R u48 Z2341 48),Z3749⟩,⟨(R u82 Z902 82),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R Z2646 u123 123),Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4131,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),Z2067,Z2989⟩,⟨Z497,Z1286,Z2232,Z3427⟩,⟨(R u79 Z657 79),Z1464,(R Z2379 u112 112),Z3849⟩,⟨Z937,(R u39 Z1751 39),Z2719,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R u98 Z1827 98),Z2761⟩,⟨⟨(R Z321 u15 15),Z4166,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1161,(R Z2115 u97 97),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z546,Z1344,Z2283,Z3553⟩,⟨(R u79 Z765 79),Z1506,(R u34 (R u18 Z2551 18) 34),Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,Z1886,(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨(R Z401 u80 80),(R u56 (R u32 Z1200 32) 56),(R u98 Z2161 98),Z3197⟩,⟨Z594,Z1394,(R Z2323 u125 125),Z3649⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1547 u96 96),Z2621,Z3941⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,Z1069,(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u65 Z440 65),Z1262,Z2207,Z3318⟩,⟨Z638,Z1428,(R u48 Z2345 48),Z3771⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),(R u56 Z2654 56),Z3982⟩⟩,⟨⟨⟨Z244,Z4143,Z244,Z244⟩,(R u82 Z1113 82),Z2083,Z2994⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R u48 Z2240 48),Z3446⟩,⟨Z663,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u127 (R u79 Z2427 79) 127),Z3895⟩,⟨Z949,(R u39 Z1764 39),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u98 Z1837 98),Z2787⟩,⟨Z332,(R Z1176 u95 95),(R u34 Z2125 34),Z3111⟩,⟨(R u79 Z551 79),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3586⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u32 Z1512 32),(R u98 (R u82 Z2577 82) 98),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,(R (R Z1899 u97 97) u103 103),Z2920⟩,⟨(R Z405 u80 80),(R (R Z1230 u96 96) u120 120),Z2174,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z605,(R u32 Z1400 32),(R Z2328 u125 125),Z3668⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1552 u96 96),Z2630,Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4121,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1074,(R u39 Z1971 39),Z2965⟩,⟨(R u65 Z447 65),Z1268,(R Z2220 u123 123),Z3324⟩,⟨(R u79 Z646 79),Z1440,Z2363,Z3800⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),Z2671,Z3986⟩⟩,⟨⟨⟨Z282,Z4149,Z282,Z282⟩,(R u82 Z1120 82),Z2091,Z3001⟩,⟨Z520,(R u82 Z1316 82),Z2252,Z3491⟩,⟨Z703,Z1490,(R (R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64) u176 176),Z3900⟩,⟨Z953,Z1780,Z2733,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1841 98),(R Z2802 u120 120)⟩,⟨(R Z349 u103 103),(R Z1181 u95 95),(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z557 79),Z1370,Z2304,Z3632⟩,⟨(R u32 Z789 32),Z1525,Z2594,Z3930⟩⟩,⟨⟨⟨Z172,Z4083,Z172,Z172⟩,Z1052,(R u34 Z1910 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z420 1),Z1239,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z613 u80 80),(R u32 Z1406 32),(R u48 Z2332 48),Z3704⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1623 32),(R Z2641 u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4126,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2971⟩,⟨Z455,Z1280,(R u48 Z2224 48),Z3357⟩,⟨Z652,Z1447,Z2375,Z3817⟩,⟨Z926,(R u98 Z1740 98),(R Z2696 u120 120),Z3998⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,Z1135,Z2097,Z3013⟩,⟨(R Z533 u15 15),(R u82 Z1325 82),Z2259,Z3498⟩,⟨Z707,(R (R Z1497 u95 95) u125 125),Z2511,Z3908⟩,⟨Z963,(R (R Z1793 u97 97) u103 103),(R Z2748 u125 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),(R u34 Z1802 34),(R u56 Z2755 56)⟩,⟨⟨(R u39 Z310 39),Z4160,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2111 u97 97),Z3085⟩,⟨(R u79 Z543 79),(R u82 Z1334 82),(R Z2275 u112 112),Z3519⟩,⟨(R Z721 u80 80),(R u32 Z1502 32),(R Z2538 u97 97),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u39 Z1867 39),(R (R Z2855 u103 103) u120 120)⟩,⟨Z395,(R u56 (R u32 Z1191 32) 56),(R u98 Z2157 98),(R Z3123 u128 128)⟩,⟨(R Z586 u140 140),(R (R Z1390 u95 95) u123 123),Z2315,Z3641⟩,⟨(R u32 Z794 32),Z1536,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨Z185,Z4099,Z185,Z185⟩,Z1063,(R u98 Z1938 98),Z2947⟩,⟨(R Z429 u137 137),Z1254,Z2200,(R u127 Z3260 127)⟩,⟨Z624,Z1418,(R u48 Z2342 48),Z3756⟩,⟨(R u82 Z903 82),(R (R (R u32 Z1632 32) u64 64) u160 160),Z2647,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z2076,Z2990⟩,⟨Z498,Z1287,Z2233,Z3428⟩,⟨(R u79 Z658 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2381 u112 112),Z3854⟩,⟨Z938,(R u39 Z1752 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R u98 Z1828 98),(R u56 Z2767 56)⟩,⟨⟨(R u79 Z328 79),Z4167,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1167,Z2117,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z547,Z1349,Z2285,Z3559⟩,⟨(R u79 Z768 79),Z1507,(R u34 (R u18 Z2557 18) 34),Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,Z1887,(R (R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨Z402,(R u56 (R u32 Z1202 32) 56),(R u98 Z2163 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z595,(R u32 Z1395 32),(R Z2325 u125 125),Z3651⟩,⟨Z830,(R Z1548 u96 96),Z2623,Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4117,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u65 Z441 65),Z1264,Z2211,Z3319⟩,⟨(R Z639 u15 15),Z1429,Z2348,Z3773⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),Z2655,Z3983⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,(R u82 Z1114 82),Z2086,Z2995⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R u48 Z2241 48),Z3449⟩,⟨Z664,Z1478,(R u48 Z2448 48),Z3896⟩,⟨Z950,(R u39 Z1765 39),Z2727,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4040,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R u98 Z1838 98),Z2788⟩,⟨(R u79 Z334 79),(R Z1177 u95 95),(R u34 Z2128 34),Z3112⟩,⟨Z554,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3587⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u32 Z1513 32),(R u98 (R u82 Z2583 82) 98),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,(R (R Z1900 u97 97) u103 103),Z2921⟩,⟨Z406,(R (R Z1234 u96 96) u120 120),Z2179,Z3221⟩,⟨Z606,(R u32 Z1401 32),Z2329,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),(R u32 Z1617 32),Z2632,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4122,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,(R (R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55) u167 167),Z2966⟩,⟨(R u65 Z449 65),Z1273,(R Z2221 u123 123),Z3325⟩,⟨(R u79 Z647 79),(R Z1441 u96 96),Z2364,Z3810⟩,⟨Z917,(R u98 Z1736 98),Z2681,Z3995⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,(R u82 Z1121 82),Z2093,Z3003⟩,⟨Z522,(R u82 Z1319 82),Z2253,Z3493⟩,⟨Z704,(R Z1494 u95 95),(R (R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64) u176 176),Z3901⟩,⟨Z960,Z1781,Z2738,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),Z1852,(R Z2805 u120 120)⟩,⟨Z353,Z1182,(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z558,Z1375,Z2306,Z3633⟩,⟨(R u48 Z790 48),Z1532,Z2597,Z3932⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,Z1053,(R u34 Z1922 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z421 1),Z1242,(R (R (R Z2195 u47 47) u59 59) u171 171),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z614 u80 80),(R u32 Z1407 32),(R u48 Z2333 48),Z3706⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2642 u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4127,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z2972⟩,⟨Z460,Z1282,(R u48 Z2228 48),Z3382⟩,⟨Z653,Z1452,(R Z2376 u112 112),Z3823⟩,⟨Z934,(R u98 Z1742 98),(R Z2699 u120 120),Z4002⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4155,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1141,Z2102,Z3015⟩,⟨(R Z534 u15 15),(R u82 Z1328 82),Z2265,Z3500⟩,⟨Z715,(R Z1498 u125 125),Z2512,Z3910⟩,⟨Z964,(R (R Z1794 u97 97) u103 103),(R Z2750 u125 125),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4029,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),(R u34 Z1813 34),(R u56 Z2756 56)⟩,⟨⟨(R u39 Z316 39),Z4161,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1156,(R Z2112 u97 97),Z3087⟩,⟨(R u79 Z544 79),Z1341,Z2276,Z3521⟩,⟨(R Z723 u80 80),(R u32 Z1503 32),(R Z2539 u97 97),Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R u39 Z1868 39),(R u56 Z2872 56)⟩,⟨Z398,(R u56 (R u32 Z1197 32) 56),(R u98 Z2158 98),Z3177⟩,⟨(R Z588 u140 140),(R (R Z1392 u95 95) u123 123),Z2317,Z3642⟩,⟨(R u48 Z795 48),Z1545,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4101,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R u98 Z1942 98),Z2948⟩,⟨(R u65 Z434 65),Z1259,Z2201,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z628,Z1423,(R u48 Z2343 48),Z3765⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),(R u56 Z2652 56),Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1108 82),Z2077,Z2991⟩,⟨Z501,(R u18 Z1290 18),(R u48 Z2235 48),Z3430⟩,⟨(R u79 Z659 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u127 Z2420 127),Z3866⟩,⟨Z940,Z1756,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u98 Z1829 98),(R u56 Z2768 56)⟩,⟨Z329,Z1168,(R u34 Z2119 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z548,Z1355,Z2294,Z3560⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1508,(R u34 (R u18 Z2560 18) 34),Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,Z1888,(R (R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨(R Z403 u80 80),Z1211,Z2170,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z600,Z1398,(R Z2326 u125 125),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1549 u96 96),Z2624,Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4118,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1071,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u65 Z443 65),Z1265,(R Z2217 u123 123),Z3321⟩,⟨(R Z640 u15 15),Z1430,Z2354,Z3774⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),(R u56 Z2664 56),Z3984⟩⟩,⟨⟨⟨Z277,Z4147,Z277,Z277⟩,(R u82 Z1115 82),Z2088,Z2997⟩,⟨Z512,(R u18 Z1303 18),(R u48 Z2242 48),Z3488⟩,⟨Z669,Z1479,(R (R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64) u176 176),Z3898⟩,⟨Z951,Z1766,Z2729,Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u82 Z1007 82),(R u98 Z1839 98),Z2789⟩,⟨(R u79 Z340 79),(R Z1179 u95 95),(R u34 Z2131 34),Z3113⟩,⟨(R u79 Z555 79),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3602⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u32 Z1515 32),(R u98 (R u82 Z2586 82) 98),Z3926⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,Z1048,(R (R Z1901 u97 97) u103 103),Z2922⟩,⟨(R u1 Z414 1),Z1235,Z2185,Z3222⟩,⟨Z607,Z1403,(R u48 Z2330 48),Z3697⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1618 32),Z2633,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4123,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1077 18),(R (R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55) u167 167),Z2968⟩,⟨(R u65 Z450 65),Z1274,(R Z2222 u123 123),Z3327⟩,⟨(R u79 Z648 79),(R Z1442 u96 96),Z2365,Z3813⟩,⟨Z922,(R u98 Z1737 98),Z2682,Z3996⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1129,Z2094,Z3004⟩,⟨Z528,(R u82 Z1322 82),Z2257,Z3495⟩,⟨Z705,(R (R Z1495 u95 95) u125 125),Z2488,Z3902⟩,⟨Z961,Z1782,Z2739,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u39 Z1854 39),(R u127 Z2843 127)⟩,⟨Z380,(R u32 Z1184 32),(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z562,Z1381,Z2307,Z3635⟩,⟨(R u32 Z791 32),Z1533,Z2598,Z3933⟩⟩,⟨⟨⟨Z175,Z4091,Z175,Z175⟩,Z1057,(R u98 Z1932 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z423 1),Z1247,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z616 u80 80),(R u32 Z1411 32),Z2337,Z3726⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R Z2644 u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4128,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2064,Z2977⟩,⟨Z486,Z1283,(R u48 Z2229 48),Z3422⟩,⟨Z654,Z1453,(R Z2377 u112 112),Z3847⟩,⟨Z935,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z4003⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4156,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2103,Z3016⟩,⟨(R u79 Z539 79),(R u82 Z1329 82),Z2269,Z3505⟩,⟨(R Z718 u80 80),(R (R Z1499 u95 95) u125 125),Z2513,Z3911⟩,⟨Z966,(R (R Z1795 u97 97) u103 103),(R Z2751 u125 125),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u98 Z1826 98),(R u56 Z2757 56)⟩,⟨⟨(R u39 Z319 39),Z4165,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1158,(R Z2114 u97 97),Z3091⟩,⟨(R u79 Z545 79),Z1343,Z2281,Z3524⟩,⟨(R u79 Z763 79),(R u32 Z1504 32),Z2541,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,Z1877,(R (R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64) u184 184)⟩,⟨(R Z400 u80 80),(R u32 Z1199 32),(R u98 Z2160 98),Z3194⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),Z2320,Z3644⟩,⟨(R u48 (R u32 Z796 32) 48),Z1546,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4114,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,(R u98 Z1943 98),Z2958⟩,⟨(R u65 Z437 65),Z1260,Z2205,Z3317⟩,⟨Z637,Z1424,(R u48 Z2344 48),Z3769⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),(R u56 Z2653 56),Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1109 82),Z2080,Z2992⟩,⟨Z504,(R u18 Z1293 18),(R u48 Z2236 48),Z3445⟩,⟨(R u79 Z660 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u127 (R u79 Z2424 79) 127),Z3868⟩,⟨Z948,(R u39 Z1763 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),(R u98 Z1836 98),Z2778⟩,⟨(R u79 Z331 79),Z1171,(R u34 Z2122 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u79 Z550 79),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3582⟩,⟨(R (R u79 Z772 79) u80 80),Z1510,(R u34 (R u18 Z2561 18) 34),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z1898,Z2912⟩,⟨(R Z404 u80 80),Z1214,Z2172,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z601,(R u32 Z1399 32),(R Z2327 u125 125),Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1550 u96 96),Z2626,Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4119,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1072,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u65 Z446 65),Z1267,(R Z2219 u123 123),Z3323⟩,⟨(R u79 Z645 79),Z1436,Z2361,Z3799⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R u56 Z2665 56),Z3985⟩⟩,⟨⟨⟨Z281,Z4148,Z281,Z281⟩,(R u82 Z1119 82),Z2089,Z2998⟩,⟨Z515,(R u18 Z1306 18),Z2247,Z3489⟩,⟨Z702,Z1481,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3899⟩,⟨Z952,Z1770,Z2730,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1840 98),Z2799⟩,⟨(R u79 Z343 79),(R Z1180 u95 95),(R u34 Z2134 34),Z3117⟩,⟨(R u79 Z556 79),Z1369,Z2303,Z3613⟩,⟨(R (R u79 Z776 79) u95 95),(R u32 Z1516 32),(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4081,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1051,Z1905,Z2932⟩,⟨(R u1 Z417 1),Z1236,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3223⟩,⟨(R Z612 u80 80),Z1404,(R u48 Z2331 48),Z3703⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1620 32),Z2639,Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4125,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1081 18),(R (R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55) u167 167),Z2969⟩,⟨(R u65 Z452 65),Z1277,Z2223,Z3328⟩,⟨Z650,(R Z1446 u96 96),Z2374,Z3816⟩,⟨Z924,(R u98 Z1739 98),Z2693,Z3997⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,Z1130,Z2096,Z3007⟩,⟨Z532,(R u82 Z1323 82),Z2258,Z3496⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),Z2499,Z3907⟩,⟨Z962,Z1792,(R Z2747 u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u39 Z1855 39),(R u127 Z2847 127)⟩,⟨Z383,(R u32 Z1187 32),(R u98 Z2152 98),(R Z3121 u123 123)⟩,⟨Z565,(R Z1388 u95 95),Z2309,Z3637⟩,⟨(R u48 Z792 48),Z1534,Z2610,Z3934⟩⟩,⟨⟨⟨Z176,Z4093,Z176,Z176⟩,Z1058,(R u98 Z1936 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u1 Z424 1),Z1248,Z2197,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z617 u80 80),(R u32 Z1412 32),Z2339,Z3745⟩,⟨(R u82 Z901 82),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R Z2645 u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),Z2065,Z2978⟩,⟨Z491,Z1285,(R u48 Z2230 48),Z3424⟩,⟨(R u79 Z656 79),Z1455,(R Z2378 u112 112),Z3848⟩,⟨Z936,Z1746,Z2710,Z4004⟩⟩,⟨⟨⟨Z300,Z4157,Z300,Z300⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2106,Z3017⟩,⟨Z541,(R u82 Z1331 82),(R Z2270 u112 112),Z3506⟩,⟨(R Z719 u80 80),Z1500,Z2525,Z3912⟩,⟨Z967,Z1799,(R Z2752 u125 125),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
