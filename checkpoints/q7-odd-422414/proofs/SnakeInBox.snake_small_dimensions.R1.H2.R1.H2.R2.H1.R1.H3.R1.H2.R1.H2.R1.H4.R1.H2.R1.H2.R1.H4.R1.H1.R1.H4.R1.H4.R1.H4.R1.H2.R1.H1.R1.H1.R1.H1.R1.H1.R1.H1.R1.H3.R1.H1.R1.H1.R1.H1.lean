import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133056611369066) (lf 141838208024582) (lf 141838208024582)) (lf 129204227498123) (lf 50033618231379) (lf 64329148424243)) (node (lf 918828892453707914) (lf 106114751783057) (lf 5973401685) (lf 139104597410012)) (node (lf 118207768879251) (lf 12282380438) (lf 1135028616763637916) (lf 3260753)) (node (lf 88521156264080) (lf 178126521466952) (lf 58830516477995) (lf 128653330300956))) (node (node (lf 10134610055) (lf 7315365933) (lf 120410953375891) (lf 66528306159701)) (node (lf 88520417992841) (lf 1466419) (lf 136903762043033) (lf 3211543)) (node (lf 972865490711134356) (lf 94298575369917379513745432) (lf 57731273482311) (lf 3342697)) (node (lf 56628540203047) (lf 1646665) (lf 1941613) (lf 136351656640566))) (node (node (lf 756688309946753158) (lf 26391433494542) (lf 16443416787) (lf 136905641074869)) (node (lf 5570453523) (lf 133603213615283) (lf 121510733439131) (lf 3326251)) (node (lf 50031738707979) (lf 12550815898) (lf 1071984270166999238) (lf 100065222246416)) (node (lf 1035923583082487942) (lf 1486237360156401674) (lf 139104127639725) (lf 128655746220096))) (node (node (lf 13624270987) (lf 35737416622121) (lf 47834259308566) (lf 136905574121688)) (node (lf 954862087519248530) (lf 7852236853) (lf 8389369941) (lf 3227973)) (node (lf 414364153013288972) (lf 95507501207548606221221916) (lf 132506789404873) (lf 1245208)) (node (lf 1400875) (lf 7315628109) (lf 1974385) (lf 131955757547606)))) (node (node (node (node (lf 9799024774) (lf 136355548954736) (lf 9799024774) (lf 9799024774)) (lf 129205167022219) (lf 63228026216531) (lf 63779392602162)) (node (lf 3154255887) (lf 132504104607917) (lf 5973401625) (lf 3162371)) (node (lf 118209782145171) (lf 35737953558581) (lf 761945) (lf 3293523)) (node (lf 368681) (lf 14228750536) (lf 58830449360938) (lf 138548935098396))) (node (node (lf 13355901063) (lf 11879686285) (lf 1089988771796639890) (lf 68727597867093)) (node (lf 720655664502898824) (lf 63225475784723) (lf 1117012018828214424) (lf 3178789)) (node (lf 1269787) (lf 33539064487979) (lf 57181517660198) (lf 3342701)) (node (lf 10847144912192706764806) (lf 729161) (lf 68726792478797) (lf 117660227125306))) (node (node (lf 1138699) (lf 131403519221931) (lf 14564368533) (lf 1135041812513849524)) (node (lf 14161191059) (lf 133602945163411) (lf 122610245001371) (lf 3326259)) (node (lf 102814874558603) (lf 35738222026805) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 3825541159) (lf 129206375243915) (lf 132507057627309) (lf 138551351017536))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 122610110881943) (lf 2072701)) (node (lf 3691192343) (lf 1499191) (lf 8389369885) (lf 3162439)) (node (lf 990879889489084564) (lf 35738222010417) (lf 136905372803273) (lf 128653061865496)) (node (lf 32438747488267) (lf 15906611405) (lf 7584161841) (lf 126458467762266)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 1053944578930204810) (lf 12470404365078758055954) (lf 134706483585203)) (node (lf 96216999387275) (lf 132503030800529) (lf 8120901705) (lf 3260675)) (node (lf 963870385950048390) (lf 66524816023607) (lf 194620672491619) (lf 3342685)) (node (lf 1482921) (lf 56630687883271) (lf 130307900137643) (lf 102266795671606))) (node (node (lf 110510650499207) (lf 1433647) (lf 5973385299) (lf 13724936103172250435636)) (node (lf 792721505079361672) (lf 63225878437907) (lf 50033349713947) (lf 3309861)) (node (lf 6107144219) (lf 270248416591036442) (lf 128108608643271) (lf 3309941)) (node (lf 100616656707719) (lf 15638012103) (lf 62129722466349) (lf 131953878499386))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 9003002018649834406036) (lf 66528306077753)) (node (lf 12013756563) (lf 1089973376486105234) (lf 990912328639266970) (lf 3309881)) (node (lf 120409073868939) (lf 33539064504349) (lf 66527500755017) (lf 131951059927056)) (node (lf 7046897705) (lf 128657491845258) (lf 1135039063399170220) (lf 1917034))) (node (node (lf 95118293049483) (lf 62126769446953) (lf 118211661586583) (lf 68727262249020)) (node (lf 5838659603) (lf 30239992635415) (lf 139103053766861) (lf 3162443)) (node (lf 1812127759) (lf 4362534960) (lf 1117024664621465800) (lf 138548666662936)) (node (lf 10994520702001000833034) (lf 925773) (lf 132507057856689) (lf 136354072559706)))) (node (node (node (lf 9597689991) (lf 7315234859) (lf 133605092925651) (lf 134156727763122)) (node (lf 95667176464518) (lf 8855234388183685070992) (lf 136903762043093) (lf 3350935)) (node (lf 119307280507017) (lf 66524816023605) (lf 15705358563) (lf 3342691)) (node (lf 30239724216359) (lf 118210990497927) (lf 1071986469458690218) (lf 119858981978166))) (node (node (lf 92919001391241) (lf 25841409253391) (lf 5973385237) (lf 139104664576213)) (node (lf 3422740499) (lf 102816619602099) (lf 50033282596890) (lf 3309863)) (node (lf 3959644171) (lf 32438948806682) (lf 131407143526599) (lf 3219847)) (node (lf 127005338427527) (lf 1044953874296258696) (lf 139104396091627) (lf 1572928))) (node (node (lf 11476770955) (lf 1071952929991475342) (lf 48934106488855) (lf 66528238960696)) (node (lf 86321931657363) (lf 7852171315) (lf 6241869901) (lf 3326269)) (node (lf 981886983818403978) (lf 68723839311925) (lf 13282160193960348811304) (lf 85772107743256)) (node (lf 11879653513) (lf 7315497035) (lf 16040943847) (lf 2064508))) (node (node (lf 112710479126669) (lf 132503030849709) (lf 972895731106496662) (lf 139104597410012)) (node (lf 5838921751) (lf 30239925518358) (lf 139103053652125) (lf 3293515)) (node (lf 88521223381137) (lf 12953452704) (lf 1925227) (lf 1277980)) (node (lf 96218878664843) (lf 7583899665) (lf 132507124957360) (lf 133056342933606))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 63227757764691) (lf 63228563054643)) (node (lf 1171471) (lf 132504104607919) (lf 66526426882133) (lf 139104597410012)) (node (lf 100615582834823) (lf 100617260679318) (lf 1135028616360984732) (lf 3342673)) (node (lf 105563922071704) (lf 1679561) (lf 59380809351242) (lf 131951865233436))) (node (node (lf 11208351879) (lf 11879686315) (lf 133605092909203) (lf 66528306159669)) (node (lf 97317584773261) (lf 32439284441139) (lf 136903762026649) (lf 3244315)) (node (lf 972861642219094152) (lf 94300641405253634983526424) (lf 57731273482279) (lf 3178861)) (node (lf 56628003266567) (lf 598087) (lf 68727060930667) (lf 138550679928886))) (node (node (lf 900803498022609030) (lf 25841342136334) (lf 14295916693) (lf 139104664330421)) (node (lf 10134659219) (lf 133602810945683) (lf 121510733373595) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 12550750362) (lf 1071984270166999206) (lf 102264245534736)) (node (lf 1035927981128999046) (lf 1486246156249423882) (lf 130307900154029) (lf 131954281152576))) (node (node (lf 11476885643) (lf 62125695688745) (lf 122610110882003) (lf 16712106216)) (node (lf 1237015) (lf 12148170901) (lf 6241820701) (lf 3260741)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 132506789404841) (lf 117657945423896)) (node (lf 32438747504683) (lf 14832738507) (lf 7584194665) (lf 133055269191766)))) (node (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 837765199746654346) (lf 50033618214931) (lf 63228495937586)) (node (lf 3154239499) (lf 132503030833297) (lf 66526426882121) (lf 3187075)) (node (lf 118209782145159) (lf 66524279136309) (lf 753752) (lf 3342675)) (node (lf 434217) (lf 1630279) (lf 131407546245323) (lf 105564793733166))) (node (node (lf 13356032135) (lf 15906250925) (lf 1089990970819895442) (lf 68727597867061)) (node (lf 792713258540826760) (lf 32439284424723) (lf 1794139) (lf 3195173)) (node (lf 1946378259) (lf 33539064487963) (lf 57181517430822) (lf 3285391)) (node (lf 100617059377319) (lf 860233) (lf 68726792478765) (lf 119859250413626))) (node (node (lf 1812062219) (lf 97318524477583) (lf 16443482325) (lf 1135043461982617780)) (node (lf 10403111059) (lf 133603213598867) (lf 999920078253867210) (lf 3178809)) (node (lf 120407060603019) (lf 35738222026797) (lf 1908841) (lf 119856431841296)) (node (lf 7046766631) (lf 129207314768011) (lf 139104127393965) (lf 1753174))) (node (node (lf 86321394720907) (lf 35737416605713) (lf 119311441649815) (lf 68727329366077)) (node (lf 5838675991) (lf 31339772796967) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 990879889489084556) (lf 35738154893360) (lf 136905372803241) (lf 131951596797976)) (node (lf 58827831894059) (lf 14832738445) (lf 62129655578672) (lf 128657491050586)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 12470512451469814947858) (lf 133605898215603)) (node (lf 96216999387271) (lf 132504104607889) (lf 5973286937) (lf 3285391)) (node (lf 1253401) (lf 66524279136297) (lf 194621209362531) (lf 3318163)) (node (lf 1482925) (lf 1468220762355195910) (lf 131407411962027) (lf 105565330604086))) (node (node (lf 92919001325703) (lf 26941189349415) (lf 6241820755) (lf 139104933028083)) (node (lf 1204243) (lf 11289668611578937106450) (lf 50583642456138) (lf 3326245)) (node (lf 50031738724379) (lf 32989308665898) (lf 131407277777095) (lf 3342709)) (node (lf 127005875314855) (lf 15638143177) (lf 13429734148749316948012) (lf 133053390143546))) (node (node (lf 5033385995) (lf 1071953480082866342) (lf 1761367) (lf 66528305946681)) (node (lf 14161240211) (lf 1482805) (lf 999919527894007962) (lf 3178813)) (node (lf 837755303000948874) (lf 68723570860085) (lf 66527500754985) (lf 133050571571216)) (node (lf 11879653543) (lf 1679437) (lf 16175194347) (lf 1966192))) (node (node (lf 112710479093899) (lf 62126769446929) (lf 122609976533143) (lf 68727262117948)) (node (lf 47832446984211) (lf 30790016974886) (lf 121510733389981) (lf 3195211)) (node (lf 213014) (lf 12953452704) (lf 1080992019110232232) (lf 100066027552796)) (node (lf 10994736874783114616842) (lf 630801) (lf 132507124990184) (lf 138553095848026)))) (node (node (node (lf 10134560903) (lf 4094042157) (lf 118211795902611) (lf 133605831098546)) (node (lf 95667109314694) (lf 8855301943827497320592) (lf 119311441764505) (lf 3162383)) (node (lf 119307817394325) (lf 35737953443865) (lf 16242229475) (lf 3178857)) (node (lf 56628003282983) (lf 127008023044231) (lf 1071986469458493610) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 216198623455920142) (lf 7852499029) (lf 139104664576181)) (node (lf 5570224147) (lf 100617462112403) (lf 122610379350227) (lf 3162411)) (node (lf 6107127819) (lf 102816351084699) (lf 131407143526567) (lf 83572547584016)) (node (lf 127005875298439) (lf 1663051) (lf 132507057873101) (lf 117660629778496))) (node (node (lf 13624254603) (lf 1450033) (lf 48384350765126) (lf 66528238829624)) (node (lf 99516339658901) (lf 4094107701) (lf 8389369947) (lf 3350935)) (node (lf 981886983751221386) (lf 35738221912093) (lf 13282196222757367775272) (lf 100065759117336)) (node (lf 15637815465) (lf 761933) (lf 16040943791) (lf 119861129461846))) (node (node (lf 112711552868493) (lf 106114751783081) (lf 999917878962077846) (lf 16980541676)) (node (lf 47832446984199) (lf 100617327796375) (lf 1135028616763703500) (lf 3342667)) (node (lf 106113677893785) (lf 12953452704) (lf 59930565173323) (lf 117658213859356)) (node (lf 129204361732267) (lf 925713) (lf 132506990739632) (lf 136354877866086))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 63228026200147) (lf 63779392733266)) (node (lf 1140973579) (lf 132503030849681) (lf 5973401673) (lf 1958111)) (node (lf 118207768879239) (lf 12282282134) (lf 14967070935) (lf 3162451)) (node (lf 105563922071696) (lf 1745097) (lf 59380809351210) (lf 133051376877596))) (node (node (lf 13355835527) (lf 11611234445) (lf 133605361344659) (lf 68727329415253)) (node (lf 97317584773257) (lf 63225610018867) (lf 136903761928345) (lf 3277083)) (node (lf 972865490711134344) (lf 94300641436780481642561560) (lf 56631493189671) (lf 3244397)) (node (lf 56628540137479) (lf 5973286983) (lf 62129722712141) (lf 105565599039546))) (node (node (lf 900812294115631238) (lf 97318524510375) (lf 14832836821) (lf 1135043461982863540)) (node (lf 10403094675) (lf 102816619585683) (lf 122610245066955) (lf 3277107)) (node (lf 102814874558611) (lf 102816283967642) (lf 1044962122311188646) (lf 105562780467216)) (node (lf 1384489) (lf 129207314784459) (lf 139104396091597) (lf 133053792796736))) (node (node (lf 13624369291) (lf 35737416622097) (lf 119311441748119) (lf 16712106200)) (node (lf 1677910035) (lf 16443154611) (lf 8389369933) (lf 3293509)) (node (lf 121506840682645) (lf 95509714830349899516968988) (lf 136904835915977) (lf 119856968712216)) (node (lf 58827026571307) (lf 15906480331) (lf 62129722695729) (lf 136353804124246)))) (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 1053944579064430763) (lf 63227757748243) (lf 134706483716307)) (node (lf 3154239495) (lf 106114751733905) (lf 8120901717) (lf 3195139)) (node (lf 819738705199775878) (lf 35737953558569) (lf 1859683) (lf 3342681)) (node (lf 160532187676712) (lf 56630687899719) (lf 130307900334283) (lf 1425454))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 1089990970954113170) (lf 13724918087124272185396)) (node (lf 792721505079378060) (lf 63225878470707) (lf 51133398278171) (lf 3227941)) (node (lf 1946378251) (lf 33539064422427) (lf 56631426072614) (lf 3178869)) (node (lf 96218610196615) (lf 7047159881) (lf 68727060930637) (lf 126456320278586))) (node (node (lf 2885804043) (lf 131403519221927) (lf 14832803989) (lf 2039929)) (node (lf 12013723795) (lf 837769598330101906) (lf 999920078253867162) (lf 3211577)) (node (lf 120409073885339) (lf 35738222026781) (lf 66528037642343) (lf 126453501706256)) (node (lf 3825606697) (lf 119860459298954) (lf 1080994218401956012) (lf 1785946))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 122609976631495) (lf 68726792364093)) (node (lf 47832447000599) (lf 31339772796951) (lf 139103053766869) (lf 3293511)) (node (lf 990878240020267148) (lf 4362567736) (lf 132506789159081) (lf 133051108442136)) (node (lf 58827026554891) (lf 15906480269) (lf 132507192107241) (lf 131956025983066)))) (node (node (node (lf 4764917767) (lf 3288703019) (lf 12470512453668838203410) (lf 134156727894226)) (node (lf 79174434898054) (lf 7084346957107568115856) (lf 8120901657) (lf 3293443)) (node (lf 119307280507029) (lf 66524279136281) (lf 194621209395299) (lf 3162467)) (node (lf 12081004712) (lf 1468229558448218118) (lf 131407411765419) (lf 1490998))) (node (node (lf 110511187370119) (lf 26941189349391) (lf 7852433491) (lf 136905641320661)) (node (lf 1543675923) (lf 11289920813158069854226) (lf 50583642456090) (lf 3162407)) (node (lf 3959644179) (lf 32989308665882) (lf 131407277777063) (lf 3252619)) (node (lf 100617059360903) (lf 14564270217) (lf 13429788191944845393964) (lf 136351925076026))) (node (node (lf 5033517067) (lf 1071953480082866318) (lf 48934106587207) (lf 66527500640313)) (node (lf 14161436819) (lf 3825639475) (lf 1810525) (lf 3277117)) (node (lf 981870491076804746) (lf 68723570860077) (lf 66528037642313) (lf 136349106503696)) (node (lf 11342766217) (lf 630859) (lf 16175194343) (lf 1982578))) (node (node (lf 112711552835723) (lf 106114751783085) (lf 999917878962176198) (lf 68726725247036)) (node (lf 3691175943) (lf 30790016974870) (lf 139103053766813) (lf 3244363)) (node (lf 213006) (lf 1581232) (lf 1117020816129196200) (lf 102265050841116)) (node (lf 10994736881380184383498) (lf 925769) (lf 1085498367919587504) (lf 128658296356966)))) (node (node (node (lf 11208302727) (lf 3288702989) (lf 133605361361107) (lf 2007157)) (node (lf 1187857) (lf 8855301943827497287824) (lf 136903762043081) (lf 3244303)) (node (lf 720660063086346376) (lf 66524816023593) (lf 16242262243) (lf 3211625)) (node (lf 56628540153895) (lf 117661167575174) (lf 1062978719843958954) (lf 128655075131446))) (node (node (lf 110512261177481) (lf 26391433527334) (lf 14564368595) (lf 139104933028053)) (node (lf 3422773267) (lf 133602945179827) (lf 122610379350219) (lf 3244331)) (node (lf 6107389979) (lf 102816283967642) (lf 127008828350631) (lf 85771570872336)) (node (lf 819750800968704134) (lf 58829979623499) (lf 132507057873069) (lf 119859653066816))) (node (node (lf 10403045515) (lf 35737416622125) (lf 48384350765078) (lf 66527433523256)) (node (lf 117108525703317) (lf 3825639445) (lf 6241869853) (lf 3178821)) (node (lf 1286173) (lf 68723839311917) (lf 13282196226605859799080) (lf 102264782405656)) (node (lf 15637749897) (lf 893005) (lf 16040911023) (lf 126458199326806))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 999917328870719638) (lf 16980541660)) (node (lf 84023517546404981246148614) (lf 100617260679318) (lf 995415378645057692) (lf 3178833)) (node (lf 106113677893777) (lf 696393) (lf 59930565173291) (lf 119857237147676)) (node (lf 102815948431499) (lf 1513271052548505616) (lf 1990771) (lf 138553901154406))))) (node (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 63227623530515) (lf 63779392733234)) (node (lf 1140973575) (lf 106114751766673) (lf 8120901719) (lf 1949918)) (node (lf 118209782161559) (lf 100617260679318) (lf 14967062742) (lf 3277139)) (node (lf 105563922038928) (lf 1745101) (lf 59380809154602) (lf 136349911810076))) (node (node (lf 11208417415) (lf 15906218155) (lf 981902380739747986) (lf 68727329415221)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 977398781112287384) (lf 3326235)) (node (lf 972865490711117960) (lf 1531963) (lf 57181517660230) (lf 3309933)) (node (lf 10847144907794660253702) (lf 7047028807) (lf 62129722712109) (lf 1523770))) (node (node (lf 900812294652502150) (lf 97318524510351) (lf 16443449557) (lf 1117027414004367540)) (node (lf 12013707411) (lf 133603213631667) (lf 122610245066907) (lf 3309875)) (node (lf 120407060603027) (lf 102816283967642) (lf 1071984270166769830) (lf 1179664)) (node (lf 3288670247) (lf 120410282221707) (lf 139104396091565) (lf 136352327729216))) (node (node (lf 13624500363) (lf 62126769446959) (lf 122610110881991) (lf 16712007896)) (node (lf 1677910023) (lf 16443154581) (lf 6241755165) (lf 3342661)) (node (lf 8117288054694580748428) (lf 1581121) (lf 136904835915945) (lf 126454038577176)) (node (lf 58827831877675) (lf 13758980237) (lf 7584194609) (lf 138552827412566)))) (node (node (node (node (lf 2617368583) (lf 138554706460786) (lf 2617368583) (lf 2617368583)) (lf 1053937981860438154) (lf 63228026183699) (lf 134706483716275)) (node (lf 9961448974183116652550) (lf 132504104607913) (lf 5973385241) (lf 3227907)) (node (lf 963853893275631750) (lf 35737953558553) (lf 63229100089443) (lf 3244381)) (node (lf 1417385) (lf 56629748359175) (lf 130307900334251) (lf 131953073193006))) (node (node (lf 84122371432583) (lf 1062946280693907596) (lf 1744981) (lf 13724936101522781667380)) (node (lf 792721505079378056) (lf 63225610002451) (lf 51133398212635) (lf 3260709)) (node (lf 3959660571) (lf 32439015923739) (lf 131407277777123) (lf 3277173)) (node (lf 127005338443943) (lf 14564270279) (lf 68727060930605) (lf 128655343566906))) (node (node (lf 5033287691) (lf 131403384971431) (lf 16443416725) (lf 66528306077785)) (node (lf 14161207443) (lf 1089971177462849682) (lf 999920078253801626) (lf 3277113)) (node (lf 120409073868947) (lf 68723839311931) (lf 62129454243881) (lf 128652524994576)) (node (lf 7046832169) (lf 128656552321162) (lf 1135037413930401964) (lf 1884262))) (node (node (lf 112709673787531) (lf 35737416572945) (lf 122609976631447) (lf 68727262249052)) (node (lf 3691175955) (lf 31339772698647) (lf 121510733455517) (lf 3342663)) (node (lf 990879889489035404) (lf 4362567728) (lf 136904835670185) (lf 136349643374616)) (node (lf 58827831861259) (lf 1062970472097464460) (lf 132507192107185) (lf 133055537627226)))) (node (node (node (lf 4765048839) (lf 4094009387) (lf 120410953392339) (lf 134156727894194)) (node (lf 95667176464522) (lf 8855301943827497320616) (lf 103972048106303450790821912) (lf 3326211)) (node (lf 119307817394327) (lf 35737953542169) (lf 133606435250403) (lf 3309923)) (node (lf 1368103) (lf 127008023060679) (lf 1071986469458690250) (lf 117659958689846))) (node (node (lf 110512261111943) (lf 26941189316623) (lf 7852466261) (lf 136905641320629)) (node (lf 1812127763) (lf 11289920815357093109778) (lf 50583642390554) (lf 3211559)) (node (lf 6107127827) (lf 32989308600346) (lf 128108608413863) (lf 3187075)) (node (lf 127005875364007) (lf 15638012041) (lf 13429788193594314162220) (lf 138550948364346))) (node (node (lf 10403029131) (lf 1071953480082833550) (lf 48934106587159) (lf 66528238960728)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 6241869909) (lf 3309885)) (node (lf 981886983818403986) (lf 68723570860061) (lf 66528037642281) (lf 138548129792016)) (node (lf 15637749927) (lf 6241755211) (lf 16175194287) (lf 2031736))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 999917878962176150) (lf 139104664527069)) (node (lf 5838659591) (lf 30790016876566) (lf 139103053717661) (lf 3260747)) (node (lf 180238) (lf 1581216) (lf 1117024664621220008) (lf 105563585773596)) (node (lf 102816082665643) (lf 598033) (lf 132507124990128) (lf 131956831289446)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 133605361377491) (lf 68727597867123)) (node (lf 3288473615) (lf 8855301943827363070096) (lf 119311441666201) (lf 3162391)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 1892455) (lf 3309929)) (node (lf 30239724199943) (lf 126457260597382) (lf 1071985919098699946) (lf 131953610063926))) (node (node (lf 110512261243017) (lf 26391433527310) (lf 14832804051) (lf 139104933028021)) (node (lf 5570256915) (lf 102816485367955) (lf 122610379350171) (lf 3309867)) (node (lf 50031738707987) (lf 12550815914) (lf 131407143297191) (lf 95667175669776)) (node (lf 1035927981531660455) (lf 58829979607051) (lf 139104127639757) (lf 126456722931776))) (node (node (lf 11476787339) (lf 62125695688749) (lf 48384350666774) (lf 136905641238745)) (node (lf 954862087250813074) (lf 7852204085) (lf 68725718605853) (lf 3195205)) (node (lf 414364153013288980) (lf 68723839311901) (lf 136905372803303) (lf 105563317338136)) (node (lf 1044931881915957384) (lf 630797) (lf 1080995317913796782) (lf 128657222615126))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 1777753) (lf 16980476124)) (node (lf 100615582834835) (lf 12282380454) (lf 1135028616763703452) (lf 3211601)) (node (lf 106113677861009) (lf 696397) (lf 59930564976683) (lf 126454307012636)) (node (lf 129205167038635) (lf 1728595) (lf 64329148555347) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a409c41f08e9 0x1d123c5c26904e6 0x1cfe3c5873f04ce 0x15343a2c4950ecd) (w 0x202424a876a8f17 0x205e09e8172902b 0x1fea40cc7f10f6a 0x4a41a047458e8a)) (q (w 0x207628b85409037 0x195a40fc49f0711 0x4f43d648218a9a 0xfec3a648238fd2) (w 0x1c4c35848258fee 0xe04413c18d0dca 0x20ae0eb85769053 0x16d435687350e49))) (q (q (w 0x20b610282588b6b 0xd0a417c1a10479 0x20ce094883183c2 0x20de0ba8835847e) (w 0x20e640483fb0ea9 0x40c41dc1b50609 0x20fe1fd87ec907b 0xcfa420c1290685)) (q (w 0x99c1b84843858e 0x211e1a68782908b 0x5d2424c10508f5 0x7ac11f484b827a) (w 0x213e1658008909b 0x1aa4361c7370d85 0xbca428c18d056a 0xd3c1b548538622)))) (q (q (q (w 0x18ac1a9867086d7 0x98c2ab85ea90ab 0x216600e804690af 0x216e343853f08f5) (w 0x19ea42ec0e902ed 0xd3c1b6485f844e 0x218e2dc85f290c3 0x1862432c4a10ccd)) (q (w 0x16e42cb48678c66 0x21ae2b4866090d3 0x21b60a3814b0011 0x524004486f8f56) (w 0x21be4378871828a 0x94a40fc49b103d 0x1c0ab4873836e 0xa8419a415782b2))) (q (q (w 0x21d6065811082b3 0xc1a43bc1f904a9 0x13c41c44879836e 0x1e5c24387a090f7) (w 0x21fe250866490fb 0x1aaa440c1d70329 0x1b360c686cd0e72 0x1b12441c2750329)) (q (w 0x1a4e35782b70d26 0x1aca442c6dd0701 0x209a34cc18d0d32 0x96216ec38105ba) (w 0x18cc33246b380ba 0x220e13d8882904f 0x221e1ba8223067d 0x199433386371101))))) (q (q (q (q (w 0xd04031833e9103 0x222e10180089113 0x94a446c42108ed 0x8142cd488f840a) (w 0x224e14183749123 0x185a2dac5b50319 0x18cc33048958c66 0x22662e285f6912f)) (q (w 0x96244dc88306f1 0x10243f4489d836e 0xd343c4489f8ff2 0xd7c1b748a1869e) (w 0x229610182589147 0xc8a453c54d0a55 0x1acc1a148a98d9a 0x382359c6850406))) (q (q (w 0x106c23b48ab85c6 0x75c2fc441b8936 0x1eb4097877e915b 0x22c615c833e915f) (w 0x22ce07f82c50601 0x147245ac3b30bf1 0x17e245bc0650b36 0x7ac19b48b98a96)) (q (w 0xdc245ec3571177 0x5340c048bf84ca 0x16402f80a69183 0x23162d085f49187) (w 0x1fa2463c3fb0e95 0x1f82464c7990342 0x1cdc34448cb87f6 0x63400086a9119b)))) (q (q (q (w 0x23460f281ed119f 0x90a469c4950cb5 0xc443e048d583d6 0xa8417e48d79006) (w 0x1a2c344800091b3 0x1a2e14185f88d13 0x84246dc61f0c11 0xc443b748dd8446)) (q (w 0xa3c1ba48df861e 0x238e30f867291c3 0x14b2472c31511a5 0x1942cf48e78342) (w 0x1842cf48e980c6 0xfec3a348eb80be 0x23be188837091db 0x1972478c3fb0fa5))) (q (q (w 0x16e42cc48f38a9a 0x23de30e867891eb 0x19f247cc1e104b1 0x16e433c48fb8c3a) (w 0x23fe1fd876a91fb 0x21ea3a4c8cb0e91 0x21ee26584ed89da 0x134a465c8ed0fa5)) (q (w 0x19f2480c14f0842 0x168447b490385ca 0x135447d48f78c0a 0x241e1568334920b) (w 0x1622484c4410851 0x168433f490b8a1e 0x243e2b085f2921b 0x19fa488c1a105e5)))))) (q (q (q (q (q (w 0x1cdc38249138896 0x1bc248ac6dd0e0b 0x187c3ec46f18e6e 0x1e3c1328750922f) (w 0x246611882670f1f 0x19d23c7c73f0f1d 0xc543e3491b8b46 0x247e20f84d2923b)) (q (w 0x11f2490c3570eed 0xe22491c0270056 0x76c2ba4925888a 0xe222bac5f30bee) (w 0xa6a493c447076a 0x1f0214dc29d031e 0x160a14ec7bf0a1e 0x1874330492991ee))) (q (q (w 0x76c333492b8a96 0x24be12d837a925b 0xe0400088cd0db9 0x17742ed85188dbb) (w 0xa8c15588ce919b 0x24ce28686169263 0x198a49ac2c7060d 0xd1a49bc5290a96)) (q (w 0x111c33c4939858e 0x1d1c132878c9277 0xf601e8388927b 0x140249fc3af0739) (w 0x11da27fc4ff070e 0x207c4244501883e 0x250622586149093 0x19824a1c41d099a)))) (q (q (q (w 0x11da4a2c56f093a 0x6324a3c47d075e 0xfac05546938d26 0x42408580089293) (w 0x253609481729297 0x253e26983e30999 0x186a4a8c0eb02e5 0xaec1804953858e)) (q (w 0x255e30f865a92ab 0xf3a4acc4db0965 0x256e26684cb00ca 0x257617286110c8d) (w 0x182a4afc3e90b9d 0x195a4b0c589065e 0x17e24b1c54b0c3a 0x5ec1bb49658abe))) (q (q (w 0x102c20086dc92cf 0x197412d88b88803 0x257a205c31f06e2 0x257e2fc85f30456) (w 0x25a600481f90329 0x5ca4b5c2e5067d 0x64023496d825e 0x12da4b7c0b1015a)) (q (w 0x1b6c37d497189b6 0x25ce00083c30d2e 0x185a4bac5bf0b2d 0x13742854977858e) (w 0x25ee035806892f3 0x150a49cc2091271 0x141a4bec1b30ac6 0x1354285497f89a2))))) (q (q (q (q (w 0x260e0e981c09303 0x142a4c2c08302ed 0xe7c23c498789d2 0x262e0d883049313) (w 0xe024c6c4db0a15 0x3e422f46e78dce 0x2646104884e931f 0x264e16680070415)) (q (w 0x265623a802908ed 0x265e4ca839f08e9 0xc044ccc0270381 0x4f419c499b85fe) (w 0xc040c88998933b 0x3e40b9499985fe 0x26862a68526933f 0x1a1a4d1c0cf0601))) (q (q (w 0x159c33349a58bb2 0x18dc15e8616934f 0x1b8637083809353 0xe724d5c0f905e9) (w 0x26b62a085430056 0x20ae2a0882b0a91 0x19e24d7c55f0cc1 0xe2c23c49b18c66)) (q (w 0x26d623488809367 0x15ca4dbc02f0151 0x187433949b983ae 0x18dc15e86189377) (w 0x26fe09e84b6937b 0x132a372c6e50701 0xb9432549c1878a 0xc124e1c6150c36)))) (q (q (q (w 0xf1443d49c59246 0x14b40e5855c938f 0x174c34341cb8a4e 0x272e2b581949393) (w 0x134a48ac9150701 0x11fc28549cd82a2 0x27462e98574939f 0xf32228c0dd08a1)) (q (w 0x274e2cc859700ce 0xdc24eac55f0be5 0x9c17f49d7861e 0x75442c49d98602) (w 0x22ae06388aa90b3 0x1e3a48fc505123d 0x40420d478f86ce 0x262e081898a8837))) (q (q (w 0x234ac6950001 0x1a3400046978d2e 0x1a3e34780008d1b 0x632000c6910001) (w 0x1aac0c646918d52 0x1aae356818c8d53 0x632356c6af0319 0x1b7c1c0418d8d62)) (q (w 0xe0637183808d5f 0x1ba2358c7370e29 0x1cdc34d46df8e6e 0x1a7e39b869e8d37) (w 0x1aea35ac7370d69 0x1ce437946bb8e6e 0x1a3639c868c8dc7 0x1aba354c7390d51))))))) (q (q (q (q (q (q (w 0x1cd434746af8e72 0x1aae39a86aa8d1f 0x1bda370c7350dc1 0x1cac38046e98e56) (w 0x639580008de7 0xe02356c72b0d59 0x1c4c37643818e56 0x1bde38986f88ddb)) (q (w 0x1a5237cc7130e11 0x1c4c37246958e26 0x1a9e36d86a68dcb 0x1b22360c6db0d81) (w 0x1b6c36c46c98db6 0x1a5e36d86968db3 0x22da36dc44112b9 0x120c372470180c6))) (q (q (w 0xda432c44838916 0x1c262f586710917 0xdb2389c01d0381 0xfa42fb4715869a) (w 0x109c06a86168e57 0x1cde1d488288e6b 0x1ce62a885531051 0xd0245bc063041d)) (q (w 0x1a54363495d81a6 0x2776147819493b7 0xd344efc12f0669 0x277614489dc93c3) (w 0x2502241c4830319 0x110430d4941887e 0x175434349e38c2e 0x11d429c868693cb)))) (q (q (q (w 0x17e411585ce93cf 0x3c434b45cf8be6 0x27ae0bb89e981ee 0x26ba4f6c35d0d31) (w 0x33c21349ef8c6a 0x27ce34b871893e3 0x24ca4fac3ff0c31 0x157c4af49338542)) (q (w 0x27de150830092bf 0x17e44fcc25b06dd 0xf9433f49fb8abe 0x4a41ff84cc93fb) (w 0x3ac4a8845d13ff 0x2806163834092a3 0x19ba501c39b08f9 0x281625986050af6))) (q (q (w 0x1742503c6010ce5 0x22504c59f044e 0x18743024a0b8046 0x283e372871e941b) (w 0x28462d986e50e4d 0x284e2d785ad1051 0x5da50ac2a10c0d 0x1bbc1ca4a1781d6)) (q (w 0x18f433e4a198d2e 0x2876094899e9437 0x199250fc3ff08ed 0x3544d14a218c3a) (w 0x288e15083409347 0x165a512c02508f9 0x24542094a2787c6 0x28a634b86ee922b))))) (q (q (q (q (w 0x28ae27b84f90711 0x114631c841908a1 0x24ea516c6990e51 0x33c215493b888a) (w 0x16ca517c47b08ea 0x28c633786730442 0x15022d9c7250b65 0x28ce1cb85d50ac2)) (q (w 0x150251ac29306f1 0xec42f94a37872e 0x20762ec881c9473 0x176451dc5170b2d) (w 0x197416f862e947b 0x18e420c8614947f 0x28fe51f86568c73 0x185a520c10708f5))) (q (q (w 0x6cc1824a438c76 0x117c05d8414948b 0xf941e74a4788b6 0x292e0be83789493) (w 0x1c3e370870f09d5 0x29362dd83c50b2d 0x280a431c5d310c5 0xe2c23d4a038216)) (q (w 0xf841eb8582949f 0x294634c872087af 0x28c2529c5050d0d 0x1342393c6e50e4e) (w 0x48a518c1510796 0xec42a14a559156 0x26643254a578a92 0x29660a683409333)))) (q (q (q (w 0x145c51d83e313a5 0x29761cd847a94b7 0x218a52fc3990711 0x5241a14a618766) (w 0x35a532c20914c7 0x34c21440d781b2 0xd3c1b74a67899e 0x29ae329867294d3)) (q (w 0xd0a4aec0d512b9 0xe5c5174a6d83fe 0x15842e74a6f870a 0x287a2b0c3830baa) (w 0xffc30445cf81c6 0x19fa539c2a114e3 0xf3c2674a758b8a 0x10a400380d314ef))) (q (q (w 0xb1c17f4a7992b6 0x49c06180e094f7 0x23ec32d40c3824a 0x13cc277838894fb) (w 0x1aac35e81f294ff 0x2a0e1cc847a9503 0x6f2542c2b10c11 0x171433c4a878056)) (q (w 0xffc1dd89289513 0x1502494c4cd099e 0x257a543c543150e 0x127423d495f8baa) (w 0x11fc3324a8b872e 0x1182547c50b151b 0xe22548c40d01e2 0x12641c44a938ad2)))))) (q (q (q (q (q (w 0x159451b4a95893a 0x2a5e0858a5c946f 0x26b62a083af1359 0x2a6625284a30711) (w 0x199a54dc2e50c91 0x15a43334a9d8abe 0x2a863248664953f 0xe22533ca670995)) (q (w 0x14dc1824aa38b7e 0x51c2664aa588f6 0x2aa631f8662954f 0x25d2555c6950d71) (w 0x170433f4975878a 0x2abe31f867c955b 0x19fa558c0810155 0x3441674ab38b7e))) (q (q (w 0x2ade19f8ab58686 0x146a55cc0830155 0x1aec0f84abb8bb2 0x143c3024abd8d22) (w 0x2b061ff8478957f 0x199a561c2b90681 0xe40924ac58ad6 0x2b2631f8194958f)) (q (w 0x1502565c029127d 0x18dc3324acd88ce 0x2b460ff833e959f 0x26c2569c4250c35) (w 0xa2c2fd4ad589da 0x2b661a789fa95af 0x132a56dc0e902e5 0x26c256ec3e907ca)))) (q (q (q (w 0x2b7454a4adf89e2 0x1862570c41f0a0a 0x2b7a571c6370582 0xdb256fca9515c2) (w 0x1dc0534ae186b2 0x2b9e319867a95cb 0x26c2574c5c70cf5 0x107427683890b8a)) (q (w 0x1cd639a861495d7 0x432576c2c71335 0x76c2b94aef8006 0x2bce094817495e3) (w 0xf0a57ac63d0cc9 0x18c257bc8850de2 0xb66302860b05b2 0x19ea57cc63d0711))) (q (q (w 0x286c1c44afb8b82 0x5d409689ea9437 0x2bfe172834095fb 0xe52580ca7f099d) (w 0x2c0e22e845b002a 0x1c9e33783dd0e4d 0x13f2375c6af0dd5 0x9c434c4b05870a)) (q (w 0x6742944b0784da 0x3e40bb419d8aa6 0x2c2e16a88509613 0xdda586c38b0a4d) (w 0x1cc43164b0f82fa 0xf8c4924b118dca 0xb8421b8b109627 0x2c5e0a88938962b))))) (q (q (q (q (w 0x2c66211810908ed 0x106458dc6350c29 0x19d458a866e963b 0x298449d8388962b) (w 0x1b14159493b8b72 0x2c86150860a963f 0x5ca591c6e50e61 0x10945534b2581c6)) (q (w 0x2c9e21e842a954f 0x2ca62a083b31055 0x6f2595c61d0c11 0xe1c2e64b2d83a6) (w 0x19742f48370965f 0x2cc6204845c8bd3 0xd02599c40908b5 0xa8417f4b35909e))) (q (q (w 0xacc36486e6966f 0x2ce631f86648d93 0x19f259dc0e905e9 0x18ec33d4b3d8c76) (w 0x2d06115867a967f 0x19225a1c25b06e9 0x2d1e3318b45888e 0x1b9a5a4c3e700fd)) (q (w 0x4cc25a4b4b87e2 0x9c06780088267 0x1a4435d81f4969b 0x2d461018342969f) (w 0x8741ef843905b9 0x8760b0815f039a 0x1e8216ec3fb0f3d 0x8141a34b53863e)))) (q (q (q (w 0x2d5e1ab867496ab 0x284a5acc4950f41 0x21425adc5550aae 0xc7c1b64b5d817a) (w 0x4d409c869696bf 0x2b8618c8ae096c3 0xd641b682df0ce5 0x974130869096c7)) (q (w 0x4dc09d869496cb 0x2da61ee85b696cf 0x2dae1a4831706d9 0x2db612e82610319) (w 0x2cb25b7c14d0685 0x1852125c0230496 0x95a596c447087a 0x8141a14b718126))) (q (q (w 0x2dd628b8b2c96e7 0x9625bbc27904a9 0x150a46ec25711ba 0x10f44f84b79835e) (w 0x2dee160833e93e3 0x167c2cc83e50799 0x2c8e5918a3e96fb 0xde25bfc28d06f5)) (q (w 0xb2c1a04b81850e 0x5ac062816e9707 0x7741db896e970b 0x8ac33f4b878162) (w 0x2e2e0eb81c29713 0x282651d85171411 0x185a51dc3b30711 0x94a5c6c2c10c6e)))))))) (q (q (q (q (q (q (q (w 0x34419f4b8f835e 0xfa42ba4b918686 0x2e5609881749727 0x9025cbc4ed0999) (w 0x16842c24b99832e 0x2e7617282ce9737 0x2d3623a8b4d08f5 0x11ea5cfc2790bed)) (q (w 0x3340044ba1964e 0x185417282cc9747 0x16ac3384ba58c36 0x11dc1d7839e974f) (w 0x2eae2108ba988fa 0x186a5d6c41f0c35 0x2ebe20f861505ca 0x186a5d8c217119d))) (q (q (w 0x2ece20f8baf059a 0xc12345c55f0d15 0x75c0de4bb5836e 0x17420dec5410a92) (w 0xe5c1c44bb787d2 0x64416883009773 0x233a5ddc3050382 0x13f25dec1a30336)) (q (w 0x19f433d8bbf87d2 0x2f0e35d86909783 0xbca375c6eb0725 0x99c4eb4bc5855a) (w 0x2f261448374978f 0x2f2e1d983b108f5 0x16725e6ca210ce5 0x2f3e1e284cf07d2)))) (q (q (q (w 0x2f4601180250a91 0x133a5e9c61f0cb1 0x2f564e68429087e 0x233a486c90d0b0d) (w 0x17325ebc1e303d2 0x2f661ba867b0456 0x8f41998197166d 0x2f6e2af8542966f)) (q (w 0x2f7615183530665 0x19fa5efc309119d 0x65c46c4be18b96 0x2f8e29b81c091b3) (w 0x17ca5f2c50f0c0d 0x28ec3314be78ad2 0x28ec2df867a9477 0x18cc3328b2d0c66))) (q (q (w 0x16641f2859e97d3 0x1a1c231873497d7 0x2cb430a8595078a 0x1ee4133823e97db) (w 0x2fc60d0824297df 0x2fbc5f9c79f0fee 0x1d1a5fac0ab0106 0x1f4c5f78bf78112)) (q (w 0xfb43c68bf517f3 0x77459683890b2e 0x2fd61d9857303b6 0x1e439a84a10305) (w 0x252405580af099e 0x2fee0418bf7165a 0x1f645fec9870ef1 0x1f32600c47f17ff))))) (q (q (q (q (w 0x30163ec8c03931a 0x7740ed8bfb17dd 0x2cb41d983890ae6 0x1e345fd8bf30f1a) (w 0x76c0ee8b2d0712 0x2fd434283b30ae6 0x81419d837517da 0x76c596838903c2)) (q (w 0xecc2b98191059a 0x2fb630b861501aa 0x30125f7c1a10481 0x1a1423f8be9179e) (w 0x2cb41d9838917d6 0x2fa423f8c04979f 0x684133824097e7 0x2fd63ca87cf0f72))) (q (q (w 0x2fd440589870f05 0x2fee0c280ab0106 0x1e32603c0f908b9 0x5342ce83ed17f6) (w 0x11fc5f48bf3078a 0x185406a8191059a 0x2fce5f585db0c2e 0x2c45fb8bf50fa5)) (q (w 0xf142ce83ed0f1a 0x2fcc5f585db0e6a 0x76c5f68bcf06ea 0x2cb41c4857303ba) (w 0x107c6024bcf8766 0x185423f8be9179e 0x2fb626d84b4979f 0x198a5f9c9110f19)))) (q (q (q (w 0x4bc3bc4bcf979e 0x4bc3c14bf58f4e 0x5b45ff4bfb8f62 0x170c2b3819505c6) (w 0x28f450489ad07da 0x1cd426284c70976 0x2fa44d285d908c6 0x2cb423f86170c2a)) (q (w 0x293451d4a09979e 0x27242e984630e6a 0x282630a8b2d1412 0x28ee2e985bd0b31) (w 0x17ac51ec2670f71 0x28265048664979f 0x1afa602c34f0665 0x282a0f8c1f10d2a))) (q (q (w 0x282e12a825300ba 0x7dc604c3431722 0x130421f842a9817 0x19ec2258646981b) (w 0x652608c67f181f 0x40c1834c1383ee 0x175c5cf4c15836a 0x30662eb8252982f)) (q (w 0xe7260dc5d70bf1 0x303c5564c1d94ae 0x10fc2134c0f8b82 0x244e4898646983f) (w 0x83c1f485d70b99 0x308642f867d0cf6 0x308e12c81fb11b9 0x1662612c5c7182d)))))) (q (q (q (q (q (w 0x309e2ed81fb0b82 0x1912614c1f70685 0xfec39e46459226 0x13743c4473d8f06) (w 0x233430b491389b6 0x1e1c24a8758919b 0x1fc424a87649857 0x1a6438c8512985b)) (q (w 0x30c62118ba8985f 0xf3e269894f079d 0x2df2619c1b5060d 0x17642a34c358bb6) (w 0x1df427487f2986f 0x245c3ea4c399226 0x188c39c87fc9877 0x187c4004c3d8c3e))) (q (q (w 0x1d5c30f8752987f 0x174c2ea85189883 0x3116287879a9887 0x30d2623c3e90b99) (w 0x176c4164c35840a 0x3126102859e905b 0x18624fac61d13e9 0x19f2625cb8301a6)) (q (w 0x2dc2623c67b188e 0x2440044c4d835a 0x942628c093189f 0x9c12b4c538126) (w 0x315e3428c558042 0x316618282ff1746 0x28ea62dc5db16ed 0xecc4dc4c5d83f6)))) (q (q (q (w 0x199a62fc6630cca 0x192422383851372 0xf6c39b4c6198be 0x19bc10d81cd05b6) (w 0x133a39bc5eb0ce2 0xd02631c3cb0296 0x3196172896b00c6 0x1a14113822b04a5)) (q (w 0x95c02f821098cf 0x31ae2a685ea98d3 0x183c28d4c6d84ce 0x31c62dc867e98df) (w 0x54a487c5d5121d 0x18fc33d4c7380ca 0x31de2b585f898eb 0x19ea63cc4690609))) (q (q (w 0x312c0aa4c7b8b72 0x312e19f834100c6 0x161263ec14d0999 0xebc40e4c7f83d6) (w 0x1594333481d8766 0x320e26a867e9903 0x14b2642ca2b0d05 0x12243b74c878a1e)) (q (w 0x12543b14c89890e 0x323613d837a9917 0xb9430880d505a1 0x322464587e4991f) (w 0x322e24487ca9913 0xb9417f4c918ec2 0x22762ee889c9927 0x265a64ac24d0d0d))))) (q (q (q (q (w 0xdd264bc4750762 0x17c1294c9984ea 0xbfc06682d09937 0x325417f4c9d860a) (w 0x1a0e2e68682993f 0x492650c5db0d0d 0x95a651c033020a 0xfb403f4c9b9936)) (q (w 0x5a40b7867f00ae 0x76c0eb8256994b 0x11d41d88666994f 0x32ae2ee86869953) (w 0xe22656c05b0101 0xa340ca46418c82 0x36c0934caf850e 0x1b9c04586969963))) (q (q (w 0x190e32183889967 0x27c2658ca991961 0x34c60649f188ca 0x2d2602d8b48981b) (w 0x2932409c5051025 0x176c4484a4d8ba6 0x27562ea89d49123 0x2e3a65ac17f16fd)) (q (w 0x7ec62d4b8f8bba 0x30ce0858c3298b7 0x303a228c49b08a1 0x1274654449b8326) (w 0x32a60eb8304981f 0x30f265bc5d70d0d 0x17544fd4c3d8c42 0x25c001809893f7)))) (q (q (q (w 0x26627b8450812f 0x296a228c4f11565 0xd341b74a5b8bb2 0x32ee11385cc9973) (w 0x32f6347869d011d 0x32fe4f1864b0c2d 0x54a512c0211449 0x13320a9c003000a)) (q (w 0x8844144cc189aa 0x331665381949987 0x842663c50f0a51 0x33261298c9b044e) (w 0x17da665c39f08f5 0x841824cc99992 0x333e0db8c5e999b 0x25a2668c1f90011))) (q (q (w 0xc124b4c2bd0592 0x295c2bb4cd3999e 0x8940564cd58a86 0x15344084cd784aa) (w 0x19c1054cd98ffa 0x156a66dc5990b2e 0xe342004a5194a2 0xc0266fc39119bb)) (q (w 0x1742670c66305ca 0x2032671c59917d6 0x200a406c7f90a9a 0x1522672c7f50a9a) (w 0x187c3f34c1d983a 0x171c2fb4ce78fc6 0x33ae065815499d3 0x202676c3b7008d))))))) (q (q (q (q (q (q (w 0x5141a04cef87da 0x33ce1138c1699e3 0xd0267ac0cb0681 0x64c45888b7916e) (w 0x33e6083830099ef 0x19fa67dc5d30bed 0x6cc28c4cfd8b8e 0x33fe1638a7b197e)) (q (w 0x2ba2680c56d0bf1 0xcfa322c5c70c8a 0x74c53d4d03844e 0xae40ca4d0595da) (w 0x342622086489a0f 0x342e405861f100d 0x137e3c384df0fe1 0xdd236ac6ad0da9))) (q (q (w 0x1940aa4d0d84f6 0x1962687cb910686 0x176c6044d118a9a 0x34c30d4d13840a) (w 0x345e20f86149a2b 0x1a5a68cc41f1329 0x1a5a096c12d0256 0x53426740e781ce)) (q (w 0x34761e589cc9a37 0x347e2eb828504a9 0x1672690c2b90679 0x341a55dc59b1576) (w 0xc12691c287051a 0x9c1804d258052 0xc02693c2c714f6 0x9c0d88d299a0e)))) (q (q (q (w 0x34b658386e69a57 0x2492697c17d0531 0x249623b847d075e 0x311c6088b2f0c8d) (w 0x18f42228664965f 0x33360118ccc9a63 0x34ce16382b90c91 0x348269ac1b504b1)) (q (w 0x176c4754d218292 0x8ac6084d37905a 0x8ac2cc4d39965e 0xeec2694d3b99c6) (w 0x34fe08483009a7b 0x33026a0c1b705fd 0x6cc6834cc187fe 0x19ca6a1c301060a))) (q (q (w 0x199a4fac4b513ea 0x35162b58b47968e 0x17e26a3c10b0609 0x352e1478d498ac6) (w 0xbda6a6c14f1415 0xbd2076c31501da 0x11044ca4d4f855a 0x247a6a8cb450c92)) (q (w 0xc126a9c06300ce 0x7dc5c84d558356 0x356628287cc9aaf 0x356e3e781a10f29) (w 0x226631e88990711 0x17c633d85f10cc5 0x212c6aec12f0ef9 0x17c41ba4d5f82ea))))) (q (q (q (q (w 0xdd414488e11592 0x2b2631986628be3 0x3572507ca0f0ab9 0x17545434d5d827a) (w 0x23d62e988f49ac3 0x1d8a6b0c55f1ac1 0x142a3b1c0f901d2 0x35963b68d63892a)) (q (w 0x5bc0b4805700fd 0x35a609887749acf 0x1d8c3ad80eb0f2d 0x68407487668ec7) (w 0x35ae0448bee8f2f 0x161a3a1c7430f5a 0x1fea6b6c5a10776 0x150a6b7c7a10342))) (q (q (w 0x24942664d718baa 0x35ce282841f129e 0x35d61d883b31025 0x25044098531192d) (w 0x247c6ba83891626 0x107c28284cd129e 0x35e607c82f69aef 0x90411e804d1761)) (q (w 0x35f60e982589af7 0x214c294861d1265 0x99c1b749338cb2 0x3606187836c9aff) (w 0xbe26c1cd2b0609 0x1440f94d858556 0x17420f9c333066a 0xb7c0c64d8787da)))) (q (q (q (w 0x4140044d898392 0x33d40044d8b8202 0xbfc180802718ca 0x22c34a4d8d85ca) (w 0x364604481769b1f 0x1f0a546c61d1519 0x1fd239fc9190e7e 0x904426879d0342)) (q (w 0x364e2d18c7e9233 0x2b405481d9052d 0x365e14083789b2b 0x18626ccc1fd1085) (w 0x6dc6334d9b858e 0x367e26a816a9b3b 0x5d26d0c1ad04ad 0x369609e8da38112))) (q (q (w 0x369e0c683f30dc9 0x27b26d4c4e10dc9 0x124437249ed86b2 0x24c4274dab891a) (w 0x1cca6d6cc9b04ae 0x9f40ca4daf960e 0x13843734db184ee 0x36bc3164db389ca)) (q (w 0xf2c2cf4daf85be 0x36a62728da89b6b 0xc126dbc3dd0cdd 0x32726dcc1bb0206) (w 0x250c1c44dbb8bfa 0x8fc00781a89b7b 0x4c0d341a9847a 0xc4c18586989b7f)))))) (q (q (q (q (q (w 0x370e1e580089b83 0x226e2c203067d 0x1ad40d44dc7828a 0xc7450941a98d22) (w 0x372e10382549b93 0x2c1c5a54dcd91d6 0x374634b8db29b9f 0x142a6e9cdc10dcd)) (q (w 0x1562535c36d14d6 0x4e43444dd58342 0x37662af86629baf 0x5da2d9c6ab0b65) (w 0x4bc3bd46ab81c6 0x377613c81949bb7 0x152c4624ddf84fe 0x16f45cf48c58ce2))) (q (q (w 0x8c5c585f89bc3 0x166a6f1cc1904aa 0x15d26f2c5bb078a 0x278c21345759472) (w 0x74c0e14de78c36 0xde60bd83789bd3 0x2bda6f5c08304ad 0x3d43444af78752)) (q (w 0x37be1d486dc9bdb 0x292a4efc35713bd 0x245425a4df18502 0x320e2d08c829be7) (w 0x17141c48d010329 0x2e2e0118b8a9beb 0x18c26fbc4dd0265 0x1ad43484631886a)))) (q (q (q (w 0x37e654c86668d6b 0x37f62e28dfb8ad6 0x5a2538c61d14e1 0x11240b74dff81b2) (w 0x380e319867c9c03 0x1572702c26714d1 0x381e294852d074e 0xe22704c5bb13a9)) (q (w 0x382e2fb88b507d2 0xbca706c2ef02ed 0xce2707c3130332 0xbe2708c1350556) (w 0x233a709c24302e2 0xd54709819f0332 0x384419c83330272 0x4d46eb4e1197ba))) (q (q (w 0x37b270ac6911baf 0x14547034ded81de 0xcca70bc7190e42 0x16e467d4e1983d6) (w 0x181c318860a9c37 0x387639985110c63 0x387e34886990d62 0x181a5f4c51717d1)) (q (w 0x1c5c0c685110c46 0x388e276867c9c43 0x8f26c7c08d1b1d 0x3541664e2583c6) (w 0x144c6c787169c4f 0x387638c8e1c8e2f 0x8842f583ab0ab5 0x363c0c6455b8436))))) (q (q (q (q (w 0x382e2228e0a9c53 0x38ae61b851d0a89 0x38b626d813d13e9 0x2db2717c5171839) (w 0x5647164e319b52 0xa142fb4e2d827a 0x88c115859a9c67 0x17e42e48a929c6b)) (q (w 0xa2c0ca45c98bee 0x2f45854a938522 0x2a3a585c3370666 0x38c40b49bb9376) (w 0x2c1c15381f29c6f 0x31545d141f38d82 0x6dc5da82ff1936 0x2e7e2e38b9e8d83))) (q (q (w 0x182a62acc9b18b1 0x2da42c24c598a1e 0x3fc0044b698652 0x2b241d98af09c73) (w 0xecc5154af1904e 0x38ee4138ac91c06 0x18fc2b983b30cc9 0x18fc6234aa99552)) (q (w 0x76c4314e3d8326 0x390615e8a429c7f 0x18ba721c1970a55 0x18be32c865d086e) (w 0x1ea2516ca2d0b6d 0x96c70d4ddb9bb6 0x159425286669c8b 0x39263908e069c8f)))) (q (q (q (w 0x31aa725cd8f16d9 0x3272245c54d0916 0x65c64e4e4d8356 0x18f42c58a669c9f) (w 0x394e0308e349ca3 0x39562af82831335 0xada72bc4870fad 0xc446bc42b793b6)) (q (w 0x39663de879913b7 0x136c3e489db0f45 0x136c3f849db9cb2 0xa844294e599022) (w 0x1ee412b81970682 0x48a72dc7d70f2a 0x276c2854e5d803a 0x26343f849db832e))) (q (q (w 0x5344ed8e5f9022 0xbe24edc2571cb6 0x39860cb8e5b8542 0x3984731c94d0681) (w 0x95c4ed887d01f2 0x141a4edc18508a6 0x2c243ca4e6588a6 0x276e4ed80831ccf)) (q (w 0x1e543dc826511dd 0x276e4ed878d0fae 0x96c3ca88ef0f71 0x8ea4edc9db0fae) (w 0xd0c18281e1032e 0x5d40bb812901c6 0x1e34734c2650477 0x39b644583429cd7))))))))) (q (q (q (q (q (q (q (q (w 0x5344598c55036a 0x6d44454e6b9cd6 0x2fdc3c6825704aa 0x22cc7328e6b0106) (w 0x6d462a4e6b8f72 0x298e1018a629cdf 0x9fc1018d210329 0xfec3e9800904f2)) (q (w 0x8ea738c83d1166 0xd0a739c78d04b6 0x2247394e758446 0x276c7358e710f1a) (w 0x202a4edc747030a 0x8940b64e6b87f6 0x395c2854e718686 0x39de243898c9ce7))) (q (q (w 0xc4473cc9870ee5 0x288c17a4e7b890e 0x121c73c80f91cfb 0x39ec4c38773143a) (w 0x204273dc7d9090e 0x261412b4e7f930e 0x398613e83411cc2 0x1f5a740cc290329)) (q (w 0x3a0e4ed81791cf6 0x1f1c3bb8487130d 0x121c73c4e858f92 0x1a3c35181429cf3) (w 0x22c05e898d0d47 0xbd40bb8173033e 0xc4407c89871af2 0x3a12743c4871cf2)))) (q (q (q (w 0x3a0e4ed81791d06 0x9dc744cd07067d 0x24412c82550356 0x20f445980090406) (w 0x3a3634a8b6c9d17 0xd0a5fec48717f9 0x2ff43ec4e8f844e 0x9745b188a897fb)) (q (w 0x44c451836d04c2 0x13a4745878d05d2 0x2ff4408878706be 0x5e47418e8502f2) (w 0x39c40ca48a993b6 0x50c353870a93b7 0x63220ac0bf082a 0x95c3c646a79b52))) (q (q (w 0x20c0cb82371d07 0x2f415b4e8b84b6 0x128c214897e856f 0xafc0b686651692) (w 0x25fe06d82c105ca 0xfb43a585f3107d 0x5b45a4807f09a2 0x199c5a2811b0c22)) (q (w 0x1e341018ca70cc6 0x5e4584808317ee 0x1e325a4c1950686 0x15ac65388250342) (w 0x11fc17c8667134e 0x2d245848083131a 0xa844548179032a 0x22a4229897f01f2))))) (q (q (q (q (w 0x2fdc0bb497f82f2 0x7dc748c78d1693 0x5e41a080f912fe 0x31dc3cf497f8686) (w 0xc8c1b8825b04e6 0x44c0e286ad0d9e 0x99411f4e938c9a 0x25fe4bf87949d2b)) (q (w 0x96c1328a0b0f19 0x36cc6db86e69d2f 0xdc26dbc4850902 0x28743ca4e9984de) (w 0x27b46db497f92fe 0xd8e36a8362943b 0x8ea36ac97f0fb1 0x20f474b878d17ee))) (q (q (w 0x1d1c19d88b30012 0x8ec59283008477 0x8ee0bc81290292 0xc140eb8e711a0d) (w 0x199433181170236 0x276e4c589da92ff 0x241a1805902d9 0x25fc69980dd13b6)) (q (w 0x8ec1a088b30572 0x166a11dc6d51152 0xc245b646d58b86 0x276e01d80aa92ff) (w 0x26ea6dbc35f0ef1 0xe40914e7186be 0x3a6e445878c9d2f 0x1de274ec3090d21)))) (q (q (q (w 0x13a43bc4e719ce2 0x22a411d8e711d3f 0xd7c27489ba8477 0x27ee4fd87d29d43) (w 0x3a8e3e9855f0f9d 0x3a961c4856f0ccd 0x199211dc23b0fb1 0x1441214b2b9656)) (q (w 0x3a7c4dd4ea7832e 0x3aae14585c89d53 0x1ee2756c1ff0da9 0x40c004423b8476) (w 0x3ac607c87949d5f 0x1e34759cbf71ccd 0x3ade68681949d6b 0x142c23f866505ca))) (q (q (w 0x1a2405f845c9d73 0xc9433286cb08fe 0x95c44182d305ca 0x12c0cb81c9001e) (w 0x267c17c82f50106 0xa841b380f91612 0x13a475c4ebb8c9a 0x326475d87730f46)) (q (w 0x5fc0bd81131d6a 0x3ae643e850a9d6b 0x3aee3bc84e90fb1 0x3ad40bd8ebd9ce6) (w 0x1e5440d899e9d6b 0xedc0224eb59d6a 0x2f242b58d069d7f 0xdd2761c6671d83)))))) (q (q (q (q (q (w 0x31940ca4ec59cea 0x19940eb800918cb 0x221c08b81030cce 0x3b0a763c30105fe) (w 0x5fc28588cb08fe 0x3b1c3ec817b1d3e 0x3a7e11d8eb51166 0x3af2761c13102e5)) (q (w 0x8ee11d817b1d3e 0x1e3474ac0891d29 0x3a5274fc1e103ee 0x273c3334e9583c2) (w 0x3b260418ca71d8f 0x2c241ae83591d25 0x159c2a34e939376 0x1e347648e929d97))) (q (q (w 0x3a7c16081951d2a 0x19942258a9a9d27 0x2a6e26a8e93139e 0x1d1a749c08d16cd) (w 0xd0c3dc87d91536 0x2a6e11d818502c6 0x1f5a74ace8b1611 0x1ee44d58e9f8622)) (q (w 0xa8426a84531d72 0xbd254dca9b0476 0x1e8c40880f90622 0x39c43dc4eb98f92) (w 0x8ec54d84d502f2 0x27e462b4e718fb2 0x2d44004802f0246 0x11fc74082e3057e)))) (q (q (q (w 0x1e1c730835f1cfe 0x3a1427f84bf1cf6 0x39c475c8a9b02f2 0x27e607c823b0542) (w 0x27e43c68e870fad 0x2a6c0bc8e85064e 0x27e61508e711d72 0x1e8262bce7b1d09)) (q (w 0x5e47388c5713f2 0x58c1a049f99536 0x315e25f83409537 0x27e4730ca9b09fe) (w 0x112c69949f98476 0x39c426a8a8e9ce3 0x22a411d89f9151f 0x26e2454c23b1cc2))) (q (q (w 0x129476083051a86 0x3af43328663022e 0x13fc25f8ec51ce2 0x22a475a823b02f6) (w 0x5ec27f84bf0682 0x1f3211dc23b1152 0xecc25348a989b6 0x27e63328663088a)) (q (w 0x17e2730c4db0ce5 0x9dc12a4e7b8522 0x2fc3514e7f83ee 0x3a1e18787949d0b) (w 0x95275ac0930011 0x2d4c3ad4eb98122 0x24743af4b5391be 0x7fc51d48df91be))))) (q (q (q (q (w 0x9f40d58256923b 0x3ad664d8eb49d83 0x83c0b685bf00fd 0xb3c113800701b2) (w 0x48a764ce030cfe 0x18f416788ab019a 0x2ce401c8665104e 0x12d2766cb39032a)) (q (w 0xa2c6744ecf88ae 0x3b4e53a83889da3 0x37b44424ed59456 0x10c41ea808b1daf) (w 0xea425a84b7172a 0x4c426e81730a16 0xf540468cb29db3 0x12dc5ca840f0862))) (q (q (w 0x137428583a9096a 0xd6c0c64cb38262 0x21141b7831d0632 0xa440ca4edb84ce) (w 0x3b6c37f83fc9dbb 0x195c1d586e50d5e 0x138c273867d0c3a 0x1e02273c50b09aa)) (q (w 0x5da76dc8011966 0x3b7e34288ef1d16 0x3a563428e9506e1 0x3b3e2858ecf02e5) (w 0x142c0b984ad08b9 0x2abc7648340895b 0x6145b784f5029a 0x12942768e029d93)))) (q (q (q (w 0x89c55a4ee1904e 0x83c5c84ab58326 0x18fc1678ee3800e 0x3b3255acab5188e) (w 0x17142e38ee59532 0x8ec0bc8ee1156a 0x16fc7724ab58d0a 0x141c0bc8ab50b82)) (q (w 0x2ad6342823b08a6 0x13b4111822513b5 0x3b8a4edc67f0686 0x2a6427684d1078a) (w 0x26c4ed8ecd094a 0x14003814f01aa 0x2ad463a8ae7059e 0x114c2838ec902f2))) (q (q (w 0xcfa4edc6850476 0x2ad668188b7916e 0x21d401081db0155 0x2a6401c8e970cce) (w 0x19f40ca863d01c2 0x12fc0a78cef155e 0x114c28383411112 0x5e455a85bf1a06)) (q (w 0x8ec22985071d92 0x19fa43ac9db0d0a 0xa442fa4ab598ae 0x65462bc6850ad6) (w 0x276c43a8ab499df 0x1a1411d84530a0e 0x88c31e85c890eb 0x276e342834315d2))))))) (q (q (q (q (q (q (w 0x33f262bcdfd18ad 0x13b24edc9db097e 0x6545578b39094a 0x83a6fecc5713b6) (w 0x3a3c26880670b22 0x19f41a0867f0db6 0x3b265b784f5029a 0xc44766cedf05ed)) (q (w 0x1e543eb80f91dbf 0x2416482850a9dc7 0x3b8c3dc4ee58cb6 0x292243ac8751dcf) (w 0x13442c8c0670b22 0x19f4701867f1212 0x29265b784f5029a 0x1684333854b0bd5))) (q (q (w 0x240a884d09dd3 0xf9415c81950362 0xc1427684290b96 0x12942518a990602) (w 0x99c7708ee9022e 0x22da251c8b308a6 0x276c2dc8ee19a0e 0x1e3425187d318ae)) (q (w 0x40c0fe8ba28947 0xec2b781231a0e 0x38454c83890cce 0x12fc278844b0686) (w 0x292433f867b156a 0x276e63a84531166 0x276a774c3cb0b35 0x40c6c144a38946)))) (q (q (q (w 0x61425187b893b7 0x141c43a88b31492 0x128e342823b08a6 0x139a43acd2b0011) (w 0x1e343eb8779090e 0x8ec273c09d1d92 0x3b240c287b90d0a 0x3994342823b0946)) (q (w 0x128e2438ee48477 0x35643ca8ed90ef1 0x113c0704d8382f2 0x2fbc75140c5818a) (w 0x1d2a751c26507f6 0x22aa775c75709b6 0x1740aa4eed889e 0x1ee475187469ddf))) (q (q (w 0x1c8a751cbf70f2a 0x38341204ef18d12 0x1ee43a38265117e 0x22fe3c68bf70f2a) (w 0x1f2a706c6851da1 0x1a142fb4d839b06 0x3bce188836c9da3 0x8ec3c68d83117d)) (q (w 0x360e72e81c0917f 0xc1211dc23b0f95 0x39a43a34e5d9732 0x22fc3c68e6997ee) (w 0xc744f64ef58f72 0x3be61af88e29def 0x32cc3ea82c719f1 0x5e43c68d590ef2))))) (q (q (q (q (w 0x8ee77a88bf0476 0x1f2a45fc13d1d9d 0x1f62767c78d1d66 0x5ca754c8a11d52) (w 0x1e5407c8ef597ea 0x1f2c76781791df7 0x38c72e4efd8476 0x8ec3d34eff82ee)) (q (w 0x19942b488989e03 0x1f6244cc6850cce 0x1d1a781c36f069e 0x3c1e7818f0584ca) (w 0x1e3478381791d51 0x3c265fb8efe9e0f 0x22642fc865f0cf9 0x13d4784825b0f1e))) (q (q (w 0x1e342838685030a 0x1e3e77e8f011e0e 0xcda44cccb90ef1 0x8d43bc8bf5069a) (w 0x3c365fd81749e17 0x4bc0cb88d50f01 0x38c0ba83051c36 0x3c2c3c68f0d02ee)) (q (w 0x3c2e44c825b04ce 0x1e34783878f02f2 0x1e3e7808efd0476 0xa52780c0891dfd) (w 0x6cc64e429583b6 0x3c361d18a469e0f 0x3bf4782cf051e11 0xcb411f4efd8f1a)))) (q (q (q (w 0x1e1a788c1751e1f 0x22841a683690946 0x3c4e70d87d08947 0x3c5611a8bf5066d) (w 0x1f4a78bcbf502e9 0x3c5478b4f139e26 0x3bf40bc88990946 0x8ec3e5878d0f4e)) (q (w 0xd2c0c644a38f1e 0x1e3e3728319063a 0x1ee244cc1d30be9 0x65c18244a38946) (w 0x3c564258d589dfb 0x8ec3c687a717ee 0xf7c6f74f198946 0x205c2858439016a))) (q (q (w 0xd3426e815f02c2 0x22c6ac8d5d0ef2 0x14146af8505011a 0x128c11d878d0f4e) (w 0x33e205acf1902f2 0x2d43dc415f82b2 0x58628484b4816b 0x8ee3ed80f90f31)) (q (w 0x3b3a1efc26506dd 0x8f221cc78d1cd2 0x301a251c1731066 0x8d470948339d0a) (w 0x5cc25186a3017a 0x37be045808d064e 0x35e2419c83302e5 0x39a607c84a312fe)))))) (q (q (q (q (q (w 0xdbc184835b0d21 0x39a47458e950332 0x5cc0958d8f0d12 0x3e4045808d0d0a) (w 0x18b454886949cd3 0x1bbc399818d072a 0xbda548c9ed06ba 0x8dc742cb651bda)) (q (w 0x136c53588ef06b2 0xf5425b4ecf8116 0x2d9c0ba4f1989b2 0xdbc5488a1c9e37) (w 0x12142408e8b0342 0xc9c34288331bde 0xc24045808d01f2 0x57432684ab061a))) (q (q (w 0x3a546f748338fb2 0x574255883301f2 0x20ce3e580f902ee 0x20cc27a8dff1491) (w 0x3a843ec4833829a 0x39a43bc4a1d8ef2 0x2d43c687951066 0x3e40bb85070f96)) (q (w 0x1f2c77187950f96 0x2a460fe83429067 0x1f8c3ed8cb30ef5 0x37fe683899a9bdf) (w 0x552734c07702d5 0x22aa74ac003000a 0x2764092811d0892 0xd02750c02f0206)))) (q (q (q (w 0x88c0534f1d9a0e 0x33344ed834300ee 0x7f40ca49db805e 0x2c278fcac30686) (w 0x49a790c66303b6 0x3c845a28649089e 0x1ac5008f1f0072 0x53456189db0012)) (q (w 0x367c28546499166 0x121c4ed800900d6 0x1f2c45986490fae 0xb145244649829a) (w 0x5343248ec90682 0x5440a780088c93 0x46414b80a693b7 0x1994694899b1bb2))) (q (q (w 0xd1c02c805f0322 0x4660c982b91b1a 0x30a524c0831dfd 0x2a40378a9915ea) (w 0x65413380391492 0x28746fe8a910fa6 0x22cc00489db0232 0x20cc28386491d42)) (q (w 0x1be05a878d0872 0x1bc3eb84e717f9 0x10e441987cb0c92 0x36ca037c507016a) (w 0xb940ca40c393da 0xc002815a8233 0xec32086648873 0x1e42273ccb11532))))) (q (q (q (q (w 0x4d45ef4649827a 0x974130808d0116 0xd3c0bb817306da 0x1e543ec80f914d2) (w 0x1bc3e5878d0f4e 0x139c27c867c9067 0x15bc0ca4a1d8c7e 0x18f45a2c3891493)) (q (w 0x2a645efc6670cca 0x32c603c816697fb 0x39a40b5807917f9 0x3acc50e80f9129a) (w 0x20cc283879509ea 0x20ce3e5878d016a 0x8ac09283ef1531 0xbc05480b10042))) (q (q (w 0x363654f838897fb 0x2a640934d9f9532 0x6540b3803900f2 0xa542f94dfd81b2) (w 0x5a214ac6850bee 0x29241c480dd0896 0x139c54c86670cca 0x1e341ef87469493)) (q (w 0xf7e3ec87a7069e 0x12fc2648bfd0011 0x2ff603b814b028e 0x1e34734ce050fa5) (w 0x3740b34ea18f4e 0x367c75040dd89de 0x367c279816a9b3f 0x37603b8bfd01ba)))) (q (q (q (w 0x52c0a3898b0011 0x139e2738a49032a 0xbc0ca80db0239 0x51c00481031316) (w 0x13cc03c816b0296 0x1f641ef80dd09ce 0x20cc03780b50a0e 0x266c17d812481bb)) (q (w 0x18f41c48e47076e 0xf7e54c86670cca 0x2f7a273c4f917c1 0x3272524ca991672) (w 0x654333882703ae 0xb440eb8ac897bf 0x59c08a8301060a 0x6544c5800900e6))) (q (q (w 0x1ce6fe84f917be 0x327208ac0db02d1 0x63c27383df1c76 0x21b403941678326) (w 0x3c1450e81951316 0x141c27a81671492 0x1bc3c680b501ba 0x75418240739066)) (q (w 0x1bc77d87ca81bb 0x3aa43d3416780e6 0xf7c78587a687bf 0x1bc3c6807302ce) (w 0x59e76f87d680e7 0x1a521efcee30f95 0x3dc07883051d4e 0x20ce0ba817701c6)))))))) (q (q (q (q (q (q (q (w 0x375c50ec0f102e5 0x63477f808d1b1e 0xd241b8831d0d22 0x29263c6836f0696) (w 0xd3c1b48ee50fb1 0xe8c30f8a4697bf 0x168437c8da90ce2 0x138418c85f716da)) (q (w 0x121c3428a6b06da 0x2f46c74a4784b6 0x7ac70c8833066e 0xdb418c8f1316da) (w 0x291c3ec826704b6 0x121c25587d317be 0x1e9c3eb8a4904ce 0x1f2c03983df0a0e))) (q (q (w 0x2db2037c78d00de 0xf0a039c3591e36 0x256425a85a300a6 0x125c1ee843107fa) (w 0x1c0c386809d0cde 0x27b4751861d0df6 0xdc418688650cca 0x114c089898d0752)) (q (w 0x1f6426d87950942 0x1f4a1efc78d1ab2 0x8840ca8bcf0ad6 0x21941b1854b0426) (w 0x3b641b8830d0612 0xf7c3348b391ab2 0x1e5425083270f1a 0xff21efc36f00de)))) (q (q (q (w 0x26341d4849706fe 0x26ec4f6870d0e06 0x33a40ca449789b6 0x125c3ec8b3918ae) (w 0x99413087d30e8e 0x1a141ef825b04ce 0x3564229878d0226 0x3c7a1efc06f0942)) (q (w 0x3bb424bc0090292 0x219433281d7003a 0xc0409281211166 0x2d41ef8107060a) (w 0x3c6a1efc06f0942 0x1f5a0b3c16701ea 0xb5c42943df87be 0x3b3c11b870d86c6))) (q (q (w 0x97476c831106da 0x3752419c8ef04c2 0x3b9432c82f30922 0x2db43ec82e105ae) (w 0x20cc0b380730e3e 0x3b34133826101ea 0xc4432688ef06da 0x2fb41b14073864e)) (q (w 0x32cc0b882170176 0x1f54251823d1af6 0x33e418282c7032e 0xc9c1b88319063a) (w 0x20dc04681071ab2 0x3c641fe44a386de 0x2db4381849116ce 0x99c1ac89ed131a))))) (q (q (q (q (w 0x34a2419c26104ca 0x3b9423f8e0d158e 0x1cc3ca88330fb2 0x9943a382670fa6) (w 0x19f43ec483386d2 0x135426d861d106f 0x5cc05d84b50c12 0xb1c5b386950faa)) (q (w 0xc6467c8b6d0542 0x90a4ddcd5906da 0x4c523c1291062 0x20cc046817702ea) (w 0x23404589ba9067 0x26ec52381749377 0x128c4198305032e 0x35640398795020e))) (q (q (w 0x128e35080fc80e7 0xf7c05a80730f19 0xb1c180407380de 0x745f1847887bf) (w 0xc140928c8f03ae 0x1a864328cf90cca 0x1a44419c30d06e1 0x26ee0b98ded16ca)) (q (w 0xd2c1a4884b0116 0x291e09e87950f1a 0x363c1b7897f06d9 0x291c425881701de) (w 0x35643c687a70f2a 0x1a824bfc06f00e6 0x33e2350c1070942 0x1a843eb4a47857a)))) (q (q (q (w 0x1cc03780b512fe 0x2db40458166816b 0xd2c1a488ef1376 0x19343d38795027a) (w 0x3bcc3ca41679ab2 0x12e20b3c78d02ce 0xce405d81eb0786 0x63415086f71b1e)) (q (w 0x22c1b8831d19f2 0x4f478881731e32 0x3b92350c3490696 0xda45b68f191b56) (w 0x356409e87d90d42 0x1e9c1a783490f1a 0x1bc03980b502ce 0x1e9c09e815e8d43))) (q (q (w 0x2d40b38d590d42 0x23ba037c06f00e6 0x994780407384ce 0x57e1628cf0816b) (w 0x2346c78b671439 0x1a86699866482cf 0xd024bfc68516f9 0x168c3e949bb8582)) (q (w 0x3a7c3ca4a498fa2 0x2df626e8778958f 0x19fa5efc5670cc5 0x135c3734be389ea) (w 0x7543894bfd89b2 0x201426d87ea8e27 0x1854713861698af 0x33c631b8dd899d3)))))) (q (q (q (q (q (w 0x19fa0a0c1410d29 0x367e4e9859707c6 0x4926d5c5c513a9 0x4fc0a040dd81ba) (w 0x37564b883648283 0x90a6cfc6851b3d 0x2bd475245818b02 0x1b3636683249bfb)) (q (w 0x1b72706c3ff09a1 0x7ac4ce4e9f8806 0xa8416387a5133b 0x3a8e30786629d43) (w 0x165c753c4bd0cfd 0x337422f4ea98d0a 0x154451f4cdd88ba 0x1a5c26b87310dce))) (q (q (w 0x3c44c6850b02ce 0x121c046808b19ba 0x59c26c850a82cf 0x13743bb4167890e) (w 0x4ec1df84b8947f 0x367e7548d9e9d67 0x232a037c06f0f71 0x5fc4654ea9851a)) (q (w 0x3b3611181949d93 0xa3c7544ecf83b6 0x3b6676483769d53 0x1f4276fc1a1198d) (w 0x2fdc4264ee38a1e 0xdd40bf825b1df7 0x4bc0ba4eff86ee 0x1f4477f87a69e03)))) (q (q (q (w 0x8fa77fc06f0f1a 0xd0c782c1e11686 0xddc0bf8bf715e6 0x3bfe77f878d00de) (w 0x196a785c1e1156d 0x36943a74f11890e 0x35643e54da58f5e 0x3c6e73387ca9e27)) (q (w 0x3c865fb87cd0a0a 0x311a791cd5f0f4d 0x118c0904f258326 0xddc0374f2788de) (w 0x1e1c09788bc9e53 0x1ffa795c7b51022 0x1eda796c7b103d6 0x295467c4f2f9096))) (q (q (w 0x5fc51a4a55820e 0x3cc60bf8376946b 0x1de2799c1070f95 0x2fdc7908f35972a) (w 0x18ec487851a9e43 0x19fc33d819509da 0x5fc0bd8f20921f 0x3c860378f290f1a)) (q (w 0x232a209c7050825 0x276471c4705850e 0x277c3bc4e398602 0x2fdc1204f298fb2) (w 0x141c0838305032e 0x96c1bb817f0f1a 0x3cde0378f2106ea 0xa242dc890f1b3d))))) (q (q (q (q (w 0x2e6417f490f86ea 0x5fc5fb837504b6 0x1bc790878d06ee 0x2a6428d8a4c9b3f) (w 0xb9415e8dd90cca 0x3af46ed4dd9832a 0x367c6ec8bf702ea 0xdd44b38289121e)) (q (w 0x3bfc790837702fe 0x3cdc282878d00de 0x243e03783771d92 0x6540ff8d0f1c69) (w 0x1a142838cf90572 0x27644ed83409a1f 0x29b42648e3493b3 0xdd468789d91a0e))) (q (q (w 0x3bfc342890f12ce 0x232a264c06f1e42 0x32d41ba890f851e 0xdd2037c06f0992) (w 0x36943f544c983a6 0x64c31d8c469a1f 0xd0444481549b3f 0x1a1456689a69b4b)) (q (w 0x122407584ac959b 0x22246758300895b 0xddc0c08d230682 0xa4c0c04dd986ea) (w 0x3bd26edc37706ea 0x276277fc76101d6 0x1f2a4ecc3751a46 0xddc0c089d91dfe)))) (q (q (q (w 0x3bfe283823100de 0x3c863b084950fad 0x3bfc3bc89791ab1 0x3cde118806f1e42) (w 0x19f433d8499177d 0xa340ca863f0cca 0xddc1ba8181050e 0x1bc77f8f370a0a)) (q (w 0x5f44654bbf8462 0x3cde0be8b809dff 0x3ce63f8813d0f69 0x142a79dc4950f69) (w 0x96c7844f3d9e42 0x3c261bb837502fa 0x1f625dfc7b9177e 0x204279fc50b09b6))) (q (q (w 0x142a7a0c771092a 0x3cec3ae4f439872 0x8c40378f209e77 0x32242828c2c9e8b) (w 0x3d0426d8f3c9e8f 0x8c40378f499e7e 0xa2408c8e549e97 0x11fc46586650cce)) (q (w 0x1d8272acf4b1e7e 0x3c4c118806f142e 0x39541bb817d17ee 0x285e1ba837702fa) (w 0x3d2e40584e90f05 0x8c40378c9117fd 0x1e9a7a6cf1308a6 0xb9418080e3102e))))))) (q (q (q (q (q (q (w 0x11fc7a28665032a 0xa1c7a689130a16 0xddc1ba8a170302 0xdd2489c23100de) (w 0x244e4898a179d52 0x114c283814d1e39 0x3c4a754c2891e26 0xa64762814d1cca)) (q (w 0x8c403781811d52 0x5f44ec8dd89ccb 0x244c118806f1cca 0x37624ecc37506ee) (w 0x27642558e5502fa 0xddc489823100de 0x12243f3491386ea 0x285c48949d98ee2))) (q (q (w 0x37661468a4a9227 0x74c0ed8a7b168d 0x29243ec4e558322 0x19d2754c5eb1ccb) (w 0x19ca78ec7d91492 0x1f963f387e519ce 0x244e5df89130f71 0x2efe62189a90329)) (q (w 0x3d1628584d512a1 0x129a41fc83f1dd5 0x2b244138b2d0ade 0x43c0658a009dd7) (w 0xb1c69383011e9b 0x18cc4fc8e029e9f 0x232c5878ef49ea3 0x244c2448f449ea7)))) (q (q (q (w 0x3d1625687cd06ce 0xfd41ed843b1645 0x2c8e285854d1042 0x336a322c1930c89) (w 0x266a66dc5d30b72 0x58c6ed4f559a46 0x65467b8c7106ee 0x17c43228d070682)) (q (w 0x3d5e5e481949bb7 0x27947acc99b057a 0x54c5928ba89eb7 0x134c265812902c6) (w 0x2408589c49ebb 0x107c1bb8f5d0796 0x26944cd82c90f96 0x11f40158ba89ebb))) (q (q (w 0x14ec30d4f5f860a 0x14bc7514f6185fe 0x199c29988129d47 0xc1429f847c9ec7) (w 0x3d9e23585449ecb 0x345c7b1865f05f6 0x3d8e20f8f611d46 0x140a7b4c94d09a5)) (q (w 0x3dae465817d088a 0x204c1cb85391b79 0xf1c032895b1ed6 0x3d845d183771ed2) (w 0x107c5018f6501c6 0x8c434385df0f96 0x270a29cc3671226 0x3d7429c4dbd965a))))) (q (q (q (q (w 0xd9c4898f451eb6 0x3d143e545398462 0x4246e18f689eb7 0x26947af80e30216) (w 0x135479e4f5d883e 0x3da45d18065099a 0x3d947b080e31ec6 0x8c434385df1406)) (q (w 0xd9c4898f5d083e 0x44c29c88e11eb6 0xdd414681808a73 0x12742b94f5b86ee) (w 0x1f327b4c6650cc6 0x3db63d38f6b902e 0x11fc465817d1e85 0x323c60785730cce))) (q (q (w 0x8c44cd83771ed2 0xd9c48989a50ba6 0xdd4114816c9ed3 0x3dc614383749edf) (w 0x13ec7b7cf6f0301 0xe0c0ca83771ee2 0xc14015847b0952 0x3cf27b9c4390216)) (q (w 0x3bfc0b74f759872 0xddc77f8f749eef 0x44c2e98f691ef3 0x1a1c7a285390f96) (w 0x2efa7b4c3671226 0x199a5dfc6871792 0xbfc4f88f7b8a6a 0x14d41824f7d8602)))) (q (q (q (w 0x323c332866308ca 0x1a1c5df85df1efa 0x199c29984749efb 0x14cc32f8f668a67) (w 0x3d8417d8ea30c2a 0x3df45df85df1eca 0x8c47ac45338d0e 0x1fcc6168c02977f)) (q (w 0x4f425a4ea39e92 0x3d663d387cd1e93 0x34bc1bb4f619872 0x14ec65f819306ea) (w 0x1a2697c5d505fe 0x88c27d816307c6 0x5f41ba8f77012e 0x240ca837700e2))) (q (q (w 0x34bc15e80df1ee6 0x3d8420c84230226 0x3d143e5853307fe 0x175429c8f690462) (w 0x1a61b389130d0e 0x177a697cf2f0fe5 0x3da43438069177e 0x1a611883671226)) (q (w 0x3da429981131ef1 0x8c429c8f450f96 0xd9c48986870baa 0xe145968996977f) (w 0x1a45df85191386 0x1f2c1188f690a66 0xd9c4898f450a72 0x14ce6ec88ca80d3)))))) (q (q (q (q (q (w 0x244c4f28bbf9eb6 0x310c30d4f2f86ce 0xbfc44084651196 0xd9c4898687031e) (w 0x323c4f8866488cb 0xa3c2b581de9103 0x220460780431196 0x244c085846505f6)) (q (w 0x323c331404386ce 0xc147af81d708cb 0x3d6c6ec80430602 0x3a8c79783671226) (w 0x3d1408987cb00d2 0x4f43f940438a72 0x25b461540698f6e 0xf942fb45399e76))) (q (q (w 0x3cbe03580ac9103 0x3d6e4d28d0506e9 0x32c004810b0f95 0x33dc0ca8d990682) (w 0x36661ef82c71eb6 0x254c7a7841f13e1 0x33fc18085190cce 0x366417f81b303ae)) (q (w 0x10c1638f5b19ee 0x44c1b389130462 0xa641ba40439e8a 0x3cac4014cff8326) (w 0xd9c48989e49b33 0x3d3e0718f529e57 0x3d4e118899b1e56 0x3d6e67f817d1de9)))) (q (q (q (w 0xa4c7b3c0e31691 0xb441bb8f5b06ea 0x8c40718f53019a 0x33845a340438086) (w 0xdd412d82409ea7 0x10c5fb8305032e 0x3da614983749eb7 0x277c3c34f5b9eb6)) (q (w 0x6524efc7b51022 0x255c4034f719ee2 0x3ca43d34f739016 0xc04150837702fa) (w 0x3d6c7b8823119fe 0x10e7ad88cb0086 0x33fe3db81eb1009 0x22c121805102e9))) (q (q (w 0xc140158bba9e53 0x6447834f5b9346 0x3dde47080429e0f 0x10c7bb8113177d) (w 0x2efe5e48dfe8087 0x30ec32d4dff8462 0x10c7958dfe9eef 0x33de15c8cf69bff)) (q (w 0x2d1a691cd2306e9 0x26943438cf70a6a 0x3df644381949ef3 0x8c467b8f7f9a46) (w 0x10c4d28dff1196 0x20227c0c3671226 0x348c17f4f739ee6 0x8c4691899a9f07))))) (q (q (q (q (w 0x37fc7c080431196 0xe141d98aa08087 0x266c15c8b470ae6 0x1d4462088209543) (w 0x35126ffc755104a 0xa341ba4d458322 0x10e50b80429f03 0x1a1c6218e411ead)) (q (w 0x17ea50bc3671226 0x285a7c2c5c70512 0x240c1684a1791c2 0x266a7c4c0cd1f0f) (w 0x13547c4823111c2 0x1447081c09f13 0xc04182890305a2 0x3cac28584d51f12))) (q (q (w 0x3e260218a170462 0x3e246edc8e11bb5 0x10c0898231142e 0x285c2f88f20942f) (w 0x27c250bc0430226 0x3d4418286151ec6 0x2b2441385350a5e 0x3b0c3bc452f8c66)) (q (w 0xe0c5ec4ec38f9a 0x3d9431c8c8f0952 0x14fc29d87cb08f6 0x14bc7a78301060a) (w 0xd9c48989a50d0e 0x1e9c09e87cc8a5f 0x3d14089852e8a7f 0x177a297c043142e)))) (q (q (q (w 0x2c3c76186871eba 0x244c11887cb1196 0x311a5ecc0e306ce 0x3d145ec4b419682) (w 0x6525ecc52f142e 0x3d7c6478afb0992 0x3d1411885df0f96 0xd9c4898687142e)) (q (w 0xaf4182852f0086 0x12a2297cbd90602 0xebe23b847d075e 0x119257dca171e9d) (w 0x1f2c3438f650a6a 0xc047a283671226 0x1a0a232cafb060a 0x3dbc1bb45358326))) (q (q (w 0xb440ca8f7101a2 0x111c22484450a6a 0x269423b83af070e 0xdd229ac3011e0e) (w 0x119429a8c8f1682 0x2bec29781130602 0x244c02189a50f96 0x11967a28a1706ce)) (q (w 0x3d7c4d189811f0d 0xd9c4898f4f0602 0x1416845358f96 0x32740eb81c11336) (w 0x3c8433386650c7e 0x44c118853508fe 0x14bc50b80431e8a 0xa347bf404388ca)))))))))) (q (q (q (q (q (q (w 0x244c4d28cf71196 0x11961ba823106ce 0xdd4465828d1ea9 0x10c50b84650462) (w 0x11966a28bbe8087 0x11ae014846b127d 0xa62297c0430ec1 0x4c43d545358456)) (q (w 0x45c1bb46838eea 0x24fe2af86671ea6 0x22aa4aac0ff12a9 0x33e423b81210886) (w 0x3cac4654a17820e 0x2f666308c9c95f7 0xc8436783f50701 0x208432e86290c56))) (q (q (w 0x31aa190c54d07e2 0x1d5c3a787510b46 0x1ffc6858be48703 0x168c61f4629900e) (w 0x41c55288648d9f 0x3c5a61fc4a1154b 0x14bc7848a3517ee 0x327476c852e993b)) (q (w 0x25b440b877c993b 0x351623f898099ef 0x3b82494c50f1251 0x6cc16389a5110e) (w 0x38c6c84ec394f6 0x24fc51a8d430eaa 0x1d561188ec31792 0x3de47c18f670609)))) (q (q (q (w 0xd9c4898c9d0462 0x28d62d1866e927f 0x1d5449f8f311071 0x244c64e852f1d86) (w 0x1f5a3aac23106ce 0x75c1bd81170cce 0x29ec5768d050602 0x14bc3aa8231058e)) (q (w 0x39541ba4117993a 0x327411884651542 0x45e3aa81170fae 0x1f2a232c40d0d45) (w 0x121c799830510b6 0x14bc4b38bff08fe 0x1a8e1b38913022e 0x4a43aacbf702e9))) (q (q (w 0xae40ca8a6d1a46 0x327435182311336 0x2241c0874c90b7 0x88c1a1812902ea) (w 0x6541ba8d2304b6 0x266c15c8f5710b6 0x45c3518c9d0462 0x372351c8e10703)) (q (w 0x11fc2438f331d92 0x45c297896717fe 0x3d2a08bc6a30702 0xe062858dff07f6) (w 0x19341c084870e91 0x14be10480088703 0x341429d8a431ef9 0xdd434382c714f6))))) (q (q (q (q (w 0x19fc0b183428a77 0x376c14c85350446 0xddc0c083750a76 0x14ec14788fe8a77) (w 0xd9c48982310e76 0x327408b83750086 0x38c6c183048a77 0x4a4285817308fe)) (q (w 0x19ec776834309aa 0x14d444382230cfe 0x8c457d8bbf0532 0x45c29d896706ea) (w 0x45e1ba890f193a 0xddc08b817f0ec1 0x12243f040438086 0x246c3f641178ed6))) (q (q (w 0x14d673587568533 0x14ee3ac84890ef5 0x33b2351c61f1041 0x8b46c3474983ba) (w 0x31617380c490b7 0x1cfa443c5051a31 0x17544be473f8462 0x243e0a48a9091ff)) (q (w 0x2b3249fc6851cdd 0x17c4322497d8ace 0x2a460668cf49487 0x3152360c5dd0d81) (w 0x6242ad4aa18d0a 0x156e2ea8ad88313 0x1f4c3e78c3b1041 0x202431487f6959b)))) (q (q (q (w 0x2bee1fd8dfe8c53 0x10a421f838714ed 0x168c3a74a77879e 0x2e8262ac3fb0bd6) (w 0x652512ca25004a 0x88c1074ba1844e 0x30366068924993b 0x31ca676c6030b11)) (q (w 0x186c26684cb0592 0x19744ab8cd899eb 0x34661ff8c7c9a0b 0x364c42b8855185d) (w 0x8c42ef48558b46 0xdd413d878c90af 0x17743c64c2f8086 0x176c4474d838d0e))) (q (q (w 0xb140044d878356 0xa041c088389bb7 0x14d44c6883e9bff 0x37fc0bd8c890a16) (w 0x10c3c683750502 0x1f844a8876a8a6b 0x322428584d515f6 0x259c1c0483f8502)) (q (w 0xdd41408535107e 0xa0441c80430f1a 0xe06021878d06ea 0x14d60db85dd19a9) (w 0x1e34617851d0702 0x81474443818086 0x1ea624387a8907f 0x10c3c68ca10701)))))) (q (q (q (q (w 0x25460008b1e8703 0x2bee32e8d051019 0x1e3258fc7370cb1 0x32dc3c64c2f8d82) (w 0xe046ffc0431a0b 0x176c2cc438186ee 0x39ae021878c9cab 0x327a57dcafb1ee5)) (q (w 0xe043c68883057a 0x5f43bf43818086 0xdd264fc987104a 0x261c3ba43818702) (w 0x327c3fe4e6f8f6e 0x3a2624387e6993f 0x3322761cb230ff9 0x3b263c68283036e))) (q (q (w 0x3b8629480170dd5 0x38c122894d0679 0xae4122c30105fe 0xcf673583751106) (w 0x315264fc745193d 0x1baa62acc9f0a9a 0x16941fc800f0c42 0x5dc30389a10a52)) (q (w 0x33643ab850f18d6 0x315440788050ffa 0xfe6314845301c6 0x20143fe8cd9198d) (w 0x325418246eb901e 0xe0415083f9192b 0xe4a1fcc28104b6 0x2d8429483a70dde)))) (q (w 0x1ec42878c87010e 0x201c3ff87f70ea2 0x1baa3a8c17302ee 0x38c0cb875118aa) (w 0x114c1fc830105fe 0xe0412d8e6b0502 0xfe63eb8377067a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(30,954875282531164297),(33,12953509935),(52,1135026965348057115),(55,14966702233),(57,544997681681326127),(75,11678122127),(76,9335146994218279608473),(90,100609676402705),(97,4612104892779514535976),(98,134700644655253),(107,63475173277808086433841299),(110,7969817691493806317718),(115,1841985993033531402),(118,544983387358937113),(138,8117382631936224346265),(139,1080981568514555993),(140,134702188298408),(150,224852074258438),(153,414381199000559645),(160,1824007880823758854),(169,102265051635847),(171,119859250954395),(172,98410317701146),(175,102816619405459),(176,50033752424474),(179,36574212364912133549711375),(196,13282196227155414196269),(198,222104838832168),(206,544992186337779753),(212,252556090431459955862663413800),(222,71939609680754869359984774),(229,108807751488354105707528262),(248,17531121683048928624328710),(249,67959114041414731755368597689827967020),(270,227807868484597790011763695642),(285,981902378725490711),(290,842273747579052207),(293,100067437764751),(330,72846488499392480382648464),(332,72543592520302671315025980),(333,1080969475564880016),(334,8634112159971199967296),(347,34456525915544701768908806),(364,112434676557185976996888658),(366,131953609588753),(400,2535600816101920694764345556795416),(414,12953542839),(433,37478951172067865624117276),(437,562985691509096496),(444,106114684526745),(448,9298276027917355458743),(471,74961592138866218084008086),(487,8634076146023963771018),(491,58830449516621),(495,133603213631638),(508,343045836833112709596349797072222983430296),(512,27506272503542194532073478),(517,8892402566765677649945),(521,14352080346988189212690),(522,282277532887434866873424109578),(525,999917329071677587),(540,119859250946183),(552,139103993290957),(562,2332699959924212464562009437978630),(565,14564253847),(577,36573289955642605348159528),(581,36574286196933771584348221),(587,6899906534668695126150),(589,1139547061408850093),(593,118477903405421912725274630),(598,6107619353),(612,12953395367),(623,9150566931049000927325),(627,139101979648157),(630,139103053766856),(639,138553297944732),(640,8966117539351138853014),(663,1058448728246075526),(665,131954348728477),(666,74962256293718160435437736),(668,9150422815862736756758),(669,963856092365529116),(671,14631256091),(685,9187564043219535142971),(688,1135039612953878729),(698,9150670558927857172679),(704,3948049129371794194446),(712,15906463915),(729,33853944816841031007174696),(730,37480722275684918531293224),(740,9187564047073665220781),(743,999917878961135639),(756,544997683224911928),(760,139104932995265),(788,623996742129952889802278699058),(791,112434676561689027270869044),(792,112434676557185976996626482),(796,1139544311555875029),(800,1121531011081502901),(801,1139545409590984885),(802,1139547061408899245),(804,837769592356388891),(833,981886983817609243),(836,213856219643910),(837,9187564047074940428463),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,34456525915544702910005266),(842,222652312666118),(843,224851335921670),(844,224853617901608),(845,3186959),(847,3186967),(848,76171514087164425658622131),(849,4612231017211802476632),(851,4612104892778641981480),(852,216057524879400),(853,1237006),(854,220455571390504),(855,216059672625224),(856,3187043),(857,1004405532986228875),(858,162181455118376),(861,3186987),(864,127005875372207),(865,3186995),(868,207996898847108949220239237138),(870,36270136028414079079350296),(871,73148645725928042867335277),(874,8781708637711677890730),(876,3350845),(877,136355885244595),(878,3099395317538511470598),(879,3187015),(880,218258695880776),(881,3219787),(882,222656742391880),(883,224306009833544),(884,3285323),(886,3318087),(888,3187019),(889,3285329),(891,3318091),(892,3318099),(896,8929296118144344219787),(898,131954348794029),(900,37783396497502685851615297),(902,20605488267178881248048900605305208860),(903,37480131907821365445066780),(905,126455515504777),(906,35738087784477),(907,4206317070396749398031),(915,37783212012043700882014280),(917,1085498366912733360),(922,9003105606939157643476),(923,309520072839564499569540235321),(924,36573880323514957748928556),(926,131951865495580),(927,1080969473349263407),(929,69520097465186833368743983),(930,1117019161626460249),(932,128103306305670),(938,9664061466),(945,117659959230487),(965,8486186887577791701081),(967,299606879753503327853501440057),(971,8486186851289478258711),(980,963872582959571002),(1010,76171477310770961686642748),(1030,9150675058121249792105),(1033,1094495120471548102),(1034,1117024659184681049),(1035,6107389974),(1036,1117012566838542358),(1037,12550815771),(1038,1094503917571219657),(1039,119311441690777),(1040,544999334170386520),(1041,1035947773545725979),(1042,131956831551590),(1043,139104933011672),(1044,3099395317540793450536),(1045,74962256325246109491986630),(1046,1058448728514674830),(1047,463901001410535466),(1048,12550619179),(1049,35737819283497),(1050,842199521751687182),(1051,16376365180),(1052,136355549151352),(1053,100617059221639),(1054,100617059246215),(1055,8670811988390866944168),(1056,12550750235),(1057,133603213631658),(1058,62126769504303),(1059,8855139778499468304443),(1060,8191322754810400415879),(1061,6107389966),(1062,481917598943272974),(1063,1094477525801844870),(1064,34456378341592113233592338),(1065,544971292731129894),(1066,2535600816404521170138761018073132),(1067,1080995317913796655),(1068,109962371203209),(1069,138554573168781),(1070,3691192334),(1071,139104596893867),(1072,68723839295544),(1073,139104396075240),(1074,136904768675993),(1075,1139547611231568050),(1076,9335137999664885547210),(1077,1121530463808848073),(1078,120407060603014),(1079,707150362641645626),(1080,102814874558598),(1081,8781690611216795689130),(1082,6899906536868389470346),(1083,8781442908839042203787),(1084,1040432131183337622),(1085,9335052420824927125704),(1086,1117010367546597430),(1087,136905573982361),(1088,1085498365838975152),(1089,106114953126063),(1090,213310893555784),(1091,1094495120471548039),(1092,12550815883),(1093,842269349062525062),(1094,8191340775807120490643),(1095,8781708627814328426662),(1096,1062978718233223343),(1097,16174817455),(1098,1139547611231699122),(1099,1139547611231748312),(1100,8892402629997260775591),(1101,106114953109664),(1102,1040432130981970062),(1103,8929260079443331440723),(1104,1134992872366907451),(1105,68723839205405),(1106,8781492448434473517195),(1107,544997684231585830),(1108,14630756445),(1109,116560246309013),(1110,1085498363892539559),(1111,1035930179346415643),(1112,102816619602090),(1113,102816619372691),(1114,1085498366644265136),(1115,1053945129088696492),(1116,132507124498537),(1117,481918149437284378),(1118,4612167936026263920666),(1119,50583642497083),(1120,8080516165936191045776),(1121,6494024117452704669832),(1122,72846562074662755202048060),(1123,119856432029786),(1124,8486484158686758821927),(1125,1966224),(1126,1099011915781652655),(1127,1918659564040838266886),(1128,32340684347767820887670790),(1129,66528238567449),(1130,481917598876090382),(1131,9150639008432972570679),(1132,100615380688935),(1133,563016481592983602),(1134,71939720181062681064751242),(1135,1116998270905163831),(1136,16174817449),(1137,563016481593065532),(1138,66528238559257),(1139,463924642386993199),(1140,1071985919098314891),(1141,1071985919098216587),(1142,1179761),(1143,66524816007216),(1144,1966097),(1145,544997684231733304),(1146,1139543212648317098),(1147,9335043356444288893010),(1148,1071952929722843179),(1149,16980344949),(1150,1139544862318485724),(1151,1085494518957400233),(1152,8191340775256492564627),(1153,139102986346675),(1154,16979501144),(1155,517946946456313882),(1156,1103514963975757970),(1157,517972787932512298),(1158,1139531659185045546),(1159,102815948316811),(1160,463901551636135983),(1161,122607827943471),(1162,34457559077345613054541842),(1163,138546586230899),(1164,70730646769417284110114830),(1165,563012083009683516),(1166,1085496717980688557),(1167,1094495120404332698),(1168,7084252354570109820987),(1169,999917328870465671),(1170,8191349782456284315798),(1171,134704738697353),(1172,626464763378944796438863634535),(1173,136903694131305),(1174,136903694622889),(1175,12953321521),(1176,17833685210871661313736710),(1177,601675432936124829964601581606),(1178,1094477526070509718),(1179,1121530454546858022),(1180,8966176068551893532811),(1181,1139543212648243404),(1182,95667175825457),(1183,1004403334030155911),(1184,133605831188693),(1185,8966135555399117086874),(1186,1121530462063894697),(1187,999917328870744214),(1188,8154384215269987958920),(1189,118209782145162),(1190,1269782),(1191,999919527894032538),(1192,17531416866987303042629638),(1193,1094498968359362743),(1194,100617461899411),(1195,563016481593032760),(1196,68725584314442),(1197,8634076146574324023500),(1198,14161502355),(1199,9298280541963685781725),(1200,34760565358550211042435099),(1201,134705811759192),(1202,1121528814340202672),(1203,12953297049),(1204,73448995856160252103032966),(1205,134702725243050),(1206,3959660566),(1207,60452784991338113027678348),(1208,68725584248858),(1209,3911052058430999183366),(1210,9335124487216131956941),(1211,1099011914909311159),(1212,6107627549),(1213,61057026490673648194666635),(1214,9187519004481060266153),(1215,8670987650769452613770),(1216,1810520),(1217,1035925232752582790),(1218,1171478),(1219,8389328925),(1220,69521204589670402100478086),(1221,100616656593031),(1222,8389353560),(1223,48384350666807),(1224,8966176068551625236614),(1225,56221766037669437796352171),(1226,999917878962176135),(1227,8486502191785355919560),(1228,623996742240588306150480822446),(1229,1035928531555958952),(1230,481935191867539503),(1231,5838921754),(1232,544997684231815238),(1233,14161469587),(1234,15772475614),(1235,136904701575337),(1236,1121529913046130869),(1237,47832514355250),(1238,8781695141208057913558),(1239,1121530463808970968),(1240,1139547611231781084),(1241,972895731106103367),(1242,75264598393051414915244183),(1243,5903647234054167822471),(1244,1080992019110232231),(1245,133603213615258),(1246,1121529911972389045),(1247,50583642390587),(1248,8670969634721743126733),(1249,9298276039463033012434),(1250,8191322758107928641671),(1251,76473229060259466683457736),(1252,16175161566),(1253,1121528814004240556),(1254,8191340772507713495179),(1255,1777756),(1256,9150670557828278436040),(1257,8781713157805590659276),(1258,136905372827879),(1259,35737819283481),(1260,1135024764043100249),(1261,120409073868934),(1262,132504104632497),(1263,9298276008122253246514),(1264,35738087735325),(1265,133605831123122),(1266,16175128798),(1267,8523418201229513908434),(1268,224855966539786),(1269,224855966466058),(1270,1842040971433844776),(1271,9187573055923462799573),(1272,119861331779735),(1273,195164521971718),(1274,73448811145479500027363354),(1275,12282150963),(1276,1121530462466654360),(1277,1121523308324986940),(1278,139102986543307),(1279,999920078252826651),(1280,133603213631642),(1281,8523395679382683443335),(1282,37783212025555049519997010),(1283,4612203982967640916019),(1284,9187577560622870315190),(1285,8781442908838840983698),(1286,134697892724818),(1287,36271907132035531643879464),(1288,33853944816845430664527916),(1289,37783101318056363772248104),(1290,98414076256354),(1291,67103352950426297659785369),(1292,3763460089243790032902),(1293,1139547609688015048),(1294,5838684179),(1295,999917878961684563),(1296,16711876725),(1297,12550619187),(1298,599230082440861437500792627335),(1299,8781713157805590683853),(1300,179771359182854),(1301,139103053611165),(1302,37480832969660159670714408),(1303,73148203422957272563351750),(1304,8670960626972128403595),(1305,1085494518957662409),(1306,563013732679901276),(1307,9187550532427432255689),(1308,1085498367919333575),(1309,1085496717980573866),(1310,105560699969583),(1311,864776896603971648),(1312,8191327264457341984921),(1313,1139543762806513837),(1314,127005875314838),(1315,1094492919233421465),(1316,131957099831405),(1317,106114684526737),(1318,1085496717980950733),(1319,999917878961684551),(1320,36271648864101102147436584),(1321,15973703895),(1322,65289927314005407328051336),(1323,1071983720075436198),(1324,120409074057373),(1325,8966180598543021744346),(1326,8523395679932774531207),(1327,968390481809039495),(1328,1139543212648243401),(1329,102816082534539),(1330,129205166907531),(1331,73148203431966121018425546),(1332,68723839295536),(1333,563016480049340476),(1334,129205167038618),(1335,73148535482366097423524041),(1336,134704335314994),(1337,116010490167411),(1338,139104395952333),(1339,599233709365912283561411625098),(1340,599233709365916789913845137612),(1341,133603213631654),(1342,1139531660124684344),(1343,121510733349021),(1344,32038452888361113923944458),(1345,8191327264457543041159),(1346,522480784196984851),(1347,71939646596776408078729384),(1348,1139544862318362829),(1349,9187519002281500024982),(1350,16711065689),(1351,9298280530965414994099),(1352,12550594707),(1353,132503232192657),(1354,136903762043084),(1355,8523395679932774801543),(1356,136903761952921),(1357,995398333932773533),(1358,136905372786904),(1359,136905372664009),(1360,1004403334030155942),(1361,1139541013624946888),(1362,75264155666690598900261017),(1363,8966117539901095518355),(1364,9335174029561080225960),(1365,162179173138438),(1366,139103993299117),(1367,139104932823221),(1368,505132735110880798464608911496),(1369,139103993299149),(1370,9335115473419337425074),(1371,1089973926376145066),(1372,792713258406576143),(1373,1090000867967975594),(1374,17531343052985563827470346),(1375,522480785875066962),(1376,972895730300797011),(1377,102816619602074),(1378,136905372663977),(1379,136351656190009),(1380,139104933011688),(1381,119311374540951),(1382,9298249016216269037656),(1383,136905506881717),(1384,129205167079597),(1385,1094498968963268755),(1386,9335174031210750632136),(1387,1085497268139040913),(1388,75264524673637907425665083),(1389,3691200537),(1390,1067475172176052429),(1391,9335174031209609765079),(1392,68727597441077),(1393,1121529911972421813),(1394,53199119357155448965939336),(1395,139104933011692),(1396,139104597450925),(1397,76473745663681217957617864),(1398,8966153550553756844200),(1399,819738705199775883),(1400,9335174031211019157681),(1401,1269774),(1402,139104932790485),(1403,3911110610177850171402),(1404,1139547611365736648),(1405,623996742129952887595940380728),(1406,224855966588942),(1407,134702725243034),(1408,8191340768109532520602),(1409,12027736551604970209352),(1410,995415378108162204),(1411,1842034374364004401),(1412,5838921742),(1413,282268465021333457680875208744),(1414,109408387129442),(1415,12953297041),(1416,36272091640008665385730100),(1417,121510599155912),(1418,309521281802277595749064212552),(1419,8966176086144348250251),(1420,8966117537701804040339),(1421,1121529913046376658),(1422,1121529913046393045),(1423,309521584107542002496432709716),(1424,98414009008210),(1425,4575337528514627559512),(1426,1237018),(1427,1089990971155439762),(1428,74962256325246109492125894),(1429,1121515062189244466),(1430,133605831155925),(1431,76473708765688922161709228),(1432,517963990832963606),(1433,517963990832963654),(1434,1094477524124123270),(1435,6751778579394152751146),(1436,139104932790453),(1437,30790016974873),(1438,139104530170037),(1439,139104530301109),(1440,1139544862251368625),(1441,1581105),(1442,9187528003982458257580),(1443,1135044011537268916),(1444,9664061462),(1445,224307956056136),(1446,8191327264457341853834),(1447,32038674276311596202786826),(1448,102816082509963),(1449,1116992773347090489),(1450,1058448728716075162),(1451,563009333223710749),(1452,1116992769119141913),(1453,37783396483989687744757812),(1454,34456378341592113233592347),(1455,66524816048153),(1456,224854087524358),(1457,68725651284021),(1458,1747432393037717551),(1459,222657211752454),(1460,7383104138712821802452667733532716),(1461,35738087759897),(1462,1819489987075645487),(1463,120409073991837),(1464,8781442908838572466311),(1465,129205167055002),(1466,1094503917571219669),(1467,8892402596458196713614),(1468,8781695141208057569449),(1469,133603213615274),(1470,10469744731),(1471,106114214789265),(1472,106114483224721),(1473,133603213394067),(1474,990879889489027212),(1475,8596975459854200217740),(1476,139102986313901),(1477,1049465169229701263),(1478,1121529913046163637),(1479,1040428282691272873),(1480,12550750355),(1481,74962293218733706819772616),(1482,6107144206),(1483,9335052420824927109274),(1484,91812442529806),(1485,130299309342762),(1486,1103514961828012178),(1487,1139543212849225901),(1488,130304208887976),(1489,98416425255046),(1490,8966135548799832473746),(1491,563013732276863021),(1492,8486502191235264069766),(1493,69521425968616430548181126),(1494,1094498968963571890),(1495,1094498968963571893),(1496,18438037404183536125165574),(1497,73450582456316567458594962),(1498,127005875363990),(1499,1135039063399309484),(1500,1040449725651321031),(1501,599232499111764944048062873734),(1502,31131758528153741401669642),(1503,72846267003352858871840936),(1504,1139544860774793372),(1505,164380478373928),(1506,517946396499173414),(1507,508942495712141337),(1508,16174817453),(1509,1049460773398061206),(1510,1121515062860415036),(1511,864753258110713903),(1512,1071983720074961031),(1513,563016481593163832),(1514,4908892835657731691631724427624587),(1515,17833574512392270791196678),(1516,623997044361407791257596911796),(1517,9187564047074940698790),(1518,562982392705753130),(1519,136905574113449),(1520,139102986543277),(1521,139104060399773),(1522,522480785875066930),(1523,1121528814340243657),(1524,1139547611231772903),(1525,1071985919098724522),(1526,68725584314394),(1527,463901001410535438),(1528,463901001343385614),(1529,783682963769843762),(1530,12483526683),(1531,9664061455),(1532,1080969473349247018),(1533,1080966175620202523),(1534,224306613936200),(1535,16912711768),(1536,16913211548),(1537,14630756440),(1538,562985691509047338),(1539,48384350765111),(1540,1071959527463968938),(1541,1071959527463968941),(1542,73148203436467520950984854),(1543,1121518367436062921),(1544,1139547061408858292),(1545,842272098110234792),(1546,824256600088977543),(1547,132506990272685),(1548,1085464278964977830),(1549,132506721845423),(1550,8781690634858845749382),(1551,995415378779332754),(1552,9335151511013455913098),(1553,71937949244090909535092874),(1554,139104395583661),(1555,1139539913509036205),(1556,102816082665626),(1557,1116978479696125980),(1558,1117012564556595289),(1559,127005875372078),(1560,73450730043779953600913542),(1561,968374537145409671),(1562,8670987648018593210506),(1563,1058473471284658342),(1564,138553096110173),(1565,138554706436213),(1566,623991297499098549949783703596),(1567,9187519002281499877529),(1568,9298248963432396005392),(1569,16175194339),(1570,8486321992267675230262),(1571,1139544862251368620),(1572,8781708649256550097071),(1573,9003105602539030462620),(1574,8781442908838773792903),(1575,788210208870621318),(1576,96217066512527),(1577,6494042137350181625991),(1579,1135035763588415581),(1580,517972787932577842),(1581,1085496714558021774),(1582,1085496717980590253),(1583,1121530463741853863),(1584,76171514204273412018700455),(1585,8670969634721742692491),(1586,1103484724587069579),(1587,1067475718978773158),(1588,589330187723269991831885406374),(1589,544997684567400496),(1590,4464621031976145002543),(1591,134705611301043),(1592,139104396075228),(1593,914332989407846546),(1594,139104932954293),(1595,1121528814339752105),(1596,1004422028345139366),(1597,139104597450987),(1598,8191345281055680061597),(1599,486447590205251631),(1600,136904701575369),(1601,16979435613),(1602,1139544861982654621),(1603,517972787932479526),(1604,136353804386393),(1605,14362026009),(1606,106114617516192),(1607,134704335896755),(1608,14362542169),(1609,134702456807590),(1610,999899734469894294),(1611,8597218688323234226386),(1612,12953444525),(1613,1071953480082833547),(1614,1053939631262097546),(1616,15772401839),(1617,7969961806681882173575),(1618,76472675432724834878128272),(1619,1071984816164249742),(1620,128105386942614),(1621,15503966383),(1622,918845935957803149),(1623,106114953126033),(1624,66498483964537087903039633),(1625,63228025888797),(1626,106114214731921),(1627,16175055023),(1628,35738087718941),(1629,1080994218401956011),(1630,1697181528371671154694),(1631,9298276039463032750258),(1632,999919524135018579),(1633,32946327979816186408239144),(1634,8781699616766715854990),(1635,517972787999858726),(1636,72846562335905072721289382),(1637,69521425955105635021537414),(1638,12282093703),(1639,9187577558970112794791),(1640,788225054022451334),(1641,9187577558970112794774),(1642,74962256325246109491724454),(1643,71937580309209434941431950),(1645,76473450479738993033724076),(1646,255043154402203381366324805638),(1647,31133197554356918801719306),(1648,1121523862846480534),(1649,76171182144862937689718954),(1650,9150639029324163661929),(1651,9298249001915302977622),(1652,9003105606937009897652),(1653,981870491076845706),(1654,4243233067748024541226),(1655,75264524664626313816277137),(1656,1121529914053157045),(1657,132502896615595),(1658,4929185149688613447311567464358044),(1659,119857236893718),(1660,118209782366361),(1661,132506990764208),(1662,139104395952301),(1663,9298212957725321977899),(1664,1085498365570318505),(1665,130304678707373),(1666,16175054894),(1667,842273747646120104),(1668,1135041812513841332),(1669,9298249016208954138736),(1670,12953444521),(1671,8634058113479082852399),(1672,544999334170386488),(1673,129205167063215),(1674,1094498966211616915),(1675,1099011914909573335),(1676,8191345281054136311891),(1677,8191345281055143190685),(1678,8670969634171383144587),(1679,1085463728873414798),(1680,6899906541816393212043),(1681,869297544702091409),(1682,109413689245831),(1683,133603213631623),(1684,842273747176325270),(1685,842273747176317063),(1686,34155253799430815851380785),(1687,1135026965348057102),(1688,139104932831445),(1689,9298262511619103187123),(1690,8781474434036232470663),(1691,8670987630975357599883),(1692,76473708765688922161709233),(1693,76171182144862937689759914),(1694,999919527893614667),(1695,118209782366355),(1696,127005875388591),(1697,1040434330542112918),(1698,1810649),(1699,118209782268039),(1700,1085498367583584425),(1701,1085498367583723689),(1702,71939166783244619765596315),(1703,517946396499173398),(1704,76171366630310925731004551),(1705,1094495120404078731),(1706,100617059377302),(1707,102816082665619),(1708,14967038042),(1709,126456051392551),(1710,119857236893723),(1711,119857236893710),(1712,75264524642109965081100456),(1713,8120926233),(1714,1089954680828477532),(1715,66498447125093785481150608),(1716,837755298705260571),(1717,463901001410535441),(1718,130305751867434),(1719,9150620988537844391975),(1720,1085495069049110694),(1721,1094495120403939478),(1722,1094502817254269129),(1723,1094502817254269082),(1724,47832514355238),(1725,151044402599570505968350543878),(1726,8781447412438468468878),(1727,62126769537071),(1728,35738154885145),(1729,15503966254),(1730,265742617134940179),(1731,8670811988390934077609),(1732,1819518574713471015),(1733,118207768879242),(1734,1121528812863652044),(1735,222654258888719),(1736,3154296849),(1737,4612194984015730008111),(1738,594269253716565678909459382412),(1739,106114617442449),(1740,76171477274726775800135727),(1741,1099011913835569335),(1742,8744797145060078903469),(1743,1139544312495554741),(1744,8781442908838773768327),(1745,3154329617),(1746,981887535050621074),(1747,3099377292146630787089),(1748,222659493994568),(1749,1139547611097522381),(1750,601710797078850408706309669009),(1751,297140974715081595626671513649),(1752,98967926202513),(1753,224308761436232),(1754,8781708649257690808459),(1755,85770296107069),(1756,127005875183751),(1757,837770148085809267),(1758,9298276039463033053394),(1759,10847144907794660253719),(1760,1842038771873669164),(1761,1058466322579603590),(1762,102816284008587),(1763,842259452384067718),(1764,2535600816102142037683230346780724),(1765,8781708621766947094667),(1766,8781708649254805168267),(1767,4169342502613838889009),(1768,4612104892776360001542),(1769,36573105438660073663946796),(1770,6409466762208566914037605126602778),(1771,213858971246598),(1772,106114214764689),(1773,842273747645841542),(1774,1085466478122492072),(1775,132503232192687),(1776,1085498367852011693),(1777,72846562317888475188551850),(1778,8892402629446632841386),(1779,8966135553199758000274),(1780,1035927981732978822),(1781,1071953480082833423),(1782,213858702778378),(1783,8929206034052403609647),(1784,106114617417873),(1785,2312422503289754552858214825934866),(1786,626470506440751849264479862956),(1787,50033282474013),(1788,136904768585881),(1789,1121528812057993369),(1790,1139547609419579561),(1791,132506050896055),(1792,8117544790660069171340),(1793,139104933011676),(1794,563012080190840879),(1795,108807751488354105707266086),(1796,1121528814138876109),(1797,1085498366912831664),(1798,990912328102002771),(1799,544965794837422121),(1800,4611951761045328355370),(1801,2029367053930761338907),(1802,2176950012070290743302),(1803,1010195344037820853437998628902),(1804,481918149437308975),(1805,139104396075184),(1806,1010196553185014907750503055410),(1807,2515315931222764106895402796941352),(1808,1000292125991859179243174199336),(1809,139104597270728),(1810,265738769448411174),(1811,950361788171845811),(1812,1918673077040220094479),(1813,1089998668676251814),(1814,1094443435035164731),(1815,73451025250240728497700998),(1816,37782363281649782474809391),(1817,1085498367919120529),(1818,1071985917487882413),(1819,10134183995),(1820,100617260572810),(1821,139104933011613),(1822,1139547611030438069),(1823,1139543212647915689),(1824,1139544311555612853),(1825,91816201084998),(1826,139104396075057),(1827,136904701452441),(1828,123314861323729655803740198),(1829,2398310943704054120463),(1830,8929061901823508865193),(1831,1089973376687439911),(1832,344407132515148118647215148768832901570774),(1833,8781708622316568699019),(1834,1062978719843737770),(1835,16643727447),(1836,1135043460169924701),(1837,98409981984790),(1838,824241198402494478),(1839,1135043460169924696),(1840,68727262109756),(1841,12550815766),(1842,138554573144173),(1843,12214525966),(1844,1080932634408214575),(1845,12953510062),(1846,842269347921674374),(1847,1135009371148451898),(1848,9298262516566905512115),(1849,16643752023),(1850,102816216883354),(1851,68727597654103),(1852,6715317473099744206902),(1853,1085498367650635921),(1854,842257796472168470),(1855,8781492448434943303822),(1856,842272098110210202),(1857,1071953479478657070),(1858,160949132097950102775195287562),(1859,100059920670745),(1860,1135024762164027481),(1861,130845172359183),(1862,19646963250823611354791942),(1863,130304678666394),(1864,11678122006),(1865,1824007880018452495),(1866,119857237680263),(1867,7969754632302258978961),(1868,35737886334993),(1869,842267148361449518),(1870,14314966166514163875880),(1871,284752506234715910802440798214),(1872,601696894284350849942334996527),(1873,138555109884056),(1874,1121515068699803817),(1875,1139540463063883979),(1876,9298240005710627536944),(1877,9187564047073665196177),(1878,8781708637711678005421),(1879,824242854582960266),(1880,12214525975),(1881,58829979664395),(1882,71937580309205585711210639),(1883,106114953109676),(1884,8781442908838840901771),(1885,16912711773),(1886,138555109376087),(1887,1049431081818857606),(1888,8781474434036165386382),(1889,76170812696508426298990680),(1890,106115422855322),(1891,16712007772),(1892,596759038655937027062621462574),(1893,9187550532425552830630),(1894,98967926169768),(1895,128105185681579),(1896,132506990665904),(1897,1139543211641569480),(1898,1139543211104600221),(1899,3099395317540994605066),(1900,16107708569),(1901,8929278059757248929839),(1902,1085466478122467473),(1903,4243233079294842822703),(1904,257522661627163368079881732167),(1905,128650578813027),(1906,139096341807160),(1907,1117015316020772951),(1908,8781713157805120503947),(1909,76473745663672971284521112),(1910,134702188167317),(1911,981870491076804751),(1912,200662080110598),(1913,66524816048183),(1914,12483526678),(1915,15089999668772650590265),(1916,4612231017210392879133),(1917,648577174173253679),(1918,12282150951),(1919,131954348662941),(1920,3959660558),(1921,138542827659312),(1922,106114348081166),(1923,1089998115900416169),(1925,1089973926376144939),(1926,102158438020457321854566473),(1927,2250768515762013560846),(1928,66528238821432),(1929,14966014038),(1930,122609975386126),(1932,6107537434),(1933,14362787854),(1934,1135039063196926012),(1935,842273746907775115),(1936,16644243545),(1937,119859250954254),(1938,1139544862251368629),(1939,8228216246803560079508),(1940,3154427915),(1942,8855491099955487432747),(1943,6493974576207536177291),(1944,12953264273),(1945,100615582834774),(1946,10469728270),(1947,106114483200145),(1948,1117012566838542363),(1949,1116994972370542650),(1950,16644243548),(1951,16912179288),(1952,1135043455740772441),(1953,138553096110168),(1955,1117015313335664729),(1956,50583642456123),(1958,73450139590326015885500550),(1964,119859250430034),(1965,599232500034174211926862971030),(1967,8486502191235264340118),(1968,1135026965348319314),(1972,16174817425),(1973,14630215702),(1974,14631256086),(1978,1135043460170219672),(1979,1135040155125219384),(1981,1121527714358689959),(1984,12953395345),(1986,1139543212446720173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39ac1fc81071929 0x31aa1fcc38106ea 0x1fca375c5a31686 0xaf45d783011c6e) (w 0xdd43db85191106 0xc0471b87ea8ea3 0x146444182bd175e 0x1d4437583750f5e)) (q (w 0xcf41c080430f1a 0xd5459b46eb87f2 0x1fa23a8c1eb10aa 0xaf45d783011c6e) (w 0x96c3a8878d1106 0x1eb43fa83750bfa 0x14641c086eb0ffa 0x345a375c3f9067a))) (q (q (w 0x1bac3e947518c3a 0x19c43a884de8dd7 0x137e3c3835716ae 0x1d461bb817d1071) (w 0x137a41cc5230479 0x168c3da83810ea2 0x1bac40888091006 0xcf619e851907f2)) (q (w 0xcf619e8ca11cd5 0x39321c0cca10f19 0x284c39b43f98322 0x1bae6558e6a89bf) (w 0x107c265433d867a 0x21565c081948ea3 0x1e2250fc47f143d 0x270a59bc7b71e02)))) (q (q (q (w 0x2d0e20f8cf51282 0x2efa19ecdff0679 0x9244584b5791c2 0x9ec6c342499a72) (w 0xdd224dc49b107e 0x39ac24d86870492 0x93c17f4249867a 0x92434382c71086)) (q (w 0x94a124ce6b1126 0x324c623424f98d2 0x28a41c9424d849a 0x202424387e08937) (w 0x20fe44183748fc3 0x1ed2458c5191c82 0x32640ca47a98f52 0xdd412686869453))) (q (q (w 0x9241fc8a290326 0x232a124c33d1cd6 0x3284124424d8502 0x39ac65088b11cd6) (w 0x293c2934249867a 0x1da44b6850f01c6 0xcf623f8c2b0eda 0xc141c58197114d)) (q (w 0x236429648b188f6 0x11ec1ff838b0c16 0x3bf44534a4f88ee 0x9266ff8248977f) (w 0x92242acb7f10a9 0xb1469f42498dd6 0x2dfe2878a4e8dd7 0x2f4a62ac0911b95))))) (q (q (q (q (w 0x3d0440a876d0a9a 0x2bee57d84950e8a 0x42430c8447075d 0xebe2118b190592) (w 0x2112446c1091119 0x1ac0c14c69863e 0x70264ac0af0156 0x1a8c3e24c9f83aa)) (q (w 0x28f411e4cd98f92 0x1efc66c87c299eb 0x1d9c351876c99b3 0x1a8e18f876b0ee2) (w 0x1a8c57d4d8799b2 0x9246448cd91912 0x14645618cbe8d47 0xf7a49cc2c71272))) (q (q (w 0x2d7a351c6a31e9a 0x1f643b08c89869e 0x1a8c66cc7b90f4e 0x361c57d46a38492) (w 0x372e10483429b0f 0x2bec38482db1b91 0x1db43af861f1afe 0x12447a088150f16)) (q (w 0x1e346c38495091a 0x168c39b4dc98492 0x12347a088150ed2 0x361c32a8653092a) (w 0x32846e4473795f6 0x24e239bc2490e6e 0xc040718009129a 0x1a8c39b82c7075e)))) (q (q (q (w 0xebc1248cd8875f 0x27b45b6836e875f 0x1a8e2858db31b52 0x29cc18047378aa2) (w 0x187c40ac10708ee 0x29ce3e487c50f76 0x195418e8cc30bd5 0x35fc42282db07e2)) (q (w 0x11fc539826715f7 0x1e34248848d090e 0x361e4f686e699b3 0x29ce243847f14e5) (w 0x1f8266cc24919b1 0x33646858807102a 0x2056566847f075e 0x153430f85a3163d))) (q (q (w 0x1efc3e487c50f82 0x1fe46968c6a963f 0x123430f86cf07e2 0x168c38446cf8922) (w 0x1f743ef854d0e13 0x2034384880099b3 0x18241508cf88e13 0x41c23b83ff0e12)) (q (w 0x11fc57086cf19b2 0x41c5bf46cf890e 0x203c74488050e13 0x328458f86cf0ffa) (w 0x1b3e246847f0492 0x11dc3ff83ff157d 0x201c3f08ca1020e 0x205436787f71a16)))))) (q (q (q (q (q (w 0x1b3e1d78acd08fe 0x24e40a481511e85 0x22cc79984870012 0x1f861d786cf07be) (w 0x99c248848d15f5 0xdb41a787b2900f 0x1eb2406c6530c3e 0x3b0c702866d18da)) (q (w 0x1ee42fe8d7f0a16 0x1f84367878d0492 0x168c0e68c6a8cdb 0x1f243e0832111e6) (w 0x2b8435343218f7e 0x29a41fa827104da 0xc8476187a70a16 0x44c174866d1942))) (q (q (w 0xebc3f086cf0bfa 0x52c58043218492 0x241d08f2d0796 0x97455386a31616) (w 0x13543c187ed04c2 0x26345348ae106da 0xd3c2fe850b130e 0x19b6174878d0f62)) (q (w 0x232c0bc80911e5d 0x1fb412d8aa70012 0x263453484d50f06 0x1ec4336850b130e) (w 0x92419087c31016 0xc8636787e1075e 0x22140d1813f0d11 0x136c1f888a7096a)))) (q (q (q (w 0x1e9400487bd0092 0x1e3440387bf0f92 0xffc58c8491091a 0x11dc20f847b0716) (w 0x11fc24387cb020e 0xebc3f086cf0642 0x136c48d413f8492 0x1eb43f487f5069e)) (q (w 0x11fc23d838b177e 0x1f6424387cb020e 0x107c09f8ca10f72 0x121c3e5810708ee) (w 0x1f84367832108fe 0x20a209fc249075e 0xdac10f83d90336 0x194c31586750a56))) (q (q (w 0x1e344ac8e610c9e 0xd3c3fb8491091a 0x149a0cdc4db0f62 0x398432786750af6) (w 0x66c65087ff12b2 0x1ec43f6834f09b6 0x4fc3e1880b0fee 0x11ec1ff841f0716)) (q (w 0x121c3e5810708ee 0x1f84367832108fe 0x2209fc249075e 0x1a020afca6302be) (w 0x187426a8c6d0b42 0x1db20cdc8210a16 0xc863ac87651966 0x1dfc3f48cb30ff1))))) (q (q (q (q (w 0x19b66ed8340875f 0x3c7c276803f14a9 0x37474b8184807f 0x1eb440b87e881bb) (w 0xc7418c8cc28d9f 0x35fc4228c6d07e2 0x1f3c0cd848d0922 0x3640bc811c8337)) (q (w 0x121c23b87ca8fc3 0x66c3c6480788fe 0x66e124813f0f72 0x20564c18c9f0155) (w 0x1f4a4c1c45d0f95 0x1a6c442419b8336 0xfec04783f509ae 0x884635469b8a16))) (q (q (w 0x1b9c583869906de 0x208418e83190876 0x343674acd91e6 0x1eb43f4884b0d36) (w 0x142c1f883f5159a 0x38c08385388d37 0x3cec40b8c2c8a73 0x58257dc0e3020e)) (q (w 0x2efc3d687e9027a 0x201c23d83ff0716 0x11fc24387cb15f6 0x1f3a0b0c0490d36) (w 0x142c1f883f5159a 0x1db428789608d37 0xf2c1ff841f0ed2 0x5cc26784cd0776)))) (q (q (q (w 0x41c29c8f3b09ea 0x11fc4588b0181c6 0x1f3c24387cb092a 0x9243dc81610d36) (w 0x36d20b0cb510462 0x4fa34dc5db040e 0x2b3209fc19b02c2 0x58628583f107ea)) (q (w 0x121c3e58b251161 0x1ee43e7816108fe 0x4fe09f81290492 0x1f2c00481091161) (w 0x1ee40b0847f090e 0x4fe09f82490f9e 0x5862858a3f0f79 0x2214006869f01f9))) (q (q (w 0x1dec78c8b9502e6 0x13d426640fd8fb6 0x1a741fb808e8337 0x3c434b868f0dce) (w 0xd2c39c408f801a 0xc7c5af8b6b0cba 0xdbc3c783708d3b 0xff204fc09f07ee)) (q (w 0x4fc3e94085810a 0x2ec48a413f8fae 0x1e3e1648ad28d3f 0x22c62858a1f0969) (w 0x22c250fc5db18a9 0xc0251fc17301c6 0x5b2566c0cb01a2 0x191c02c8ad3889e))))))) (q (q (q (q (q (q (w 0x19f41a1834105ca 0x2c7e2858f3f09aa 0x10ac1c2843d1995 0x2efe569864696ff) (w 0x37bc2438b7d0a15 0x30b65008b510f1a 0x142c34b838d17f9 0x2cc407b80f11666)) (q (w 0x1efc3e287bb090e 0x3c41c686dc97fb 0x31565988b3301ee 0x12bc0f085a10b0d) (w 0x59c0ba83430cfe 0x263462a880f1002 0x142c26c84d709aa 0x3c41d186dc9003))) (q (q (w 0x1fe45988b3301ee 0x142c26c84d71002 0x2e6e0f08b9a9003 0x1f9c28783430cfe) (w 0x20043ee87e30fbe 0x2006285898d09aa 0x181c20783dd0d91 0x339c1ac8a050cde)) (q (w 0x1b263f187e51d12 0xd0c0c88b9b1821 0x136c36447e59e3e 0x1f7c28787e51d12) (w 0x123424887dd0fc6 0x1e345fe8801090e 0x57c024832705d2 0x2b20afca010492)))) (q (q (q (w 0x29940af480182f2 0x1e120afc7cd185a 0x125409883210e12 0x2df42858a3f08fe) (w 0xc863c683af1db6 0xc821d7c185023d 0x1c260af8dcb16a2 0x1f245bec50f0fc9)) (q (w 0x2e6e3df87c50f82 0x1f9628787e50fb1 0x1ac0c88bbf0cf9 0x315c3a78bbf9e3e) (w 0x2efc3a94bfd89aa 0x2efc3a64c2d901e 0x2ff461687e50ffa 0x263426a8b9b016a))) (q (q (w 0x1f96124878d0a16 0x2e6c3af866914e5 0x41c7904b9b892a 0x293e23f850f149e) (w 0x315c402861f0e4d 0x124424685e1149e 0x1d3c4008768949f 0xae460885ef16fa)) (q (w 0xd0c1a0805900be 0x2d424a8a4f0d0e 0x110c21f816c9003 0x1ac08384770856) (w 0x1c3a9876d00d7 0x1d14035874c949f 0x2e6c05a8a4f1002 0x1e343f2847f092a))))) (q (q (q (q (w 0x57c003813f0492 0x24468f406b8e12 0x9540d58ddc8fcb 0x38c0bb808304b2) (w 0xe141cf48018bae 0x200423b847b0856 0x1c09f8b1f08fe 0x1ac1018d2102be)) (q (w 0x29cc3af406b8e12 0xe4055415f892a 0x4fc4e4806a8e13 0x3be2035c7cd1402) (w 0x20063f9877d1872 0x1f743ef850f0d91 0x142c243848d0922 0x1bac00446c99872))) (q (q (w 0x293e2048c588fbf 0x1f22035c06b0cd9 0xdb2539c7c512ae 0x203c61e83710436) (w 0x263432e865b09b2 0x1cda539ca730a16 0x255c5708657063a 0x59c42547378c3e)) (q (w 0x884257833682cf 0x143c63f8589145a 0x1f243fe8319063a 0x33fc4078a7318ae) (w 0x142c26c898d0f6e 0x2c7e40b87a494e7 0x2eec5bec0e31ed9 0x1b3e07186ce9737)))) (q (q (q (w 0x2e6e03580071735 0x1fe422f8cdf08b9 0x2dfc5d44bbf9662 0x2ff64e4813e96ff) (w 0x1ecc616c08f1095 0x142c26c84d718aa 0x1eb261ec2310092 0x13645df8c3d185a)) (q (w 0x8c4024850b09ae 0x1d725dfc7cb090e 0x41c58f88170816 0x175c0038b7f01c6) (w 0xc7474c440b977e 0x102c57d8b7e963f 0x4fc0358bbf000e 0x27a205cb9b0492))) (q (q (w 0x1d5c69784d709b2 0x263428587c90f6e 0x1fd4132884c813f 0x441fe87bf0f5a) (w 0x1abc37f84010722 0x1f2c22f845d0746 0x1d5e49e884c8803 0x1e9a49ecea10f81)) (q (w 0x1e343e585fd02ce 0x267440241678f9e 0xce4257890c9737 0x2e6a257c4d503d6) (w 0x1dc408383010542 0x136426b87c90d3a 0x243625787d08d3b 0x1a745be83010542)))))) (q (q (q (q (q (w 0x1e344c6850b0f4e 0xdc234ec24900d6 0x1b945b6836f1dee 0x2b844ac83bd0dce) (w 0x22c609e88b0877b 0x2e6e45884db1735 0x1e9c5cd890d1161 0x59c57d83010542)) (q (w 0x2436035878d0816 0x1ff418082a1095d 0x1a743d687f50d9e 0x59c486898d0a16) (w 0x59e035878d0816 0x59a205c5091161 0x31c20b3c13f196e 0x263428587b709aa))) (q (q (w 0x194c5b68370895f 0x25641ea87270dca 0x124424684db15c2 0x1edc2dc85748d3b) (w 0x201c23d83ff0d3a 0x12bc23f87a915f6 0x174c2bc85e10f4a 0x12be124878d027e)) (q (w 0x1f2c26d8afb1161 0x59c257898d090e 0x218a257c7d900d6 0x142c26a88fd12c6) (w 0x11ec51c839e8aeb 0x11fc24387cb15f6 0x174c25785b90aea 0x32840358167027e)))) (q (q (q (w 0x268c5d4416782ce 0x3acc62a44af8212 0x135c3ea84090fa2 0x1a763e5850b09b2) (w 0xe8c44286df1605 0x1a743fc889f1666 0x142c26c84d70f96 0x1a7425780088d3b)) (q (w 0x3d6c40344af82ce 0x121c3e58afb08f6 0x1ae03584af08fe 0x2416489a30c35) (w 0x59c0358519095f 0x59e3228cda80d7 0x4fa035cbfd00d5 0x3622035c06b196e))) (q (q (w 0x6ac129469d8dca 0x305a367c5d704fe 0x1ac3e647f98b7a 0x238c2488e3080d7) (w 0xd3c39b8a6915c2 0x1a8c37c8f0c913f 0x1384570826116da 0x1a8e243850b14d2)) (q (w 0x195c63f83691071 0x19fc30e85a11e22 0x20e60f584870cfa 0xc6418e825d16b9) (w 0xdb41b78e19066e 0x15d43f581eb1072 0x142c26a86a30fe6 0x341424385fd0f56))))) (q (q (q (q (w 0x1fa43de82e90f96 0x194c6d486729073 0x29a4570836d16da 0x2f52329c491069e) (w 0x19b2458c067000e 0x135468c490d96a2 0x261c28586050eee 0x1efc3e0850f12c7)) (q (w 0x116a51cc2490f8a 0x31f432b83ff0a42 0x142c4b1877709aa 0x1f1430f87bb130e) (w 0x4fc51c85d314a6 0x1f1430f87bf00d6 0x2afc3e049638492 0x11dc1ff89c90f7e))) (q (q (w 0x12543dd875f020e 0x187c4b1847f090e 0x4fc12487c50f92 0x1f8c39b87e692c7) (w 0xd0a3f3c45d0fba 0x25740048a3980ce 0x142c26a84cd099e 0x2316462865696bb)) (q (w 0xd0a5aecb5d00d5 0x1c22336c66d1162 0x1d4c6b287098522 0x1c247a048b1832a) (w 0x182446d81951882 0xffc26a80b51162 0xa8415c84d3099e 0x7f4033805900be)))) (q (q (q (w 0x2d7409f83430682 0x19b43ef806b12c6 0x2d6486806b0f1a 0x15d426a89290f81) (w 0x15d63df87c50a16 0x143c3b4810701b9 0xa844558d070c16 0x37623f83410c8a)) (q (w 0x1f5406e803f0e89 0x133c1ff843f09ea 0x125423f824909a6 0x19b43ef8a391392) (w 0x4fc05a806b16ba 0xe2413f8d00807f 0x3762108008816b 0x1f0422d83cb0f96))) (q (q (w 0xffc302850f0a42 0x195c26a84cd099e 0x1f240af861f0a16 0x2eea0afc7bf0f8a) (w 0xffc3c687e701c6 0x19b618f8f768a43 0x1dc43b3889f0ed9 0x2eec083866d0eba)) (q (w 0x1ac0af80070a42 0x1486124803f0f1a 0x19b667f890b1009 0x2b8471847098e6e) (w 0x1d763d687fd14d2 0x1c243d986a3101d 0x1f2c22d83a30eba 0xeec29080dd0a16)))))))) (q (q (q (q (q (q (q (w 0x135426684cf07fe 0x57c3c684ab0a16 0x3760358249007e 0xe8c3ae87370fa9) (w 0x13341ff845b0fb2 0x1e343e5850b09aa 0x133c2108dc28a43 0x3742908981099a)) (q (w 0x924035803f02be 0x1ecc55f87ae81bb 0x2034339834f0f5a 0x11ec3278b0c8a43) (w 0x1dc428781070c0a 0x14843fe880f100a 0x134c26783ff09aa 0x227c3d7470988fe))) (q (q (w 0x1eca3f3c6050a1e 0x1f9c3ae46538ca6 0x124440685210ca6 0x1ff4336880e8a43) (w 0x238c1a78f3a8cdb 0x133440384d5020e 0x19b4329852107fe 0x1f2c24a87090776)) (q (w 0x370c2694653890e 0x11fc24387cb111a 0x1f64406866e8cdb 0x165c26785a109aa) (w 0x194c00483cb0ba6 0x11fc24387cb111a 0x57c3c6851b01ba 0x92409f806b007e)))) (q (q (q (w 0x1e9a06ec13f196e 0x194e12d815f94d2 0x175c030806704aa 0x1db449487688e13) (w 0x41c4c1475d8ece 0x268c5dd47b381c6 0xc7c3ae87b30fcf 0x13542668a7d07fe)) (q (w 0x59c03585750a16 0xfc09f80dd0a36 0x2c043a245758492 0x22340048bbb020e) (w 0x13d429c475d88fe 0x121c3e584cd100e 0x143c32786048f67 0x1d143b68769067a))) (q (q (w 0x1f2a19ec4951e76 0x15d424384950eba 0x32dc03580dd007e 0x24e4004403f827e) (w 0x1ee435187a681bb 0x1e343e584ab0fb2 0x1f6438487b88aeb 0x92409f80dd0012)) (q (w 0x109420f80dd0aea 0x17f412484cd099e 0x270a06ec06b007e 0x19b429c851909de) (w 0x121c3e5841f08ee 0xfc500850b08fe 0x37606e84d500d6 0xc0429cc6db0cf9))))) (q (q (q (q (w 0x117407184cd0aeb 0x13341ff841f0f96 0x133420f87cb090e 0x193e035803f01ba) (w 0x121c3e5841f0f65 0x280432784d50a16 0xfe035803f01ba 0xf62b6803d0771)) (q (w 0x121c6f78b2508ed 0x30e43c6850b08fe 0x3d0a035c1290292 0x1f8a06ec009028a) (w 0x21c43dd87db0d92 0xba43ef80dd090e 0x376193803f0492 0xc843de88010fdd))) (q (q (w 0x1c0a4806b085a 0x1ae01f824901ba 0x121c4038afb0f95 0x1fbc39b87f281bb) (w 0xc8653987bd0fd2 0x3743e58afb0fcd 0x1ac3c68321090e 0x32dc09f85e10492)) (q (w 0x13a43bb406b827e 0x261c3c040dd8f92 0x228419b81eb19fe 0xc86737850b01ba) (w 0x2312216c14b17fd 0x21440418b370c3e 0x7340f0821504aa 0xcdc1b682d504b6)))) (q (q (q (w 0x374450833506de 0x1e342eb8e6f0a16 0x2405981470642 0x276c09482e9085a) (w 0x1f0445e87768167 0xcda06ec7a50f92 0x14843db8cff1142 0x61450b40dd81ba)) (q (w 0xcf406e878d0fca 0x4a4592880707fe 0x18c24387cb08fe 0x2234004814b0492) (w 0x2cc23f84870f96 0x4fc124806b13b6 0x2142035cbfd007e 0x31543bf40b3842a))) (q (q (w 0x135c26e87850ef6 0x1bd41e0858881bb 0x3c4047868f11a2 0x5cc0ba84e301ee) (w 0x1fac3be87db0a1e 0xf6c06e87e90fde 0x2c945bf408f8a16 0xc7418c808f01bb)) (q (w 0x58428584d514fa 0x2409480490292 0x1ae035803f0492 0x1ac2e988e90011) (w 0x2b3428d803f027e 0x2ec25a406b807e 0x1dec07e84dd02e6 0x52406e808f8fb6)))))) (q (q (q (q (q (w 0xfc09482e90012 0x12442468495090e 0x11dc04740dd80d6 0x37406580d3028a) (w 0x11fc01f812905d2 0x12442468495090e 0x1ae01f89db00d6 0x2eea047c1871acd)) (q (w 0x2b3465b8129164a 0x1ae09f806b007e 0x2406ec0631085 0x1ac01f895301a6) (w 0x1d5c68740fd8a32 0xc1440a8bf70f4e 0x1004071893d0f1a 0x379c024805700ba))) (q (q (w 0x3c6428c85e10012 0x20e428584d70252 0x2b343e584870f1a 0xfc09f8249196e) (w 0xc0a0b0c0fd00d6 0x27c59282a1102a 0x1743db8cff0672 0x4a4004898d00ae)) (q (w 0x14e45d4409f8f1a 0x142c26a8b250602 0x3f43e6809f0252 0x27e0b08249007e) (w 0x58457d840b0f4d 0x27e04f80fd0f9a 0x1ac04f8007095d 0x27e09f8cb70a32)))) (q (q (q (w 0x2207ec0d11a29 0x15d20b0c487085a 0x132c1ff845d01c6 0x142c26a800900ca) (w 0xfc04f8161090e 0x32e43af41618f96 0x142c24a8f3b1856 0x35d42fd810704b6)) (q (w 0x13c42768677124a 0x52c2658b4309aa 0x345c4a9800900ca 0x4fc1248161083e) (w 0x1ac28c809f01fa 0x13ea01fcbfd007e 0x103474f40659282 0x27e01f87d680d7))) (q (q (w 0x35ca0b0c34f1c59 0x8446e42498212 0xc860a6816c8607 0x2aea19ec35f0ee9) (w 0x2892200c1ff0b86 0x80c1a3440b800a 0x10b643b8194881b 0x186a257c0df02d9)) (q (w 0x148616484e38846 0x14e6003815117a9 0x132a2bac1091755 0xf9453343c7878e) (w 0xec41cf45c3870e 0xf1e1e3895a8c9f 0x102336cc810711 0x1062fc83b903b2))))) (q (q (q (q (w 0x204a364c2290101 0x157c4d646db9772 0x35c40e98c768e13 0x37a39bcd610abe) (w 0x16e44e940c98192 0x1d5e46f87928e8b 0x1e8c3ce88bd0ee5 0xa6614c87ea8ebb)) (q (w 0x27d23b6cefb0fa1 0xe1427d477b82b2 0x18dc4d7477d8706 0x135409e877a8f67) (w 0xb2400447bb869e 0xfa403247df8126 0x1ee2032ca5b0a2e 0x2f343f847bb8f76))) (q (q (w 0x1eec3de834f14d6 0x24547a447e389aa 0x3c6407783a9091a 0x1f9e09e8817131a) (w 0x1f9c3ca80431d91 0x17542fe84530fae 0x3d22021c4d5064e 0x14644a089c307fe)) (q (w 0x1e32021c4d50086 0x96c14982830eda 0x1cac3428a3e8edb 0x13ec09e84d50eda) (w 0x10c4af85191282 0xfa44e840438fc6 0x263478c8af68edb 0x1864150833900aa)))) (q (q (q (w 0x10bc21f844b137e 0x1df426a876d09f6 0x10c032813d0af2 0xf8c71a872a80ab) (w 0x2c542188a10885f 0x3c641aa83a91e92 0x4f42fe877b131a 0x135402a864d0bc2)) (q (w 0x2622021c0430af2 0x292a02ac005019a 0x10c3e6477b8526 0x5ec79e40438fb2) (w 0x13fc3f1c4d506ee 0x18523f3c7cd0f76 0x232a400c6610a62 0x14ce29981951e6e))) (q (q (w 0x14ca1bdc92d06f5 0x10c27f86650c6e 0x1f643e687e70f76 0xe6442440439a8a) (w 0x1eee33b85f28a67 0x1de448a80bb12d9 0x142c78c83a90862 0x17f426a813d1e92)) (q (w 0x201e14282568fcf 0x3d223f3c4530fcd 0x142c78c848d0d3e 0x28ac09e83a11eda) (w 0x17f426a84530fae 0x1f9e3f383270086 0x47a406c6851c65 0x1f32409c0d90202))))))) (q (q (q (q (q (q (w 0xe0c58247e78fce 0x20e618c8690902b 0x2032424c10b1505 0x65c016480d8b72) (w 0x10c41387e690a3 0x1f9e77f83768087 0x1f0a43bcdf11195 0x2d4c1b84847908e)) (q (w 0x10e6a28042911b 0x227e4bb82c71331 0x1e9a458cdb70fb1 0x27c418048c58086) (w 0x242e524866e91bf 0x24a63a681a10e81 0x3522496c2c11825 0x298c59a49398baa))) (q (q (w 0x258e0828a5c927b 0x9bc24684911b4d 0x23bc4c6835906ba 0x1f5c3ca874714d6) (w 0x12d24f8c7b913b7 0xe6c082847907fe 0x4a40a481450012 0x24b41a0414589aa)) (q (w 0x13544f8492d8686 0x28460db8a7a93eb 0x231450889f50fb1 0x313449649f592be) (w 0x11fc0a28a17927a 0x13543ec8f3d131a 0x28960dc8b70828b 0x289449ec8711279)))) (q (q (q (w 0x23142ea89f5050a 0x1f624fac7cd09fe 0x4dc20949f193e2 0xd6451f83bd16ca) (w 0x23bc037848d0922 0x1e5479e850b06da 0x114c3eb87d1158e 0x26ca1dec78d0bfa)) (q (w 0x27d41de441387fe 0x26ce3ec87b909aa 0x27d60dd810b1269 0x210c50080631b8d) (w 0x26cc51cc9f5144b 0x1f344af88c509fe 0x1df45c984fa9367 0x26cc28c89410bae))) (q (q (w 0x1f641de87b89497 0x146452dc89f077b 0x10c26a8a4b0f4e 0x292e4d985191282) (w 0x2e3427d8ddf0e55 0x14644a085d7118a 0xada395ca4b1366 0x14b45f88e130022)) (q (w 0xffc4ac857b0afe 0xea458a8b63132e 0x3ca451f850b08fe 0x1f443e787951ab6) (w 0x19342fe87d90f72 0x275c3b0457b8f1a 0x96c2bfc7b90f2a 0x15ec342806f0bee))))) (q (q (q (q (w 0xf4c3be804309aa 0x250452584fb07d2 0x15ee39589b30a32 0x254c46f8ac515d9) (w 0x1cac462857b058e 0x1f344d985191496 0x22dc16081948af7 0x1cae2ea8d4b1792)) (q (w 0x1e345fb88350969 0xffc1ba825b0526 0x1cac28c89411386 0x15ec44984d5118a) (w 0x20d642e87608e57 0x1e345fb89b38f2a 0x13fc449877b12ce 0x257c3d38b570af6))) (q (q (w 0x15ec02188930e56 0x1cc3ca457b8f9a 0x1ee4395c7d70fa6 0x23bc12d81448ef7) (w 0x1ee43eb879513b6 0x28442ee84d50fb2 0x13541de41458f4e 0x28e402184ff028a)) (q (w 0x51602184ff0f4e 0x9621dec46f1269 0x151c01085671826 0x17741cd81b908f2) (w 0x16124afcae3127a 0x276e3ec87d11492 0xd04508c1290969 0x13544af83ff0c26)))) (q (q (q (w 0x17740d78eca92bf 0x1e9c4e7895e947f 0x6e42a4495f89aa 0x24f40dcc5dd0736) (w 0x51402187a712be 0x2f1c3b0495f89fe 0x292e3dc87d30f2a 0x12845128a5d8f1a)) (q (w 0x29cc4fa8a5c94e7 0x1e9c4f38a738942 0x15ec27f814512be 0x21c41a049e78086) (w 0xd0426a8a109507 0x2b362508a4a957f 0x279c1ff8613157d 0x292a4f3c0430f4e))) (q (q (w 0x18343324a25944a 0x28944fa8a4a95db 0x1e9c4f3806f0f1a 0x10c2bd84ff12be) (w 0xd0c0f089da93cf 0x6540e289ec944b 0x2428981fd0e32 0x21c45c18343144a)) (q (w 0x258c3ec851f0bfa 0x1f645c68a4b1236 0x1e343e987d10f72 0x258e3d384d51472) (w 0x2cd2487c90f0329 0x184455f4a2590e2 0x1994013847907fe 0x28943d3839b0a92)))))) (q (q (q (q (q (w 0x258c342897d121e 0x254a4b1c7a7171a 0x258a512c2c711be 0x257c4f387a714e6) (w 0x15ec27f8043028a 0x15ec27f87e70f9a 0x5e404989b6828b 0x24f46938f3d13e2)) (q (w 0x10c27f87a709aa 0x14644a084fb07d6 0x1e9c26a8a5b028a 0x10c0a285191282) (w 0x220c1bc8f3c87d7 0x12d409483410582 0x356c709879486f3 0xd0c1a081e10542))) (q (q (w 0x227c3c684b50252 0x13543d383eb06f2 0x270c1ff84ff0086 0x1f340a285191282) (w 0xfd458a850a86f3 0xfae3ec8a490fa6 0x265c3f3c6110cc9 0x17f426a83ea92bf)) (q (w 0x13ec1e983790c9a 0x15ec0a285191282 0xde612d8c08828b 0xf8c44843eb91de) (w 0xfac3ca457b87d2 0x30221f5c7d70f72 0x186416083eb1106 0x13ec21f844b1b36)))) (q (q (q (w 0x51410285db0af6 0xc4449943eb918a 0x10fc22289969267 0x258c3b684fa92c7) (w 0x26de0a280650efa 0x1e5e17a879705e5 0x1e5c3ad8b590a15 0x1d5c488479796a6)) (q (w 0x1e5e3cb87bf0f26 0x10fc22586190542 0x26dc037876d09f6 0x1df41f584d50f1a) (w 0x27424dbc14500ca 0xddc0b183430b1e 0x26dc3b684fb1282 0x1943be88c509fe))) (q (q (w 0x164c4e1476d828a 0x4a425a833f07fe 0x48a4dbc4d50682 0x362c0198ca302ca) (w 0x8240ff8991032a 0xb044cb86130b3a 0x35bc2f487f682cb 0x11fc3c682f317e6)) (q (w 0xa843cb8165158e 0x1a1c4db84d50f1a 0xf8c3dc89630f2a 0x13fc4b184fb07d2) (w 0x514032877d118a 0x3cf20b2c3eb0eda 0x13540b2876d80de 0x59627f87e307d6))))) (q (q (q (q (w 0x166c104894b07bd 0x164e2c988428f2f 0x227c1f483e30f2e 0x1943be896309f6) (w 0x112c6cd4843828a 0x11bc1ef489f887e 0x26646cd8843136f 0xb1c0a28065113e)) (q (w 0x59646283eb02ca 0x356c1f5c2670479 0x7843dc87d31087 0x1994306859d13a3) (w 0x6843cf49e7932e 0x2b344f349f18fee 0x2bb44cb49e78f1a 0x5944e489e69473))) (q (q (w 0x23142bd83e307d2 0x1df4032896309f6 0xdec0ca49e7828a 0xcfc1a081ff02c6) (w 0x273c332895f0c6e 0x13fc26a89e7118a 0x514032877d02ca 0x112e225866492bf)) (q (w 0x15ec4f3c4fb152a 0xda407482f69493 0x356c2bf8761179a 0x13543ec87b90f2a) (w 0x2b8c67782948aff 0x2a542318ead07d2 0x1e342bf86851626 0x1e9c3be8a4900de)))) (q (q (q (w 0x5140b2806512be 0x27443c642958086 0xfa41f1857b0b36 0x10c3d3829513ce) (w 0x1a140a2806502ca 0x2a6c1bd429592be 0x199431b8c6f032a 0x165c756850b08fe)) (q (w 0x23144f383e907c6 0x13544af8685052a 0x514032816509fe 0xdee2e9842e852b) (w 0x2c64085852f0b39 0x2892217c3df1472 0x1df4343842f0b26 0x227c27d83e307d2))) (q (q (w 0x5140b28065052a 0x194342879680cb 0x227c27d83e907c6 0x1f3414a8145118a) (w 0x516406806e80cb 0x59624680ef1be5 0x142c0b98f190752 0x1f5c3bc8131052b)) (q (w 0x13542fe84530f9a 0x13ee64d884e885f 0x24ca217c42f0f29 0x1f3c2a687951ab6) (w 0xdc227fc7d70fa6 0x27943e9437986f2 0x32ac3c687d700e6 0x1c341b6452f8f2a))))))))) (q (q (q (q (q (q (q (q (w 0x356c477826104ba 0x32dc3c687d7158e 0x10bc0ae86690086 0x24f2021c0650a5e) (w 0x13fc79e878d0a66 0x28ac27c84d50086 0x14bc032842f118a 0x232a021c7b90f2a)) (q (w 0xee44968a170ada 0x127c01a825b0252 0x1e5479e88ef052a 0x17f422987cd0fae) (w 0x28ac342893d0732 0x194462842f0086 0x10c26a876d09aa 0x1f8c21740438f72))) (q (q (w 0x32bc1ba40438086 0x112a14ac3770302 0x10c3198bc1088a 0x2ba40ca442f80ca) (w 0x10c71d842e8897 0x374500404380ca 0x135467c8f3c81bb 0x10be02188c5058e)) (q (w 0xb1c6cd88df104d 0x10c21788c50c66 0x30ec3eb404380ca 0x10be6aa8d2880cb) (w 0x1c2227fc0211a69 0x1d0c3c8452f8baa 0x15fe0158d248af7 0x6522c9cd5b05f1)))) (q (q (q (w 0x18d4332459b8f66 0x1f744d5879a8b3b 0x1dfc1ab87ac8e13 0x1c3601181c286af) (w 0x1d0e60c8b8b04a9 0x1db60b988171ad1 0x1a2a3bec1971c0d 0x84205468b8baa)) (q (w 0x123c24986e68817 0x35fc12d8c2e8f2f 0x324c33247b386de 0xaee15d8d3e8fc7) (w 0x203605580770305 0x1a5a44fcbcb0ae5 0x14142ba48c581ca 0x237e2eb8b768aeb))) (q (q (w 0x24ce21980bf0db9 0x2ec24afc1c90479 0x2dc02880130392 0x5dc0ba8241047e) (w 0x17544b249e785b6 0x203640680ae92cb 0x285e4ea822b12c9 0x6a2512c1d114a1)) (q (w 0x279c1b74a3992be 0x26e418249e786e2 0x128423d86670762 0x46c06f4a4980de) (w 0x5b40b5844905c6 0x1c1a1834100b2 0x7ac19c4a4b8292 0x17047538e3494a3))))) (q (q (q (q (w 0x24473f4a5b8d0a 0x2a6e13c88ca94e7 0x33c1e74abf84ee 0x394c12c40cf829e) (w 0x80c17d8d0704a6 0x6d46ed4acd8bb6 0x1f22574c3050602 0x6dc2a44aed8c3e)) (q (w 0x2bee0a7850695ef 0x12e2580ca950ccd 0x76c2fb4b058812 0x143c4014b0d8be6) (w 0x2cd613f878c9633 0xf3259bcef10b6d 0x316c0ca43cd87c6 0x83c03385389687))) (q (q (w 0x1d5e5a987568a73 0x19825a9c2ad05f1 0x14e41064b57992e 0x269c50b8194841b) (w 0x1e4229cc9af0c7e 0x246648c87ad17de 0x1eaa4d7c4090969 0x112a3b6ccf70eda)) (q (w 0x302a225cac51672 0x266a5acc5d704f2 0x19fa4cdc6070542 0x14a21bdc5c706f6) (w 0x2d763ea850f1c9e 0x143c5ae8b591335 0x15a41c4837b0fa2 0x6543e786670a96)))) (q (q (q (w 0x18f430e8ac51672 0x14e422586330faa 0xab4510860686f7 0x13b2225c37b0f2a) (w 0x3c2c2c2499b90d6 0x112c3d3867f0b42 0x28863ea837b0c7e 0x2d640ca856b0f75)) (q (w 0x152c33347bb8c7e 0x1e346ad852916bb 0x112c3d387cf0f76 0x28843ea837b0a72) (w 0x440278e8c8f77 0x2fc42c4823d190e 0x2adc3c681e11ab6 0xabc15287bb0bae))) (q (q (w 0x1f3c30e863f0c0e 0x14e41bd87b90f2a 0x19943ea844b0f4e 0x1f3c41387d50a1e) (w 0x266c1e6444b8a72 0x16e42cb806711fa 0x112c3e888f50ba6 0xf8c5f383888f77)) (q (w 0x165c3dd863d0cfe 0x112c3e885d30b72 0x1eec573851a8f77 0x14e422587d10b72) (w 0x14e605588ca8897 0x2a823ddc3710f71 0xe3429348fd8356 0x288656387b89337)))))) (q (q (q (q (q (w 0x2dc63eb88ef0f29 0x1e525bbc99f0f29 0x220c12b4b8b855a 0x7dc3c64b938d0a) (w 0x254c4ae8de69737 0x23a44bf495d858e 0x2f840ca4bab8686 0xc601880b09763)) (q (w 0x199a5dcc13115b5 0x382565c3051596 0x14c4330444d889a 0x7dc13a8c088a63) (w 0x2eee03784a684eb 0x344a5dfc5a30ce1 0x1c341294bcb8456 0x2a64413470d84aa))) (q (q (w 0x4b60968b4a97ab 0x1a4a5a5c0d5059d 0xbdc16b8be78172 0x9c4136836d05e6) (w 0xb5c3494bf386e2 0x8142ed83788d27 0x16fc1e2889086f3 0x18742d0848a9123)) (q (w 0x2ff64b5867a8917 0xdc2609c2eb1c0d 0x196a615c5f704b6 0x34c2134c2d862a) (w 0x5d2213c43f0982 0x13c36e443f8106 0x4cc4df80bb0862 0x5cc0ba800d1e32)))) (q (q (q (w 0x4ce28583a9025e 0x233a260c3d50781 0xcdc026800d03ce 0x1b9a617c17302ea) (w 0x19d261dc481090a 0x187c3374675869e 0x9ac1378838987b 0x221241cc36f06da)) (q (w 0x25fa620c3f307ee 0x31cc2664c558a2e 0x17412844cb8996 0x316608182fb1746) (w 0x326c12c8091053d 0x1ed418887a498b7 0x1fb409e87b098df 0x3206156833898e7))) (q (q (w 0x112a649c27f171d 0x10ec3164c9f9276 0x18b61a786750ce2 0x23d466d82231c35) (w 0xcd41a486909947 0x3a7265cc1711bda 0x32e40b982f51bae 0x3a440b4cb99262)) (q (w 0xd601a81229987 0x20b2665ce3f1c35 0x8142ed825503a6 0x19f44b58ab699b3) (w 0x337e665819499b7 0x482673c0d11ddd 0x1aaa050c1230142 0xecc35046ab8106))))) (q (q (q (q (w 0xb1c5a38573070a 0x176c62446a18572 0x2eee2348bba9893 0xe0c65d89810cfd) (w 0x2d1c23f8447094e 0x76c13f86670cc6 0x20b449f84ff1d9a 0x333417d82b9058e)) (q (w 0x1a146ed810b0206 0x13d40a68168894f 0xc8227fc0a90d92 0x13fc0c180a309ea) (w 0x83c42040a3851a 0x39ac14d8a6102e6 0x13fe4a683428643 0x77c19080a30a0d))) (q (q (w 0xecc1c18ccd031e 0x2a40b181828147 0x8ac11483430cfe 0xae4691880d1d9a) (w 0xc860ca8e9102c7 0xb1c1d98b470146 0x42c66682fb01c6 0xe1406f84a70036)) (q (w 0xae41628ddb0206 0x34cc2b783208147 0x38c05186650cce 0xe14253801b199a) (w 0x28e15c8ddb0206 0x1f443e78a4f0f95 0x24ca190c7cd0faa 0x22c305845f071a)))) (q (q (q (w 0x142c0bb817307ae 0x1f3c3e88c910a1e 0xa842558f130faa 0x42c081800b01c6) (w 0x42c28382c71bb6 0x119422e46c99bb6 0x261c0bb81730116 0x210631e8e2288cb)) (q (w 0x1f644ba893f8712 0x3c4c3ea8c9108ca 0x2c07183270956 0x146c08180a30d0a) (w 0x1b246ed82c70216 0x1b266ed810b0a0e 0x1fa43ee84ad0ecd 0x1f6c24484648fbb))) (q (q (w 0x1b243c644658eca 0x28ac0aa44a7894e 0x1b265568a6d09da 0x141a3edce7113f1) (w 0x30043324a4f8216 0x1f54303861d14db 0x7fc3648a4f16de 0x159c286851d032a)) (q (w 0x28c25385491c56 0xb1416382a10d0a 0x376c01482fb0572 0x10a421e86648147) (w 0x4a4592443d9a12 0xae421e84cd094f 0x42c3ed82c7058a 0x10f60518ddb0206))))))) (q (q (q (q (q (q (w 0x2724364c94d14ed 0x24242c586788fb7 0x134a2c5c4cd099e 0x34c421483430b2a) (w 0x130c55d44298b16 0x19f22c5c9f90cee 0xcec2c5867f1ca2 0x170c33f44298852)) (q (w 0x15142b284ed1436 0x1f6c21488570a3a 0xb141638687087a 0x42c08182fb01c6) (w 0x10a66ed80a30052 0x10f62858cc108b9 0x38c16282c70d91 0x1e3441680a30216))) (q (q (w 0x376c66682fb0852 0x263434b8c3a8853 0x11943f7458b826e 0x45c1f8858a88cb) (w 0x22c0b98465131a 0x2764598411782ee 0x45e08b880f0fe6 0x1f2c04583f119b9)) (q (w 0x5dc3e98c910f9a 0x11963ee83211392 0x232c0b181170f95 0x2c07182c7064e) (w 0x6c0858103199a 0x38ac2b382b9032a 0x40c005846513ca 0x42c01480a30852)))) (q (q (q (w 0xb1c07182fb1bb6 0x177419040298542 0xa43c6882d0d0e 0x42c66682fb0542) (w 0xb1c21480a31bb6 0x28e1f38cac8053 0x3c7a08bc2670fa5 0x1d320b1c18f129a)) (q (w 0x2243a7875317ca 0x17ea214c29102ee 0x11960ef89270b8a 0x119413f84290f19) (w 0x15ac56286630c3a 0xb1c1508163032a 0xa417d80e30572 0x58c2ea8bda82c7))) (q (q (w 0x58e17d82c70a3a 0x146c1e4893b1539 0x82447a85b91576 0x58e01482c702c6) (w 0xf2654a8a99021d 0x7f4214c0e309fd 0x2d1c2b58465832a 0xa416382b902c6)) (q (w 0x1fbc5f287ea82c7 0x1e145f287808b17 0x1fa22c5c58b0262 0x5cc2c5877f0262) (w 0x39c45698d328b17 0xc0a8890c8cef 0x18742c546798052 0x1d360ed86630d93))))) (q (q (q (q (w 0x1a843a9c6c91681 0x22741288a630e9a 0x80c17d80e30542 0x58c16386790052) (w 0x146a33cc0e3130a 0x2b3469b8473147e 0xa417d82c71942 0xa4001810f0cf2)) (q (w 0x1e3233cc78d058a 0x17743a9474d907e 0x2434343815118b2 0xc07182c70542) (w 0x1acc65082030cf2 0x58c3c6802905f6 0x9440ed86a08cf3 0xb1c5a386ab113a))) (q (q (w 0x80c0b182fb0572 0x298c33c46a18052 0x19e63c686a10052 0x1a1c0b6806f01bd) (w 0x269c2b785df1456 0x13e452546a18cce 0x311c31e86a10792 0x3c7c1a1818f00b2)) (q (w 0x13e60018a650292 0x38ac2ef82091575 0xf8c1f48bc10cbe 0x177a350c38709e2) (w 0x19fc32f85bf1c56 0x2eec34386a10cfa 0xf242358383070e 0x14142c546a18006)))) (q (q (q (w 0x177c343806f021e 0xa842e58195134e 0x38c15c82c5058e 0x19e411880290006) (w 0x1d4e332861d02c6 0xd0c2b281510b15 0xa843a98cbb0712 0x199431e861d01c6)) (q (w 0xae427c86a10cce 0xa40b186790462 0x162e16382c505f6 0x162c55685bf1689) (w 0x199431e86670cfe 0x8c415c84f90d42 0xbec01481630cf2 0x2d222c5c2c7058a))) (q (q (w 0x15bc0ee83891292 0x17c19d8f1f03b6 0x199c31e858b0852 0xb1c27c86a10cca) (w 0xbec07182b9058a 0x58c33c82310052 0x37a27cca8f0853 0x5ac332811b0892)) (q (w 0xae4162867702da 0x46c02c83428237 0x10a401484f90292 0x11a4364866480b3) (w 0x1a1c037810f0a0a 0xa842b385df00b2 0xa400180e3058a 0x2d1c0b186790462)))))) (q (q (q (q (q (w 0x16616384290572 0x1a1460e84730a91 0xae402c8464821f 0x82427f40598052) (w 0xa601480e300b2 0xd0a02cca3d0fa5 0x46e342820911d2 0xc12036c06d0159)) (q (w 0x188c46841498052 0xb161028e5482c7 0x9361ba88930499 0x10a63428a530085) (w 0x250430a84bb0e69 0x119615e83008893 0xc0227ccd9d0bed 0x22fa0acc0e302b2))) (q (q (w 0x371467544ff89b6 0xeac512456f90f2 0xc5e88c228b17 0x177e0db85dd183a) (w 0x19de0ca81ab049d 0x39aa0acc15902e5 0x136c3374679849a 0x1b2629b89b88d43)) (q (w 0xf7a0a4c14905fd 0x129c50047359522 0x2f943e244a787be 0x24e23a9c7c10f7e) (w 0x64c55b478184fe 0x1f1624388208f0b 0x142a3edc3851081 0x105c5cb47dd890e)))) (q (q (q (w 0x15ac60d47eb870a 0x203e2788c0c8fdf 0x20b61c48a951091 0xee20d8c1b10291) (w 0x350403743b98732 0x1d4628287509083 0x112a424c6330c29 0x10a4224444b8be2)) (q (w 0x21e62788a748893 0x37922bac0050ae9 0x17745bc49098ba6 0x170e1f485c2924f) (w 0x33a299c3830a65 0x2f2c16240cf800e 0x24ee2508a54858b 0x1d0a4a4c38512c5))) (q (q (w 0x35402a47438bae 0x3562f88c9e80ab 0x332201ec3850079 0x12fc40749638bae) (w 0x15142358666901f 0x11ae2b381b3060a 0x151610285db04a9 0x1faa01fc64d007d)) (q (w 0x174c3a247eb8a0a 0x1cde2ea87368e8b 0x29224c2c27719ad 0x128444349b9820e) (w 0x28f61c1857093b3 0x1862524c5670a31 0x292e1a0867d084e 0x49a206c1510819))))) (q (q (q (q (w 0x25c0164127830a 0x293e12d8dea812f 0x1e32529c355174d 0xec43644a558356) (w 0x130e26183cc8763 0x2002364c05d00d9 0x141479146358c6a 0x29964758cd89003)) (q (w 0x30d253ac9030329 0x158c4934a6594ca 0x46c61a4a8f832a 0x17462e889d29523) (w 0x23ac566cd3b04a9 0x17dc76785f295a7 0x1f625a0cbeb0b76 0x1a8628287cd0d42))) (q (q (w 0x2d163b280e90f31 0x1a825a3c6851755 0x141434289d30b42 0x185430e8639070e) (w 0x23943d143878832 0x1e62350c8110ee2 0x136c3b287f111ca 0x11e400f812296f3)) (q (w 0x37a46044ba7820a 0x2eae10186850d66 0x1540378ba70012 0x3cf45bc86a0974f) (w 0x2c745d28ba70d43 0x106430a844f0c3a 0x278c02a86390a0a 0x196a02acb2d070a)))) (q (q (q (w 0x3d1c3de8b79863e 0x2de43e44ba78eca 0x2e9c26d87711e82 0x23725bccf3d1cb2) (w 0xe7c012802b0006 0x2de4037810708f2 0x1a1402a8679058e 0x278c58e8b2d070a)) (q (w 0xe1c20c86150c3a 0x335202ac6390a0a 0x245228c9b1bba 0x1a142908107036e) (w 0x15403781b9163a 0x23740508094948b 0x1edc09987888143 0x228419e4b798fe6))) (q (q (w 0x277c3dc8b7914d6 0x48402281791872 0x33405081af0246 0x6e45228ba5000e) (w 0x2cb41c2868500de 0x113c58e89e30542 0x14141c384190c2a 0x1a82050c0550c72)) (q (w 0xcf630a861d163a 0x28431c85050832 0x55c02b816e889f 0x2c7479e405782b6) (w 0x32243d541578142 0x244c3ec84db0eca 0x6dc0878bb4948b 0x29143c6810f8372)))))))) (q (q (q (q (q (q (w 0x28422781571cb2 0x15458e86390a0a 0x18e4282833c8143 0x55e20c80a10cf2) (w 0x48c090817f0089 0x113e0bf8d96867b 0x14dc5d085f51195 0x113c04a8b9304aa)) (q (w 0x63c342806f1106 0x6541088b8e8beb 0x55c03788830bea 0x1400380cd08f2) (w 0x2cb40508679174a 0x1541c3841913c6 0x55e46f88ca8143 0x6bc12581951cfe))) (q (q (w 0xb1c34286b31812 0x1540dc884f0406 0x1a8202ac9e30142 0x284163805500de) (w 0x278c58e86150c3a 0x15628284190c72 0x6f40d7890f1ee9 0x270c427846d0a92)) (q (w 0xb1c02a85050d0a 0x249c0ed84fa8143 0x22642a141bd835e 0x33f42e281950ac6) (w 0x2ca423c424b8d0a 0x19f41c48611072e 0x1e521c3c4290d0a 0x1d843eb8495185a)))) (q (q (q (w 0x11b430a861d09f7 0x1a141c383831056 0x17d616582c7021a 0x17d4519824b0711) (w 0x28605080550852 0x92e30a865f08f1 0x150412584630fcd 0xb2c163810d0d0a)) (q (w 0x4a436487548beb 0x2a6054829a8d43 0x7f41a18ce70d42 0x1acc14a81830f1a) (w 0x119c333855f0a6e 0xe2448780750bea 0x28dc0ca8047109e 0x141434280a112fa))) (q (q (w 0x1141d7407580aa 0x3bb402281268143 0x3264342890f14e6 0x1854004819500de) (w 0x12843428a370596 0x282022c07512fa 0x9d44878a731156 0x654022846f109e)) (q (w 0x1a144be8a370942 0x11603a806f00aa 0x270c33f822b1815 0x9d445581851e4e) (w 0x10a4342890f14e6 0x213c0ca806f00aa 0x1bc0de804500ea 0x5b2022c68500ea))))) (q (q (q (q (w 0x3a472d407580ee 0x1e543428549032e 0x1bc1cd8761058e 0x1f62022c0450372) (w 0x19fa050c7cd17da 0x4a405041279a06 0x186c28283ff0682 0x75c0ca8429024e)) (q (w 0x186c23685410a92 0x282022c685008a 0x186c1ff853f112a 0x374a0dec505008a) (w 0x3d6432c84d909ae 0xe843e687950fae 0x2f841c442958a96 0x75c0ca8213052a))) (q (q (w 0x11b434285490a82 0x11bc180850507fe 0x185c30e81bd197e 0x11402a84290c36) (w 0x1740558186837b 0x29aa14ac16d02de 0xa544ef88b11872 0x10a4115822d0fb2)) (q (w 0x19e43c6891300de 0x22c453542958a0a 0x244c61c89df0fb2 0x1f6214dc5050f1a) (w 0x5b4031822f0ca6 0x1e344898429052a 0x118c332829b00e2 0x2402a80df0e92)))) (q (q (q (w 0x323c0d981950376 0xb342a481b700de 0xa8423685410846 0x19f43428045037a) (w 0x6f40228429191e 0x335417d8386845f 0x63c34285c70b96 0xa5621486330cfe)) (q (w 0xb362a484730609 0x14dc33343af8d0a 0x92c2a045f588ce 0xebc17d85f50497) (w 0x6cc16643af8d0a 0xebc3258295032a 0x18540de80550d0a 0x48c27d4295845e))) (q (q (w 0x18cc30e819503ba 0x295c1c48be10a86 0x10a4342854908ce 0x2e9406680c700aa) (w 0x18540de8045052a 0x28cc76942cd845e 0x6bc03784fa875f 0x6545f0838689f7)) (q (w 0x18cc16683af09f6 0x185430e80550852 0x8bc14a8ba5019a 0x92a166c1bd008a) (w 0x1f40b6424b8d0a 0xe1e0fd8c5480fb 0x237404a807b07dd 0xf44214868518ce)))))) (q (q (q (q (q (w 0x22f43bc407b8a0a 0x1e9c6ae87d10fb2 0x1ec3c6807d0a0a 0x20345fc407b8852) (w 0x1e3404d8375008e 0xe1c0f0822300de 0x150c2af807b18aa 0x6541c4824b0bea)) (q (w 0xb344e1897d146e 0x1c07e80c7019a 0x8bc14a8ba5000a 0x14143428045037a) (w 0x357c2bd404580aa 0x37c0b6873f17ee 0x46c47488eb192a 0x8b41ba897f000e))) (q (q (w 0xedc4e9822b1742 0x1a140c785730706 0x165a03dc78d00de 0x230c051808107da) (w 0x7840c18bf9170e 0x1bc1ba81db03ba 0x76c3428ce30f1a 0x154022807b032a)) (q (w 0x274a03ec5050852 0x2ac040c07910b6 0x1f44d9808317ee 0x1ec0ca81dd03b6) (w 0x1414342806f0f1a 0x1ee02280550852 0x65403ec1fb0e19 0x1a147678d3a8147)))) (q (q (q (w 0x28e34280a2837b 0x8be77684e301c1 0x49411781791195 0x1544d98d8b0246) (w 0x329c64d80831412 0x6f405181d703ba 0x1a14022865f00f6 0xf9c2cb407b9412)) (q (w 0x14e20dec68507da 0x9f4465424b8106 0x6540de824b052b 0x199c54a8beb03f6) (w 0x7640ca424b8d0a 0x21645f5825703f6 0x21941258a95093a 0x92e34280830cce))) (q (q (w 0x92e12588651365 0xcec06f816d1e85 0x118c30d89930596 0x17440de866708fe) (w 0x1414342818f19c6 0x92c03780550852 0x5b41ff8f60859b 0x10e41c3c0df174a)) (q (w 0x1542148505000a 0x11c29c43af80de 0x274c1c183af0136 0x88c1008225044e) (w 0x654037868503fe 0x16c1c340478a0a 0x167c003811b11d2 0x1bc166804712fe))))) (q (q (q (w 0x154214807b0496 0x3dd2023c6850a0a 0x37c2e881bd02da 0x25fc03781ff0676) (w 0x33a4211811b1522 0x11c65f864b1386 0x15421485050d0a 0x7fc0d88194808f)) (q (w 0x25dc4bf80091332 0x2fe203dc11b058e 0x23ac0b681831b2a 0x174410581bd11d2) (w 0x19e43c684290d0a 0x148403d806f01be 0x141402a8045008e 0x25bc5fc409b83c2))) (q (q (w 0x5b44e981830706 0x804112822702b6 0x78404d818f0446 0x19e43c684290d0a) (w 0x148403d806f01be 0x141402a8045008e 0x2fdc29f81748137 0x16c0b68183015a)) (q (w 0x167c69d88e911d6 0x37c03d809b12fe 0x1414342806f0f1a 0x148402280550852) (w 0x2dc0470cf2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(20,1121499123834839191),(24,7416383839136319111303),(26,7969898747490334834823),(30,72845750544066088493457553),(31,1035949972367917177),(32,4888650044064419849602861156663430),(33,133605495619799),(34,8966158075596545646772),(35,5111768931523533806176828032204980),(42,8966135555948604465332),(43,66498963696978243997565074),(44,131954280636463),(45,5111768931523533806176828032188590),(50,138555110080629),(52,1135026965348057115),(53,34759827421229969580310534),(54,6494033124651959435403),(55,14966702233),(57,544997681681326127),(58,8117346601489736564881),(62,589330491578065396123341004968),(64,5111761503278835184085111378419853),(66,12396716462477357998091),(71,544755279586692096805764759696),(75,59848248285541806252294279),(76,9335146994218279608473),(79,1117019166324744326),(80,138553095503898),(81,581901339926824181354634535080),(84,594269253827255150550770090120),(89,282266651374322594358569009170),(90,8892402616801242243241),(97,4612104892779514535976),(98,134700644655253),(100,954879131560116373),(103,8634076146022420242579),(106,1139547611097555148),(107,63475173277808086433841299),(110,133603213631627),(115,1841985993033531402),(118,544983387358937113),(126,133605830647955),(135,8523413698179574980783),(138,8117382631936224346265),(139,131945757810735),(140,134702188298408),(147,1139531664554606765),(150,4169342502611422765062),(153,50583642267677),(159,9150666050929243381894),(160,1824007880823758854),(162,9335137998014812201105),(164,136901748514982),(169,102265051635847),(171,788225053955326094),(172,100609340956698),(175,102262970523696),(176,1094443435035205691),(177,2454461274771610029127131088437254),(178,164715608954881166892338476180098538225687),(179,626472622208528154501192302766),(196,13282196227155414196269),(198,222104838832168),(205,9335052420824926757018),(206,544992186337779753),(212,252556090431459955862663413800),(216,1121499123834757255),(220,1040455773166362759),(229,108807751488354105707528262),(248,17531121683048928624328710),(249,67959114041414731755368597689827967020),(262,599233709365912283562754015403),(270,227807868484597790011763695642),(279,606664069832274635219849674901),(285,981902378725490711),(290,842273747579052207),(292,8966104026351018393747),(294,1581231),(295,71939720181063231424790694),(314,1071962826737049773),(330,131953275035817),(332,72544183234957690970783804),(333,5111781305785253876688476569829426),(334,8634112159971199967296),(347,34456525915544701768908806),(349,118209782390931),(354,1058470169796796589),(364,112434676557185976996888658),(366,131953609588753),(385,589330187723265483283046154375),(400,8929278100446696357938),(414,534850550383464911527149207686),(427,8486340029207381065789),(433,37478951172067865624117276),(437,562985691509096496),(444,1058448728513847352),(445,1139547611097399479),(448,15772401710),(472,131957033328807),(476,8560262145931733958791),(478,73450471757835527735664806),(483,8634076146574324023435),(484,9187455941986816770182),(486,121510666264714),(487,8634076146023963771018),(491,58830449516621),(495,133603213631638),(501,508942495175229478),(508,1089973376687399081),(512,8929282590301354418349),(517,8929224050653896237191),(518,986391134678147211),(521,972895727079022663),(522,282277532887434866873424109578),(525,999917329071677587),(531,121510397894811),(532,133605629862103),(534,71937727887666724293689483),(535,842273747377684630),(540,119859250946183),(542,8191340741713736687638),(543,1171482),(548,1099011914909606109),(549,139104932995288),(550,995394484165582994),(551,106114617385105),(552,139103993290957),(562,133602945179798),(565,1121523315976364201),(577,36573289955642605348159528),(581,74055450753084659509764157),(587,6899906534668695126150),(589,3173164278885084381190),(593,118477903405421912725274630),(595,16308986039),(598,6107619353),(599,544757696995541912651406917772),(608,181425458995210),(609,121509659238538),(612,12953395367),(613,67103500542408130997485714),(623,20771540473459218341595872759017537576),(625,1094498968694833299),(627,139101979648157),(630,139103053766856),(636,596759038545220528325115895981),(639,68725584355387),(640,8966117539351138853014),(656,1094498968694874259),(663,9187564043226314383574),(664,9187577554025263595719),(665,999917328266371207),(666,74962256293718160435437736),(668,1080960677122769032),(669,963856092365529116),(671,14631256091),(674,1058448728581857422),(685,9187564043219535142971),(688,1135039612953878729),(695,571994191506921224460878184603),(698,1035948325248360595),(703,13356163207),(704,3948049129371794194446),(709,4427691511730084937772),(712,15906463915),(713,8486321959278500765718),(717,75264598474125007253766312),(718,136905506881749),(729,33853944816841031007174696),(730,37480722275684918531293224),(737,8929291606847599067341),(740,9187564047073665220781),(743,999917878961135639),(751,69823804974938738677637293),(756,544997683224911928),(760,139104932995265),(788,623996742129952889802278699058),(790,921065172587917929112461074484),(791,112434676561689027270869044),(792,112434676557185976996626482),(794,75264598429080764441837767),(796,1139544311555875029),(800,1121531011081502901),(801,1139545409590984885),(802,1139547061408899245),(804,837769592356388891),(807,128108541304966),(822,1121523315305513164),(826,563009333223759931),(827,589330187723301519778324537516),(828,1581239),(833,981886983817609243),(836,213856219643910),(837,1121528813870129327),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,34456636623030742931537938),(842,222652312666118),(843,224851335921670),(844,224853617901608),(845,1058470171944280203),(846,35364179619045444489150503),(847,34457559077345613054541847),(849,309521584033651431862675398703),(851,4612104892778641981480),(852,216057524879400),(853,1237135),(854,220455571390504),(855,216059672625224),(856,3187043),(857,1004405532986228875),(858,162181455118376),(861,3186987),(864,127005875372207),(865,3186995),(870,36270136028414079079350296),(871,1085468127255675049),(874,8781708637711677890730),(876,3350845),(877,73450766923757856256327884),(878,3099395317538511470598),(879,3187015),(880,218258695880776),(881,3219787),(882,222656742391880),(883,224306009833544),(884,3285323),(885,118210050842771),(886,3318087),(888,3187019),(889,3285329),(891,3318091),(892,3318099),(896,8929296118144344219787),(898,131954348794029),(900,8486466144289054720050),(902,71939572589096243238879400),(903,37480131907821365445066780),(905,126455515504777),(906,35738087784477),(907,4206317070396749398031),(915,37783212012043700882014280),(917,1117024661197561903),(922,133603213631635),(923,9187564043226314096814),(924,36573880323514957748928556),(926,131951865495580),(929,72846377850447738093035690),(930,9335137998015014060236),(932,128103306305670),(934,12953485358),(936,1094495670428688586),(937,73148646198845036336513074),(939,1116998272919207993),(942,623992508675596551167242788890),(945,117659959230487),(950,119859250954262),(957,1117024661869609007),(958,108809485518330779562426408),(960,132506654728361),(962,1089973926376087722),(965,8486186887577791701081),(967,1094498968963309715),(971,224306345377817),(980,1117010367815032890),(985,1040432126820360252),(989,12885360688),(994,544999334170386519),(1005,139104932815061),(1006,8120926295),(1007,73448995856160250357997706),(1008,5792966772361025167496),(1009,1121515066753458342),(1010,1085463728873414795),(1013,1139531116678127770),(1015,1121528810178994345),(1020,132506923163821),(1024,1004420926887133198),(1027,8892402596457726746766),(1030,58034933374622454298820744),(1031,76473487310172899324944534),(1033,65289927079803932852248712),(1034,121510666248348),(1035,6107389974),(1036,1117012566838542358),(1037,12550815771),(1038,1094503917571219657),(1039,119311441690777),(1040,544999334170386520),(1041,1035947773545725979),(1042,131956831551590),(1043,139104933011672),(1044,3099395317540793450536),(1046,75263823593769874975285383),(1047,463901001410535466),(1048,12550619179),(1049,35737819283497),(1050,10200997902),(1051,16376365180),(1052,1747463180235800593),(1053,100617059221639),(1054,100617059246215),(1055,12953485487),(1056,1040454121751462041),(1057,8486321991165344604202),(1058,62126769504303),(1059,8855301932278463569979),(1060,1139547611231699154),(1061,6107389966),(1062,481917598943272974),(1063,1094477525801844870),(1064,7305586271207541497895),(1065,544971292731129894),(1066,106114952986769),(1067,1080995317913796655),(1068,109962371203209),(1070,3691192334),(1071,139104596893867),(1072,68723839295544),(1073,139104396075240),(1074,136904768675993),(1075,1139547611231568050),(1076,9335137999664885547210),(1077,1121530463808848073),(1078,120407060603014),(1079,707150362641645626),(1080,102814874558598),(1081,8781690611216795689130),(1082,6899906536868389470346),(1083,131954348777629),(1084,139104395944141),(1085,9335052420824927125704),(1086,1117010367546597430),(1087,136905573982361),(1088,1085498365838975152),(1089,106114953126063),(1090,213310893555784),(1091,1094495120471548039),(1092,12550815883),(1093,842269349062525062),(1094,1116992773347090480),(1095,8781708627814328426662),(1096,9335110967619747274927),(1097,16174817455),(1098,1139547611231699122),(1099,1139547611231748312),(1101,106114953109664),(1102,1040432130981970062),(1103,72544146395566073649102998),(1104,1134992872366907451),(1105,68723839205405),(1106,8781492448434473517195),(1107,544997684231585830),(1108,14630756445),(1110,1085498363892539559),(1111,1035930179346415643),(1112,138548934615101),(1113,102816619372691),(1114,1085498366644265136),(1115,1053945129088696492),(1116,132507124498537),(1117,481918149437284378),(1119,50583642497083),(1120,8080516165936191045776),(1122,1841985993033465862),(1123,119856432029786),(1124,8486484158686758821927),(1125,1966224),(1126,1099011915781652655),(1127,1918659564040838266886),(1128,32340684347767820887670790),(1129,66528238567449),(1130,481917598876090382),(1131,9150639008432972570679),(1132,100615380688935),(1133,563016481592983602),(1134,71939720181062681064751242),(1135,1085463729074946190),(1136,16174817449),(1137,563016481593065532),(1138,66528238559257),(1139,463924642386993199),(1140,1071985919098314891),(1142,1179761),(1143,66524816007216),(1144,1966097),(1145,544997684231733304),(1146,1139543212648317098),(1147,9335043356444288893010),(1148,1071952929722843179),(1149,16980344949),(1150,1004403334030155945),(1151,1085494518957400233),(1152,8191340775256492564627),(1153,139102986346675),(1154,16979501144),(1155,517946946456313882),(1156,1085496717511073962),(1157,1080992561818927196),(1158,842273747377537158),(1160,463901551636135983),(1161,122607827943471),(1162,34457559077345613054541842),(1163,138546586230899),(1164,70730646787499302584705038),(1165,563012083009683516),(1166,1085496717980688557),(1167,1094495120404332698),(1168,7084252354570109820987),(1169,999917328870465671),(1170,8191349782456284315798),(1172,8486322008206566809616),(1173,136903694131305),(1174,1094477525533655194),(1175,12953321521),(1176,17833685210871661313736710),(1177,28110587807869520008265734),(1178,1094477526070509718),(1179,1121530454546858022),(1180,132506654736553),(1181,75263565325826098019377288),(1182,1094477525533565062),(1183,1139547609620906184),(1184,133605831188693),(1185,8966135555399117086874),(1186,1121530462063894697),(1187,999917328870744214),(1188,1035949974918717653),(1189,118209782145162),(1190,1269782),(1191,999919527894032538),(1192,17531416866987303042629638),(1193,1094498968359362743),(1194,100617461899411),(1195,563016481593032760),(1196,68725584314442),(1197,8634076146574324023500),(1198,8966135553199758074039),(1199,256731570193645609),(1200,34760565358550211042435099),(1201,8892384588107202551974),(1202,136905372786864),(1203,12953297049),(1204,73448995856160252103032966),(1205,134702725243050),(1206,3959660566),(1208,68725584248858),(1209,3911052058430999183366),(1210,9335124487216131956941),(1212,6107627549),(1213,61057026490673648194666635),(1215,8670987650769452613770),(1216,1810520),(1217,117653650423830),(1218,8781438404139030814862),(1219,8389328925),(1220,69521204589670402100478086),(1221,100616656593031),(1222,8389353560),(1223,48384350666807),(1224,8966176068551625236614),(1226,999917878962176135),(1227,8486502191785355919560),(1229,468430992672743497),(1230,481935191867539503),(1231,5838921754),(1232,544997684231815238),(1233,14161469587),(1234,15772475614),(1235,136904701575337),(1236,1121529913046130869),(1237,47832514355250),(1238,8781695141208057913558),(1239,517964540790104090),(1240,1139547611231781084),(1241,12215058446),(1242,75264598393051414915244183),(1243,8966122040751407194295),(1244,75264487744112170787782809),(1245,133603213615258),(1246,1121529911972389045),(1247,50583642390587),(1248,8670969634721743126733),(1249,9298276039463033012434),(1250,8191322758107928641671),(1251,76473229060259466683457736),(1252,16175161566),(1253,1121528814004240556),(1254,8191340772507713495179),(1255,1777756),(1256,8855473088860211470383),(1257,8781713157805590659276),(1258,136905372827879),(1259,35737819283481),(1260,9187573043827760636039),(1261,1135039063196975146),(1262,132504104632497),(1264,35738087735325),(1266,16175128798),(1267,35737349513230),(1268,224855966539786),(1269,224855966466058),(1270,1842040971433844776),(1271,9187573055923462799573),(1272,8855473083357954695207),(1273,195164521971718),(1274,8966158069546815512711),(1275,12282150963),(1276,1121530462466654360),(1277,1121523308324986940),(1278,139102986543307),(1279,999920078252826651),(1280,133603213631642),(1281,8523395679382683443335),(1282,37783212025555049519997010),(1283,4612203982967640916019),(1285,8781442908838840983698),(1286,134697892724818),(1287,36271907132035531643879464),(1288,85218325913682),(1289,37783101318056363772248104),(1290,98414076256354),(1291,136905372786861),(1292,3763460089243790032902),(1293,1139547609688015048),(1294,5838684179),(1295,1058442681200550027),(1296,136352328237113),(1297,12550619187),(1298,36271648864101102483046444),(1299,8781713157805590683853),(1300,106114953109672),(1301,139103053611165),(1302,37480832969660159670714408),(1303,73148203422957272563351750),(1304,8670960626972128403595),(1305,1085494518957662409),(1306,563013732679901276),(1307,9187550532427432255689),(1308,252556997199629658077849288746),(1309,1085496717980573866),(1310,1117024664621465805),(1311,1121523314097250473),(1312,8191327264457341984921),(1313,1139543762806513837),(1315,1094492919233421465),(1316,1121524965713928361),(1317,9335151513211137122482),(1318,1085496717980950733),(1319,1071952929722081295),(1320,481917599077490714),(1321,563013732276854829),(1322,100616656707630),(1323,1071983720075436198),(1324,120409074057373),(1325,9335110969819709972653),(1326,1080969475900424344),(1327,968390481809039495),(1328,1139543212648243401),(1329,102816082534539),(1330,71939757254718454488228009),(1331,73148203431966121018425546),(1332,68723839295536),(1333,563016480049340476),(1334,138555177205916),(1335,73148535482366097423524041),(1336,134704335314994),(1337,8781492448434943303819),(1338,1139531664017686696),(1339,599233709365912283561411625098),(1340,599233709365916789913845137612),(1341,133603213631654),(1342,1139531660124684344),(1343,121510733349021),(1344,32038452888361113923944458),(1345,102816283861126),(1346,522480784196984851),(1347,71939646596776408078729384),(1348,1139544862318362829),(1349,9187519002281500024982),(1350,16711065689),(1351,8892371099298821431468),(1352,8670987650769452753071),(1353,132503232192657),(1354,136903762043084),(1355,8523395679932774801543),(1356,136903761952921),(1357,97318524526736),(1358,136905372786904),(1359,136905372664009),(1360,1004403334030155942),(1361,1139541013624946888),(1362,75264155666690598900261017),(1363,8966117539901095518355),(1364,9335174029561080225960),(1365,162179173138438),(1366,139103993299117),(1367,139104932823221),(1368,505132735110880798464608911496),(1369,139103993299149),(1370,9335115473419337425074),(1371,1089973926376145066),(1372,792713258406576143),(1373,1090000867967975594),(1374,17531343052985563827470346),(1375,11879702701),(1376,972895730300797011),(1377,102816619602074),(1378,136905372663977),(1379,136351656190009),(1380,139104933011688),(1381,9187523501482006995110),(1382,623994324130717185554378997902),(1383,136905506881717),(1384,129205167079597),(1385,623994324130717185554378997899),(1386,9335174031210750632136),(1387,1085497268139040913),(1388,75264524673637907425665083),(1389,3691200537),(1390,1067475172176052429),(1391,9335174031209609765079),(1392,68727597441077),(1393,1121529911972421813),(1394,53199119357155448965939336),(1395,139104933011692),(1396,842273747377504394),(1397,76473745663681217957617864),(1398,9298023770806375309376),(1399,819738705199775883),(1400,9335174031211019157681),(1401,1269774),(1402,139104932790485),(1403,8781690634857772146863),(1404,1139547611365736648),(1405,1004420377198420115),(1406,224855966588942),(1407,134702725243034),(1408,136904768676044),(1409,12027736551604970209352),(1410,517963990765748250),(1411,1842034374364004401),(1412,5838921742),(1413,282268465021333457680875208744),(1414,132507124990121),(1415,12953297041),(1416,36272091640008665385730100),(1417,121510599155912),(1418,309521281802277595749064212552),(1419,8966176086144348250251),(1420,9150638968851158327395),(1421,1121529913046376658),(1423,66524815892497),(1424,98414009008210),(1425,4575337528514627559512),(1426,1237018),(1427,1089990971155439762),(1429,1121515062189244466),(1431,76473708765688922161709228),(1432,517963990832963606),(1433,517963990832963654),(1434,132503030800430),(1435,307042983687456023622700843014),(1436,139104932790453),(1437,30790016974873),(1438,139104530170037),(1439,139104530301109),(1440,8892402629447102603444),(1441,8892389088408227872910),(1442,981884784526180375),(1443,8670987650769452753066),(1444,9664061462),(1445,1089987120515678387),(1446,8191327264457341853834),(1447,32038674276311596202786826),(1448,102816082509963),(1449,517946396431925270),(1450,1058448728716075162),(1451,75264635318068610969821394),(1452,132503701938349),(1453,37783396483989687744757812),(1454,16711876713),(1455,66524816048153),(1456,224854087524358),(1457,68725651284021),(1458,1747432393037717551),(1459,222657211752454),(1460,7383104138712821802452667733532716),(1461,35738087759897),(1462,1819489987075645487),(1463,120409073991837),(1464,136351656190000),(1465,129205167055002),(1466,1094503917571219669),(1467,12214525978),(1469,133603213615274),(1470,14631256215),(1471,599232500440088165882096926854),(1472,106114483224721),(1473,133603213394067),(1474,990879889489027212),(1476,139102986313901),(1477,100063276130355),(1478,1121529913046163637),(1480,12550750355),(1481,8228117150570334437518),(1482,6107144206),(1483,9335052420824927109274),(1484,91812442529806),(1485,102815948431406),(1486,1103514961828012178),(1487,1139543212849225901),(1488,130304208887976),(1489,98416425255046),(1490,8966135548799832473746),(1492,8486502191235264069766),(1493,69521462717971249627226246),(1494,1094498968963571890),(1495,1094498968963571893),(1496,1139531665762582696),(1497,73450582456316567458594962),(1498,127005875363990),(1499,1135039063399309484),(1500,50031470288921),(1502,31131758528153741401669642),(1503,563013732679901244),(1505,164380478373928),(1506,517946396499173414),(1507,508942495712141337),(1508,16174817453),(1510,1121515062860415036),(1511,864753258110713903),(1513,563016481593163832),(1514,1139547611231518873),(1515,17833574512392270791196678),(1516,623997044361407791257596911796),(1518,562982392705753130),(1519,136905574113449),(1521,139104060399773),(1522,522480785875066930),(1523,34456525915544702910005271),(1524,1139547611231772903),(1525,1071985919098724522),(1527,463901001410535438),(1528,463901001343385614),(1529,34458555115943455212625958),(1530,12483526683),(1531,9664061455),(1533,1080966175620202523),(1534,1139540460647653546),(1535,16912711768),(1536,16913211548),(1537,14630756440),(1538,562985691509047338),(1539,48384350765111),(1540,1071959527463968938),(1541,1071959527463968941),(1543,1121518367436062921),(1544,1139547061408858292),(1545,7301964596777753263759890567290920),(1546,824256600088977543),(1547,132506990272685),(1548,1085464278964977830),(1550,8781690634858845749382),(1551,995415378779332754),(1552,9335151511013455913098),(1554,139104395583661),(1555,1139539913509036205),(1556,102816082665626),(1557,1085498367918219320),(1558,544999332492271641),(1559,32340979549721143571333138),(1560,73450730043779953600913542),(1561,968374537145409671),(1562,8670987648018593210506),(1563,1058473471284658342),(1564,138553096110173),(1565,224306345467980),(1566,563016481593196636),(1567,9187519002281499877529),(1568,26038927377),(1569,16175194339),(1570,8486321992267675230262),(1571,1139544862251368620),(1572,1058470170803527855),(1573,9003105602539030462620),(1574,8781442908838773792903),(1575,788210208870621318),(1576,96217066512527),(1577,6494042137350181625991),(1579,1135035763588415581),(1581,4868367622369997219398796692471947),(1582,1085496717980590253),(1583,1121530463741853863),(1584,76171514204273412018700455),(1585,8670969634721742692491),(1586,1103484724587069579),(1587,1067475718978773158),(1588,544997681681260569),(1589,544997684567400496),(1590,4464621031976145002543),(1591,9150449853946866901047),(1592,139104396075228),(1593,1080983769819512859),(1594,139104932954293),(1595,1121528814339752105),(1596,1004422028345139366),(1597,139104597450987),(1598,8191345281055680061597),(1599,486447590205251631),(1600,517946396431958042),(1601,16979435613),(1602,1139544861982654621),(1603,517972787932479526),(1605,14362026009),(1606,106114617516192),(1607,134704335896755),(1608,14362542169),(1609,1085494515534741673),(1611,8597218688323234226386),(1612,12953444525),(1613,1071953480082833547),(1614,1053939631262097546),(1616,15772401839),(1617,9335137998015013798062),(1618,76472675432724834878128272),(1619,1071984816164249742),(1620,128105386942614),(1621,15503966383),(1623,106114953126033),(1624,66498483964537087903039633),(1625,63228025888797),(1626,106114214731921),(1627,16175055023),(1628,160950038792278780000107315206),(1630,1697181528371671154694),(1633,50031738937369),(1634,8781699616766715854990),(1635,517972787999858726),(1637,139104396075177),(1638,12282093703),(1639,9187577558970112794791),(1640,788225054022451334),(1641,9187577558970112794774),(1645,9335142493365686681770),(1647,1139543212647940268),(1648,1121523862846480534),(1650,9150639029324163661929),(1652,9003105606937009897652),(1653,981870491076845706),(1654,4243233067748024541226),(1656,1121529914053157045),(1657,132502896615595),(1658,864753254016565286),(1660,118209782366361),(1661,132506990764208),(1662,139104395952301),(1663,9298212957725321977899),(1666,16175054894),(1667,842273747646120104),(1668,1135041812513841332),(1670,12953444521),(1672,544999334170386488),(1673,129205167063215),(1675,1099011914909573335),(1677,8191345281055143190685),(1678,8670969634171383144587),(1685,842273747176317063),(1686,34155253799430815851380785),(1692,76473708765688922161709233),(1693,76171182144862937689759914),(1694,999919527893614667),(1697,1040434330542112918),(1699,118209782268039),(1702,71939166783244619765596315),(1703,517946396499173398),(1704,76171366630310925731004551),(1705,1094495120404078731),(1706,100617059377302),(1707,102816082665619),(1708,14967038042),(1709,126456051392551),(1710,119857236893723),(1713,8120926233),(1717,463901001410535441),(1718,130305751867434),(1719,9150620988537844391975),(1721,1094495120403939478),(1722,1094502817254269129),(1723,1094502817254269082),(1724,47832514355238),(1725,151044402599570505968350543878),(1726,8781447412438468468878),(1727,62126769537071),(1728,35738154885145),(1729,15503966254),(1730,265742617134940179),(1731,37782031258274703375573032),(1732,1819518574713471015),(1733,118207768879242),(1734,1121528812863652044),(1735,222654258888719),(1736,3154296849),(1737,4612194984015730008111),(1740,76171477274726775800135727),(1743,1139544312495554741),(1744,8781442908838773768327),(1745,3154329617),(1746,981887535050621074),(1748,222659493994568),(1749,1139547611097522381),(1750,601710797078850408706309669009),(1751,297140974715081595626671513649),(1752,98967926202513),(1753,224308761436232),(1756,127005875183751),(1757,837770148085809267),(1758,9298276039463033053394),(1759,10847144907794660253719),(1760,1842038771873669164),(1766,8781708649254805168267),(1767,4169342502613838889009),(1768,4612104892776360001542),(1770,6409466762208566914037605126602778),(1771,213858971246598),(1772,106114214764689),(1773,842273747645841542),(1776,1085498367852011693),(1777,72846562317888475188551850),(1782,213858702778378),(1784,106114617417873),(1786,626470506440751849264479862956),(1787,50033282474013),(1788,136904768585881),(1789,1121528812057993369),(1790,1139547609419579561),(1792,8117544790660069171340),(1793,139104933011676),(1794,563012080190840879),(1795,108807751488354105707266086),(1796,1121528814138876109),(1797,1085498366912831664),(1798,990912328102002771),(1799,544965794837422121),(1800,4611951761045328355370),(1801,2029367053930761338907),(1802,2176950012070290743302),(1803,1010195344037820853437998628902),(1804,481918149437308975),(1805,139104396075184),(1806,1010196553185014907750503055410),(1807,2515315931222764106895402796941352),(1808,1000292125991859179243174199336),(1810,265738769448411174),(1811,950361788171845811),(1812,1918673077040220094479),(1814,1094443435035164731),(1815,73451025250240728497700998),(1818,1071985917487882413),(1820,100617260572810),(1821,139104933011613),(1822,1139547611030438069),(1825,91816201084998),(1826,139104396075057),(1827,136904701452441),(1828,123314861323729655803740198),(1829,2398310943704054120463),(1835,16643727447),(1836,1135043460169924701),(1838,824241198402494478),(1839,1135043460169924696),(1841,12550815766),(1842,138554573144173),(1843,12214525966),(1844,1080932634408214575),(1846,842269347921674374),(1849,16643752023),(1850,102816216883354),(1851,68727597654103),(1852,6715317473099744206902),(1853,1085498367650635921),(1854,842257796472168470),(1855,8781492448434943303822),(1856,842272098110210202),(1857,1071953479478657070),(1858,160949132097950102775195287562),(1859,100059920670745),(1860,1135024762164027481),(1861,130845172359183),(1862,19646963250823611354791942),(1863,130304678666394),(1865,1824007880018452495),(1866,119857237680263),(1869,842267148361449518),(1873,138555109884056),(1874,1121515068699803817),(1876,9298240005710627536944),(1877,9187564047073665196177),(1879,824242854582960266),(1880,12214525975),(1881,58829979664395),(1882,71937580309205585711210639),(1883,106114953109676),(1884,8781442908838840901771),(1885,16912711773),(1886,138555109376087),(1887,1049431081818857606),(1888,8781474434036165386382),(1890,106115422855322),(1891,16712007772),(1894,98967926169768),(1896,132506990665904),(1898,1139543211104600221),(1899,3099395317540994605066),(1900,16107708569),(1902,1085466478122467473),(1903,4243233079294842822703),(1904,257522661627163368079881732167),(1905,128650578813027),(1906,139096341807160),(1907,1117015316020772951),(1908,8781713157805120503947),(1909,76473745663672971284521112),(1913,66524816048183),(1914,12483526678),(1921,138542827659312),(1922,106114348081166),(1923,1089998115900416169),(1927,2250768515762013560846),(1928,66528238821432),(1929,14966014038),(1930,122609975386126),(1932,6107537434),(1933,14362787854),(1934,1135039063196926012),(1935,842273746907775115),(1936,16644243545),(1937,119859250954254),(1938,1139544862251368629),(1942,8855491099955487432747),(1944,12953264273),(1946,10469728270),(1947,106114483200145),(1948,1117012566838542363),(1950,16644243548),(1964,119859250430034),(1965,599232500034174211926862971030),(1967,8486502191235264340118),(1972,16174817425),(1973,14630215702),(1974,14631256086),(1981,1121527714358689959),(1984,12953395345),(1986,1139543212446720173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35540ca81fb1599 0x1db479180e30106 0x16c54880470d0a 0x23a40ad407b8a0a) (w 0x61c040816c8137 0x10a406f807b02d2 0x1a14290809b00aa 0x19e402d85051522)) (q (w 0x2b4c4bf407b808e 0x35540ca81fb0103 0x11c02d807b020e 0x202023c5050d0a) (w 0xdc1dc405b8d0a 0x15ac02a8389152a 0x2d044e985bd032a 0xde28280470d0a))) (q (q (w 0x1ee21182cb0c35 0x1ec00480371d45 0x274c2de897f0416 0x1bc28286851682) (w 0xf40204037808e 0x15b4037846308da 0x16f40ca80550712 0x11c2828b4113a6)) (q (w 0xde01b80030d0a 0x15b401b8b011385 0x16f40ca80550712 0x11c3428b4113a6) (w 0x1fbc32540378a0a 0x299413f805519d2 0x274c2de8195006e 0x1a1428280471682)))) (q (q (q (w 0x65401b827f11fa 0x14145a089d30b7a 0x31e201bc685008e 0x1a1463b8ac503a6) (w 0x11e0e983048083 0x11bc0238ca90bf1 0x10634280411386 0x141453d8b7d0609)) (q (w 0x26e73487d88103 0x1e3448980ad8f4e 0x46c4db89528237 0x10602a80410356) (w 0x20208dc3bd12a5 0x5bc40040418082 0xa2c3c6818717ee 0x19e421482790452))) (q (q (w 0x20613c806f01be 0x5a20dec05d02b5 0x1dc038818702b6 0x82e2828f6c8403) (w 0x46e18280e30236 0x92e46e81f904b1 0xb3617d846f0c35 0x55a17dc11b0602)) (q (w 0x240ca898503f2 0x323c332829b036a 0x19e40c1868508c6 0x55e15088010106) (w 0x96c3dc88a106dd 0x6d466882550f4e 0x3aac056429b8cf2 0xa6c3c6891317ee))))) (q (q (q (q (w 0xbec0ab89c3032a 0x15434288010106 0x55e08d80410a42 0x21941db86111311) (w 0x192c49d8cf90942 0x6d4166804500aa 0x3ae214dc11b00de 0x48c0c280a512d2)) (q (w 0x185400484630242 0x1bc0da829b0c2e 0x15434280e102ae 0xb3402085210cf2) (w 0x136c7ac40a58236 0x18541ff87d90f9a 0x193c23c40e18a0a 0x33e425088650c22))) (q (q (w 0x1bc0da80e10c96 0x46c166804500aa 0x5b40fc815a81c3 0x313c100827704aa) (w 0x8040da816f030e 0x10e40b641218cf2 0x1a1410081210382 0x38406f81950cf2)) (q (w 0x11402a8429014a 0x46c02085210a0a 0x10608d82cd07be 0x1a1473f8b591195) (w 0x1c341128538814b 0x70c00e80230d0a 0x114020818f037e 0x46e13b88ca81c3)))) (q (q (q (w 0x11402081bf01c2 0x9e42e440e1831e 0x294674864b01c2 0x1a140df81c30046) (w 0x63c020804500aa 0x296342824a8047 0x20c5fb80e18f1a 0x55e07e81bc8243)) (q (w 0x3c8c04180ad01c1 0x48479140e18f72 0x141434280e11d56 0x33a43258023006e) (w 0x1ba070c0550082 0x330c3b0415b9932 0x1e343ae87cd037b 0x1e9c6ae80831726))) (q (q (w 0x1414070815b1002 0x3860208023006e 0x3cdc01b81211365 0x8c020815b01c2) (w 0x1400380948243 0x5b4063861a82b7 0x1dc0498c4f0846 0x55e28281570852)) (q (w 0xdc01180a51536 0x258c46541bf81c2 0xdc0528157037e 0x138a011c0e10046) (w 0x15a06fc0df018e 0x14140c3816901fa 0x37c09080e10852 0x48602a802300de)))))) (q (q (q (q (q (w 0x3f45d283ff0141 0x5b402085050252 0x1bc06f812100ee 0x15421480e10046) (w 0x61c03a81828047 0x37c01184291d8a 0xc41c4407580aa 0xf442fb83ef1196)) (q (w 0x88c11281fd0012 0x1a1474780750686 0x1ec28280370852 0xdd2018c0550046) (w 0x2b6c3cf40758e0a 0x2b6c3b040a18ed6 0xc409480e18f2a 0x2afc38640318082))) (q (q (w 0x8c018806f03ee 0x1040228685031e 0x123409d8ed68047 0x20c3eb817502ee) (w 0xfcc4c6825718ee 0x1f643a3827f07ee 0x1a143e68795032a 0x10428280319196)) (q (w 0x95a090c06f0046 0x1a140abc27d1d6a 0x8c090819500de 0xb5415b412180f6) (w 0x7e617c82f7037f 0x2343b080e902e6 0x6842fe88350116 0x1e343ca81fd8f9e)))) (q (q (q (w 0x65403d832702ae 0x11402080230242 0xc43c641578d0a 0x1140ab879503fa) (w 0xc9c01180410a0a 0x22a43ec40318242 0xfd421b8d868243 0x242c78e87b907e2)) (q (w 0x1f4c090850b0fb2 0x75c0e985f90992 0xc40ca8685038a 0xc601180370a0a) (w 0xd541a983f51051 0x13842728bbf0f56 0x1f644858c5709b6 0x14140ca87d3038a))) (q (q (w 0x1e345fb891882af 0x31dc12d827f0522 0x192c0ab81950d0a 0x8c0188ce90c3a) (w 0x11402a80370082 0x65c42987b88047 0xce40f08c191126 0xd2c0068cb88063)) (q (w 0x1ee440b884b185e 0x37dc759877912ce 0xa8c155861b07fe 0x1bc13f80310542) (w 0x1e9c3eb88e50ec2 0x1f440e287950a7e 0x8444568c9a8063 0x1bc13f8de304fe))))) (q (q (q (q (w 0x1e643f888e50eca 0x65428286850062 0x1140118ce90c66 0xc6011842919fa) (w 0x1a142e380810bed 0xde290802300aa 0x1a1401b8df51da1 0xc4020c02300aa)) (q (w 0x37c65288008103 0x41c3c6818717ee 0x10a4023827f0522 0xdc33c802300aa) (w 0xc401b8081032a 0x65402380408063 0x1854674846f006e 0x3552018c0310c3a))) (q (q (w 0x2aa01bc06f020e 0x20c5fb830503aa 0x244c08b80471cba 0x1a1402386770f1a) (w 0x17341f68b7d031e 0x141401184290cfe 0x2fda020c18f0062 0x5b44008183014e)) (q (w 0x70438980df0872 0x1a1412a806f0f1a 0x2e8433c804500aa 0x65433f822b045a) (w 0x141401180410852 0x20c78a87a68083 0x20402083048103 0x1962020c50516fa)))) (q (q (q (w 0x1e42040c65b0f16 0xc4440440a798de 0x1f5a08bc79f0f86 0x1f4c0abc7cf1a22) (w 0x18cc022861d1442 0xc4011804119d2 0x4ce26e81328063 0x1d840c3c9670ef2)) (q (w 0x1e543d387d711ca 0x187431980310f9a 0x8c282804119d2 0x55c0c38a208063) (w 0x1f4c3eb88211e42 0x14143e687cf0f4e 0x106674861d008a 0x1f4a0abcb410e89))) (q (q (w 0x35543c6891318da 0x1f343d3881701c6 0x17040ca87d70f9e 0x14140ab89d30b42) (w 0x10a40208ab30d0a 0x8c0188157008a 0x10a470186850a0a 0x10a470140318046)) (q (w 0x2f1c3b740418046 0x61e3d088090f8e 0x70601184290cf9 0x55402e8d7d1415) (w 0x24c0c2405d868e 0x6b4019802d023e 0x8bc02e82030012 0x1ec02a85050d0a))))))) (q (q (q (q (q (q (w 0x1844236846f0062 0xb202ec06f0382 0x6b40198129087e 0x11bc02e893d0682) (w 0x1844018806f08da 0x259c6d2405d8382 0xc403d850500ba 0x369202ec1c10c22)) (q (w 0x47e018807b0a0a 0x1d5c05080810fad 0xe2401e808e8103 0x20401ec18f0b8a) (w 0x2061a081290cfe 0x9ec0e981d9012d 0x2041bb817d06ea 0x37c08f88890012))) (q (q (w 0x11402a842900ba 0x104018807b0046 0x184430e846d08de 0x70430883010382) (w 0x1a146d6405d88de 0x17341048b468103 0x23e001839f0706 0x25e30d884f0061)) (q (w 0x11403781051756 0x286018805d12a6 0x33ac01e8a3d0b99 0xf60c7820f0686) (w 0x55c3dc88450fa5 0x1d5c3c6867f007a 0x1a141ba825703be 0x10428280230852)))) (q (q (q (w 0x15406f8473008a 0x6c01080270006 0x1744a980a1021a 0x1eea00dc03100f6) (w 0x96c020803d8eae 0x37c1468b4881bf 0xc44a980a101c6 0x37e02e878d0036)) (q (w 0x96c06f8b930079 0x43401380210036 0x1744a9807b0142 0x1eea00dc0410062) (w 0x213c0128da104b6 0x19fc342818f011e 0x171405a40218eae 0xf441f8020807b))) (q (q (w 0x8c21486850cfe 0xc44a9861b0a0a 0x6c23c80450082 0x1d6a010c05500ba) (w 0x1e82050c7671222 0x1d5c0508b3b11a6 0x16fc52f89908143 0xc42828055168e)) (q (w 0x2d621480230cfe 0x327406fcaf30685 0xa3c146808f17ee 0x19fc05a80a106ea) (w 0x10a428280210f1a 0x186c150818f0046 0xc44a986150c3a 0x6c23c80450082))))) (q (q (q (q (w 0xa5412b402180ba 0x23c427802b004a 0x63c214867f007a 0x840378685008a) (w 0x17430d801b08f2 0x15428280230062 0x55474a8baa8037 0x9623180968043)) (q (w 0xb404981850239 0x11a40128033035a 0x15430a822f08ce 0x254c01083430406) (w 0x11403d801b08c6 0x37a010c0310a0a 0x15c40ef8083048e 0x6b4016881f0b8a))) (q (q (w 0x8453180250066 0x104022849f1a1a 0x19fc00d846708d2 0x8601884290046) (w 0xe0c2e6827f1169 0x1a1453280210952 0x10401880550a0a 0x8c33f801b031e)) (q (w 0x196c0c340218852 0xdd43c6806f0eae 0x187423f8685116a 0x118c01889530c2a) (w 0x154010806f0952 0x8fa012c01b0082 0x7844c8802d0106 0x1e340c785cd168e)))) (q (q (q (w 0x282016c1d304b6 0xed4012802d051e 0x1bc3c684a90706 0xa8430e867f0042) (w 0x119c30d861512a6 0x10a400d846308d2 0x1414011804500aa 0x65200dc0410062)) (q (w 0x2e240ca4021824e 0x19f430e80a0804b 0xa84163878d06ea 0x8603780250042) (w 0xb1c33f822b0e19 0x840ca812703ee 0x8c01880410036 0x6e2148685008a))) (q (q (w 0x302c5ac811b0329 0x382010c1950d0a 0x4a4010802380de 0x276a010c2c70686) (w 0x7fc1138ecd1da2 0x654286802103c2 0x10a400d860f0cfa 0x960ca8ad10043)) (q (w 0x4a401181f7067d 0x8e0ca80210682 0x2d7c48d89fb0fad 0x1f443ec87611162) (w 0x15bc037878d1226 0x8c4fa88711872 0x8409385050682 0x9428c8429032a)))))) (q (q (q (q (q (w 0x145c05140218036 0x19e40de87948047 0x1e9a012c7cd0f4e 0x1bc012402d837a) (w 0x9601085051452 0x95429e86ab08f1 0x2e84633860d103e 0x1a1433f867d0b96)) (q (w 0x6c0ca851900de 0x6542148b890852 0x1f640af87b88063 0xf677987f08067) (w 0x1063d381610f71 0x1f62022c309160d 0x1414020c7cd0082 0x176188886080ab))) (q (q (w 0x8401280310081 0x19fc01940318a0a 0xc4011825b0456 0x6c0ca842900de) (w 0x3602011c0250042 0x1e9c3dc8761069e 0x1e52018c7d90f2a 0x8c016c7cd005a)) (q (w 0x82a011c5050042 0x19f4307830101c6 0x8c28280410852 0x8600d8021004a) (w 0xc1a011c277143d 0x6ac760894b0fbe 0x3132012c0210d0a 0x19fa019c27d0d0a)))) (q (q (q (w 0x10a434282530b1e 0x106010827d0036 0x3c8c047c1010fc1 0x19fc2c78254812f) (w 0x1a1401680970106 0xcc00484290a0a 0x9400d804103aa 0x344c010827d143e)) (q (w 0x3c8a020c02104fa 0x1e440f40979a26 0xe40bc8b851026 0x10a428280971366) (w 0x287c0198009004a 0xb201cc02104fa 0x840ea8505011e 0xe7c4e78478812f))) (q (q (w 0x2ac42828c390706 0x25c05781830202 0x20c2a2825703aa 0x145c0c786850072) (w 0xcc0048423004a 0x8413e8a1f0036 0x163c3a140258082 0xe63428cfb0bf2)) (q (w 0x2a8a020c4990b39 0x18cc4d88041128a 0x232a020c0210852 0x9fc47e4025804a) (w 0x9413f8039012f 0x9600d85170042 0x3a8a01cc6851619 0x94037856b0a0a))))) (q (q (q (q (w 0x3a8a050c0211996 0xe42dd80a11602 0x1bc01085051996 0xc3c5f940a1804a) (w 0x1e543e98d5b0ec2 0x17f401883270f72 0x1d8463487d68063 0x1043dc80a38fa6)) (q (w 0x1e3400d85170062 0xc6050802500de 0x1063328c5f18f1 0x183c18089b505fd) (w 0x840c7801b0082 0x2be05189128083 0x104012878d00de 0x6c28b80a10062))) (q (q (w 0x24e433e80ac804b 0x183c33b878d1226 0x1a140238307126a 0x14640d9818f0852) (w 0xc6010801b004a 0x76c64d80af0f19 0x252c4d385470ac6 0x6cc018846908e6)) (q (w 0x14640108685006e 0x199a018c01b004a 0xde2b38a3f08ce 0x10601885050059) (w 0x1e9c1b88a4f1095 0xdc3e687b91442 0x1a14020806f035e 0x9428c80210a0a)))) (q (q (q (w 0xd0201bc0310036 0x95c041804195e6 0xdc342827d0102 0x840128519035e) (w 0x297201bc8cb0036 0xde018803700de 0x3a46c88e7b0e8d 0x1bc3c687950ec2)) (q (w 0xc401b85630f02 0x6c34280250a32 0x2384010401b8042 0x3e0446540258036) (w 0x6e010801b004a 0x1f62010c429106d 0x8600d80210c76 0x18dc012c6691d45))) (q (q (w 0x5fc44988ca8063 0x84282803100de 0x3db2018c01b06ee 0x118c571898d168a) (w 0x14140128acf08fe 0x312a012c0210036 0x10c434f40378582 0x3c8c0b88f19096a)) (q (w 0x35644c683a90eda 0x19a461c85fd08a6 0x141400d8967006e 0x8601880250042) (w 0x22843ba835f0f6d 0xc601e8798804b 0x10a459e802100a9 0x5a201bc01b0582)))))))) (q (q (q (q (q (q (q (w 0x3c640b2403d80ae 0x5cc3e687950fae 0x114c023c50b0752 0x4a428285fd0242) (w 0x6c1a08429167a 0x118c3324055806e 0x6c02a863715c6 0x6c59e812080ab)) (q (w 0x1d9202bc5050852 0xc46c0863710fe 0x1ef43f987ab069e 0x842148b3d0f32) (w 0x8602a85050036 0xc630c83ff1eb1 0x18dc3d3813d008d 0x8402b80310bfa))) (q (q (w 0x141400d803708a6 0x11bc180402180aa 0xc600d8021057a 0x18644de863b1d45) (w 0x8415e8a470062 0x1c6a00dc5050036 0x2e842cf40218dbe 0x20f400440318b2e)) (q (w 0x3e43cd403792aa 0x1562a58e42808f 0x15e06980d110cd 0x316a040cc070f29) (w 0x85454040a1840e 0x2b619a833300a2 0x1f2a057c3a90439 0x2d623f8487110e)))) (q (q (q (w 0x346049802f15c9 0x1f5206fc50f0f9d 0x357434140e195ce 0x1de41a687b8821b) (w 0x47632487988237 0x2a208fcb770f95 0x3b8429340a98452 0x1dcc33c8776824f)) (q (w 0x30c20aac315063e 0x1d620abc0050036 0x3894348415582aa 0x57e184830d16ca) (w 0x160a079c0f31b09 0x14a20b0c3d507ba 0x1a1a0b2c1d10392 0x143c3d641698036))) (q (q (w 0x31143ce41858f5e 0x1a14386806e830f 0x7060f5882e837b 0x7d20ecc7210ab9) (w 0x289c3a241df8d7e 0xdd20fec5d30b72 0x2f544fc420195e2 0x77475f420b8c66)) (q (w 0x2dd440e8388843b 0x102409e84b88447 0x99404489e6844b 0x7dc13c8c188453) (w 0x24c3c6422d836a 0x29a42f38674845f 0x92e6de8994848f 0xc6418e865509bd))))) (q (q (q (q (w 0x9961ff88da84a7 0x1dda148c5e31879 0x178c33889ed1e62 0x36cc0e885e10e7a) (w 0x55430f86570aaa 0x19e46e0877282ab 0x5562848154852b 0x941aa82950eed)) (q (w 0x1e1a14ac6690eea 0x1e1c0aa850912ae 0x2d6c16b8e2082ab 0x187c32c8d110aae) (w 0xc9c1b0429b8b5e 0xa6c12982db052a 0x16b437386e50db2 0x28d44718c3d0b5e))) (q (q (w 0x1e1c24684910c3e 0xa4432b429582aa 0x1e1c30f8155052a 0x2134417871682ab) (w 0x2fc4289429183d6 0x1a440c686b11b1e 0x364c148825f04c6 0x10644cb429183d6)) (q (w 0xa5600d83850932 0x11d214dc53108e9 0x6c54a83890c6a 0xb362ee8af6856f) (w 0x220c5668b7b0a35 0x8142ed85450506 0x2c1c399862c85f7 0x5cc0438dd686ab)))) (q (q (q (w 0x2dac70a436182ee 0x176c69d8d12870f 0xe2c428439f840a 0xed60378686875f) (w 0xdc21dbc4f51a35 0x12e21dcc2610636 0xef609b81730176 0x13a44c380af06d9)) (q (w 0xeb432a8a0e87a3 0xf742da43ad83a2 0xf9e2c8867e87bf 0x25aa1f6c5d7100d) (w 0xf7458843ef840a 0x10a626a8a7c8847 0xdb2218c8c50f2d 0x2c1c4f68bbf05be))) (q (q (w 0x12341708828886f 0x197432c821b0752 0x1234285443986da 0xfcc0c68da90dca) (w 0x2b8458f826b07ee 0x6d40db803e84d7 0x76c0e98c3687e7 0xdb419582f483a7)) (q (w 0x19e43dc43f782e6 0x118e2ec8e2e887f 0x1612236c3bb12c1 0x182a237c5a31062) (w 0x1a2437082a9080e 0x16dc51687230e4a 0x4410f81cf0bca 0x90c11e83a7009e)))))) (q (q (q (q (q (w 0x143c2c483d9198e 0x101e30f8bbe8553 0x29a223ac5d70f19 0xd3c5e6447984e6) (w 0x12e609887648953 0x132626b84d91109 0xab45e282330665 0x138e0f58e1089bf)) (q (w 0xab415182ab0521 0x2a5436d429189c6 0x1f52274c4f309de 0x27fc30444f3975a) (w 0x1f5227dc2ad1902 0x36443a545219c5a 0x1d65e480748a63 0x18cc6238be90401))) (q (q (w 0x3b1a100c5f100ea 0x6541ba81db09aa 0x76e4fc863f00ea 0x14c46c884ad0e75) (w 0xd043b188c10f1a 0x19e41bb824d0f96 0x2abc0ca8375051a 0x602256c07503b6)) (q (w 0x83c2df807f02da 0x2e7419d8007018e 0xddc1ba828d095a 0x19fc5578195156e) (w 0x19e410081db0cfa 0x1e5203fc075049a 0xb0452540c78cf2 0x3b43eb41818c76)))) (q (q (q (w 0x1fc3c68d5b01db 0x1d8412686790f96 0x311a0edc6790f2a 0x80645b8b2f05ca) (w 0x295c0cb80ed0ec1 0x336a076c5d90b1e 0x141c0768343097e 0x6540c08201134a)) (q (w 0x76c0638f810aee 0x1f2c126807500fe 0x2ad44d240ed8cf2 0x19fc33d881505ca) (w 0x8040be857701da 0x1fc7c081950302 0x3b60ed824d00ea 0xa3633d82e51cc5))) (q (q (w 0x19e41a1858f150d 0xa344a685d9049a 0x1fc0ca81810402 0x3b40ed824d00ea) (w 0x3da433c87631f02 0x2fdc3b1817680ff 0x93403f86790f1a 0x9341da407f86ee)) (q (w 0x3b6403f40ed80fe 0x22dc19d8bfc83b7 0xa3c2e985ef032a 0x1d41ba80ed03b6) (w 0x3e45a440ed849a 0x3e416e41db8e82 0x1e3433c81db1b22 0x444222833c83b7))))) (q (q (q (q (w 0x83400184fd102a 0x19ec63d85c5193a 0x60417282bf05c6 0x76c14789dd14ea) (w 0x1bc07683430682 0x259c1ba837702fe 0x1f2c126807500fe 0xa9446840758cf2)) (q (w 0x186c3ea407f855e 0x606498833281db 0xffc286860301d9 0x24a413489f083b7) (w 0xcd2100c243047e 0x2722106c351054e 0x2a546fe424d8a0a 0xa3e75b878c851b))) (q (q (w 0x17da16eca951671 0x55c3ea433d9742 0xcd450384b482af 0xed650b859a86a3) (w 0x16a256cca70ccd 0x1a14452405b83f6 0x13f63428872897f 0x1ffa298c21f0b65)) (q (w 0xd3c19a453999ca 0xc24056453d827a 0x25ea2a1c1cd055a 0x32bc5fb45458122) (w 0x1d42df82dc8a93 0x4b216ece3d18ea 0x5cc096c48f0926 0xb7477a4555930e)))) (q (q (q (w 0x1d8407485550fb2 0x5fc04687d30ef2 0xa4c3ca837702fa 0x30b2149cbf70cf2) (w 0x196a24ac495120a 0x1d8418a849500ca 0x19e43ca87d71e42 0x12565fb829302fe)) (q (w 0xb4220fc41f0fa9 0xaf43ea42d18bfa 0xb0616087d4857b 0x1f52161c2c30fa9) (w 0x18ec3ea45558c6e 0x158e30c87d48abb 0x191a28bc5170fa9 0x213c3ea456d8bfa))) (q (q (w 0x14762fe851c8adf 0x1f522b8c60f0fa9 0x17f416745778c26 0x10ae2fe842a859f) (w 0x1f522bdc6330fa9 0x10743ea44198832 0x109621287d4883b 0x1f522cbc6110fa9)) (q (w 0xb2c3ea42c7858e 0xb2616487d48597 0x1f522cdc5fd0e01 0x17f428d459d923e) (w 0x167e4a187d48a37 0x1f522dac9c30fa9 0x17f451745b7937a 0x16f64f787d48b77))))))) (q (q (q (q (q (q (w 0x1f522e4c6390fa9 0x25043ea40998132 0x17762fe8a6e8ba3 0x1f522f8c5fd14f1) (w 0x17f453345f595be 0x183657587d48c07 0x1f52307cacf0fa9 0x2ecc3ea4611954e)) (q (w 0x18565d787d48c27 0x318230bcb8d0fa9 0x2e0c3ea46198bfa 0x18b644a87d48c37) (w 0x1f52319c8cd0fa9 0x345c3ea4635910e 0x18e62fe86448c6f 0x304231dc5fd1aa1))) (q (q (w 0x17f459746458bfa 0x19262fe8d388c8f 0x1f52327cac90fa9 0x354c3ea4653974a) (w 0x197656a87d48cab 0x1f5233bcd770fa9 0x17f455d46839ae6 0x1a866ba87d48d3f)) (q (w 0x1f52355ce030fa9 0x38ec3ea46c9904e 0x1c064d487d48db3 0x1f52382c5fd156d) (w 0x17f45ec47139b3e 0x1c962fe8f5a8e47 0x18a239dc5fd1485 0x3bac3ea46298bfa)))) (q (q (q (w 0xfe62fe83f88e7b 0x59a39fc78f0fa9 0x17f42e141678bfa 0x102e2fe840a8b87) (w 0x1f523a0c5fd16fd 0x17f478342498492 0x10062fe84008e87 0x1f5207ec0fd0fa9)) (q (w 0x1d443ea40438086 0x37606e87d48e8b 0x1f523a8c92d0fa9 0x17f403246db8db6) (w 0x1d562fe8a7680cb 0x1f523abc8490fa9 0x17f45ce4759912e 0x1d762fe8d088eb7))) (q (q (w 0x1f523b2ca010fa9 0x33c43ea44a7894e 0x112622487d48ed7 0x1d4a190c5fd0641) (w 0x17f459347538bfa 0x1e2e4ec87d48eeb 0x203a39ac7350fa9 0x17f43c2478f8bfa)) (q (w 0x1eae58d87d48f0b 0x1f5202bc0570fa9 0x6c3ea47df967a 0x2d605a87d48037) (w 0x1f5203dc07b0fa9 0x82c3ea416982d2 0x1f864dd87d48417 0x1f523f3cb7b0fa9))))) (q (q (q (q (w 0xadc3ea42238446 0x1fbe58b87d4856f 0x2d2a280c5010fa9 0x92c3ea48018bfa) (w 0xa5614a87d48497 0x1f52403c95d0fa9 0x13a43ea446388c6 0x203e59f87d489d3)) (q (w 0x1f521dac3b50fa9 0x17f424a446588ca 0xcc410a836e892b 0xc2417686910696) (w 0x211c3d84331861a 0x1e944ce87c08bfb 0x30fc4dc47d58f7a 0x20560f08c809027))) (q (q (w 0xf3a30dc61b1cd9 0x1714321481d883e 0x1612321c67f0cfa 0x1f3c3e888278a1e) (w 0x20d624387f09057 0x331a41bcdf70f0d 0x162c2f5483f8a9a 0x211e0c88aa88b17)) (q (w 0x3212424c3f51b9d 0x3b7c3c945cb8b96 0x2942427c7bf0f82 0x13c5824851855a) (w 0x1324344813b02ea 0x3c407b850b0746 0xf143a2485b9662 0x17ce35085f290cf)))) (q (q (q (w 0x1f2c3eb8a211e21 0xa2433d861d0be6 0x171c1748c430bee 0x39cc3e5428989da) (w 0x223233dc4d50be7 0x5443dc80090a66 0x194c12d8ecd0686 0x13cc0668f850bf6)) (q (w 0x6c20f89250d42 0xba427682890cf6 0x13c42e3818f0326 0x171c07085c70cfe) (w 0x14ce4e7844a8513 0x17ee2e3867f09aa 0xa2614486538c72 0x33f233dc56915ad))) (q (q (w 0x19ee2e3867b1456 0x13543ee80430f95 0xa242e386530cfe 0x48a144c5fb0fae) (w 0x20dc3f845c7843a 0x1c8460986308bf7 0xc3435686990e5e 0x7dc38646538612)) (q (w 0xbca350c18f0bae 0x1e62356c2f51b7e 0x158a397c7911096 0x15943ac42c38586) (w 0x21ce24388f2906f 0x13cc07e80cd0d05 0x298443546138c26 0x21ae2dc865d0af6)))))) (q (q (q (q (q (w 0x100e201843b0c09 0x2c0a1d5c3ab1335 0x81c28e48838812 0x1f22443c009183a) (w 0x209a444c0251242 0x8640fa48958b46 0xc4424385e8912f 0x2286085883a9133)) (q (w 0x35aa064c0c902d9 0x16842f5416d84d2 0x1ec442287a484d3 0x22a67448810914b) (w 0x9644480250f49 0x2d022fdc5fb0f69 0x5a43e548898ba6 0xdbc21d8dae9157))) (q (q (w 0x22b65df891b06da 0x64c45acd2b0291 0x23061778370917b 0x29a2461cc930329) (w 0x23161a788610a86 0x23361888e4506e1 0x193a469c217169d 0x293c0bb48e18abe)) (q (w 0x39407348e586e2 0xf0437486a481cf 0x16241ec80530286 0x10c3554143904e) (w 0x111c27b86808d4b 0x13de00d8506888f 0xdc2340c27718a5 0x104c305427384e6)))) (q (q (q (w 0x7fc43a44138a4e 0x252426646e98412 0x105c1c44875882e 0x1f60c7807c91d7) (w 0x6fa482c93308b9 0x2c2417c8d790096 0x1a1444741bf933e 0x12b604184ac911f)) (q (w 0x1a140d98acb0a8d 0xdbc3dc45478ace 0x1cf4524864e921f 0x20ce13888328e7b) (w 0x24461a4848d1091 0x211248cc5d902d1 0x6fa48fc7d31442 0x5dc1b8808d046e))) (q (q (w 0x3a4c0b9492181f2 0x4450c492582ee 0x1184242804b026e 0x1024598817702e6) (w 0x24a60d28936924f 0x154429383a50cad 0xecc58986d48aa3 0x1b2442f820b0a32)) (q (w 0x15ec35584490c9e 0x7f463843b38d0a 0x1b5610488f483fb 0x1a1413c833d11bd) (w 0x1a1455f807c867b 0x4d40058dd090bf 0x2943d381c30952 0x20c094804b1852))))) (q (q (q (q (w 0x1e543ec8b09133e 0x1bc42f818f0f72 0x6c23f87cb090a 0x1aac25d8756814b) (w 0x13dc42f8519014a 0x12b458440a580de 0x217e3428795032a 0x183c00d806f0f96)) (q (w 0x378200dc47f014a 0x27843dc40a58d0a 0x1e5418086790542 0x2fd44b6899f01c6) (w 0x14143e587a70ef2 0x267c0948b7291bf 0x1f0c2fe836c925b 0x32e0658156926b))) (q (q (w 0x5cc49a82ed0669 0x2c2a2fec5fd0f62 0x24d61b7836d039a 0x29fa49bccd300dd) (w 0x1a5201dc0b10076 0x26ac17c8d89034a 0x392c11e40b181f2 0x3a46a7493991aa)) (q (w 0xd3c0ac493b861e 0x25060808476927b 0x1e7c3c689f105ed 0x140628285009287) (w 0x1f2480c5051201 0x141440e407d8bb6 0x21d62828874903b 0xdba050c5db0141)))) (q (q (q (w 0x25260ba89459e1e 0x1f043d7805d1005 0xbe24a9c8050f3a 0x221c15e495d855e) (w 0x1b0442080ff1d9a 0x6dc2a38db9176a 0x1bc2828685113a 0x258620f84cc8a8f)) (q (w 0xbd24b1c07b0c25 0x1806188865b0c02 0xdc41ae831d0d21 0x1f424b4cae106de) (w 0x23624b5c54b198e 0xd245de48d981c6 0x23645288e19016e 0xccc028833491b3))) (q (q (w 0xcd4176817292df 0x38d42a2829e92ef 0x1e5c4c6429f840e 0x1a2437f80848a8b) (w 0x135c26c84c90d5e 0x1f5c18a8760810b 0x13661548826862b 0xdba258c4b11641)) (q (w 0x3ba21afc35f07a2 0x1a146e643d1840e 0x1504704851c8d5f 0x1a1454e8467152a) (w 0x119e2af850509ee 0x13c20284910db9 0x26fc6fb850b07aa 0x1de22a0c4dd02ea))))))))) (q (q (q (q (q (q (q (q (w 0x127c01a46ff9506 0x1bfc122888d1b16 0x1ee41738643155e 0x9fc141819514ea) (w 0x135433e8cfd04b6 0x1de4282812114c6 0x22362298f1309ba 0x20ac5198643151d)) (q (w 0x22344bdcc0903c2 0x48467e867f0b42 0x13dc28e868509aa 0x1a144bd488d8a0a) (w 0x33f428284f70a3a 0x2dc24bdc67f0b42 0x29d43dc8aaf048a 0x96c13f8283032a))) (q (q (w 0xdba122ccfd12f6 0x2be285836d015e 0x103c37383bf0d2d 0x12d478c84b7001a) (w 0xa0e0988b9502e6 0x17e412d89670f75 0x584093854b075a 0x28ac51987cf0a1e)) (q (w 0x124424682830ef2 0x1a143eb850b1e42 0x114c789850509ee 0x91429982838bc2) (w 0x1f4428284f70a3a 0x18940934245911a 0x17e42d0854b0cde 0x101450243ad8bee)))) (q (q (q (w 0x19944f6861d0dce 0x96c1b7837102ca 0x11fc1d48161075a 0x119c3e7850f0a16) (w 0x1f4428284f70d0a 0x1f6444987b9111a 0xeb62298f13048a 0x30ac0ca8037158d)) (q (w 0x16845ac8a630072 0x3a8c4718c3d1162 0x224c3dc83ad0fae 0x1a1444682450fb2) (w 0x2dca01cc50509ee 0x15e439384051422 0x18743328064848b 0x263423f83a9048a))) (q (q (w 0x9162f087d90242 0x16e428d8bfd1185 0x9143fc820511ea 0x3c4c28284f70072) (w 0x119c5b8403988a6 0x259c12a87b904b6 0x330c640876103c2 0x13dc3428bb50f2a)) (q (w 0x20c09987790a7e 0x141440b80e31096 0xe43d384531e26 0x13c2078972848b) (w 0x1f640908971096a 0x7f4122851a875b 0x205c78c800d075a 0x3c4c27b85791096))))) (q (q (q (q (w 0xe429f87a708a6 0x28ac32142458a0a 0xc045c5860688cf 0x14ce33e8a750c3a) (w 0x1354141849d0895 0x28cc3e7850f0a66 0x13dc28e819508ce 0x1de412287d10a0a)) (q (w 0x3c4c40b80e30266 0xa0e01c87a708a6 0x355412a88150f29 0x1b72299c68504fe) (w 0xea41df8405081e 0x4844c68971096a 0xa0a1dfcf190fb2 0x3429983bf173e))) (q (q (w 0x212c40b808301c6 0x114c78984f70d0a 0x141401c853f0f4e 0x23b201cc2450fa2) (w 0x7ee0fd84fd04ee 0x11cc4a581d30141 0x147433c86c1176a 0x141427b851b036e)) (q (w 0x13dc28d851d03f6 0x74e01c87d30a0a 0x43a0fdc2470f4d 0x11a4180410f83a6) (w 0x181c2a582a10cce 0x309c3e8850f198e 0x65c66786190c3a 0x64c3e7850509ee)))) (q (q (q (w 0x9140a48dba848b 0x9160c9850509ee 0xc146dd86b31295 0xa0e0c9850509ee) (w 0x20fc3e88c2700b5 0x9143eb8283032e 0xe43e9850509ee 0x16e08787cf03a6)) (q (w 0x1abc2cc825b04d1 0x153441f87d1040e 0x31940fd42458d0a 0x211c66787d90242) (w 0xaec00482450fae 0x65c0d581b5032a 0xe43e9850509ee 0x1f3c0e986790f72))) (q (q (w 0x14fa02dc05b021e 0x5dc0b98083097e 0xbfc071810b1746 0x16e282805b060a) (w 0x43e0c981f70e09 0xab40718ac10c11 0x187408787a7102e 0x219443f84a10762)) (q (w 0xe402d87951e26 0x6ae229850509ee 0x330c0748e630f4d 0x114c78981ab0ec2) (w 0x398a0e9c05b0f2a 0x48448541f781d2 0x65459c83ef0fb2 0x21fc25081d70c3a)))))) (q (q (q (q (q (w 0x1e540fb876110ca 0x74c282803900b6 0x259c19887b883a7 0x3bc3b0804d0d12) (w 0x330c640800d0ef2 0x2f144258133102e 0x34b20fdc7a70a7e 0x214c16b8491091a)) (q (w 0x288477985e911de 0x9163eb87950f72 0x12dc134c04f1979 0x1de426e828387f6) (w 0x5d478c824512ce 0x1d840e987d30462 0x141427b81fb03ee 0x114c7898039032e))) (q (q (w 0x16c3ca80ef01ea 0x65c0fd881b02e6 0x114c789805b0f2a 0xa0a0e9c50509ee) (w 0x1de479a84dd0262 0x6ac0eb811883ef 0x259c510886510fe 0x3bc074876103ee)) (q (w 0xa8417c82f301ea 0x114c789819703a6 0x1e5401c87d30462 0x774047411980b6) (w 0x43c0ca8cc502b6 0x219443f82e50eb6 0x141427b86851442 0xb845f2408f92ce)))) (q (q (q (w 0x2d9c35c818d034e 0x9c413687d102ea 0xdc41b683791d16 0x1a14150808f05e6) (w 0x259c3dc850509ee 0x1e5407a80ef03ee 0x8c401c87d300b6 0x102087c4531e26)) (q (w 0x21c2020c8c11d16 0x96c12b83410126 0x6ae13983710e8e 0x331c3e781b90dfd) (w 0x181c2868a910fa2 0x219443f854b0c3a 0x1040d582ed1442 0x5744b387b9021e))) (q (q (w 0x1a1407a80ef03ee 0x114c789850509ee 0x1e5401c87d30462 0xd02020c11900b6) (w 0x259c3dc88e5011e 0x5cc09481310ef2 0x114c78986850082 0x1ee2020c11900b6)) (q (w 0x95c12d89d710ee 0x21745dc80830ef2 0x3c4c34280410ec2 0x16c3ca803908a6) (w 0x20c47c40398232 0x1e9c29f884b1902 0x16c3ca81190072 0x3c4c28284f70d0a))))) (q (q (q (q (w 0xee40c6403988a6 0x244c0ac8b6b0696 0x22c07287950d2a 0x212c40b8cc3011a) (w 0x99c4b287d28083 0x14fc020405b84b6 0x114c78985050f4e 0xe403787610f1a)) (q (w 0x1045cc81488083 0x244a047c0390f1a 0xe43c6808f00b6 0x6ec0d98496811f) (w 0x43e02081490dd6 0x166c51b88590151 0x1b4115828b1cea 0x10428284f70d0a))) (q (q (w 0x1b601c806f0306 0x350c63284690cc9 0x6ec0d9800900da 0x19e402081490dd6) (w 0x1e340478bf70106 0x10c2036c10f0072 0x22c28581731e32 0x3cd426e8131011a)) (q (w 0x3b543e9408f8ef2 0x19f41d083f50c7a 0x1f6426a80a98992 0x10c434485450a16) (w 0x5cc78c80e501ce 0x1354054812081cf 0x143c39387d88153 0x72c259844b0bfe)))) (q (q (q (w 0xe4c1f883d50fa6 0x11fc24784930f2e 0x1c7c37780a90a16 0x4dc5b386890d2e) (w 0x1934046808b01ce 0x17e474789ca8153 0x4a43e98ac30bee 0x279c0ba825b04ce)) (q (w 0x1b43e7808f0152 0x3c4c28284f70d0a 0x104037876108a6 0x1b601c878d1226) (w 0x3c8418f84291ac5 0x244c03687d71d46 0x1bc3b0878d0a0a 0x2c3c3dc406d8072))) (q (q (w 0x2fdc0948e7d061e 0x3a4047817702e6 0x1d84020806d0f2a 0x3c4c01c878d00de) (w 0x39434a403988a6 0x1ef409e87a48083 0x23e34484c880db 0x1e0a054c68d0945)) (q (w 0x2ce2073c78902aa 0x7c10e410f8942 0x46601c812508f6 0x207a092ca7f10cd) (w 0xe4280841f15ba 0x60e28c85b482ab 0x6ae01c89470711 0x29020d9c0d30855))))))) (q (q (q (q (q (q (w 0x9443c641b98072 0x74e0d28cbc8377 0x32c20ebc0390d0d 0x106c23b838901a6) (w 0x34e01c810101b2 0x1d8206cc0391549 0x99c4f3410190ca 0x7ee31586a683bb)) (q (w 0xe40b985cf0969 0x9161898658843b 0x117a12bc92f17dd 0x13946d98c3b0746) (w 0xa2e094843c8507 0x321a198c039196d 0x1e9a1d8c00f0022 0x117a1dfc1291062))) (q (q (w 0x1b8407b8391090a 0x134c37a8f130d1e 0x16241ec83bb0782 0x1f3409483bf104e) (w 0x2fc303843507fe 0x16221dfc50f0c16 0x1f2a1eac05100a6 0xec4445890115fa)) (q (w 0x1bd437d868f0016 0x50c1ec83bb0782 0xd1c0f088270b12 0xf541df82a1017a) (w 0x1f343c681290a1e 0x2d9c5b641438f4e 0xefe0e6895e868f 0x141a207c8911d49)))) (q (q (q (w 0xe43e5441b8072 0x8b6116878c8853 0x322a218c1511e3d 0x13b2234c7610072) (w 0x11ce35587590aca 0x4a4247caff0cc9 0x118415081da8927 0x125e1a58a3883b7)) (q (w 0x74e09c813503a5 0x1e32251c92d0f19 0x26343b844b396e6 0x1176300845c896f) (w 0x241225fc85b1665 0xe8c008804b07b6 0x13760b981770a16 0x10a4075845f88be))) (q (q (w 0x10743d5446988d2 0x13de26a86aa883b 0x159c28b89ad134d 0x32f227ec0390d0a) (w 0x1eac33645058022 0xc41e284c50446 0xc634284fd0a2e 0xe8c44186df0991)) (q (w 0x3382111c50b1666 0x111470044c580aa 0x111603b8eab0b7a 0x1a22234c4690ec1) (w 0x3fc44344fd9d66 0x20c44e8db9176a 0x11a401c868502ee 0x38c5da4533836e))))) (q (q (q (q (w 0x11a403785330a8b 0x166672b84288a67 0x14cc2cdceb108bd 0x69a2ccc4290b32) (w 0xc3400785b59556 0xab409a8d4f05f2 0x147c11887950f4e 0x1ee40b981770096)) (q (w 0x123e2478e808b7b 0x269c0b981290b7a 0x11fc01c87cb1d62 0x11a42cc853300de) (w 0xe422f87ca8b33 0x14cc3e58eb10b32 0xda42a145338072 0x1e0446545439a9e))) (q (q (w 0x14d63a185348b33 0x16f63eb848708bd 0x173e5bb8e6702e2 0x11a401b80970329) (w 0x2d4a2ffc69b0bef 0x3e422e460181f2 0x1ee43eb8795090e 0x141c3fc85ff0852)) (q (w 0x1bc299851b0072 0x19f4032445d88d2 0x1f743e284d50c3a 0x1f2c3e987cf0fae) (w 0x117601c853308ba 0x37e433285690c81 0x11a46fd8a99032a 0x1bc22e8c5d149a)))) (q (q (q (w 0x146c01c850708d2 0x309c0ca45ff8a66 0x11a401b83f90e46 0x17fc46546198a36) (w 0x2c240e986008c57 0x1e9c3e78795133e 0x1f2c118862b013a 0x1a6c22e85ff0c32)) (q (w 0x14cc28d80390a0e 0x65204ec46900de 0x2abc54c8af5081e 0x31241cf8beb097a) (w 0x17fc04e8205058a 0xe4342850708ba 0x14cc28d846900de 0x74e1fd8cbc813b))) (q (q (w 0x117c07880f70d11 0xeac20188850092 0x58401b84870fba 0x1f440ca87d70a1e) (w 0x1bc1fc87cb0f9e 0x14cc04e803908d2 0x199c02a87e2858b 0x38c2628304881f)) (q (w 0x103e207847f08be 0x11fc22a8a0d0cc9 0xf5c20186dc88ab 0x115422f850b01e2) (w 0x1f44004850f0092 0x1f3c207838d0722 0x1f2c162819512aa 0x11a403783f9107a)))))) (q (q (q (q (q (w 0xb16299809d0072 0x331a1ebc5330f9d 0x65c1eb87d11172 0xb140c982791b76) (w 0x274234806f0d0a 0x3c644f48c3a87af 0x22207c223124e 0x121c3eb8029081a)) (q (w 0x3fc081845f0a0e 0x11a4037842f01c6 0x10a45ac842f8072 0xf5e1eb846900de) (w 0x199c1f682e70b8d 0x2b140ca81c30cca 0x1bc23f84870fae 0x4443e5853308d2))) (q (q (w 0xe400183d7000e 0x1354706405f80be 0x19c02f850b0102 0xe41eb87cb00c6) (w 0x171c333405f8836 0x1f5c562819501b6 0x4443e5847f090e 0xe400183d7000e)) (q (w 0x1bc02f87e511be 0x70a031c41b08d2 0x18412a825904fe 0x20426a83ff09a2) (w 0x237c0a580630a16 0x1bc342800300be 0x14cc1eb87cb08d2 0x237202fc41b0072)))) (q (q (q (w 0x18e34281c3012a 0x19e34280270605 0x48c00c801d04b1 0x18c0ca80db00ce) (w 0x2b14386828511be 0x1a1423f84870fae 0x1f2c299846900de 0x84420d803907ae)) (q (w 0x1f2a00cc09d00be 0x3ac43e5401d8b9e 0x1f2c00c845f0072 0x6f200cc03907ae) (w 0x640c7827919e6 0xf5c299846900de 0x654249899e8033 0x17e01c87cb0f36))) (q (q (w 0x18e0b98129091d 0x3e40c38b5d0a4d 0xe43e5806308b2 0x1f5c562805f08fe) (w 0x11a4037847f090e 0x14cc2cd80390f96 0x641eb87cb013a 0x9e4350405f8072)) (q (w 0xf5c234806f00be 0x25aa00cc5330032 0x395c3338dbb032e 0x274299847f0f9e) (w 0x100c34e405f8326 0x20fc1fa88731042 0x1f3c3e887d30a1e 0x181a033c50b07b6))))) (q (q (q (q (w 0xc0430e82a11dc6 0x38c03387d719a6 0x10a402f845f0f9e 0x1bc299809d0032) (w 0x17e162821308d2 0x524333845900a9 0x1bc23f8e5700c6 0x29cc574405588d2)) (q (w 0x15422f80e31196 0x17c217818f0f9e 0x11a403786850852 0x13f202ac5330032) (w 0x22fc26480f101ee 0x20d440c88030812 0x1f2c24284870f52 0x12c1f8806a80bf))) (q (q (w 0x267c30081a50c16 0x1e9c28782ad1612 0x12143e987d10f2a 0x14cc00c87cf0b36) (w 0xe402a87cb013a 0x1e540a1899e8033 0x106c25587cf0fa2 0x14cc234806f0462)) (q (w 0xe402a87cb013a 0x18a00cc019064e 0x1a1407c8b09095a 0x18e4c7847f00ab) (w 0x11a2033ce051189 0x3b64234408192ce 0x224c037409d8032 0x6604e801908d2)))) (q (q (q (w 0x640db82bd05fd 0x50e00c876a813b 0x2c8a0a5c27909f1 0xc441fb41bd890e) (w 0x1e6c59187a084f3 0x28ac54c883684ff 0x6423486ab09ce 0xb161a788ac857b)) (q (w 0x642ae84490cf9 0x9d6342827485cf 0x6dc0ca82771541 0x1bc13b896485ff) (w 0x237c20d430388d2 0xcc231824e87af 0x1a140c781af04fa 0x11a403780190072))) (q (q (w 0xfb601c801c835f 0x276234806f013a 0x232c0bc807902dd 0x50c2528a9914fe) (w 0x36c20d809d0c1e 0x27600c846907ae 0x11a403786850295 0x11a403782ff1196)) (q (w 0x36e1f6809d032a 0x15dc436806109a1 0x210453f82c90012 0x36e472385df0a8e) (w 0x11a403780190072 0x285c46540618836 0x50e06d809d032a 0x1e443ce82c50f3d)))))))) (q (q (q (q (q (q (w 0x5e401d414b8f26 0x267c094816a8077 0x9dc181814b0076 0x1f2c0a1817900ee) (w 0x1bc018864d0072 0x18415e87d908d2 0x2740ca83d70032 0x1662018c41b01b6)) (q (w 0x11a40378031035e 0x9f450f80088063 0x3fc465846900de 0xee6aa898b012e) (w 0x1fe41428a1f0bed 0x241648e3880c3 0xe42de87ca80ef 0x6423280e3012f))) (q (q (w 0x6543fc88ca813b 0x276234806f013a 0x21b41e5829f143d 0x1bc3428037107a) (w 0x35a06dc41b08d2 0x109416480ff028e 0x9dc01180d10012 0x5e403080db032a)) (q (w 0x11a403783d7013a 0x1bc01d80190836 0x2ab466f403b88d2 0x6446f84f50fbe) (w 0x11a2030c8cb0836 0x1094161409d828a 0x64c2ae80a10012 0x106c234806f0032)))) (q (q (q (w 0x1bc52d807c8143 0x28203ec41b08d2 0x28603e81950386 0x96401389cf0069) (w 0x158c40782e30b1e 0x1a1426a84bb09da 0x1f40ca82e70aba 0x11a403780a10126)) (q (w 0x6401d8061013a 0x1f7a013c41b0062 0x9c03e81950032 0x1342013c0310076) (w 0x10942c8858f01fa 0xe478d407d8032 0x19fc03e82550106 0x1f2c3428e7309aa))) (q (q (w 0x9f450f80090072 0x11a403780610066 0x9e01d80270836 0x1f643d3805d0fad) (w 0xec019c7950f72 0x16fc32e4027804e 0x11a436484a51532 0x2b145a1403b8032)) (q (w 0x11fc3e980830c1e 0x6422f847902ee 0x1e9c3a3846900de 0xec3ec80390f96) (w 0xee01387b90836 0x81c33189090ae5 0xdc2aa84a51532 0x1bc00c81910c1e))))) (q (q (q (q (w 0x1da01bc4690836 0x11a441e80190046 0x65413e88fc8047 0x11a403780370046) (w 0x24dc2b8869a8047 0x65416480a50012 0x106c00c8d550602 0x186234806f107a)) (q (w 0x8c03080e30075 0x8e0138031006e 0x9c234801b08bd 0x1f2c0118eb10062) (w 0x29a2011c0190072 0x65461287d904d6 0x1ee43d387d70e8e 0x1194234806f1196))) (q (q (w 0x642de80e31aaa 0xe43e5846900de 0xde01887ce804f 0x7ea01dcc510679) (w 0x17a41fa8b23063a 0x1f7401d87d31042 0x84c3dc87d7090e 0xe43e58037032a)) (q (w 0x9c20d85190e7e 0x38c232806f1aaa 0x11a40188023012e 0x10b2013c3ed0032) (w 0x1a140488db11d82 0xd842408c40806f 0xb7c338403b88be 0x9bc1918e070afa)))) (q (q (q (w 0x21841a782c5180a 0x1c7c1d987d914d2 0x65415081970da2 0x355418083050d2a) (w 0xec07180f101ee 0x2402480370e8e 0x1ee43e787a70fa2 0x193401c87cb0226)) (q (w 0x146439f870105d2 0x106c00c80310046 0x11a40378027107a 0x11a400d859a8047) (w 0xe401187cb0032 0x1d9200dc0270062 0x103460a800915f6 0x1bc00c8039058e))) (q (q (w 0x1f2a011c41b08d2 0x6c01180391dce 0xc635a86ac804f 0x1f2c234805500dd) (w 0x137403140378072 0x1f2c07c846900de 0x1e5401b847f0072 0x6e00d80270046)) (q (w 0xfbc1a184c70ac5 0x81420d80190582 0x1ba011c46900de 0x9e00d8469089e) (w 0x2041eb80751d79 0xde00d80390f96 0xdc227868b1195 0xee00d846900de)))))) (q (q (q (q (q (w 0x1561eb80810035 0x11345db8e0b0245 0x1a6c1e885771462 0x7545aa80950222) (w 0x56c4478d4d035a 0x65417d896704f6 0x643428023040a 0x1d401d86790836)) (q (w 0x1bc00d82750072 0x8e02a802708d2 0x185c5ff847f10bd 0xdc4b380230a32) (w 0xec02a807504ea 0x1f2c234806f0032 0x6601c801b0cf2 0x2d9200dc9f30a29))) (q (q (w 0x644f2402395c2 0xde2a28172804f 0x1f2a01cc0191941 0x6465b403b9232) (w 0x241a030c78d00ab 0x3e401d4063869e 0x1be00c89a48077 0xd2c0e381ef1971)) (q (w 0x23bc6408bc501ea 0x288440b884b120e 0x14fc3eb87d10f2a 0x1eda03bc7b90f4e) (w 0x1f63da80a712ae 0x2e415a8d8f0d8d 0x4f401b408185ae 0x7ac1e183bc8123)))) (q (q (q (w 0x28e405486f10127 0xc741a5840f0d22 0x22c046831f0632 0x21146bf88171e32) (w 0x2443c6826703ba 0xba428f87d30fae 0xc6424b4091827a 0x48412387d8812b)) (q (w 0x2443e640978fa6 0xf2048c0270f4e 0x1774069842b0886 0xf600c817908ee) (w 0x38c2ee8a2b11da 0x46c3e587d908fe 0x18c2f482f50ec2 0xab456d89071132))) (q (q (w 0x1f4c3eb87951442 0x9c04887a7027a 0x18e3dc87cd0032 0x32aa048c0270fa5) (w 0x24c6c7409d8032 0xd2c0c681a90dee 0x99c0458319063a 0x3c643c688451afe)) (q (w 0x1e9c29f884b006e 0x1f34174851f0fae 0x1f447598cbc8127 0x3401d80ef122a) (w 0x212c40b8f1904e6 0x17a4248848d0f4e 0x1e5448f8a211132 0x244049853f0fae))))) (q (q (q (w 0x1ee43e6802700c6 0x375c0118a6880c7 0xdc2011c08d0fb2 0x188454240939442) (w 0x1a2437381730176 0xd2c34886991bae 0xfc41fa808d0116 0x7746bf8319063a)) (q (w 0x6434340a1908a 0xd241388030814b 0xe43c640a98696 0x34e07c827881a3) (w 0x1e346cc88e30fb1 0x35e1b7825b0d82 0x1de45fa811b015d 0x6e2057c4d50f4e))) (q (w 0x17cc1cb8f3d093e 0x2bc27a8a7f0066 0x19f2057c4d500c6 0x28cc1c440db8882) (w 0x21e44ad80db0be2 0x64037851d00c6 0x9475d80d681fb 0x96057806f01fa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(12,223),(13,4206335084793312657414),(14,16644751542),(16,2957639),(17,76166791040553890244419599),(18,5030634338627100288670705478688833),(19,1974503),(20,1121499123834839191),(22,119859251167384),(24,252556695005068243667419234344),(25,1135043458425634998),(26,7969898747490334834823),(27,127005875363866),(28,1925295),(29,1058472913675935767),(30,314457465226931374106324128891371036745843),(31,1035949972367917177),(32,1823971594523983878),(33,121510666362994),(34,15089945594790259646513),(35,1035927976699158551),(42,1974447),(43,1139547605325471858),(44,131954280636463),(45,1121523305170739247),(46,563016478237351991),(47,74962034874235883896070233),(48,1974318),(49,1117019715812196538),(50,138555109056627),(51,37783175123059151278137399),(52,1135026965348057115),(53,34759827421229969580310534),(54,981890284365807643),(55,1925351),(57,544997681681326127),(58,139102583791803),(59,614088989689641281689301704795),(61,1017931725836279922),(62,623996740285035259456425492538),(63,284758549830683712087677796358),(64,34456636605016344623243279),(66,33853354453474476585771014),(71,3431504264859693957126),(72,1892464),(73,1116998272918495280),(74,20106642402977068450874418804694573098),(75,1135039062122963003),(76,9335020892325443477618),(77,1135039051855257647),(78,1892527),(79,1117019166324744326),(80,4464630041921628626991),(81,1117024659184295983),(82,238),(83,9150449853955188408377),(84,18777414407192152577966108694676906030),(86,262461424392744853085664690216),(87,9150625513582781481025),(88,289709102242615255323354742794),(89,282266651374322594358569009170),(90,986362543550120025),(97,4612104892779514535976),(98,134700644655253),(99,1581110),(100,544757698139343629662230347916),(101,1035946122198278258),(103,8634076146022420242579),(104,1925166),(105,544983388030197815),(106,1139547611097555148),(108,9187518998982964994201),(109,139102986608851),(110,102816619257970),(111,126451555590243),(112,139104932954226),(115,9298276037809067155484),(118,124258908258418),(121,391845606865551379),(128,136904768675864),(134,119859250954267),(135,1139547609352282265),(138,8117382631936224346265),(139,9150666030035837517881),(140,70427898954353883036696720),(141,105563585749051),(142,981886985562406939),(143,14362787866),(144,16913219677),(146,71032472544650382047158386),(147,31435871780659590830063688),(150,4169364996969925386246),(153,6107389981),(159,9150666050929243381894),(160,1824007880823758854),(164,136901748514982),(169,102265051635847),(170,8744743097464490475634),(171,1035946121862733938),(172,100609340956698),(175,117268202845092329975832614),(176,7181451341),(177,2454461274771610029127131088437254),(178,56631425966121),(179,626472622171607639805522198643),(180,15973671026),(182,508963386433069073),(192,148570638399424978352305422342),(193,76171477274750968814780530),(194,8634112156672665083962),(195,8634112154473641828406),(196,13282196227155414196269),(198,222104838832168),(205,9335052420824926757018),(206,544992186337779753),(213,968390482211733654),(216,1121499123834757255),(217,981901281160552563),(221,792727004046802990),(222,4575337528514627559511),(223,34457595853724774448676870),(224,3948067134974747607087),(229,108807751488354105707528262),(233,4169171336137829072902),(235,1949911),(236,15053083657681976754216),(237,445904196563525654),(238,62126769430542),(239,14905446625006609326090),(248,17531121683048928624328710),(249,67959114041414731755368597689827967020),(251,5755893107786139189254),(252,282267860410764114538807771142),(254,1139543212648317146),(256,72544035498885957049204750),(261,9335174019114646208626),(262,517946396297633818),(270,972895723186774042),(273,517970038348251223),(274,517963990765748283),(276,4362461201),(278,8892172917275247042606),(279,79724190687278),(285,981902378725490711),(290,544999333566013481),(291,563012082002829371),(292,8080642278820318175346),(293,623996741539576004203577925746),(294,132506923524311),(295,71939720181063231424790694),(297,2535600817008983998871387580670009),(299,7121163845020806406158),(306,950328248973025330),(308,2767218786535970299910),(309,563016478237270033),(319,614087779435349809391328755766),(321,1837537373685735446),(324,139104395567159),(325,8191340705429785370646),(326,1139547609352470697),(327,106114953084974),(328,4612194984013112729647),(329,9187347842953120178191),(330,1121522765482598514),(332,72544183234957690970783804),(333,616567892562534070508934848722),(334,8634112159971199967296),(340,2515303550009019421672902249234470),(347,75264155635162102235725938),(349,118209782390931),(354,37783359595007339110342715),(355,102816619585650),(357,102816350888050),(358,1040455772025577647),(359,819754100241612915),(360,837768498751094899),(364,112434676557185976996888658),(366,9335174029558597247157),(394,136349642858551),(400,8634112174271495036978),(408,16174997679),(419,27505460707176517778759686),(424,37783175028475312430604314),(426,2535598340524442603861469882122289),(427,8486340029207381065789),(431,68723839049754),(433,37478951172067865624117276),(437,562985691509096496),(444,1058448728513847352),(445,1139547611097399479),(448,15772401710),(451,19647221482718797465067526),(463,9298240006267967332527),(469,56631426211913),(470,5111706996737877806168127817506822),(471,5534662808035803062311),(472,517972787932028935),(474,9187564043225642893426),(475,9335052420824390131869),(476,35737282355225),(479,31339235852329),(483,8634076146574324023435),(484,9187455941986816770182),(486,121510666264714),(487,8634076146023963771018),(490,58830448975883),(495,4575283480916958478376),(499,139102986526891),(501,508942495175229478),(505,999899734335611001),(507,292766415130648598),(508,837770147750289523),(512,8670893063630325391475),(515,4612231017211802509372),(517,8191336271652905345139),(518,986391134678147211),(521,534855082268629758326092873778),(522,282277532887434866873424109578),(524,118211795902578),(526,1121520566727778418),(527,120410953375858),(529,36272091640022409817948212),(531,121510397894811),(536,986391135013634187),(539,123617277250579846629040168),(540,36573843308419173688156200),(542,8191340741713736687638),(543,1499200),(546,5050916750347810930898563658555506),(547,1139540462661181597),(549,139104932995288),(551,106114617385105),(552,139103993290957),(559,5906292758),(563,1139543210299138205),(565,1121523315976364201),(566,61357228578518425515024411),(567,6899775906637048275042),(569,9335174024612539990130),(570,16175194158),(572,563012080190840849),(577,36573289955642605348159528),(581,74055450753084659509764157),(586,58337349314986192985776143),(589,3173164278885084381190),(593,1058448722608185390),(595,12550856818),(596,9187451394952520015931),(599,544757696995541912651406917772),(600,6604452346227344367643),(601,129205166882862),(603,1134990675088703512),(604,981868283596857368),(607,63228026224727),(608,181425458995210),(609,121509659238538),(613,67103500542408130997485714),(620,307043890308155370335036063782),(623,34758831188952601950822447),(625,4612167936026800963631),(628,75264155662188648540119154),(630,139103053766856),(633,1017933926738837618),(635,139104931954781),(637,549711876442984031727257051178),(639,68725584355387),(640,986407080079573106),(642,2619644833946293886986),(651,129208120270962),(653,15436898419),(654,15705333875),(656,563012631691493435),(663,9187564043226314383574),(664,33853944816841031007215656),(666,614090803558139171936910303347),(668,9150666053128802877545),(669,963856092365529116),(670,562999985562935346),(671,14631256091),(672,299616249481949096852177698822),(673,284758247968199723100043329558),(676,869293696007659535),(680,544999333499256905),(682,136905640812658),(685,9187564043219535142971),(688,1135039612953878729),(694,1117027411990839411),(695,842271545871089778),(698,1035948325248360595),(701,139104933027954),(703,13356163207),(704,3948049129371794194446),(709,297139765567851497672801648684),(713,8486321959278500765718),(715,134704335839346),(717,12214534231),(718,986406529451376754),(719,8338928240844812271730),(729,33853944816841031007174696),(730,30829305680793252013359110),(731,1121511768218574962),(733,67103426741923787801411699),(737,8744756610466489933939),(740,1139534964968824946),(741,9335151492319476555933),(744,124259646742642),(756,544997683224911928),(760,579423041886100378984556101747),(762,9335174018015335997554),(765,9150566947543755718738),(766,72542633564357355064713242),(768,517961789863288870),(769,67103500542410331765948531),(774,76473745654661923538010226),(775,136903694655602),(776,8191345281052122964082),(777,8338914727845095194738),(778,1017933926738862194),(781,842269347921576050),(788,623996742056138889702935494706),(790,1139547610090455154),(791,112434676561689027270869044),(792,112434676557185976996626482),(793,1099009712664731762),(794,986407080079450226),(795,1099002568590942322),(796,1139547061341233267),(797,76171366540235082543718515),(802,1139547061005746291),(803,76473708756678420748140659),(804,76473708756678420748181619),(807,139104932921458),(809,20605468108578696989517223633793507372),(810,986406527370879090),(826,563009333223759931),(827,1049459124130234482),(828,1581239),(829,9335174030107010637969),(832,6457139642003507781767),(833,986406526230118514),(836,213856219643910),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,34456636623030742931537938),(842,222652312666118),(843,224851335921670),(844,224853617901608),(845,1058470171944280203),(847,1062978718233084019),(849,309521584033651431862675398703),(850,1139547609553887346),(852,216057524879400),(853,139104932823154),(854,88859811129698100147765288),(856,3187043),(861,3186987),(865,3186995),(868,139104932790386),(870,36270136028414079079350296),(871,1085468127255675049),(874,9335137998015013806219),(876,139104932307058),(877,69823546729544850863652978),(878,3099395317538511470598),(881,3219787),(882,222656742391880),(883,224306009833544),(884,8670811988390598467730),(885,118210050842771),(886,3318087),(889,3285329),(891,3318091),(892,3318099),(896,1121520564311597170),(898,842273197957398643),(900,8486466144289054720050),(902,71939572589096243238879400),(903,37480131907821365445066780),(905,1139542662825025650),(906,35738087784477),(907,4206317070396749398031),(914,569516196250901509626647462003),(917,1117024661197561903),(919,981886985562406926),(922,102816619323506),(923,9187564043226314096814),(924,36573880323514957748928556),(925,1139543209829310579),(926,76473745623133974548381810),(928,569519521498012310903213572211),(930,990912328974811250),(932,128103306305670),(934,12953485358),(936,842269348861263986),(937,70730646814484620961644594),(938,579423041849184339849221587059),(939,1139547610090717298),(941,1103481976277581939),(942,1135041810433212531),(945,117659959230487),(950,119859250954262),(954,981904029939548275),(957,1117024661869609007),(958,108809485518330779562426408),(962,842273197487636595),(965,9187464955233519591538),(967,76472712537912401219207283),(985,1040432126820360252),(1002,70730204092665331416711215),(1005,139104932815061),(1006,8120926295),(1008,102816485163122),(1011,102816485294194),(1013,1139531116678127770),(1015,8670956105778502656114),(1024,950359589014364275),(1027,8338910223695779127410),(1030,58034933374622454298820744),(1033,75264487708083373768818841),(1035,6107389974),(1038,8634062633022300176498),(1039,119311441690777),(1040,544999334170386520),(1041,1035947773545725979),(1042,131956831551590),(1043,517973337956999210),(1044,3099395317540793450536),(1045,1053968764360294442),(1046,75263823593769874975285383),(1047,463901001410535466),(1049,62126769496105),(1050,1117012560395837527),(1052,1747463180235800593),(1053,100617059221639),(1054,100617059246215),(1055,4464630041924447559718),(1057,8486321991165344604202),(1058,62126769504303),(1059,1139547611030405301),(1060,508952941743734833),(1061,6107389966),(1062,481917598943272974),(1063,579425458704555252495883436079),(1064,4243233054552609906714),(1065,544971292731129894),(1066,106114952986769),(1067,1080995317913796655),(1072,68723839295544),(1073,139104396075240),(1074,136904768675993),(1076,9335137999664885547210),(1077,9335174030111171895410),(1078,120407060603014),(1079,707150362641645626),(1082,1035948325248606362),(1084,139104395944141),(1085,9335052420824927125704),(1086,1117010367546597430),(1087,136905573982361),(1088,1085498365838975152),(1090,213310893555784),(1092,1085496717980836020),(1098,4612203994514123972650),(1099,10994750418568285085706),(1101,106114953109664),(1103,72544146395566073649102998),(1104,118209782341767),(1105,68723839205405),(1106,8855301948767514066991),(1107,544997684231585830),(1108,1135043459901522009),(1109,15972843606),(1111,1035930179346415643),(1112,138548934615101),(1113,102816619372691),(1114,1121499123834781831),(1115,1053945129088696492),(1117,481918149437284378),(1118,1121499123834855559),(1119,50583642497083),(1122,37783175091511413495488558),(1123,119856432029786),(1124,8486484158686758821927),(1125,1966224),(1126,9335137998007966375991),(1127,1918659564040838266886),(1128,32340684347767820887670790),(1129,32038784983802034270830602),(1130,481917598876090382),(1131,9150639008432972570679),(1132,30408260876442836635694517285195800586),(1133,563016481592983602),(1136,1139547611097522290),(1137,563016481593065532),(1139,463924642386993199),(1140,1071985919098314891),(1141,986406530055766216),(1143,66524816007216),(1144,1966097),(1145,544997684231733304),(1147,9335043356444288893010),(1149,16980344949),(1151,1085494518957400233),(1152,986406529451647123),(1153,139102986346675),(1155,517946946456313882),(1158,842273747377537158),(1159,12885393456),(1160,36574175408359295951527985),(1162,34457559077345613054541842),(1163,138546586230899),(1165,563012083009683516),(1166,1085496717980688557),(1167,9150666030035837132847),(1168,34457595885251622315941935),(1169,999917328870465671),(1170,222657211916310),(1172,9187577483647861055495),(1173,136903694131305),(1176,17833685210871661313736710),(1177,28110587807869520008265734),(1178,34456784205994930580324394),(1180,264938815628590130272194052114),(1181,517949695235383321),(1182,824227455648096282),(1183,1139547609620906184),(1184,8191327264458147045523),(1185,72544035498902454085812246),(1186,2398342468351689973774),(1187,999917328870744214),(1188,292766414593712142),(1190,1269782),(1191,999919527894032538),(1192,17531416866987303042629638),(1193,76171477274730076348792938),(1196,68725584314442),(1197,8634076146574324023500),(1198,517944196267687955),(1200,8191345281056015335538),(1201,8338914727844826472562),(1202,136905372786864),(1203,12953297049),(1204,1747465383017193520),(1206,3959660566),(1207,32989308665867),(1210,9335124487216131956941),(1211,270248417060904986),(1212,6107627549),(1216,1810520),(1217,117653650423830),(1219,8389328925),(1222,8389353560),(1227,8486502191785355919560),(1231,5838921754),(1232,544997684231815238),(1233,14161469587),(1234,15772475614),(1237,47832514355250),(1239,517964540790104090),(1244,75264487744112170787782809),(1248,8670969634721743126733),(1250,8191322758107928641671),(1251,76473229060259466683457736),(1252,16175161566),(1253,1121528814004240556),(1254,8191340772507713495179),(1255,1777756),(1256,8855473088860211470383),(1258,136905372827879),(1261,1135039063196975146),(1262,132504104632497),(1264,35738087735325),(1267,35737349513230),(1269,224855966466058),(1270,1842040971433844776),(1273,195164521971718),(1275,12282150963),(1278,139102986543307),(1281,8523395679382683443335),(1286,134697892724818),(1289,37783101318056363772248104),(1290,98414076256354),(1293,1139547609688015048),(1294,5838684179),(1296,136352328237113),(1297,12550619187),(1298,36271648864101102483046444),(1301,139103053611165),(1305,1085494518957662409),(1306,563013732679901276),(1307,9187550532427432255689),(1309,1085496717980573866),(1318,1085496717980950733),(1320,481917599077490714),(1321,563013732276854829),(1322,100616656707630),(1324,120409074057373),(1332,68723839295536),(1333,563016480049340476),(1334,138555177205916),(1336,134704335314994),(1338,1139531664017686696),(1343,121510733349021),(1344,32038452888361113923944458),(1348,1139544862318362829),(1349,9187519002281500024982),(1350,16711065689),(1353,132503232192657),(1354,136903762043084),(1355,8523395679932774801543),(1356,136903761952921),(1358,136905372786904),(1359,136905372664009),(1366,139103993299117),(1367,139104932823221),(1372,792713258406576143),(1374,17531343052985563827470346),(1378,136905372663977),(1388,75264524673637907425665083),(1389,3691200537),(1390,1067475172176052429),(1392,68727597441077),(1396,842273747377504394),(1398,9298023770806375309376),(1399,819738705199775883),(1402,139104932790485),(1404,1139547611365736648),(1412,5838921742),(1415,12953297041),(1416,36272091640008665385730100),(1418,309521281802277595749064212552),(1420,9150638968851158327395),(1425,4575337528514627559512),(1426,1237018),(1429,1121515062189244466),(1433,517963990832963654),(1434,132503030800430),(1435,307042983687456023622700843014),(1436,139104932790453),(1442,981884784526180375),(1444,9664061462),(1446,8191327264457341853834),(1448,102816082509963),(1451,75264635318068610969821394),(1455,66524816048153),(1456,224854087524358),(1457,68725651284021),(1458,1747432393037717551),(1459,222657211752454),(1460,7383104138712821802452667733532716),(1461,35738087759897),(1462,1819489987075645487),(1463,120409073991837),(1467,12214525978),(1472,106114483224721),(1480,12550750355),(1483,9335052420824927109274),(1485,102815948431406),(1492,8486502191235264069766),(1496,1139531665762582696),(1498,127005875363990),(1500,50031470288921),(1502,31131758528153741401669642),(1503,563013732679901244),(1505,164380478373928),(1506,517946396499173414),(1507,508942495712141337),(1511,864753258110713903),(1513,563016481593163832),(1515,17833574512392270791196678),(1518,562982392705753130),(1519,136905574113449),(1521,139104060399773),(1522,522480785875066930),(1523,34456525915544702910005271),(1527,463901001410535438),(1528,463901001343385614),(1530,12483526683),(1531,9664061455),(1533,1080966175620202523),(1534,1139540460647653546),(1535,16912711768),(1536,16913211548),(1537,14630756440),(1538,562985691509047338),(1543,1121518367436062921),(1547,132506990272685),(1551,995415378779332754),(1552,9335151511013455913098),(1559,32340979549721143571333138),(1561,968374537145409671),(1562,8670987648018593210506),(1564,138553096110173),(1565,224306345467980),(1566,563016481593196636),(1569,16175194339),(1571,1139544862251368620),(1574,8781442908838773792903),(1585,8670969634721742692491),(1589,544997684567400496),(1590,4464621031976145002543),(1592,139104396075228),(1593,1080983769819512859),(1594,139104932954293),(1595,1121528814339752105),(1598,8191345281055680061597),(1599,486447590205251631),(1600,517946396431958042),(1601,16979435613),(1602,1139544861982654621),(1603,517972787932479526),(1606,106114617516192),(1608,14362542169),(1611,8597218688323234226386),(1612,12953444525),(1616,15772401839),(1617,9335137998015013798062),(1621,15503966383),(1625,63228025888797),(1626,106114214731921),(1627,16175055023),(1628,160950038792278780000107315206),(1630,1697181528371671154694),(1633,50031738937369),(1635,517972787999858726),(1638,12282093703),(1647,1139543212647940268),(1654,4243233067748024541226),(1658,864753254016565286),(1660,118209782366361),(1662,139104395952301),(1663,9298212957725321977899),(1666,16175054894),(1667,842273747646120104),(1670,12953444521),(1672,544999334170386488),(1678,8670969634171383144587),(1694,999919527893614667),(1699,118209782268039),(1703,517946396499173398),(1707,102816082665619),(1709,126456051392551),(1718,130305751867434),(1719,9150620988537844391975),(1724,47832514355238),(1725,151044402599570505968350543878),(1727,62126769537071),(1729,15503966254),(1732,1819518574713471015),(1733,118207768879242),(1734,1121528812863652044),(1735,222654258888719),(1745,3154329617),(1748,222659493994568),(1749,1139547611097522381),(1753,224308761436232),(1756,127005875183751),(1757,837770148085809267),(1770,6409466762208566914037605126602778),(1771,213858971246598),(1772,106114214764689),(1773,842273747645841542),(1782,213858702778378),(1784,106114617417873),(1794,563012080190840879),(1795,108807751488354105707266086),(1799,544965794837422121),(1800,4611951761045328355370),(1801,2029367053930761338907),(1802,2176950012070290743302),(1803,1010195344037820853437998628902),(1804,481918149437308975),(1805,139104396075184),(1806,1010196553185014907750503055410),(1807,2515315931222764106895402796941352),(1808,1000292125991859179243174199336),(1811,950361788171845811),(1812,1918673077040220094479),(1822,1139547611030438069),(1828,123314861323729655803740198),(1835,16643727447),(1836,1135043460169924701),(1839,1135043460169924696),(1842,138554573144173),(1849,16643752023),(1851,68727597654103),(1852,6715317473099744206902),(1857,1071953479478657070),(1858,160949132097950102775195287562),(1859,100059920670745),(1862,19646963250823611354791942),(1869,842267148361449518),(1876,9298240005710627536944),(1879,824242854582960266),(1880,12214525975),(1881,58829979664395),(1885,16912711773),(1902,1085466478122467473),(1903,4243233079294842822703),(1906,139096341807160),(1913,66524816048183),(1914,12483526678),(1921,138542827659312),(1922,106114348081166),(1932,6107537434),(1933,14362787854),(1934,1135039063196926012),(1938,1139544862251368629),(1942,8855491099955487432747),(1944,12953264273),(1948,1117012566838542363),(1950,16644243548),(1967,8486502191235264340118),(1972,16174817425),(1973,14630215702),(1974,14631256086),(1981,1121527714358689959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c206bc4670329 0x33f406b83851466 0x35e00c851d10f2 0x4a426684710609) (w 0x147401b82cd07e6 0x4c0bb40378032 0xac40118dd71272 0x2b84602833716ca)) (q (w 0x1f640f5834f14d2 0xdc3c640138fa2 0x9406b87d70026 0x18c057851d11fe) (w 0x15fc1ce402380de 0x1f5c009878d059a 0x147447f80d70046 0x1bc05780250f4e))) (q (q (w 0x9406b856100c6 0x1bc28e806311fe 0x23ac4ad4013815e 0x1474519801910f2) (w 0x4c05780630066 0x36c2f8402380de 0xcc00c887912b6 0x1bc03180130046)) (q (w 0x2843e94013815e 0x14d43c687d70f4e 0x8e009806f0a3a 0xdb41b882ad0151) (w 0x1f4c5108795123e 0x4c01187a70a3e 0x79c19940138f72 0x279c1ad8e288047)))) (q (q (q (w 0x33b4528402586de 0x2e5c43d81290776 0xde00c83ff03d6 0x4bc1a689770e29) (w 0x135409489608153 0x2be00c850b02e6 0xd3c33a84230ce5 0x2c44529869881af)) (q (w 0x120406b84e50506 0xc34184843d090a 0x3e40b983f70252 0xf1c00440d78032) (w 0x107c27a861101b7 0x25442240fd8032 0x1f4c0f582671afe 0x147c04e878d0fa2))) (q (q (w 0x1e9c17487d700de 0x2743c64095804e 0x44604a803281ff 0x17f2089c6830f95) (w 0x4a41cd85e901fa 0x1404341847d08fe 0xc4420f83f701c6 0x1e5207ec7950032)) (q (w 0x1e9c07e87cb01a6 0x2543eb801300c6 0x4e088806f004e 0x18e00c828b02e5) (w 0x2d92009c0130f71 0x5d44a280959bae 0x3f608d88ba81a7 0x27a088c8a1007d))))) (q (q (q (q (w 0x20ec392409f8032 0x6423d8477013e 0x143ba89c48247 0x38c0918019013e) (w 0x205c41a41239eda 0xe8c047414388be 0x142c4258b330116 0x5163c6808f8f9a)) (q (w 0x6d43678a7505f9 0x27c0018211028a 0x17c28584d519fa 0x50c07880f701c6) (w 0x4c28d81fd0f96 0x1e9c3ca80130246 0x146c650816680bf 0x3f204fc0190026))) (q (q (w 0x341407ec7d117ea 0x48e00c809f0f4e 0x7ac28788f7104d 0x256c1ff87d10f9e) (w 0x13d402a878d0032 0x21e404f87a70246 0x24a02fc01300be 0x17c1748e1b04b6)) (q (w 0xba403b87cc8127 0xffc47d860880ef 0x1de204fc01912b6 0xab4054809f09ea) (w 0x24c03b88790f4e 0x784128405f80be 0xffc23640778f1a 0x27e00c81108127)))) (q (q (q (w 0x117c075883d0ec1 0xfc04f87cb090e 0x24442f4409f8032 0x1e5451088ef1de6) (w 0x1f4c050878d013e 0x4c3d3805f0fae 0xc74272853080bf 0x29a457086730ce2)) (q (w 0x19404fc34f10c2 0x17842bc87d70fb2 0x1962050c05f0f4e 0x2084246849104a6) (w 0x1edc3d6854d0c3e 0x19c2075c7b50f62 0xd3c3e98a690bce 0x3ac3ec87d70c3e))) (q (q (w 0x28602f80a10026 0x30f42d4826b07f9 0x1b0c3798da912d2 0x1ce2088c6c50d8e) (w 0x19641ae848d02c2 0xba41888ef300fa 0x181c06081110566 0x18142f08ae10aa2)) (q (w 0x1eb40c280eb0c3e 0x1f63da87af0f6e 0x1612075c05f0fb1 0x24e2088c1e70b56) (w 0x305c1274123977a 0x50e00c85d707e6 0x50c3c68e151175 0x19c42d0821f013e)))))) (q (q (q (q (q (w 0xdb412d8319063a 0x178401f800b14d2 0x20a20a1c019069e 0x294c0c3879b0aa2) (w 0x13841888319063a 0x29ac1b6809f09ca 0x187c0a1861f069e 0x1f42f080eb0fae)) (q (w 0x27e009805f0142 0x10dc075c3f51b65 0x200c404891b0287 0x51e2f387fe828b) (w 0x1fdc414850f0aa1 0x138410f8147080e 0x2b84535867109ca 0x21840e681450c3e))) (q (q (w 0x27c3ec834f14d2 0x28402f801300fa 0x1ccc5b4863080bf 0xd241a586990e52) (w 0x73c0e38cc680fb 0x143c1b6837100fa 0x340278694813f 0xca40b981750b12)) (q (w 0x1ccc31882b10656 0xd241a58699031a 0x51611083de8143 0xc6418e836918d6) (w 0x52e00c89c8828f 0x1b202fc05f0f71 0x56e00c8129099e 0xcd405c82a7185d)))) (q (q (q (w 0x24c0ad416782e6 0x4bc3bb84f50336 0x643d2812900da 0x1de12d807680db) (w 0x135419582650999 0x4a430f8c3d0ce2 0x122c33e40938032 0xffc4c1415b8cfe)) (q (w 0x34c266896102e2 0x3b94285831909aa 0xfc3c6800b016a 0x5ae00c812900aa) (w 0x13d419589610e11 0x1e6c45783111de6 0x14620b7c0190252 0x6163ca8613119a))) (q (q (w 0xd2c1c6883907f9 0xffc37e869108b6 0xc6418e84cd1bae 0x3b9426a83db01ee) (w 0x1f2c24387dd087a 0x4a40b5816f030a 0x17c00980190bc2 0x14fc3d387d70fb2)) (q (w 0x107c0cd877882d7 0xfcc182416f8032 0x9fc08b41a98032 0xc64069878d0352) (w 0xe8c387843b0cb6 0x3dc26683ff08b6 0xf6c071817101f2 0x121c3ee843d09aa))))) (q (q (q (q (w 0x4bc255816f0f96 0x14fc09487a70fae 0x640b5801300be 0x42c01f41178fb2) (w 0x40c3b0416b8032 0x44a0b7c31f0352 0x31c2089c0e301f2 0x2e409141ad8086)) (q (w 0x294404583490696 0x1f440ba81eb1176 0x212091c1730f9e 0x1f340ba88bf0756) (w 0x5cc07b80f10f9e 0x7f40d6850d0f96 0x32dc3c685e10246 0x216009805f0032))) (q (q (w 0x35fc42281470f9d 0x642bc83810fa6 0x48c0d4878c835b 0x4c0b980e3035a) (w 0x45c3d387d7010a 0x1f4c0ad87ce8247 0x47c02187951de6 0x21402f80130246)) (q (w 0x1f6408b87a70fae 0x6420f8f5e810b 0x941be84ea8247 0xc6418e83fd16da) (w 0x2d43ee8ee507b6 0x1a5c3818711007e 0x48c3e580f11b1e 0x5d46d1800d0116)))) (q (q (q (w 0x12ac0b980e30fae 0x6465b878d0bc2 0x36e00c80da804b 0x1f4a091c019027d) (w 0x48c05a87cf1646 0x4c3ec80250fae 0x96042811700be 0x14043d8847f11e5)) (q (w 0x29c07c87cb030a 0x4c3da87ad0f22 0x1462053c0e300be 0x184c3a281ab078a) (w 0x1dbc27a8099083e 0x3e407487870f96 0x26607187a10152 0x267c43e8a211dc9))) (q (q (w 0x29c04c81850f96 0x214012811702e6 0x6aa05ac01300be 0x132c1e2858d088e) (w 0x32c28c84ed10f6 0x184c3418501128e 0x1e7a065c019083e 0x1f2c4cf8047037a)) (q (w 0x29c04c80b50196 0x5cc071805f010a 0x11e08b8013004a 0x251c28c8125103d) (w 0x1dc420f86130a02 0x3e407487890f96 0x11c3db87a30152 0x4c012817301c6))))))) (q (q (q (q (q (q (w 0x64042811700be 0x14fc49e87a6804b 0x943348033004a 0x263423f821c8067) (w 0x2db44b4404789b6 0x2b840458d8f0d12 0x13bc1e58182810b 0x1d8204cc7870012)) (q (w 0x41c085809916be 0x924341859d12c2 0x26600c8129083e 0xfc351816f0f19) (w 0x12ac00c834f06da 0x4bc04c87d70f96 0x17c009834f0cd2 0xce01287a70066))) (q (q (w 0x73418c80b90165 0xdb40b98335066e 0xd3c17487d714d2 0x9402f87a70066) (w 0x1f5c02e87948067 0x1ee401280330f4e 0xce7598dec804b 0xed202ec52f1539)) (q (w 0x1554331405f958a 0x29e01388ca8133 0x2ce59c81b71b75 0x1de43b084d50079) (w 0x2a4661821d01c6 0x1f343d3853f102e 0x16ec29b8dba816b 0x20341158c850c7a)))) (q (q (q (w 0x8fc1b780830236 0x1e9c0ca87d103d6 0x1bc3c6856504ce 0x159c0598a970e92) (w 0x2d43ca8b3901b2 0x1f4c00c8025014e 0x142411140b3804e 0x147c3e687a7117e)) (q (w 0x2ce05980b58f96 0x7ac3a48ab9047d 0x26943ba87d11406 0x1e414b81950576) (w 0x2a544bc87790b96 0x15943e687a700b6 0x128432f847f0ace 0x64012809d0f1a))) (q (q (w 0xb405980a7004e 0xb605980250942 0x2ed43c6808f0f4d 0x3e407b80f10f2a) (w 0xb43e5845f01c6 0x9433380b308fe 0x101426b84b4805b 0xdbc1a586990dce)) (q (w 0x1d84422831b062e 0xfd413387a70a7e 0x1e343e687d307e2 0xb42508027013a) (w 0x11fc2cd402d804a 0xb601680b480b7 0x23e3ec834f0f65 0x14f2059c7d30f4e))))) (q (q (q (q (w 0x1f343d387d9055a 0x9c01680b30f2a 0x1f2c27b88be805b 0x1f34059c7a70d4a) (w 0x2d404b87a6816b 0xb60128027005a 0x27c0b2807d02cd 0x19343e787d10a1e)) (q (w 0x1e9c09e8097804a 0x146c2f0866903fa 0xd3c26d8350816b 0x2d43d3813d0fb2) (w 0x2ce05987d8816b 0x1e9c059834f0a41 0x2ce012802d016a 0x2d609c81351779))) (q (q (w 0x1f32065c10902ad 0xd2c71440b38166 0x35fc5b580e50772 0xe4409878d0ec2) (w 0x1e9c3e988171096 0x5941b840d98032 0x56428780a104e2 0x1f3c3e987d1008e)) (q (w 0x943d3813d0c9a 0x28628780a081cb 0x9401680d901c9 0xe3459940d98166) (w 0x1a5c3738c3b0f9e 0x135c027800d01e2 0x89440b884b1e32 0x1f2c3d3813d117e)))) (q (q (q (w 0x3663e6802d01b2 0x1f4c13386ab1e05 0x39602180390f1a 0x22fc26a86ab0fb1) (w 0x394083c7cb09fe 0x36405980250f4e 0x4841a7891a81cb 0x1aac3e887d30fb2)) (q (w 0x1e9c08387a70086 0x364059802501ca 0x3c641d640b38f9a 0x205c425813d001a) (w 0x15e40fe87a70f9a 0x13446740d98a36 0x320407783490696 0x1f4c3ca8833120e))) (q (q (w 0x205c425813d001a 0xb43d387cd01b2 0x11c3ec40d98166 0x41e09e80e58d4a) (w 0x41c3e58eb1102d 0x364083c7cd0f4e 0x25a06cc0b3004a 0x4f45bb87cb008e)) (q (w 0x4263e687a70bc2 0x1f4441980a1120d 0x11c3e787d30f2a 0x193409e8b770f96) (w 0x9408487a70f9a 0x41c06c80b3005a 0x172016c0b3004a 0x1762af88630a3a)))))) (q (q (q (q (q (w 0x2862258dab1529 0x284059c55b0fb1 0x17456c87d88143 0x1e9c01285d50142) (w 0x28624e866680bb 0x286c06cce3d1761 0x41e28e846b09da 0x23c08385650141)) (q (w 0x652050c7d300de 0x17c4556858d08d6 0x19fc301863f0b86 0x1f6427a87db0cfa) (w 0x2843d9834f0236 0xb4012805d0fa6 0x11ca02ec0190f4e 0x2b744ea40a18bea))) (q (q (w 0xe1424e86da820f 0x238405941098706 0x11fc4c086aa8167 0x2cc3e9808f08e6) (w 0xb401287a700ba 0x21d454a8d8c80bb 0x265a047c51b149a 0x2ce00c84170932)) (q (w 0x235208bc49d153d 0x1e9c65187d111b2 0xa9c05a41258f1a 0xd3c3e88e1911aa) (w 0x4e409287d9011e 0x25240ba825d0252 0x1e343d3851b02ee 0x23e01287cf00aa)))) (q (q (q (w 0x2a2428780371419 0x127454a87d109da 0x1e343d3844b1946 0xcdc1538094806f) (w 0xd3c5348235180a 0x23401b80958fb2 0x146c02a878d011e 0x23e01287a70f9e)) (q (w 0x38c390877d0609 0x17e205ac17713d6 0x7842e98a3b1396 0xd2470c83330fa2) (w 0x96c06982d3054e 0x1e9c0bb894901ee 0x5c422f40d3804a 0x112c651847f012e))) (q (q (w 0x1e9c28d80250cd2 0x34c04680950bc2 0x23c3e580550f1a 0x23e3d3851b005a) (w 0x2ea41ff89f70c15 0x25600c817701c6 0x1fac27a80710191 0x6540948bf50336)) (q (w 0x1c425740978032 0x46c3ed886d09ea 0x65467c809702b2 0xfe43d3884705a2) (w 0x15d44508009004a 0x56409a8cbc80e3 0x1c43ec834f08f2 0x1f4428780950762))))) (q (q (q (q (w 0x228400480490d36 0x1e9c3e7851b0462 0x5ca024c5750fa6 0xd2c1c3818d0082) (w 0x234045831b0692 0x7744228d7f0ec2 0x94024878d1372 0x23c3e987a7005a)) (q (w 0x66c4d182d08083 0x91a024c019108e 0xc0402487d901d6 0x3dc0948bf516c2) (w 0x1e9c0bb817501c6 0x120416c40498fa6 0x66c22f872d07fe 0x4a45fa81711bae))) (q (q (w 0x1c600c86690f4e 0x1f6c27a80d90be1 0xec403881590236 0x193401c87d10a1e) (w 0x1241fc87a70f9e 0x17404780410f96 0x25600c8025005a 0x32f414183b103e5)) (q (w 0x9b409c813502e2 0x29a423c824702b2 0x12404a87d9069e 0x1e9c3e7802d0462) (w 0x1f2c04787d3004a 0x233a024c05d0082 0x1ac2a786090562 0x168430e83f5179e)))) (q (q (q (w 0x46c27a867f0cfa 0x22c1f883490696 0x7746bf809b011a 0x1043e580490f1a) (w 0x1f3c3d3808f0fa6 0x1462020c05d005a 0x29fa024c7570072 0x13344a78503181e)) (q (w 0x6420f8049052a 0x42c1e486668093 0x107c3418677129e 0x2aa035c0cb0032) (w 0x54c00f80791526 0x20c5d4847d0356 0x1d1c0b9817501c6 0x1e3403581291b46))) (q (q (w 0x107c2db829500aa 0x17d45ab401f8032 0x1ae00c841f0af6 0x4a40248e050f19) (w 0x12603587d90f4e 0x1240b980e31ebd 0x9420f801f0fa6 0x129439e401f8032)) (q (w 0x1d5c33d860d032a 0x112c28c80fd0e02 0x1543c687a710d6 0x27ac70b4049804a) (w 0x7ac0f482350466 0x29a4130825d126a 0x1d1c02487d9069e 0x178402a878d0452)))))))) (q (q (q (q (q (q (q (w 0x1f2c3d382e90c9a 0x1f3c0168041003e 0x1aaa00fc02500ba 0xa844f0877909ea) (w 0x642bd86870c66 0x35fc36c811a8093 0x1e9c01280490f1a 0x333412a40498fa6)) (q (w 0x18442ed800903c2 0x3aec3c68c63126a 0x1f4412d826d09aa 0xb1453482471c0a) (w 0x1f4c02487d9069e 0x193402087a7003e 0x6401282e9005a 0xcc401b87ce803f))) (q (q (w 0x16c22540378a36 0x7c01380370f96 0x201201bc025005a 0x30143fe4041918a) (w 0x1d8430e887e8093 0x143c156893b0c0e 0x29343e887cf0f2a 0x45c05987a70712)) (q (w 0x356c03b40558a36 0x29a46028083032e 0x1f641568b090c02 0x1543e587a70f2a) (w 0xb40128027006e 0x28dc49f4037803e 0xa6a02ac5d912ea 0x271c54a405b8032)))) (q (q (q (w 0x18741ff805b093a 0x143428e86070c16 0xd2c65c405b8032 0x7746bf8139011a) (w 0x360c02ec83310a2 0x16c02a87d30fa2 0x7c3d38795055a 0x64012802d006e)) (q (w 0x1f4c02e81a680ab 0x1a3434b86b71c3a 0x4d40e4800f0612 0x1e9c156860107ee) (w 0x3e4584899f0096 0x147c02a87cb0f2a 0xdc00f80250c9a 0xa340ca40558cd2))) (q (q (w 0x13d45568451155e 0x181a02dc0a90ef2 0x16c3e8850f11f6 0xab43e7877909ea) (w 0xb43ca87a70152 0x16e0128055003e 0x30ec2a185b10bd5 0x356c2878523119e)) (q (w 0x1a5c03887cf0fa6 0x4d40e4800f0612 0x267c30083f70096 0x1e9c3ca80f91612) (w 0x15402d87cb0b36 0x7c01680250c9a 0x7c3ca4055806e 0x1384184884880b7))))) (q (q (q (q (w 0x1f4c1238a6910c2 0xdc02d87a70fb2 0x20cc0a1403780aa 0x1f4c033824714d2) (w 0x74a02dc7a70fb2 0xada033c04b026a 0x64084841f020e 0x1f4c16287d080e3)) (q (w 0x145c03887a70fb2 0xb432686130142 0x1c60128037003e 0x29a412380450505) (w 0x1e9c3ec87d307ee 0x3e4031847f08e6 0x1c43e580270f2a 0x9401b801f005a))) (q (q (w 0x1f2c07c8f6c808b 0x1de0e485b480e3 0x205c3b68df10e95 0x128425b8b4480f3) (w 0x1c5c63f408f88fe 0x19fc65585a10f1a 0x1f4442580470fb2 0x10c28f87cd0a7e)) (q (w 0x647b680ef0076 0x19e43ca80710f4e 0x11dc1ff8b2a8077 0x640718679011e) (w 0x5ec01e811880e3 0x128443287791456 0x1c43e687610266 0x3e407487cb1516)))) (q (q (q (w 0xec1568f6b01c6 0x1ab201ec7a70032 0x62c1858e2110a2 0x1f5c099804706ca) (w 0x1a3434a86d30d6e 0x241c10b804d1bda 0xd9c09e884b1902 0x3d407782ad0a3e)) (q (w 0x3db407c87cb0f9a 0x31c3d3803d0076 0xf600c89c08077 0x181c28881e913e5) (w 0x1f6403284e31c22 0x363c7104071855a 0x32040ba885103c6 0x15b204ac2ad1c1e))) (q (q (w 0x5ec27a867d022a 0x2540948bf50fd6 0x1d8404e878d00e2 0x3bc07a80e90f96) (w 0x1f5c01d851f01f2 0x4540ca40958f4e 0x1c45fb84f5196a 0x1a4435b8213034e)) (q (w 0x3c344868d02f6 0x2fd4189830b062a 0xbe40258129026a 0x2540bb817305ea) (w 0x147c3eb87a7055a 0x19fc75d40718076 0x21b4285815509aa 0x11f423f839b0ec2)))))) (q (q (q (q (q (w 0x1f2c20f86830a02 0x1c407180f901d2 0x18a04ac0190076 0x13bc36d4097890e) (w 0x2bc4b0894f08fe 0x2fd404b87cb083e 0x1f5c00c81730252 0x1c601d8071012a)) (q (w 0x128443f8a7108ed 0x4d403b82f8812b 0x1d8203bc2ad1a9e 0x3e407487cb012a) (w 0x643d382ad01c6 0x26e5878bf6812b 0x12c5fa800f00ee 0x2540bb817305f2))) (q (q (w 0x1c428f87a7055a 0x1d842508500813b 0x38c07c80e90f96 0x5dc04d8ef48143) (w 0x274655878d0142 0x1e5400c803b00e2 0x6843e7403b8cf2 0x31c15688511c26)) (q (w 0x1c601d87d103d6 0xbe204dc2910ff9 0x684131825f1262 0x26e09c809b0382) (w 0x1b4404ec4890649 0x10f404b83bf17ba 0x26c4a1880b1b1e 0x1f440f5867906ce)))) (q (q (q (w 0x267c09a812901f2 0x643c68b09011a 0x2f8c6b684ce8137 0x24c2050c01909ea) (w 0x2fec054c26304be 0x1dfc0e081a105f2 0x4e4046809b0142 0x267c584896d0252)) (q (w 0x1f440f580c701f2 0x1e3403886130f96 0x26e01d86790a32 0x205c52880811175) (w 0x19e408e87990e5e 0x26c3c680710fa2 0x31cc14880688103 0x7ac054823c8157))) (q (q (w 0x202c02387ec815f 0xbc404580af0167 0x29440ba87cb01ea 0x2ae055899f02e6) (w 0x2fc4709808d0151 0x4e463981c10342 0x24c2057c1eb1046 0x5742fd862f039e)) (q (w 0x1cc41ff821b06ca 0x18b4076823d0dae 0xbc4176808b1b1e 0x3bc07a82a10546) (w 0x5cc52888bb02ea 0x2040558669015e 0x7ac01d851906ce 0x26c3c680710fa2))))) (q (q (q (q (w 0xb842a788ce80e3 0x182c30384130176 0x2192040c0e3066a 0x113c250809b8232) (w 0x168c0bd80930ff6 0xec3fe88af0ece 0x10d420840938f96 0x143c055c60b0c0e)) (q (w 0x3a45b0870b0126 0x4f407180f901ea 0x209a049c2ad026a 0x181c6c485a703ce) (w 0x3c34a80770a1e 0x24c0bb8d4f05f2 0xab409a81390462 0x1c1c494800080ef))) (q (q (w 0x2c430e84350822 0x143c088860b0c0e 0x1dc3fb880b0c52 0x4e409e803b055a) (w 0x183c44d4077826a 0x22bc3b387fb02f6 0xfc458a40938076 0x161c1dd84cf09aa)) (q (w 0x2efa057c0190b46 0xcbc19681e70162 0x25c09a8139015e 0x4a407c843d090a) (w 0x1f4c3e887d90032 0x10f423f84890126 0x184c3e580f9012e 0x1f4428c867900ee)))) (q (q (q (w 0x4a401d80c700e2 0x13042c340778032 0x1bec6d98299065a 0x21c03c40938b46) (w 0x24c5b080f502ee 0x1dc639806907ea 0x1c43e8813d0272 0x227c4324069818e)) (q (w 0x91203bc0190ff6 0x323403b861f0aae 0x1d9c1a9817b0d22 0x1fdc3e587fd06ae) (w 0x438380ab0a1e 0x320410b81ef0d12 0x12ac3098907055a 0x1ff203cc7cb0cf2))) (q (q (w 0x397a043c7e9008e 0x1a4423f808f033a 0x181c6f682e10102 0x3204287821703de) (w 0x3a407a8907055a 0x1342c3408182e6 0x5d42d181d3009e 0x23c227809a8127)) (q (w 0x2212047c0e30cf2 0x124424689150066 0x5ec04788111646 0x1dc478c81330f12) (w 0x19e404080930fe6 0x3bc4cf82310fa2 0x2cc0b980e901ea 0x3d40748079010e))))))) (q (q (q (q (q (q (w 0x5cc3e580e301de 0x1f4428c8069133e 0xce01d80c700e2 0xec4578df11049) (w 0x178c058812680d3 0x16242c181e707ba 0x2e5c26983a10776 0x182c30383ff086a)) (q (w 0x1e600c82ad0a1e 0xe4417c81db0a59 0x3e45848067034a 0x19e403c86130f96) (w 0x19e09481350272 0x133c1f28c990b99 0x19c5fd84f517c6 0xec118851900d2))) (q (q (w 0x231a033c0190252 0x19c639810d1be2 0x343403b4067827a 0x2f140e385ea80d3) (w 0x83434883130aae 0x1d9c03489670efe 0x2ac287857d0fee 0x7bc34480010e0e)) (q (w 0x241c1568c81042e 0x1f2c33c84ab0c26 0xd942a080aa80d3 0x1b4c39687070c62) (w 0x181c6f6800105c2 0x3204287821703de 0x3bc4cf8907055a 0x1d82000c17301ea)))) (q (q (q (w 0x8c43e681f712ce 0x3d407480690fa6 0x267c0b980e301de 0x1464063803300ce) (w 0xce03887d10076 0xc2c3eb40398072 0x2f140f181cd119e 0x14440d08bf117de)) (q (w 0x25438c870b0156 0x4e409a817116c2 0x3e407a84ab0af2 0x1e3415680330b26) (w 0x19e33c803b0072 0x383c0ca82930fad 0xb6c1b98691050e 0x37b45e2817f196a))) (q (q (w 0x1d843a3808b03c6 0x5d44838c811ab6 0x164c07480671b46 0xec01c878d0cf2) (w 0x5fc12b4067855a 0xbe43a58171168a 0x208c63988c902da 0xec3c68679027a)) (q (w 0xf0c6ea4069855a 0x20243f883f10266 0x1c47078bd680e3 0x1b4c37a82db012a) (w 0x8e4344868f178a 0x3bc07a808b03c6 0x5cc0ba89071902 0xd9c156806700d2))))) (q (q (q (q (w 0xe43c680330af2 0xcbc054882e80cf 0x164c3e787d300d3 0x4e40898177011a) (w 0x207c3b040718252 0x11fc28584d5007a 0x3a43e58501083e 0x1c40b9899f01c6)) (q (w 0x3ce42a58864807b 0x385428a830b0a52 0x78c131871905e6 0x2fc45f78b61065e) (w 0x5c407a823b168a 0x19e401d88c91046 0x2340344071827a 0x2324038817705f2))) (q (q (w 0x4f409c882318e6 0x1f32034c03b0cf2 0x15343eb407181ca 0x1f4c6ad80710a52) (w 0x22c3e5801b0f9e 0x5d44cf80ef01ea 0x19c01e806902e6 0x1e3401985790cf2)) (q (w 0x6e063803b0072 0x1ff2019c019196e 0x68445784e30142 0x4a409e8e131192) (w 0x7ac33c8851055a 0x2fc43f440398076 0x19e09481710226 0x18c04b86cb0139)))) (q (q (q (w 0xbdc6eb81cd0f96 0x356c0e086130546 0xd9c3e7853f0b26 0x19c0bb808d0cf2) (w 0xec0f58039027a 0x4cc023836480cf 0x184c369821b0f9a 0x1f2c0458ded047a)) (q (w 0x267c0ba82a305e2 0x19c52888bb02e6 0x146433c83670072 0x31c3c681eb0076) (w 0x6c4e487d10066 0x126a00dc7a70032 0xce07c80f501de 0x5dc17c808d00fd))) (q (q (w 0x68404681f88073 0x1a540ef403b8096 0x2fc45f78051042a 0x19e07780f502e2) (w 0xee0b9803b02ed 0x39ca034c2a911cd 0x10844a040778242 0x245c5f240798032)) (q (w 0x31fa03fc7cf0fae 0x389c3ab406980d2 0x184c3e540818c5a 0xffc69e8588811f) (w 0x11ea04ac0190c16 0x6423e409b8032 0x28600c84ce813b 0x11da054c01909a5)))))) (q (q (q (q (q (w 0x6449140ab8032 0x2c600c859e815f 0x21ea059c0191399 0x645a640c78032) (w 0x34e00c8ba88193 0x31f206cc019192d 0x641e740e58032 0x3b600c8d1c81d7)) (q (w 0xfa07bc0190c75 0x64205403f8032 0x41e00c874081fb 0x1d52084c019078d) (w 0x6444f410d8032 0x33e00c80ce822b 0x20b208bc0190879 0x6412541198032))) (q (q (w 0x47600c84fa8237 0x251a092c019076d 0x644b041338032 0x4f6140878c8033) (w 0x1e3209fc5db0f19 0x6d43c64143840a 0x556118820e82a7 0x1e320abc2030f19)) (q (w 0x2d443c6415984fa 0x59e61a878c82b7 0x1e320b6cc330f19 0x24343c6416f9aae) (w 0x60e118873682f7 0x1e320c2c7510f19 0x8c445b418b95d2 0x69e386878c8337)))) (q (q (q (w 0x1e320d4c3790f19 0x31343c641ad881a 0x6d61cf878c835f 0x1e320dbc61b0f19) (w 0x52c46541b98d02 0x159457c8664837b 0x9600d80248387 0x10a0e4c01b0f71)) (q (w 0x35ea0eac6ab00d6 0x68417c80f301f6 0x234a0efc32903b7 0x1eb45f7882f009a) (w 0xd2c0ed8e1e83c7 0x211416d81e3055a 0x76e1338d7f1066 0x17aa0f3c20b0d55))) (q (q (w 0x19a4080854b028a 0x1f2a080c2db04ce 0x20cc422810103b6 0x19a43268bc71afe) (w 0x382080c7d30392 0x4040ea81e70b7e 0x40601280d10af2 0x18044cf800f1c29)) (q (w 0xc240f1400f9612 0x22941338d7f1066 0x51600d87a50f62 0xffc295892b0c11) (w 0x38c04d80ab0716 0xdc3d241d585f2 0x23465c41e38036 0x12840ea41e78116))))) (q (q (q (q (w 0x1dc40d087cb03ab 0x38145e387fd03b6 0x1f620edc2ad0c9a 0x4042bc87a7118a) (w 0x76c3e941e98392 0x7a40a281010392 0x14aa0a2c579004a 0x32f42f287cf0022)) (q (w 0xc24534847906aa 0x21844bb813902ee 0xbb417587d3069e 0x73418480ad0556) (w 0x1f641a7886114d2 0x94080864d0af2 0x2b63d381c9028a 0x1e9c0e4803d0059))) (q (q (w 0x514174801b015a 0xb6c18681de807b 0x2b61b78371105e 0xf6037814b0079) (w 0xd2c1a481c70061 0xab41b68371178a 0xd3c26f836a8063 0x2a640e186668203)) (q (w 0x70e13385ea828b 0x203cc4a100f1 0x1efc3e0829d00da 0xdc334803d0036) (w 0x1ee2000c1e30036 0xde00d800100b6 0x6840e083691789 0x12402dc2ad1c32)))) (q (q (q (w 0x4a024c2ad03d6 0x3fc01b40138036 0x19f430e811c80db 0x1f543e4877709ea) (w 0xa440f58851025e 0x1e943e187c1055a 0x47601e806d0036 0x15608e801b00a9)) (q (w 0xc241ae83f51449 0x4be4228d7f0386 0x1ebc3d887b70b46 0x4c326811d0a3e) (w 0x1b402a803d006e 0x381402e88048027 0x202c27187fe806f 0x15400982ad006e))) (q (q (w 0x4e08e803d00da 0xde2d1835d0b15 0xf41748e3d0101 0x1cc09740558026) (w 0x11600d804480bb 0xf428c801b0f72 0x1f6402ac02500aa 0x6941c7852a80db)) (q (w 0x60450985e50fea 0xd5416284e11502 0xd3c534824704da 0x206430830d0612) (w 0x1ffc63980d7011d 0x21844bb81390102 0x4c174806d069e 0x724012864d0f4e))))))))) (q (q (q (q (q (q (q (q (w 0x724022803d0a32 0x20140e087fc808b 0x363a036c2671c0a 0x2fc46028b6d0556) (w 0x202c7968a6917ba 0x1543d3806d0fee 0x1b601e80450392 0x162402581410981)) (q (w 0x67c17585130672 0x1a441f586f70d62 0x201467f884d031a 0x38141a4834b061a) (w 0x1e9c0098d7f108a 0x1b428f803d00aa 0x4e02281c904ce 0x1b615582eb1271))) (q (q (w 0xd3c602836d0546 0x4c40587ff1e5a 0x1140e480550f4e 0x1160308013807a) (w 0x1560f2825d105d 0x157c0c1851d0c9d 0x1f401186528103 0x8e18682ad0a1e)) (q (w 0xa740f581a100d1 0x25ba034c7c10f7e 0x3cc056868906d2 0x57c0ea87cb01f6) (w 0x68402d82f90ed2 0x193a02dc30f055a 0x405280e10bda 0x11404080250026)))) (q (q (q (w 0x94009803d05d2 0x1f1c57687528003 0x1d7c25080aa808b 0x26ac07180e90f96) (w 0x104203ec2ad1a9e 0x330c37c8173026a 0x1b34007818d01d2 0x182c1ff807d02ca)) (q (w 0x1f2431286270222 0x1f043a987bf053a 0x1ff2007c2ad0c9a 0x31dc0d340238046) (w 0x29a4602825b03c2 0x27c01840238046 0x31fa011c02310c2 0xa740348e190cd6))) (q (q (w 0xc615687c10ea6 0x16e3fa805b0201 0x1e94156800f0089 0x3e01e80010036) (w 0xba4012864d0045 0x10400984750bc2 0x43d382ad001e 0x16c4a9400f807a)) (q (w 0x1e9c0188049100a 0xf400082e90036 0x9845f3400f801e 0xdc417982f706b2) (w 0x43ec402386da 0x28444083888063 0x12a433384d50ad2 0x44c3e5845f08fe))))) (q (q (q (q (w 0x6c01686130162 0x4c23a851905d2 0x4a4534825b001e 0xf4430834f12ee) (w 0x72401280310f4e 0x15413081e6801f 0x33fc3fe882f17e2 0x1e9c01e8001100a)) (q (w 0x3862000c1c9001e 0x3c3e881eb00da 0x44308309069e 0x60e487a7007a) (w 0x4a007c47f1539 0xda000c001004e 0x307c355401385b6 0x60008794804b))) (q (q (w 0x6c000801f0391 0x1d200dc3270003 0x200fc00102d2 0x8bc465402d8966) (w 0xdd409e88ca8063 0xf63ad8c46806f 0x296427a89030c8d 0x288c04a40418002)) (q (w 0x1263e780010a1e 0x3cf46c5881f0069 0x19fc06384d509e2 0x18142d083bb07fe) (w 0x78428788270b12 0x2430e80c50f9e 0x104024814f188e 0x1f4400e800103c2)))) (q (q (q (w 0x40ab8b9b01a2 0x16845fe8704803b 0x288421c40358002 0x58401a8c6b04e2) (w 0x1f5c3e7850f0a9a 0x743e887b90fa6 0x2f4a00ec0d1006e 0x200c402853911ae)) (q (w 0x143c4ed40358f3a 0x1263e880418f9e 0x10401a405b83c2 0x1a65b78000806b) (w 0x5dc05b83d503e1 0x8540dd808302ea 0x3aa40cb801704b6 0x143c2a6883f1342))) (q (q (w 0x1f4c02087cf0036 0x16c00bc7d10fae 0xa3a00ec0d1003a 0x1f3a02dc00105ba) (w 0x784036c7d9112a 0x1f445cd805b0fa6 0x1f6000801d01a2 0x16e000878500b5)) (q (w 0x74a040c3430001 0x134006879501de 0x5d40b987d300da 0x1f402d80810252) (w 0x16e00e80d10fa2 0x203ec2b90001 0x7fc000408f857e 0x27e1048000812b)))))) (q (q (q (q (q (w 0x2050c1430001 0x54400040ad8ade 0x3160a780008163 0x206bc14d0001) (w 0xcfc00040f38676 0x4061a2800081f7 0x7d2088c3410001 0x6c159411d8036)) (q (w 0x4d61638000825f 0x209ccb9b0001 0xb2c000413d82ae 0x50e00d886e8283) (w 0x20a6c8b30001 0x2cc000414f9722 0x5460ad80008167 0x20abc01b03e1))) (q (q (w 0x394000415b82ce 0x57e683800081cb 0x2af2076c0ed0001 0x5bc00041618036) (w 0x5a600d836282cf 0x20b7c01b0829 0x5ec00041818dd6 0x696200800082f7)) (q (w 0x206ec0dd0001 0x62c0004185830a 0x69e38280008317 0x2067c0cf0001) (w 0x6a4000419b8336 0x70625380008353 0x20d6c1ad0001 0x52400041b18362)))) (q (q (q (w 0xa601480008293 0x20e1c91d0001 0x1ec00041c78f0a 0x7263f0800080f7) (w 0x20e6c7e70001 0x6c4a841d38fde 0x6d60da800083ab 0x20edc8070001)) (q (w 0x1d400041df845a 0x78e237800080eb 0x225a0f3ce9b0001 0x6dc00041e98036) (w 0x7ae45e8000836f 0x20f7cddb0001 0x1ba400041f1916a 0x7d6480800083e7))) (q (q (w 0x6fa092c1250001 0x6c49041bf8036 0x7e636a800083ef 0x20fdc4a30001) (w 0x10c400041fd8e6a 0x19e00d80668003 0xea0ffc01b0d25 0x6c011403b8036)) (q (w 0x8e06887d08037 0x49609284f507cd 0x5cc33f80e30f1d 0x7d416781110252) (w 0xc241b841f598ea 0x1ee43ca85e7031a 0x166c24284810dca 0x6540e281f50f96))))) (q (q (q (q (w 0x16942d383bb18ea 0x143c41385890b42 0x4e402d87cf03c2 0x7d63e9801d0046) (w 0x8c0fa806d0fa5 0x31d40d3402383c2 0x7d63e788270b42 0x80e10a8217121d)) (q (w 0x2e405d81870c15 0x80c0ab418781de 0x1f440fa8203809a 0x5cc0c38175001a) (w 0x55a0fac0810252 0x80c0364205809a 0x5d400681f50fa2 0x2040948173030e))) (q (q (w 0x202c1af878280db 0x4a406b806d0f86 0x16c01181f50102 0x1e8a00ec0d1003a) (w 0x2072011c7a11cf2 0x1f5a02dc4f301e6 0x1f2c3ca80f9012e 0x5660ac81ae80db)) (q (w 0x146409e805b00d9 0x311a0d7c0d1003a 0x14943e741f58af6 0x440df87d103c6) (w 0xffc23087d30fb2 0x267c584812901d6 0x16c3e5879501f2 0x146409c81f5027a)))) (q (q (q (w 0x4600e80d1035e 0x107c4b1811b0011 0x34443a68a2080b7 0x18740d7c7cf0fae) (w 0x18dc30a806b03c7 0x202035c5190fa6 0x1b43ab86ab084e 0x74068851900d6)) (q (w 0x27f4063406b8022 0x1b609981ab09da 0x16c32585d10211 0x16e30a8637083e) (w 0x2c40568c010c69 0x1464279808101ae 0x1ac008801d01a2 0x204094811e803b))) (q (q (w 0x182a008c011003a 0x5b41ff82a101be 0x1409e810d01d6 0x2c9417e401d8246) (w 0x1f4400e812901e6 0x3440e0812302a6 0x19240dd401d8022 0x42c45188a880d7)) (q (w 0x96c0738bff008a 0xc40dd806b060a 0xa8403e808101ae 0x19e4091815301f6) (w 0x344008801d0382 0xc652a8148803b 0x7c40f380c502f5 0x116008801d0272))))))) (q (q (q (q (q (q (w 0x1ae0a981b91195 0x6b4062800903e2 0x4400e80450202 0x2c403581ee818b) (w 0x3140af80450102 0x184008801d0062 0x7658c87fa8023 0x4e40f3808f0c8d)) (q (w 0x54428d815b0222 0x1dd405740458022 0x3f4741802b0192 0x1401e402b800a) (w 0x56c0888139008a 0x20400881510a36 0x146c0da8040808b 0x78428d81b50fa2))) (q (q (w 0x6d400b4041808a 0x5e02280410a36 0x3082020c1590e8d 0x6441fd804103c6) (w 0x28409e81b7030a 0x10604080170fa6 0x1b72022c1c90e99 0xe243e88eb307a6)) (q (w 0x3bc04d83990f9a 0xbd423f848d01c6 0xfd400583110bd2 0x44415087950fae) (w 0xffc20c80450f72 0x1f4c03d81e70236 0x146400b80770f96 0x20400880410142)))) (q (q (q (w 0x5e2f388ee8017 0x1ee43ca87d30fae 0x78405080371056 0x4fc474815a8083) (w 0x53c01e80fa808b 0x146c0228041038e 0xdba01ec0110016 0x61c0ab8215042e)) (q (w 0x5cc0ba80f5009a 0xf43ca80350f72 0x4428d8045006e 0x6a201ac00b0252) (w 0x4fc00f87b91442 0xdc03b88aa806f 0xde09f80350022 0x1f4c01b8713035d))) (q (q (w 0x1d4021867d0c3a 0x161a01ac0350022 0xfec00b80ef04d2 0x9b41024017801a) (w 0x3447780ef002e 0x1ee40b981750f2a 0xd43eb87d30fa2 0x5e0058129006e)) (q (w 0x3d407780930fb1 0x5c3ca87d102e6 0x2c09480370fa6 0x44425885888017) (w 0x1f3c0f087d10a1e 0x34400bc7cd0102 0x2ac4008110806b 0x38c3b084a1021e))))) (q (q (q (q (w 0x3a43ca403782e6 0xd40b98037007b 0x1f2c00b8b76806b 0x9200bc0d1006a) (w 0x1d5c0a080258d4a 0x146400b80358c5a 0x5e008800b01a2 0xde0558af50365)) (q (w 0xdc020c4a10ec1 0x2ddc07187cb007a 0x9201bc12902e6 0x5c01b875700ae) (w 0x2c00880d10a32 0xcc38d81ca802f 0x153c09340259bda 0x85c170862502c2))) (q (q (w 0x1f4478e866f0a1e 0x6d41f887cf1cca 0xde09d84db0a36 0xf622980470fa6) (w 0x4dc09d850508c1 0x2ddc20480f91612 0xea4024803d0f96 0x1f6460187cd11e2)) (q (w 0xf628d81b50f2a 0x1f3402381290059 0xb600880170fb2 0x1e5401681fb0f95) (w 0xfc47328b14805b 0x1f644c684db0752 0xb432687d30f9a 0x2c0088017007a)))) (q (q (q (w 0x1dd404e400b80c2 0x12fa00bc16b0136 0xe2c00b87cb1cae 0x143e9850f1342) (w 0x1f343eb87cf0246 0x121c25f402d8fa2 0x57a01ec7cd0f96 0x11d40b6802b166a)) (q (w 0xfc01e81df0006 0x2c008802d0fae 0x374004402b81a2 0x4d40ed816d0196) (w 0x4406885190056 0x4a4080402b8016 0x79a01ec1e1005b 0x5ca01fc13903e2))) (q (q (w 0xa60718029005a 0xa408380030315 0x59c0ca402d807e 0xc4423802d008b) (w 0x3ec1508320805b 0x3440188045007e 0xda016c02d108e 0x1f64024804707ea)) (q (w 0x26ba018c7cd08a6 0x48402482a1007a 0xc43e687cb0642 0x34400887d3005a) (w 0x1812008c00b0056 0x143c204898d151a 0x1f3c3e887cb0fb2 0x70403080108057)))))) (q (q (q (q (q (w 0xa84088400b8016 0xb60f080808023 0x360ba800d02e5 0x2a018c07d0c8d) (w 0x4c410e400b81fe 0x2fdc100403788fe 0x33400280d2807b 0x44403a82cf1002)) (q (w 0xfe75d8f3c800b 0xf404a8dd90329 0xf465a803f03c2 0x7840058095032a) (w 0x2c0528857000a 0x14ec24484b8807f 0x32d43b1845f02e6 0x117a022c7cb1bb2))) (q (q (w 0x75c3e587631922 0x1d745364057996a 0x1d7406c40618152 0x30e44e786650cce) (w 0x15c2ca8061008a 0x2540ca803d1bb2 0xfc00281e10016 0x69c0f080050092)) (q (w 0xf63bd800a800b 0xfe32282270c8d 0x1160bb806702e9 0x2a002c0050f71) (w 0x16002802d1086 0x12610c8bc303d1 0xbca002c0050fa5 0x55202bc2a50612)))) (q (q (q (w 0x27741678e1b000e 0x1e04081110e76 0x1428d81c319bd 0xa94311875280c3) (w 0xe40c380f511a2 0x6842a98c8709b2 0x1f1c3c987c1109e 0x156432c406b8f7e)) (q (w 0x233c248871b0c46 0x161c0298ee51bda 0x5dc0ba85a1030e 0x97411b82330c8a) (w 0x66418888ef0fea 0x2c6b781a1033e 0x214c1578d8e80a7 0x321a03bc80316da))) (q (q (w 0x20bc03b807b89b2 0x234203bc05717e2 0x1140c380f504c2 0x23e02b817717de) (w 0x23bc10b801d0ca5 0x23c11a837106de 0x90a00ec5e100ee 0x2db407a88d11b1e)) (q (w 0x23bc0e282f7055e 0x1fd40ca831110a6 0x14c02b801d0ff6 0x2c33485e10512) (w 0x209c2d0864480a7 0x8e411989e680ef 0x1ac02987948127 0x14003866900c2))))) (q (q (q (q (w 0x222406a40538016 0x381c6f6871a80c3 0x13640e2803903da 0x68414488e7032a) (w 0x1efc3c987c1053a 0x1f4201cc6690bc2 0x194a04ec1a100f6 0x1f441b8850f00aa)) (q (w 0x68404e808f046a 0x19a43e7864d0bc2 0x68c1ec8b36811f 0x27612188270b12) (w 0x18401c808f0f29 0x2c00380530c9a 0x12003c0050a36 0x3a1447740398296))) (q (q (w 0x22c3dc8a2100ae 0xa9418582f280a7 0x1a540ce818c80c3 0x3d40f681e50a1e) (w 0x5dc5f88045030e 0x38a2047c1a100c2 0x2344413823d043e 0x1fc28782af033a)) (q (w 0x184047808d0fa2 0x3922030c00b0342 0x3d40e781ed0d2e 0x5dc5f78bf1030e) (w 0x1f5a03fc1a10a52 0x233a030c7cf00c2 0x16241d885ab009e 0x24ca027cbf1104e)))) (q (q (q (w 0xb5c471867107c2 0x321a047c0c103aa 0xf5404781a3002a 0x1544303817702ea) (w 0xe40308794811f 0x4417c4039800e 0x6840eb87cb01f2 0xe4c0e88d788023)) (q (w 0x239c2948e07074e 0x174c00840a18342 0x4600287cf0016 0x116022850f00fd) (w 0xb540b288d1009d 0x5cc17b82f9017a 0x3b7c64383a7004a 0x22c3e887d90a1e))) (q (q (w 0x17840d08045011a 0x443e7800b0c9a 0x160028039000e 0xe9c0e7869703b1) (w 0x321c6638241002a 0x160028794800f 0x96c1bb8495047d 0x1404081e106ea)) (q (w 0x274404040118016 0x3c92008c0110016 0x960c9819b05ca 0x4201cc3a70065) (w 0x3bc4ae404f8296 0x85c1b787c080ff 0x143c3a7811d1ed2 0x1af437787210142)))))))) (q (q (q (q (q (w 0x234044868f0d2e 0x19340d085e100fe 0x1f3c4178bef009a 0x4402780610016) (w 0x22c74687b8809b 0xb4c03f8045011a 0x96c1ba81a10bc2 0x14030864d009a)) (q (w 0x2c3e7804f0022 0x7600e806a809b 0x20aa016c02d105d 0x31d402285a1046a) (w 0x742f0800b0c9a 0x19a4016825b06ea 0x143e781a1009a 0x1e54005804f0022))) (q (q (w 0x461498374800b 0x208445383a50065 0x443e980650fae 0x22c0b987cf0342) (w 0x14094814b02ea 0x2152008c7950016 0x3a43a3876102fe 0x4a46d181730022)) (q (w 0x463ca800b000a 0x210c41983590091 0x1efc3fb8d7f00ba 0x35ea00ec5790ffa) (w 0x15c6bf82671066 0x740d087b90fa6 0x340ba80ef0116 0x44002812902e6)))) (q (q (q (w 0x363ca800b0296 0x7e443484c30cfd 0x4628d85d30b72 0x20cc18482ef1af5) (w 0x35fc10b811c803b 0x1afc79887b919ea 0x1f4c3a387611b1e 0x368c0ba808b1ab6)) (q (w 0x440b980e901de 0x15e400281290016 0x321a006c795001a 0x6843e88edf0072) (w 0x5d404581730f9e 0x2c0028129001a 0x746bf40058f2a 0x1ee43e98059108a))) (q (q (w 0x36046817301de 0x4638f81890319 0x1f3404081250ef1 0x446c789250256) (w 0x1cc6bf88330612 0x4a43dc87d3108a 0x1428f800d02e2 0x8dc477400d8016)) (q (w 0x763dc87d700a6 0x72016c23705ed 0x14005800d0306 0x15241ba400d8a3a) (w 0x3405285d5004a 0x2aa006c0050016 0x44401f88010082 0x1f2c09480250102))))) (q (q (q (q (w 0x38c07480f902ea 0x34013800b02ee 0xa840cd400d800a 0x1bc0068794803b) (w 0x1bc002400d800a 0x1ee47828080804b 0x5d409487d303ba 0x4b456d40338016)) (q (w 0x5f43b0877917fe 0x1743dc837702fe 0x2343e987d91cca 0x1428f803317ee) (w 0x9c012800b001a 0x3d45b34005800a 0x143ca400d831a 0x2c404f8080800b))) (q (q (w 0xce5708346804b 0x464004828d0001 0x6042288a9515ea 0x17041e6869e8073) (w 0x240f88095155a 0xa4083403f8302 0xe401f8003013e 0xe002806f0302)) (q (w 0x198454a83c50349 0x7c408580f7022a 0x9400481b103d6 0x45433140258302) (w 0x6c40f5810b01ee 0x2404f80288073 0x6040128039020e 0xe002806f0006)))) (q (q (q (w 0x35fc3e781470fad 0x19e43dc8025908a 0xc00285790016 0xa63e9866900de) (w 0x22c400b81f300d1 0x48c2bf8d470fae 0x19e43dc81811afe 0xc01487d30016)) (q (w 0x12001c00500de 0x943e94017887e 0x15e40058669002e 0x4a450e868e804b) (w 0x85c08e80810d7a 0x22c046823d03c2 0x5243e581dd032e 0x1f4c2bc8d7f04ce))) (w 0x1400586790f72 0x298006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120408805539979),(1,131957167677555),(2,1491059),(3,163354646046384696537060982823722206478346),(5,46),(6,27505091772292294338895895),(7,136905372786777),(8,122105935508618074017660968),(9,2535598340221989761007330443862064),(11,942144),(12,990912328974418034),(13,309519466605533047057358880806),(14,128654403592239),(15,139104194404466),(16,2957639),(17,9298276005923229720630),(18,9335169525961788801139),(19,1974503),(20,136905305710707),(21,76171514168239116367323227),(22,2066283061176164335631),(24,626472622134709624418505949299),(25,309521583184988593589422612486),(26,1139547610090782834),(27,968324503527170077),(29,513466986060439574),(30,136355549544630),(33,121510666362994),(35,118205889339418),(42,3948067138273282482221),(44,131954280636463),(45,623996741834741925980799418482),(47,1121528813870317682),(49,120402429534230),(50,138555109056627),(51,3911173644627768205335),(54,9335038907827156041878),(55,1925351),(56,1121516168412020762),(58,16980295873),(59,76473708486397017264545834),(60,1121516718168154259),(61,37480943641132245744697382),(62,12282405043),(64,1392794),(66,37783396267782814931476486),(67,9298194960925105897498),(71,170161290386949751159460525807690223837198),(72,1892464),(73,35737282371623),(75,120404644126742),(76,136904768397426),(77,118761685827734),(78,1382802750809044680330089144173297673814786058),(81,1117024659184295983),(82,238),(83,1892496),(85,118761685926038),(86,98415552807026),(88,14698111115),(89,120410617757835),(90,3711978096931407598737718757146634),(97,4612104892779514535976),(103,128657558528147),(107,14698127515),(109,8634067138824708964486),(112,139104932954226),(114,120960977617053),(118,129207314825355),(128,11946770586),(137,986372988440338455),(139,986372986695770134),(142,1342130966025822218),(145,1117024664419754118),(151,1378131176279400466),(154,12282388594),(161,86322065752154),(162,1139547610426212505),(164,16711606438),(165,1974507),(166,12282175635),(170,1053936882281431087),(177,2454461274771610029127131088437254),(178,56631425966121),(180,4575067278447493840924),(183,34457706651298199509360650),(193,9187564043226314096687),(205,128654807236655),(213,968390482211733654),(222,1925264),(223,4206249492212479082502),(224,1499250),(228,12147966066),(230,12148097138),(233,1058466321237368946),(238,62126769430542),(251,4206249497711245451311),(254,12282126450),(255,4206132396423546994706),(294,132506923524311),(324,139104395567159),(445,1139547611097399479),(471,5534662808035803062311),(490,58830448975883),(526,1121520566727778418),(527,120410953375858),(543,1499200),(546,5050916750347810930898563658555506),(565,1121523315976364201),(569,9335174024612539990130),(577,36573289955642605348159528),(628,75264155662188648540119154),(633,1017933926738837618),(640,986407080079573106),(654,15705333875),(701,139104933027954),(704,3948049129371794194446),(709,297139765567851497672801648684),(715,134704335839346),(729,33853944816841031007174696),(740,1139534964968824946),(774,76473745654661923538010226),(796,1139547061341233267),(810,986406527370879090),(828,1581239),(833,986406526230118514),(852,216057524879400),(853,139104932823154),(861,3186987),(865,3186995),(868,139104932790386),(881,3219787),(883,224306009833544),(886,3318087),(892,3318099),(917,1117024661197561903),(939,1139547610090717298),(958,108809485518330779562426408),(965,9187464955233519591538),(1038,8634062633022300176498),(1040,544999334170386520),(1043,517973337956999210),(1055,4464630041924447559718),(1058,62126769504303),(1065,544971292731129894),(1067,1080995317913796655),(1086,1117010367546597430),(1112,138548934615101),(1125,1966224),(1133,563016481592983602),(1143,66524816007216),(1165,563012083009683516),(1190,1269782),(1196,68725584314442),(1202,136905372786864),(1203,12953297049),(1219,8389328925),(1267,35737349513230),(1270,1842040971433844776),(1290,98414076256354),(1296,136352328237113),(1306,563013732679901276),(1356,136903761952921),(1367,139104932823221),(1392,68727597441077),(1399,819738705199775883),(1412,5838921742),(1444,9664061462),(1457,68725651284021),(1458,1747432393037717551),(1462,1819489987075645487),(1472,106114483224721),(1500,50031470288921),(1502,31131758528153741401669642),(1519,136905574113449),(1531,9664061455),(1535,16912711768),(1564,138553096110173),(1566,563016481593196636),(1569,16175194339),(1590,4464621031976145002543),(1601,16979435613),(1603,517972787932479526),(1608,14362542169),(1625,63228025888797),(1626,106114214731921),(1635,517972787999858726),(1662,139104395952301),(1709,126456051392551),(1719,9150620988537844391975),(1727,62126769537071),(1733,118207768879242),(1748,222659493994568),(1756,127005875183751),(1795,108807751488354105707266086),(1822,1139547611030438069),(1836,1135043460169924701),(1851,68727597654103),(1859,100059920670745),(1879,824242854582960266),(1885,16912711773),(1902,1085466478122467473),(1913,66524816048183),(1933,14362787854),(1944,12953264273),(1981,1121527714358689959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x96014806f0049 0x16b42d7831d0905 0x31b457083711042 0x1f4c3eb87cb00ca) (w 0x1ee43e787d900b2 0x19e40018029004a 0xe037800b000a 0x84c2858c830b15)) (q (w 0x38f47bd819508fe 0x21146bf82db0292 0x29442b846b0a3e 0x10fc133851d0c9a) (w 0x9600580050006 0x40b48cb30f99 0x6334818f0426 0x2400080310335))) (q (q (w 0xc643b08db9029a 0x21146bf831d063e 0xebc29340018fae 0x20fc2a68103005e) (w 0x28c0418bf70a1e 0x48c0ee87cf0fae 0x10fc01280010fa2 0x1f4c001800b000a)) (q (w 0x21140098d7e8003 0x1ee402c80098fa2 0x1433c851f0fb2 0x193400080030016) (w 0x28d431286e68027 0xfd40b280c313da 0x21146bf850f07e2 0x1ee43e787d90fa2)))) (q (q (q (w 0x2c00286790026 0x30a009c0010006 0x35fc1fa8a35063a 0x1f5c03287d1108a) (w 0x4c33c87b90fb2 0x4001800b000a 0x215c05240018fa6 0x4e04786048007)) (q (w 0x181a012c0270001 0x15ac331861d003a 0x135467e8aaf032a 0x1f4423f850f0a16) (w 0x140a5837b0f9e 0x76012800b0002 0x381c1d380210725 0x23411b8c87198e))) (q (q (w 0x189c50a40218a1e 0x1c0cb8bbd060e 0x5d407180b707aa 0x974130802102ee) (w 0x1c743be40078a1e 0xd640b286a90292 0x19341b7837106ba 0x5d41ea80b48043)) (q (w 0x1b8c38e40298c9a 0x162470385a90782 0x22c11a8237104e 0x1c229802b0052) (w 0x1f64287802104c2 0x178421f87cf0fa2 0x9400e814b0c9a 0x1e00080050016))))) (q (q (q (q (w 0x236a00ec11d0485 0x23404280bf017a 0x1822010c17302ee 0x212014c0b90176) (w 0x52c000402b811a 0x540b18606805f 0x8cc0808c870542 0x974130809d03c2)) (q (w 0x279c09480b707aa 0x56287817702ea 0xc611a823700f5 0x1dc3288093198d) (w 0x66c150807d0c0e 0x5401883710c72 0x1f5c3ec87d10a1e 0x1784002802f0f9e))) (q (q (w 0x1c012800b0002 0x16cc61e4015802e 0x236c208837f0866 0x2d9437c86c3025e) (w 0x279c12e826116da 0x1aec00e402f95c2 0x279c12e8b65177a 0x115c2918656803b)) (q (w 0x90c09788db0c0e 0x4ec02886c3005e 0x5d44f3801d16ca 0x76010802915c2) (w 0x187c00e850f0025 0x84014802a8027 0x1f3c3eb80650026 0x9400b80150cd2)))) (q (q (q (w 0x14174800b000e 0x2a000c0010bc2 0x40e040058306 0x4e7438760800f) (w 0x1e543e780e90075 0x5600580010ec2 0x5e1b8825d0035 0x2c00988450121)) (q (w 0x33c57740138f72 0x5200dc683103a 0xec3e740138026 0x4e0038012802b) (w 0x165c17a80e30355 0x19f40cd85c50542 0x2c14485c90cfe 0x5c408401d8002))) (q (q (w 0x5e000800b1ade 0x8633f85ef06e9 0x5600580010029 0x1d84037802581d2) (w 0xa600986790f2a 0x19e4000894d0035 0x1de200dc0290026 0x1d1c1bb817d1772)) (q (w 0x18a014c7cd07f6 0xa400d87cb1922 0x17543e980e90026 0x19e43ca8761014a) (w 0x943b0401b8026 0x4c33c87950036 0x6e0e681948027 0x96000803b0015)))))) (q (q (q (q (q (w 0x362a010c0210149 0x128420f850101da 0x52014c0010026 0xa43e580f900de) (w 0x7f475740298f2a 0x4c09a830103a6 0xa601e80290002 0xbe3e580f90029)) (q (w 0x1e540378029049a 0x1e52014c0010382 0x19c0384031805e 0x400587cf002a) (w 0xa42bc80310f2a 0x52c003803d00de 0x6840ff88528053 0x1fa473b87fc8063))) (q (q (w 0xe607c80250ff6 0x11cc54c84f10d55 0x6201dc0130002 0x6606b800109d2) (w 0x1d5c36484a50c19 0x1f6201fc0010026 0x1f444588ebb1236 0x106013803b0fa6)) (q (w 0xdbc4f680111015 0xe5411b86ef0dda 0x5bc0468461037e 0x120418683090096) (w 0x7dc0b98177090a 0x12ac3268001022e 0x2c06b815d0a3e 0x406b81130076)))) (q (q (q (w 0x9c02080190f96 0xe001800a8023 0x36c05983e30a05 0x107c03c84f3015a) (w 0x420e80130f16 0xe00880028033 0x2b401dc6550101 0x1e2c27980190286)) (q (w 0x428c84ab0026 0x1464001803f005e 0xe01487b90022 0x25940bc84451db9) (w 0x157c04c80051886 0x1e52002c0130002 0xfa40a240038006 0x400986ab01c2))) (q (q (w 0x1f6413380088023 0x2c28f864d0fa6 0x263dc80290022 0x15ec1448bdf0329) (w 0x46000855f0132 0x400984a100bd 0x30e4007850a807f 0x3e00180090022)) (q (w 0x3e400780051691 0x2c004803f0f96 0x260008034800b 0x14b44ac81710b01) (w 0x1f343e880711ab6 0xe2c1ff87d90f9e 0x54071809b0156 0x2c00984a10002))))) (q (q (q (q (w 0x1401485190012 0x1e54002802f0006 0x16013803d0007 0x1b2004c0970f8d) (w 0x288417a400f81c6 0x146400084f30542 0x172420f800f0052 0xc01485190002)) (q (w 0x943fd400f800a 0x3c3e580f9012e 0x3e3ca8003000a 0x940fb83110ff5) (w 0x407c80090023 0xe346d440098016 0x279c1ff8b6d08b6 0x1dcc570802b01ca))) (q (q (w 0x142c4c380f109aa 0x1e8c3cd887d012e 0x1f2c00487930f42 0x1464000800f00b6) (w 0xc00280290016 0x1f5c188801c8013 0x2c39580010086 0x3e4008400f8a32)) (q (w 0x43dc800f0f96 0xc00280290016 0x32007c7950012 0x1540238b63061a) (w 0x1fc472c8017004a 0x2c3fd88031022 0x5da006c0390f96 0xcc3fe4011805a)))) (q (q (q (w 0x2a00ac7e9010e 0x3d400a80010062 0x974130801101de 0x3418888ef1de6) (w 0x3c3dc80390f96 0x14014800b0012 0xe00387950006 0x1d400080b10075)) (q (w 0x3cc405340058006 0x6f2003c0030026 0x2600980031e62 0x13cc03681050159) (w 0x1724009841f000a 0x1600180750002 0x215c00280430041 0x2c00380090a32))) (q (q (w 0xc000801f00ea 0x4c7988002800b 0x2c40e48194800f 0x55400d400d8002) (w 0x2c65a8b81001a 0x4c001817f0002 0x3601388cb00de 0x3e00189670025)) (q (w 0x4c4b380191e35 0x1c5fb80050cf2 0x2400685190016 0x2c2401140118006) (w 0x2c0038bf7001e 0x1464008805b0f96 0x140048001001a 0x1f32000c0030cf2))))))) (q (w 0x1de461c8bff006e 0x4c002800112ce 0xc33c8f1b0006 0x5800717ee) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4159,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1059,Z2065,Z2922⟩,⟨(R Z298 u66 66),Z1216,(R u48 Z2224 48),(R (R Z3228 u94 94) u125 125)⟩,⟨Z542,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2379 u112 112),Z3692⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2719,Z3956⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2103,Z2968⟩,⟨Z384,Z1235,Z2259,Z3424⟩,⟨(R Z614 u92 92),Z1415,Z2597,Z3800⟩,⟨Z935,Z1799,Z2753,Z4048⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3007⟩,⟨(R u1 Z426 1),Z1268,Z2309,Z3525⟩,⟨Z638,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2641 u123 123),Z3901⟩,⟨(R Z966 u81 81),(R (R Z1874 u33 33) u39 39),Z2788,Z4074⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R u48 Z2341 48),Z3635⟩,⟨(R (R Z695 u16 16) u142 142),Z1521,Z2679,(R (R Z3928 u39 39) u103 103)⟩,⟨Z1023,(R u34 Z1922 34),Z2859,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1069,Z2076,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z308 15),Z1223,(R u48 Z2230 48),Z3317⟩,⟨Z554,Z1395,(R u48 (R u40 Z2446 40) 48),Z3704⟩,⟨(R u18 Z890 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3960⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),(R Z2114 u97 97),Z2977⟩,⟨(R Z401 u104 104),Z1245,(R Z2275 u112 112),Z3488⟩,⟨Z618,Z1452,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3817⟩,⟨(R Z941 u17 17),(R u40 (R u34 Z1810 34) 40),Z2761,Z4054⟩⟩,⟨⟨Z194,Z1159,(R u98 Z2158 98),(R Z3016 u114 114)⟩,⟨(R u65 Z441 65),Z1277,Z2317,Z3561⟩,⟨Z652,Z1501,(R Z2646 u123 123),Z3907⟩,⟨(R u18 Z972 18),Z1888,Z2795,Z4078⟩⟩,⟨⟨Z244,Z1192,Z2203,Z3177⟩,⟨(R u15 Z518 15),Z1341,(R u48 Z2345 48),Z3642⟩,⟨(R Z720 u94 94),Z1617,Z2690,Z3935⟩,⟨Z1037,(R u98 Z1948 98),(R u40 Z2878 40),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1074 u81 81),(R Z2086 u33 33),Z2948⟩,⟨Z329,Z1227,(R u48 Z2240 48),Z3323⟩,⟨(R Z564 u79 79),Z1401,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3749⟩,⟨(R u82 Z907 82),Z1766,Z2736,Z4034⟩⟩,⟨⟨Z174,Z1129,(R u34 Z2119 34),(R Z2991 u50 50)⟩,⟨(R Z405 u104 104),Z1254,Z2294,Z3495⟩,⟨(R u15 Z622 15),(R (R Z1468 u31 31) u157 157),Z2623,Z3848⟩,⟨Z951,(R u98 Z1828 98),Z2769,Z4061⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),Z2166,Z3086⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R Z2327 u125 125),Z3586⟩,⟨Z664,Z1506,Z2655,Z3914⟩,⟨(R u18 Z985 18),(R (R Z1904 u97 97) u103 103),(R Z2805 u114 114),(R (R Z4109 u39 39) u103 103)⟩⟩,⟨⟨Z281,Z1200,Z2211,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z525 15),Z1355,Z2363,Z3661⟩,⟨(R u15 Z735 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2694 u114 114),Z3939⟩,⟨(R Z1044 u17 17),(R u48 (R u40 Z2025 40) 48),Z2898,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1083 18),Z2093,(R (R Z2961 u123 123) u125 125)⟩,⟨(R (R Z351 u79 79) u103 103),Z1231,Z2252,Z3328⟩,⟨Z600,Z1407,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩,⟨Z922,Z1781,(R Z2748 u125 125),Z4040⟩⟩,⟨⟨Z184,Z1141,(R u34 Z2132 34),Z2997⟩,⟨(R u1 Z420 1),Z1262,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3505⟩,⟨(R u15 Z632 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2632,Z3868⟩,⟨Z962,(R Z1850 u104 104),Z2781,(R (R Z4067 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1181 u95 95),Z2179,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z486,(R u18 Z1297 18),(R u48 Z2331 48),Z3604⟩,⟨(R Z668 u79 79),Z1513,(R Z2670 u50 50),Z3918⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),(R u127 Z2843 127),(R (R Z4113 u39 39) u103 103)⟩⟩,⟨⟨Z288,Z1212,(R Z2220 u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z531 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2375,Z3668⟩,⟨Z814,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2700,(R (R Z3949 u39 39) u103 103)⟩,⟨Z1052,(R u40 Z2030 40),(R (R Z2910 u104 104) u128 128),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2067,Z2932⟩,⟨Z300,Z1217,Z2226,(R (R Z3229 u94 94) u128 128)⟩,⟨Z546,(R (R Z1391 u92 92) u123 123),(R Z2381 u112 112),Z3696⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1735 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3957⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),Z2106,Z2969⟩,⟨Z393,Z1236,Z2265,Z3445⟩,⟨(R Z615 u92 92),Z1418,Z2598,Z3810⟩,⟨Z936,(R u40 (R u34 Z1800 34) 40),Z2755,Z4049⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2152 98),Z3010⟩,⟨(R u65 Z434 65),Z1271,Z2311,Z3553⟩,⟨Z643,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2642 u123 123),Z3902⟩,⟨(R Z967 u81 81),(R (R Z1875 u33 33) u39 39),Z2789,Z4075⟩⟩,⟨⟨(R u65 Z237 65),Z1189,Z2197,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z512,(R u82 Z1322 82),(R u48 Z2342 48),Z3637⟩,⟨Z701,Z1525,Z2680,Z3929⟩,⟨Z1025,(R u98 Z1936 98),(R u40 Z2871 40),Z4121⟩⟩⟩,⟨⟨⟨⟨Z88,Z4164,Z88,Z88⟩,(R Z1070 u81 81),Z2077,(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z314 15),Z1224,Z2231,Z3318⟩,⟨Z558,Z1398,(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z3706⟩,⟨(R u18 Z891 18),Z1746,Z2729,Z4019⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),(R Z2115 u97 97),Z2978⟩,⟨(R Z402 u104 104),Z1247,Z2276,Z3489⟩,⟨(R u15 Z619 15),Z1453,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3823⟩,⟨Z948,(R u40 (R u34 Z1811 34) 40),Z2762,Z4055⟩⟩,⟨⟨(R u1 Z205 1),Z1161,(R u98 Z2160 98),(R Z3017 u114 114)⟩,⟨(R u65 Z443 65),Z1280,(R Z2323 u125 125),Z3581⟩,⟨Z653,Z1502,Z2647,Z3908⟩,⟨(R u18 Z974 18),Z1898,Z2799,(R (R Z4103 u39 39) u103 103)⟩⟩,⟨⟨Z275,Z1196,Z2205,Z3195⟩,⟨(R u15 Z519 15),Z1343,Z2354,Z3644⟩,⟨(R Z721 u94 94),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2691,Z3936⟩,⟨Z1038,(R u98 Z1949 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,(R Z2088 u33 33),Z2958⟩,⟨Z332,Z1228,(R u48 Z2241 48),Z3324⟩,⟨Z565,Z1403,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨(R u82 Z910 82),(R (R Z1768 u33 33) u39 39),Z2739,Z4035⟩⟩,⟨⟨Z175,Z1130,(R u34 Z2122 34),Z2992⟩,⟨Z406,(R Z1256 u17 17),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3496⟩,⟨Z628,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2626,Z3849⟩,⟨Z952,(R u98 Z1839 98),(R Z2776 u50 50),Z4062⟩⟩,⟨⟨(R u1 Z212 1),(R Z1177 u95 95),Z2170,Z3087⟩,⟨(R u65 Z450 65),Z1288,(R Z2328 u125 125),Z3598⟩,⟨(R Z665 u79 79),Z1507,Z2656,Z3915⟩,⟨(R u82 Z997 82),Z1905,(R u127 Z2834 127),(R (R Z4110 u39 39) u103 103)⟩⟩,⟨⟨Z282,Z1202,Z2214,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z528,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2364,Z3663⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z2696 u114 114),Z3944⟩,⟨(R Z1046 u17 17),(R u48 (R u40 Z2026 40) 48),(R (R Z2906 u104 104) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1087 18),Z2094,(R (R Z2964 u123 123) u125 125)⟩,⟨(R (R Z352 u79 79) u103 103),Z1232,Z2253,Z3382⟩,⟨Z604,Z1411,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3793⟩,⟨Z924,Z1792,(R Z2750 u125 125),Z4044⟩⟩,⟨⟨Z185,(R (R Z1150 u31 31) u151 151),(R u34 Z2134 34),Z2998⟩,⟨(R u1 Z421 1),Z1264,Z2303,Z3517⟩,⟨(R u15 Z633 15),Z1490,Z2633,Z3895⟩,⟨Z963,Z1852,Z2782,Z4068⟩⟩,⟨⟨(R u65 Z227 65),Z1182,(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z497,(R u18 Z1299 18),(R u48 Z2332 48),Z3613⟩,⟨(R Z670 u79 79),Z1514,(R Z2671 u50 50),Z3923⟩,⟨(R u82 Z1009 82),(R u40 (R u34 Z1916 34) 40),(R u127 Z2847 127),Z4114⟩⟩,⟨⟨Z289,Z1213,(R Z2221 u123 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z532,Z1381,(R Z2376 u112 112),Z3670⟩,⟨Z815,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2706,Z3950⟩,⟨Z1053,(R u48 (R u40 Z2031 40) 48),(R (R Z2911 u104 104) u128 128),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2070,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z302 15),Z1218,(R u48 Z2228 48),(R u127 Z3260 127)⟩,⟨Z547,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u127 Z2420 127),Z3697⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1736 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3958⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),Z2109,Z2971⟩,⟨Z396,Z1239,Z2269,Z3446⟩,⟨(R Z616 u92 92),Z1420,Z2610,Z3813⟩,⟨Z937,(R u34 Z1801 34),Z2756,Z4050⟩⟩,⟨⟨(R Z190 u66 66),Z1156,(R u98 Z2154 98),(R Z3013 u114 114)⟩,⟨(R u65 Z437 65),Z1273,Z2313,Z3559⟩,⟨Z650,(R (R Z1498 u94 94) u125 125),(R Z2644 u123 123),Z3903⟩,⟨Z970,Z1886,Z2793,Z4076⟩⟩,⟨⟨(R u65 Z238 65),Z1190,Z2200,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z513 15),(R u82 Z1323 82),(R u48 Z2343 48),Z3639⟩,⟨Z710,Z1526,Z2681,Z3930⟩,⟨Z1027,(R u98 Z1937 98),Z2872,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1071 u81 81),Z2080,Z2946⟩,⟨(R u15 Z317 15),Z1225,(R u48 Z2235 48),Z3319⟩,⟨(R Z559 u79 79),Z1399,Z2488,Z3732⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1754,Z2732,(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨Z139,(R u82 Z1121 82),(R Z2116 u97 97),(R Z2989 u50 50)⟩,⟨(R Z403 u104 104),Z1248,Z2283,Z3491⟩,⟨(R u15 Z620 15),Z1455,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3842⟩,⟨Z949,(R u34 Z1813 34),Z2767,Z4059⟩⟩,⟨⟨(R u1 Z206 1),Z1162,(R u98 Z2161 98),Z3071⟩,⟨(R u65 Z446 65),(R Z1282 u81 81),(R Z2325 u125 125),Z3582⟩,⟨Z654,Z1503,Z2652,Z3912⟩,⟨(R u18 Z981 18),(R (R Z1900 u97 97) u103 103),(R Z2802 u114 114),(R (R Z4104 u39 39) u103 103)⟩⟩,⟨⟨Z276,Z1197,Z2207,Z3197⟩,⟨Z522,Z1344,Z2361,Z3649⟩,⟨(R Z722 u94 94),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2692,Z3937⟩,⟨Z1039,(R u98 Z1950 98),Z2886,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1077 18),(R Z2089 u33 33),(R (R Z2959 u123 123) u125 125)⟩,⟨(R (R Z348 u79 79) u103 103),Z1229,(R u48 Z2242 48),Z3325⟩,⟨Z595,Z1404,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1769 u33 33) u39 39),Z2742,(R (R Z4038 u39 39) u103 103)⟩⟩,⟨⟨Z176,Z1132,(R u34 Z2125 34),Z2994⟩,⟨(R u1 Z408 1),(R Z1259 u17 17),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3498⟩,⟨(R u15 Z630 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2627,Z3854⟩,⟨Z960,(R u98 Z1840 98),(R Z2778 u50 50),Z4063⟩⟩,⟨⟨(R u1 Z213 1),(R Z1179 u95 95),Z2172,Z3091⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2329,Z3602⟩,⟨(R Z666 u79 79),Z1509,Z2664,Z3916⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1906 34) 40),(R u127 Z2837 127),(R (R Z4111 u39 39) u103 103)⟩⟩,⟨⟨Z283,Z1210,(R Z2217 u123 123),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z529 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2365,Z3665⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z2697 u114 114),Z3945⟩,⟨(R Z1048 u17 17),(R u48 (R u40 Z2028 40) 48),(R Z2907 u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1088 18),Z2096,Z2965⟩,⟨Z353,Z1233,Z2257,Z3385⟩,⟨(R Z612 u92 92),Z1412,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3794⟩,⟨Z926,(R (R Z1794 u97 97) u103 103),(R Z2751 u125 125),Z4045⟩⟩,⟨⟨Z186,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3003⟩,⟨(R u1 Z423 1),Z1265,Z2304,Z3521⟩,⟨(R u15 Z634 15),(R (R Z1494 u94 94) u95 95),Z2636,Z3896⟩,⟨(R Z964 u81 81),Z1860,Z2783,Z4069⟩⟩,⟨⟨(R u65 Z231 65),Z1184,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z498,(R u18 Z1302 18),(R u48 Z2333 48),Z3632⟩,⟨Z671,Z1515,(R Z2673 u50 50),Z3924⟩,⟨(R u82 Z1012 82),(R u40 (R u34 Z1917 34) 40),(R u127 Z2850 127),Z4118⟩⟩,⟨⟨Z293,Z1214,(R Z2222 u123 123),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z536,(R (R Z1388 u92 92) u95 95),(R Z2377 u112 112),Z3689⟩,⟨Z817,(R u34 Z1720 34),Z2707,Z3951⟩,⟨Z1057,(R u40 (R Z2034 u39 39) 40),Z2912,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z2074,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z305 15),Z1222,(R u48 Z2229 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3703⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1739 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3959⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R Z2112 u97 97),Z2972⟩,⟨Z400,Z1242,(R Z2271 u112 112),Z3449⟩,⟨(R Z617 u92 92),Z1447,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3816⟩,⟨(R Z940 u17 17),(R u34 Z1802 34),Z2757,(R (R Z4053 u39 39) u103 103)⟩⟩,⟨⟨(R Z191 u66 66),Z1158,(R u98 Z2157 98),(R Z3015 u114 114)⟩,⟨(R u65 Z440 65),Z1274,Z2315,Z3560⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),(R Z2645 u123 123),(R (R Z3906 u39 39) u103 103)⟩,⟨(R u18 Z971 18),Z1887,Z2794,Z4077⟩⟩,⟨⟨(R u65 Z239 65),Z1191,Z2201,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z517 15),(R u82 Z1334 82),(R u48 Z2344 48),Z3641⟩,⟨Z719,Z1606,Z2682,Z3934⟩,⟨Z1032,(R u98 Z1938 98),(R u40 Z2875 40),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1072 u81 81),Z2083,Z2947⟩,⟨(R Z323 u39 39),Z1226,(R u48 Z2236 48),Z3321⟩,⟨(R Z560 u79 79),Z1400,Z2499,Z3745⟩,⟨(R u82 Z906 82),Z1756,Z2733,Z4030⟩⟩,⟨⟨Z172,(R Z1126 u94 94),Z2117,(R Z2990 u50 50)⟩,⟨(R Z404 u104 104),Z1251,Z2285,Z3493⟩,⟨(R u15 Z621 15),Z1464,Z2621,Z3847⟩,⟨Z950,(R u98 Z1827 98),Z2768,Z4060⟩⟩,⟨⟨(R u1 Z207 1),Z1168,(R u98 Z2163 98),Z3085⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),(R Z2326 u125 125),Z3585⟩,⟨Z663,Z1504,Z2654,Z3913⟩,⟨(R u18 Z983 18),(R (R Z1901 u97 97) u103 103),(R Z2804 u114 114),(R (R Z4108 u39 39) u103 103)⟩⟩,⟨⟨Z277,Z1199,Z2209,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u15 Z524 15),Z1349,Z2362,Z3651⟩,⟨(R Z723 u94 94),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2693,Z3938⟩,⟨Z1043,(R Z1955 u104 104),Z2889,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1081 18),Z2091,(R (R Z2960 u123 123) u125 125)⟩,⟨(R (R Z350 u79 79) u103 103),Z1230,Z2247,Z3327⟩,⟨Z598,Z1406,Z2525,Z3773⟩,⟨Z917,Z1780,(R Z2747 u125 125),Z4039⟩⟩,⟨⟨Z177,Z1135,(R u34 Z2131 34),Z2995⟩,⟨(R u1 Z417 1),(R Z1260 u17 17),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3500⟩,⟨(R u15 Z631 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2630,Z3866⟩,⟨Z961,(R u98 Z1841 98),(R Z2779 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z225 65),(R Z1180 u95 95),Z2174,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z455,(R u18 Z1293 18),(R u48 Z2330 48),Z3603⟩,⟨(R Z667 u79 79),Z1510,Z2665,Z3917⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R u127 Z2841 127),(R (R Z4112 u39 39) u103 103)⟩⟩,⟨⟨Z287,Z1211,(R Z2219 u123 123),Z3220⟩,⟨(R u15 Z530 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2374,Z3666⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z2699 u114 114),Z3946⟩,⟨Z1051,(R u48 (R u40 Z2029 40) 48),(R (R Z2909 u104 104) u128 128),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),Z2102,Z2966⟩,⟨(R u40 Z363 40),Z1234,Z2258,Z3422⟩,⟨Z613,Z1413,Z2594,Z3799⟩,⟨Z934,(R (R Z1795 u97 97) u103 103),(R Z2752 u125 125),Z4046⟩⟩,⟨⟨Z187,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3004⟩,⟨(R u1 Z424 1),Z1267,Z2306,Z3524⟩,⟨Z637,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2639,Z3900⟩,⟨(R Z965 u81 81),Z1872,Z2787,Z4073⟩⟩,⟨⟨(R u65 Z232 65),Z1186,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3111⟩,⟨(R Z509 u66 66),(R u18 Z1303 18),Z2339,Z3633⟩,⟨(R (R Z694 u16 16) u142 142),Z1516,Z2678,Z3925⟩,⟨(R Z1021 u92 92),(R u40 (R u34 Z1918 34) 40),(R Z2855 u103 103),Z4119⟩⟩,⟨⟨(R Z296 u66 66),Z1215,Z2223,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z541,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2378 u112 112),Z3690⟩,⟨Z820,(R u34 Z1723 34),Z2710,Z3955⟩,⟨Z1058,Z2064,Z2920,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
