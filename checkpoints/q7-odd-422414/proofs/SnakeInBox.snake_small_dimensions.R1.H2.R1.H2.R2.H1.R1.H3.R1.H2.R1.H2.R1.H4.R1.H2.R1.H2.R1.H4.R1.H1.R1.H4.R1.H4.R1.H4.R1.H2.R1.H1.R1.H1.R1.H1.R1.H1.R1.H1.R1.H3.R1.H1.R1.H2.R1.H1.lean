import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2570664 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 837765199746654346) (lf 1089990970954113170) (lf 139104933028053)) (node (lf 918828892453707914) (lf 132504104607889) (lf 1794139) (lf 3424537)) (node (lf 118209782145171) (lf 1116998272919437464) (lf 128108608643271) (lf 3162451)) (node (lf 105563922071704) (lf 14564270279) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 13355786375) (lf 1917034) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 16443482325) (lf 16712114393)) (node (lf 88520417992845) (lf 133602945179827) (lf 999920078253801626) (lf 3211559)) (node (lf 7969714099905612644488) (lf 12550815898) (lf 66527500755017) (lf 3375457)) (node (lf 56628540137479) (lf 128657491853515) (lf 16040943791) (lf 138548129792016))) (node (node (node (lf 110512261177481) (lf 136354072559706) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082866342) (lf 119311441649815) (lf 3129472)) (node (lf 12013707411) (lf 12148170901) (lf 121510733455517) (lf 3506487)) (node (lf 120407060603019) (lf 95509714830349899516968988) (lf 1080992019110232232) (lf 3359083)) (node (lf 1384489) (lf 14832738445) (lf 64329148555347) (lf 105563585773596))) (node (node (node (lf 13624254603) (lf 138555109113976) (lf 13624254603) (lf 13624254603)) (lf 62126769446929) (lf 8120901717) (lf 3227907)) (node (lf 1677910035) (lf 16711606453) (lf 63229100089443) (lf 3547567)) (node (lf 720662262378037388) (lf 56630687883271) (lf 130307900137643) (lf 3252619)) (node (lf 32438747488267) (lf 63227757748243) (lf 2007157) (lf 105565330604086)))) (node (node (node (node (lf 9799024774) (lf 1572928) (lf 9799024774) (lf 9799024774)) (lf 1417261) (lf 7852433491) (lf 1117027414004367540)) (node (lf 3154255887) (lf 32439284441139) (lf 1558296054712647754) (lf 3522845)) (node (lf 963870386017198226) (lf 1531963) (lf 131407143526567) (lf 3359063)) (node (lf 160532187676712) (lf 14564270217) (lf 130307900154029) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 2064508) (lf 11208417415) (lf 11208417415)) (lf 26941189349391) (lf 1761367) (lf 68727329235005)) (node (lf 792721505079378060) (lf 133603213631667) (lf 6241869909) (lf 3309867)) (node (lf 3959660571) (lf 35738222026805) (lf 13282160193960348811304) (lf 3514795)) (node (lf 127005338443943) (lf 1679437) (lf 7584194665) (lf 105563317338136))) (node (node (node (lf 900812294652559497) (lf 133056342933606) (lf 900812294652559497) (lf 900812294652559497)) (lf 1450033) (lf 122609976533143) (lf 8658067569)) (node (lf 12013756563) (lf 30239992635415) (lf 139103053717661) (lf 3506491)) (node (lf 837755303000948874) (lf 1441222253865304112) (lf 59930565173323) (lf 3244397)) (node (lf 11879653543) (lf 630801) (lf 1666395641519816754) (lf 126454307012636))) (node (node (lf 11476885643) (lf 106114751783081) (lf 8120901657) (lf 3326211)) (node (lf 47832447000599) (lf 12282306713) (lf 133606435250403) (lf 3293509)) (node (lf 990878240020267148) (lf 118210990497927) (lf 1071986469458690218) (lf 3506553)) (node (lf 10994520702001000833034) (lf 12470512453668838203410) (lf 68727329415253) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 128655746220096) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 7852499029) (lf 66528306077785)) (node (lf 96216999387275) (lf 32439284424723) (lf 122610379350227) (lf 3473695)) (node (lf 1261056275853262856) (lf 32439015923739) (lf 1071984270166999206) (lf 3342681)) (node (lf 12081004712) (lf 58829979623499) (lf 139104127393965) (lf 1179664))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 1360113478899384334) (lf 1540279456911474710) (lf 14020102025498287898684)) (node (lf 1543675923) (lf 1089971177462849682) (lf 68725718605853) (lf 3457327)) (node (lf 6107127827) (lf 33539064504349) (lf 132506789404841) (lf 3342691)) (node (lf 100617059360903) (lf 893005) (lf 13577380161132188991536) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 999917878962077846) (lf 1056889)) (node (lf 10182981059645284720658) (lf 1396146124410372118) (lf 1135028616763703452) (lf 3309885)) (node (lf 981886983751221386) (lf 696397) (lf 1630362445917470794) (lf 3375473)) (node (lf 11879653513) (lf 1513271052548505616) (lf 134706483716275) (lf 136349911810076))) (node (node (lf 9887797121270329483274) (lf 132504104607919) (lf 136903762043081) (lf 3514795)) (node (lf 5838659591) (lf 16711688373) (lf 1892455) (lf 3342663)) (node (lf 19193348118) (lf 126457260597382) (lf 1941613) (lf 3375485)) (node (lf 129204361732267) (lf 133605361361107) (lf 13724918087124272185396) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 16443416787) (lf 1693423836756508760)) (node (lf 95667176464518) (lf 11289668611578937106450) (lf 121510733373595) (lf 3227941)) (node (lf 14563877013) (lf 1414162721943142426) (lf 1071983720075411622) (lf 3490139)) (node (lf 56628540153895) (lf 129207314784459) (lf 16175194347) (lf 128652524994576))) (node (node (node (lf 92919001325703) (lf 126458467762266) (lf 92919001325703) (lf 92919001325703)) (lf 96218744414351) (lf 119311441748167) (lf 16980541660)) (node (lf 3422773267) (lf 3557187605) (lf 6241755165) (lf 3309875)) (node (lf 85232590957988797898440714) (lf 68723839311925) (lf 136905372803241) (lf 3178857)) (node (lf 819750800968704134) (lf 14832738507) (lf 132507124990128) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 136355548954736) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 5973401673) (lf 1056833)) (node (lf 117108525703317) (lf 100617327796375) (lf 14967062742) (lf 3440961)) (node (lf 10478164998020038606860) (lf 1745101) (lf 131407546245347) (lf 3424627)) (node (lf 15637749897) (lf 63228026200147) (lf 134156727894194) (lf 1425454))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 136903761928345) (lf 3162383)) (node (lf 118207768879251) (lf 16711688345) (lf 1612345848116297798) (lf 3260747)) (node (lf 106113677893785) (lf 5973286983) (lf 68727060930605) (lf 3359103)) (node (lf 102816082649227) (lf 133605361344659) (lf 136905641320661) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 1053937981860438154) (lf 1744981) (lf 139104933028021)) (node (lf 1171471) (lf 7084346957107568115856) (lf 51133398278171) (lf 3277083)) (node (lf 118209782145159) (lf 1116992775226982552) (lf 128108608643239) (lf 3277139)) (node (lf 105563922071696) (lf 15638012103) (lf 132507057873069) (lf 3506559))) (node (node (node (lf 10134610055) (lf 1966192) (lf 10134610055) (lf 10134610055)) (lf 1062946280693907596) (lf 14832803989) (lf 16712016089)) (node (lf 6493974569610265067656) (lf 102816485367955) (lf 990912328639266970) (lf 3309863)) (node (lf 1269787) (lf 12550750362) (lf 66527500754985) (lf 3408225)) (node (lf 10847144907794660253702) (lf 119860459298954) (lf 16040911023) (lf 85772107743256))) (node (node (node (lf 756688309946753158) (lf 138553095848026) (lf 756688309946753158) (lf 756688309946753158)) (lf 1071953480082866318) (lf 122609976631495) (lf 1958111)) (node (lf 10403111059) (lf 16443154611) (lf 139103053766861) (lf 3522871)) (node (lf 120409073885339) (lf 1581121) (lf 1117020816129196200) (lf 3391851)) (node (lf 3288670247) (lf 15906480269) (lf 64329148424243) (lf 1277980))) (node (node (lf 10403045515) (lf 106114751783085) (lf 5973385241) (lf 3260675)) (node (lf 1677910023) (lf 12953510057) (lf 194620672491619) (lf 3178821)) (node (lf 8117288054694580748428) (lf 1468220762355195910) (lf 131407411962059) (lf 3375481)) (node (lf 58827831894059) (lf 63228026183699) (lf 68727597867123) (lf 1490998)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 5704933397) (lf 1135041812513849524)) (node (lf 3154239499) (lf 63225610018867) (lf 1558296054712647706) (lf 3359007)) (node (lf 963870386017198214) (lf 33539064487979) (lf 127008828350631) (lf 3424599)) (node (lf 1417385) (lf 15638012041) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 119861129461846) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 48934106587159) (lf 14020102025498824900700)) (node (lf 792721505079378056) (lf 133602945163411) (lf 6241869901) (lf 3359023)) (node (lf 6107144219) (lf 35738222026797) (lf 13282196226605859799080) (lf 3539297)) (node (lf 100616656707719) (lf 630859) (lf 62129722695729) (lf 1245208))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 35737416622125) (lf 999917878962176198) (lf 1056893)) (node (lf 14161240211) (lf 170427993702438) (lf 139103053652125) (lf 3522875)) (node (lf 981870491076804746) (lf 175930450911280) (lf 59930565173291) (lf 3309933)) (node (lf 1384615) (lf 925769) (lf 1666395641519685682) (lf 128653330300956))) (node (node (lf 13624369291) (lf 97318524493969) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 3691175955) (lf 16711606441) (lf 15705358563) (lf 3342661)) (node (lf 990879889489035404) (lf 127008023044231) (lf 1071986469458493610) (lf 3539321)) (node (lf 10994736881380184383498) (lf 120410953392339) (lf 68727329415221) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 7852433429) (lf 13872528070710125199448)) (node (lf 96216999387271) (lf 63225878470707) (lf 122610379350219) (lf 3490079)) (node (lf 10268893333) (lf 1414163272303001642) (lf 8781695141208057757862) (lf 3359067)) (node (lf 1368103) (lf 58829979607051) (lf 1080994218401956012) (lf 117657408552976))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 1360112928808026126) (lf 1540279456911376406) (lf 139104664527069)) (node (lf 1812127763) (lf 1089973376486105234) (lf 8389369941) (lf 3522863)) (node (lf 3959644171) (lf 68723570860085) (lf 136904835915977) (lf 3424615)) (node (lf 127005875364007) (lf 630797) (lf 132507192107185) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 999917328870719638) (lf 8658034753)) (node (lf 10182981059645553156114) (lf 12282388647) (lf 1135028616763637916) (lf 3350935)) (node (lf 1286173) (lf 178126521466952) (lf 1630362445917470762) (lf 3457393)) (node (lf 15637815465) (lf 1728595) (lf 134706483585203) (lf 138548935098396))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 119311441666201) (lf 3547567)) (node (lf 5838921751) (lf 16711590041) (lf 57731273482311) (lf 3162443)) (node (lf 19193348110) (lf 126458200121478) (lf 68727060930667) (lf 3391869)) (node (lf 102815948431499) (lf 133605361377491) (lf 13724936101522781667380) (lf 138550679928886)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 14295916693) (lf 13872528070710125199448)) (node (lf 95667109314694) (lf 11289920813158069854226) (lf 122610245001371) (lf 3260709)) (node (lf 10805780617) (lf 102816351084699) (lf 1908841) (lf 3539291)) (node (lf 30239724199943) (lf 120410282221707) (lf 16175194343) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 128657491050586) (lf 110511187370119) (lf 110511187370119)) (lf 131403384971431) (lf 119311441748119) (lf 16980476124)) (node (lf 5570256915) (lf 7852171315) (lf 8389369885) (lf 3326259)) (node (lf 102814874558611) (lf 68723839311917) (lf 132506789159081) (lf 3211625)) (node (lf 1035927981531660455) (lf 15906480331) (lf 132507124957360) (lf 138548666662936))) (node (node (node (lf 5033517067) (lf 138554572243056) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 8120901719) (lf 3162371)) (node (lf 954862087250813074) (lf 100617260679318) (lf 761945) (lf 3473729)) (node (lf 121506840682651) (lf 14228750536) (lf 131407546245291) (lf 3178869)) (node (lf 1400875) (lf 63227623530515) (lf 134156727763122) (lf 131953073193006))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 1117012018962530456) (lf 3244303)) (node (lf 100615582834823) (lf 16711491737) (lf 1612345848116297766) (lf 3342667)) (node (lf 106113677893777) (lf 7047028807) (lf 13429734148749316948012) (lf 3383707)) (node (lf 129205167055019) (lf 981902380739747986) (lf 136905641320629) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 1053944578930204810) (lf 5973385299) (lf 139104664330421)) (node (lf 1140973579) (lf 8855301943827497320616) (lf 51133398212635) (lf 3391773)) (node (lf 819738705199775878) (lf 1116998272919339160) (lf 128108608413863) (lf 3293523)) (node (lf 105563922038928) (lf 13490512009) (lf 139104127639757) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1982578) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 16443416725) (lf 136905574121688)) (node (lf 720655664502898824) (lf 133603213615283) (lf 999919527894007962) (lf 3162411)) (node (lf 1946378259) (lf 102816283967642) (lf 66528037642313) (lf 3440993)) (node (lf 100617059377319) (lf 128656552321162) (lf 1080995317913796782) (lf 100065759117336))) (node (node (node (lf 900812294115631238) (lf 128658296356966) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082833550) (lf 122609976631447) (lf 1949918)) (node (lf 12013723795) (lf 2007221) (lf 121510733389981) (lf 3359035)) (node (lf 120409073868947) (lf 1441222253865304112) (lf 1117024664621220008) (lf 3457387)) (node (lf 7046766631) (lf 1062970472097464460) (lf 63228563054643) (lf 117658213859356))) (node (node (lf 11476787339) (lf 97318524526737) (lf 8120901705) (lf 3285391)) (node (lf 3691192343) (lf 12953510041) (lf 194621209362531) (lf 3195205)) (node (lf 990879889489084564) (lf 1468229558448218118) (lf 131407411962027) (lf 3424633)) (node (lf 58827026554891) (lf 12470404365078758055954) (lf 66528306159701) (lf 117659958689846)))) (node (node (node (node (lf 4764803079) (lf 119859653066816) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 7852466261) (lf 1135043461982617780)) (node (lf 3154239495) (lf 63225878454323) (lf 1558296054712582170) (lf 3408159)) (node (lf 1253401) (lf 33539064487963) (lf 131407143297191) (lf 3490135)) (node (lf 1482921) (lf 1044953874296258696) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 1360113478899417126) (lf 47834326425623) (lf 14020102025498824900668)) (node (lf 792721505079361672) (lf 133603213598867) (lf 8389369947) (lf 3408175)) (node (lf 50031738724379) (lf 35738222026781) (lf 136905372803303) (lf 3162467)) (node (lf 127005875314855) (lf 7315497035) (lf 7584194609) (lf 117657945423896))) (node (node (node (lf 1006739467) (lf 138553901154406) (lf 1006739467) (lf 1006739467)) (lf 62125695688749) (lf 999917878962176150) (lf 8658067521)) (node (lf 14161436819) (lf 170427993702422) (lf 1135028616763703500) (lf 3178813)) (node (lf 981886983818403986) (lf 12953460897) (lf 59930564976683) (lf 3342701)) (node (lf 15637749927) (lf 598033) (lf 1666395090623021106) (lf 131951865233436))) (node (node (lf 13624500363) (lf 132503030849705) (lf 136903762043093) (lf 3449251)) (node (lf 5838659603) (lf 16711606425) (lf 16242229475) (lf 3162439)) (node (lf 1812127759) (lf 126458200129735) (lf 1062978719843958954) (lf 3187075)) (node (lf 102816082665643) (lf 133605092925651) (lf 68727597867093) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 133053792796736) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 14564368595) (lf 1693423836756607080)) (node (lf 79174434898054) (lf 63225610002451) (lf 122610379350171) (lf 3522847)) (node (lf 10805780631) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3391835)) (node (lf 30239724216359) (lf 1486237360156401674) (lf 1135037413930401964) (lf 119856431841296))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510375) (lf 1540278906820018198) (lf 139104597410012)) (node (lf 3422740499) (lf 1482805) (lf 6241820701) (lf 3162419)) (node (lf 6107127819) (lf 68723570860077) (lf 136904835915945) (lf 3457383)) (node (lf 127005338427527) (lf 7315628109) (lf 132507124990184) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 138554169589866) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 1777753) (lf 1056881)) (node (lf 86321931657363) (lf 12282388631) (lf 1135028616360984732) (lf 3375425)) (node (lf 51131384569883) (lf 1679561) (lf 1630362445917274154) (lf 3482023)) (node (lf 1384585) (lf 50033618231379) (lf 133605898215603) (lf 100067235512366))) (node (node (lf 95117487743115) (lf 106114751766673) (lf 136903762043033) (lf 3383707)) (node (lf 84023517546404981246148614) (lf 12953395353) (lf 57731273482279) (lf 3195211)) (node (lf 19193315342) (lf 1646665) (lf 68726792478797) (lf 3416479)) (node (lf 129205167038635) (lf 120410953375891) (lf 13724936103172250435636) (lf 105565599039546)))) (node (node (node (node (lf 10134560903) (lf 1785946) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 14832836821) (lf 136905641238745)) (node (lf 1187857) (lf 11289920815357093109778) (lf 999920078253867210) (lf 3309861)) (node (lf 14563942553) (lf 102816283967642) (lf 66528037642343) (lf 3244381)) (node (lf 56628540203047) (lf 129206375243915) (lf 16175194287) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 131956025983066) (lf 92919001391241) (lf 92919001391241)) (lf 131403384971407) (lf 122610110881991) (lf 139104597410012)) (node (lf 5570453523) (lf 7852236853) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 120407060603027) (lf 68723839311901) (lf 136904835670185) (lf 3309929)) (node (lf 1035923583082487942) (lf 13758980237) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 136355683172466) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 5973401625) (lf 3187075)) (node (lf 954862087519248530) (lf 12953510069) (lf 193522637176920) (lf 3506497)) (node (lf 121506572230805) (lf 1630279) (lf 130307900334283) (lf 3309941)) (node (lf 32438747504683) (lf 63228026216531) (lf 1099011914909499570) (lf 138550143057966))) (node (node (lf 112711552966797) (lf 132504104607913) (lf 1117012018962432152) (lf 3178773)) (node (lf 118207768879239) (lf 864791196094234776) (lf 1612345848116068390) (lf 3211601)) (node (lf 106113677861009) (lf 729161) (lf 13429788193594314162220) (lf 3408255)) (node (lf 129204361715851) (lf 1089988771796639890) (lf 139104664576213) (lf 126456320278586))))) (node (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 1053944579064422538) (lf 6241820755) (lf 1135043461982863540)) (node (lf 1140973575) (lf 1466419) (lf 50033349713947) (lf 3490077)) (node (lf 963853893275631750) (lf 1116998272785121432) (lf 131407143526599) (lf 3342675)) (node (lf 434217) (lf 15638143177) (lf 139104127639725) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 2031736) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 9003002018649834406036) (lf 2072701)) (node (lf 792713258540826760) (lf 102816619585683) (lf 1810525) (lf 3244331)) (node (lf 1946378251) (lf 102816283967642) (lf 66528037642281) (lf 3490145)) (node (lf 96218610196615) (lf 128657491845258) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 900812294652502150) (lf 131956831289446) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071952929991475342) (lf 118211661586583) (lf 8658067577)) (node (lf 14161207443) (lf 1499191) (lf 139103053766813) (lf 3391803)) (node (lf 120409073868939) (lf 175930450911292) (lf 1925227) (lf 3178861)) (node (lf 7046832169) (lf 925773) (lf 1666395641519816786) (lf 119857237147676))) (node (node (lf 13624270987) (lf 132503030849709) (lf 5973286937) (lf 3293443)) (node (lf 5838675991) (lf 16711688375) (lf 194621209395299) (lf 3227973)) (node (lf 990879889489084556) (lf 127008023060679) (lf 1071986469458690250) (lf 3449251)) (node (lf 58827831861259) (lf 12470512451469814947858) (lf 66528306159669) (lf 119858981978166)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 5973385237) (lf 2039929)) (node (lf 9961448974183116652550) (lf 63225475784723) (lf 1558295504352788506) (lf 3440927)) (node (lf 1261056275853262868) (lf 33539064422427) (lf 1071984270166999238) (lf 3539287)) (node (lf 1482925) (lf 1663051) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360113478899417102) (lf 1540279456911474758) (lf 14020102025498824769596)) (node (lf 1204243) (lf 837769598330101906) (lf 6241869853) (lf 3440943)) (node (lf 3959644179) (lf 68723839311931) (lf 132506789404873) (lf 3309923)) (node (lf 127004935774343) (lf 761933) (lf 7584161841) (lf 119856968712216))) (node (node (node (lf 2885787659) (lf 131957099724906) (lf 2885787659) (lf 2885787659)) (lf 35737416622121) (lf 972895731106496662) (lf 8658034801)) (node (lf 7748434236364146507923) (lf 170427993604118) (lf 995415378645057692) (lf 3277117)) (node (lf 981886983818403978) (lf 12953452704) (lf 58830516477995) (lf 3285391)) (node (lf 1450153) (lf 925713) (lf 134706483716307) (lf 133051376877596))) (node (node (lf 7453250302387237781643) (lf 106114751783057) (lf 119311441764505) (lf 3482023)) (node (lf 3691175943) (lf 12953493657) (lf 16242262243) (lf 3211591)) (node (lf 157231907782670) (lf 117661167575174) (lf 1071985919098699946) (lf 3219847)) (node (lf 96218878664843) (lf 118211795902611) (lf 68727597867061) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 14832804051) (lf 1693423836756607064)) (node (lf 95667176464522) (lf 63225878437907) (lf 121510733439131) (lf 3178789)) (node (lf 10805780629) (lf 1414163272302936090) (lf 1071984270166769830) (lf 3473755)) (node (lf 56628003282983) (lf 1486246156249423882) (lf 1135039063399170220) (lf 126453501706256))) (node (node (node (lf 110510650499207) (lf 138552827412566) (lf 110510650499207) (lf 110510650499207)) (lf 97318524477583) (lf 122610110882003) (lf 16980541676)) (node (lf 5570224147) (lf 4094074931) (lf 8389369933) (lf 3277107)) (node (lf 6107389979) (lf 68723570860061) (lf 136905372803273) (lf 3506535)) (node (lf 127005875298439) (lf 7315496973) (lf 1085498367919587504) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 5973401685) (lf 8657969217)) (node (lf 99516339658901) (lf 12282290327) (lf 14967070935) (lf 3408193)) (node (lf 10478164998020038606868) (lf 1745097) (lf 1630361895557480490) (lf 3391859)) (node (lf 1908905) (lf 63227757764691) (lf 134156727894226) (lf 105564793733166))) (node (node (lf 95118293049483) (lf 132504104607917) (lf 136903762026649) (lf 3244301)) (node (lf 100615582834835) (lf 16711688361) (lf 56631493189671) (lf 3244363)) (node (lf 88521223381137) (lf 598087) (lf 68727060930637) (lf 3539325)) (node (lf 129204227498123) (lf 133605092909203) (lf 139104933028083) (lf 1523770)))) (node (node (node (node (lf 11208302727) (lf 1884262) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 16443449557) (lf 16712114409)) (node (lf 3288473615) (lf 102816619602099) (lf 999920078253867162) (lf 3326245)) (node (lf 14563877001) (lf 12550815914) (lf 62129454243881) (lf 3318163)) (node (lf 56628003266567) (lf 129207314768011) (lf 16040943847) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 133055537627226) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 122610110881943) (lf 139104597410012)) (node (lf 10403094675) (lf 1482931) (lf 139103053766869) (lf 3424567)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 1117024664621465768) (lf 3342697)) (node (lf 1035927981128999046) (lf 15906611405) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 62126769446953) (lf 66526426882073) (lf 3195139)) (node (lf 1237015) (lf 12282405017) (lf 1859683) (lf 3522881)) (node (lf 121506572230797) (lf 56630687899719) (lf 130307900334251) (lf 3342709)) (node (lf 58827026571307) (lf 50033618214931) (lf 133605831098546) (lf 102266795671606))) (node (node (lf 918828891648401546) (lf 132503030800529) (lf 1117012018828214424) (lf 3162391)) (node (lf 118209782161559) (lf 1116998272919437480) (lf 1612345298024710182) (lf 3342673)) (node (lf 88521156264080) (lf 860233) (lf 139104396091627) (lf 3441023)) (node (lf 129205167022219) (lf 1089990970819895442) (lf 139104664576181) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5a431c3f30895 0x1e3a432c25704c2 0x1e26432878904aa 0x1a2a432c089045d) (w 0x21a636a88678ef6 0x1d9c357486b82e2 0x21b610c83c48d5f 0x1474437c4690f61)) (q (w 0x21ce3bd86d490e3 0x21d642c84690f69 0x201443bc13702e1 0x19cc36f48799082) (w 0x212a43dc34b0dbf 0x19c436e486f90de 0xc8243ec6930696 0x1d9c3b2487f8246))) (q (q (w 0x1854441c6d91103 0x13a428748858696 0x2226239835a910f 0x1c92445c77b0d55) (w 0x184a392c7650ece 0x4dc3fe47658a3a 0x219c390488d9072 0x19d43bc8640911f)) (q (w 0x224e3bd87629123 0x1c8444ac77b0ef1 0x1dec36248978c82 0x22661e787968d8b) (w 0x1c7c34e489b908e 0x22761a981890dd2 0x13fc39ac66f0e69 0x225644a8762913f)))) (q (q (q (w 0x228e3b288a18c82 0x1aaa452c7630c29 0x224c35e46ab90e6 0x229e0e685449127) (w 0x185a454c3c506b5 0x19cc34a48ab8e4a 0x22b60fd82468d2b 0xc8a457c19d0459)) (q (w 0x8bc09188b183b6 0x22d61e7879e9167 0xd2a45bc2a9063d 0x12bc3e648b984aa) (w 0x1e0c32048bb907a 0x22fe3498671117b 0x230635887550d21 0x1142461c32d0f99))) (q (q (w 0x4dc0b948c581fa 0x23260f1822e918f 0x1ad2465c2ad0011 0xcbc1a246b58eda) (w 0x2336162860c868b 0x15aa467c2670b6d 0x1142468c24300ce 0x5ca469c6450a1a)) (q (w 0x21fc0b948d59182 0x1ac4337869110ff 0x2366072817491af 0x18da46dc2bf055d) (w 0x1b1436a48dd8436 0xcbc1a3831311bf 0x15fc2da48e18c96 0x23960d9851091c7))))) (q (q (q (q (w 0x159a473c5f70bb5 0xbbc0c848e98afe 0x23b629b862491d7 0x1c9a33ac6750ee1) (w 0x23be36e87278e52 0x1a2a336c66d0d7d 0x1dd436b46758cea 0x504004468b8ee6)) (q (w 0x1dec38948f1827a 0x1b2247ac72111e7 0x1dd436348f78ce2 0x1c6247cc68d0d8f) (w 0x23c43fd48f791ee 0x23f609f800891f7 0x23ee47d88ff8276 0xd3a3bfc77f0c81))) (q (q (w 0x23aa480c63b043e 0x11bc444490385ea 0x24160d982409113 0x532483c66f0d61) (w 0x1af20a6c14f000e 0x224c167414f8ef6 0x24260a786d48d7b 0x1b02485c2870629)) (q (w 0x1a4c167890d8ce2 0x1c2e3b3870a921f 0x244e21989118d1e 0x1a3a384c77b0e11) (w 0x1d543c049158cda 0x8c448bc6410d62 0x1ace33986b29233 0xd3a48dc1ef0485)))) (q (q (q (w 0x6cc16d491d84c6 0x2486261835a923f 0x248e3f2845b0fe1 0x1a4a492c7750ee5) (w 0x9a40c846718ce2 0x249e13181908d27 0x1a6c14e86650d6d 0x24a637183528ccb)) (q (w 0x1a7a495c2f50321 0x91a335c1890cd6 0x9a4493469f80c6 0xc84034831e924f) (w 0x24be4778348925b 0x1132498c1f90011 0x7ec120493387ea 0x24de0fd856a926b))) (q (q (w 0x15a249cc5f70bb1 0x1dd438a493b89d2 0x19343238816927b 0x25062fb8624927f) (w 0x250e32c8651102d 0xd3a357c6af0d7d 0x1a440ba46bf84ee 0x5d2358c6b10cde)) (q (w 0xcb43e949139226 0x21cc3bc4945865e 0x13f23bcc6410692 0x21f40ba49478a3a) (w 0x7e434f832290fb 0xb0406e469f8c86 0x11bc1f7844c9293 0x1ff409487c887df)))))) (q (q (q (q (q (w 0x1e0e39487829297 0x21624a6c8bf02e9 0xc7a4a7c6550ca2 0xe1c2dd4951853e) (w 0x2556337875292a7 0xc5a3a0c77b0e81 0xc023bdc33703c6 0xc0a180c305031a)) (q (w 0xd2a182c18b031e 0x1d9c3ac495784a6 0x25660eb85ba8eb3 0x1e524adc1cf0505) (w 0x1a2c1a3495d879e 0x67441c495f8c5e 0x1d8c30c49618fce 0x259615f832092c7))) (q (q (w 0x259e1a388df0629 0x8ca4b4c1cf0321 0x1db432d46af8d5e 0x624000869712d7) (w 0x25be0ef81e512db 0x185a4b8c5e50c2d 0x1dd43ab497388d2 0x25d60f182328eaf)) (q (w 0x196e32e865b0001 0x186232ec5e30b95 0x812449c2cf1126 0x237c18b4977842e) (w 0x19ce33986ca92f3 0x13fa365c5e30c5d 0xcbc404497b833a 0x25fe362877092fb)))) (q (q (q (w 0x2606034806b0add 0x260e03280670add 0x18624c2c3cf0f21 0xf3c41149878e4a) (w 0x258e28e89629313 0x1b6a4c5c57f0ad1 0x178431a466f8cde 0x263e0ed8246931b)) (q (w 0x108426749918326 0x19be33787529327 0x178431c47538696 0x265e2bf8634932b) (w 0x127425fc4bf1241 0x26164c288229243 0x26660a283f50949 0xb324cdc41f0c11))) (q (q (w 0x15c44c6499d9212 0x125c191498d8b8e 0x26862538994933f 0xc523a2c7550e89) (w 0x1dd43a147558526 0x268e27085568e87 0xc4a4d2c5710c75 0x9242dd49a78ce6)) (q (w 0x26ae210863a9353 0x1b8c380c76d0e01 0x1bce3b686f2935b 0x26be1a983950dc6) (w 0x1e6a4d8c5e31051 0x9543cdc7db04a6 0x1e243cd47db844a 0x26ce2b986308f37))))) (q (q (q (q (w 0x1cca4dac3f30949 0xcdc3e047338ece 0x1af635e8614936f 0x26e6014802d08a5) (w 0x150a4ddc41d06b5 0x26f62da85b903a6 0x26fe20f838906b5 0xc1a4e0c28705b5)) (q (w 0xb1430549c38316 0x138440849c58c4a 0xafc17e49c7901e 0x18940eb85409393) (w 0x272e0e581bc8a83 0x25ac37149cd85b6 0x13aa371c3530002 0x25b24b5c5a30b42))) (q (q (w 0xc0a4e7c2890522 0x17624e8c34f039e 0xaa416d49d389be 0x275e154832693ab) (w 0xd6a4ecc41f0c69 0x196440c40418082 0x24bc26e49db8c96 0x13441ac84d2925f)) (q (w 0x134e1f9844c89a3 0x175a462c8891189 0x11c431249dd8842 0x75c312453d8a7a) (w 0x114c1c0844c93bf 0x1f54044878a93c3 0x199633281888fab 0x24ea4f1c3c1014d)))) (q (q (q (w 0x40c004493b8b3e 0x223c26e49e58202 0x129c4f4c17113cf 0x127a4f5c49d0246) (w 0x5c24f6c4a50772 0xaa42ef49ef81ce 0x27ce3ba868c93e3 0x225632088950c2d)) (q (w 0x225c26e49f58bc6 0x27e649e877c93ef 0x192c25686410912 0x23e647c831693f7) (w 0x127c24e806b0749 0xb3448a817493fb 0x193419e834693ff 0xb0c2e986089403))) (q (q (w 0x28161df85949407 0x281e2ab83110b99 0x282628d85e10c25 0x1542505c27d0b6d) (w 0xe140234a0d8ae6 0x14b42dd40218042 0x1c564f98714870b 0xf561ef83d50dc5)) (q (w 0x16ec2da821f1409 0x16dc2c7835a87bf 0xb0c18f49f392a6 0x283e0948170940b) (w 0x2b4054801b008d 0x284e256848c9423 0x23d624588f509b9 0xe5c33486d30df5))))))) (q (q (q (q (q (q (w 0xaa42ec4a158002 0x2436486870c942f 0x286616282bf0bb5 0xb3250dc8bf02e1) (w 0x24440ba4a1d922a 0x27da50fc4311223 0x7fc4eb4a21895e 0x288e25389f693af)) (q (w 0x1dd43bec77d0c81 0x1e0c38647738ee6 0x21da3c1c4330c82 0x12ec4fb4a25917e) (w 0x28a610d8200944f 0x18aa515c371089d 0x12b44fb4a2d8ee6 0x1bae3758352945f))) (q (q (w 0x18c2518c1d50155 0x1ca43864a338d16 0x28d60ff88ca8e1b 0xc6451bc6730f09) (w 0x1b7c5004a398c82 0x1b843614a3b8e56 0x190416687850d87 0x112c015844c947b)) (q (w 0x28fe13e89588057 0x290601583710895 0x5c23c0c7810c81 0x228430c4a4381e6) (w 0x291628e84f89143 0x1442523c59f0c89 0x292e29a8a498396 0x29362fd82a10bb1)))) (q (q (q (w 0xb32373c6e706a5 0xb41b74a4f81e6 0x1462528c50f0a22 0x1892453c50f114e) (w 0xe742b64a538a5a 0x29562fb8634873b 0x113a52bc1370631 0xd40524a5986ba)) (q (w 0x297609b848c94b7 0x1272374c6e906a5 0xb0c3064a5f8732 0x14aa530c5d70bbe) (w 0x71627c84ff038a 0x642531c5990c89 0x26b41a94a658a72 0x1c663948718935b))) (q (q (w 0x1292533c41d0939 0x28dc3204a69828e 0x1c4e4398712946f 0x109a439c5991379) (w 0x28ec26e40d981b2 0x159c03683a2884f 0x28dc18a4a3b8ad2 0x19044fc848a946f)) (q (w 0x29ae29685b493f3 0x26d24a4c0c11291 0xd0c3cd49b589ae 0x1d9632787648f37) (w 0x25ca1f7c0f907dd 0x196449749738ca2 0x199e3338000925f 0x2334c6690001))))) (q (q (q (q (w 0x1984000465f8cbe 0x633180008cc3 0x622331c6970311 0x1a6c0c446978d32) (w 0x62634e81888d33 0x19021a9c6e506a5 0x1dd434246418f0a 0x1a063b386808d0b)) (q (w 0x1a22343c7290d0d 0x1db439646898dc2 0x1a763b686ec8d37 0x19fa33cc76d0cf1) (w 0x1db4352467f8eda 0x1b863b786f48d4b 0xd4a32fc76f0cbd 0x1d8433043538ede))) (q (q (w 0x1a5e3b086968cc3 0x1be2372c7610dcd 0x1d3c00046e78e9e 0x1a663a786988003) (w 0x199a376c71f0e09 0x1c7c37446678e3e 0x1aee36986ba8dd3 0x280a334c6d30cd1)) (q (w 0x19341a246d38832 0x1bd63258a2e868b 0x334004836b07f5 0x1c1616a88da8df3) (w 0xd1a38fc8911149 0x24f43be4729865a 0x1d3e1df85b88e5b 0x1d861fd80cd0bb1)))) (q (q (q (w 0x1d9e29085231139 0x27323b6c0690405 0xc823b7c005018e 0x224436a47758196) (w 0x229633386b88f0b 0xc52501c27d0321 0x280a517c32d0252 0x220430c4a6d84ee)) (q (w 0x162c4de4a6f8d1e 0x277620b89dc94e3 0x29ce2ec84190bbd 0x191253ac59b0c89) (w 0x1e0253bc44b0a0e 0x3b43344a798e8a 0x19aa53dc17501e2 0x28cc1a44a7d8676))) (q (q (w 0x29fe30685da9467 0xd2a398c6690e61 0x220c30c4a818f0a 0xf4c2ed48838696) (w 0x27540d683069507 0x274e14389d2950b 0x28ca543c52d07bd 0x16d42dd85710492)) (q (w 0xeec31d4a338a5a 0x48c1e9849e9513 0x1c3407389ef0862 0xc82545c8bd0ce2) (w 0xfdc2294a8d8552 0x2a461b58452951f 0x18aa549c7730c5d 0x1e1450046758cea)))))) (q (q (q (q (q (w 0x2a5e17b8190952b 0x1e141a34a9985e2 0x171c2a4862a8f0b 0x16e254dc9250912) (w 0x170c3174a9d8b06 0x2a860128008953f 0x287a551c5e10b8d 0x1d2a552c45f01ce)) (q (w 0x2272553c57b0dd2 0x1722554c5790aee 0x180431c4aab850e 0x2abe0918a42955b) (w 0x122a558c3d30899 0x1dba559c12b0962 0xa1c190476f819a 0x114a55bc123156b))) (q (q (w 0xee42b34ab9804e 0x26b64d683e69577 0xd6a55ec6690de1 0x36255fc4c90996) (w 0x19a206cc5fd07da 0x19ac3a64ac18176 0x276620e89d89587 0xffa562c5730c55)) (q (w 0x2b1e228844b018e 0x18ac31782130af5 0x15ee3a4857a8427 0xd9c2cd852f0a1d) (w 0x2b2e140834e9593 0x16d2566c3670a1d 0x167c4434acf8706 0x2b4614085ba910f)))) (q (q (q (w 0x175a569c4e90acd 0x176256ac5fd07da 0x2dc1f44ad78bfe 0xe921f4c42f0866) (w 0x5ec1a74ad98776 0x1b9438e84bc95b7 0x16041cc8566897b 0x238e2cc88e28e3b)) (q (w 0x112a548c1031521 0x23bc26e4add86ce 0x1912570c34715bf 0x1d2c1094ae389ae) (w 0x178c56242138dd2 0x14641c185108e97 0x2b960a18320958b 0x28ea573c4bb09b9))) (q (q (w 0x2b4e2748ad30772 0x112a574c36b08a1 0xe1c4714aeb959e 0x16642bf8aeb15db) (w 0x2bbe2e7863695d7 0x7fc578c13f0645 0x33e06a80ce95e7 0xff2577caef1475)) (q (w 0x1de257ac4a10196 0x3343ba4af7865e 0xc8410b876c8eeb 0x2bee0fa832295f3) (w 0x2b1e1ab8367158d 0x172a57ec0df1561 0x18ea57fc28707a6 0xe942504b018b16))))) (q (q (q (q (w 0xff400380cb1607 0x178444a4b0593fa 0x2c264ca8894960f 0x2c2e26284c106b5) (w 0x18d2586c02d0371 0x2c342874b0f8b16 0xafc1594b0d8a22 0x166c5434b1185b6)) (q (w 0x2c4e29b835a950f 0x2c56238846d06b5 0x2ba2566c5331599 0xe045284b178206) (w 0x11dc1ad4a518a1e 0x10844e2447788f2 0x271258cc52d14a6 0x12724e2c3570a6e))) (q (q (w 0x16141ad4af595ea 0x2c7619783469637 0xa40e582d70371 0xd9c58fc4510a2a) (w 0x2c8e2c3863a9643 0x18ea592c6030c71 0x3241584b278b0a 0x2cae18f8b298646)) (q (w 0x2cb633186a503d1 0x2cbe3bf87590b8d 0x73c2dd4b3189c2 0x2cd615382da9667) (w 0xc8259bc3d3089d 0x48c50d4b39853e 0x14e40e785b69677 0x176259ec57f0b32)))) (q (q (q (w 0x7d418f4b3f8c42 0x2c325a1c2a91683 0xfe42ef4b459496 0x2d2625f8a54968f) (w 0x28ca5a5c2790b79 0x3940b84b4d865e 0xefc1dd849c969f 0x2d4e2618a5496a3)) (q (w 0xfcc26b8b511629 0x17ec15285da96ab 0x2c545aa8b5296af 0x2d5619c834696a7) (w 0x18da5acc0790145 0x163431b4b5b8bee 0xd6c2c58a5496bb 0x175a5afc3f1097e))) (q (q (w 0x5b424547618ec2 0x2d8e001810496c3 0x5ca5b2c5a50c89 0x18042a04b678246) (w 0x1bcc1cb4b6986ae 0x161c31b43979252 0x2d161768b448de7 0x29ea556caad06b5)) (q (w 0xd9253dc173024e 0x2dae218842f002e 0x84a5b6cb2706b5 0x18f2109c62b0762) (w 0x1c9426e4b6f8da6 0x1bbe1a986ee8e4b 0x19aa5b8c357099d 0x13ea5b9c25b04be)))))))) (q (q (q (q (q (q (q (w 0x5d20ccc5230332 0xd7427c4b7581e6 0x1ba43ae85f096ef 0x2dee15e840d16f3) (w 0x2df61fb81010899 0xfb45bfc5f90bad 0x18c45bd862a9703 0x2bb44ec835a96f7)) (q (w 0x21ec3954b838afe 0x282e2988a0a970b 0x2d1235bc6b70531 0x17325a2c6430a5a) (w 0xe542a84b87850e 0x2e2e06f8a1a9713 0x229a5c6c41507fd 0x184a5c7c50f070e))) (q (q (w 0x16340c84b918ec6 0x2e560e481b89727 0xd2a5cbc3590b25 0x220436a86190b5e) (w 0x10c22d7c77f1122 0xf742174b9987ba 0x2e7646583209737 0x287e07383dd143d)) (q (w 0xc5a4b1c89112c5 0x1aec37548f791ee 0x3944ff46bb8532 0x2e863198624973f) (w 0xc5a5d1c5ff0c71 0x1b0c1674ba58ce6 0xd6c1df85b4974f 0x16d430e86349753)))) (q (q (q (w 0xa40824bab8b16 0x2ebe10f8636975b 0x122a5d8c3c70dd5 0x31c004412d825a) (w 0x7e41914bb38052 0x109e25d8426976b 0x18c25dbc2610fd9 0x19f40684bb9866e)) (q (w 0x149c55440d18cb6 0x11a457045258a4a 0x4bc09986689553 0x92c127866295c3) (w 0x4c409a86669777 0x2efe1d8857c977b 0x6225e0c329068d 0xc8a5e1c24b049e))) (q (q (w 0x8dc5ca4bc58286 0x10542eb4237804a 0x24c1224b95883e 0x2f260fd8322978f) (w 0x90a5e5c4e91729 0x10541fd4bcd84ce 0x9144bb8246979f 0x244e073891292ef)) (q (w 0xc7a5e8c1a90a21 0xeec1d14bd3854a 0x11f25eac56f0ad2 0xd3a23dc47b06ae) (w 0xab4190447d84ea 0x2f6632c88bc97af 0x220e12a851d1105 0x2fe0b380bf02d5))))) (q (q (q (q (w 0x2b40ec838b1421 0x2f7610f863a97b7 0x17625efc1cd037d 0x9025f0c2a50bf6) (w 0x32418f4be38352 0xefc4de4be58646 0x2fa6095817297cf 0x47e08f81d50091)) (q (w 0xcdc3bd897f1365 0x25fe25f849e8ef7 0xac25f5c5710aa5 0x2ecc2284bed8586) (w 0x99c2dc4bb38896 0x2fc6359822e97df 0x2fce1ad841d093d 0x11424bcc9790691))) (q (q (w 0xb0c1574bf5971a 0xdc25fbc5df0bae 0x114c2268bf98702 0x177a5fec3f517f7) (w 0xb0c2ef4bff87e6 0x25b2600c3f30bae 0xabc2ef4c03841a 0x2fca602c3f31802)) (q (w 0x86c2db4bf393da 0x14640e681b8980f 0x28a42b34c098a1e 0xd9c1ad4a298ade) (w 0x30364e58b109817 0x303e0cf819712d9 0x18e431b83bf099d 0x304e27085c69823)))) (q (q (q (w 0x172a377c6ef06c5 0x1acc1164c158eae 0x306614982ca982f 0x8b260dc2c30c6d) (w 0xe0c22846ab8d56 0x19dc0384c1d870e 0x88403740718cc2 0x9c5fc406f8436)) (q (w 0x146233bc453089a 0x18525fcc025004e 0xd9c5f94c1f8bc6 0x11325f9c453089a) (w 0x105c2504c2188fe 0x1552611ca6907fa 0x14b428849a5934a 0xa241998312984b))) (q (q (w 0x30a62c8863a984f 0x20fa4e0c1931381 0x13842e44c2b89c2 0x30be2fb8a16985b) (w 0x18da618c5370b69 0x267c31c4c338b0a 0x30d62488638933f 0x18dc4cf855b0c8a)) (q (w 0x30cc58a876111b6 0x17dc2ec85d7019a 0x1bcc0c84761972a 0x1d844ef82bf133f) (w 0x15ba3b0c5f70bb2 0x8ca619c5690776 0x2243c846b18d62 0x30e6072894c986f)))))) (q (q (q (q (q (w 0x246248bc9170465 0x1bd44064919833a 0x30f607984309877 0x1f0a61fc6571171) (w 0x1f32620c7f70252 0x15a2621c8010252 0x27fa622c5990b06 0x195c42d4c4781e6)) (q (w 0x30dc4ff87e29893 0x313612a88089897 0x1a540b94c4f8b62 0x20c0538c3698a3) (w 0x269e4d3864098a7 0x31560f486670d51 0x90c12080631541 0x315e1918be51543))) (q (q (w 0x105c1ff4c5983da 0x10843044c5b892e 0x317e31d8c5d8c6e 0x2a82630c1ed0321) (w 0xb6a631c59d04ce 0x2fba632c1b101f6 0x29cc4664c678b3a 0x16741204c698bb2)) (q (w 0x31b62ce85ba98d7 0x185a637c21b0b71 0xb4c17f47258e4a 0xdba638c1cb057e) (w 0x13a428c436f958a 0x31d6274851098e7 0x31de0e781cb0481 0x31762c38c5d1645)))) (q (q (q (w 0x182263cc41707f5 0x16742c949ab9356 0x18e431b8203077e 0x16741014c7b91ba) (w 0x108431d821b0b26 0x25da63ecc7b06b2 0x319a63fc24703e2 0x161c2b44c818b1a)) (q (w 0xc8a641c5a103e2 0xafc18f4c8583da 0x181e4d58606990f 0x26ae25684af0fa5) (w 0x322640083cf0f19 0x1e8a645c96b0bb1 0x1eba646c7d108d2 0x150a647c84108d2))) (q (q (w 0x168c5fd4c91983a 0x32562bf85b69927 0xe9264bc3f717f5 0xb6a64cc4a513da) (w 0xe2408f4c9b8362 0x32762d08bd4823f 0x16f264fc59f0a2d 0xffc6104ca18c3e)) (q (w 0x210a610c35506b2 0x26ae4d587c70976 0x2132651c9b11049 0x32962f185e70ece) (w 0x1e72653c5e310a1 0x18e2654c7a10bc6 0x166c2754cab883a 0x13843f44cad8b32))))) (q (q (q (q (w 0x32c61e78786995f 0x7ec659c3bf0b25 0x321c65ac6390c6e 0x72c1224cb7858a) (w 0x32760fd8c9c9973 0x15ba456c5a11159 0x17845414cbb83f6 0x32f60fd8c769507)) (q (w 0x32fe5eb80cb0bb5 0x32ce31b8cb30c71 0xac0824cc1858a 0x69c5e34cc3889a) (w 0x331e0488008998b 0x24c11f4cc98126 0x8c01482449997 0x333e2d08bcc999b))) (q (q (w 0x902668c1f11889 0x334e321821b043e 0x335612280650409 0x73c0e5818b18ee) (w 0x336628e85b099af 0x15fc31d4cdb84aa 0x14b42cd85b699bb 0x3386035814899bf)) (q (w 0x16e42de859b0a85 0x3396301863699c7 0x16ea673c65913ed 0x9b42dd4ce98a72) (w 0x33b632185ba99d7 0xc840348cbf0295 0x50c24f4cbf863e 0x75c1c3854499df)))) (q (q (q (w 0x14418b4cf18c46 0x78c44586c5045e 0x33d60f1855299e7 0x221e1c38381110d) (w 0x21825f9c4d717e5 0x18fa67bc64b0ca2 0x19645404cf9957e 0x138444f878099f7)) (q (w 0x116c22e87b8913f 0x33fe23487ac99fb 0xb0c2e980cd0565 0x33f467f88349a03) (w 0x33fe22e881a99fb 0xe0c5204d038f56 0x1941204d058896 0x34262d086449a0f))) (q (q (w 0x912468c1fd11a1 0x7341224d079a0e 0x168c3224d0b83a6 0x343e13b81909a1b) (w 0x344613a827b0321 0x344e375808b0cd1 0x316a302c60506b5 0x135c4314c5b8196)) (q (w 0x1c762cc871c90c7 0x29aa49bc5a1126d 0x166c5054a6b8b36 0x1b2e32386ca9417) (w 0x2f8a4d9c6491365 0x7c46674be38b46 0x32562cc8c94999f 0x36264dc1031935))))))) (q (q (q (q (q (q (w 0x191c5aa40d988de 0x324e3218c929a2b 0x336a68bc18f18b9 0x16844684cdb8c9e) (w 0x346632c834691a3 0x32da3bdc6490ef5 0x193c4514cb7831e 0x27d632389f49147)) (q (w 0x2aa24afc64d12bd 0x19345aa4aa98ca2 0x313e32a8c4e96ab 0x329268dc59d0c89) (w 0x191c38f4ca58bca 0x28ce2cd8a329a3b 0x25e04b80030131 0x26608480050215))) (q (q (w 0x1d2a06cc4c901b1 0x167c56941098c9e 0x1d2e3268af68217 0x2d32441c6571105) (w 0x19645194ad38cb2 0x2bde19687789467 0x23a5a6c21b0b25 0x176233dc6610cf6)) (q (w 0x2ae268fca730c1a 0x6c45884ab98046 0xc00281489a43 0x348e19e895e8293) (w 0x13ea692c4a7093d 0x1c9c26e4d2789c2 0x8123b4c7690976 0x34a61208d070436)))) (q (q (q (w 0xb8c695c2dd0321 0x16561aa85949a5b 0x1142637cc6f0485 0x34a42dc4d2f86e2) (w 0x34ce2ce85b89a63 0x2a822a1c5950a85 0x2b142a2459580d2 0x14744304d358a22)) (q (w 0x1b41004d37909a 0xf5269cc5690ace 0x6c400443d586be 0x15a461985969a77) (w 0x212428e885c9a7b 0x350616e89269a7f 0x20da1b7c36f0a31 0xc0a6a1c8330bc6))) (q (q (w 0x16342dc4d4592b2 0x352620c844c9a8f 0x11a6a5c0c30295 0x4ec1904d4d8716) (w 0x354603183229a9f 0x319a6a9c2d3063d 0x30c1904d558436 0x35663b683209aaf)) (q (w 0x16e24a8c18f12a2 0xaa46344d5b8b32 0x357e2c6863a9abb 0x2d726b0c53b0b75) (w 0xc7a6b1c58d0c0e 0x354c11f4d658436 0x359e14f81909aa7 0x215a20cc4190c15))))) (q (q (q (q (w 0x2102305c85b0bc6 0x1b3a258c7d10962 0x1ac0a546998d32 0x1852367cbe50646) (w 0x168462b4d698a3a 0x32c2ef4d6b83f6 0x35be1f985d69adb 0x19a26b8c3f30055)) (q (w 0x19a2092c127024a 0x50c250412781c6 0x35d61cf8a689ae7 0x1baa18ec29f0639) (w 0x63c6604d7796e6 0x1b4c62d86389983 0x114c1c089ba98b7 0x125c1fd49bb889a))) (q (q (w 0x317c5cb86089af3 0x4fc18e4b979966 0x22b42d08982863b 0x2e5c10f8c5e9af7) (w 0x34f410f85689afb 0x150e2a185ba9aff 0x1b2a692c3d31a49 0x18ba365c6470ee6)) (q (w 0x1dc4541c48b1506 0x360645e88910e32 0x9f46c1c5310b75 0x361e0a28aa09b0b) (w 0x224a6c4c45b13ed 0xb32074c45f01d2 0x31dc0c848938526 0xbac0c84d8b990e)))) (q (q (q (w 0x80a6c7c2e11b1b 0x364610d85a30ab6 0x26d6034806d1369 0x6426c9c1ed17c9) (w 0x135c40e4d9585c6 0x207c0ce87e29b2f 0x366e09487c69b33 0x366a6cec173118e)) (q (w 0xbc45c94d9b826e 0x166c5864b9385ee 0x262e2cc898a9b3f 0x1eb26cfc52d1b3d) (w 0x18da3d6c0f301ca 0x2e4c54c82771942 0x194423489f69727 0x1fa6d0c7b71943))) (q (q (w 0x368e0b5816500ba 0x1f926d2c12b0f7d 0x1eb63d687a501ce 0x1f960ce80e50f61) (w 0x230611788c1118d 0x15526d3c19d1831 0x23026d4c571071e 0x305c32048c18112)) (q (w 0x1fc40ce884a982f 0x23060f188c09b57 0x127a6d6c59b0a21 0x135c1f989ed1376) (w 0xe0c1c388629b5f 0x36c63248780870f 0x300a6d9c0f3059d 0x300e118822d00a6)))))) (q (q (q (q (q (w 0x1d4e12a875319b5 0x274a6dac1c9048d 0x185416584fb0bc2 0x274e440866d0e66) (w 0xd226dbc2a515ad 0xf0c2cb4db984aa 0x3e407e80089b77 0x36fe38a8ab29b7b)) (q (w 0x5940b0807b0999 0x370e04586669b83 0x21f6129808910f9 0x1e263ed87891025) (w 0x23243f5819d1089 0x73c14247db8462 0x371e2b98cf49b8b 0x2a405281d10509))) (q (q (w 0x3726137834e850b 0x372e18f82d30481 0x6426e6c1f3116d 0x37461798dcf85f6) (w 0x11326e9c2a90bb5 0x63c4e14dd5818a 0x375e0d98cd29387 0x59a6ecc1931a69)) (q (w 0x2240b94ddb894e 0x1ba26efc1371bbb 0x1ba26f0c1890792 0xce453e4de38966) (w 0x37961e386e894fb 0x379e23084650dd1 0x341c12280931195 0x37ae5b9875e9bd3)))) (q (q (q (w 0x1baa6f6c4b70ecd 0x15ba6f7c4b70966 0x12dc6f14df1873e 0x37ce00a81a29bc7) (w 0x26ba6fac39f0011 0x26be25684b70966 0x26ba6fbc1f9063d 0x1b5c49289b30796)) (q (w 0x4ec00449af8692 0x37ee1f8835a9bf3 0x2ec26fec1fd0485 0x1d142a94dff96e6) (w 0x380e5fc836e9c03 0x196a702c19d0a51 0x1a5c2bd4e078266 0x15cc7008db08af7))) (q (q (w 0x2e965d286408d2f 0x9b46d8c2670321 0x382e1d586ea9c13 0x29aa706c58317dd) (w 0x2b3c4de4e0f8ae2 0x177c53983fa937b 0x384e0e481be9c23 0x2a0e492893d1505)) (q (w 0x91270ac179069d 0xdf41cb4e178106 0x38541778926872f 0x3866077865a9c2b) (w 0x3c70dc37d0dc5 0xecc02684130162 0x5cc0b884dd0c5e 0x1c9c3b8815902ae))))) (q (q (q (q (w 0x1b2436286870ce2 0xcdc09484bb062a 0x9bc56d44138c96 0x2b6e4d6848a84df) (w 0x64270ec5311929 0x35862c5835b1ac2 0x2f7a57bc65915ed 0x33f444a4bdf804a)) (q (w 0x3886257812c9c3f 0x18e22fac4090be9 0xa4c51b4e238bee 0x389e16286389c4b) (w 0x75c2ce8c9519ad 0x38a63278d68992b 0x13ec27f837b0a55 0x38b62c08a6a9c57))) (q (q (w 0xd6a717c57119e9 0x38c62dc8953077e 0x28e2719c1950595 0xb4271ac12f0522) (w 0x25b271bc23302da 0xcd471b819b032a 0x38d451c83130266 0x19cc36186b3184e)) (q (w 0x4bc7034c278c82 0x38660758e189c0f 0x64254ec2771539 0x12b43174e3585e2) (w 0x269e0f189a69c73 0x356a71dc0df059d 0x19643c24e3d8afe 0x17242fa85cc9c7f)))) (q (q (q (w 0x138c2f385c88beb 0x18e2720c72f0312 0x2346e14e43897e 0x391606682ae9b87) (w 0x391e2728dc30e5d 0x38c2724cdc30311 0x4dc5414e31883a 0x13a41b74a83895a)) (q (w 0x39366f18bc29c97 0x242e09b890b1505 0x2a0e10b821f0ad5 0x15cc67989af0aa9) (w 0xd2436a874103c6 0x26be32c832f04aa 0x16e42dd858f1625 0x33ce0f183129627))) (q (q (w 0x393e13f82790321 0x32525f7c58d17dd 0xb1431b4c9584da 0x394e27085cc9ca3) (w 0x2efe1858bbf0aa5 0x39560c786031965 0x2b5a72bc1d311c5 0x10342f94e598542)) (q (w 0x15f2206c6150c32 0x92471e45f39586 0x396e39f8e2a9587 0x2f0a72ec1d70b6d) (w 0x194c6b44e5f9b86 0x13c10a80709cc3 0x18c407080e3076e 0x24945078159062e))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c34a86890ce6 0x13e09483370e56 0x209a038cc3b1031 0x229414e421588b6) (w 0x1b0c6d987e0853b 0x27c1a543b78e56 0x53c33886d516ea 0x20343f38db30d82)) (q (w 0x290c2418c3c8d13 0x36cc36086710e1a 0x229634484ad0fe6 0x30ee43084ad1081) (w 0x9140c98ab50595 0x398e26e872b0d86 0x1d8c1a386290c2d 0xb2c0a786d51ccb))) (q (q (w 0x9140c98321050e 0x1f8c73188291012 0x10a426c4e63904e 0x2dd428d8a6e9ccf) (w 0x276c4c487e30b76 0x12b44f34a6f8106 0x39a60a184d893cf 0x2dd2537ca6f104d)) (q (w 0x2022735c6d510ce 0x39b661b8e6b12ae 0x30f2737c9db0fc6 0x2140438a431582) (w 0x104425b83cd0dd6 0x2204393861709ba 0x1b7473588670e12 0x20241a586d50db2)))) (q (q (q (w 0x209c41482490fc6 0x39ae49883229583 0xc8a578c1f915e1 0x1372141c283042e) (w 0x39c630b83470c52 0x219c44086d50e42 0x1d8c7384e738d1e 0x1b040a787270daa)) (q (w 0x290c55b82cc9ce3 0x1e2c7398e7101e6 0x116c3c787a113b6 0x39c637a87948f1f) (w 0xf742ed8a430fdd 0x1a2445288f507a6 0x24546d946899ce6 0xb1434487f11486))) (q (q (w 0xc6c0c981cb05fe 0x90c12281230286 0x39bc3ec8a6f1cc6 0x290a344c9db1582) (w 0x36cc09186c10ce2 0x25944338aae8fdf 0x73c1a582ff0daa 0x85434448f58492)) (q (w 0x398c0c987ee8d13 0x39bc3ee8a6f048a 0x21843f9845b11ea 0x1372344c9db0d12) (w 0x64c0a183b7114a 0x1f5c53782451cc6 0x1f8422d8e6d1582 0x276c0c18689102e))))) (q (q (q (q (w 0xedc3c7879e876f 0x1a266308240876f 0x39a434482d30641 0x64413388568d13) (w 0x23ec193478f93aa 0x1e3c16981b1046a 0x13741e785e3095a 0x1b7444087270c2e)) (q (w 0xc24124834b0db2 0x18a43bc42358d12 0x2204393861709ba 0x94c1a586d90dba) (w 0x60c4ed82350fb2 0x18a60f68dca846b 0xf3c42d46898322 0x16ea344c68904ce))) (q (q (w 0x48c28d885b0506 0x22040b98619079e 0xd2c36a86d910ce 0x1a243ec82530112) (w 0x10a422d82350322 0x39a4191423593b6 0x8640b4428383da 0x5cc09186898646)) (q (w 0x2241a586d510ce 0x64414187d904a6 0x1e3e0c189db0852 0x50c0b989e71019) (w 0x1f6404486890246 0x205c0c8845b0506 0x10a40c1878f1032 0x85426e478f93b6)))) (q (q (q (w 0x1f7622d86f48faf 0xb7c17481170f1d 0x50c738478f876e 0x64422d81830d12) (w 0xb7c3c787a10f3e 0xede08b83b705d2 0x290c26e8155068d 0x53c33887270daa)) (q (w 0x32140c8478f8d82 0x1fbe6b3831e8f43 0x1f0a452c6671785 0x86c19148f5944e) (w 0x276c21387c2922b 0x289c3e0442788b6 0x20a422d89db084e 0x218454a87d0884f))) (q (q (w 0xedc0bb8427102e 0x1a240c843b793b6 0x17b402680d08d13 0x257c0ac81570bde) (w 0x280436b8685067a 0x3466f18188809b 0x1f62342c67117b1 0x64c115895f848a)) (q (w 0xa724f3c2490106 0x279c71b429d8172 0x1acc0798a1b129a 0x2532537c6410d86) (w 0x2fc43204aaf986e 0x1f643ea8ac184a6 0x9741a54bf183da 0x3cc50e8a429b97)))))) (q (q (q (q (q (w 0x5cc04f878a9cc7 0x1b5434a80f30696 0x48c44886411436 0xbcc17d81170d12) (w 0x27e0bb83b713b6 0xeda08bc699067d 0x15aa04fc09f05da 0xfc053433f8b12)) (q (w 0x1a2619e87c2876f 0x1f6234cc33d1c7d 0x1a643e14e699262 0x29bc3ec409f813e) (w 0x6441918c8503b6 0xb340a786d50696 0x1ef2537c28701e6 0x28cc4114e6d952a))) (q (q (w 0x27e04f88289467 0xcfa738c2791625 0x27c404433f83ea 0x39d607987e2813f) (w 0x20a273bcc37129a 0x116c3cf4e798c96 0x1f0c25d88289cf7 0x225c3ebc7d71cfb)) (q (w 0x39fe17c8cf702f2 0x1f62740c27d19d1 0x39fc04f4e83924e 0x27a609589e8813f) (w 0x2b063ec80891581 0x1b8a742c9e716e9 0x56c1904e878792 0x3a2e24a83209d13)))) (q (q (q (w 0x1e6a746ce8909a2 0x6440f6821b0b72 0x53c36a834b0492 0x1e6e14380f3059a) (w 0x1e6c3c58bf10321 0x20240ad832303b6 0xbcc04f89db0306 0x29bc404479b85f6)) (q (w 0x29bc73687e094df 0x5dc26884951052 0xbcc04f89db0f36 0x1e6e04f8e8d05f6) (w 0x1f6426e80891cf5 0x20c36082450e4e 0x29be0798c47059a 0x1b7c6368bb70695))) (q (q (w 0x1374737872b0fb2 0x29bc3f0878b1246 0x276c253842902ee 0x73c6388287013e) (w 0x1e6c15f82ff03ae 0x2ede213882694df 0x27c746879b14de 0x2b02537c2ed0f37)) (q (w 0x10a43cf81910506 0x22aa141c1db053e 0x116c11a84dd1952 0xa7c4ed84a70506) (w 0x27c0ad832302ee 0x29bc15482e9022a 0x362440b42358f36 0x27c4ed84a7046a))))) (q (q (q (q (w 0x3a345378bb714de 0x255a04fce7f013e 0x207211ac8910daa 0x1e6e26e8283895a) (w 0x16ea455c4ad1525 0x9941214a6f84fe 0x24c0044a9383da 0x2ede0fa8c449583)) (q (w 0x2fc613581a50489 0x912560cd071581 0x1fa736c1a5039e 0x35410181690b0a) (w 0x18ec158821b000e 0x10ac245407f9c46 0x277c0c84e6f8e32 0x351a73fc5f71cf7))) (q (q (w 0x2c041ad4e8d84f2 0x24a2748cabf1d1f 0xeac0458e939c32 0x122c2468be9080a) (w 0x27dc49e837d0d2a 0x12bc50d877d0c82 0x2346894e958256 0x2fa41f184050756)) (q (w 0xdf434a848b091a 0x1df432089f7127a 0xf42689c12b095e 0xdfc1a988b90dfa) (w 0x12e431c85e10c26 0x1b7c44084a7096a 0x3a5e320877f13ee 0x1f2e4288d130f95)))) (q (q (q (w 0x190c54089e71299 0x1a54742834a9d33 0x642742c6430dbe 0x3a761748e9b85be) (w 0x27dc45e8e6f1435 0x27a625789e89cdf 0x286c38684830861 0x3a1a241c8bd13ee)) (q (w 0x137409a846108ca 0x3ac433872702e6 0x21f436a86dd01de 0xc82743c08912ae) (w 0x131c0a18b2500fe 0xc8a03fc183178a 0x374410d8639092a 0x86c5944e9f8bee))) (q (q (w 0x80c5f24b29831e 0x32cc30182b1000e 0x16346e84ea19652 0x190c04f8e9f1d42) (w 0x3a7c2c38dd09d3f 0x190c04f842909b2 0x85c10c83b69d3f 0x374431d8323097e)) (q (w 0x1400381450136 0x3a7c6728b5b0562 0x27c21484d900fe 0x356418f407f8c86) (w 0x12545928dce876f 0x359421484d90642 0x356603f8643013e 0x1fc6ac8e8b0c75))))))) (q (q (q (q (q (q (w 0x190c04f842909b2 0x35662dc898480ff 0x80a6e7c6591011 0x2454251806d0ac2) (w 0x18e4190863b0da6 0x3a2e5e284c70286 0x116c3c78e99059d 0x1f8c41387c301e6)) (q (w 0x22544d089f68f1f 0x2024745878e9343 0x27c03f89431cce 0x158456c407f8c86) (w 0xbb403f456180da 0xaa448a8c5e80ff 0x3a5a3c7c3210322 0x1f6441387c308b6))) (q (q (w 0x190c04f809d1d16 0x3a2c0c189431012 0x399c321809f00fe 0x208c3a9881e80ff) (w 0x26823a9c809104e 0x34d43a94ad988b6 0x359445b82d309de 0x357c59185710436)) (q (w 0x1e3c0c884950c76 0x1f0a3a9c9430c86 0x1e3e6cb87e31d2a 0x135c40d4e6782ee) (w 0x3a7e21289489d2f 0x24942f08e0f0c55 0x208c36b881f14a6 0x94c1e789571232)))) (q (q (q (w 0x1f8c4048791095a 0x136461b8d971052 0x1fc74b87d913b6 0xcf442d4e0f823a) (w 0x18c0a54ea18f9a 0x1f643c7881a9d47 0x1fc707817713b6 0x3a9632d87469c1f)) (q (w 0x209c3c884ad1d0d 0x365c41487e31012 0x132743c9db1036 0x5cc0b8808d01d6) (w 0x4ac50086d510ce 0x1f8c40488270f86 0x135c4d58d971052 0x383c74381771036))) (q (q (w 0x1363ec807f021a 0x2024500c2350f21 0x3a32707cdcf0fb2 0x399c40d4e878c86) (w 0x3a9e74381909d1b 0x195440982fb05e6 0x16e2746ce8d0cb2 0x12d43754ea98c86)) (q (w 0x250c73344b58972 0x399e3218d468973 0x383c74684b91035 0x13603f87d9009a) (w 0x13203fc07f1035 0x64c11944b985da 0x22dc4ea88d703b6 0x28043ec48d78552))))) (q (q (q (q (w 0x235e07f88d69403 0x383e25c89431401 0x2022746cd651d39 0x1a545f44e0f9c1e) (w 0x1f0c54a88289d57 0x3ab619e86ca952b 0x264a54ac9431529 0x18dc041821713c6)) (q (w 0x46c46b88b70c76 0x20941548e8d1d3a 0x1f646cb87c31a26 0x250c54a84d702ee) (w 0x5dc026807f0972 0x39ba026c8091c1e 0x196473b407f826e 0x286a08dc7d91036))) (q (q (w 0x1f8c07984b99882 0x46c32c817711af 0x46e404804d1036 0x20a24c9c287146d) (w 0x94c3c84a95865e 0x46e176811a9c1f 0x2e921f4c37707d1 0x8a44634e6f83c6)) (q (w 0x22f43a58ba50ce2 0x1de2746c137065e 0x116c44a4a95952a 0x18e42f088271d5f) (w 0x60c7078a95098e 0x46c3fb84d91036 0x1f0a54ac04d0fb2 0x1f42707c779065a)))) (q (q (q (w 0x2b664a2832d15b2 0x3ac61148c411749 0x190434a8c4102e5 0x5dc7078ad91d62) (w 0x206c3ec87f7152a 0x16da08dc11b009a 0x196408d4a958392 0x21a4463411b9012)) (q (w 0x30dc6cb879112ae 0xc3c11749578cb2 0x1f644ab87f695b3 0xc5a4abc11b009a) (w 0x1b7436483490452 0x2c41d98e1a9c1f 0x56443b84dd081e 0x1a1c338872702ae))) (q (q (w 0x1f0c19684af1c1e 0x2340458d971b36 0x3672058c65909ae 0x1fdc26b80b10d0a) (w 0x5dc08d804d0fb2 0x122a026c80912ae 0x19c45f440b189b6 0x55e6b281908237)) (q (w 0x55e0ab8b290321 0xeda0acc9091b65 0x1b0c6d943b3854a 0x3a1432c8641081f) (w 0xd2a342c6590c82 0xb3a0acc65902b2 0x8ac343cbbb1c32 0x190454083390d86)))))) (q (q (q (q (q (w 0x255e04586590f0a 0x19643208e99174d 0x24f41d5848c9c37 0x5ca742c4ab0efa) (w 0x1a143f14e99977a 0x7cc19146859036 0x20ac68987c49d63 0x1e40b34eb39066)) (q (w 0xc002814a9d6b 0xd1c45c8ea09d6f 0xc8c0f981909173 0x376c4fb4ea19672) (w 0xc8c0c8845b0432 0x196417682e9104e 0x376e0a18b391036 0xb7c4138753084d))) (q (q (w 0x22213c2e905da 0x109a3a9c147028a 0x1a1426c881b1bb6 0x582213c7d9009a) (w 0x27d2342c3230432 0x2dd43f14ddb88b6 0xc00281509d73 0x3af609b87de9d77)) (q (w 0x20a475fc32f0f09 0x109c760c6590fee 0x58e03d81629d87 0x3cc59d8eb51ba1) (w 0x13643f184c71cee 0x19643ec804d1d86 0x132c614404d9036 0x35e06b81649cef)))) (q (q (q (w 0x235a026c2ed0099 0x134213881b0cb2 0x2684414404d85da 0x116c71f8659065e) (w 0x206c02687f7104e 0x382c246404d884e 0x39cc49e846508c2 0x2f0c5de81730d1a)) (q (w 0x1964256833914fa 0xd441e84427849e 0x1bfc37a837d08d6 0x11ae71f8a7d0e22) (w 0xbec388cd470321 0x208c235882905e6 0x92412a8253049e 0x1f64086864319f6))) (q (q (w 0x11ae0268d970852 0x2f6407786711d31 0x11ac41348d79c36 0x16e448a8d6688d7) (w 0x45c15b82ca9c17 0x1e144ab822b022f 0x2a04127824b1d2a 0x255e32c86410d86)) (q (w 0x185416584651c09 0x20a415e82b71342 0x235c213873d1786 0x3bc361876312ae) (w 0x19044488255049e 0x196454087851c36 0x3a141e844278612 0x2f0c37f8465177a))))) (q (q (q (q (w 0x196419c8a7d0dea 0x1bfe127825304aa 0x1bfc4148e871d39 0x95441184270fc6) (w 0x20a2129c2530f22 0x22c411944278c72 0x25340b980150246 0x2f643388253011a)) (q (w 0x1e1432c86410d66 0x5632c8d9719f6 0x1f62129c36b193d 0x56026846b002a) (w 0x268237fc2ed104d 0x33ec5e18e851bce 0x365c09b86591052 0x1fdc19783290fb2))) (q (q (w 0x38fc026801508d6 0x13612a8a80802b 0xa9c6a7446b8ca6 0x255e5b3891491af) (w 0x3a32357c6af05a1 0xe8c2b54c9f8c9a 0x190c73b81f50b0e 0x75c5244d4f89ae)) (q (w 0x19c44634a498c86 0x380e3218e029bcf 0x317a5eac64317a9 0x2d0c74e4c1b9836) (w 0x386e15283209c0b 0x39ce41085731045 0x18ea743c4af0f85 0x12a43754e8d898e)))) (q (q (q (w 0x12b441d4e958956 0x33446d4e9990aa 0x176275ac5d70bb2 0x29aa761c5d71c8a) (w 0x153c1194ec58b16 0x3b1e14382d08a9f 0xf5c3714ec9863e 0x3b2e249863a87af)) (q (w 0xf5621883d50865 0x12a437585210c31 0xf5407689f70cd2 0x1d8c22d808d0116) (w 0xf563bf870b1122 0x116c1ea84ab13ed 0x295e0f18a5687ab 0x123a766c6f51031))) (q (q (w 0x2022767c1350726 0x9ec4c24015802a 0x3b4e0be89849da3 0x64276ac4cf0c75) (w 0x3b660e98ed7842e 0x349a76dc29314ad 0x19544114edd833a 0x19444138b931dbf)) (q (w 0x2112771c0151dc3 0x369e3ff87eb1b4e 0x19b40ce8c190fed 0x1fa2772c7e30efe) (w 0x369c77287fd1db6 0x1b1c3bf866d104a 0x3cc74b4da78efa 0x306416787fb1d2f)))))))) (q (q (q (q (q (q (q (w 0x224a772c7e3033a 0x1ff43f488391d2e 0x19b46d388251dca 0x55c62f4da78efe) (w 0x3a5e6b1819082af 0xbbc0ab8da7129e 0x1f6400a82f905ea 0x3b963c784d882af)) (q (w 0x5e41a78af91655 0x209c6ed882895f3 0xa1c57c878f1036 0x1dfc336819d0596) (w 0x55c17c82ef1b4e 0x1fb23c7c0150fb2 0x85c28d851d19da 0x1fcc2f18b2b0c2a))) (q (q (w 0x55c3c787f11206 0x5417c8da705de 0x207c3ec88910ec6 0x55e0ab8e79104a) (w 0x1b1c4108edb0fed 0x1e3e3f187d90efa 0x1f8c40d80f31125 0x1dfc3368d970fee)) (q (w 0x358c6be478f8f1e 0xd3c17c82ef1206 0x306c594890295f3 0x1a5417c8b670642) (w 0x2be40be8c370c82 0x2be63c787d9002a 0x2caa594c1db1655 0xd3c17a82ef1dae)))) (q (q (q (w 0x1f6260dc17916cf 0x543c78c1b1dca 0x27c5b34c1b8902 0x543218d971036) (w 0x20943c78af91836 0x1e3e5c98826813f 0x216a57ccee3013d 0x192c32a8cf7168a)) (q (w 0x27c0ab84ef15f2 0xbbc687834e813f 0x377c3c8415785ea 0x2d166cb881a95f3) (w 0x135c5b3ceb91035 0x30dc3208695103a 0x213c6b488529837 0x19444134ced908a))) (q (q (w 0x376e13a89849b4f 0x36743fb4ddf8322 0x306c34a84811db7 0x3b8e0be8c370c82) (w 0x3b8a772c3f7089d 0x1f6400a815702f2 0xbd41778dde9dc7 0x3b8c7698ee7869e)) (q (w 0x63c6594ee9802a 0x547708ee89dd7 0x240c35f8dda9dc3 0xecc5364ee9869e) (w 0x351c4814eed84ee 0x5f44c286431dda 0x54770809f1dd2 0x23d647a88289dc3))))) (q (q (q (q (w 0x3b8e7708e791dc5 0x216a768ced10321 0x52774c6550c96 0x201a773cee31dce) (w 0x3b4c7734eef918e 0xd3a771c0151dc6 0x16e2773c0151dda 0x190c320869512ae)) (q (w 0x29b417c8cf71256 0x3b9c0be8c3705de 0x3b8404f87d9002a 0xbbc768409f9dc6) (w 0x376c00a809f069e 0x3b4c04f8015069e 0x541728015013e 0x255e07f881a813f))) (q (q (w 0x190460d8eab0f85 0x2fa43e14c1b986e 0x55c1a68e3c9bb7 0x2b2e0be8aca82af) (w 0x5e417c8cf71835 0x55c3ec8acb069e 0xbbc5368015013e 0x5f41a7409f802a)) (q (w 0x27c4c24157802a 0xbd41778ddf02ae 0xf9a04fc09f002a 0xb9404f41578e02) (w 0x17fc6594015802a 0x24b40a5409f831e 0x190c52543e78642 0x117407384828e03)))) (q (q (q (w 0x2b2e13b8e668907 0x5467e89a1104d 0x209a60dc2e7044a 0x399e3d58ddf88d2) (w 0x306c3e18a211b2d 0xb9c11280151cce 0x306e0bd89849443 0x26146cbc17b08f9)) (q (w 0x3b4623488049d57 0x6446cb8acb1309 0x288651082dd05c6 0x2022565ce6709b9) (w 0x12b44144a219442 0x219c3908ee189ba 0x6446cb87f715f2 0x1eec234886095f3))) (q (q (w 0x547338af89dc7 0x2be617382dd044a 0x1204773c9ab13ed 0x1e9e76887a69ddb) (w 0x3bb411280151ccd 0x2aba57cc2e715f2 0x1eac0c880e71b2e 0xb741128015168a)) (q (w 0x135c6474aaf95f2 0x31044f74ed199fa 0x12ec3e849ef8f56 0x3b4455788f49ddb) (w 0xb9c112801515f2 0x2be60448174955f 0x1fdc3e1804f1051 0x2abe1718aae809f)))))) (q (q (q (q (q (w 0x3bc656584ad1dc5 0xc8468786431c15 0x10a43eb84d90286 0xb9c16e8985168a) (w 0x3bce6cb81909c17 0x39f2776ceed10c1 0x3b4426e8e0b1de6 0xb745578225002a)) (q (w 0x3bc47704aaf85ce 0x89400a8aaf1c17 0x2abe171889705ce 0x3bc6492862f1051) (w 0x20a2779c8971595 0x3bde2d88ef59ce6 0x3be64148e730c61 0x20dc41a8d430c5d))) (q (q (w 0x288455788089df7 0x9d413b89849443 0x27dc2538a8a955f 0x41c0618a8c9517) (w 0x288422e8a8a820f 0x1176241881d0686 0x358a50fc089143d 0x15fc69c4a8b831e)) (q (w 0x223c5654d638b32 0x48c2538171111f 0x5c277ec4a5093a 0x2e545304eff9882) (w 0xd5c20f8a409e03 0x2334210849c9e07 0x3c1663485db0ac6 0x2c2c5ca85630939)))) (q (q (q (w 0x2fec0a4836908fe 0xb546d78453089a 0xfcc3228a471e0a 0x141c5ca847e8293) (w 0xb54229844d06ce 0x3c0e78188cc9e0b 0x23341ac842113f9 0x52617381489e0f)) (q (w 0xd9c0358a6708fd 0x36bc229844d0012 0x13ac15582d51522 0x52478385d70bb6) (w 0x2884173881b07e6 0x52622e810d0686 0x299e3fb88771039 0x26ac565872b0d2a))) (q (q (w 0x1dc55782229523 0x273400480df1522 0x2d8440e4aaf844a 0x1c8434a88f31db6) (w 0x26ac5488acb0e56 0x26140bd8dc09523 0x15942ac8aaf1d76 0x36c2cc8c691b2a)) (q (w 0x306c0b54aaf85ba 0x13341df839c96c3 0xe7603b81f716c2 0x1f411083a30ad9) (w 0x306c0b04dc18432 0x6441ce81511b82 0x36c5488aaf0baa 0xf4c1fb83ed05ba))))) (q (q (q (q (w 0xb9c5238599021a 0x288422e881b0c8a 0x2b2a1cec1490686 0x29c03c89ab009e) (w 0x844c2809d04ea 0x64416a867708a6 0xe7416e8f030bb6 0x4342cc8a4705ce)) (q (w 0x191422e81491036 0x20a2027c3431442 0x5cc43387210f36 0x241d0806f0246) (w 0x11fc01783550b7a 0x1be22a811f0872 0x382c4218c8f0f35 0xd542668168823f))) (q (q (w 0xe76004837100ee 0xd6c2c7807d0445 0xe740018369040e 0x1cac34a81730246) (w 0x25c0378451023e 0x8941a7817b186e 0x1a5476d406f84ee 0x1374053872b0106)) (q (w 0x2a42103c4550712 0x9d44f1439d821a 0x1a540ba89850106 0x2b2c1aa872b008e) (w 0x1dc5b084a7099a 0xb6c06f81030012 0x166c6348d950a12 0x210a1d0c2dd01b6)))) (q (q (q (w 0x307428a44399dde 0x1dc1ad86f90cef 0x5ec50846f980fa 0x13341aa898504ea) (w 0xb540c886f916c2 0x36c1d085d505a6 0x1914086859b05ba 0xf4c1ce83ed07ee)) (q (w 0x288422e881b05ce 0x1ba1d0c1490686 0xb540c880db1922 0x13ac63482dd05a6) (w 0xfb41ce83a10b4a 0x191408683d307ee 0x117440d804f05ce 0x8941a18a210292))) (q (q (w 0x183420f844a80df 0x3c1463485db0a0e 0xb9c322810d05ba 0xd0c510845d1036) (w 0x2e54520414980de 0x5242758a6106ae 0x206c02782e700de 0xb8c1a18a2108ba)) (q (w 0x201c09b8842809f 0x1e9c5078c8c80df 0xe7603b81688293 0x11fa1d0c4eb18d1) (w 0x2d0c69646f986b2 0x24081881a8f37 0x6446e683210186 0x278e154879b12a2))))))) (q (q (q (q (q (q (w 0xb9c6ae850909d5 0x1e6c32289e313aa 0x2884112804f05c6 0x27aa027c45d0686) (w 0x215a4f1c9ed0736 0x2fca4f5c85b13ea 0x32458882db019a 0x2152548cb1105b6)) (q (w 0x5ca557c80703c6 0x19c4359823300ae 0x2d8604588bd0c82 0x1dbc588802d1819) (w 0x31a6651889497e7 0x39f26e0c2e7104e 0x13c6e04dcd9b2e 0x254614f8950809f))) (q (q (w 0x21626e0ccf10a29 0xb9c6ef49eb93d6 0x399a027c04f1bbf 0x2c1c2ec4e0b85ce) (w 0x1914656878f05aa 0x16f23c7c3431442 0x3244583c58d04ee 0x3bbe5c988350322)) (q (w 0x64470f85e116b9 0x2c1c0c84e1f9726 0x2e4c6488cad1cb2 0x387c648c6450b36) (w 0x39642cd878f1dde 0xd0c5108645195a 0x2e4c74b478f85c6 0x3a5e28d88a09c3f)))) (q (q (q (w 0x1e3c16e82e31c3d 0x1e3e086845d009e 0x4343c78b931ccd 0x26fc053478f809e) (w 0x176c13a807500ce 0x64477e89e30896 0x2ffc1f9850713ca 0x208213ac0df0c8a)) (q (w 0x129c31d87f71c5e 0x219c3a1872109ba 0x6446cb8eff0d1a 0x20724f1c98509be) (w 0x2c7a70fc7f7026e 0x10ec223861b0a36 0x278c31c85df0bc2 0x1a3c4408a47044a))) (q (q (w 0x219c39084dd094e 0x261413a80df14ce 0xd0c51082d51036 0x9d617182e705ba) (w 0xe042838ad508fd 0x207230dc44d08a6 0x26146cb82071d0e 0x240431d834d0442)) (q (w 0x81c75584ce840f 0x234c23f83550322 0xfb41f982e305b6 0x1914173861b05ba) (w 0x19da103c3431442 0x18dc1df835b06ce 0xb4c2ea8d010c72 0x206c30d83ed040e))))) (q (q (q (q (w 0x434173882704ea 0x2884322878f08ba 0x32ca103c04f0686 0x158c77e4275975e) (w 0x18ea2b1c3f317fe 0xe345b6461b8ab2 0x177c539843b088e 0x137401884a70c36)) (q (w 0x219c34087210222 0x206c2b18a670d1e 0x37c08682250b4a 0xb9c17182d50a7e) (w 0x2884322878f08ba 0xc6103804f0686 0x11fa2b1c8bf14cd 0x186e22684530702))) (q (q (w 0x6441c084bf1645 0x19de1f9844d08a6 0x6442c38d971da9 0x26145d9847f06aa) (w 0xb6c4e68003005a 0x288432285a50cee 0x1bca33bc2250686 0xfb433b81911a02)) (q (w 0xb8c16e8031021a 0x288432282250b4a 0xb9c40d804f0686 0x19de22e878f040e) (w 0xe042c389d908fd 0x19dc22684530322 0x43411285a51036 0x2884322878f08ba)))) (q (q (q (w 0xc4103804f0686 0x382c17182e705ba 0x3a5c58f4031821a 0x81e11284470876) (w 0x25fa1c0c4411b81 0x112c1b3800900d6 0x13bc1038efd0702 0x43432288270b3e)) (q (w 0xb5c2b180df1036 0x206c081810105ce 0x13c22e83431442 0x81e06f80310f1e) (w 0x63c2c984170c7d 0x34041598c2107fe 0x288432242b3819a 0x288c31c42d78686))) (q (q (w 0x2a421c0c3eb0c12 0x28841c084530a1a 0x3aac60843818686 0xb6c46984151336) (w 0x32aa159ca470566 0xacc226861b1336 0xb8c16b83810322 0x43440d82dd05ce)) (q (w 0x13c018878f08ba 0x377c10383431442 0x18c02e80a6840f 0x64462e8b648567) (w 0x288416e82e705c6 0x13c16bc2250686 0xc610380310f1e 0x81e4cd8d490c11)))))) (q (q (q (q (q (w 0x6dc00487750c35 0x5c406f89d51036 0x129c26e872b0d2a 0x364463e863b16b6) (w 0xd0c5108645148e 0xaa419080690246 0x39646ca4381916e 0x22dc2d28b430aca)) (q (w 0x2df458b80088877 0xe045ad845519fa 0x434112843b1b22 0x1a41a18a210c8a) (w 0x117445b82a90642 0x43602780310f1e 0x206c10389bb0c71 0xc7c19182d518b6))) (q (q (w 0x2e5c62f85910436 0x2884523895105ce 0x117416b82250686 0x43402780310f1e) (w 0x13e09587fa8063 0x15cc653410d8f7e 0xb5e17287aa840f 0x1f1a1c0c3371cdd)) (q (w 0x288a21dca0f10ee 0x15cc516444188aa 0x143625d810888bb 0x2231fc8d5045d) (w 0xc416b467783fe 0xb5e4d9883c8063 0x35323c7c4691961 0x8846dd41d983b2)))) (q (q (q (w 0x235626b8d7091a7 0x3ac23c4c2250f11 0x168c4724951827e 0x27663218e6c91cb) (w 0x355a4f1cb931515 0x25ac6c54a23818a 0x2c7e3278cd89523 0x22aa5b2c9511a9d)) (q (w 0x192c71c48ab8c96 0x2ebe3298a8096db 0x242a569c59b15a5 0x328c3b2490b8c96) (w 0x2c0a610c823103e 0x32641fe841706b2 0x2ae40138bf49607 0x316e10d819097eb))) (q (q (w 0x80a2f2c5e51139 0x1d5c54d4c5d842e 0xb9467e4a9b927a 0x329e2e2855698fb) (w 0x317c19182e318b5 0x12741558ce09957 0x283a658c5df093e 0x2f9447e4cd981ce)) (q (w 0x27d469b48fd8646 0x2245f44d499142 0x353e1e98cee9a9b 0x355e450851d103d) (w 0xd3a6b8c2250b49 0x362e16e88b71dae 0x364632285a30fb1 0x24d60d285a11269))))) (q (q (q (q (w 0x34d26ddc2a70011 0x1fba6e0c1b30b46 0x116c3fc47ef83f6 0x1ade00086b68ff3) (w 0x35264508d491a7d 0x377e416845f0f61 0x308644887631841 0x33663da8cd90f99)) (q (w 0x1f622a1c5430b71 0x38be0188e0b9a36 0x1f6471ccd41069d 0x39b62d085689cb3) (w 0x1f6272cc0311cb1 0x35244f54e978062 0x35264b58d5c93d7 0x5ec30c87690f7d))) (q (q (w 0x20043fe8c890a3a 0x1f2230cc805100e 0x1da6513889b02f6 0x33f4450851d1a6e) (w 0x8246f689f69913 0x211c0c885ef0bda 0x228444a8c8910b6 0x5ec3cf45ed99fa)) (q (w 0x21644fb83cf1dda 0x20022f6ccfd0bda 0x17b2644c83119b2 0x17b616e82e505c6) (w 0x33664038a270f7d 0x20da3b4c7691099 0x34342f64d3788b6 0x21322f6c0310fb2)))) (q (q (q (w 0x17b472c4ded92c6 0x6cc69845ed9c5e 0x1bba758c7d904e2 0x1eaa377c4fb0032) (w 0x198276ac9eb08d2 0x5cc0ba80b301c6 0x16c0f480830d4e 0x7b450685531aa6)) (q (w 0x64427085730412 0x212c3dc88531a82 0x3b5442e886110b2 0x1a543a182dd05c6) (w 0x89418486410efa 0x34242758d5d1d2e 0x1da2071c2e51d2e 0x11a43db41e990de))) (q (q (w 0x1d8c30a89eb0bc6 0xb9428e8ee31122 0x27ac437887513d6 0x35ba353c82705ca) (w 0x249c74b47698bc2 0x1e9c30c485d85ba 0x38c42e834f05ca 0x1e3e0bd878e8c33)) (q (w 0x1e3c4d58bb91919 0x17846b7834f0ae6 0x258c3b187710c2a 0x13ac2f686191122) (w 0x147442e82e50d4e 0x1ecc23489628c33 0x186641482e50c32 0xb9430c81e9069d)))))))))) (q (q (q (q (q (q (w 0x12c20f4c82310ba 0xcdc5dc862d0ed2 0x365c45a44b18fa2 0x12c416e82e30322) (w 0x20142f688910ee2 0x218442c88530ae6 0x38c27586a703d2 0xc468487d881c7)) (q (w 0x343474b40e381c6 0x1272071c0e303d3 0x11f40c844b187e6 0x186656e835a8bdb) (w 0x1e32353c4551561 0x1da63fd87bf1a9a 0xfcc65889dd14c1 0x1e3e0418d0a8f1b))) (q (q (w 0x2612071ce2f01c5 0x18c6c980090126 0x6446558c5b1aa6 0xd3416e82e318be) (w 0x24d242ece9701c6 0x1fbe68b87ef04d2 0x21741a782dd1af9 0x1fbe0718e970fde)) (q (w 0x21761718c811a55 0x13ac56b81ed1b29 0x1fbc68482a9116e 0x38e0718e9710ba) (w 0x19a23f7ccd50481 0x226242ec4b5010a 0xd8a44cccfd12c6 0x116c4184935957a)))) (q (q (q (w 0x226445a483190b2 0x22f433889ef02f6 0x258c41648999da6 0x322241ac899106a) (w 0x2614338817b02fa 0x201241ac835117a 0x31f441a47f98ff2 0x179241ace5901c6)) (q (w 0x22542938d3f0bce 0xf2c0c882091142 0x209c16e89f7075e 0x179c3b345e585c6) (w 0x824450889512e2 0x27dc3b183af1a56 0x216442388571122 0x209a2f2c2e30bca))) (q (q (w 0xfcc65848999aae 0x129c4c2817b1176 0x38c2f2889913ee 0x3a5c41a8d0909d6) (w 0x251a071ce971c72 0x13fa2f2c35d0326 0xf4c1ae85cd1382 0x399a41ac44d08a2)) (q (w 0x38e71780e305ca 0x38a44cc2e31b15 0x138441a40e383d2 0x22d60488dfc83d3) (w 0x186a45dc51d183d 0xaac08085db083e 0x24ca4b8c3f716fa 0x313411649338202))))) (q (q (q (q (w 0x13ac59c8d1e957b 0x27524ebc2a913ae 0x35240838ad79396 0x3462083ced50c8a) (w 0x2ee64148add865e 0x224436a88090fee 0x41e0718107183f 0x2732626c1ff0645)) (q (w 0x275a153c2a70202 0x273406f80091676 0x19141548d4912e2 0x307a083c1071daa) (w 0x2cd2083c10701c6 0x1de24e5c0f71396 0x37bc6f18a7d1786 0x2bfc4e64a7d93ee))) (q (q (w 0x178c57fc0ff089a 0x2cee40c88151016 0x1f6422d8455187e 0x1df43ab88910daa) (w 0x116c22a8b3a983f 0x307e0718c1e9677 0x182c42b8aff1061 0x41c3be8757183e)) (q (w 0x205257fcc2108aa 0x22ee40788191176 0xf1c4248d77163d 0x119423085e3040e) (w 0x2c7e69f8d1c840f 0x33b45b98def0211 0x34541038b1f0696 0x1d8c3a886d508ca)))) (q (q (q (w 0x7a2103c8910ee2 0x34dc42a81e981fe 0x22ec103884d10be 0x1d8c22a80e31a12) (w 0x1ccc3be87571122 0xf4c59842078efe 0x342407f844d109e 0x211c30588571062)) (q (w 0x308422a8aff040e 0x51c7734207820e 0x116c00489d7027e 0x352456b89cb12ae) (w 0x182e08382070c8a 0x178c1a3832f1005 0xb6c0668b109063 0x22ee4b1880e90af))) (q (q (w 0x97c12d8d1501a1 0x27dc3a586d50796 0x22ec6f687f71122 0x2002068c0e30c16) (w 0x344409885b1d7e 0xd2a068c60b01c6 0x34541e386eb16e6 0x119423088910daa)) (q (w 0x38c06888091052 0xeb40cb889c9177 0x18c427e83450422 0x1dc439986110bde) (w 0x22443bf88ab0daa 0x119423087d913f6 0x12b4400832f108e 0x18c42a484f889fb)))))) (q (q (q (q (w 0x22ac3b887330c22 0x213c4fd88910efe 0xcbc25684fd1a12 0x216c4238801107a) (w 0xfcc1ae88bb1026 0x3fc226845107a6 0x34422a845b1036 0x38c083860b040e)) (q (w 0x2bc446b800881a3 0x1ebc68987b6820f 0x344c42442078f46 0xc8227ec7c91072) (w 0xba4750460b9b76 0x1aae35583488c63 0x1e8e3fe8a251071 0x115422d844d1035))) (q (q (w 0x202402687d8909f 0x24a2455c82301c6 0x23c1e584a90cf2 0x1e8a047c9f7079e) (w 0x20e4463808f001e 0x19c41e389630ffa 0x3fc0a4408f917a 0x21dc647414981be)) (q (w 0x19e606f80ff0f4e 0xd2c15e8deb0819 0x2c442df8615068e 0x22ee28e89470326) (w 0x1ff441c81370161 0x11441e9835d1176 0x116c40d8679109e 0x12c003808f08aa)))) (q (w 0x19c444887630daa 0x1dfc39988bd0e32 0x1edc2708a06811f 0xe7c1e983f30f66) (w 0x286c250849f071e 0x3fc0a487a7098e 0x1d0c45e867101be 0x46bc77d0eae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,14966702233),(16,109412682498185),(21,999917878962176135),(24,106115154051119),(32,954875282531164297),(38,70376328011823),(39,981886977240703003),(55,1135026965348057115),(56,1135026965750415424),(63,576511335945920571),(71,22655840266533793315478200376201326146960069500974),(75,11678122127),(76,117659959230615),(79,1139544312495554741),(88,1558295504822616090),(95,990879889489027212),(103,63475173277808086433841299),(104,5111781310923742174502445749633145),(107,8117382631936224346265),(108,9335146994218279608473),(113,1117014766332076160),(116,38690090808156164995727385),(131,842273747377561734),(132,114852565094406983399596124),(133,8966180598543021744346),(134,981886983817609243),(139,6287854004700019424889639549583388),(141,235851351302158),(143,12987642871351694524544),(146,224852074258438),(147,1841985993033531402),(150,12765561280206010277917),(164,708176663804991346092713107545),(166,119859250954395),(167,3383607),(171,14352080346988189212690),(172,391848905400516646),(177,66498483964537087903039633),(196,222104838832168),(204,13208413748962376736809),(226,891425031574052344718489616454),(236,128103306305670),(244,61484056457401133789705076231845535847),(259,73148055569746315778056216),(265,7707632599820903830494030546501704),(266,16643727447),(282,70373106638865),(283,100067437764751),(297,8671014676765061988487),(311,106114617417873),(314,1139544862251368625),(321,14630756445),(322,594269253716565678909459382412),(334,34456525915544701768908806),(339,69521167570066619963170950),(345,792718756300284040),(363,940906973449409311594649436220),(384,136352328237208),(386,136351657074840),(398,6899906541816393212043),(415,8781708637711678005421),(418,1441220604597854256),(425,216059672625224),(439,8781690634858845749382),(448,38690238395604159854518298),(450,1121528814340202672),(451,1094502817254269129),(459,3911110610177850171402),(462,8117346601489736564875),(464,9298276039463570030770),(473,8966171564952132108460),(475,1053945129088696492),(490,38690090803654766539169807),(491,284752506234715910802440798214),(495,9298244511517399384285),(499,981887535050621074),(500,846853145309220565352855535689),(503,999917329071677587),(518,931043344366755122988932988980),(519,238050106335270),(521,68723436568605),(524,1135041812513841332),(531,16376365180),(540,10552672637127211581454),(541,1288149350664855574),(544,14832836736),(558,4722929496602325114972),(565,66528037314607),(571,136903761952921),(573,136354006220952),(574,106114483224721),(577,70374851797017),(600,8966117539901095993546),(602,224306613780509),(604,102265051414550),(606,37480131907821365445066780),(607,139103053766856),(616,138553297944732),(617,8966117539351138853014),(638,73148498570829460727971887),(646,114852565094406983399596061),(658,37783396483989687744757812),(670,1121530462063894697),(672,9187577558973267247304),(673,5111781311226268831380319266767016),(679,91277847430033874484510734),(688,15906463915),(689,119859250724886),(701,33853944816841031007174696),(714,8781442908837834277003),(727,576527280340926529),(754,13208765064919227703399),(758,869293695404605585),(761,37480832969660159670714408),(762,921139219441970303187357696050),(770,1139545409590984885),(771,1117027414004564148),(773,842273745968119942),(780,69823657410009293121011916),(781,74961592138866218084008086),(788,8781492452833191387309),(792,842273745968242827),(799,216198623455821838),(800,3539072),(813,213856219643910),(814,13651153631026661179442),(815,216055242899462),(816,218254266155014),(817,213308745809960),(818,34456525915544702910005266),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,3449143),(823,3023169),(824,3514655),(825,3547451),(826,10589007627788848300124),(827,1058448728246075526),(828,708176663915802416575243542617),(829,1697181528371671154694),(831,3186967),(832,3449113),(834,6899861494274374975636),(835,767542471430880570391409246218),(836,85770296107069),(837,3121473),(841,869293696008708268),(842,3547423),(843,563012083009732650),(844,8389140509),(845,3187043),(846,3187015),(847,1004405532986228875),(850,3186987),(851,999917324843294803),(853,38688024574640084908064806),(855,16624574905800796888285198),(856,211692274780913678),(857,3547439),(858,3186995),(859,17531416866987303042629638),(861,207996898847108949220239237138),(862,38690090862208706373009430),(863,132504104575136),(865,3547447),(866,3383611),(867,3416379),(869,563016481593065532),(871,981896331747737756),(873,136355885244595),(879,3547457),(880,3219787),(881,3099395317538511470598),(882,218258695880776),(883,3285323),(884,222656742391880),(885,224306009833544),(886,3318099),(887,7261360160768925175141195842125895),(889,139104597401773),(890,8389353560),(892,1117012018358452376),(895,12282175608),(896,1121523315976691881),(898,102266595106962),(900,3383639),(901,3449175),(902,3514711),(904,9335137999661194150056),(905,2842945),(906,2842911),(908,3514715),(910,1085496717980950733),(911,70376865300584),(914,576527280542285912),(915,3514721),(916,1441222253865295901),(918,2842752),(920,195164521971718),(921,3449191),(922,3481959),(928,3383659),(929,3416427),(930,3481963),(933,68723839295536),(935,1085498366912733360),(937,120409073868934),(938,11585073225236054728730),(939,3416435),(940,3449203),(944,9335174031210683580598),(946,13872496542763753201752),(947,36573880323514957748928556),(948,86446239720617425618026543),(950,1053937981860438171),(951,1035943925054292115),(953,3121280),(954,14161502355),(956,70373106745392),(957,309519165923766777377276010522),(958,3408000),(959,3440768),(960,3473536),(961,576509136654090262),(962,8590467132),(964,1080969473349263407),(966,41875712506513727203578876721913847964),(967,1071984816164249615),(973,1094503915020837047),(976,842272098110210202),(977,8486484160888332664854),(979,1116994972370542650),(982,117659959230487),(997,73148645865543478868140079),(1002,819750799357165583),(1003,12987642871347533578327),(1005,747786514375139103323181146126),(1006,68727597654103),(1010,8486186851289478258711),(1015,71939720181063231424790694),(1020,1117010367815032890),(1048,792354772017495385900363718721),(1050,61484056457401133789705074582578061410),(1063,999914576064487513),(1067,8929174493463661822102),(1070,28110181767801028426719238),(1073,1094495120471548102),(1074,1360113478899417105),(1075,3383583),(1076,2629919),(1077,21542158358),(1078,8707854107422429126827),(1079,1117019161626460249),(1080,8486186887577791701081),(1081,9150670557828278436040),(1082,1117024659184681049),(1083,157236270161942),(1084,10552654622728702066710),(1085,238052857880624),(1086,576496489585623057),(1087,157242713587726),(1088,3449209),(1089,4464621029226359300143),(1090,4722911482203211309104),(1091,1094503917571219657),(1092,119311441690777),(1093,3383599),(1094,1035947773545725979),(1095,1292669442698772572),(1096,3383424),(1097,1396179110363324438),(1098,70376865300568),(1099,2891904),(1100,1094480824873967776),(1101,131956831551590),(1102,3099395317540793450536),(1103,4722884455657577693222),(1104,70376865202264),(1105,544999334170386520),(1106,19646963250823611354791942),(1107,74962256325246109491986630),(1108,8707854111270720045196),(1109,9150666046528579551360),(1110,1058448728514674830),(1111,11142297321521979711530),(1112,12550619179),(1113,11142675620042320863246),(1114,8781708621766947119243),(1115,133603213631658),(1116,96723363809133164656861231),(1117,281389307873354493797044589364220793978649723651276865),(1118,3506304),(1119,2351232),(1120,3948013091778749390865),(1121,8855139778499468304443),(1122,8191322754810400415879),(1123,157236270161934),(1124,11142315338119512449038),(1125,1094477525801844870),(1126,138555110105300),(1127,8892402629997260824749),(1128,1062978716488294539),(1129,138554573168781),(1130,1094495120471548039),(1131,189339731844355309524761954448599073076827655183736856),(1132,157233853964302),(1133,102266796662930),(1134,139104596893867),(1135,2629947),(1136,562985691509047338),(1137,139104396075240),(1138,1044962122311065775),(1139,1139547611231568050),(1140,9335137999664885547210),(1141,106114416181401),(1142,1121530463808848073),(1143,2892097),(1144,120407060603014),(1145,3383643),(1146,138548935131224),(1147,1562782060006162458),(1148,1292566082363932698),(1149,707150362641645626),(1150,102815746990214),(1151,102814874558598),(1152,1139531664957218976),(1153,12953419929),(1154,8781690611216795689130),(1155,3481903),(1156,2629943),(1157,126042102344546816096698427),(1158,2810167),(1159,157783609884694),(1160,23018520590),(1161,396364600662237198),(1162,130304678666394),(1163,576486593645559822),(1164,4722830383871055749134),(1165,8781442908839042203787),(1166,106114617548960),(1167,1040432131183337622),(1168,9335052420824927125704),(1169,1117010367546597430),(1170,3416445),(1171,106114953126063),(1172,213310893555784),(1173,106114953085081),(1174,12550815883),(1175,414379548592275504),(1176,842269349062525062),(1177,8191340775807120760979),(1178,3173164278885084381190),(1179,1062978718233223343),(1180,1139547611231699122),(1181,1094504467595583658),(1182,3416411),(1183,136352327803005),(1184,1139547611231748312),(1185,16644571265),(1186,1134992872366907451),(1187,13208413754460270542886),(1188,116560246309013),(1189,1035930179346415643),(1190,8590114830),(1191,16644964481),(1192,102815948316811),(1193,1085498366644265136),(1194,3481969),(1196,132507124498601),(1197,864788446912544912),(1198,119856432029786),(1199,1071953479478657070),(1200,8486484158686758821927),(1201,576527280341049432),(1202,12550840474),(1203,4722659249834732961818),(1204,12081045676),(1205,16040878255),(1206,1918659564040838266886),(1207,32340684347767820887670790),(1208,74962366933644158732271763),(1209,206716307144729),(1210,11142315338119445266446),(1211,71939720181062681064751242),(1212,38688024574646132289126426),(1213,13208332681418425950255),(1214,105561505374267),(1215,9335052420824927109274),(1216,1071985919098314891),(1217,1071985919098216587),(1218,1966224),(1219,1589841045326987352),(1220,1966097),(1221,1139543212648317098),(1222,111834973357709642949214290),(1223,1071952929722843179),(1224,1071952928111419431),(1225,806214706070511642),(1226,16980344949),(1227,1139544862318485724),(1228,8191340775256492564627),(1229,1117027414004408500),(1230,176475307655190),(1231,1139544861915381928),(1232,139096811839576),(1233,13355960682153647882282),(1234,13356582241024900415530),(1235,4722848401019082522671),(1236,132507124957233),(1237,138553096110173),(1238,34457559077345613054541842),(1239,4612194984013515415599),(1240,138546586230899),(1241,14020088508102268911676),(1242,1094495120404078731),(1243,7084252354570109820987),(1244,999917328870465671),(1245,8191349782456284315798),(1246,9150670558927857172679),(1247,134704738697353),(1248,100615380688935),(1249,136352328163480),(1250,9298280542513911234761),(1251,8634112159971199967296),(1252,864791196027125912),(1254,8486326530506415587462),(1255,17833685210871661313736710),(1256,9150454355355659141272),(1257,1042418960044743255793500348454),(1258,1094477526070509718),(1259,623996742166801316111747072139),(1260,1004403333962997902),(1261,16913006721),(1262,133605831188693),(1263,136905573990569),(1264,999917328870744214),(1265,1139543762806513837),(1266,118209782145162),(1267,130845172359183),(1268,576510785988304918),(1269,623996742129952887596410413144),(1270,999919527894032538),(1271,1288131758479573079),(1272,1094498968359362743),(1273,72846562326914918312706221),(1274,68727597850712),(1275,8590688344),(1276,576511335945879578),(1277,68725584314442),(1278,8634076146574324023500),(1279,30239925387278),(1280,95667176341569),(1281,1085473625149415596),(1282,134702725243050),(1283,7505387856700126030729720984199195),(1284,13873055053439984148568),(1285,1085497268072095913),(1286,13356005721448725102666),(1287,157234122432534),(1288,60452784991338113027678348),(1289,1558314196654440474),(1290,3911052058430999183366),(1291,1099011914909311159),(1292,16309174453),(1293,8590147606),(1294,157783609982998),(1295,34759975017706603029930001),(1296,1004403330808021039),(1297,12550594707),(1298,70374851567638),(1299,70377133506589),(1300,71939757254709658328088714),(1301,69521204589670402100478086),(1302,576529479565672540),(1303,1414166021082071069),(1304,792726453888360590),(1305,75264155229784252185321532),(1306,8966176068551625236614),(1307,576493741612089370),(1308,576493191252230170),(1309,8781713157805590659276),(1310,70372435574806),(1311,132507124637865),(1312,8486502191785355919560),(1313,157236001693722),(1314,13208413754460270772294),(1315,15772475614),(1316,127008761438377),(1317,1121527164602957993),(1318,1121529913046130869),(1319,170430141227058),(1320,8781695141208057913558),(1321,1121530463808970968),(1322,1139547611231781084),(1323,11585037213481465954351),(1324,972895731106103367),(1325,5903647234054167822471),(1326,1558296054712582203),(1327,8670969634721743126733),(1328,9298276039463033012434),(1329,16175161566),(1330,1121528814004240556),(1331,157244794028054),(1332,8191340772507713495179),(1333,136905372827879),(1334,132504104632497),(1335,1085498367650635921),(1336,76473708761184222754480328),(1337,133605831123122),(1338,16175128798),(1339,8523418201229513908434),(1340,2973824),(1341,1842129483596013582),(1342,316950432235871559419555078184),(1343,76171477315273469722001586),(1344,8590467120),(1345,1071985917487882413),(1346,5030639290387257434695406313472150),(1347,9298280541963685781725),(1348,139102986543307),(1349,1139547061408899245),(1350,133603213631642),(1351,8966117537150907105427),(1352,1022419931495760042),(1353,8781492448434943303822),(1354,8892402629997260775591),(1355,136902151143596),(1356,16711688364),(1357,8458081755156015649691427482067026),(1358,1085498367852159149),(1359,940873120095320660024565923891),(1360,8781442908838840983698),(1361,1666466560019808338),(1362,544983389170769934),(1363,33853944816845430664527916),(1364,544986136809275417),(1365,1666430276203339874),(1366,1139547609688015048),(1367,9298212957725321977899),(1368,999917878961684563),(1369,1558314196654506013),(1370,12550619187),(1371,12549775387),(1372,999917328870269063),(1373,8781713157805590683853),(1374,11142698173774585741350),(1375,139103053611165),(1376,71937580309205585711210639),(1377,139104396075057),(1378,1071983720075436198),(1379,73148535482366097423524041),(1380,1085494518957662409),(1381,1585403418477854812),(1382,9187550532427432255689),(1383,1085498367919333575),(1384,1085498367650832529),(1385,75264524642054433703206971),(1386,1139544311555875029),(1387,73450729886136376067539078),(1388,91276150149420264703877134),(1389,57491423240200901257642513571950837778),(1390,175930249584699),(1391,176480206946392),(1392,224854087524358),(1393,15973703895),(1394,120409074057373),(1395,1585337445967921181),(1396,8523395679932774531207),(1397,76473450479736795956920521),(1398,1139543212648243401),(1399,626471110903657165626373988556),(1400,102816082534539),(1401,129205166907531),(1402,73148203431966121018425546),(1403,35738087718941),(1404,157233317068817),(1405,129205167038618),(1406,999917878961135639),(1408,139104395952333),(1409,599233709365912283561411625098),(1410,599233709365916789913845137612),(1411,1139543212446720173),(1412,1139531660594716760),(1413,121510733349021),(1414,71939646596776408078729384),(1415,1139544862318362829),(1416,8929061901822569136274),(1417,9187564047073665220781),(1418,136903762043084),(1419,8523395679932774801543),(1420,76171514204273961841959128),(1421,1139541013624946888),(1422,1441222257891876923),(1424,574474002033427431583712354478),(1425,139103993299117),(1426,139104932823221),(1427,139103993299149),(1428,1089973926376144939),(1429,1089973926376145066),(1430,17531343052985563827470346),(1431,576524531696156754),(1432,4722888963655520280658),(1433,132507124957353),(1434,842273746773524627),(1435,972895730300797011),(1436,102816619602074),(1437,33800035586603695829493650521491826543232985800768),(1438,1139547611097555113),(1439,1121529913046409394),(1440,129205167079597),(1441,1094503914618151085),(1442,14966014038),(1443,1094498968963268755),(1444,9335174031210750632136),(1445,1085497268139040913),(1446,1080994218401956011),(1447,157233853972505),(1448,1067475172176052429),(1449,9335174031209609765079),(1450,175930249584693),(1451,1121529911972421813),(1452,53199119357155448965939336),(1453,139104933011692),(1454,139104597450925),(1455,76473745663681217957617864),(1456,70371898605579),(1457,819738705199775883),(1458,76473229064760865743806621),(1459,157244525559822),(1460,9335174029561080512725),(1461,103375185313602399407587400),(1462,1711436585662898236),(1463,9335169523761758757043),(1464,995415378108162204),(1465,1842034374364004401),(1466,157236001693710),(1467,1612398074985767010),(1468,36272091640008665385730100),(1469,63140926257734053179022696360545189960),(1470,8966117537701804040339),(1471,1121529913046376658),(1472,1121529913046393045),(1473,1139543212648243404),(1474,194072392769584),(1475,1666430276136091730),(1476,896368328807712184897381171210),(1477,10134487066),(1478,1089990971155439762),(1479,74962256325246109492125894),(1480,15200693644017212915800),(1481,139104932995265),(1482,133605831155925),(1483,76473708765688922161709228),(1484,12618090910408166268950),(1485,12618090910408166268998),(1486,1094477524124123270),(1487,30239925411854),(1488,9335174027911947329752),(1489,139104530170037),(1490,576493741612023834),(1491,238047958712342),(1492,8892402627797499674824),(1493,76473745654672369502593229),(1494,819746951604134034),(1495,8120705072),(1496,224307956056136),(1497,8191327264457341853834),(1498,102816082509963),(1499,1085496717980688557),(1500,175938772410427),(1501,1747432393037717551),(1502,222657211752454),(1503,60487216347533177735584826015986638892),(1504,1441222253865295925),(1505,1819489987075645487),(1506,120409073991837),(1507,8781442908838572466311),(1508,129205167055002),(1509,1094503917571219669),(1510,8892402596458196713614),(1511,981904030141407378),(1512,8781695141208057569449),(1513,133603213615274),(1514,8670987650769452613770),(1515,133603213394067),(1516,3506241),(1517,8596975459854200217740),(1518,139102986313901),(1519,1049465169229701263),(1520,1121529913046163637),(1521,1040428282691272873),(1522,12550750355),(1523,74962293218733706819772616),(1524,157236269916174),(1525,1630433364417462314),(1526,1103514961828012178),(1527,1139543212849225901),(1528,8781474434036165386382),(1529,599232500034174211926862971030),(1530,599230082440861437500792627335),(1531,8966135548799832473746),(1532,1071983720074961031),(1533,8486502191235264069766),(1534,69521425968616430548181126),(1535,1094498968963571890),(1536,1094498968963571893),(1537,6125438744705404038538038238920710),(1538,73450582456316567458594962),(1539,8892402627794479456427),(1540,71939609680754869359984774),(1541,1040449725651321031),(1542,599232499111764944048062873734),(1543,31131758528153741401669642),(1544,1139544860774793372),(1545,13651113095330943262802),(1546,1878064824006098994),(1547,576487143736950822),(1548,1396179110363324454),(1549,131954348662941),(1550,1049460773398061206),(1553,4908892835657731691631724427624587),(1554,9187564047074940698790),(1555,38690238179429178918953002),(1556,139102986543277),(1557,8929205975224974860378),(1558,13651113095330943262770),(1559,9335174031210079281335),(1560,1121528814340243657),(1561,1071985919098724522),(1562,1139544861110395091),(1563,9664061455),(1564,70372435369998),(1565,1135043460169924701),(1566,1540279456911474743),(1567,175929444278319),(1568,12483526683),(1569,1080966175620202523),(1570,1085496717980573866),(1571,47832447205390),(1572,1135039056150757441),(1573,819734300374458390),(1574,129205166882955),(1575,13577668391508340703279),(1576,29058351118),(1577,792710509358342159),(1578,17531121683048928624328710),(1579,1071959527463968938),(1580,1071959527463968941),(1581,130304208887976),(1582,1053939631262097546),(1583,1139547061408858292),(1584,842272098110234792),(1585,8892118868581959295122),(1586,824256600088977543),(1587,132506990272685),(1588,1135040155595251800),(1589,1085464278964977830),(1590,132506721845423),(1591,8892402597008086769806),(1592,136352328212647),(1593,8966189605742276296870),(1594,8966189605742343676070),(1595,130853629149353),(1596,995415378779332754),(1597,9335151511013455913098),(1599,71937949244090909535092874),(1600,139104395583661),(1601,1139539913509036205),(1602,102816082665626),(1603,12550840490),(1605,1099011915781652655),(1606,1116978479696125980),(1607,1117012564556595289),(1608,5132051341428937266602425405735062),(1609,8818512056613516525702),(1610,1139543209359564969),(1611,73450730043779953600913542),(1612,8634076146023963771018),(1613,968374537145409671),(1614,8670987648018593210506),(1615,562999985562935343),(1616,8120926233),(1617,138554706436213),(1618,623991297499098549949783703596),(1619,109412029908191688335450154),(1620,9298248963432396005392),(1622,16175194339),(1623,8486321992267675230262),(1625,1139544862251368620),(1626,76473561182699992212930731),(1627,1139542659670909103),(1628,1071953480082858126),(1629,8781708649256550097071),(1630,1071985916481233065),(1631,9003105602539030462620),(1632,139104328958133),(1633,67103352950441142543122578),(1634,8781442908838773792903),(1635,788210208870621318),(1636,96217066512527),(1637,6494042137350181625991),(1638,1071953480082710663),(1639,1085496714558021774),(1640,1085496717980590253),(1641,1067475718978773158),(1643,1071985366658310313),(1644,9297996768450802548794),(1645,111225640025577860217970735),(1646,139104396075228),(1647,1121528814205984944),(1648,914332989407846546),(1649,9150670557825929183400),(1650,139104932954293),(1651,6174736449),(1652,1121528814339752105),(1653,1085498367650685097),(1655,8191345281055680061597),(1656,16108036313),(1657,11585037196439035723823),(1658,13355929156955920621615),(1659,16913465473),(1660,1139544861982654621),(1661,532528),(1662,136353804386393),(1663,14362026009),(1664,134704335896755),(1665,14362542169),(1666,8597218688323234226386),(1667,1071953480082833547),(1668,15772401839),(1670,15503966383),(1671,1085473625149415592),(1672,106114953126033),(1674,1441220608355999797),(1676,21475369020),(1677,16175055023),(1678,68727597858920),(1679,9298276039463032750258),(1680,73146875099735434166681735),(1681,563013731270271005),(1682,999919524135018579),(1683,13208386729564038815782),(1684,71939831077705953421156518),(1686,12953510060),(1687,69521425955105635021537414),(1688,72846562335905072721289382),(1689,132506990280879),(1690,74962256325246109491724454),(1691,1135024762164027481),(1692,71939794188743396533059756),(1693,824254950284607626),(1694,76171182144862937689718954),(1697,9298249001915302977622),(1698,74962293218707315789004952),(1699,1139543212849234093),(1701,981870491076845706),(1703,8191345281054136311891),(1704,102815746875531),(1706,132502896615595),(1707,1035898291160490072),(1708,130857722839184),(1709,132506990764208),(1710,9298276039463032807607),(1711,139104395952301),(1712,626470506440751849264479862956),(1713,76473450479738993033724076),(1714,130304678707373),(1715,842273747646120104),(1716,13872528070710125273191),(1717,129205167063215),(1718,1094498966211616915),(1719,1099011914909573335),(1720,1080995317913796655),(1721,8191345281055143190685),(1722,8670969634171383144587),(1724,8154424767462272884882),(1725,8670987630975357599883),(1726,76473708765688922161709233),(1727,76171182144862937689759914),(1728,601692661014597148005957599258),(1729,1085498367583584425),(1730,1085498367583723689),(1731,71939166783244619765596315),(1732,70376865103959),(1734,136901480054956),(1735,16711606444),(1736,15503966254),(1737,102816082665619),(1738,106115154477228),(1739,106114483200145),(1740,126456051392551),(1741,119857236893723),(1742,1288149350664855566),(1743,75264524642109965081100456),(1744,1089954680828477532),(1745,66498447125093785481150608),(1746,837755298705260571),(1747,2031745),(1748,1630433370859986986),(1749,9150620988537844391975),(1750,1085495069049110694),(1751,1094495120403939478),(1752,1085466478122492072),(1753,170430141227046),(1754,8781447412438468468878),(1755,1139544311555645621),(1756,11806492730053185994799),(1757,842273747645841542),(1758,118207768879242),(1759,1292601818639646749),(1760,74962256293718160435437736),(1761,222654258888719),(1762,1080969475564880044),(1763,109412398870107956040917039),(1764,106114617442449),(1765,1441222253865148433),(1766,1135013220580466781),(1767,1572993),(1768,16711516313),(1769,1099011913835569335),(1770,8191327264458147258515),(1771,8744797145060078903469),(1772,74962256325246109491724327),(1773,157240632500238),(1774,157233317101585),(1775,8486466127797655748697),(1776,3099377292146630787089),(1777,222659493994568),(1778,222658688614472),(1779,235851351547918),(1780,601710797078850408706309669009),(1783,224308761436232),(1784,8781708649257690808459),(1785,10847144907794660253719),(1786,1058466322579603590),(1787,102816284008587),(1788,842259452384067718),(1789,1094495120135913672),(1791,4169342502613838889009),(1792,1914089222441812010),(1793,8523413698179507732623),(1794,1094503914618151065),(1795,213858971246598),(1796,132503232192687),(1797,16175054894),(1798,1085498367852011693),(1799,1059715361652860161445872222223),(1800,8966135553199758000274),(1801,1035927981732978822),(1802,106114617417881),(1803,1071953480082833423),(1804,213858702778378),(1805,133603213615258),(1806,9335137998015349260457),(1807,14631256091),(1808,1558295504352665629),(1809,139104933011676),(1810,4722884429816101527578),(1811,16980345013),(1812,1693419988130340967),(1813,891425031574052344718489354278),(1814,1121528814138876109),(1816,1085498366912831664),(1817,1396146124410445865),(1818,136902151078056),(1819,767614100285683728870908674075),(1821,170434436194342),(1822,139104396075184),(1823,532540),(1824,8195009592078595304595239553302568),(1825,139104597270728),(1826,950361788171845811),(1827,4206317070396749398031),(1828,1918673077040220094479),(1829,73451025250240728497700998),(1830,37782363281649782474809391),(1831,132503232192657),(1832,16980476085),(1833,13651108587333000773682),(1834,1139547611030438069),(1835,1139543212647915689),(1837,1010267275345448851108805279782),(1838,1085498367919128745),(1839,2398310943704054120463),(1840,13872496542763753201729),(1841,47832447205402),(1842,1020159311159652016200616706113),(1843,16644243545),(1844,842267148361449518),(1845,842269347921674374),(1846,1062978719843737770),(1847,4722848401019082498074),(1848,9187564047073665196177),(1849,131957099831405),(1850,12214525975),(1851,139101979648157),(1852,2064513),(1853,1121530462130831532),(1854,16912711773),(1855,9335174031209408135340),(1856,1121528814339891369),(1857,106114953125934),(1858,70374851715098),(1859,10469744731),(1860,995398333932773533),(1861,9335169514413695025309),(1862,139104060399773),(1863,1139543211641569480),(1864,1139543211104600221),(1865,3099395317540994605066),(1866,224306613936200),(1867,106115154428032),(1868,1135035763588415581),(1869,100616858042521),(1870,12282331289),(1871,134702188167317),(1872,842273746907775115),(1873,981870491076804751),(1874,200662080110598),(1875,9335137991414856876177),(1876,132506990665904),(1877,131954348761245),(1878,4612231017210392879133),(1879,70376865300567),(1880,596759038655937027062621462574),(1881,73148055830957293189120047),(1882,1099011914909302966),(1883,119857237680263),(1884,157242377297934),(1885,119859250946183),(1886,837769592356388891),(1887,70377133318203),(1888,16912957505),(1889,9003105606937009897652),(1890,1139547611097522381),(1891,1396214294466838550),(1892,11437823592292419944470),(1893,1139540463063883979),(1894,1135012665321259072),(1895,1558304301049856011),(1896,1117015313335664729),(1899,98967926169768),(1900,128105185681579),(1901,1288149352678916110),(1902,108203104088588605979025455),(1903,1966209),(1904,1585405615890194520),(1905,1135043455740772441),(1906,8966090515553142882451),(1907,1135026963334824024),(1908,16913399937),(1909,1139544862251368629),(1912,15385719534956392972348),(1913,136349643440220),(1914,138554573144173),(1915,911200040096166672033479721008),(1916,114857251103395483231158332),(1917,7707939646129764596837884078243900),(1919,157242646298646),(1920,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570664,get4 s2570664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235c228835d1175 0x1d8c36a80070c4e 0x11543bf87331122 0x207c22d881b08d2) (w 0x2024313808f1aae 0x23e5da822501c6 0x7f62d081fd1be1 0x23e455808f01a1)) (q (w 0x1b543b187331175 0x20ea45dc8910efe 0x2c46bd89d51856 0x251c522819309be) (w 0x113422883d306ba 0x115422d8b8b1036 0x1dfc38c873312c6 0x48c0a3881f117a))) (q (q (w 0x11441ae88ba8163 0x115422d881b1716 0x2c4404881f12c6 0x22ac068862701c6) (w 0x23e0478123000e 0x2cd2058c3ed0bb5 0x179442b40d18202 0x4045be884f08a2)) (q (w 0x115422d881b0012 0x207c3bf873312c6 0x22ee047860b0bcb 0x24a4007867f01e9) (w 0x1f147428be91436 0x3d645e86711056 0x11a42308465089a 0xb1c4b1845508b6)))) (q (q (q (w 0x255e6c4882c8cff 0x12bc4ab8c930c89 0x4ec33f88390f92 0x30c0578123028a) (w 0x22ac04780090196 0x23e04785e51176 0x1d9a057c4c7093d 0x34645e088a10656)) (q (w 0xf422f2c8910daa 0x23c4114085810a 0x2dc4d6408f904e 0x19fe1558b4687a3) (w 0x1c644fb86a70915 0x168445a46a7917a 0x286c06f86a68ecf 0x30c06489cc9157))) (q (q (w 0x22ee2128168916b 0xc84161860900be 0x3b8425386390646 0x255e448872113ee) (w 0xffc1ab84151a5d 0x22ee45d8608882b 0x3acc22d8e8713ed 0x272e5468bb50fb2)) (q (w 0x1374334835f1d29 0x2e6407880ed1736 0x203c40a880b08b6 0x1b8a57fc7270e1a) (w 0x2e6c07880ed06be 0x15c42aa4b1f9732 0xc8c31d848503b6 0x217c42883d502e6))))) (q (q (q (q (w 0x1d0c3868671163e 0x12a425386f50efa 0x22f439384dd0956 0x3b41bb86e290a3) (w 0x21245cc8b9b01e2 0x12ac254870d10a2 0x212645e872709ba 0x18ec428c1db17d5)) (q (w 0x20bc41b84e10646 0x129c424882d1066 0x22f439384dd0dea 0x1aea41bc77d0e86) (w 0x28b42e483e30762 0x34dc6a183391536 0x1dfc3ac877d1df6 0x1aee41988910ee2))) (q (q (w 0xc8c0c6885118bd 0x12b435d48499d42 0x20bc27088491a6e 0x1184232882d1066) (w 0x1d0c57f883708b6 0xb1c3ec88bd0efa 0x38c083804b0612 0x5dc054404b951a)) (q (w 0x272c579804a820f 0x7a43e7404b903a 0x1154234812b040e 0x1d6474389f71156) (w 0x1dfc27e87cb0e66 0x60c09042078fb2 0x31345da820689fb 0x138442447cb8096)))) (q (q (q (w 0x205440888190f9f 0x21244144837901e 0x21263be874309c2 0x1cc0c688bb0c71) (w 0x3a643cc818d9d42 0x6343ce48bb894e 0x6343cb49cb90be 0x22ec4e58849109a)) (q (w 0x1bd42538837046a 0x1f643be874313ee 0x189c59d418d81c6 0x20de23488370f52) (w 0x138441a80ff1ccd 0x11543bf87590e66 0x21542f18212906b 0x1dc42d388351d32))) (q (q (w 0x20d623284611122 0x1f3c3cc81070f65 0x19414f8c5f0b66 0x1914191832100be) (w 0x11a43be8743106a 0x105c0b44107846a 0x3fc22683ff0836 0x1e743db807380e6)) (q (w 0x1cc3cb45b3800e 0x8d42d9810710de 0x63422a8469106e 0x1dfc3be87590e86) (w 0x1c04780e30fb2 0x1ea2039c7cb0096 0x203c40a881103d2 0x90c0d28db0820f)))))) (q (q (q (q (q (w 0x37c4a68083048e 0xd5c1b8418d8b3a 0x634226845107fe 0x1c047895708aa) (w 0x1cc0fc831d0096 0x2cec3d4404b8f96 0xf4053407388d2 0x23c531804a831b)) (q (w 0x3ab2025c81d151a 0x7a642187c71356 0x20b441784e10d75 0x27dc22d846108ca) (w 0xa9c004431d9356 0x16ce1ee8e52854f 0x2062025c04b0c15 0xd1a35dc81513ea))) (q (q (w 0x217c652834b041e 0x228444a86d50956 0x1aec44889f70dea 0x1e661ea88c68d77) (w 0x1e8a3e5c0df0ac5 0x10545fd47a381be 0x1f3e531808e882b 0x1fda1eac3d50871)) (q (w 0x206c45e86710f32 0x215221cc81f0fb2 0x12144d2479994ae 0x121625381e31472) (w 0x12ac25485e51031 0x20be2428820905b 0x20b43e589cd050e 0x1d0c37a89f70fee)))) (q (q (q (w 0x38c02587d90efa 0x1ba45e1834a8f97 0x34544fd8391105b 0x1a9a1c8c8910daa) (w 0x12b43cc46a7826e 0x1e6632086730d4e 0x1fdc3cc882f0d4d 0x10e433c89cd050e)) (q (w 0x1df43a188bd0ce2 0x121221cc04b0fb2 0x1e8c42689cd050e 0x27dc3e587fd108a) (w 0x1df43a184390dea 0xd6a21cc04b0fb2 0x136c353448594e2 0x23c68d84388f33))) (q (q (w 0x201c2538cdc8873 0x20b23d1c6f513ee 0x1b5468a89fb0756 0x1f2e23284611122) (w 0x1f2c403857f1379 0x19e4427845107a6 0x19c43d184550ff2 0x23c2cc87f5117a)) (q (w 0x1a9a3d1c0e30fb2 0x12b445e86710cf2 0x1e8c37a845b1036 0x1a9e414804b0872) (w 0x129c4cb8a0911c5 0x1e8e3bf89f71102 0x19e42288acf06e1 0x19c422a845b1036))))) (q (q (q (q (w 0x1a9c2bf88bd0f46 0x12c21c808f0b32 0x358a025c4391a12 0x69412044399516) (w 0x319a353c59d04da 0x12c40e47a38b06 0x1b2c2328e4c8097 0xcbc4fa874b1a2a)) (q (w 0xfa23e5c8910daa 0x93c5e18a7d0dda 0x27dc3a584b31a2a 0x1c3444886d508b6) (w 0x178475743e9917a 0xfa4421882d8c72 0x16fc3fd89f7094e 0x203440d8e0b08b6))) (q (q (w 0x1b40038c22905f 0x20de5da860a906b 0x2cbc3e084a71a9d 0x1384424ca2713ee) (w 0x38c40a880f1022 0xf4c279842e9177 0x1d8c3868cef0c26 0x22f442487c1094e)) (q (w 0x202c51389f71122 0x166457188150bc6 0x203c025808f1176 0x212607188150bc6) (w 0x298c4078b311021 0x1ea407f844d07a6 0x115422d84691016 0x205440c85e31092)))) (q (q (q (w 0xc8a424c08f01c6 0x1dd400488bb80da 0x27dc253849f0942 0x20d419149578096) (w 0x9fc0c6460b8c16 0x6443ce8da1031b 0x32a40c68ee28f3b 0x1e742e5865d0322)) (q (w 0x12841e984a7046a 0x194143829f094a 0xc840f9806d00be 0x1dfc3ac808f0646) (w 0xa9c025884912ae 0x20dc02587d90c16 0x138417487b280bf 0x2a2c1438d670b9a))) (q (q (w 0x1963bf87590642 0x2094032863110dd 0x298c23484a507a6 0x255c30582a71176) (w 0x346c047805f0096 0xfd4004405f811e 0x2044217839f1036 0xf4c59784e109e6)) (q (w 0x184c253849f0942 0x22443b185e313ee 0x206403988bd0e1a 0x203c3bf8759102a) (w 0xd1468a8e4c80cb 0x1ffa039c7fd109a 0xcbc3fe88031826 0x2dda0c6c8310c5e))))))) (q (q (q (q (q (q (w 0x3fc59784510c22 0x217c42a87bb09c2 0xf4c253818d109a 0x1b5422a84a50942) (w 0x1d6439988910ee2 0x1f2c3ff44f38efe 0x200a2e3c5c709c2 0x171c039460b9d7e)) (q (w 0x1194418818d0c16 0x1d6444887710daa 0x268c42a40738efe 0x636426885f155e) (w 0x3fc365832f0f4d 0xf4c24f884f094e 0xe3c0c6860b00e6 0x11a43be874309e6))) (q (q (w 0x12920c6c45b1036 0x116c40d89331bea 0x20c431544f388aa 0x129c41487710daa) (w 0x16642b384a10ae2 0x634004839f1122 0x115422d881b1266 0x1943ec84ed18d2)) (q (w 0x38c047804b00be 0x1fda032c08f1a36 0x1b412182490e96 0x30320c6c59d00ce) (w 0x268403245c78ede 0x3fc46b886e8c17 0x11544998009181a 0x213c26381488c23)))) (q (q (q (w 0x18c622d881b093e 0x116c23486111035 0x12c032805f0c16 0x12f202fc08f1a36) (w 0x275c00440658252 0x20241f487f68c17 0x1f6440d84811052 0x20a40c6880887d3)) (q (w 0x38c047860b0012 0xfe41f9860b07d2 0x16fc071849f0942 0x29820c6c04b00be) (w 0x13cc0a484eb0982 0x19c440d83f3089a 0x27dc45e845508b6 0x129c025805f151a))) (q (q (w 0x1b4c31c4149831a 0xfcc416881a831b 0x12c02f8149093e 0x206c1f9863087d3) (w 0x22f44fb867108b6 0x52454683e9094e 0xe32025c04b00be 0x1132020c53b0082)) (q (w 0x115422d8eb31716 0x4fc4d587d913ee 0x4ec773405f8246 0xc7441941498012) (w 0x116c47f880b1056 0x38c16382a70292 0x20fa0a4c3090096 0x1004103880d03d2))))) (q (q (q (q (w 0x524003813f00be 0x206a02fc04b01c6 0x52622d884f0cf2 0x1aec41f89f51085) (w 0x206c33c85c683d3 0x19c40f4845b0292 0x346c071805f117a 0x12ec3e0405f811e)) (q (w 0x50447a41499032 0x5244a2834683d3 0x224466c89f70daa 0x1d4c0f48009027a) (w 0x20441c087c08293 0x2e92103c7f51032 0x1cc4038aaf128a 0x9241a54073840e))) (q (q (w 0x1f642ce81071542 0x1d6442783d300e6 0x1dfc5c586d50e66 0x11a422a81231122) (w 0x38c034845b1036 0x116c40d89330282 0x206c499800908aa 0x1d4c0a4845508b6)) (q (w 0x12c04780e300be 0x2e2c20a405f8f9e 0x17e4d0805e80e7 0x286c38c80b70915) (w 0x1f1445e80f5095e 0x4fc03980f59056 0x12c09182c70012 0x1194230846908b6)))) (q (q (q (w 0x113407a407380be 0x1cc06180cb0276 0x11540258123058e 0x1194230846908b6) (w 0x17e025875300be 0x368a039c59d1399 0x2e2c60640f5830a 0x12c45a8d1b0246)) (q (w 0x17e0478d1b00be 0x24083c069116d 0x17c02589f10196 0xf54426414989d6) (w 0x190434a86f51612 0x1f6441789f7094e 0x38c68d881b08b6 0x81e0a4805f011e))) (q (q (w 0x201c42684a90bc9 0x3a1437a89f71d9a 0x6345fd431d8246 0x27dc2538b8b139a) (w 0x52440e831d0246 0xc7610380e30096 0x1a5433c87990fed 0x52440e82070c82)) (q (w 0x5260478d1b063a 0x22103c0c91ad9 0x1ca0f4c45b03d2 0xf4c21880df031a) (w 0x129c004806b093a 0x116c3bf89f70e16 0x23c025814903d2 0x1ea2039c81b0c8a)))))) (q (q (q (q (q (w 0x11a43d38c8d15ee 0x16f407f824913ee 0x12fc31989bb070e 0x12743c684a70986) (w 0x27c4004806b0282 0x38c03983f31ade 0x13ac0a48207011e 0x12e3e7804b00be)) (q (w 0xf5a02fc9dd0999 0x12c413407387c2 0x1b1c197890a8283 0x63636e83468293) (w 0x91412381cf18c1 0xc76016845083d3 0xc9a1c0c00517e9 0x17f405843d583f2))) (q (q (w 0x249c48d81908163 0xf8606d816887af 0xaac1f4c3f70bbd 0x12ee0808bfc8803) (w 0x2bd21cdc39b0939 0x2a3a279c3590776 0x171e277800913ca 0x159a1cdc39b13f9)) (q (w 0x218a2f2c3b9077e 0x27242ec460b9816 0x14b4528461193be 0x36b40e48ce88c63) (w 0x177233ccd9f0a5a 0x28ea2eec4170842 0x1dec3f646bb8afe 0x1b4e3f987eb0f7a)))) (q (q (q (w 0x1d4e327864710b5 0x122c16bc2d71075 0x1dbe492893d1052 0x1dee013802308a1) (w 0x1b5a3c6c3370f85 0x192442c476f8ede 0x4dc24547998c8e 0x1c5643b87150f3b)) (q (w 0x208440e88c10f21 0x203419782d68f4f 0x1c4e389834a8f53 0x21aa3e2c9931b01) (w 0x13323e5c34701ca 0x294a3e7c35506ae 0x4dc3e247ff8bf6 0x200e19789db094e))) (q (q (w 0x22405c19d122d 0x17a415c0930556 0x17e08584e9077e 0x38fa401c8031011) (w 0x200c406882d865e 0x4dc47b879c9007 0x11844d6879c905f 0x3a1449e80eb06fa)) (q (w 0x4dc3be8a250dea 0x1f8c0188eb09063 0x16fc21488271062 0x20ce25383090b36) (w 0xf4c396c72d0f39 0x13ac4ee8a61106b 0x1f62419c4a71066 0x92414082710f4e))))) (q (q (q (q (w 0x1d3c32188aa8f4f 0x133409b84a70f4e 0x20cc54384eb13ba 0x21ca3d3c64b1006) (w 0x3a141cb4803877e 0xa1c51c805b0dea 0x105c2108a5d0bb6 0x1df4266893d0806)) (q (w 0x151c3e784a71006 0x16e3d3805f026e 0xe5e1dc8a830e9d 0x1e745bd8405154d) (w 0x24f4492833506fa 0x1df43e286f51d0a 0x183c2d381370b7e 0x1e9c2a384a700b6))) (q (q (w 0x314515405b8c96 0xbe45ed4403800a 0xefc140817b0b7a 0x16c40e47a78782) (w 0x25f43e2405b9052 0x1e643e2c4a7026e 0x1dcc3d4483380b6 0x16c3cc84a71066)) (q (w 0x10a441887e28f53 0x6cc49382409063 0x76c2d188310542 0x13ac67a86970fb2) (w 0xf4c2eb85db09be 0x209c51685e10f3a 0x16fc73988231042 0x1e643be8743127a)))) (q (q (q (w 0x20743d4805b094e 0x1ea61fb82ae8d2f 0x129c52083d30f39 0x17c3be893d0f9e) (w 0x20c602d87990d2e 0x64241bc1791de5 0xd3c54181cf1432 0x12341e9838f106e)) (q (w 0x24f426884a70916 0x190c09b87990efa 0x16c34b88331062 0x3143824697903a) (w 0x192432688129063 0x1f1602d87c51067 0x1a3441bc6c71215 0x189428085d69077))) (q (q (w 0xbc47558190907f 0x16c268884985ee 0x1ea202dc6970f8a 0xb9c2eb85d905e2) (w 0x1ea641f844a8d2f 0x218202dc05b1039 0x16c41447538ea6 0x16c325844080b7)) (q (w 0x1f1632589f680b7 0x207202dc05b1051 0xda4462484f8e2a 0x217e64789f690ab) (w 0x218e40e8e210f85 0x177a435c6330b69 0x21be2268bf7018a 0x1f0c4d680b7141d)))))))) (q (q (q (q (q (q (q (w 0x1374742837d080a 0x24f433887270f3a 0x21ce09b877d117a 0x10a44a185bf094e) (w 0x17446eb8636916b 0x6cc6e0819105b6 0x5416f80ff05d2 0x230648781709177)) (q (w 0x24f423083d10f39 0x1df42b189f71d0a 0x209c55f813706ea 0x16c2df84a70852) (w 0xf4645a89430612 0x22d606a80f90241 0x1c521e8c3d11039 0x2ac43ce471581be))) (q (q (w 0xefc56a84ce918b 0x2dc2085c10b09d2 0x2cdc3ce48d786aa 0x22f4512871901be) (w 0x242e2ff819091ef 0x218e45e871910c5 0x1ea4487c4171821 0x16c1e885f70f53)) (q (w 0x13ac56a8c10922f 0xf442fb89171237 0xfdc382491780b6 0x30742758d050bb2) (w 0xc2448b8abf0a66 0x16c1e885f70c4a 0x105c2fb8c108e0b 0x195432c8812922f)))) (q (q (q (w 0x307438a881c8cab 0x34141e98917157e 0x18942538705148e 0x1c1602d83d10bee) (w 0x1c56222883111cd 0x243c418c83f089d 0x246c18487150bee 0x19bc627490f8bee)) (q (w 0x19545108823187e 0x9d412085710fb2 0xafc0c888dd0c6e 0x13ac2ec8eb505a6) (w 0x243c55f85370a66 0x189428d89df0612 0x190c02d83d10bee 0x15fc5ad466f8e0a))) (q (q (w 0x17dc46b810b0a82 0x195447b881c8e0b 0x1c1455f85370706 0xf442fb86250cde) (w 0x38a1e8c05b094e 0x29d448d46559b4e 0x3e4157466f80b6 0x412382c44d0bb6)) (q (w 0xac2ed8705018a 0x1cb440e4705889a 0x243e1e9894f11ef 0x1c1677583090e0a) (w 0x175c30cc61909d5 0x38a48bc35706aa 0x19bc382891b929e 0x19be1e8805b094e))))) (q (q (q (q (w 0x129c382cda711ed 0x16c55f891707a6 0x75c2de466f8cde 0x141c2da48f799c6) (w 0x112c520886f0a02 0x1c161e98704922f 0x19bc31984a7122e 0x245e46b830900b6)) (q (w 0x16f468283d3109d 0x324406f819104ee 0x129c48b8a7505c6 0x19bc2ff863307a2) (w 0xc2425c484f80b6 0x12e622680df129e 0x253c25c83d310c5 0x186443744b9909e))) (q (q (w 0x17f418484a70e0a 0x19bc02d84b90996 0x302225cc3d10caa 0xd9c56284510052) (w 0x218a30cc59f09d2 0x42c52083d3129e 0x16c25c8a6311ae 0x2bbc575835a8cab)) (q (w 0x207a337c57f0b32 0x1ccc4138823148a 0x21bc1ae84df0efe 0x19bc4a783090896) (w 0x132c264835b0c32 0x12e402d8d090caa 0x132c264866f121e 0x16c25c84a70caa)))) (q (q (q (w 0x38c531894e8c33 0x38e1e884b90c32 0x10a46d388731039 0x1e7225cc5bf094e) (w 0x176c39083d311e6 0x5e42ff82bf1596 0x351c1a78c950322 0x38c32184a704e2)) (q (w 0xc2402d83d10972 0x282c31985da8c33 0xa408281b9018a 0x14bc1b3844f0a2e) (w 0x113a32ac0150c86 0x177c31980c5159e 0x195427585d717ee 0x186441a8643157e))) (q (q (w 0x38c1e8805b094e 0x20746d383090972 0x19564a78aca8c33 0x19be0bc891d1255) (w 0x253c44887210caa 0x5460d89d08e0b 0x129c30c809f0e0a 0x16c1e884b901c6)) (q (w 0x9f413b890a8c33 0x1c162bf8e3d0c6e 0x253c25388970ca9 0x195602d87051c2a) (w 0x5441ac94f1de5 0x16c38284a70caa 0x38c1e884b90c32 0x195651087d88c33)))))) (q (q (q (q (q (w 0xb8c13882dd0e21 0x1f641a18a208e0b 0xf4432186190e0a 0x1c166d3805b01c6) (w 0x1954388c26f1309 0xf4430c84b90686 0x38e0718705129e 0x105c2258715089d)) (q (w 0xefc299850106b6 0x6443798b5b09d6 0x18944ef869705e2 0xc241e880e30bee) (w 0x339c40440e380b6 0x12e6461881287a3 0x11066d3844101c5 0x16c2fb841d1821))) (q (q (w 0x16c55f80e30882 0x16e071844108e2 0x24fc43086531031 0x11064668a1681c7) (w 0x20a230ccd990595 0x16c3fb46558d12 0x275418e8ad68d13 0x1a5e09189f8863b)) (q (w 0x1d4a382cab30f85 0x36fc3b447158f32 0x1d4e3fd88070f7e 0x36e23b4c1070295) (w 0x1924315468b8d16 0x1dc43ccce731046 0x6743c5484f91e6 0xa94630478b8f2e)))) (q (q (q (w 0x56c74483230f2f 0xf7c29887f710c7 0x3754661486f8b36 0x225e2cd8d8290e7) (w 0x2ba2461caf11739 0x399c1e8490b81fa 0x11842328de087a3 0x1bd419c833b04ba)) (q (w 0x209c3c88785175e 0x1c4a3c2c80904bb 0xf4c122848b0492 0x3f4090844f0036) (w 0x574004836b036a 0x129c091813f0276 0xc8c3cb83208277 0x20a44ed878482bb))) (q (q (w 0x5723c2ca870e27 0x4ec3cbc8c3198a 0x20241e886f508aa 0x4ee4ed84a71052) (w 0x230a487c1b5178d 0x9cc48788c391fe 0x1344344859b0f0a 0x4c40ab4785903a)) (q (w 0xce445583911776 0x2ebc00a846108ca 0x20841e889f71c7e 0x1f642df8429104e) (w 0xe461e98a5882af 0x55a48bc4611359 0x2024253878513b6 0x40c4ea47859052))))) (q (q (q (q (w 0x1a46fc492b836e 0x1e12499c8b7151a 0x13323c2c81d150e 0x27742ce87cf17ce) (w 0x202249fc78509d6 0x55e071882902ae 0x1d3a49fc4a7127e 0x1a245f084cd1c12)) (q (w 0x1e1427589dd0b3a 0x4c14e4957927e 0x153427f880b1c6e 0x29041e989fb0a92) (w 0x11541be8b7b16aa 0x1b543368733120e 0x1e0445589f7124a 0x2d843be88910efe))) (q (q (w 0x208440f87e31b32 0x16fc4ed88291012 0x20222a4c7d90c1e 0x16e4124854d99f6) (w 0x16c25385490c86 0x13341df83a90f9e 0x1e1427589dd127e 0x40c499454992ae)) (q (w 0x187c1ef8643063a 0x15241548a17167e 0x134449f89570d12 0xf7e40e878509d6) (w 0x36140c8886f1239 0x27742ed84eb057e 0x1d3c26684170842 0x152602d82710b3a)))) (q (q (q (w 0x1e161db82a50321 0x1afc0ad8a8d0609 0x361453a80150f0a 0x22cc245486f8b36) (w 0x1df43c0893d120e 0x92414087d9186e 0x33dc26683bf11ee 0x277453083d30f9e)) (q (w 0x129c344886f09d6 0xa0626883df0a92 0x21be3f18c390f55 0x1f6473c88ab986e) (w 0x277426687a705f2 0xa042a48a8709d6 0xa0417383df09a2 0x208a140c81d07be))) (q (q (w 0xf7e404882708d6 0x2ebc0bb82490275 0x202441383d104ba 0x168c07184a71052) (w 0x129c0ab40e38fee 0x38e02d84d101c6 0x2cb209dc44513a9 0x154c19d825f0726)) (q (w 0x2d541a3834b141a 0x1cac39086df0e82 0x2084739882309ba 0x9764ed88291012) (w 0x8c29a8c61048d 0xdac0da844f0a2e 0x15265ab88c30b46 0x20a44108e730aa5))))))) (q (q (q (q (q (q (w 0x122c38b87450f4f 0xc8418f812303b6 0x15241e985d509be 0x115412e4549894e) (w 0x1fdc11284df0a92 0x6d428c425d894e 0x230c2a4c5a306d6 0xa0402d87f704ba)) (q (w 0x30fa12ec4d101c6 0x1c5e404882315be 0x11544ed84a70fb2 0xa0412e8a77127f) (w 0x25f647f832092af 0x119c36b892516f5 0x208c3d58717187e 0x276c41488091ce6))) (q (q (w 0x1c6c61b8c509327 0x48c0ad848b014a 0x63c17e40a5894e 0x294190471b93be) (w 0x2ba43bd801d014b 0x115438b401d8fb2 0x25f43ec801d0e2f 0x105c2ea84cd0782)) (q (w 0x1fdc4ed895707a6 0x16c14084d104ba 0x1c5c418401d894e 0xc8408285d50ba2) (w 0x276c49988ff17ae 0x1e2461b863e8ef7 0x145c29a82fc92af 0x190c5ab844f0052)))) (q (q (q (w 0x16c3fb892b06d6 0x1c6c1db497d802a 0x544be85d50b9e 0x1c5c02d87f71256) (w 0x7400a87d90ef6 0x38c12e87f713b6 0x129c02d828109a2 0x240f98dd0803b)) (q (w 0x26ca38dcbd70646 0x23fc38d468b8d16 0x183c2df89931216 0x1fdc1d484a70fb2) (w 0x1dee4a881908e37 0x292485c8ff1739 0x7c22783d30ba6 0x2fe428c86110052))) (q (q (w 0x1f643fb836b1256 0x54380877b1216 0x2f841e0871b0c86 0xaa459f40298fee) (w 0x133449f8028814b 0x38c12e801d13ba 0x207414084d100b6 0x145c0eb8544803b)) (q (w 0x1fdc461836b036a 0x29e43d340298b46 0x137c12ec71501c7 0x2ef22a2c32303b6) (w 0x1cbc2458e370336 0x139449e866d120e 0x9743be877f0f02 0x29841e987150fc6))))) (q (q (q (q (w 0x16fc253854513ba 0xa1c19181db09e2 0x24cc3ec88ff0642 0xa043e780290fee) (w 0x11fa12ec4d100b6 0xac229841d01fa 0x129c38a86968a8b 0x1f3c1b5854507a6)) (q (w 0xd3c0bc83028a8b 0x80c152818b042e 0xc2a283230642 0xa402d87f71256) (w 0xa0400e84d10f9e 0x1e122a2c25d00b6 0x1a5e1a781cf060a 0x56c19183050405))) (q (q (w 0x24ac2a280150d2e 0xa43fb825d0006 0xa04268805b0f9e 0x2a62014c81d003a) (w 0x2124014425d88fa 0x7614084d1003a 0x1c4c0bb809314b5 0x1fdc25388c307a2)) (q (w 0x13341e0805b09a2 0x55c00e84eb13ba 0xbd45654029894e 0x1c84245812302ba) (w 0x1c543be8891127a 0x366471b87e282af 0xc840ed82870a8b 0x241c24581230646)))) (q (q (q (w 0x1dfc3c0893d0cda 0x55c22087d90efa 0x16c25387f70052 0x29841e982810e2a) (w 0x207400e84eb13ba 0x20cc62488188053 0xf2c5bd89f682af 0x39cc411877d124a)) (q (w 0x15020abc1571052 0x55a34bca410ba6 0xa430785bf094e 0x13ac4ee84cd0752) (w 0xd3a00ec281003a 0x212400e415782b6 0x76014828109a2 0x2ebc014c24918ad))) (q (q (w 0xefc1dc89368503 0x209c14088088e27 0xa044938c568503 0x105c21085db054a) (w 0x7ec2d08713099a 0x2902140c689003a 0x298238ac417083a 0x122c18f83d30aca)) (q (w 0x1c6e25383210246 0xa1c3bf866d0c31 0x24f4322871b0fb2 0x1c5467b87e30efa) (w 0x7402f87cf0d12 0x541e846198502 0x1e1661b822e8e37 0x186400a84a71de5)))))) (q (q (q (q (q (w 0x3a6a30cccf70502 0xc744ea847f0356 0x15ac0ff82a713ca 0x159445b42a7867e) (w 0xefc1dc82a71067 0x1f3c38a84cd0882 0x374a153c01d00be 0x255a220c4170842)) (q (w 0x9454682850246 0x11140ed8ad713aa 0x1f64401833f0ad6 0x134415386431d12) (w 0xee41e083bf0f9e 0x11044668dd3099a 0x1e6c154801d00be 0x7434482810c32))) (q (q (w 0x366412a8c168503 0xa9e0ed88091046 0x29042a085cf0ada 0x6743f643c193b6) (w 0x1c5c1e04619908e 0xf063ec89db094e 0x1c5e52085cf0a81 0xefc1408a630781)) (q (w 0x133434487130772 0x743e7805f0e2a 0xc7c0fa8a968783 0x298c2a086970bf6) (w 0x115477489f68d2f 0x1a2453186971007 0x1f3c14084a70782 0x1a121e0c01d00be)))) (q (q (q (w 0xab4431819118c6 0x10845ab85db13be 0x133458a84170846 0x2e9a211c1fb0e26) (w 0x1a163d5864101ca 0x1a5e4ed87e31b32 0x10845ab89df05f9 0x1a5c3ec4849882e)) (q (w 0x1fdc2688423002a 0x74140805f0782 0x10842a0442380b6 0x1a5e3e784cd162a) (w 0x1c4c2b582a70fb1 0x108c34b83bf0772 0xa0402d89db0fee 0xf04321801d00be))) (q (q (w 0xcfc13e8e34854f 0x1afa211c3b90e9e 0x39ea35fcafb02b6 0x133420b842116ae) (w 0x2d5c50144218846 0x1afc21084371c62 0x17ec54b44218c86 0xcfc4fb84550a82)) (q (w 0x108477486970772 0xf0432182a70d12 0x1f3c14084d1094e 0xe5a153c01d00be) (w 0x15b21cbcd8f0b32 0x1c5c5be81030cee 0x20cc052431d863a 0xefc3e78645063a))))) (q (q (q (q (w 0x13341cb87130772 0xa0402f82a70882 0xcfc6c7405f803a 0x13341dc805f0c86) (w 0x7414086890882 0xd2a00ec81d054e 0x17e12a89d30db2 0x2b6a052c0e50f55)) (q (w 0xdf4230893d01d6 0x27dc3be8a1b1d0a 0x209c3e1812b0503 0x16fc21482a7903a) (w 0x232a18ec4a71286 0xc743f143979a0e 0x10a415387e2863b 0xf06085801c854f))) (q (q (w 0x14743f18d9900bd 0x17e4138823103e 0x208a014c0290695 0x1f64413846b14ea) (w 0x45c1a344219a1a 0x93c12586d50d86 0x36645d788910c82 0x16c68d87d9104e)) (q (w 0xc744a181530c4e 0x230a02dc01d0842 0x17c1e887d910aa 0x132c253805b1286) (w 0x7418e8689157e 0x16e40487e30842 0x5743cb853b1309 0xec1248123071a)))) (q (q (q (w 0xf445d7828108e6 0x10a440e88270fc6 0x230c1b489430b7e 0xc7402d8abf0c86) (w 0x1c6c253801d0d12 0xee404805b094e 0xc840fc8eb70011 0x16e1fb85d3063e)) (q (w 0x11fc493811d069d 0x36dc608805b1482 0x1914686896b0e2a 0x16e00e86890076) (w 0x23da02fc3051965 0x36dc26783bf14da 0x191427587150b4a 0x16fc1534117803a))) (q (q (w 0x16c08b8a75129e 0x235c344803b094e 0xc7c2e8863680b7 0xf9a08bc5650ab2) (w 0x11fa140c3f70ba6 0x7d41408a411206 0x30441df83b90ada 0x45c56a88d7099e)) (q (w 0x1a24322805b0782 0x3bca02dc01d0076 0xa9e25381179b4e 0xd3c481821711f9) (w 0x2afc153817910aa 0x1a2401d805b0996 0x14c4568405b803a 0x133c05882a50322))))))))) (q (q (q (q (q (q (q (q (w 0xc140bf834d0e9e 0x274413883b2863b 0x190c182831d069e 0x1a2401d84a7106a) (w 0x20d218ec05b003a 0xc742758ad5090a 0x235c321801d094e 0x3164481431d80b6)) (q (w 0xeca1e8c2710767 0x541e8809f124e 0x74344803b063a 0x240a18ec05b0c86) (w 0xa9c0bc8015123a 0xc7602d803b063a 0xc7c62b82a5124d 0x28aa1d9c64303f6))) (q (q (w 0x11fc75b83f71446 0x2c6058832107ce 0xace19182b30295 0xf462e8855f0c6d) (w 0x108656a85e5099d 0x267c68881d50565 0x27442e883d102fe 0x235c05882a5055a)) (q (w 0xecc00a86430842 0x74344803b0782 0x1a4a058c31d00b6 0x7ec18f8c57054a) (w 0x36dc2af8e508567 0xacc00a82a68767 0x190c18e80b116ca 0xec344801d00b6)))) (q (q (q (w 0x304420e88488077 0xec2fb868900b7 0x1c5460840b1803a 0x235c00e803b0bee) (w 0x17dc05884750f52 0x16a058c01d0076 0x87c62b405b8bee 0x277c0c881ed16b6)) (q (w 0x16c23a82f3002a 0x17dc34480b10c86 0x64202dc01d0076 0x3adc08240b196ba) (w 0x30442a084171062 0x316c1918be511ae 0x2c544ef82f105f2 0x16c5c98637077e))) (q (q (w 0x7401d85f70d12 0x2409f816080b7 0x307442a8113022a 0x190c62b80148227) (w 0x24e430882ad0226 0x9d45a684eb0442 0x189429985371966 0x2612089c5f7162a)) (q (w 0xc940ad815f17b6 0x2a4415282f31b8a 0x1d842c3855f0322 0x189429b853d0226) (w 0x2afc2fb84cb162a 0x9d40ab83228227 0x44c178899f18b6 0x2c5429e86250a6e))))) (q (q (q (q (w 0x16c2658b5b157e 0x74344803b0bee 0x10043b48a8c8077 0x44e3228cad00b7) (w 0x208c56582551709 0x2a3209fc9431012 0x55e0048107820e 0xec34481619256)) (q (w 0x169464d8156854f 0x44c32282a9054e 0x2fea089c03b0d12 0x3dc20085c70a0e) (w 0x14003897107ee 0x44e01d86450226 0xa9e1338e510321 0xa9c00a8e51060d))) (q (q (w 0x1d3c24285b50a62 0xa9e1df86430882 0x2e7454281010295 0x24ac45d8e51020e) (w 0xace22084cf077e 0xa9c15984eb00b5 0x7408988d7099e 0x16e01d86890882)) (q (w 0x80c4e1801510a9 0x22dc0838c9b06b6 0x110402d84cb1266 0xec00e86890552) (w 0x3a7409f87d880b7 0x110425384cf0e26 0x1a2402d8a631686 0x28c4ab41138076)))) (q (q (q (w 0x27546e2801f004a 0x57c08181db0fb2 0x24cc45b812302b6 0x298c0898d09151a) (w 0xec02d86891686 0x27540d58ad68147 0x39440ff819113ca 0xefc1dc87130ad6)) (q (w 0x2d0c220810b099e 0x42e321801d0076 0x38140d583b3060d 0x24cc45b810313aa) (w 0x16c34480a30216 0x113a02dc03b003a 0xb94275850b08fe 0xa040808401166a))) (q (q (w 0xaa460888d707ce 0x3a2444c40a38882 0xaa400e805b0146 0x1a243cd803b0d12) (w 0x58202dc03b00b6 0x28e2fb8dd307ee 0x28c2758b431b1d 0xec02d8689185e)) (q (w 0x328c413401d803a 0x326c08080088077 0x321c0c8405b85b6 0x42e08d88bc8147) (w 0x18c2089c70d0865 0x674357411b8b36 0x57e6cc82d0827f 0x6420b0c2771625)))))) (q (q (q (q (q (w 0x17e44ef41ab8ffe 0x206c62387e28503 0xace01281be854f 0xc766358bdf0485) (w 0xece0b888771b49 0x2a621e0c2f11655 0xf061e083d183da 0x10621c0c0230701)) (q (w 0x1baa20cca53058a 0xbf2210c46308ce 0x7c42774423858a 0x994487824106de) (w 0x1e40c044418b46 0x8840b4446b814e 0x132e0948172890b 0x12ea266c0e10cd1))) (q (q (w 0x16745e644bb89ae 0x101c05d86e2899f 0x15962cd838489a3 0x1592055c46b0155) (w 0x5ba235ca6b043e 0x1c2ca416f917e 0x16560f18a388adb 0x2c222e3c3cb1bc9)) (q (w 0x95c43245e58ca6 0x161c7658a828c63 0x24454946778c86 0x1a4e13389848d13) (w 0x31c64c469784ca 0x178c40c40c7828a 0x1afe0d985188d5f 0x1362389c3dd13f1)))) (q (q (q (w 0x14e45994717828a 0x10ca3a7c6430e37 0xa1c1ae82cd121a 0x1c345cd47618a2e) (w 0x1e5e1ee848e8ed3 0x15f23cdc26d0fb1 0xee41d147a99d4a 0x1ffe66781908f9f)) (q (w 0x20c61338c07099d 0xb4241acc871655 0x341431248498526 0x218e5d085bc90ab) (w 0x166c5258b3d09dd 0x642432c5391282 0x294c301886508d6 0x1ff448c87de90cb))) (q (q (w 0xf7424547db8fb6 0x10ec1d987fa9133 0xbac17080b08767 0x33447388a008163) (w 0x65c60b443b8b32 0x155c1d685f3049e 0x1df43a181e319ea 0x65c64087d8832f)) (q (w 0x208427085c9051a 0x189c3bf87590876 0x31620cbc2090b4e 0x218a104c59d04ce) (w 0x8d43c882790c3e 0x8243ec858d0c76 0x13b441281970fee 0x2c42f086010bee))))) (q (q (q (q (w 0xbac1708191103e 0x2c66e788651012 0x65e2e487590efd 0x206a21dc2ed0f55) (w 0xd7406f842d089e 0x189428d84f9147a 0x17841e9877f0e66 0x207c14985c90b9a)) (q (w 0x2c43f1877f0eb2 0x2a02216cdcf10ca 0x373c25f85371352 0x2ca42a948639012) (w 0x1df43a1863b0ae2 0x373c301842d0fee 0x21aa45dc8250162 0x180c10481910a72))) (q (q (w 0xd7471d844e90d7 0x21ac3ec8d99113e 0x1dfc336881f1036 0x2cbc1e9842d0fee) (w 0x1f8c4328dcf0bc2 0x21ae45d88250162 0xf7440e8c31097d 0x373c2f08b2f10d6)) (q (w 0x21ae45d8633104a 0x227c00980551149 0x36644058557045a 0x167459587d903b6) (w 0x172414a828b10d6 0x1d6440f85e10c06 0x241c3be87430efe 0x20243f18dcf0f02)))) (q (q (q (w 0x10b43fb88650162 0x214431b486b904a 0x36643ec859d0052 0x21ac312851b09f6) (w 0x207c412842d0fee 0x1df43a1877f0e66 0x2c440488910daa 0x3742216cdcf10ca)) (q (w 0x2c42fb861116ba 0x2094270842c8c23 0x207c2a384eb0c22 0x218c3e7442d90ca) (w 0x15fc2b3806d132e 0x10b4410898b0b32 0xee4618835a80db 0x159c03686010c76))) (q (q (w 0x10b441085990afe 0x1b45ad84ec80db 0x219421688210afe 0x10b6053898480db) (w 0x13e2308c287054d 0x1cb43fb485186be 0x3cc50d472d903a 0xa4c3f148638fc6)) (q (w 0x190c493824490cb 0x15c449d8e7290d7 0x22ee17c87aa914b 0x10d247bc1ed0fb1) (w 0x1b0c32048fd8e1a 0x27c43ba8e109217 0x26045ea490d8552 0x1dcc31649338646))))))) (q (q (q (q (q (q (w 0x24de61481908ee7 0x2b249dcdcf1179 0x30543be493f806e 0x25460958b4e9287) (w 0x24ea4abc4ad09b9 0x25940c849718ce2 0x7b41318c5692fb 0x108e21186249327)) (q (w 0x1dce2b986490ee5 0x9024cbc21f1ad5 0x286a159c2430566 0x4945d8499f8256) (w 0x268e06682b09343 0x11f2026c6570099 0x26a648189a582fa 0x26f650d812312c9))) (q (q (w 0x85c10f8b5b1069 0x67448582ca9393 0x272e05a86649217 0xd1c16582cf056e) (w 0x97c12d86df0d86 0x19924e6ca810c82 0x16840144665856e 0x2adc16849d383f6)) (q (w 0x19243bf8a1b0cda 0x276e2f08e6093af 0x317a500ca050c6d 0x146c4424a039ca2) (w 0x22162dc85b50492 0x321c4b2857f0ed9 0x81c6bc476d9ca2 0xfea502c3210bbe)))) (q (q (q (w 0xfee20b84970196 0xa940c78599076d 0x28260418172882f 0x2dc20280550dc5) (w 0x1c64742812d14ba 0x22f43388173001e 0x27dc1be81291436 0x10161d58394825b)) (q (w 0x282e22b84590dd5 0xd3c506c1cf1dad 0x292e2f18a2c9433 0x127a528c4e917a9) (w 0x2a0224ec49d19c2 0x33045cb4a578492 0x296e6e78a1a94b3 0x155a535cdcf0ef9))) (q (q (w 0x29743df455794f2 0x4dc40047c78f8e 0x278c4a74a71907a 0x28e253bcdcf19ee) (w 0x9541164a398526 0x29f62ad8c7a94f3 0x18a2542c26d17c5 0x1b2314c64304c6)) (q (w 0x242458e4a879706 0x85c71e49099126 0x198a547c98b1ac6 0x5b470c83150652) (w 0x190433989cf147a 0xd8a548c3431b9e 0x1dd464c4a9b86f2 0x28923bac007028a))))) (q (q (q (q (w 0x395c71e4aa781ca 0x90c0e488ac955f 0x642456c1fb0b42 0x3247514ab1955e) (w 0x2ade15f8a189567 0x2b3e04180df1299 0x65a568c5a11975 0x125426c419789c2)) (q (w 0x1e163c4878495b7 0x208440f85b31035 0x390a2d9c81d104a 0x34942184adf8c02) (w 0x2ba63bf870b13ee 0x3092575c2551045 0x26041914aef8b36 0x2a2578c64303fe))) (q (q (w 0x179c4b7407580ea 0xb9c53b8e9695e7 0x365253bc2a90c52 0x39b253bca77053e) (w 0x18a40c84af583f6 0x253a314c2e305ba 0x86c32180310b72 0x29dc696831f042e)) (q (w 0x18a631487d905ce 0x29de3218ae30039 0x1784392c6510e49 0x181c1728a7719fa) (w 0x18dc31d84a71ca2 0xdfc208806495c7 0xebc30b88c702e6 0x1a5473388a113ee)))) (q (q (q (w 0x19443bf86411102 0xb9412180830fee 0x2b8c69682630436 0x209c31386290c86) (w 0x18a631487f680cb 0x6cc16981f10741 0x63c321886b0486 0x4243d943a184c6)) (q (w 0x21d43b884ad0f6e 0x27ac4488ee308d2 0x7c417283a11a66 0x21ac12181b30436) (w 0x1944138cf70c86 0x22f2084c263031e 0x33dc04183a19bce 0x16e2084c10900ca))) (q (q (w 0x42431447b39bae 0x209a084c7d91a5a 0x2d140328cf71b12 0x128c1ac83a48c53) (w 0xb6c2ed80c3119a 0x35621d2c3f90556 0x110243ac6430126 0x365c4d584d7074a)) (q (w 0x129c43a8009012a 0x9040f88d071bae 0x6cc43582630c86 0x37ec25143a5831e) (w 0x2344033838d0b12 0x190c04a80430ada 0x13b4253847b1b9a 0xdcc17187a30a7e)))))) (q (q (q (q (q (w 0x13ac0f882410362 0xe9426b82630c86 0x10e17280650c52 0x347c1ce841b07f9) (w 0x128c1a782d302fe 0x1c683856d00ce 0x129c131818f0c86 0x19e03282e509ae)) (q (w 0x2540d88cd31ab1 0x10c131864300ce 0x33dc45e40438c52 0x33dc08f406780ca) (w 0x10c637898485c7 0xb9417182630c86 0x89408480670e4e 0x18a46e682e700ca))) (q (q (w 0xb9c112810900ca 0xc2021c2dd1b2a 0xb9c02187d91b4e 0x369c5c98e788087) (w 0x19e256807e80cb 0x42648f8df71a95 0x31fa16ec1cb12f9 0x168c1b7800317f2)) (q (w 0x6943f742e58366 0xb9c48d436f8322 0x1f1c19b884285cf 0x1b1c49e8315091a) (w 0xdce6cd8d9d0d1a 0xb9c3ec80650061 0x1e742e18b6c8063 0xb9c68d8030873b)))) (q (q (q (w 0x12b451640318086 0x281424b801c85cf 0x27c42c6863b151a 0x16f21d2c2a914e6) (w 0x187c45b821b1dae 0x32b41d28d1f0bb2 0x346c154818b082e 0x298c68d83b70c8a)) (q (w 0x142456b43a58552 0xb6c546820712d6 0xff615480051446 0x1914284883309d5) (w 0x1692220c2a905b6 0x19140db81911686 0x176416282db0396 0xff41d281570552))) (q (q (w 0x22da0abc4410c8a 0xaa416d81570476 0xc452d41578c8a 0x55c546812301be) (w 0x203c0cb881482af 0x33aa0cbcdcf1022 0x225a11dc59d0a72 0x63c59543a584da)) (q (w 0x110622d876487fb 0x137223dc35715bd 0xfac4bf449788b6 0x10c6e7456d86ae) (w 0x12c626b84b08087 0x1b22c4c5f70bad 0x167c63a406d9726 0x105e2ce84168b4b))))) (q (q (q (q (w 0x2b9a032c0651b9d 0x166c6c246298c96 0x1e762618b008d8f 0x36e225dc0050975) (w 0x168c48748158cae 0x21d632589569067 0x2f42450c0431441 0x194402548d18b46)) (q (w 0xefe1df84f28097 0x372a063c007018d 0x265c57a44f38ca6 0x1c561ab8714921f) (w 0xc72345c6490d15 0x334201431d8b3a 0x100e0c7876c819b 0x2a1a326c64d1211))) (q (q (w 0x3ba477c476d9726 0x1176324845c9213 0x102324c64b144d 0x1674698404186ae) (w 0xd1e32b83469237 0x16ba2eec5dd1409 0x194c44245af8cb2 0xd0c6e783488ca7)) (q (w 0x12e307804a8693 0x258a2b6c4d70ad9 0x166435d46578c9e 0x191e3238a4a8cb3) (w 0x235233cc59b0cf1 0xfec2ed46bb88ea 0x1c92442c3210c72 0x51c1ea472588b6)))) (q (q (q (w 0x255e04b802e87ab 0x28624b1c2491c2d 0x13a4bec2ef02f2 0x12643e7404f9b36) (w 0x1f3e0c281648933 0x367241fc5f9107d 0xc426b87f712e2 0x20743c6883692e3)) (q (w 0x1fdc6ce868d1052 0x32744c188ac8f1b 0x64429888d0915b 0x261e4c38874932f) (w 0xcbc1a288370dad 0xcbc41d88c693d7 0x28165788c9c9077 0x90a2cbc5971475))) (q (q (w 0x289e4c18a219afe 0x16042dc8ed90b69 0xb9c41445819866 0xb9e67b84d7103a) (w 0x292e3d780e50fcd 0xb9a499c6431265 0x135c3218a3b0ae2 0x17845c08ad506b2)) (q (w 0x1eea173c3ed0bae 0x21021acc86112e6 0x296e25687af12e6 0x7a2543c0e51479) (w 0x3f42278027005a 0x1a7c7098c5683d3 0x7a400481f90c86 0x7a60668643002a)))))))) (q (q (q (q (q (q (w 0x22443b18a5b06b1 0x7a4565835999ee 0x33dc5fb88910e42 0xfb42eb85e11702) (w 0x29cc0668ad509ae 0x2252066cb9506ae 0x3b8c44a41e99da2 0x2b2c61d81e9095a)) (q (w 0x7a667b88910e42 0x9c016800312ed 0x5407f844f06e2 0x190c06682a903d2) (w 0x29cc5c08b9506ae 0xb9c1f685d70bc2 0x34d2066cad509ae 0x241748d071b62))) (q (q (w 0x2e0432184010366 0x7a606680150a92 0x31c428881d705fd 0x2e04539864303d2) (w 0xd6477941e9819a 0x17845c08cf705ff 0x2b5426b83ed0bae 0x5aa0f4c1e906b3)) (q (w 0x5360a8814d00ba 0x1f644508d230f85 0x135c3c64a5b9052 0x2b7e0be8dc895af) (w 0x141462d85b71309 0x2b7c04a886b0486 0x62c3218015124e 0x2b9e0bc891c95c7)))) (q (q (q (w 0x2b8c0c8820517c5 0x113c1ac8015124e 0x2fdc0028007018a 0x29cc5ca81e90062) (w 0x7a606682e707da 0x64454984cf1309 0x1a7c62b81a9046e 0x232c0fc82a90c86)) (q (w 0x29cc0f480cd0a92 0x33400a82fe819b 0x2e042eb8cf70bc2 0x33626b83ed15aa) (w 0x1c8447987051051 0x1dec4d5885f1596 0x110c28c8c090352 0x298467b88cb07a6))) (q (q (w 0xaa406684d70c86 0x23440e9839683d3 0x2a5428841d38352 0x357c2c581910a62) (w 0x2e3c22742378c86 0x18e41ad85d306ce 0x2252173ca770c86 0x1eac41382ff88d2)) (q (w 0x110c2eb85e106b3 0x253c1738355114e 0xab415481050c86 0x2b2411b835a872f) (w 0x7a40668a77072e 0x175c30e844e83d3 0x30244c982fc846f 0xaa438081910c86))))) (q (q (q (q (w 0x2c344c98422872f 0x10f422185d70c3e 0x7a43808191072e 0x13f20f4c2a90c86) (w 0x3a7c3448045808a 0xbe446584490ef6 0x190c56680150a1e 0x187c380819108ea)) (q (w 0x1121cbc1e90bae 0x264c3bd86891292 0x6441cb84451196 0x190c3808acd08ea) (w 0x1160f48015019a 0x190c34f899318e1 0x7a44658191002a 0x7a400a81d3008a))) (q (q (w 0x1e40b440458c86 0x5c461b87c30246 0x1b0433888d912a2 0x135c072881d1d8e) (w 0x190c28c819314ee 0x36c3d582a90fc6 0x6bc0c882ad019a 0x1f64321836b0a32)) (q (w 0x1160228549002a 0x20a4256884f0915 0x359431d41af903a 0x17642f081ae83a7) (w 0x135c1e983210246 0x177c221850f0a5a 0x7a653b81d30c86 0x190c4c081f514a1)))) (q (q (q (w 0xc840e9860d03d2 0x143c28c81cd0322 0x1142ef85d90886 0x33453b84d70c86) (w 0x143c30f85d8808b 0x7a632185df0886 0x1dfc4408615104d 0xe5e28d852f129e)) (q (w 0x6441cb8c2906b5 0x190c28c850f039a 0x17840f48d1f0886 0x33453b85df0bb2) (w 0x1d4c61b8372839b 0x18c053818483d3 0x1fda1b9c16902d6 0x14621cbc81d13d6))) (q (q (w 0x110c1fb82af05a6 0x108e3218045039a 0x164469a82d905cd 0x18ec0c586430b1a) (w 0x144216cca770bee 0x14be32184fd8c3e 0x14ba11bc2370a1d 0x642297c5d705a6)) (q (w 0x14bc30682d91492 0x108c2eb81cd019a 0xd664a7835885b3 0x14be6cd88f91b39) (w 0x14441ad81d7126d 0x33453b8643158a 0x15265648e8e8a23 0x18760d4801506b1)))))) (q (q (q (q (q (w 0x18740c88c2905cd 0x29dc2fb85110a92 0x3142eb85e1019a 0x11421182d917ee) (w 0x190c11b42e7839a 0x14460418ad6846f 0x25411c80a10445 0x28443682428143)) (q (w 0x135c1d38a770c86 0x90c0b485108143 0xd3c0508c5b0442 0x29dc32182fd04c6) (w 0x25144b340a18372 0x3ba43fb8d9b1012 0x88c03e81688447 0x29dc26b80a105f2))) (q (q (w 0x2860f88a5080fb 0x28403e858f119d 0x135c32181b90a0a 0x6441ad823709fa) (w 0xb9c5308701159a 0x1c10380c1018a 0x175c16c8bf7000a 0x1140e682870846)) (q (w 0x21ba022c0cd0c86 0x234c51d407d9dd2 0x7c415940a180f6 0x73632181910373) (w 0x37674f83e901b9 0x190c1e183bd0acd 0x190c5068d7e846f 0x8e465c81cc8473)))) (q (q (q (w 0x1f216cc0830c86 0xb6411c81cd05f6 0x314c03e42d9808a 0x165c11b81d50472) (w 0x5432184d70316 0x1cb211cc2d90fb2 0x2fdc0b483d31356 0x1475d82e781b6)) (q (w 0x3ba40668a7709ae 0x11c2164423802a 0x28ec1aa84230136 0x85c0fb82190436) (w 0x64400a864303ea 0x184173442389ae 0x15bc0038af11302 0x5411c842317aa))) (q (q (w 0x135c0668a7705b2 0x3bca11ccee90c86 0x8dc16cc1691356 0x7d418d80db0b2e) (w 0x2bc45028bd5002a 0x18345308ec307ee 0x135c32182391a3e 0x8e677480cd14ee)) (q (w 0x2f5446681f51b19 0x1ba173caf1142e 0x1ab431f89250c56 0xa1461b87850f12) (w 0x260c0b489ab0302 0x80411b85711302 0x29dc32185971a72 0x36c01887d91dd2))))) (q (q (q (w 0x8e420082e7002a 0x13f60ed84d7019a 0x18fc49e804f0f8d 0x30dc3c287890d5a) (w 0x26ac0c083551422 0x5440b48a3b071e 0x7dc10c821b1452 0x76c27e818b042e)) (q (w 0xc43ec8a770c86 0x1004173801501b6 0x13e26b80cd0472 0x387c0b986751051) (w 0x26ac0c080a9186e 0x260c030857102d2 0x15bc2b48d7f1302 0x36c173804f17aa))) (w 0x135c32180150fb2 0x100477480cd14ee 0x27c2390062 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(10,14966702233),(14,133605495619799),(16,109412682498185),(20,96722847061618768718331969),(21,999917878962176135),(24,1581239),(29,138555110080629),(32,72845750544066088493457553),(33,14966775937),(34,8966158075596545646772),(37,1035949972367917177),(38,7583834159),(39,41875611087040788940200575239688929396),(45,7932924208295196278922),(47,76473708774696121416466584),(50,1974401),(51,576529477887778875),(54,139104932995288),(55,1135026965348057115),(56,1135026965750415424),(57,34759827421229969580310534),(58,6494033124651959435403),(62,1135039059707756558),(63,576511335945920571),(66,12396716462477357998091),(71,74962256289212361784475776),(75,11678122127),(76,117659959230615),(79,1139544312495554741),(80,5111761503278835184085111378419853),(81,102815881314472),(82,10200997911),(85,58034933374622454298820744),(87,9335052420824926757018),(88,9335174030109896605879),(95,990879889489027212),(99,8634076146022420242579),(102,8966135555948604465332),(103,63475173277808086433841299),(104,968376736504135827),(107,8117382631936224346265),(108,9335146994218279608473),(110,606664069832274635219849674901),(113,9298240005711634120746),(116,38690090808156164995727385),(122,544755279586692096805764759696),(131,133603213631627),(132,571994191506921224460878184603),(133,70374851321870),(134,981886983817609243),(137,1932092624492609558),(139,16644243548),(141,9187564043226314383574),(143,12987642871351694524544),(146,224852074258438),(147,1841985993033531402),(150,576511335945691165),(157,73450471757835527735664806),(159,31131869222130632009891854),(160,9150621010532305518720),(164,15385679000908801253435),(166,66498963696978243997565074),(167,3383607),(171,133605562474679),(172,391848905400516646),(174,1094477525533655194),(175,93700237342093039540494358),(176,9187564047073665360045),(177,66498483964537087903039633),(183,70370489188366),(196,222104838832168),(198,235304078811196),(203,73148646198845036336513074),(204,13208413748962376736809),(213,75264598474125007253766312),(215,76171182126839185948688410),(220,589330491578065396123341004968),(226,891425031574052344718489616454),(230,581901339926824181354634535080),(233,1139531664554606765),(236,128103306305670),(244,41875103893079294094825445178911113263),(254,1058470171944280203),(259,133605830647955),(260,132503701938349),(265,7707632599820903830494030546501704),(266,16643727447),(273,76171182054767302957826098),(282,70373106638865),(283,1058470172212961421),(284,5111768931523533806176828032204980),(285,136905372328105),(297,8671014676765061988487),(302,136902150979729),(311,106114617417873),(314,1139544862251368625),(320,1121529912375287977),(321,14630756445),(322,594269253716565678909459382412),(334,34456525915544701768908806),(339,117659958394894),(345,71939572589096243238879400),(363,940906974040123966614305194044),(364,5111781304878670048309714695061632),(366,102815881289882),(369,1585405623944298648),(370,69823804974938738677637293),(383,70376865300505),(384,136352328237208),(386,136351657074840),(398,72846377850447738093035690),(415,8781708637711678005421),(418,1441220604597854256),(419,175929444278332),(420,175926223011888),(425,216059672625224),(428,136355549216884),(439,589330187723301519778324537516),(441,4462605534976982104605301650055304),(448,8929224050653896237191),(450,1121528814340202672),(451,1094502817254269129),(456,972895727079022663),(459,8966099506804579377200),(461,8634076146574324023435),(462,7708172341677995272725498113253427),(464,70374851567630),(466,132506654728361),(473,1288149352678916118),(475,1053945129088696492),(479,8929291606847599067341),(480,9187568525932603293871),(488,1121502422638125227),(490,986391134678147211),(491,71938207521027039251513483),(495,136355549544495),(496,544757696995541912651406917772),(499,981887535050621074),(500,1094498968694833299),(503,999917329071677587),(509,121510397894811),(510,1089973926376087722),(512,1094498968694874259),(513,1139543209426722990),(514,181425458995210),(518,931043344366755122988932988980),(519,238050106335270),(521,68723436568605),(522,599232500440088165882096926854),(523,1094507216642728117),(524,76171514204273961841918163),(528,224306345377817),(529,2810224689357112467440624536491062266825105576),(531,16376365180),(534,1080960677122769032),(540,626472622208528154501192302766),(541,16711606296),(544,13872496542763753201751),(558,563013732679901276),(565,136905372786861),(571,136903761952921),(573,139104932815061),(574,106114483224721),(577,70374851797017),(578,8744747577974642131092),(587,1585337445699518551),(588,121509659238538),(590,67103500542408130997485714),(600,1094495670428688586),(602,224306613780509),(604,8855301932278463569979),(605,1035948325248360595),(606,37480131907821365445066780),(607,139103053766856),(613,157234122432526),(614,1841985993033465862),(615,1085463729074946190),(616,28110587807869520008265734),(617,8966117539351138853014),(633,1441218405574451217),(646,114852565094406983399596061),(648,76171292757762387735707791),(658,37783396483989687744757812),(663,8043483010668542902286),(670,1121530462063894697),(672,9187577558973267247304),(673,5111781311226268831380319266767016),(674,767614106742638631469667663899),(678,1572912),(679,91277847430033874484510734),(683,576519582752784426),(688,15906463915),(689,119859250724886),(690,136905372786864),(694,1139531116678127770),(701,33853944816841031007174696),(704,8892402629447102603444),(708,1139547611231699154),(714,4722848400468722704410),(715,623994324130717185557264957612),(722,1094503917638443174),(727,66528037503041),(729,111834567592453645356679218),(739,27180015700),(750,8966135554849025515698),(754,1139531660124684353),(758,869293695404605585),(761,37480832969660159670714408),(762,921139219441970303187357696050),(770,1139545409590984885),(771,1117027414004564148),(773,73450766923757856256327884),(776,117659959451662),(780,8855473083357954695207),(781,74961592138866218084008086),(788,193522435817501),(792,1360149213027319825),(799,216198623455821838),(800,3539072),(803,563016481593196636),(804,8389328925),(806,4612203968122623287318),(809,8892402629989811257409),(810,138548934615101),(811,66528037625944),(812,9335137998015014060236),(813,213856219643910),(814,13651153631026661179442),(815,216055242899462),(816,218254266155014),(817,213308745809960),(818,34456636623030742931537938),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,3449143),(823,869293695874343065),(824,3514655),(825,3547451),(827,9335110969819709972653),(828,9187564043226314096814),(829,1697181528371671154694),(831,1094498968963309715),(832,3449113),(834,83571474096166),(835,767542471430880570391409246218),(837,37783101309053562094321711),(841,97318524526736),(842,3547423),(843,11879702701),(844,8389140509),(845,3187043),(846,3187015),(847,1004405532986228875),(850,3186987),(851,1085468127255675049),(853,38688024574640084908064806),(855,9298023770806375309376),(856,211692274780913678),(857,3547439),(858,3186995),(859,17531416866987303042629638),(861,9187573043827760636039),(862,38690090862208706373009430),(863,8781690634857772146863),(865,3547447),(866,3383611),(867,132506654875817),(869,563016481593065532),(871,981896331747737756),(873,41875550224940676663520618621694238746),(879,3547457),(880,3219787),(881,3099395317538511470598),(882,218258695880776),(883,3285323),(884,222656742391880),(885,224306009833544),(886,3318099),(887,7261360160768925175141195842125895),(889,139104597401773),(890,8389353560),(892,1117012018358452376),(895,12282175608),(900,3383639),(901,3449175),(902,3514711),(904,131954348777629),(905,4722884447410435317786),(906,1035949974918717653),(907,1004420377198420115),(908,3514715),(909,136905372844201),(910,1085496717980950733),(911,70376865300584),(914,66528238862423),(915,3514721),(916,1441222253865295901),(918,981886981938839634),(920,195164521971718),(921,3449191),(922,3481959),(928,3383659),(929,3416427),(930,3481963),(933,68723839295536),(935,136905372721321),(938,11585073225236054728730),(939,3416435),(940,3449203),(944,4827787959669396742116144352518166),(946,13872496542763753201752),(947,1058442681200550027),(948,15827824379233628250182),(950,1139547611097555148),(951,6511277477096169272685165179011098),(953,563013732679901244),(954,1053964373293752467),(956,70373106745392),(957,842272097640358027),(958,3408000),(959,3440768),(960,3473536),(961,576509136654090262),(962,11142914389993918423082),(965,8486322008206566809616),(966,9298253507718315999246),(967,1071984816164249615),(971,12765664862997775466522),(972,14020606488581078155356),(973,132503030800430),(974,139104395944141),(976,842272098110210202),(977,132506923163821),(979,13356577748428912345130),(980,307042983687456023622700843014),(982,117659959230487),(985,596759038545220528325115895981),(994,8389361752),(997,4722659249834464329753),(999,66498004335678723170926736),(1002,819750799357165583),(1003,12987642871347533578327),(1005,6125867125761287662362824324538382),(1006,68727597654103),(1010,8486186851289478258711),(1015,71939720181063231424790694),(1020,1117010367815032890),(1023,8892389088408227872910),(1025,138554573004892),(1029,4722830383870988599310),(1034,1441214007528095791),(1045,73448995856160250357997706),(1046,8389140539),(1047,3394610782212651966506),(1048,8892402627794412347534),(1049,1040428282691068039),(1050,133053457809578),(1051,15385679000908801212475),(1053,8965680619808405020686),(1055,75264598429080764441837767),(1060,11437499272096353927190),(1064,13208337187768711700553),(1066,75264635318068610969821394),(1067,8929174493463661822102),(1070,28110181767801028426719238),(1073,100064148774938),(1074,100063276130355),(1075,3383583),(1076,2629919),(1077,8228117150570334437518),(1079,100065759723534),(1080,8486186887577791701081),(1081,67103352950441142543343768),(1082,193522435842136),(1083,157236270161942),(1084,10552654622728702066710),(1085,238052857880624),(1086,576496489585623057),(1087,157242713587726),(1088,3449209),(1089,4464621029226359300143),(1090,9335151513211137122482),(1091,1094503917571219657),(1092,119311441690777),(1093,3383599),(1094,1035947773545725979),(1095,1292669442698772572),(1096,3383424),(1097,1396179110363324438),(1098,70376865300568),(1099,132506654736553),(1100,12765664863547799822362),(1101,131956831551590),(1102,3099395317540793450536),(1103,4722884455657577693222),(1104,122607827943471),(1105,544999334170386520),(1106,8966198610738413543533),(1108,8707854111270720045196),(1109,819738704729866287),(1110,71939757254718454488228009),(1111,11142297321521979711530),(1112,12550619179),(1113,11142675620042320863246),(1114,65289927079803932852248712),(1115,133603213631658),(1116,96723363809133164656861231),(1117,16711688216),(1118,3506304),(1119,2351232),(1120,30239120113686),(1121,1094477525533565062),(1122,856721610538433558381347954747),(1123,157236270161934),(1124,11142315338119512449038),(1125,1094477525801844870),(1130,1094495120471548039),(1131,121510666248348),(1132,157233853964302),(1133,102266796662930),(1134,139104596893867),(1135,2629947),(1136,562985691509047338),(1137,139104396075240),(1138,1044962122311065775),(1139,1139547611231568050),(1140,9335137999664885547210),(1141,106114416181401),(1142,1121530463808848073),(1143,2892097),(1144,120407060603014),(1145,3383643),(1146,138548935131224),(1147,102815948431406),(1148,1292566082363932698),(1149,707150362641645626),(1150,1932092074401251350),(1151,102814874558598),(1152,1139531664957218976),(1153,12953419929),(1154,8781690611216795689130),(1155,3481903),(1156,14020660535082456154172),(1157,576517380843651119),(1158,8966135553199758074039),(1159,1058470169796796589),(1160,23018520590),(1161,396364600662237198),(1162,130304678666394),(1163,299615947176828843780154654738),(1164,4722830383871055749134),(1165,8892384588107202551974),(1166,106114617548960),(1167,1040432131183337622),(1168,9335052420824927125704),(1169,1117010367546597430),(1170,3416445),(1172,213310893555784),(1173,8966158069546815512711),(1174,12550815883),(1175,414379548592275504),(1176,842269349062525062),(1177,8670987650769452753066),(1178,3173164278885084381190),(1179,1139531665762582696),(1180,1139547611231699122),(1181,3506368),(1182,3416411),(1183,7416383839136319111303),(1184,1139547611231748312),(1185,576524531696025650),(1186,1134992872366907451),(1187,13208413754460270542886),(1189,1035930179346415643),(1190,8590114830),(1191,16644964481),(1192,1288079524898250777),(1193,1085498366644265136),(1194,3481969),(1195,59848248285541806252294279),(1196,132507124498601),(1197,864788446912544912),(1198,119856432029786),(1199,1071953479478657070),(1200,8486484158686758821927),(1201,1071952929722081295),(1202,12550840474),(1204,12081045676),(1205,16040878255),(1206,1918659564040838266886),(1207,32340684347767820887670790),(1208,8228216233061208260622),(1209,206716307144729),(1210,11142315338119445266446),(1211,71939720181062681064751242),(1212,38688024574646132289126426),(1213,13208332681418425950255),(1214,106114348982425),(1215,9335052420824927109274),(1216,1071985919098314891),(1217,1071985919098216587),(1218,1966224),(1219,4722929499350500073560),(1220,1966097),(1221,1139543212648317098),(1222,111834973357709642949214290),(1223,1071952929722843179),(1224,1071952928111419431),(1225,1071962826737049773),(1226,16980344949),(1227,8892371099298821431468),(1228,8191340775256492564627),(1229,1117027414004408500),(1230,176475307655190),(1231,70374851321878),(1232,4169342502611422765062),(1233,1089987120515678387),(1234,106114483167377),(1235,4722848401019082522671),(1236,12953264273),(1237,138553096110173),(1238,34457559077345613054541842),(1239,4612194984013515415599),(1240,138546586230899),(1241,14020088508102268911676),(1242,1094495120404078731),(1243,7084252354570109820987),(1244,999917328870465671),(1245,8191349782456284315798),(1246,102816484950038),(1247,134704738697353),(1248,100615380688935),(1249,136352328163480),(1250,9298280542513911234761),(1251,8634112159971199967296),(1252,9335174000420800831661),(1253,34456525915544702910005271),(1254,38689832594259435281899558),(1255,17833685210871661313736710),(1256,9150454355355659141272),(1257,11806974655902627397697),(1258,1094477526070509718),(1259,6899645295646891884566),(1260,1004403333962997902),(1261,13873054991866326212673),(1262,133605831188693),(1263,136905573990569),(1264,999917328870744214),(1265,1139543762806513837),(1266,118209782145162),(1267,130845172359183),(1268,576510785988304918),(1270,999919527894032538),(1271,1288131758479573079),(1272,1094498968359362743),(1273,72846562326914918312706221),(1274,68727597850712),(1275,8590688344),(1276,576511335945879578),(1277,68725584314442),(1278,8634076146574324023500),(1279,30239925387278),(1280,1139540460647653546),(1281,139104865894636),(1282,8670987650769452753071),(1283,7505387856700126030729720984199195),(1284,19194306586),(1285,224306345467980),(1286,12081045675),(1287,157234122432534),(1288,60452784991338113027678348),(1289,1558314196654440474),(1290,3911052058430999183366),(1291,1099011914909311159),(1292,106114953076896),(1293,8590147606),(1294,157783609982998),(1295,34759975017706603029930001),(1296,623994324130717185554378997902),(1297,12550594707),(1298,70374851567638),(1299,623994324130717185554378997899),(1300,71939757254709658328088714),(1301,69521204589670402100478086),(1302,576529479565672540),(1303,1414166021082071069),(1304,792726453888360590),(1305,75264155229784252185321532),(1306,8966176068551625236614),(1307,576493741612089370),(1308,4722884429266077171738),(1309,8781713157805590659276),(1310,70372435574806),(1311,132507124637865),(1312,8486502191785355919560),(1313,157236001693722),(1314,13208413754460270772294),(1315,15772475614),(1317,981884784526180375),(1318,1121529913046130869),(1319,170430141227058),(1321,1121530463808970968),(1322,1139547611231781084),(1323,11879317569),(1324,9335169527061636006060),(1325,76170554707832912256860252),(1326,1558296054712582203),(1327,8670969634721743126733),(1328,9298276039463033012434),(1329,16175161566),(1330,1121528814004240556),(1331,157244794028054),(1332,8191340772507713495179),(1333,3408064),(1334,132504104632497),(1335,1085498367650635921),(1336,1080983769819512859),(1338,16175128798),(1339,133605629862103),(1340,11142342363015744405542),(1341,1842129483596013582),(1342,9335151511013657239690),(1343,76171477315273469722001586),(1344,8590467120),(1345,1071985917487882413),(1346,1085494515534741673),(1347,70372435574809),(1348,139102986543307),(1349,1139547061408899245),(1350,133603213631642),(1351,9335137998015013798062),(1352,160950038792278780000107315206),(1353,8781492448434943303822),(1355,136902151143596),(1356,16711688364),(1357,1468222412562161670),(1358,1085498367852159149),(1359,940873120095320660024565923891),(1360,8781442908838840983698),(1361,1666466560019808338),(1362,544983389170769934),(1363,576510784042360857),(1364,544986136809275417),(1365,1666430276203339874),(1366,1139547609688015048),(1367,139104396075177),(1368,1139543212647940268),(1369,981883135527706767),(1370,12550619187),(1371,106114885968032),(1372,999917328870269063),(1373,8781713157805590683853),(1374,11142698173774585741350),(1375,139103053611165),(1376,71937580309205585711210639),(1377,139104396075057),(1378,1071983720075436198),(1379,73148535482366097423524041),(1380,1085494518957662409),(1381,1585403418477854812),(1383,10134610048),(1384,1058470170803527855),(1385,75264524642054433703206971),(1386,1139544311555875029),(1387,76171292757762387735707662),(1388,91276150149420264703877134),(1389,122610379309211),(1390,175930249584699),(1391,106114617385105),(1392,224854087524358),(1394,120409074057373),(1395,869290946961055897),(1396,67103463356140921245327382),(1397,131945757810735),(1398,1139543212648243401),(1399,1121528813870399654),(1400,1058470172212813963),(1401,2454461274771610029127131088437254),(1404,157233317068817),(1406,999917878961135639),(1409,599233709365912283561411625098),(1410,599233709365916789913845137612),(1411,1139543212446720173),(1413,121510733349021),(1415,1139544862318362829),(1416,8929061901822569136274),(1417,9187564047073665220781),(1418,136903762043084),(1419,8523395679932774801543),(1420,76171514204273961841959128),(1421,1139541013624946888),(1424,574474002033427431583712354478),(1425,139103993299117),(1426,139104932823221),(1427,139103993299149),(1429,1089973926376145066),(1430,17531343052985563827470346),(1431,576524531696156754),(1433,132507124957353),(1436,102816619602074),(1440,129205167079597),(1442,14966014038),(1444,9335174031210750632136),(1445,1085497268139040913),(1447,157233853972505),(1448,1067475172176052429),(1449,9335174031209609765079),(1451,1121529911972421813),(1452,53199119357155448965939336),(1453,139104933011692),(1454,139104597450925),(1455,76473745663681217957617864),(1457,819738705199775883),(1458,76473229064760865743806621),(1459,157244525559822),(1460,9335174029561080512725),(1461,103375185313602399407587400),(1463,9335169523761758757043),(1465,1842034374364004401),(1466,157236001693710),(1468,36272091640008665385730100),(1469,63140926257734053179022696360545189960),(1471,1121529913046376658),(1475,1666430276136091730),(1476,896368328807712184897381171210),(1478,1089990971155439762),(1480,15200693644017212915800),(1481,139104932995265),(1483,76473708765688922161709228),(1484,12618090910408166268950),(1485,12618090910408166268998),(1487,30239925411854),(1489,139104530170037),(1490,576493741612023834),(1491,238047958712342),(1492,8892402627797499674824),(1493,76473745654672369502593229),(1494,819746951604134034),(1495,8120705072),(1497,8191327264457341853834),(1498,102816082509963),(1499,1085496717980688557),(1500,175938772410427),(1501,1747432393037717551),(1502,222657211752454),(1503,60487216347533177735584826015986638892),(1504,1441222253865295925),(1505,1819489987075645487),(1506,120409073991837),(1508,129205167055002),(1509,1094503917571219669),(1511,981904030141407378),(1513,133603213615274),(1514,8670987650769452613770),(1515,133603213394067),(1516,3506241),(1518,139102986313901),(1520,1121529913046163637),(1522,12550750355),(1526,1103514961828012178),(1527,1139543212849225901),(1528,8781474434036165386382),(1529,599232500034174211926862971030),(1531,8966135548799832473746),(1533,8486502191235264069766),(1535,1094498968963571890),(1536,1094498968963571893),(1537,6125438744705404038538038238920710),(1538,73450582456316567458594962),(1543,31131758528153741401669642),(1547,576487143736950822),(1548,1396179110363324454),(1555,38690238179429178918953002),(1558,13651113095330943262770),(1562,1139544861110395091),(1563,9664061455),(1565,1135043460169924701),(1566,1540279456911474743),(1567,175929444278319),(1568,12483526683),(1569,1080966175620202523),(1570,1085496717980573866),(1573,819734300374458390),(1578,17531121683048928624328710),(1579,1071959527463968938),(1580,1071959527463968941),(1581,130304208887976),(1582,1053939631262097546),(1583,1139547061408858292),(1586,824256600088977543),(1587,132506990272685),(1589,1085464278964977830),(1590,132506721845423),(1593,8966189605742276296870),(1595,130853629149353),(1596,995415378779332754),(1597,9335151511013455913098),(1600,139104395583661),(1601,1139539913509036205),(1602,102816082665626),(1603,12550840490),(1605,1099011915781652655),(1611,73450730043779953600913542),(1612,8634076146023963771018),(1613,968374537145409671),(1614,8670987648018593210506),(1615,562999985562935343),(1616,8120926233),(1619,109412029908191688335450154),(1622,16175194339),(1623,8486321992267675230262),(1625,1139544862251368620),(1626,76473561182699992212930731),(1627,1139542659670909103),(1628,1071953480082858126),(1630,1071985916481233065),(1631,9003105602539030462620),(1633,67103352950441142543122578),(1634,8781442908838773792903),(1635,788210208870621318),(1636,96217066512527),(1637,6494042137350181625991),(1638,1071953480082710663),(1640,1085496717980590253),(1641,1067475718978773158),(1643,1071985366658310313),(1645,111225640025577860217970735),(1646,139104396075228),(1647,1121528814205984944),(1650,139104932954293),(1652,1121528814339752105),(1655,8191345281055680061597),(1656,16108036313),(1657,11585037196439035723823),(1658,13355929156955920621615),(1659,16913465473),(1660,1139544861982654621),(1661,532528),(1662,136353804386393),(1663,14362026009),(1664,134704335896755),(1665,14362542169),(1667,1071953480082833547),(1668,15772401839),(1670,15503966383),(1671,1085473625149415592),(1674,1441220608355999797),(1676,21475369020),(1677,16175055023),(1678,68727597858920),(1680,73146875099735434166681735),(1683,13208386729564038815782),(1684,71939831077705953421156518),(1691,1135024762164027481),(1693,824254950284607626),(1694,76171182144862937689718954),(1698,74962293218707315789004952),(1701,981870491076845706),(1704,102815746875531),(1706,132502896615595),(1709,132506990764208),(1710,9298276039463032807607),(1711,139104395952301),(1712,626470506440751849264479862956),(1715,842273747646120104),(1716,13872528070710125273191),(1717,129205167063215),(1719,1099011914909573335),(1720,1080995317913796655),(1721,8191345281055143190685),(1722,8670969634171383144587),(1726,76473708765688922161709233),(1727,76171182144862937689759914),(1731,71939166783244619765596315),(1734,136901480054956),(1735,16711606444),(1736,15503966254),(1737,102816082665619),(1739,106114483200145),(1740,126456051392551),(1741,119857236893723),(1743,75264524642109965081100456),(1747,2031745),(1748,1630433370859986986),(1749,9150620988537844391975),(1751,1094495120403939478),(1753,170430141227046),(1754,8781447412438468468878),(1755,1139544311555645621),(1757,842273747645841542),(1758,118207768879242),(1761,222654258888719),(1763,109412398870107956040917039),(1767,1572993),(1768,16711516313),(1771,8744797145060078903469),(1772,74962256325246109491724327),(1773,157240632500238),(1774,157233317101585),(1775,8486466127797655748697),(1777,222659493994568),(1780,601710797078850408706309669009),(1783,224308761436232),(1785,10847144907794660253719),(1791,4169342502613838889009),(1792,1914089222441812010),(1793,8523413698179507732623),(1795,213858971246598),(1797,16175054894),(1798,1085498367852011693),(1799,1059715361652860161445872222223),(1802,106114617417881),(1804,213858702778378),(1805,133603213615258),(1806,9335137998015349260457),(1807,14631256091),(1808,1558295504352665629),(1809,139104933011676),(1810,4722884429816101527578),(1811,16980345013),(1812,1693419988130340967),(1813,891425031574052344718489354278),(1814,1121528814138876109),(1817,1396146124410445865),(1819,767614100285683728870908674075),(1822,139104396075184),(1823,532540),(1824,8195009592078595304595239553302568),(1826,950361788171845811),(1827,4206317070396749398031),(1828,1918673077040220094479),(1829,73451025250240728497700998),(1831,132503232192657),(1832,16980476085),(1834,1139547611030438069),(1837,1010267275345448851108805279782),(1838,1085498367919128745),(1839,2398310943704054120463),(1841,47832447205402),(1842,1020159311159652016200616706113),(1843,16644243545),(1844,842267148361449518),(1845,842269347921674374),(1847,4722848401019082498074),(1848,9187564047073665196177),(1849,131957099831405),(1850,12214525975),(1851,139101979648157),(1852,2064513),(1854,16912711773),(1855,9335174031209408135340),(1856,1121528814339891369),(1857,106114953125934),(1858,70374851715098),(1861,9335169514413695025309),(1862,139104060399773),(1864,1139543211104600221),(1865,3099395317540994605066),(1868,1135035763588415581),(1870,12282331289),(1875,9335137991414856876177),(1876,132506990665904),(1882,1099011914909302966),(1883,119857237680263),(1884,157242377297934),(1885,119859250946183),(1886,837769592356388891),(1888,16912957505),(1889,9003105606937009897652),(1890,1139547611097522381),(1892,11437823592292419944470),(1893,1139540463063883979),(1895,1558304301049856011),(1899,98967926169768),(1901,1288149352678916110),(1902,108203104088588605979025455),(1903,1966209),(1906,8966090515553142882451),(1908,16913399937),(1909,1139544862251368629),(1912,15385719534956392972348),(1913,136349643440220),(1914,138554573144173),(1915,911200040096166672033479721008),(1919,157242646298646),(1920,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2882030cee9117d 0x20c4ec819103e2 0x8e432180611db6 0x18626b804f140a) (w 0x5a2054c98102a1 0x2860b281850142 0x33453b80db00c2 0x281432184010152)) (q (w 0x8e4018804f09ae 0xb9e5138bd480c3 0x13f6174819103e2 0x190c11c804f00c2) (w 0x13f4761404f89ae 0x1863218015140a 0x3b6a11cc64305cd 0x27644ef8083111e))) (q (q (w 0x26ac11c81f10322 0x3b0c05480310142 0x29dc7748643140a 0x135c03080db086e) (w 0x17842eb83f7019a 0xc6c16c40a9809e 0x3ba453b84d70402 0x1cac35987848403)) (q (w 0x26ac0c08acb050a 0x260c76180310142 0x8dc1008af11302 0x6442cb81db13be) (w 0x176477486431a7a 0x135c03080db086e 0x1f642eb83f7019a 0x29dc02785e10152)))) (q (q (q (w 0x219c61b8eda8403 0x22e40c086d500ea 0x35fc01888a10142 0x26044c181f71d86) (w 0x36c774864315e2 0xfdc06684d700c2 0x178405487d90bae 0x1d61008a77009e)) (q (w 0x26ac0c08a1103d1 0x28ec0b4838f06aa 0x86475d8a290062 0x7d4211821b042e) (w 0x62c03a8bd50012 0x36c05487d90402 0xa1c1e983f700c2 0x13c2f085d90bae))) (q (q (w 0x33453b84d70c86 0xfdc15685de809f 0x1d64a2852e80c3 0x3341ad853b1665) (w 0x160451d85830322 0x13e26b804f0c86 0x1fdc40e8c9f1051 0x35741b787d91142)) (q (w 0x2860c5864305d6 0x208441489af1045 0x1f6445080a98fee 0x4ee09d89f08303) (w 0x7a622282d50bbd 0x13c26b81cf0141 0x2403b83728143 0x594055818483ef))))) (q (q (q (q (w 0x29dc0fb8ebb004e 0x33406d803109ae 0x113c05080210802 0x64431082ed0446) (w 0x33426b85d714c2 0xa1c09d80a10062 0x1f3c4b8402185b6 0x240a880830126)) (q (w 0x135c3218d07048a 0x36c0c0803114ee 0x100402780cd05da 0xe3445441f78276) (w 0x2410282190036 0x9141208d29074e 0xc1c29f80151a0e 0x8421b844303ee))) (q (q (w 0x33453b84d70c86 0x1004018804f008a 0x5200dc13b0142 0x190c18385b91a52) (w 0x190c00d81911626 0x284018804f019a 0x5ac4b8401b8276 0x1f640c28c370043)) (q (w 0x29dc133821d04f2 0x99c00a80db0062 0x20c0c2802083ef 0x36c0c0824704ca) (w 0x8740188a770c86 0x542010c1f7042e 0x9944c2418180c6 0x7dc01080150403)))) (q (q (q (w 0x13c066801b0322 0x6e09d80a10802 0x1dc0c2815102c9 0x7a400d402180f2) (w 0x25dc0f782468037 0xd2c4a2876e8277 0x1fdc12488091b36 0x240f784cf0486)) (q (w 0x178452d80310362 0x177c2ec819107a6 0x28420080430c86 0x20c26b89ab0036) (w 0x6c169804f12e2 0x876176860c83d3 0x87400d82d30bb1 0x7bc0a8421d819a))) (q (q (w 0x84132824302d2 0x6c40b58185198e 0x5a20a8c0310042 0x840a881bd1d76) (w 0x36c0c880310c86 0x33453b81e9043a 0x28420084d7008a 0x16dc0d7401b8036)) (q (w 0x190c45b821b042e 0xf4c091861f0322 0x27c454685e10c1a 0x135c050801b142e) (w 0x261200dc04f019a 0x863218a930412 0x10b2050c6431061 0x9432182b30432)))))) (q (q (q (q (q (w 0x62c0dd81bf003e 0x6ec10080450036 0x7e0c580450036 0x7c0a8c2671625) (w 0x940108ec30c1a 0x33432181bb037e 0x7e0c5801b008a 0x1f64010c6430275)) (q (w 0x5ae0418c370277 0x1a320dec2070301 0x2a409d41bf9de2 0x25140df8edb0106) (w 0x373c4d587f71012 0x39c40b5878c8277 0x135c321813b037f 0x18342f0801f009e))) (q (q (w 0x4ee066801b1d86 0x1eaa0dfc643037d 0x1b4c40e81e9954e 0x366c041886b0fb2) (w 0x3ba417c8ad70fee 0x135c4d5813b037e 0x3b0c306801f009e 0x1f209dc0cd0036)) (q (w 0x13c0b5864302c2 0x183417c813b1b2e 0x7c066801b1d86 0x5a406085de80fb) (w 0x1e40498cc707ee 0x5ae26b81bd14ee 0x13c00f80210d26 0x246c4c241bd8276)))) (q (q (q (w 0x13c010816b037a 0xfa200fc13b003e 0x53206dc0db0182 0x135c0c28165040e) (w 0x36c03e813b14ee 0x1f6066801f002a 0x81c5fb83d3035d 0x178426b804f0246)) (q (w 0x334761860d1ce2 0x5a403e801b0c86 0x5406d807d00f2 0x33453b813b003e) (w 0x1eac07289d6803f 0x208c3f18d991052 0x1f640b4817f1ce2 0xc8c0f682190606))) (q (q (w 0x6c0228a770c86 0x33406d801f0316 0x261449f835a80fb 0x241d385b9078a) (w 0xc8c10b821903e6 0x29dc321891500fa 0x7c03084d7009e 0x39450d407d819a)) (q (w 0x3ba40b08cf68277 0x1fb20b0c6431b9e 0x1eaa0b5c7b50276 0x58409dc7e30276) (w 0x6c066807d0246 0x7b434b82b280fb 0x62c00f807d002a 0x7e00d80450c86))))) (q (q (q (q (w 0x5d423081351d25 0x19c4041882702e6 0xf2437a824519d2 0x1e4413688bd079a) (w 0x1f8c0c888291cf2 0x1f64c28643103a 0x5400f801b09ae 0x9ac560824482c3)) (q (w 0x64400a8643030b 0x586030801f02c2 0x6be0ce864b0d09 0x373c7748e8119ed) (w 0x20a40d7881e837b 0x6143ec87e3035f 0x7c0b0819100c2 0x61632180450036))) (q (q (w 0x1f8c0d7807d0fb1 0x6c26b8045030a 0x6f203ec161003e 0xa0c41441618c86) (w 0x1f40e58190830b 0x12b422e407d803e 0xccc1e5889c835f 0x12dc3b987fb066a)) (q (w 0x1e6474c84ad0966 0x704414877d124a 0x3ba426b81911046 0x1f6461b87da837b) (w 0x924136827f0d66 0x190c0b08ce90c82 0x178430681bd0322 0x6c00f807d1d86)))) (q (q (q (w 0x6e02280cd009e 0x1eac00fccd70029 0x209c3bf888112e6 0x17dc0c886431b4e) (w 0x29dc6af801b1d86 0x7dc2dc404f8036 0x6c06686430b1a 0x3584754407d8802)) (q (w 0x6c066864300fa 0x1f44b4804f037b 0x73c0de404f809e 0x1784761807d0322) (w 0x2bac540404f809e 0x73c1b787d91142 0x13c0c580430c86 0x19c4463881c80fb))) (q (q (w 0x10e26b8043117a 0x1fda0dec8bf1db5 0x270a021c0830086 0x190c0218243002a) (w 0x18ec10f8c5b0062 0x1f453b8e230322 0x21c430a40438036 0x1f63bf8881112a)) (q (w 0x208c40f8d69104d 0x1143bf88810bc2 0x3b0c2fb81bf929e 0x10e027801b0086) (w 0x3b0a027c4af0259 0x160432c412d837e 0x228466d8822837f 0x20c3a889d90fb2))))))) (q (q (q (q (q (q (w 0x20743fb83a11122 0x644413881f129e 0x6fc51d85710b0e 0x4b4593864309ae) (w 0x10c0df804514ee 0x388c32184d70036 0x388a021c01b14ee 0x18e2096c01b14ee)) (q (w 0x2a820dfc01b14ee 0xc9c0a580631b6a 0x484049818280c7 0x240d38039005e) (w 0x190c06e806303f2 0x10c03080cd09ae 0x6fc2e98443088a 0x28240174063802a))) (q (q (w 0xc840d380390246 0x22f433880631186 0x5422184451b9e 0xbd40df85d30086) (w 0x18426b83e68073 0x1f441340638086 0x3d203ecdcf02d6 0x62c2c5835b0082)) (q (w 0xc84091863b00fa 0x7240e889568083 0x16ec4c2407d84d2 0x27440bd807d03ae) (w 0x18c49680090082 0x29dc321803901b6 0x18400d8045019a 0x110c222812d0086)))) (q (q (q (w 0xe60df85d30bc2 0x111401c81cb13a9 0x190c6f440398086 0x164c0ff89328083) (w 0x18e001837106aa 0x9c1ad83c30859 0x16ec03188cb06d2 0x135c02280cd0c86)) (q (w 0x312a013c0430bbe 0x18e06f8d4b02f6 0x80c2c2838d06b5 0x6c06680630646) (w 0x27443ec804309ae 0x3f4666812d0602 0x27c42ef82870c86 0x24013844f0086))) (q (q (w 0x412031c04300c2 0x18c001869f002a 0x75431d8027089e 0x29dc0e781cb03ae) (w 0x27c40c580610036 0x1e92013c0430072 0x1fc201cc7b11216 0x373c01c8a8705fe)) (q (w 0x373c44a88268073 0x175c09685e108aa 0x240a031c027086e 0x254a031c0630316) (w 0x11fc1aa859304da 0x135c32188ad00c6 0x62c0968043019a 0x29dc00d863b004e))))) (q (q (q (q (w 0x1b0c2a2817280c7 0x185c3b586b30d2a 0x1ee4072813e80fb 0x20c03e87f11096) (w 0x76c51a81cb005e 0x254c4a785931266 0x11540c584d70c86 0x1784143843d087e)) (q (w 0x11402189f10bae 0x1f6453b801b0c76 0xe241aa84370bbe 0x334031801508fe) (w 0x202203ec027025a 0x9ec44586d50696 0xbc0418097045e 0x164c49981db146a))) (q (q (w 0x9243ec818b129e 0x9f401c40db8392 0xd541c4807d01b6 0x18c00a87d908fe) (w 0x27c414385e10c76 0x10fc21e85df0bae 0x33453b8027086e 0x10c26b801b008a)) (q (w 0x74c0c84027825a 0xe415483028073 0x87c1594039802a 0x74c0f682a90c76) (w 0x4b401380390322 0x190c022801b0086 0x1c8408f401b94ee 0x9e67b80151122)))) (q (q (q (w 0x9c62c82090401 0x18e40c884d70c86 0x9e53b801b0ba2 0x316410482010321) (w 0xe8a01cc1910c86 0x88402e856b077a 0x10fc21e802e8087 0x365c2a080970092)) (q (w 0xe8c367800906aa 0x5419184d700d6 0x8c05388aa808b 0xe2c1c1844f020a) (w 0x2a0c58a86250a82 0x3ba40218045067e 0x13a40dd82fd153a 0x17540c884d70c86))) (q (q (w 0xc8c31c82a9055a 0xe43ec8015004e 0x8e53b801b0ba2 0x24943908b7b10e9) (w 0xf2c1e3868d10ce 0x1eac25680e502e2 0x1f8c41488a51046 0x3ba430785bf103a)) (q (w 0x9dc4f9404389ae 0x294c296846d05fa 0x5401184eb0086 0xc8c09180270072) (w 0x18e415481910c86 0x8e53b801b0ba2 0x38a013c7430f4d 0x86c76b8ea91dd2)))))) (q (q (q (q (q (w 0x137c01181db03ea 0x6c2e886390322 0x6445a0802394ee 0x10e0f6831e8073) (w 0xc7c0f6801505f9 0x176a022c1910046 0x22a2024c621086e 0x176c31283ed0a66)) (q (w 0x24b41d384eb14ee 0xc7c10c821b09ae 0x288c5d6405d8092 0x18e321844f0a2e) (w 0x187c03183671151 0x12402e85cf0bf2 0xc7c1d3821b0432 0x1144c98015125a))) (q (q (w 0x64401184d70c86 0x6c01c84eb14ee 0x10c00a813a808b 0xc84091804519ee) (w 0x29dc0c8802303a6 0x1a2c51988268087 0x20a43d586551552 0x543ec88a11042)) (q (w 0x24ac47f89ab0212 0x74c26b83210086 0x13ac53b81910046 0x1a32011c01b0072) (w 0x37c1d98027804e 0x76c05083f7089e 0x20cc281850b0012 0x5fc435824307ae)))) (q (q (q (w 0xd3c04183030092 0xc426f864315ae 0x13ac0c882630046 0x3b9201cc4d70036) (w 0x24741eb8009022a 0x6f2021c1910c86 0x6d402180458106 0x33dc26b80230a16)) (q (w 0x10e00d84eb05f2 0x11667b80450489 0x12621b846f14fd 0x8c32180430089) (w 0x64417c84d704c6 0xe601c82f90092 0x10e3c8846b1311 0xe41378ae70606))) (q (q (w 0x6c0c8803109d6 0x11627481cc8073 0x6c0c882630072 0x39e40f440398062) (w 0x20743fb80310fc6 0x18e0f487f680bb 0xe4035c01500b9 0x113a01cc02309ae)) (q (w 0x140c28580a11006 0x114275851110d6 0x6c2ea819104c6 0xc401182af018a) (w 0x1ac26b89ab0072 0x172035c02309ae 0x304035816502f2 0x135c01c82af0192))))) (q (q (q (q (w 0xe6018802314ee 0x4741b38115089d 0x17f4275835b0606 0x388c2c385910b9e) (w 0xe4480863b0c72 0x6c0c88a770062 0x142c567844e8073 0x334c2e788890486)) (q (w 0x18ec31c859118b6 0x5401c8dcf0c86 0x29dc00d819109d6 0x1760c88a7717ba) (w 0x1ae41483971011 0x29ac3fb81491011 0x135c03ec81d1052 0xe402e807c812f))) (q (q (w 0x1aa02ec4d70046 0x114124821f0c76 0x29dc26b801500ba 0xe4011801b0322) (w 0x1eac19787ca808b 0x1f8c70f87f71012 0x1f8a02ec8291b9e 0x373c031c81d00c6)) (q (w 0x135c0118039008a 0x29dc71189c2808b 0x1fda035c4d700fa 0x4640b4880900ea) (w 0x76c10c836b089e 0x1a5c68382410012 0xaac04181810c6a 0x247c01085d10baa)))) (q (q (q (w 0x190c2748dd70366 0x3fc00a8a7709ae 0x1241ab8a2a8043 0xaac2ed82ed0c1a) (w 0x1ac01080ff07ee 0x6440118039008a 0x9943b340498036 0x13ac706898480eb)) (q (w 0x11403580150042 0x6c0c880230072 0x34ec120407d8c86 0xaac03e826500ea) (w 0x5401084eb03e2 0x64401c806b0c86 0x286011801b008a 0x124004807500f9))) (q (q (w 0x13ac00a80a11936 0xe4022806b0042 0x2c8c00d81910046 0x114035802109d6) (w 0x29dc0c880230072 0x20ac16d40218036 0x190c0d28bf113ca 0x190c66240238042)) (q (w 0x35ac0de403984d6 0x373c43740459b9e 0x22d403d88888093 0x12401e8177017e) (w 0x8c53b84d7008a 0x9ac3b380390012 0x20c65c40238042 0x8413586430046)))))))) (q (q (q (q (q (q (q (w 0x16ec2af831c8047 0xa0201ec6431ab6 0x14f458d404588da 0x29dc2fb8a55008a) (w 0x8c4c240458042 0x1a9c2af8e5c8047 0x9b401e826d0c86 0x6c27480210046)) (q (w 0x20a473386f48047 0x12626b803d903a 0x2abc01180150a72 0x843218b330042) (w 0x208c6cc89cc80d7 0xc244048dcf0fc6 0x17626b85bf00ba 0x208c4138e671105))) (q (q (w 0x114404807b903e 0x1f6400d84e900ba 0x1160358023002a 0x176010818b1b1d) (w 0x1f6400a807b1141 0x1ac022805d0046 0x2a2011c01b09d2 0x1f6445088970c72)) (q (w 0xb6c4ea85d106de 0x62c53b8643039e 0x6c01184eb035a 0x75c28b40458042) (w 0x190c0d680450892 0x6c01184eb0042 0x373c26b8062808b 0x84321801f008a)))) (q (q (q (w 0x19c443f401f8046 0x1041228083117a 0x7c6e7864304d6 0x8401184eb0352) (w 0x202200fc9850036 0x1764118041809a 0x225a00fc01f0fb2 0x29bc3c8406384fe)) (q (w 0x20243d580e510fa 0xe9400a87d90fc6 0x13ac022801f0a62 0x6c3218dcf0046) (w 0x28fc010401b8042 0x6a00fc01b0c86 0xd62011c02105ea 0x29dc31c85e10bee))) (q (q (w 0x3bca00fc023003e 0x6c01184ad05ee 0x20a4010801f02c2 0x6e00f84d7103a) (w 0x20a200fca77084d 0x7e00d801f0bfe 0x135c17886270079 0x32fa00fc01f0036)) (q (w 0xbbc00d4021854a 0xcf4403401f803e 0x25a011c9450f7e 0xa9453b8ba3003e) (w 0x5340b240458036 0x27e4075891680d7 0x20743f188271d0a 0x1ee4fb837d1436))))) (q (q (q (q (w 0x373c2df81850852 0x2e8c09184d7003e 0x11400d832114ee 0x25e0c2848a80fb) (w 0x29ac50d893d1496 0x1f45ab83d305e6 0x1146e783210246 0x6c00f8a771746)) (q (w 0x2e8c0c2407d89ae 0x28626b8a770036 0x20344218add0ff5 0x6c00f8a771746) (w 0x1cb2054c07d09ae 0x1ea05fc5db07a6 0x16fc2fd87f7026e 0x2a405080bf1b9e))) (q (q (w 0x373c21488910daa 0x135c00d801f008a 0xb7c024401f80fa 0x7c162863905c2) (w 0x1ce200dca770036 0x316c2b7401f8d3a 0xd7408940458ace 0x3cc3f440498d82)) (q (w 0x1f620e8ba880f7 0x28606580c911cd 0x115422d88d51035 0x24c01a8b588153) (w 0x166c03e8b18806b 0xd2c408407d8a5a 0x326270881e817f 0x432066cb5b1049)))) (q (q (q (w 0xcb440440db9b36 0xb140c840dd8f86 0x3d601889d081c7 0x1f8a07fcebd0fcd) (w 0x19c457c41059486 0xd9434e867c8213 0x102c15c803301a6 0x2f4340810f0222)) (q (w 0x117c0ba8aa50d1e 0x3434081108067 0x2e7c0ba80330d1e 0x21d2006c45f01ca) (w 0x1bbc27c403388aa 0x1400d8c9681a7 0x43e2df89c4821b 0xc8419182a51431))) (q (q (w 0xeac1d885508223 0x45600d86448227 0x28b208cc6c71a1d 0x32bc3f5411d8c96) (w 0x1fc449188a2823f 0x206c44d8e630fda 0xa1c46d83230246 0x190c15980148243)) (q (w 0x4ee0f188ae825b 0x31ca09fc73f0a55 0x1aa40f541498b3e 0x135c1f98ab88297) (w 0x15fc55d8658829b 0x221c1ad41618b32 0x4dc24741699796 0x120c3c3416b87ba)))))) (q (q (q (q (q (w 0x22f408487930f2a 0x6060028d208213 0x6c40f6826718d5 0xae780802a8307) (w 0x1c3c38486df1cc9 0x6b61e9865c834f 0x191a07dc0fb0301 0x27d43e841bb8b52)) (q (w 0xadc72041bd89b6 0x18546b485270a4a 0x1ba42bc85e30c9e 0x1b2c32387590aee) (w 0x178c22e864f0efe 0x118423288910ec6 0x6fe0de87d10c9e 0x6fc44881bb1721))) (q (q (w 0x1f442f1864f037a 0x23244578e468377 0x202c27241bd83c6 0x198c0c4869b1b86) (w 0x371c0de824d04a2 0xfb452041bd83c6 0x6fe00d835708da 0x2c541ad883f0895)) (q (w 0x168c35f41c98036 0x946a88094839b 0x960f68c6b099e 0x190434a878f1bb5) (w 0x31b42ce817911d6 0x23ac29c8cf7004a 0x189c1a78c6d004a 0x9140da88fe804b)))) (q (q (q (w 0x22fc09181730106 0x75c182854319ee 0xc0c15f83210b3a 0x31b40eb8031004a) (w 0x11a44c341b58c4e 0x940da817e83a3 0x14b41e882b2804b 0x1674018802519d2)) (q (w 0x178c38f402598da 0x267a0dac1d10f6e 0x1ee43f887d101ca 0x33dc1628021036a) (w 0x146c0188a990322 0xd3c012817d04de 0x189c2408c6d03ae 0xc14296831c8043))) (q (q (w 0x5f4018802103da 0x86636834f004a 0x35aa012c6df15b9 0x6d60fd85a11afe) (w 0x18a20e8c97d0645 0x131c6b941d388b6 0x7be1278a8083d3 0x39450d830d0599)) (q (w 0x820f9c6410d86 0x129c2f2402184e2 0x80615f891e83ef 0x121210bc4cd0841) (w 0x11844fb4219884a 0xf240c48de30dd2 0x34542798259079a 0x202210ec8910daa))))) (q (q (q (q (w 0x33c422742238062 0x3dc4e142378a02 0x8e601882050012 0x281a12cc59f1c95) (w 0x22c42a94277871e 0xf6c2e642798ae6 0x1d2432d86e5051e 0x16ac2be85f30e8e)) (q (w 0x1540098211038e 0x349c1198c1706f6 0x1e0439a86410d66 0x155c1d6877d0eae) (w 0xc402f427d89c2 0x9fe2f1877280bf 0x1eb2140c59d0fb1 0x52441242838062))) (q (q (w 0x12a425589288293 0xa3e0f18c26850b 0xa4c14482910379 0x1e0414786b30e8a) (w 0x2c5430541bd8c82 0x2092148c4c50982 0x20dc41242af97fe 0x22141628d448567)) (q (w 0x264c54c8031022a 0x5ba15ccc570636 0xae40918083129e 0xc43d689931532) (w 0x1844190416f822a 0x454018808302de 0x6442ff888482df 0xae616e81cb0636)))) (q (q (q (w 0x45415c816f0489 0xc7a0b7c99318ae 0x8f6041823d0c22 0xbc2c9835506d9) (w 0x81c2ee80090c76 0x35a46ef42b98636 0x10cc41388230c9e 0x1b040a7870d0ec6)) (q (w 0x1eb440d87e3149e 0x232c017835d0062 0x26415c8321050e 0x17dc2f089030062) (w 0x6440ea81cb1966 0x8f411f81f91b6e 0x16746b581910396 0xc42d1896b1b6e))) (q (q (w 0x388c1fd858883ab 0xfec2e98638847b 0x175c2f081208573 0x8f418289a90572) (w 0x7b46c98323063e 0x168c2ce896b03aa 0x240c0b741218062 0x32d2090c1211326)) (q (w 0x98c0c88bd30bfe 0x486090827104d2 0x9c41348cb70321 0x259456d8e2682df) (w 0x7544ac819083ab 0x7ec52c859d1a36 0xc40b783c1106a 0x7b41fe416f8242))))))) (q (q (q (q (q (q (w 0x486018812102de 0x129c6818edf13ed 0x317c17c863b13c6 0xc41fe818f0436) (w 0x23742fb830482df 0x27244e841d58062 0x8f60c78031069e 0x17843928e630fe1)) (q (w 0x129c18f8637050e 0x286417c821f0246 0x206c1a781111202 0x446018816f031e) (w 0x398c34a87d502e5 0x116c30b876b04c7 0x129c39242698ca2 0xc7c138c21b0c76))) (q (q (w 0x48440d8269050e 0x9a6018811102fa 0x9a409182710645 0x98c39542699036) (w 0xa1c1918123092e 0x221446e84a7129e 0x9a42f0863916ba 0x484018816f1036)) (q (w 0x98e17c811102fa 0x36ac3188a7510b1 0x241c18f8db303b6 0x1a3c34882870cda) (w 0x3cc044817513fe 0xbe413187f10f3e 0xc43ec80151036 0x446088817d0242)))) (q (q (q (w 0x3adc5598047014d 0x2d6c110834d11ae 0xc0c711815b02fe 0x8f4191818b031e) (w 0x5bc08881d5063e 0x20c15340478062 0x141c2848037005e 0x125432284bf0012)) (q (w 0x2645f28047028e 0x1bcc275815b02fe 0x388c15c85890bee 0xc8c0c5818f0606) (w 0x75418f8287047a 0xbe018816f0222 0xc43f140379532 0x76c3368ec8808f))) (q (q (w 0x6740ba86b10d1e 0x20f432b88408133 0x1c4c32284951072 0x221409184a7104a) (w 0x253c31c8cb30ab6 0x394464382bf12ca 0x206c4e88403058a 0x33f401781210062)) (q (w 0xa944424111806e 0x12d426e415b8bfe 0x230436081250e4e 0x2343e18521059e) (w 0x209c04c817b01d2 0x36643c88da7103e 0xdc67e81110fb2 0xa0c09080311036))))) (q (q (q (q (w 0x266044809881d3 0x36044800d1225 0x5fc0a980991096 0x4443ec80e9013a) (w 0x48440d803719fa 0xc43f187ab0506 0x3a636381908133 0x166c70e8761076d)) (q (w 0xb3402485148223 0x32cc52c82870ba2 0xd743c14049876e 0x20d4501855f0a26) (w 0x253c024859f0b4a 0x9ec0e581d70222 0x26f40c840498062 0x33f43d68049129e))) (q (q (w 0x48401b8099008e 0x100c01780311036 0x33f43d680490322 0xdc01781211036) (w 0x12602380990062 0x36241800d0f29 0x4463cf8a1f1081 0x224488400d801a)) (q (w 0x2263d787871732 0x22400686510221 0x5fc3ec81531d16 0x26427881211036) (w 0xdc67e8049008e 0xbc074815b104a 0x3601887ad0132 0x1f643d6894f0211)))) (q (q (q (w 0x4840188037001a 0x1240bf8e8b0092 0x1f62006c0370242 0x37641a78249182e) (w 0x76c0e78099129e 0x48462e855f0806 0x25940348a7d069e 0x27441628e51190e)) (q (w 0x240c00680370062 0xa2c4b7400d805e 0x28740b8402f852a 0x1262ef8824806f) (w 0x1a61e984df0b8a 0x8bc3c582570c31 0x19476f40898466 0xcc4146831480cb))) (q (q (w 0x3a626b8a628133 0x16e2084ceb51049 0x19445f411198b6 0x2092092ca430243) (w 0x1944a6410d821a 0x27e43b88a9e82b7 0x5be0328891146e 0x24120d5c46b0355)) (q (w 0xcbc18a41cf8c86 0x119c4d041d5826e 0xfcc41241d788c6 0x8be15088248443) (w 0x209211ec5ff1049 0x13a441242578bb6 0x9a62df860884c7 0x13ba138c8cb1049)))))) (q (q (q (q (q (w 0x1941a542838b7e 0xa962df82b08543 0x1372153c5bf07fd 0x17dc41242b180ca) (w 0xb662fe88248573 0x184a16ec0650c2d 0x19430a42e780ca 0xbfe1f6882485fb)) (q (w 0x2092180c3f11049 0x174c412430587f2 0xc7603285b0860f 0x18ba196c0650c59) (w 0xaa4412433180ca 0xab615688248553 0x13b2155c2ab1049 0x16fc4cd43358b7e))) (q (q (w 0xcfe03289f6867b 0x20921a5c0651479 0x194448434d95aa 0xd96032889486b3) (w 0x190206cc0d91049 0x1943bf436780ca 0xdbe032877c86db 0x1e021b8c0651179)) (q (w 0x2774412437380ca 0xe260328a1a8707 0x2b1a1c5c5bf1631 0x1945bd438d8b7e) (w 0xe8e2df8b04872f 0x20921d3cb531049 0x1945e043bd96be 0xf0e60288248783)))) (q (q (q (w 0x2c421e2cc011049 0x2f8441243d18b7e 0xf6e2df860687af 0x20921f3c065113d) (w 0x19459743e997ae 0xfc649c882487db 0x20921f9cc8b1049 0x35bc41243f791aa)) (q (w 0xffe2df8a8a87f3 0x2e5a200c5bf18bd 0x16fc6be44038b7e 0x10764da88248817) (w 0x2092211cb491049 0xe1c41244259b5e 0x109e03289a6870f 0x2092216c0650ef1))) (q (q (w 0x293441244379c46 0x1036032840c887f 0x305a221c065184d 0x19403f444580ca) (w 0x11260328e0e80ff 0x2462225c06513d1 0x194109444f80ca 0x117e0328e848427)) (q (w 0x1f5a234c0651749 0x194241446d80ca 0x11fe2df8b2a88df 0x3892241cec31049) (w 0x27c412448580ca 0x122e2df8bf2813f 0x23a247c5bf13c5 0x19fc412408f80ca))))) (q (q (q (q (w 0x636032818c892b 0x10e225ac0650d55 0x19451244398b7e 0xefe2df83be898b) (w 0x215a1c0c5bf0701 0x16fc20a44cd8b7e 0x5060328140882b 0x2092103c2071049)) (q (w 0x194405401d803a 0x12c6258882489bb 0xa2083c1071049 0x574412402980ca) (w 0x13a6305882482bb 0x158a276c06513f1 0x16fc01d44ef80ca 0x10662df84188077))) (q (q (w 0x2c0a279c06510f5 0x16fc41a44fd8b7e 0x140e2c488248a03 0x2fb2282c9411049) (w 0x19439445078b7e 0x142e0328a388a13 0x42a288c065154d 0x19435e410b80ca)) (q (w 0x145603285568a27 0x2092292ca8d1049 0x1944e94417882e 0x13e032804e8a57) (w 0x2ba224bc065092d 0x1943c1452f80ca 0x19e03280668a63 0x16ca0abc1571049)))) (q (q (q (w 0x16fc0cb45398b7e 0x14ee2df8b8c832f 0x23d229ec6bb1049 0x1944a1453f80ca) (w 0x150e41f88248a83 0x20921fec5bf07f9 0x284412454596fe 0x152603288628143)) (q (w 0x20922a9ce7f1049 0x1942ca45579746 0xe8603283a08ac7 0x209200dc01b1049) (w 0x18441240a98152 0x159e0328ef680c3 0x2fa2b7c83b1049 0x45441240bf80ca))) (q (q (w 0x15de0328a56822b 0x8d20f7c06503dd 0x16fc03e423580ca 0x15e670d882480fb) (w 0x39ba2becbd31049 0x5a4412458380ca 0x7260e4882482d3 0x3ea0c0c5bf0301)) (q (w 0x134c41240fb8b7e 0x16162df89a289a7 0x2092015c02b1049 0x1940d341bf837e) (w 0x16264868824834f 0x20920f9c06503e5 0x1944bc414d829a 0x876032821c8b1f))))))))) (q (q (q (q (q (q (q (q (w 0x9f212cc2591049 0x194147427d80ca 0x19603281bc851f 0x29620dec2911049) (w 0x6ac41242918b7e 0x12e625c88008357 0x39aa2c8c1db0a15 0x88464c43e987d2)) (q (w 0x18e42c586048b2b 0x138470045978c76 0x207c41085a586e6 0x16c622d88408b57) (w 0x1b522d9c32f0659 0x38843e845b786b2 0x171628e8d268b7f 0x12a42e7c3cb1bfd))) (q (q (w 0x174e253833e8ba3 0x38fc19f83290ba1 0x3b743f045d199f6 0x158a2eac80f1022) (w 0x115419f45d78526 0x176e1aa86f88bb3 0x17765cc870b06d9 0x4d40b980550f2d)) (q (w 0xcfc1bb82850cb6 0x19c42ee80ed01e2 0x12c22eec3710e32 0xe1c2da45df8732) (w 0x206c39288268b6b 0x32b431b85e10b6a 0x16d625f84a70b1a 0x1c922f2c73506e5)))) (q (q (q (w 0x206c2c686370bc2 0xa822f9c4a7104e 0x92440485f7933a 0x37c58385bd050e) (w 0x8844dd8387055e 0x12fc2da85f30036 0x163431d84c30b1a 0xac2066c58d019a)) (q (w 0x1c84253806d08aa 0xe1e2c6863b06b2 0x33606683ff87fe 0x357a29bc5371695) (w 0x14de2c68537157e 0x206a2dac5d900d9 0xd643908497003a 0x16341ff863b094e))) (q (q (w 0xe1e1c38827019a 0x14221ffc5bf1081 0xb2a284c3670dbe 0x1f9a2c6c2cd1be6) (w 0x14122dfc7df0742 0x116c32b45d98a66 0x81c06284248be7 0x23b21e1c3c3055e)) (q (w 0x15fc21182b915da 0xdfe1bf88508847 0xcf22fcc3dd16d5 0x304152433d8c42) (w 0x30619081650582 0x90470181f10505 0x6cc0c88643048a 0x99c0718a528483))))) (q (q (q (q (w 0x23f41b840e384da 0x8c4db88188583 0x26cc492836e8bf7 0x17fe1ac87208bfb) (w 0x181668c88ef092d 0x16ba303c5730b49 0x40c0c0460988b6 0x184669b88608c17)) (q (w 0x8e2fd80230fe9 0x16021ffc3ff1009 0x45440d45818b32 0x337c17881188bf7) (w 0x184e54281908233 0x91230acac30541 0x11ac4b4461784da 0x5d230ec2e10aca))) (q (q (w 0x1b7c34a82a112c6 0x1886071856482eb 0x8c315ce3f1011 0x49e07081268047) (w 0x4e41ca86e70d05 0x169428a83ad00b2 0x168c0d486168273 0x18b600e84368c2f)) (q (w 0x107e20f84c90c79 0x3462264c01b09b1 0x332a317c17110d2 0x98467d463184ca) (w 0x13e41c885cc84c3 0x5cc43482a08723 0xfac38a849e8c6b 0x6e60c581b887d7)))) (q (q (q (w 0x10c231ec8f902e1 0x190c65e464189a2 0x10b621688088c97 0x6ba31ec1370c79) (w 0x203440c88110bc6 0x16dc05f41af902e 0x47205fc5e308ba 0x2fe2f180bf0b5a)) (q (w 0x347423285271139 0x9fc4fa833b0672 0x2fc25984b71d32 0xa8205fc1af0bc6) (w 0x171c0c4427f84be 0xd9c2f486df04fe 0x17f422e833b0672 0x6bc05f8c3b10a6))) (q (q (w 0xca423085ce817f 0x2fe05f8828835f 0x208a19dc59f0229 0x8ac207445d809a) (w 0x3cc0ad836719f6 0x3bc0d082ce8b6f 0x13e41bc82e68b8f 0x58466e44f98a42)) (q (w 0x7fe0ff898a82c3 0x190c1338111099d 0x190c34b81b88223 0x321456e87f6899f) (w 0x1f8c4148a430246 0xd9c34a86df1012 0x148600d881b002a 0x148421b84910a05)))))) (q (q (q (q (q (w 0x5426484cf09d6 0x217424b44cf9ba2 0x63433887270996 0x1f8c018880901ba) (w 0x206c07980f101da 0xe243e187f709ae 0x209c3c88c41079a 0x290c17687e2831b)) (q (w 0x21942f844cb8d2a 0xcc420982bb05da 0x1ba4414875d066e 0x115422b84db00da) (w 0x1e441e683c90c1e 0x1b45d584768663 0x18a41588829094e 0x26143e186430662))) (q (q (w 0x3104265872b0eee 0x63426b881b0fee 0x206c09089ee831b 0x2f22198c4d7031a) (w 0x140219bca430246 0x6e018801b12fa 0x2c2a061c0c30219 0x111201fc0ad007e)) (q (w 0xdcc48389751cbe 0x1c9c019844c815b 0xf2607c844c8067 0x1f6430c8ba706cd) (w 0xb1419e43cd8fda 0x104e26b84d2867b 0x2662058c0310161 0x16840dc445789ae)))) (q (q (q (w 0x132e26b85948373 0x13ba1f5c4d707d5 0x2b641a444d38612 0x1b7c35981730693) (w 0x148649d83670ce2 0xf0a2cac221093d 0x179469345f180c2 0xb742e182cc8bcb)) (q (w 0x17f606f89c08b87 0x109c0598329181d 0xc522fec5fd0ac6 0x21d230cc31300ae) (w 0x1bf4042464f8842 0x12ac14283530cb6 0x9f42d240858952 0xd4e2438b8684fb))) (q (q (w 0x2c542878e2d0505 0x132432180e3087a 0x38e2b2852d09ae 0xa4c16589910631) (w 0x1b140b980830fc6 0xa8218cc867029e 0x346218cc3190daa 0x1b8a21ec75511be)) (q (w 0xeac02a83d908ca 0x5cc52e8e210562 0x12bc33887190e4e 0xa60148808890f) (w 0x642255c1ed1326 0x1946136850f9c4e 0x135c0c284a71abe 0x2b242cb89968cb3))))) (q (q (q (q (w 0x16ae62b81db0b56 0x357c31d85710cb2 0xa0c32184a7030a 0x16aa32cc4d70992) (w 0x135c26482830c86 0x194431d85711abe 0xe4c33445ab9abe 0x123400783e30dd6)) (q (w 0x42c1c484ed08be 0x42e1b887190256 0x16ec1248e150a99 0x138408980d30a36) (w 0x1f0c55f8ac9103e 0x118439987450216 0xdb41b98e6708ca 0x13243218827067e))) (q (q (w 0x42e2148b4509ae 0x132414185ab0b6a 0x153632c882109ae 0x146c08e85e901a5) (w 0x1ccc2dc85bb0ae2 0x1d14089857706da 0x138419f837306fa 0x132432180e3103e)) (q (w 0x202432c882109ae 0x2d142a688290042 0x15c432940e38852 0x38c413803b0c8e) (w 0x153441480211012 0x135c26486430cb2 0x13b2010c429168a 0x84c1ec8bc90246)))) (q (q (q (w 0x38e1ac87710a8e 0x38c01d874f0145 0x20a40c286f506fa 0x28e3d181fb0b4e) (w 0x15fc19a8a010c25 0x28c3d181fb1316 0x2d1426b84c90042 0x92418c40218852)) (q (w 0x76c70a82431012 0x1f8c288850b0f56 0x387c26486430402 0xe84041804f0f86) (w 0x2d1426b84c501be 0x28e01087f70852 0x13b402a83e31429 0x1c6441481851426))) (q (q (w 0x28c0c840e386e2 0x38c0b083350c2e 0x131422f8083001e 0x13242a387a30742) (w 0x387c3fb8429168a 0x165a051c4d70042 0x11c40364113957e 0x44c28784a70216)) (q (w 0x135c26482830322 0x13c3e180a31042 0x843fb8429168a 0x90c2c887e28217) (w 0x44e321826d13b2 0xe4c1ec83e30dc5 0x1bd450984ed06fa 0x1c6422f8829030a))))))) (q (q (q (q (q (q (w 0x2fbc085426d86e2 0x20c007811304da 0x132432183a1098a 0x387c3fb8429168a) (w 0x28c41084d70042 0x1eac17683da8043 0x90c210821b11ba 0x117c414808316e6)) (q (w 0x174456e88c70652 0x92462c87f71c3e 0x13243218cfb1c7e 0x208c2148b4509ae) (w 0xdc433883590daa 0x63c01888090042 0x36ec1d087f68147 0x341c041809300b6))) (q (q (w 0x10a45a28643048a 0x92441182610f22 0xc4404802119f6 0x209c73385ae80b7) (w 0x6940c882df05c2 0xc440480a300b6 0x2fa02dc0211046 0x321c17781fb1966)) (q (w 0x208c2558191058a 0x7b401440a38396 0x1eac0518dd105f2 0x306416787f701ca) (w 0xa60c987e30c86 0x1234051c0550cf5 0x376c257812b079e 0xa426440bf8f86)))) (q (q (q (w 0x1b0c1ac86d509ae 0xa602d802106ce 0x6240d182bd1859 0x20840b98bbd0d46) (w 0x14ac4f3825f04b6 0xa1c1658cfb1c7e 0x1b5426b84c90c86 0xdb43ac83670d86)) (q (w 0x3ac05f801b1012 0x1c6402d87e301de 0x208c1ac83710ce2 0x10a45a282250042) (w 0xc8404988fe8217 0x33ec3c88249048a 0x6c404810b04c2 0x190c07780eb017e))) (q (q (w 0x208c1128429168a 0x841b887190ce2 0x24e014805b0fc6 0x1f0c00d81751011) (w 0x190c04983890256 0xa41b38429168a 0x33ec38888088037 0x20c3e182450492)) (q (w 0x6c3d588d912a2 0x19c42148b450c86 0x16c3f1802106e2 0x20c4c7401b8052) (w 0x1fdc70f88c70a16 0x16c3f180290036 0x132432183710ce2 0x6e2148b4509ae))))) (q (q (q (q (w 0xf0419581ef0311 0x1f8c33388a11c7e 0x1b54046808b01c2 0xd641d084c50a22) (w 0x9542b288228043 0x843fb40298492 0x1eac3ec8429168a 0x2282010c01b002a)) (q (w 0x16e00d87d90542 0x5ca049c0291141 0x1b54433888b1166 0x6c3ec809300b6) (w 0xf4c04b405b8042 0xa0c296823716ca 0xb4c1b585190a2e 0xc8c18f812311fe))) (q (q (w 0x2d1426b84c90c86 0xbac0c8877b13ca 0x22049c42905c2 0x64c28c80d106d6) (w 0x76c0fa822d0506 0x1324321877b0126 0x23cc44587d909ae 0x24e17082eb0322)) (q (w 0x12340b883ab042d 0x219c257812b0562 0x1b7439386d511e6 0x1f0c0148092812f) (w 0x10a45a286d5012e 0x228401080150f56 0x1f6402d808b011a 0xa4150405b8036)))) (q (q (q (w 0x16c00d87d91142 0xe2422f82168053 0x4ac046808b067e 0x19c43e18ddb095e) (w 0x3a44411405b86e2 0x18e41ba83cb0c02 0x20a42538093850a 0x85c32d864f067e)) (q (w 0xe2422f80e1024e 0x129c0498184812f 0x138410988288127 0x714244806d0b82) (w 0xd8c1e383ab1046 0x115423184670842 0x1cf43788093067e 0x4c45de865b0cd2))) (q (q (w 0x183c046808b012e 0x1c641ac87710e42 0x24e1b6873306e2 0x16e42dd891514c9) (w 0x95409188231672 0x24c27981730492 0xdc41b3867100b6 0x13243218029103e)) (q (w 0x1eac2148b4509ae 0x1f644508021002a 0x7dc65040298036 0xa4413803d1cce) (w 0x1eac3ec84d71142 0xd2a014c01b002a 0x3941c48123156a 0x1eac01080290fc6)))))) (q (q (q (q (q (w 0x1fd200dc01b002a 0xa12010c80d026e 0xafc12b40298cb6 0x6ec3e6403d858a) (w 0x2c2c2ef405b8fa6 0x8845a888888127 0x91a04bc01b0826 0xd6a068c245141a)) (q (w 0xa9a085c01b13c2 0x8fc3ec41138196 0x68e0d0867a824f 0x4320d2c01b0c89) (w 0x32c0b141bb81f2 0x3541f7844d06b6 0x13b2065c01b01f2 0x3e600d838915fa))) (q (q (w 0x346a0b1c1230a5d 0x1c8431441cb8036 0x4c1f3421390ce 0x22c43fb40118022) (w 0x1164219422d8246 0x198437280f106c2 0xe5425286f7168a 0x169428a83ad071e)) (q (w 0x1c3440e8123045a 0x172420483d306e2 0x1d5c27085cd0176 0x16428a422d86de) (w 0x29ec40d423780ae 0x2c008893108ae 0xe5437b86fb0cc2 0x145409c83ad071e)))) (q (q (q (w 0x2e419381db0b4a 0x19c411b822d050e 0x1f6409184e106e2 0x2f0a008c7f7103a) (w 0x6c26c4139977a 0x8fe00d881a845b 0x33fa0c1c1830fb1 0x12fa121c7ab0036)) (q (w 0x91621b85050a66 0x1a6160828700d1 0x68a123c1f7067d 0x1f620d1c133025e) (w 0x2f243ec4261866e 0xafe37a87ba84db 0x19b438585c30861 0x17743b442c59102))) (q (q (w 0xebc32042d397b2 0x1c341bb801300a2 0x14c41c4815b067e 0x8fc07382ef86e2) (w 0xc042a242438486 0xc9e25384368633 0xa12009c0130cf5 0x2e6c1bb85f90d3a)) (q (w 0xcde1b8833f0e1a 0x196a121c2430f55 0x190c0ba43939d9e 0x85411f41758366) (w 0x8042bb82408757 0x88c0ba80df05d2 0xd9c12180150036 0x80673a82ee82eb))))) (q (q (q (q (w 0x90611f83ab02ea 0x1b0c3f188930fed 0x25943d043ab86ce 0xe2409183ab07b3) (w 0x206c73a824305f6 0x9040ba80150036 0xe944c241758486 0x1b6430a88288483)) (q (w 0x2f22162c2c50c9a 0xcd43fb8ad10936 0xb7c17487fe874b 0x90c07d80950486) (w 0x116c177409583fa 0x152475c816d104e 0x25407dc3710ce2 0x136411f83a50612))) (q (q (w 0x540ba83350036 0x2f2204ac9850486 0x9cc32181fb1b0e 0xe9674e824283fb) (w 0xb121d5c0f31091 0x209c3f1845b01e6 0xe943fb823f1012 0x136404a87a303fa)) (q (w 0x25612180150036 0x129c2f086390075 0x207c41384970882 0xd6439087631046) (w 0x6c0ba80951036 0x33446e88242812b 0xcd41218015012a 0xbb412141fd82ea)))) (q (q (q (w 0xf6e0fe8984858b 0x290c5ba81a30755 0x2743fb881f0fc6 0x19c440d822507b6) (w 0xb141b386c306e2 0x540ba801b012a 0x192c0c8409d8486 0x2b440da8493164a)) (q (w 0x2540fe809d121e 0x90c00a801b09b2 0x11b204ac175066a 0xf3c33d409d8bfe) (w 0x202401d85b28347 0x319c41485710fee 0xe941ac87711902 0x90c1768243002a))) (q (q (w 0x5410483a483fb 0x209a0fec1fd0486 0x206c121845b1ba2 0x3ec40d42098036) (w 0x6c73a881a874b 0x7f440d820905de 0x355409642098036 0x54104818b04ce)) (q (w 0x4b60fe81750486 0x19c40b8812307b1 0x17cc41141fd86e2 0x4b411f86ff103e) (w 0xe4a104c24302ea 0x1fc14280ed01e2 0x16c443c885307ba 0x206c22c845b0ff2)))))))) (q (q (q (q (q (q (w 0x1441e38072847f 0x290c1d581a10b9a 0x1fdc270829316ea 0x116441188210fc6) (w 0xdc4338881f0402 0xd9c361836f0eae 0x206c04a8175025a 0x290a039c01b0412)) (q (w 0x207c41087e30022 0x54112822d0902 0x5d41b886710486 0x6c104881b012a) (w 0x7f2008c0730612 0x1ce12180f305f6 0x202404ac82d1051 0x2b7c0c6412d8fee))) (q (q (w 0x7f6008824302eb 0x1402104ce150485 0x7b6008803103da 0x441168e1503f9) (w 0x3ea0fec243002a 0xc440d88eb05ee 0x7f4121801503da 0x90a008c01b0022)) (q (w 0x99c3d940fb85be 0xddc00c84d083db 0x53c2198c3d059e 0x1b540d384b70266) (w 0xcbc56e86050c5e 0x2afc23b85d8829f 0x4412184371cee 0x4966208124834f)))) (q (q (q (w 0x6c40d80fb0fc6 0x8e4155891e83fb 0x341c0e788330012 0x190c0d9819104ca) (w 0x182441341cf8022 0x206c404862b0972 0x6340118ea70036 0x7f60fe822d0486)) (q (w 0x1f8c00d81251035 0x49612181fd05da 0x9ac01c82590fdd 0x6c321818b0352) (w 0x6a612180150022 0x8b4121818d024a 0x63600d83a4824b 0x7f612182f301f6))) (q (q (w 0x126c24982190c19 0xb942418c830ad2 0x190c131804503e2 0x90c00a80110036) (w 0x7b210cc22d0322 0x261412180150c86 0x6441218015039e 0x63409281fd0432)) (q (w 0x7f40218190839f 0x20b43ef4043839e 0x5dc01f41ed8fc2 0x290c0918166807f) (w 0xdc433881ed007e 0x10c0bb807904ca 0x90c00a801b1036 0x49416281a71052))))) (q (q (q (q (w 0x8b40e781fd0322 0xfc0d48240807f 0x95a01fc243002a 0x44117823d186a) (w 0x3b2c2b54043845a 0x10c0c881f10b0e 0x8b412180150c86 0x8e011824305d2)) (q (w 0x3ec0c887a31309 0x33a021c243002a 0xc1415580f7027a 0x99403a80350012) (w 0x10c0bb80fb0322 0x8b412180150046 0x8e12182e90022 0x131c2ab8b231561))) (q (q (w 0x261411680110662 0x5433b81b8806b 0xf2021c22d0486 0x8c02181910922) (w 0xf6116803f0022 0x10c0c880110aad 0xf601f8023007a 0x3bfa021c497104d)) (q (w 0x1a5400d881b1cea 0x81c25140758e56 0x4418285610abe 0x10c253863b18ee) (w 0x6c40d864300ea 0xe413587670012 0x8b41218015006a 0x59203ac023007a)))) (q (q (q (w 0x2409e80d502ee 0xd401c826b0ece 0xf42638243002a 0x53a01ac22d00ea) (w 0x206c3fb882708b6 0x1f8c40488290036 0x8c00d881b1cea 0x133c1214035806a)) (q (w 0x8c01f80350073 0x8743a540238022 0x1e440c88c811052 0x261440487f7104e) (w 0xba416f8243002a 0x332408840358486 0xf42d78822807b 0x644404882708b6))) (q (q (w 0x13ac24a801b1036 0x541748035045a 0x90c01f802305be 0xbb4011c18d0022) (w 0x4401c40358486 0x8e011803f006a 0x319400487170a49 0x4400d82a907aa)) (q (w 0x461168243002a 0x5201ac023031a 0x6c40d824300e6 0x8c01a80110fc6) (w 0x90c0ba80148023 0x272011c011045a 0x541048023001a 0x4400d881b0486)))))) (q (q (q (q (q (w 0x46008824305f2 0x29d200ac73109cd 0x44684401b8022 0xd619d881a8047) (w 0x1f6401cc0111a35 0xd60798034807b 0x2a4201fc011148d 0x3bc19581c303ce)) (q (w 0x10f45d7850b1832 0x20843f184c50742 0x20243fb8e1f104e 0x1ae2039c3670d86) (w 0xadc05a829b1b86 0x1e602687d880eb 0x1aa04ec45d0fb1 0xe3406582a70836))) (q (q (w 0x1ae0088177089a 0x1912065c0111a19 0x8c3ec40cf8022 0x3de22384cc81ab) (w 0x48c1c78ca70ac5 0xf4c0f1897f1242 0x48c2ca40fb8022 0x4419f8389094e)) (q (w 0x4961cd80088223 0x27600d80cb0139 0x206a09ec0cb0fb1 0x58c1c4414f884a) (w 0x27440441638022 0x5967038bba813b 0x160a0b3c1730692 0x440a0417581ba)))) (q (q (q (w 0x5040c0848a8283 0x5de0088451089a 0x1429d89b907a1 0x37c0bb80110282) (w 0x5de1b8867114ce 0x19c417788770b61 0xddc014418186e2 0x1c341d08b9b0116)) (q (w 0x1f6440e833f06e2 0xa4353850e8053 0x357c0a08003040a 0x19c411f833f094e) (w 0x3b407883710e32 0xcd40b0881b0302 0x1f8c04e8177013a 0x342421c40298fee))) (q (q (w 0x506008809d066a 0x5d64108c4102e9 0x440a087f71c16 0x13844c685a482ef) (w 0x1d64410881f03c6 0x444fe83d306da 0x5dc26380390fb2 0xa43ce81410fee)) (q (w 0x15dc71e4029813a 0xb1c039881c8283 0xf4c4ca85ca80e7 0x441b6875913fa) (w 0x5dc26387c282ef 0x1e743fb82930a12 0xa6014814100e6 0x16ba039c3d304ed))))) (q (q (q (w 0x208c5d78d19035e 0xd6436a8029104e 0x752014cec10fee 0x1b144798925073a) (w 0x50619786d50dae 0x37ba056cc0f0159 0x2efc2fa41778796 0xcac335874d0ebe)) (q (w 0x6061b687590652 0x6040e381c30bc9 0x1d0c2708e3f19f6 0x154333418194d6) (w 0xe240b98515001e 0x17d414b830d0616 0xcac33581890ebe 0x1d641b886710652))) (q (w 0x33ec12f818d86da 0x298a0d3c4e11c7e 0xa440441a98022 0x48c25080208053) (w 0x131c05780730022 0x48c01081290f82 0x1d0c1b687590fea 0x10c01114d6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,139102583791803),(8,223),(9,2619644833946293886986),(10,4206335084793312657414),(13,1974503),(14,121510666362994),(15,2957639),(16,626455695180450689506892840987),(17,1925295),(18,238052656554043),(19,10589566137372479602730),(20,136352328269939),(21,623996741539576004203577925746),(23,284758549830683712087677796358),(24,1581239),(25,129665485476427084701081691),(26,1058472913675935767),(27,30239925420054),(28,1974447),(29,138555109056627),(30,1974318),(31,1925351),(32,12885827631),(33,193530690240599),(34,8781708649256550039720),(35,1581110),(36,124258908258418),(37,1035949972367917177),(38,7583834159),(39,6107389981),(45,9298276037809067155484),(46,16107700271),(47,76473708774696121416556696),(48,1017931725836279922),(49,132506654679185),(50,4612194984013112729647),(51,68725584355387),(52,445904196563525654),(53,314457465226931374106324128891371036745843),(54,139104932995288),(55,1135026965348057115),(56,1135026965750415424),(58,34456636605016344623243279),(60,11677868097),(61,1035927976699158551),(62,76171514199764863985188979),(63,50583642497083),(66,33853354453474476585771014),(68,747788327763868571996120236046),(71,9150666050929243381894),(73,71032472544650382047158386),(74,16911966267),(75,8744743097464490475634),(76,11585073224685896048666),(78,1892544),(79,1139542662825025650),(80,1139547605325471858),(81,2767218786535970299910),(82,10200997911),(84,986362543550120025),(85,58034933374622454298820744),(86,17780513692762464603753914555699445770),(87,9335052420824926757018),(88,1139547611097399479),(95,856740951137478704002324643846),(96,66497819980831275630149747),(97,1035946122198278258),(99,8634076146022420242579),(100,126451555590243),(101,1892527),(102,1139543211574140983),(103,238),(104,1071955679106089102),(105,886396504000112936418603008072),(106,1925166),(107,8117382631936224346265),(108,9335020892325443477618),(109,119859250954267),(110,105563585749051),(113,5111706996737877806168127817506822),(116,132506923524311),(122,1116998822540869784),(123,64987548226604016281632883),(124,972895723186774042),(125,7342858740377850935391221648416815),(127,981886985562406939),(130,157242377297946),(131,102816619257970),(132,1099002566376079474),(133,968390482211733654),(134,1035946121862733938),(135,9298280541962477576307),(136,986406523545255958),(137,981901281160552563),(138,15973671026),(139,16644243548),(140,1121528814205984961),(141,9187564043226314383574),(142,68727262249052),(143,8634112154473641828406),(144,287),(146,70730351792736862400036998),(147,792727004046802990),(150,16913006778),(156,27505460707176517778759686),(157,91277847448039477437923375),(158,1892398),(159,15053083657681976754216),(160,97020909228056959447998523),(164,1058472919313989746),(165,14905446625006609326090),(166,986406525491798130),(167,986372990856740950),(168,9187564047073665212589),(171,122058341539954),(172,391848905400516646),(173,180238),(174,842269348861263986),(175,93700237342093039540494358),(176,1139543212648317146),(177,120402429534230),(178,19647221518752543628550150),(179,6491118875392857350265696187170822),(180,1058472920589369458),(181,12765664862997775466555),(183,37783175028475312430604314),(186,8633941019889576140847),(187,224308761600093),(192,3894529689302881339743864718106683),(193,8892172917275247042606),(194,16913219677),(196,222104838832168),(198,2515315931222800982376299270463528),(203,70730646814484620961644594),(204,13208413748962376736809),(209,4169171336137829072902),(210,1949911),(211,307045401760622849592098562107),(212,1974507),(213,9187564043225642893426),(214,13651540942794041221170),(218,9298240006267967332527),(221,1035946122064060530),(222,75264155662188648540119154),(223,1121522765482598514),(226,891425031574052344718489616454),(228,75264155635162102235725938),(229,16174997679),(230,1040455772025577647),(232,869297542957056153),(233,1585335796432035869),(235,4169364996969925386246),(236,128103306305670),(244,9335052420824390131869),(247,4362461225),(249,33539064520729),(251,1139477232420061249),(255,9335137998015013806219),(256,12214534231),(265,157788307914781),(266,16643727447),(267,3283862732437419278342),(272,120410953375858),(273,1499200),(282,4362461201),(283,58830448975883),(285,136905372328105),(290,9335174024612539990130),(291,139096341807169),(297,8671014676765061988487),(302,136902150979729),(304,10552596058884471709742),(305,129208120270962),(308,1117027411990839411),(310,129205166882862),(311,106114617417873),(312,842271545871089778),(314,1139544862251368625),(316,109414686451030577359183970),(318,307043890308155370335036063782),(319,175929444278313),(320,16175194158),(321,15705333875),(322,213311497658440),(327,4612167936026800963631),(328,9335169525961721217139),(334,34456525915544701768908806),(336,21475369008),(338,819754100241612915),(340,102816619585650),(342,102816350888050),(343,1017933926738837618),(344,23623073880),(345,15385147570105457541179),(348,139104933027954),(351,1134990675088703512),(352,47834259308566),(361,517963990832963649),(363,940906974040123966614305194044),(364,139104664330354),(366,206716307144792),(369,1585405623944298648),(371,1693419988130267224),(382,206716307144808),(383,118211795902578),(384,120410819158130),(387,134704335839346),(396,1121520566727778418),(398,1657386792527921200),(403,139104931954781),(406,1711436585663037500),(410,15436898419),(411,517970038348251223),(414,16443449459),(415,753752),(418,1441220604597854256),(419,175929444278332),(421,3691397142),(422,1139534964968824946),(425,111832242766699426004688923),(428,413),(434,8121122904),(435,432),(438,420),(439,416),(440,428),(441,424),(447,1612345298024849481),(448,8191336271652905345139),(449,124259646742642),(450,1121528814340202672),(451,139104395567159),(452,213014),(453,76171514199764863985320051),(454,69823657419017042332819571),(456,61484056442545548688442607980019204146),(459,7707625170669437038695704552898632),(461,8634076146574324023435),(464,6107389966),(465,579423041886100378984556101747),(467,9335174018015335997554),(473,1288149352678916118),(475,1053945129088696492),(478,76473745654661923538010226),(479,8744756610466489933939),(480,175926223003701),(481,8338914727845095194738),(482,1017933926738862194),(484,8191327264458147045523),(486,8855473083362115977238),(490,986391134678147211),(491,1121520564580032626),(495,136355549544495),(496,544757696995541912651406917772),(499,517972787932479526),(500,842269347921576050),(501,1035948325248606362),(502,63779392733266),(504,1139547610090455154),(505,1099009712664731762),(507,986407080079450226),(508,1099002568590942322),(509,121510397894811),(510,842273197487636595),(511,104581233963612967367802962),(512,1139547061005746291),(513,76473708756678420748140659),(514,181425458995210),(517,76473708756678420748181619),(518,113652751979878864227467316),(519,238050106335270),(521,986407080079573106),(522,569519521498012310903213572211),(523,1085498914386649202),(524,76171514199764863649734771),(526,986406527370879090),(527,1139540462661181597),(529,9335174030111171895410),(530,986406526230118514),(531,481918149437308975),(534,12885393456),(539,139104932823154),(541,16711606296),(543,1121520564311597170),(545,4611951761045328355370),(546,26391433527334),(548,129357461045743320324849679),(549,50033684881430),(551,463901001410535438),(558,16106659887),(559,6107537434),(564,32989308600346),(565,136905372786861),(567,6107619353),(571,136903761952921),(573,139104932815061),(574,106114483224721),(575,842273197957398643),(578,517946946456313882),(579,8701453336216048560970222979399686),(583,1139543209829310579),(586,1017933924591100018),(587,193522167414871),(588,121509659238538),(590,67103500542408130997485714),(600,990912328974811250),(602,2398346971951317467174),(605,1035948325248360595),(606,37480131907821365445066780),(607,139103053766856),(610,6107389974),(613,8634062633022300176498),(616,28110587807869520008265734),(617,14630215702),(622,463901001343385614),(628,69823546729544850863652978),(631,14631256086),(633,29058670640),(636,113652235457531251960594505),(638,579423041849184339849221587059),(641,1139547610090717298),(642,1139547610493419634),(643,1103481976277581939),(644,4362559517),(645,517946396431958042),(646,114852565094406983399596061),(648,50031738937369),(649,4464634540572782411798),(650,58830449360938),(656,7083842490719061532686),(661,1441281085925613633),(663,8191340741713736687638),(667,9335174030107010637969),(668,111834272426527470155358258),(669,981904029939548275),(670,9187464955233519591538),(671,16912711768),(672,63779392602162),(673,75264155639667351533183090),(676,12214525978),(679,91277847430033874484510734),(681,9335174016363585175666),(688,15906463915),(689,481917599077490714),(690,136905372786864),(691,111230473644551594700505136),(694,1139531116678127770),(695,4612199478817049763854),(700,102816485163122),(701,33853944816841031007174696),(702,102816485294194),(704,1085496717980836020),(705,481918149437284378),(706,950359589014364275),(708,8338910223695779127410),(710,93702598165046504173453352),(711,2398346977998698528794),(714,8191345281056015335538),(722,517973337956999210),(727,66528037503041),(731,47833118335023),(735,981886985562406926),(738,108203325485551235583762470),(739,170431214968839),(743,508952941743734833),(745,1810520),(746,7261682063566002567025611843829807),(747,4243233054552609906714),(749,136354006147224),(754,517972787999858726),(758,869293695404605585),(760,8338914727844826472562),(761,66528037625943),(762,921139219441970303187357696050),(763,292764215704682518),(765,15972843606),(766,30408260876442836635694517285195800586),(771,4612203994514123972650),(773,7932937721842857205875),(776,1135043459901522009),(778,1441290985154633793),(780,1414163272303001611),(781,74961592138866218084008086),(782,136905372786871),(784,1121528813870317743),(790,1139547609553887346),(792,6457139642003507781767),(794,35737349341198),(798,409860555399315478),(799,216198623455821838),(803,563016481593196636),(804,8389328925),(810,138548934615101),(811,66528037625944),(813,213856219643910),(814,13651153631026661179442),(815,216055242899462),(817,213308745809960),(818,34456636623030742931537938),(819,222652312666118),(820,224851335921670),(822,3449143),(823,869293695874343065),(824,3514655),(825,3547451),(828,9187564043226314096814),(835,767542471430880570391409246218),(837,37783101309053562094321711),(842,3547423),(844,8389140509),(850,3186987),(855,9298023770806375309376),(857,3547439),(858,3186995),(859,17531416866987303042629638),(865,3547447),(866,3383611),(869,563016481593065532),(879,3547457),(880,3219787),(881,3099395317538511470598),(882,218258695880776),(885,224306009833544),(886,3318099),(890,8389353560),(902,3514711),(908,3514715),(909,136905372844201),(910,1085496717980950733),(915,3514721),(920,195164521971718),(921,3449191),(922,3481959),(928,3383659),(929,3416427),(930,3481963),(933,68723839295536),(938,11585073225236054728730),(940,3449203),(946,13872496542763753201752),(950,1139547611097555148),(953,563013732679901244),(954,1053964373293752467),(973,132503030800430),(979,13356577748428912345130),(980,307042983687456023622700843014),(994,8389361752),(1006,68727597654103),(1010,8486186851289478258711),(1034,1441214007528095791),(1046,8389140539),(1047,3394610782212651966506),(1066,75264635318068610969821394),(1075,3383583),(1081,67103352950441142543343768),(1082,193522435842136),(1083,157236270161942),(1092,119311441690777),(1094,1035947773545725979),(1097,1396179110363324438),(1100,12765664863547799822362),(1101,131956831551590),(1105,544999334170386520),(1111,11142297321521979711530),(1117,16711688216),(1122,856721610538433558381347954747),(1136,562985691509047338),(1137,139104396075240),(1138,1044962122311065775),(1140,9335137999664885547210),(1144,120407060603014),(1147,102815948431406),(1149,707150362641645626),(1153,12953419929),(1155,3481903),(1156,14020660535082456154172),(1168,9335052420824927125704),(1169,1117010367546597430),(1170,3416445),(1172,213310893555784),(1175,414379548592275504),(1178,3173164278885084381190),(1179,1139531665762582696),(1187,13208413754460270542886),(1189,1035930179346415643),(1192,1288079524898250777),(1194,3481969),(1197,864788446912544912),(1198,119856432029786),(1199,1071953479478657070),(1200,8486484158686758821927),(1202,12550840474),(1206,1918659564040838266886),(1207,32340684347767820887670790),(1209,206716307144729),(1210,11142315338119445266446),(1213,13208332681418425950255),(1215,9335052420824927109274),(1218,1966224),(1220,1966097),(1226,16980344949),(1234,106114483167377),(1236,12953264273),(1237,138553096110173),(1238,34457559077345613054541842),(1239,4612194984013515415599),(1240,138546586230899),(1241,14020088508102268911676),(1244,999917328870465671),(1247,134704738697353),(1251,8634112159971199967296),(1253,34456525915544702910005271),(1255,17833685210871661313736710),(1261,13873054991866326212673),(1264,999917328870744214),(1266,118209782145162),(1270,999919527894032538),(1277,68725584314442),(1284,19194306586),(1285,224306345467980),(1287,157234122432534),(1303,1414166021082071069),(1304,792726453888360590),(1313,157236001693722),(1314,13208413754460270772294),(1317,981884784526180375),(1319,170430141227058),(1327,8670969634721743126733),(1329,16175161566),(1330,1121528814004240556),(1332,8191340772507713495179),(1333,3408064),(1334,132504104632497),(1336,1080983769819512859),(1340,11142342363015744405542),(1348,139102986543307),(1351,9335137998015013798062),(1355,136902151143596),(1356,16711688364),(1357,1468222412562161670),(1361,1666466560019808338),(1365,1666430276203339874),(1366,1139547609688015048),(1368,1139543212647940268),(1371,106114885968032),(1374,11142698173774585741350),(1378,1071983720075436198),(1385,75264524642054433703206971),(1390,175930249584699),(1392,224854087524358),(1394,120409074057373),(1395,869290946961055897),(1399,1121528813870399654),(1401,2454461274771610029127131088437254),(1415,1139544862318362829),(1418,136903762043084),(1419,8523395679932774801543),(1424,574474002033427431583712354478),(1425,139103993299117),(1426,139104932823221),(1430,17531343052985563827470346),(1447,157233853972505),(1448,1067475172176052429),(1457,819738705199775883),(1459,157244525559822),(1460,9335174029561080512725),(1463,9335169523761758757043),(1466,157236001693710),(1468,36272091640008665385730100),(1476,896368328807712184897381171210),(1481,139104932995265),(1485,12618090910408166268998),(1495,8120705072),(1497,8191327264457341853834),(1498,102816082509963),(1499,1085496717980688557),(1500,175938772410427),(1501,1747432393037717551),(1505,1819489987075645487),(1506,120409073991837),(1511,981904030141407378),(1522,12550750355),(1533,8486502191235264069766),(1537,6125438744705404038538038238920710),(1543,31131758528153741401669642),(1548,1396179110363324454),(1558,13651113095330943262770),(1563,9664061455),(1565,1135043460169924701),(1567,175929444278319),(1568,12483526683),(1569,1080966175620202523),(1570,1085496717980573866),(1578,17531121683048928624328710),(1596,995415378779332754),(1597,9335151511013455913098),(1612,8634076146023963771018),(1613,968374537145409671),(1614,8670987648018593210506),(1625,1139544862251368620),(1633,67103352950441142543122578),(1634,8781442908838773792903),(1646,139104396075228),(1650,139104932954293),(1655,8191345281055680061597),(1657,11585037196439035723823),(1658,13355929156955920621615),(1660,1139544861982654621),(1661,532528),(1664,134704335896755),(1665,14362542169),(1668,15772401839),(1670,15503966383),(1674,1441220608355999797),(1676,21475369020),(1677,16175055023),(1683,13208386729564038815782),(1711,139104395952301),(1715,842273747646120104),(1720,1080995317913796655),(1722,8670969634171383144587),(1734,136901480054956),(1735,16711606444),(1736,15503966254),(1737,102816082665619),(1740,126456051392551),(1743,75264524642109965081100456),(1748,1630433370859986986),(1749,9150620988537844391975),(1757,842273747645841542),(1758,118207768879242),(1761,222654258888719),(1774,157233317101585),(1777,222659493994568),(1783,224308761436232),(1802,106114617417881),(1804,213858702778378),(1807,14631256091),(1812,1693419988130340967),(1813,891425031574052344718489354278),(1817,1396146124410445865),(1819,767614100285683728870908674075),(1822,139104396075184),(1823,532540),(1824,8195009592078595304595239553302568),(1826,950361788171845811),(1827,4206317070396749398031),(1828,1918673077040220094479),(1831,132503232192657),(1834,1139547611030438069),(1837,1010267275345448851108805279782),(1844,842267148361449518),(1849,131957099831405),(1850,12214525975),(1854,16912711773),(1857,106114953125934),(1862,139104060399773),(1888,16912957505),(1890,1139547611097522381),(1895,1558304301049856011),(1902,108203104088588605979025455),(1909,1139544862251368629),(1914,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c18681ad093d 0x48c2f18647065a 0x276c31c40738022 0x12c0548246835b) (w 0xf0c30a84ea8153 0x88405787c2835f 0x10441b241b98022 0xf4c2178377097a)) (q (w 0x125c25383af093e 0x12040dc881b08b6 0x1c341ac87210252 0x48c3fb882706e2) (w 0x20a400880291c3e 0x44081804a8253 0x37c079814e8207 0x6e600e8cdc829f))) (q (q (w 0xca419580b50159 0x78c2c185630116 0x19c440f882102e6 0x212056c3710712) (w 0x20740b9807f06fe 0x1ccc07880ed103e 0xdc41b683890ce2 0x5840dc84df1036)) (q (w 0x346c3ec85a7015a 0x21604e80290022 0x1d8c41181ad103d 0x21404e801d06b2) (w 0xa409487f7104e 0x116c0fb8042810b 0x21440d83590e42 0x209a042c829104e)))) (q (q (q (w 0x492054c0110152 0x4404740ad8022 0x2740548828811f 0x195a054c0850052) (w 0x6bc209880108aa 0x1ff43ef80f31036 0x37c014809d100a 0x42c1cc84ea824b)) (q (w 0x36411083c30962 0x1f4440d87b9098e 0x1fc428480f301ca 0x248c12340d981be) (w 0x19c40d7881b1486 0x1b5409280d906e2 0x2a4094838906b2 0x6b604e8029010a))) (q (q (w 0xe642ae841f0215 0x13ac25f8921093a 0x109420989e10186 0x30e00882210786) (w 0x290c03d85f30fd9 0x3640d680c31036 0x1b540148085024a 0xdc433880df06b2)) (q (w 0x4a404e80a90712 0x13ac049888880f7 0x8841e1841313c2 0x3943e9881b0f76) (w 0x201c3f9850901e6 0x2a41c480df00f6 0x2140948029013a 0x20b43fb40298022))))) (q (q (q (q (w 0x3e2014c02900f7 0x21625686f508aa 0x34546e18bc319f5 0x2022049c3590daa) (w 0x3b3c70c40298052 0x1594310895a8153 0x367a061c46b0236 0x18c0c8827305c2)) (q (w 0x6aa031c46b0aca 0x34206cc59b0e36 0x3462d182e10366 0x113208dc01b1309) (w 0x34407b809113ca 0x34240d98283039a 0x129c03540918022 0x3e406f87c30f56))) (q (q (w 0x387c26285090a22 0x33e2035c81d0fee 0x374055821f0c3e 0x78c31f858f0106) (w 0x1fdc70f81911042 0xfc3ec853304aa 0x14d40488b1703b2 0x1ac3f182e105da)) (q (w 0x208c00880290236 0x136c19b40ab8036 0x13c440e87f700fe 0x188c05580d19036) (w 0xa1415840ab8052 0x21dc07082170cb6 0x22c04688670e4e 0x1eac31a86d50dba)))) (q (q (q (w 0x95461f87f71c3e 0x1f6441180f78796 0xa4176881d0122 0xd6c1d4811b0036) (w 0x2ac3128601071a 0x1f8a048c0110052 0x1ae08d809100d6 0x207441183c701ed)) (q (w 0x11d400d80cb0fb2 0x802035c02900d6 0x1ac068409188aa 0xcbc0a0834680d7) (w 0x208c3fb8829030a 0x1ae00d806b103a 0x18b440d832700fd 0x34640e80ab8fee))) (q (q (w 0xd1c07bc2b30dad 0x1fdc4118829065e 0x6c03580d1103a 0x604410406b8052) (w 0x346014860f103e 0x169c31381610fee 0x12b40b74125866a 0x1fdc09b8829065e)) (q (w 0x2ac4144125824a 0x37c22a88c48157 0x112443b88750e32 0xacc3ec868d0e46) (w 0xcbc09b8d090ade 0x642094c011095a 0x5062ce823b02a2 0x1b241e980df0065)))))) (q (q (q (q (q (w 0x78c18b882f0c7a 0x4dc41081410fb2 0x4a417084ad065e 0x206c0df80111036) (w 0x4943fb80ab00ce 0x303a019c02900d6 0x432055c133025e 0xcc40e41018202)) (q (w 0x7bc1958e488067 0x1eac40a83c101c2 0x1b5401182ed0fb2 0x208c1ac84c50742) (w 0x2140d340e18fee 0x183c40f88231042 0x43601487f7026e 0x432092c4e10319))) (q (q (w 0xcc014806b01c2 0x207c1af8b9a81c3 0x3b433486eb1416 0x117c2548055001e) (w 0x1fc0b584c50742 0x1c3438c87f7026e 0x1ac070881b06e2 0x3dc1a240e1903a)) (q (w 0x95421b8829065e 0x7401187d91046 0x129c21b882881db 0x19e40d806700fe) (w 0xcc01487f701da 0x943bb407f81c2 0x20a40c2832f1366 0x7421b88211046)))) (q (q (q (w 0x1fc3fb80670fee 0x207407080330052 0x3c22f80e28067 0x207426283a1026e) (w 0xcd42a381610fee 0xcac029896c80cf 0x1d5428580eb0652 0x3c41187e304fe)) (q (w 0x1b5426283a1026e 0x19c1b3867306b2 0xcc03587f7103a 0x18b4042882880cf) (w 0x1312070c13700ff 0x1fdc070881b1cea 0xa403380e1903a 0x21406840678066))) (q (q (w 0x19c409b81051036 0x20743fb85a706e2 0x9fc092875481c7 0x207c41187e31042) (w 0x4dc082881b010a 0x19c41ac86d50c1e 0x20741b3867306e2 0x1ac01480e30fee)) (q (w 0xa407080670066 0x11c41c540338066 0xe6458a406780fa 0x19c24f84a10832) (w 0x6dc12940678022 0x1f6124838480d7 0x238c14180630185 0x3b1458a40638a5a))))) (q (q (q (q (w 0x1ac47840c380da 0x12d2033c52d00ce 0x64c3ec81e300fa 0xa0c4108aef11ca) (w 0xcbc5698e7d00ce 0x14b42cd80c31052 0x20a403e834480cf 0x19c1ac80630daa)) (q (w 0x1fdc01480330b36 0x442388b2080c7 0x1ae72a893680cf 0x1f617584bf155a) (w 0x343403e853300cd 0x173a033c0110506 0xcb42b384b30bd6 0x24944aa851b1212))) (q (q (w 0x1f6436b86db11ca 0xcbc4d78573068e 0xa0c41080671052 0x3632033c823007e) (w 0x180c1df83a31646 0x131c23d86390c76 0xd1c19780dd1052 0x208c03383590daa)) (q (w 0x1fdc019802900c6 0xe9c12240638022 0xd5c23884e880cf 0xc042a1407d86aa) (w 0x6dc0a48ac506b6 0xe641cf81690012 0xbac24a843f008a 0x24ba022c59f04c6)))) (q (q (q (w 0x10dc25384c701ba 0x32c22a87d904aa 0x18645c440c3848a 0x1cbc37b82bb09ca) (w 0x12cc6f186e516f2 0x242419683cb096e 0x1b5c3628741124a 0xcbc73983470daa)) (q (w 0x187441180c31052 0x1fdc03180451042 0x1204014860f09e2 0x43c1ad40458066) (w 0xcd438e83eb162a 0x20842fe897480c7 0xd9c35987f7151e 0xa3405540c38fb2))) (q (q (w 0xcbc410842712ea 0x4cc061882900c6 0x14840b9824b0246 0x19c43fb833502b6) (w 0x1f641b386b306e2 0x18e014881f0072 0x2c3c27080fb1545 0x11c458a8821097e)) (q (w 0x1f643fb806d151e 0x11a414681648157 0xcbc3a5822911c2 0x23405580c39052) (w 0xcd401c87d900c6 0xdb43ac87f7103e 0x18e0148a6b0e86 0x16646228a650b75))))))) (q (q (q (q (q (q (w 0x33cc189882103b6 0x59c15a828d0652 0x56c29080f10492 0x1acc1b886710fee) (w 0x38601483670ce6 0xcd43138a8f01a1 0x23406185a70fee 0x206c01c87d901c2)) (q (w 0x1b5419a803300c6 0xf82031c7f706b2 0x11ec47884c700ee 0x6441768e3f01ba) (w 0xa417587f705c2 0x25425d860b0012 0x208c01980790fee 0x39c21d407780c6))) (q (q (w 0x1ac1d140c382b6 0x38fc06e847b098e 0x1dc17587f70046 0xa4019804500c6) (w 0x1e43fb80950022 0x18e02280631046 0x88415c83a710a9 0x14dc6c6406b8022)) (q (w 0x108c2758175087e 0xa401c87d90fee 0x1dc012882880ef 0xe43ec82350f22) (w 0xcc03183670fee 0x131c21b4025808a 0xfcc1438a2f0f86 0x1e400882b90c8a)))) (q (q (q (w 0x2ee441187f70052 0xd9c36a8673004a 0xcc03187f706b2 0x72c055881e804b) (w 0xe619a836d0eb2 0xe440d809100d9 0x9400d8a6b0e86 0xe676080290066)) (q (w 0xe4411804d1b21 0x7cc3d540398022 0x2c940c882fb1c7e 0x14243e184c71646) (w 0x13844ca85c8808b 0x1f0c26380451042 0x1fdc2848293103e 0xcc1b687590fc6))) (q (q (w 0x3b040148039004a 0x14409781a28067 0x206c07984ee8073 0x14643a881c808b) (w 0x21dc1d9826f0f29 0x11d415f8a4a80c7 0x391c67a406d88aa 0x18ec68685710fb2)) (q (w 0x20841d080851052 0x74278881d1c3e 0xdbc3a180eb006a 0x1143fb801109de) (w 0x22ea01ac0310fc6 0x1fdc269804581ca 0x39042eb858c80ef 0x13c0428341030e))))) (q (q (q (q (w 0x199c36686a1104e 0x8340298e190cbe 0x4dc1d0850b090a 0x1d6433684f10686) (w 0x3bc075829306da 0x13bc079881b103a 0x11c3fb8077006a 0x1de0088a5e806b)) (q (w 0x172427181e10e61 0x20a401d828f0886 0x1e61b687590526 0x175c0ee8dc31c81) (w 0xdc4338850b02e6 0xdb43368e330eb2 0x35c13440918526 0x15b40bc84c70c72))) (q (q (w 0x1e404881231882 0x206c3d580cb0fb2 0x3cc07580ef01ca 0x1fdc413803509e2) (w 0x1e63fb82930696 0x25c253863b1cf9 0xdac3d588f1067e 0x1094209845308aa)) (q (w 0x3cc072881b0442 0x4401a807901be 0x25622d81628123 0x27b422a84c109d1) (w 0x206c11081110b2a 0xe240918c41012a 0x1e404888270022 0x1144494079806a)))) (q (q (q (w 0x1e41b6866d0fee 0x1eac23a8412808b 0x37c07980e51036 0x78c01381708123) (w 0x2d4441081230232 0x72426f826313da 0x8841e1806700fa 0x1fdc68687d90062)) (q (w 0xbe468140278022 0x244013881b02c6 0x1f8c01a8079008a 0x67440f40278062) (w 0x11c14985d71c6e 0x1acc1b6866d03c6 0xd6013882106ce 0xb42022c0651099))) (q (q (w 0x674128824d139e 0xf3409980450276 0xdb433688210062 0x290c07983670d66) (w 0xdc43388b75011a 0x36a425040458fb2 0x1e600884c71d1a 0x1f6128824d139d)) (q (w 0x4ec0ce82d11886 0x23402280790f92 0x2dd450781230266 0x78c02380f31486) (w 0xd41e1881b1042 0x19b41b886710fb2 0x1d0c1b386b306da 0x9c01884eb06de)))))) (q (q (q (q (q (w 0x158c03a8582808b 0x3fc3f385bf098a 0x1f6401a88210062 0x1940374075808a) (w 0x1f4222406594e2 0x21441e409183c6 0x22c048809790b6 0x5cc40d80ef0592)) (q (w 0x19452183890ac6 0x1f2032c3710ce2 0x67426e8e37011a 0x22340998a710276) (w 0x1acc1b6866d03c6 0x71c4e7409186ce 0xd040a983ff081a 0x1b443ae83d3041e))) (q (q (w 0x370c1f88049088a 0xa1c14482c90116 0x160c0b980eb01de 0x189c04883890ac6) (w 0x1d8c338871900ca 0xd0c03a835906e2 0x20840f1802709d6 0xd602287d9006a)) (q (w 0x2dc15e851f12d9 0xc542e685c90722 0x19cc1b687590e66 0x212a022c0df06ce) (w 0x15cc039804985f2 0x1dc4013884d0f62 0x1961b6875906b2 0x17342e4840907c9)))) (q (q (q (w 0x1c1c03284e100e7 0x3cc07780e515c2 0x4bc09b836d0eb2 0xdb433688930526) (w 0x1c0c2e3800080cb 0x1724527840907ca 0x19442384e10b9a 0xdb43ac866d0526)) (q (w 0x4bc0998137004e 0x1d61e3839680cb 0x15541c784a1094e 0xdbc3a183590ee2) (w 0x293a048c0110ae6 0xdb433680910622 0x3cc2978459012a 0x208441480110246))) (q (q (w 0x1941e1881b1046 0x11c41084eb0062 0x10142aa4065804e 0x1bec6f782d7061e) (w 0xdbc3a183590ee2 0x21c03140918ae6 0x24457080ef02b6 0x194538806f0796)) (q (w 0xd441081370266 0x18e02383710ce2 0x1242f1852705f9 0x21343d883330cc6) (w 0x1c0c03984e1108e 0x8340f3865b0002 0xf0c24282930a16 0xd643b180310902))))) (q (q (q (q (w 0x19640d836d0eb2 0x1be41c80851099 0x1b40cc8c3b067d 0xaf4022866308aa) (w 0x8340f385c91c32 0x1214149850b09c2 0x3bc1b687590e66 0x1552022c38901ca)) (q (w 0x15cc0d1805500a6 0x19c40b9836f0e86 0x2a4494405586e2 0x195c2328461135a) (w 0x1eec22f82f910c2 0xc402280551086 0x290c38c82251042 0x3bc07583710ce2))) (q (q (w 0x1bc04b838901ca 0x3ac07780e500ca 0x18c52183891036 0x19c401a882109d6) (w 0x116013804706e2 0x9c4a5826f1135 0x16a452780d280c7 0xdd41c785510762)) (q (w 0xf4c204897f094a 0xa4c27085cd0b92 0xdb43ac87330cda 0x196008836f0e86) (w 0xd84168806909fd 0xdb4399866d0342 0x206c0798b750072 0x19c401880650786)))) (q (q (q (w 0xc0a01cc12306e2 0x62c573854107e2 0x164c2f08d01031e 0xf4c31c84a10776) (w 0x2bc2638e8d0622 0x18c01c8c4300f2 0x1d0c11284eb0062 0x44091802706de)) (q (w 0x36c137895c8073 0xe609b803914e2 0x149c60c81c30639 0x38543e480990cc6) (w 0x152c42387b10092 0x4381807309c2 0x142c10681e70cb6 0x12041e184850526))) (q (q (w 0x19b41ac87510062 0xd9c339836d0eb2 0x38543e440499036 0x18e41c87b1009e) (w 0x17d41a0848700e5 0xaf4366875b0e06 0x79c2e48e190002 0xa4c28584e1041a)) (q (w 0x290c1b68759090a 0x3bc07583710ce2 0x19bc3d540018712 0x19c4112881d017e) (w 0x27c41183710e32 0x39402480630002 0x290c1c480eb01de 0x19c402286270072)))))))) (q (q (q (q (q (q (q (w 0x13ac1a1804706e2 0xd601a8821004e 0x366460c40238046 0xdb433687d90062) (w 0x22ba01cc0270046 0x208c022c31100fa 0x56c046815f103e 0x19b40918133029e)) (q (w 0x1261b386b306da 0x129c03b88890f55 0x104c1108455067e 0x290c06f80e51036) (w 0xdc433880490712 0x137418882ca8093 0x22341b6866d02da 0x4dc018802712c2))) (q (q (w 0xb44046804480c7 0x29c44b0806302b6 0xc409b8133111a 0xd9c359836d0cda) (w 0x1fc40e4045804e 0x13ec28e882680c7 0x207c4118d9900c6 0x206c00a836d0e66)) (q (w 0x290c07580ef0116 0x124022838902e6 0xd42a380310072 0x8c1b886710fb2) (w 0x346c00ac047004e 0x1e442640238022 0x25840ce894b051e 0xa4c09181371c6e)))) (q (q (q (w 0x19b40f180310bae 0x1d0c1b386b306da 0x20e201ac02706de 0x48c0b6814f09ba) (w 0xc46cc82ce8073 0x4dc01c836d0cda 0xe601381e3006a 0x207402780850681)) (q (w 0x11141e186cd041e 0xb2440d808b1c32 0xe2452181730512 0xd401c85630b06) (w 0xc41a183710ce2 0x1f640f1802709d6 0x298c4108023008e 0x563fb8011002a))) (q (q (w 0x3cc07780eb1269 0xb44046802e8047 0x9e1b6866d02b6 0x52a017c19d059d) (w 0x113c02b820b0cce 0x3ac077816d09ba 0xbe361802e806b 0xf2201cc1850085)) (q (w 0x30b2021c01107ea 0x11640f88271362 0x11e1f88e450a05 0x114a024c01108a1) (w 0x44226404f8022 0x1a600889b880cb 0x2482036c01114d1 0x445d940738022))))) (q (q (q (q (w 0x1f60088cc280f3 0x33ba03fc01117f5 0x4464c40878022 0x25e0088d748123) (w 0x12a04cc0110c35 0x441c0404b8022 0x2a60088414813f 0xe6a055c011015d)) (q (w 0x4443940af8022 0x32e00884fc817f 0x1dd2063c011018d 0x440ab40d18022) (w 0xae008802a81af 0x278206dc01103d1 0x442ca40dd8022 0x3862d087d88023))) (q (q (w 0x1f62071c1fb0fb1 0x89410140e78362 0x3c60fc87d881db 0x1f6204dc2250135) (w 0x2ed43ec40f784d6 0x3fe64e87d881f7 0x1f62086cc9b0fb1 0x89433c410f9b26)) (q (w 0x4660ae87d88223 0x1f62092c225076d 0xf543ec41298a56 0x4ce66287d8825f) (w 0x1f6209bc1b50fb1 0x18c43ec413b87d2 0x5260d489848283 0x2022014c0150051)))) (q (q (q (w 0x1ac00e414b802a 0x1340a5414f886e 0x1fd20a8c0d51046 0x5420a9c0150066) (w 0x11d402141518352 0x271c01080008087 0x54400a880f1022 0x54c00a80330c4e)) (q (w 0x8600a812d0003 0x272019c04d108d 0x86010812d802a 0x5441638e55008d) (w 0x4b427540218042 0x20a4014802102a2 0x1b540a587f715ba 0x11e01e802186b2))) (q (q (w 0x13ac00082b90211 0x60148151058e 0x141422a85d30c71 0x14b408882830572) (w 0x54416380470002 0x65a000c0290042 0x272a010c8170d5e 0xb2c1678339049e)) (q (w 0xd6436a8d1919f6 0x20a2014c3670d86 0x60a5807b0002 0x10da023c3cb00e9) (w 0x43f1407b98f2 0x4012814a8003 0x561848001802a 0x9600081150019)))))) (q (q (q (q (q (w 0xa42084c26d0001 0x32ca08ac00111ee 0xc7c5f2812d8a0e 0x52e000811507fa) (w 0x131c055856116dd 0x40a180db15ca 0x36e06a814a8157 0x52e425860710c1)) (q (w 0xdcc3a284e10f4d 0x54e4108151903e 0x2f14000415783b6 0x2cc11b8c5482bb) (w 0x49c041817302b6 0x64c00c82490416 0x14742e28a450ace 0x1a541ac875109c2))) (q (q (w 0x541b9873506ce 0x209c4118151103e 0x36c0ab80199042 0x181c40f408381aa) (w 0x23dc54c40db9052 0x2a620abc0010106 0x20afc00107fa 0x55c0af41618646)) (q (w 0xa7c00041578106 0x596151800082bf 0x20b3c1f50001 0x9c400040e381c6) (w 0x51e0a3800082d3 0x20a2c1450001 0xc6c00041438286 0x5be18f800082d7)))) (q (q (q (w 0x20bac3250001 0x540f541818642 0x62e00a8298830f 0x20c6c2a90001) (w 0x3c400041a191ee 0x68e156800081e3 0x20d3c01511f5 0x1b400041ab92ca)) (q (w 0x6b61eb800080db 0x315207dc0fb0001 0x3fc00041af802a 0x21e043800081ff) (w 0x20d8cd670001 0x545964097812e 0x43e08780008367 0x20dac0150539))) (q (q (w 0x4640004107820e 0x6de23f80008233 0x2063c0c70001 0x3440004125824a) (w 0x6e620b800081a3 0x2094c1290001 0x4bc00040d781ae 0x6fe5db8000825f)) (q (w 0x2030c0610001 0x15f400041c38af2 0x72e00a86b68393 0x209bc1370001) (w 0x162400041cd95ca 0x60e0c18000839f 0x2006c00d0001 0x39a400041d584f2))))) (q (q (q (q (w 0x7460e8800083b3 0x2060c0c10001 0x36ec000413b8276 0x7860ff800083bb) (w 0xd2000c2610001 0x543324035802a 0x5600a802883c7 0x33ea014c0d51041)) (q (w 0x76c2d288090b5a 0x208c0148157103e 0x15c467281b68053 0x10b20f3c81f0b4a) (w 0x17320f4c20b041a 0x3ac05a80b7023e 0x14c0f481ae823f 0x3c41081e703d3))) (q (q (w 0x47c1b3869502e6 0x1d640b081230712 0x14c0d741e786da 0x20840f480da80a7) (w 0x1a540b9800f03ce 0x48c1c4811f06ce 0x36e1b6875902c2 0x204c42d86990f99)) (q (w 0x79c0b0814301b6 0x35404181570052 0x1fcc0e987bc8053 0x5ac26540db8fe2) (w 0x2544134157855e 0x6be40d87e301e6 0x6ba07bc0f70265 0xa427580f102ae)))) (q (q (q (w 0xae4659413381aa 0x75427b881e83a7 0x208c414840f1042 0x48c04883d30582) (w 0xd9c34a80f31486 0x206c3f183730e8a 0x6840e980f102ae 0xa406a813309d6)) (q (w 0x17c401580088267 0x38a441341578442 0xd640e9c763103e 0xfe403581d58bc2) (w 0x582035c4eb1046 0x6bc281843707f6 0xa406a84eb00d6 0x2a24039406b8266))) (q (q (w 0x37606e810b097e 0x55c3068383015d 0x2be1e283f90442 0x5a41fb84550a7d) (w 0xabc0b08143028e 0x4cc01480d509d6 0x152440d402980d6 0x4cc01481610246)) (q (w 0xa1c06485cc8053 0x32c048810d07a6 0x1d64047800501e2 0x52a035c82106da) (w 0x14fc41086110a1a 0x5ac0a1810d00b6 0xd643b8811500d6 0x35c04781db1046))))))) (q (q (q (q (q (q (w 0x49a02dc02901aa 0x1a54504406b8816 0xa84010409186ce 0x244093806b0492) (w 0x58409183590daa 0x39c0b7828702be 0x16c06b8031011e 0x363a010c0d50052)) (q (w 0xa4010805b8342 0x39c0a0898480d7 0x5140048d8f0123 0x840358175025e) (w 0x2440ee40c98052 0x6c40358161028e 0xa401082eb0192 0x5942014021807a))) (q (q (w 0x3fc0c081a103b2 0xa601080fb066a 0xb403c853b00d1 0xb6002809f12be) (w 0x68401480050259 0x3ec19a80ff0302 0xb8a014c1610042 0x4dc0a8406982f2)) (q (w 0xcd409b8821066a 0x62035c02903b6 0xa40358335026e 0xa62f081d28033) (w 0x1e42035c1d51045 0xa463d407981ee 0x4ec08c83cf00f2 0x208c1ac80e301e2)))) (q (q (q (w 0x45a014c1610032 0xd3c03489031356 0x1c840d081c31d06 0xea4371406986b2) (w 0x20741ad88211d9e 0x37c075804906d2 0x16bc1a5845508c2 0xf2c00583710e32)) (q (w 0x60414387e3104e 0xf4c17f80691012 0x208c03081d90056 0x13ac00c80391036) (w 0xa407183590e42 0x2eba005c1610042 0x4a440440198b5a 0x38401283670dbe))) (q (q (w 0xa401c85fa8053 0x20c01083590e42 0x1ac31c402981c2 0x20c010800d003a) (w 0x3ac05185548057 0xf3c1b987450032 0x96c0294019801e 0x3c5d780eb0032)) (q (w 0x1a541c481730fc6 0x208c410880906ce 0x48c014802b104e 0x15441440198016) (w 0x20841c480ef01d6 0xa441180190fc6 0x1452005c00b0246 0x2084270818106a6))))) (q (q (q (q (w 0x207c0ed836d0eb2 0x35400cc81d02c2 0x1942c281808053 0x37c3d5847505e6) (w 0xae1b3869502e2 0xac01cc0e50fc5 0xd9c34a802902e2 0x206c00c81048053)) (q (w 0x3541b386950052 0xa6316807a8033 0xae1f885030346 0x2c06a84eb0032) (w 0x2da408940198042 0x11d43d5405380ca 0x206c01c805300ab 0x48c0b8810501be))) (q (q (w 0xa201cc3670d2a 0x6401c85030142 0x2c01080d509d6 0x8c39c81c48033) (w 0x147c06940299c32 0x83415e85e90366 0x2084484811d09c2 0x4dc1e3881f1dea)) (q (w 0x1cd41ac8771066a 0xe609a84ad06e6 0x1a621480851046 0x4c409a80130869) (w 0x4141ee80f316ea 0xdf40a980691036 0x20a4028881d1312 0x1f8c34a87210e1a)))) (q (q (q (w 0x4dc1b3835906e2 0x48c0844013866a 0x64414881d010a 0x48400040518042) (w 0x63f180511036 0xdf41e38ef5072d 0x20744148875095a 0x1dc4390860f1046)) (q (w 0x64009800106b2 0x601e800b0042 0x40c024853b009d 0x206c10a82d28017) (w 0x29141ae800b1012 0xdcc39a803109c2 0x207c04780051046 0x2e410881d104e))) (q (q (w 0x202440d845b05a5 0x1e6c0d84013903a 0xc140810d005a 0xc402580130306) (w 0x4010800b104e 0x41c004400381aa 0x6340e7810d0202 0x8406a84eb0006)) (q (w 0x48c0ba40038002 0xe22009c1db0017 0x2e06f82d50016 0x49c029833d04e9) (w 0x2a4073809f02c2 0x2e06a805b0016 0xb84005810f0321 0xa1c29c400b85d6)))))) (q (q (q (q (q (w 0x16c1b6875902de 0xe2005c00b01aa 0x20a40a980850796 0x226200cc81d0852) (w 0x6140a982870026 0x1c643ac881b0a72 0xdc41b68019103a 0x35401088230016)) (q (w 0x10ea001c0010006 0xa005c81b08de 0x600080d7007a 0x602001c2a50301) (w 0x76c0b04013850e 0x5cc00783888033 0x2007c3710ce2 0x4ac07c4001827a))) (q (q (w 0x30dc044402188aa 0x1fa016c373120e 0xa942c280c5000a 0x45a01cc181001a) (w 0x5ec518403d9cfa 0x9ec00280070136 0x76c01681670322 0x64417a8003007a)) (q (w 0x35c401c800102ce 0x2a5a001c001019e 0xe40a9800302ce 0xd2a001c1b703b6) (w 0xdb433682cb0fca 0xb61ef8000800b 0xe6200821b0805 0x5ca01ecd9914f1)))) (q (q (q (w 0x2022025c15b006a 0xf400040038006 0xc1b989070032 0xa2c16540039046) (w 0x38f400380ec8033 0x6042478a6d054a 0x6fc558400782c2 0x65a01ec003066a)) (q (w 0x3bc4b7828b0bce 0xf9c13e8027023e 0x20442ea819d0a46 0x1cd440788170fc2) (w 0x1461b6875906e6 0x1ce42f3852905f9 0x91c70c896d08ca 0x15c408f855500b2))) (q (q (w 0x89c200815b02e6 0x2ebc422824b0456 0x36ac0ce819b032a 0xd643b183710ce2) (w 0xdb43ac83730e8a 0xa546e140538002 0xf9a02ccbc30596 0x164457405b84fa)) (q (w 0x641b9890709ba 0x25ba02cc36d0cda 0x12c08f80ef049e 0xdc4338815b089e) (w 0xdb433680190eb2 0x1a41148cfa80d3 0x8ca02cc05900d3 0x2f0c077896f1b86))))) (q (q (q (q (w 0x2ebc0e082cf052a 0x212c42281910596 0xe1c029801900b2 0x19b41b989070b4e) (w 0x1443f1800106da 0xc0038627007a 0x16043b6403d8002 0x38ac70c873880a3)) (q (w 0x9f40e0802703ca 0x6741c3897b0322 0x203c3f08811138e 0xdcc39a86270b4e) (w 0x67402d8820804f 0x189c40f819d00d2 0x67c1d687a880a7 0x241c11985a50a2a))) (q (q (w 0x14c3f1405986e6 0xf43078051004e 0xc19a8001000e 0x9e0d48002800f) (w 0xf61b886710095 0x202400c8687175d 0x12e045836d0cda 0x138433381990311)) (q (w 0x47c07781e503be 0x1cd40ad84dd007a 0x67400c875906e6 0x3922028c36d0cda) (w 0x25bc2d284450422 0x11427082950332 0x64028808d1042 0x1d6433683730e6a)))) (q (q (q (w 0x116000819d06da 0x71c0f286691cb5 0x113c26e811f01de 0x13ec1b6875902b6) (w 0x1461b98735033a 0x11640f8045104d 0x1b2c19683b509a1 0x14e05e81cb056e)) (q (w 0x14c0cf801707cd 0x19c40ad8173046e 0x1d642e4877106e2 0xdcc39a84f906da) (w 0x1f8a029c3590ec6 0x1e0038027008a 0x206c079801305a1 0xdb4336819d034a))) (q (q (w 0xc40f80010b32 0xf427080508027 0xdec01482ce804f 0x20842708edd07ce) (w 0x169c0ce80270116 0x19b41b987350c1e 0x4c40f800106da 0x4fa001c003000e)) (q (w 0x5c1bd81c70cd2 0x1e1f385e50462 0xe0d580030fc5 0x63c09282c31dd5) (w 0x9e1bd80228027 0x228c4a383790045 0xbc4411803b104e 0xdcc39a881f033a))))))))) (q (q (q (q (q (q (q (w 0x19c40b9808b0712 0xc09181a906e2 0x17b2011c7e30002 0x2a6c4a3402985ee) (w 0xa401d88270eca 0x1eac0be86690de2 0x207c0ce88230f22 0x8c52180e501d6)) (q (w 0x1cd41ac8763001e 0x22c6ee838906e6 0x6a41b8867102e6 0x1f8c00080030246) (w 0xa6019880e8047 0x205412a827f1805 0x67440488230032 0xe2400780eb0052))) (q (q (w 0x1b5401180030246 0x19b41b9890706b2 0x1f8c00081a906da 0x23a424c863a801f) (w 0xcd42cc857f03c2 0x205410681868033 0x1aa44d48809157a 0x208c3c887ab1b86)) (q (w 0x37740b9808b1b32 0x1b5448380e501d6 0xd641b983890ce2 0x48c000801906e2) (w 0x1f8c00785470006 0x3b7401383e6801f 0x1cd440f819d1042 0x5cc045838906e6)))) (q (q (q (w 0x48c00783710ce2 0xe3f180010006 0x2eba007c05d0001 0x2024413804b0456) (w 0x8e11582ce8033 0x400781110031 0x602013c2830006 0xb340b882870246)) (q (w 0x1b0c4d487ab01ca 0x9c1b38c370d2a 0x15403240278002 0x5840c080390b0a) (w 0x5cc40d81230026 0x1a5406f80e501e6 0x6c000836702b6 0xfc3f18003004e))) (q (q (w 0xfc00140138006 0x13417c8808804f 0x56c07288230f56 0x75c5a740298002) (w 0x5ec3d587c30a7e 0x134404825d02fa 0xa461b808d1046 0x41b886710026)) (q (w 0x5540e887c28053 0x20243d58647065a 0x20a477a803b104e 0x56c0b980e50246) (w 0xd643b883710ce2 0x302019c00108ba 0x48c0aa87c302f6 0xe62538001186e))))) (q (q (q (q (w 0xe24075866902ed 0x208c046808b0072 0x1dc401d832d0032 0x209c77a864706b2) (w 0x4c01480331052 0xc00d8001004e 0x2ac0ae40038fc6 0x6668a81388027)) (q (w 0x400180310081 0x88c00140279046 0x208c02680008053 0xe66b880ce8067) (w 0x9a01ec05307d9 0x2c946c640418036 0x115419f84a71abe 0x11601380030162))) (q (q (w 0x38ac1bd801f06c5 0x23411583e71a4e 0x17ac555401f89c2 0x1c0c98c0f05b6) (w 0x5cc06f80b3046e 0x92c127801f02b6 0x1acc1b8867109c2 0xdb43ac873306ce)) (q (w 0xe54370873a800f 0x169428a8e2b0aea 0x30c04582290456 0x93c00384290016) (w 0xdb4270873319f6 0x88c40f88211052 0x1140d4860f0b4e 0x9c00180010082)))) (q (q (q (w 0x2e0c38232800f 0x24c05d80b90cb9 0xdb43ac838902b6 0x2d405b8540803f) (w 0x12e0d48026808b 0xa1c00b8af30b91 0x76c113817507ce 0x8dc125824f00b2)) (q (w 0x5cc27981230166 0xdc4338836702b6 0x5e270836d0eb2 0x33ec114822b00b5) (w 0x207c4138821002e 0x401385a70096 0x5e01480070082 0xd44203857b0c8d))) (q (q (w 0x1ad40c5865d07ca 0x93c5e18bbb0dda 0x1b7c68a84f30496 0x303c352800a8097) (w 0x1acc279824b1776 0x10ac27a82e68017 0x8cc0c5865d0b92 0x4d402b86b50096)) (q (w 0x5cc279800b1776 0x1d8c35983710ce2 0x34541b6875906b2 0x7c02283670dbe) (w 0x2c270803c8017 0x114049400b8bc6 0x209c01d800b003e 0xa400b8627103e)))))) (q (q (q (q (q (w 0xb1c00080070082 0xe01385a70006 0x1e0e68ab702b9 0xd9a005c00301ad) (w 0x207c0728017805e 0x7e00087ab0fc6 0x5667d824b0029 0x2d8a013c00300cd)) (q (w 0xa621284cb018e 0x207a01dc09d003d 0x2c01d403d802e 0xd2c06f810a8077) (w 0x4942c58287060e 0xe1c1a6863b0c72 0x11a020c0030002 0x1dc40018071095a))) (q (q (w 0x20442b9880d06b2 0x5443040459032 0x5600180011b56 0x9431b855907f1) (w 0x37c0174047801a 0x11c40f82d90132 0xd9c00082210fc6 0xc42cf800d029e)) (q (w 0xbe01d8003004a 0x115440f8765104d 0x17840b78307017e 0x7431d86390ab6) (w 0x53c1ac8763005e 0xc40d4859f1046 0xec0018025001a 0x10dc013801c805f)))) (q (q (q (w 0x25cc3d540278006 0x17841ac8763104e 0x942cd802700be 0xbc01d800d0006) (w 0x2040a680a6804f 0x393c0b485db137e 0x51c0bf807d070e 0x8843f183f9055e)) (q (w 0x18401880290026 0x6e45c980f5001a 0x4e001803b004a 0x115400282dd0fe1) (w 0x4941438307017e 0x18e46af87630bc2 0x2e4c009801d06b2 0x40138d7109d6))) (q (q (w 0xc012800d0062 0x2002c02f0076 0x9e0728013807a 0xc43f187ab007e) (w 0x1154109402f8076 0x50c03e81710f86 0xa406882210246 0xbc01d80310006)) (q (w 0x1d2014c0051052 0x112c3468467124a 0x9740bd87c312a2 0x20740c283cf0f22) (w 0x20a4072860f0006 0x206c6818162807b 0x39401d803d0052 0x1477a8823000a))))) (q (q (q (q (w 0x1eac067859b005e 0xa601d80310fc6 0x1f8c01480270f55 0x1dca013c03b0062) (w 0x22c0da85ef056e 0xd2c0ad8389011a 0x209c41088291046 0x40178005014a)) (q (w 0x1f8c001801b004e 0xc400f803b0062 0x7240c840058076 0x5e00b8000803f) (w 0x88420980971b79 0x9e001800508ea 0x4a014cd9902b1 0x9c40d80f3007e))) (q (q (w 0xbb400240278fc6 0x36f42094027804e 0xc1108097000a 0x1cdc39382b0805f) (w 0x3f4027835d12f6 0x129c0ab800909be 0x11cc1cc807700e6 0x207c01784551112)) (q (w 0xc11081bb012e 0xfc0008027000a 0x202412a80288013 0x24411881b0002) (w 0x4a004c7e3007e 0x3a4013c81b01e6 0x35c3f1803f0012 0x9c3f140098006)))) (q (q (q (w 0x4c01a80628053 0x1f8c0018001103e 0xfc00485470052 0x260d4800b005a) (w 0xa60ce81e30595 0x212c41c87dd1099 0x10da017c0f3002e 0xc12284770986)) (q (w 0x6f40084035800a 0xef201dc1430006 0x334281855308f2 0xf600181ad000a) (w 0x195473e868b1051 0xd400088231042 0x16dc00040358036 0xd401d80479036))) (q (q (w 0xe601c8000806b 0x2b403683b909a9 0x88402182af02d2 0xc18c80050a7a) (w 0xe601a80388077 0x5a4021c41d02c1 0x14f4157803b034e 0xc2758481000a)) (q (w 0x13ac01c803d004e 0x1f8c0048809006a 0x1423a80d8806b 0x3c40480470006) (w 0xae001802a801f 0xac01980451025 0xd4007860f09d6 0x11d45e7402b8012))))))) (q (q (q (q (q (w 0xfc428185530346 0xc0d68005070e 0x27ec0b6854e8067 0x20840318d9909fe) (w 0xf4c414881f103a 0x37c024806506ba 0x1423a80030026 0xdcc483836d0e66)) (q (w 0xac27580330002 0x9c01a800f0012 0xb4007c7e3001e 0x25440b40138036) (w 0xae06f80dc804f 0x146c00886330b79 0x17dc28981230492 0x46cc8827006e))) (q (q (w 0xabc14383f90bc2 0xac00484eb0006 0x13ac001834d0442 0x3c404845d0012) (w 0x212a008c0130002 0x206c0798095002e 0x1f8c00780130022 0x3cc2db80268023)) (q (w 0xd7c6f140178002 0x13cc1e98bc3085e 0x129c3de8d15010e 0x1f14324870d0daa) (w 0x248c1b8835906ce 0x1f843f887f30fd2 0x44057881b002e 0x2400084eb0006)))) (q (q (q (w 0x102008c00f0026 0x422e8003003a 0x16dc40d401789d6 0x240008809002e) (w 0x263f180110026 0x213200bc02302b5 0x1b5441c806f0032 0xa4000401986b2)) (q (w 0x3bc00c866d0006 0x92c127801701d6 0x206c00a8baf1a32 0xd6436a8809005e) (w 0x44004836d0cda 0x1f8c00780130002 0x51c02140098016 0x2e004800d0006))) (q (q (w 0x2400289a90235 0x244d48148801f 0x3f40b44011800a 0x88400582af01ba) (w 0x34001834d000a 0x1043f1400b8012 0x13ac6b8800b003a 0xc4000800f0022)) (q (w 0x240018025001a 0x1417c80088017 0x51c0e18190801b 0x3b400f400f8006) (w 0x417a847d001e 0x14004817d0006 0x3e00d8985007e 0x4e00289030011))))) (q (q (q (w 0x4c00489a50009 0x140bc80068027 0x2dd406d40078012 0xdc439080070ce2) (w 0x40098c3706b2 0x13ac00680af1036 0x2c0088003001e 0x2072001c0090062)) (q (w 0x1f0c4d5853f0042 0x30dc0b9812303a2 0x41b886710026 0x24002800b0006) (w 0xc41b8867116ce 0x40098c370012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h92 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2570664 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1070 u81 81),(R Z2116 u97 97),Z3003⟩,⟨(R Z298 u66 66),Z1228,Z2276,Z3434⟩,⟨Z554,(R u92 Z1443 92),Z2623,Z3697⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1827 98),Z2782,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4109 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1121 82),(R u98 Z2160 98),(R u92 Z3113 92)⟩,⟨Z381,Z1265,(R Z2326 u125 125),Z3500⟩,⟨Z613,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2655,Z3758⟩,⟨Z937,(R (R Z1899 u97 97) u103 103),(R u127 Z2847 127),Z3917⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,(R Z1177 u95 95),Z2205,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),Z2362,Z3578⟩,⟨Z653,Z1526,(R Z2696 u114 114),Z3801⟩,⟨Z970,(R u98 Z1949 98),Z2920,Z3946⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4167,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1202,(R u48 Z2235 48),Z3321⟩,⟨(R u15 Z513 15),(R u92 Z1424 92),Z2499,Z3620⟩,⟨(R Z718 u94 94),Z1766,Z2736,Z3854⟩,⟨Z1037,Z2080,Z2965,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4067 u39 39) u103 103),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1076,(R u34 Z2125 34),(R Z3015 u114 114)⟩,⟨(R u15 Z308 15),Z1236,(R (R Z2297 u47 47) u61 61),Z3458⟩,⟨(R Z561 u79 79),Z1447,Z2633,Z3716⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),Z2789,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4113 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1132,Z2170,Z3196⟩,⟨(R Z403 u104 104),Z1274,(R u48 Z2330 48),Z3524⟩,⟨(R u15 Z621 15),Z1501,(R Z2670 u50 50),Z3763⟩,⟨Z950,Z1905,(R u40 Z2871 40),Z3925⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4155,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1182,Z2214,(R u63 Z3266 63)⟩,⟨(R u65 Z449 65),Z1355,Z2374,Z3595⟩,⟨(R Z665 u79 79),(R (R Z1630 u16 16) u31 31),Z2706,Z3813⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2026 40) 48),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R u48 Z2242 48),Z3327⟩,⟨Z522,(R u92 Z1428 92),Z2525,Z3639⟩,⟨(R Z722 u94 94),Z1781,(R Z2748 u125 125),Z3863⟩,⟨(R Z1044 u17 17),(R Z2089 u33 33),Z2971,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4074,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),(R u34 Z2134 34),Z3085⟩,⟨Z329,Z1247,Z2303,Z3464⟩,⟨(R (R Z590 u16 16) u28 28),Z1464,(R Z2642 u123 123),Z3732⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z2799,(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),(R Z3201 u61 61)⟩,⟨(R u1 Z408 1),(R Z1285 u81 81),Z2339,Z3540⟩,⟨(R u15 Z631 15),Z1506,Z2680,Z3774⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),(R Z2881 u55 55),Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,(R Z2221 u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z483 u2 2),(R (R Z1367 u31 31) u59 59),(R Z2378 u112 112),Z3603⟩,⟨(R Z670 u79 79),(R u34 Z1723 34),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u82 Z1008 82),(R u40 (R Z2034 u39 39) 40),Z2947,Z3959⟩⟩,⟨⟨(R Z270 u2 2),Z1217,Z2257,Z3337⟩,⟨(R u15 Z530 15),(R u92 Z1433 92),Z2594,Z3651⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1795 u97 97) u103 103),Z2753,Z3873⟩,⟨Z1053,Z2096,(R Z2989 u50 50),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),(R u98 Z2151 98),(R (R Z3096 u28 28) u59 59)⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1256 u17 17),Z2311,Z3491⟩,⟨(R u92 Z607 92),(R (R Z1473 u31 31) u61 61),(R Z2646 u123 123),Z3739⟩,⟨Z926,Z1886,(R u127 Z2834 127),Z3913⟩⟩,⟨⟨⟨Z175,Z4127,Z175,Z175⟩,Z1167,Z2198,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z423 1),(R u18 Z1296 18),(R u48 Z2344 48),Z3560⟩,⟨Z643,Z1513,Z2691,Z3793⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R (R Z2909 u104 104) u128 128),Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4163,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,(R u48 Z2228 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z498,Z1381,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3616⟩,⟨(R Z695 u16 16),(R u98 Z1739 98),Z2727,Z3837⟩,⟨(R u82 Z1012 82),Z2070,(R (R Z2960 u123 123) u125 125),(R (R Z4022 u39 39) u103 103)⟩⟩,⟨⟨Z287,Z1224,Z2269,Z3382⟩,⟨Z542,(R u92 Z1439 92),(R (R Z2615 u55 55) u59 59),Z3666⟩,⟨Z815,(R u34 Z1801 34),Z2768,Z3880⟩,⟨Z1063,Z2109,Z2994,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u81 81),Z2117,Z3004⟩,⟨Z300,Z1229,Z2283,Z3446⟩,⟨Z558,(R u92 Z1444 92),Z2624,Z3703⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1828 98),Z2783,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4110 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1126 u94 94),(R u98 Z2161 98),(R u92 Z3117 92)⟩,⟨Z400,Z1267,(R Z2327 u125 125),Z3505⟩,⟨Z618,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2656,Z3759⟩,⟨(R Z940 u17 17),(R (R Z1900 u97 97) u103 103),(R u127 Z2850 127),Z3918⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4132,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1179 u95 95),Z2207,(R u127 Z3260 127)⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2363,Z3579⟩,⟨Z654,Z1606,(R Z2697 u114 114),Z3803⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z2922,(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R u48 Z2236 48),Z3323⟩,⟨(R u15 Z517 15),(R u92 Z1425 92),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3632⟩,⟨Z719,(R (R Z1768 u33 33) u39 39),Z2738,Z3858⟩,⟨Z1038,Z2083,Z2966,(R (R Z4038 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,(R u18 Z1077 18),(R u34 Z2126 34),(R Z3016 u114 114)⟩,⟨(R u15 Z314 15),Z1239,(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨(R Z563 u79 79),Z1452,Z2636,Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,Z2174,(R Z3198 u61 61)⟩,⟨(R Z404 u104 104),Z1277,(R u48 Z2331 48),Z3536⟩,⟨(R u15 Z622 15),Z1502,(R Z2673 u50 50),Z3764⟩,⟨Z951,(R u40 (R u34 Z1906 34) 40),Z2872,(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,Z1184,(R Z2217 u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2375,Z3596⟩,⟨(R Z666 u79 79),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2707,Z3816⟩,⟨(R u92 (R u82 Z998 82) 92),(R u48 (R u40 Z2028 40) 48),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z238 65),Z1214,Z2247,Z3328⟩,⟨(R u15 Z524 15),(R u92 Z1429 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3641⟩,⟨(R Z723 u94 94),Z1792,(R Z2750 u125 125),Z3864⟩,⟨(R Z1048 u17 17),Z2091,Z2972,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R u34 Z2137 34),(R Z3092 u59 59)⟩,⟨Z332,Z1248,Z2304,Z3465⟩,⟨(R u92 Z594 92),(R (R Z1469 u31 31) u61 61),Z2643,Z3733⟩,⟨Z917,Z1872,(R Z2802 u114 114),Z3907⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3220⟩,⟨(R u1 Z417 1),(R Z1286 u81 81),(R u48 Z2341 48),Z3543⟩,⟨(R u15 Z632 15),Z1507,Z2681,Z3787⟩,⟨Z961,(R u40 (R u34 Z1918 34) 40),Z2889,Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,(R Z2222 u123 123),(R u63 Z3271 63)⟩,⟨(R Z484 u2 2),(R u92 Z1369 92),(R Z2379 u112 112),Z3613⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2722 u55 55) u61 61),Z3829⟩,⟨(R u82 Z1009 82),Z2064,Z2948,Z3960⟩⟩,⟨⟨Z275,Z1218,Z2258,Z3339⟩,⟨(R u15 Z531 15),(R u92 Z1436 92),Z2597,Z3661⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1798 u97 97) u103 103),Z2755,Z3874⟩,⟨Z1057,Z2102,(R Z2990 u50 50),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4103 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u98 Z2152 98),(R Z3097 u28 28)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1259 u17 17),Z2317,Z3493⟩,⟨(R u92 Z608 92),Z1490,Z2647,Z3741⟩,⟨Z934,Z1887,(R u127 Z2837 127),Z3914⟩⟩,⟨⟨⟨Z176,Z4128,Z176,Z176⟩,Z1168,Z2200,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),(R u48 Z2345 48),Z3561⟩,⟨Z650,Z1515,Z2692,Z3794⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),(R (R Z2910 u104 104) u128 128),Z3939⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4164,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,(R u48 Z2229 48),Z3317⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),Z3617⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2730,Z3842⟩,⟨Z1023,Z2074,(R (R Z2961 u123 123) u125 125),Z4030⟩⟩,⟨⟨Z288,Z1225,(R Z2272 u112 112),Z3385⟩,⟨Z546,(R u92 Z1440 92),(R (R Z2616 u55 55) u59 59),Z3670⟩,⟨Z817,(R u34 Z1802 34),(R Z2776 u50 50),Z3881⟩,⟨Z1064,(R Z2112 u97 97),Z2995,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u81 81),(R u34 Z2119 34),Z3010⟩,⟨(R u15 Z302 15),Z1230,Z2285,Z3452⟩,⟨(R Z559 u79 79),(R u92 Z1445 92),Z2630,Z3704⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1829 98),Z2787,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4111 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z401 u104 104),Z1268,(R Z2328 u125 125),Z3517⟩,⟨(R u15 Z619 15),(R (R Z1498 u94 94) u125 125),Z2664,Z3760⟩,⟨Z948,(R (R Z1901 u97 97) u103 103),(R Z2855 u103 103),Z3923⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4153,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1180 u95 95),Z2209,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u65 Z446 65),(R u92 (R u82 Z1329 82) 92),Z2364,Z3589⟩,⟨Z663,(R (R Z1628 u28 28) u31 31),(R Z2699 u114 114),Z3806⟩,⟨(R u18 Z974 18),(R Z1955 u104 104),Z2932,Z3950⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R u48 Z2240 48),Z3324⟩,⟨(R u15 Z518 15),(R u92 Z1426 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3633⟩,⟨(R Z720 u94 94),(R (R Z1769 u33 33) u39 39),Z2739,Z3860⟩,⟨Z1039,(R Z2086 u33 33),Z2968,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4069,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),(R u34 Z2131 34),(R Z3017 u114 114)⟩,⟨(R u15 Z317 15),Z1242,(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨Z565,Z1453,Z2639,Z3722⟩,⟨(R u82 Z907 82),(R Z1850 u104 104),Z2794,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1151 u31 31) u55 55),Z2185,(R Z3199 u61 61)⟩,⟨(R Z405 u104 104),Z1280,(R u48 Z2332 48),Z3538⟩,⟨Z628,Z1503,Z2678,Z3765⟩,⟨Z952,(R u34 Z1911 34),(R u40 Z2875 40),Z3929⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4157,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1186,(R Z2219 u123 123),(R u63 Z3268 63)⟩,⟨(R u65 Z452 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2376 u112 112),Z3598⟩,⟨(R Z667 u79 79),(R u92 Z1649 92),Z2710,Z3817⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2029 40) 48),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨(R u65 Z239 65),Z1215,Z2252,Z3333⟩,⟨(R u15 Z525 15),(R u92 Z1430 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3642⟩,⟨(R u15 Z735 15),(R (R Z1793 u97 97) u103 103),(R Z2751 u125 125),Z3866⟩,⟨Z1051,Z2093,Z2977,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1095 18),(R u98 Z2145 98),(R (R Z3093 u28 28) u59 59)⟩,⟨(R (R Z348 u79 79) u103 103),Z1251,Z2306,Z3467⟩,⟨(R u92 Z597 92),(R (R Z1470 u31 31) u61 61),(R Z2644 u123 123),Z3735⟩,⟨Z922,(R (R Z1874 u33 33) u39 39),(R Z2804 u114 114),Z3908⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,Z1156,(R (R Z2196 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z420 1),Z1288,(R u48 Z2342 48),Z3553⟩,⟨(R u15 Z633 15),Z1509,Z2682,Z3789⟩,⟨Z962,(R u34 Z1922 34),(R (R Z2906 u104 104) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4161,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,Z2223,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z486,(R u92 Z1370 92),(R Z2381 u112 112),Z3614⟩,⟨Z681,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3830⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2065,Z2958,Z4017⟩⟩,⟨⟨Z276,Z1222,Z2259,Z3341⟩,⟨Z536,(R u92 Z1437 92),Z2598,Z3663⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1799,Z2761,Z3875⟩,⟨Z1058,Z2103,(R Z2991 u50 50),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4104 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1114 82),(R u98 Z2154 98),Z3111⟩,⟨Z353,(R Z1260 u17 17),(R Z2323 u125 125),Z3495⟩,⟨(R u92 Z610 92),(R (R Z1494 u94 94) u95 95),Z2652,Z3745⟩,⟨Z935,Z1888,(R u127 Z2841 127),Z3915⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,Z1171,Z2201,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u1 Z426 1),(R u18 Z1306 18),Z2354,Z3572⟩,⟨Z651,Z1516,Z2693,Z3799⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4165,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,(R u48 Z2230 48),Z3318⟩,⟨(R Z510 u66 66),(R u92 Z1421 92),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3618⟩,⟨Z704,Z1746,Z2732,Z3848⟩,⟨Z1025,Z2076,(R Z2962 u123 123),Z4033⟩⟩,⟨⟨Z293,Z1226,(R Z2274 u112 112),Z3412⟩,⟨Z547,(R u92 Z1441 92),(R (R Z2619 u55 55) u59 59),Z3690⟩,⟨Z820,(R u40 (R u34 Z1810 34) 40),(R Z2779 u50 50),Z3882⟩,⟨Z1065,(R Z2114 u97 97),Z2997,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1075 u81 81),(R u34 Z2122 34),(R Z3013 u114 114)⟩,⟨(R u15 Z305 15),Z1235,Z2294,Z3456⟩,⟨(R Z560 u79 79),(R u92 Z1446 92),Z2632,Z3706⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),Z2788,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4112 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,Z2166,Z3177⟩,⟨(R Z402 u104 104),Z1273,Z2329,Z3521⟩,⟨(R u15 Z620 15),(R (R Z1499 u95 95) u125 125),Z2665,Z3762⟩,⟨Z949,(R (R Z1904 u97 97) u103 103),Z2859,Z3924⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4154,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1181 u95 95),Z2211,(R u63 Z3265 63)⟩,⟨(R u65 Z447 65),Z1341,Z2365,Z3591⟩,⟨Z664,(R (R (R Z1629 u16 16) u28 28) u31 31),Z2700,Z3810⟩,⟨(R u18 Z983 18),(R u48 (R u40 Z2025 40) 48),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u48 Z2241 48),Z3325⟩,⟨(R u15 Z519 15),(R u92 Z1427 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3635⟩,⟨(R Z721 u94 94),Z1780,(R Z2747 u125 125),Z3861⟩,⟨Z1043,(R Z2088 u33 33),Z2969,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u34 Z2132 34),Z3071⟩,⟨(R Z323 u39 39),Z1245,(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨(R (R Z588 u16 16) u28 28),Z1455,(R Z2641 u123 123),Z3724⟩,⟨(R u82 Z910 82),Z1852,Z2795,Z3903⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),(R Z3200 u61 61)⟩,⟨Z406,(R Z1282 u81 81),(R u48 Z2333 48),Z3539⟩,⟨(R u15 Z630 15),Z1504,Z2679,Z3773⟩,⟨Z953,(R u40 (R u34 Z1916 34) 40),(R u40 Z2878 40),Z3930⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4158,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1187,(R Z2220 u123 123),(R u63 Z3269 63)⟩,⟨Z455,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2377 u112 112),Z3602⟩,⟨(R Z668 u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2719,Z3823⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u48 (R u40 Z2031 40) 48),Z2946,Z3958⟩⟩,⟨⟨Z244,Z1216,Z2253,Z3335⟩,⟨(R u15 Z529 15),(R u92 Z1432 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3644⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z1794 u97 97) u103 103),(R Z2752 u125 125),Z3868⟩,⟨Z1052,Z2094,Z2978,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R u98 Z2148 98),(R (R Z3094 u28 28) u59 59)⟩,⟨(R (R Z350 u79 79) u103 103),Z1254,Z2309,Z3488⟩,⟨(R u92 Z603 92),(R (R Z1471 u31 31) u61 61),(R Z2645 u123 123),Z3738⟩,⟨Z924,(R (R Z1875 u33 33) u39 39),(R Z2805 u114 114),Z3912⟩⟩,⟨⟨⟨Z174,Z4123,Z174,Z174⟩,Z1161,Z2197,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),(R u48 Z2343 48),Z3559⟩,⟨(R u15 Z634 15),Z1510,Z2690,Z3791⟩,⟨Z963,(R u34 Z1924 34),(R Z2907 u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u48 Z2224 48),(R u63 Z3273 63)⟩,⟨Z497,(R u92 Z1375 92),(R u127 Z2420 127),Z3615⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2067,(R (R Z2959 u123 123) u125 125),Z4019⟩⟩,⟨⟨Z281,Z1223,Z2265,Z3375⟩,⟨Z541,(R u92 Z1438 92),Z2610,Z3665⟩,⟨Z814,(R u40 (R u34 Z1800 34) 40),Z2767,Z3879⟩,⟨Z1059,Z2106,Z2992,(R (R Z4053 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4108 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1115 82),(R u98 Z2157 98),(R u92 Z3112 92)⟩,⟨(R u40 Z363 40),Z1262,(R Z2325 u125 125),Z3496⟩,⟨(R u92 Z611 92),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2654,Z3756⟩,⟨Z936,Z1898,(R u127 Z2843 127),Z3916⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,(R Z1176 u95 95),Z2203,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z437 65),(R u92 (R u82 Z1316 82) 92),Z2361,Z3575⟩,⟨Z652,Z1525,(R Z2695 u114 114),Z3800⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),Z2912,Z3945⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1200,Z2233,Z3319⟩,⟨Z512,(R u92 Z1423 92),Z2488,Z3619⟩,⟨Z706,Z1754,Z2733,Z3849⟩,⟨Z1027,Z2077,(R (R Z2964 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R Z296 u66 66),Z1227,(R Z2275 u112 112),Z3422⟩,⟨Z548,(R u92 Z1442 92),(R (R Z2620 u55 55) u59 59),Z3696⟩,⟨(R (R Z825 u79 79) u112 112),(R u40 (R u34 Z1811 34) 40),Z2781,Z3883⟩,⟨Z1069,(R Z2115 u97 97),Z2998,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
