import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 90119) (lf 62125695688749) (lf 122610245066955) (lf 3522863)) (node (lf 385039) (lf 1515673) (lf 1071984270166999206) (lf 3441003)) (node (lf 10330428896601853558792) (lf 6107537483) (lf 16040943791) (lf 136349643374616)) (node (lf 1315106070263595042) (lf 7852499029) (lf 136904768684216) (lf 138550948364346))) (node (node (lf 4764917767) (lf 32439284424723) (lf 14832853205) (lf 3178821)) (node (lf 3422724115) (lf 16980074653) (lf 16712081641) (lf 3375481)) (node (lf 6107144219) (lf 630859) (lf 64329148555347) (lf 138548935098396)) (node (lf 1035927981531652230) (lf 1540279456911474710) (lf 3129472) (lf 16912449603))) (node (node (lf 13490069641) (lf 3557187605) (lf 14967054497) (lf 3342675)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 130307900137643) (lf 3277185)) (node (lf 837755303000948874) (lf 925769) (lf 66528306159701) (lf 13087653934)) (node (lf 32438747488267) (lf 66526426882133) (lf 3514795) (lf 138553095848026))) (node (node (lf 15944059559947) (lf 101167352135830) (lf 827491) (lf 3514795)) (node (lf 5838659603) (lf 127008023060679) (lf 68727060930637) (lf 136349106503696)) (node (lf 19193315342) (lf 102158438020455122562727954) (lf 66528306077785) (lf 126456051843126)) (node (lf 1433647) (lf 16711885013) (lf 3473695) (lf 133057014022256)))) (node (node (node (lf 1138823) (lf 11879702673) (lf 999920078253801626) (lf 3408183)) (node (lf 95667176464522) (lf 1531963) (lf 1908841) (lf 3309933)) (node (lf 10330573028832560971784) (lf 7181262859) (lf 7584194665) (lf 100066027552796)) (node (lf 56628003266567) (lf 14832836821) (lf 70926889492573) (lf 14631329882))) (node (node (lf 11208351879) (lf 92484965266054652776169490) (lf 139103053766861) (lf 3293509)) (node (lf 5570224147) (lf 1515681) (lf 1925227) (lf 3219847)) (node (lf 3959644179) (lf 7315628109) (lf 1666395641519685682) (lf 1597475)) (node (lf 1515697) (lf 119311441748167) (lf 8658067569) (lf 126458199326806))) (node (node (lf 1812062219) (lf 1499191) (lf 14899970208) (lf 3473751)) (node (lf 46731190542357) (lf 1679561) (lf 129207851638955) (lf 85771570872336)) (node (lf 1286173) (lf 7583899665) (lf 68727597867093) (lf 126455514972206)) (node (lf 90067113590792198824411146) (lf 66526426882073) (lf 3391755) (lf 16241279077))) (node (node (lf 112160656171146) (lf 1515577) (lf 1892455) (lf 3342691)) (node (lf 100615582834835) (lf 1035937878814244998) (lf 132507057873101) (lf 95667712540696)) (node (lf 10805813401) (lf 120410819158163) (lf 66527500640313) (lf 136351656640566)) (node (lf 1360113478899384334) (lf 14564270233) (lf 3195173) (lf 138554706460786)))) (node (node (node (lf 1597579) (lf 132503030849681) (lf 51133398294557) (lf 3211577)) (node (lf 1140957193) (lf 1414162721943142426) (lf 13282160193960349040712) (lf 3457393)) (node (lf 7969714099905612644488) (lf 120410282221707) (lf 13577380161132188991536) (lf 117658213859356)) (node (lf 12282355879) (lf 16443416725) (lf 1711438235534524508) (lf 15704342595))) (node (node (lf 13356032135) (lf 133603213631667) (lf 14832738461) (lf 3293515)) (node (lf 82814444134824463330082835) (lf 581699) (lf 1630362445917470794) (lf 3539325)) (node (lf 6107389979) (lf 1062970472097464460) (lf 134706483585203) (lf 15704342563)) (node (lf 1908921) (lf 118211661586583) (lf 3187075) (lf 136353804124246))) (node (node (lf 9597722763) (lf 30239992635415) (lf 63229100089443) (lf 3359067)) (node (lf 1237015) (lf 1630279) (lf 1062978719843958954) (lf 9664225296)) (node (lf 1279072873654468620) (lf 47834460741651) (lf 136905641320661) (lf 136351119769646)) (node (lf 129204361715851) (lf 14564384981) (lf 3424531) (lf 131956831289446))) (node (node (lf 1140973575) (lf 66524279119897) (lf 1612345848116068390) (lf 3506535)) (node (lf 118209782145171) (lf 7047028807) (lf 138554573168874) (lf 13087473688)) (node (lf 10805780625) (lf 133605361344659) (lf 13872528070709319761976) (lf 117660227125306)) (node (lf 131403384971407) (lf 51133398278171) (lf 3211559) (lf 131403384971407)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 68725718556701) (lf 3506491)) (node (lf 792721505079378060) (lf 102816351084699) (lf 16175145191) (lf 3424627)) (node (lf 1269787) (lf 981896882577490058) (lf 132507124990128) (lf 128653330300956)) (node (lf 15503646887) (lf 48934106587159) (lf 16980549869) (lf 16241279043))) (node (node (lf 84122371432583) (lf 133053390700723) (lf 1827031) (lf 3539279)) (node (lf 12013723795) (lf 1630403) (lf 131407546245347) (lf 3441023)) (node (lf 120407060603019) (lf 5033746447) (lf 134156727763122) (lf 16912449571)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3326211) (lf 128657491050586))) (node (node (lf 11476885643) (lf 1396146124410372118) (lf 133606435250403) (lf 3490139)) (node (lf 5838675991) (lf 6912925767) (lf 62129722712141) (lf 126453501706256)) (node (lf 1812127759) (lf 63227757748243) (lf 138554908754132) (lf 13087719478)) (node (lf 128654538793098) (lf 16711885015) (lf 3522845) (lf 131957099724906))) (node (node (lf 3154239499) (lf 16711622839) (lf 131407143526599) (lf 3228009)) (node (lf 963870385950048390) (lf 14564270279) (lf 16175194347) (lf 126454038577176)) (node (lf 319523) (lf 1744981) (lf 136904835801273) (lf 128655343566906)) (node (lf 1071953480082833550) (lf 1558295504352788506) (lf 3408175) (lf 1071953480082833550))))) (node (node (node (node (lf 155655) (lf 62125695688721) (lf 999920078253867210) (lf 3277107)) (node (lf 96216999387275) (lf 2039993) (lf 1044962122311188646) (lf 3457387)) (node (lf 10330573011789929414664) (lf 7181279307) (lf 16040911023) (lf 138548666662936)) (node (lf 1368103) (lf 14564368595) (lf 1121530463204868280) (lf 14362001475))) (node (node (lf 79187223900077411688054791) (lf 63225878470707) (lf 14832853197) (lf 3195205)) (node (lf 5570207763) (lf 2072733) (lf 16175145161) (lf 3424633)) (node (lf 50029725442067) (lf 5167996941) (lf 64329148424243) (lf 11677319203)) (node (lf 1450151) (lf 1540279456911376406) (lf 1958111) (lf 16913031292))) (node (node (lf 13490135177) (lf 7852171315) (lf 14832836769) (lf 3359063)) (node (lf 7748434236364146507923) (lf 1646787) (lf 131407411962059) (lf 3309953)) (node (lf 981870491076804746) (lf 598033) (lf 66528306159669) (lf 117659421818926)) (node (lf 58827831894059) (lf 48934106603545) (lf 3547567) (lf 15435874405))) (node (node (lf 24740957921293) (lf 828762948696850582) (lf 860261) (lf 3162467)) (node (lf 3691175943) (lf 118210990497927) (lf 68727060930605) (lf 138548129792016)) (node (lf 157231907782670) (lf 120410953392339) (lf 66528305946681) (lf 128655075131446)) (node (lf 25841409253391) (lf 14564368537) (lf 3490079) (lf 136355548954736)))) (node (node (node (lf 1204359) (lf 16174686383) (lf 999919527894007962) (lf 3424567)) (node (lf 95667176464518) (lf 172627285393450) (lf 66528037642343) (lf 3285391)) (node (lf 101715631349911) (lf 58829979607051) (lf 8657969261) (lf 102265050841116)) (node (lf 56628540137479) (lf 16443449557) (lf 68727329366109) (lf 1597541))) (node (node (lf 13355835527) (lf 92487031301390908245950482) (lf 16980353237) (lf 3342661)) (node (lf 3422773267) (lf 1450145) (lf 59930565173291) (lf 3375485)) (node (lf 6107127827) (lf 14832738507) (lf 1666395090623021106) (lf 14362001443)) (node (lf 1450121) (lf 119311441748119) (lf 8658034801) (lf 128657222615126))) (node (node (lf 2885902347) (lf 31339772796967) (lf 14899937440) (lf 3490135)) (node (lf 86321931657363) (lf 1745097) (lf 1071986469458690250) (lf 95667175669776)) (node (lf 1279038238836817932) (lf 1513271052548505616) (lf 68727597867061) (lf 128654538260526)) (node (lf 90068884532266470469812234) (lf 66526426865689) (lf 3457291) (lf 16643981413))) (node (node (lf 112160656195725) (lf 31339772813337) (lf 56631493189671) (lf 3408231)) (node (lf 118207768879251) (lf 1646665) (lf 139104127639757) (lf 100065759117336)) (node (lf 10805813393) (lf 133605361377491) (lf 13872528070710125199448) (lf 138550679928886)) (node (lf 1360112928808026126) (lf 16711884953) (lf 3260709) (lf 138555109113976)))) (node (node (node (lf 1597587) (lf 1450129) (lf 68725718605901) (lf 3391803)) (node (lf 3288473609) (lf 12550824107) (lf 13282196226605860028488) (lf 3482023)) (node (lf 7969822190145161576596) (lf 129206375243915) (lf 132507057856689) (lf 119857237147676)) (node (lf 11745419399) (lf 9003002018649834406036) (lf 1711438235534458972) (lf 15705071722))) (node (node (lf 1122313) (lf 133602945163411) (lf 16980353181) (lf 3440975)) (node (lf 10134659219) (lf 614467) (lf 1630362445917470762) (lf 3359103)) (node (lf 102814874558611) (lf 614471) (lf 133605898215603) (lf 16107044899)) (node (lf 1908873) (lf 999917878962176198) (lf 3195139) (lf 138552827412566))) (node (node (lf 10403045515) (lf 1396146674501828646) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1677910035) (lf 5839069255) (lf 1071985919098699946) (lf 13087408144)) (node (lf 1279072873654419468) (lf 63228026200147) (lf 139104664576213) (lf 138550143057966)) (node (lf 129205167022219) (lf 136903762043093) (lf 3375385) (lf 133056342933606))) (node (node (lf 3154255887) (lf 1405154423445291032) (lf 1612345298024710182) (lf 3539303)) (node (lf 118209782145159) (lf 729161) (lf 131957302051020) (lf 117657945423896)) (node (lf 10805780625) (lf 8043744303020015894674) (lf 136905641238745) (lf 119859250413626)) (node (lf 792729753094504590) (lf 1558296054712647754) (lf 3309863) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 68725718491165) (lf 3522875)) (node (lf 792721505079378056) (lf 102816283967642) (lf 136904835915977) (lf 3506547)) (node (lf 1946378259) (lf 1053954476615417994) (lf 132507124957360) (lf 131951865233436)) (node (lf 15503515783) (lf 48934106488855) (lf 16980549853) (lf 16241942642))) (node (node (lf 9731907719) (lf 133053122240658) (lf 14967070935) (lf 3244369)) (node (lf 14161207443) (lf 1663171) (lf 131407546245323) (lf 3473791)) (node (lf 120409073885339) (lf 183623408467982) (lf 133605831098546) (lf 100067235512366)) (node (lf 58827026571307) (lf 999917878962077846) (lf 3350935) (lf 131956025983066))) (node (node (lf 13624369291) (lf 101717107957911) (lf 128658297348290) (lf 3539291)) (node (lf 47830433718279) (lf 5839052807) (lf 62129722712109) (lf 128652524994576)) (node (lf 157231907782670) (lf 63228026183699) (lf 138555110105300) (lf 117659958689846)) (node (lf 128655344099466) (lf 14564384921) (lf 3359007) (lf 133056611369066))) (node (node (lf 122891) (lf 12416639129) (lf 131407143526567) (lf 3309929)) (node (lf 1253401) (lf 15638012103) (lf 16175194343) (lf 128653061865496)) (node (lf 352291) (lf 5973385299) (lf 136905574121688) (lf 131953878499386)) (node (lf 1071952929991475342) (lf 121510733439179) (lf 3440943) (lf 1071952929991475342))))) (node (node (node (node (lf 155659) (lf 62125695672337) (lf 8191345281055680184474) (lf 3309875)) (node (lf 96216999387271) (lf 16711622809) (lf 1071984270166769830) (lf 3539307)) (node (lf 10330573028832560988180) (lf 7181393995) (lf 1080995317913796782) (lf 10469269532)) (node (lf 30239724199943) (lf 14832804051) (lf 2072701) (lf 14362894422))) (node (node (lf 13355786375) (lf 63225610002451) (lf 16980353243) (lf 3227973)) (node (lf 1812127763) (lf 16912957596) (lf 16712016073) (lf 3449251)) (node (lf 50029725442059) (lf 761933) (lf 1666395641519816786) (lf 12214255651)) (node (lf 1515687) (lf 1540278906820018198) (lf 1949918) (lf 119861129461846))) (node (node (lf 900803498022609030) (lf 7852204085) (lf 14899970264) (lf 3408215)) (node (lf 15944596496403) (lf 1679555) (lf 131407411962027) (lf 3342721)) (node (lf 981886983818403986) (lf 925713) (lf 68727329415253) (lf 119858445107246)) (node (lf 58827026554891) (lf 66526426882121) (lf 3383707) (lf 15704342629))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 893029) (lf 3260771)) (node (lf 5838659591) (lf 127008023044231) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 88521223381137) (lf 133605092925651) (lf 70926621024345) (lf 131953610063926)) (node (lf 1360113478899417126) (lf 136903762026649) (lf 3522847) (lf 138554572243056)))) (node (node (node (lf 1597575) (lf 11879702673) (lf 1810525) (lf 3506487)) (node (lf 95667109314694) (lf 172627285393434) (lf 66527500755017) (lf 3375473)) (node (lf 119307817394327) (lf 99740291233316286277107722) (lf 8657969257) (lf 10469531676)) (node (lf 10846928735012479320070) (lf 16443482325) (lf 14020102025498824900700) (lf 15435874371))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 14832803997) (lf 3162439)) (node (lf 5570256915) (lf 12416589985) (lf 59930564976683) (lf 3391869)) (node (lf 3959644171) (lf 15906480331) (lf 134706483716307) (lf 14630469667)) (node (lf 1908913) (lf 119311441649815) (lf 1729453183732744304) (lf 131955757547606))) (node (node (lf 5033385995) (lf 31339772796951) (lf 14765719712) (lf 3539287)) (node (lf 117108525703317) (lf 1745101) (lf 1071986469458690218) (lf 100065222246416)) (node (lf 10478164980977407000588) (lf 1728595) (lf 112434676543674628493180980) (lf 131953073193006)) (node (lf 102816082649227) (lf 66526426767385) (lf 3375377) (lf 16912449637))) (node (node (lf 1171471) (lf 66524279136309) (lf 1612345848116297798) (lf 3424615)) (node (lf 100615582834823) (lf 598087) (lf 139104396091597) (lf 102264782405656)) (node (lf 10805813393) (lf 120410953375891) (lf 13872528070710125199416) (lf 12482797626)) (node (lf 97318524510351) (lf 9150562459341049888920) (lf 3309861) (lf 97318524510351)))) (node (node (node (lf 106662426919046) (lf 1974449) (lf 51133398229021) (lf 3440955)) (node (lf 10035244958226898321416) (lf 12550824091) (lf 136905372803303) (lf 3359091)) (node (lf 7969822190145161576584) (lf 129207314768011) (lf 132507124990184) (lf 10469810204)) (node (lf 15503581351) (lf 1761367) (lf 1711436585663037532) (lf 16107044931))) (node (node (lf 13745036271623) (lf 133603213598867) (lf 9298154428528259072156) (lf 3457359)) (node (lf 12013707411) (lf 680003) (lf 1630362445917274154) (lf 3383707)) (node (lf 120407060603027) (lf 614415) (lf 134156727894226) (lf 16241279011)) (node (lf 1044936280432230536) (lf 8191327264458147414166) (lf 3260675) (lf 14630559834))) (node (node (lf 11476787339) (lf 1396146674501828630) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 1677910023) (lf 6912811079) (lf 1941613) (lf 117657408552976)) (node (lf 10805813403) (lf 63228026216531) (lf 139104933028053) (lf 102266795671606)) (node (lf 102266259726474) (lf 119311441764505) (lf 3424537) (lf 136354877866086))) (node (node (lf 139279) (lf 1515703) (lf 131407277777123) (lf 3178857)) (node (lf 819738705199775878) (lf 860233) (lf 138554371817676) (lf 119856968712216)) (node (lf 1319065) (lf 8929188018558074372242) (lf 136905641238713) (lf 12483076154)) (node (lf 1071953480082866342) (lf 1558296054712647706) (lf 3326247) (lf 1071953480082866342)))) (node (node (node (lf 4764852231) (lf 63225610018867) (lf 12839492372788973043788) (lf 3350935)) (node (lf 792721505079361672) (lf 1532061) (lf 16712016103) (lf 3178869)) (node (lf 1946378251) (lf 1053962173196812426) (lf 132506990739632) (lf 133051376877596)) (node (lf 100617059360903) (lf 47834326425623) (lf 16980484317) (lf 16643981379))) (node (node (lf 10268844169) (lf 133053390676114) (lf 14967087321) (lf 3162451)) (node (lf 12013756563) (lf 1728707) (lf 130307900334283) (lf 3506559)) (node (lf 120409073868947) (lf 925773) (lf 2007157) (lf 102266258800686)) (node (lf 58827831877675) (lf 999917328870719638) (lf 3449251) (lf 133055537627226))) (node (node (lf 13624500363) (lf 100617327796375) (lf 133056343859394) (lf 3244381)) (node (lf 47832447000599) (lf 6912794631) (lf 68726792478797) (lf 131951059927056)) (node (lf 19193348118) (lf 102157552558725185994768402) (lf 2039929) (lf 119858981978166)) (node (lf 3288703019) (lf 136903762043081) (lf 3408159) (lf 136355146301546))) (node (node (lf 3154239495) (lf 16711622839) (lf 127008828350631) (lf 3342697)) (node (lf 31337759301653) (lf 15638143177) (lf 16175194287) (lf 131951596797976)) (node (lf 417827) (lf 6241820755) (lf 136905574121656) (lf 133053390143546)) (node (lf 1450033) (lf 121510733439131) (lf 3457327) (lf 1450033))))) (node (node (node (node (lf 9518817198302440800262) (lf 1450159) (lf 999920078253867162) (lf 3522869)) (node (lf 79174434898054) (lf 16711622809) (lf 1071983720075411622) (lf 3244397)) (node (lf 10330573028832560988168) (lf 6107521035) (lf 1974385) (lf 95667980976156)) (node (lf 56628540203047) (lf 16443416787) (lf 70926889558125) (lf 14630469699))) (node (node (lf 10134610055) (lf 63225878437907) (lf 14832853149) (lf 3260741)) (node (lf 3422740499) (lf 1515697) (lf 1117024664621465800) (lf 3187075)) (node (lf 50031738724379) (lf 893005) (lf 1666395641519816754) (lf 12482723875)) (node (lf 1908903) (lf 122610110882003) (lf 8658067577) (lf 14362124374))) (node (node (lf 1138699) (lf 11363716797751741530132) (lf 122060556402848) (lf 3424599)) (node (lf 29139004497941) (lf 1745091) (lf 131407411765419) (lf 83572547584016)) (node (lf 981886983818403978) (lf 7583932433) (lf 68727329415221) (lf 11677769774)) (node (lf 58827831861259) (lf 48934106505241) (lf 3424519) (lf 16107044965))) (node (node (lf 85771571798154) (lf 100617260679318) (lf 958565) (lf 3309923)) (node (lf 5838921751) (lf 963880284776317062) (lf 139104396091627) (lf 10200834072)) (node (lf 10805813401) (lf 133605361361107) (lf 70926621024313) (lf 133053121708086)) (node (lf 1360113478899417102) (lf 16711885001) (lf 3178789) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 68725718605909) (lf 3522871)) (node (lf 1187857) (lf 172627285327898) (lf 66528037642313) (lf 3408241)) (node (lf 6789122479188201341064) (lf 129207314784459) (lf 70926084153393) (lf 13087506460)) (node (lf 10847144907794593103878) (lf 14832803989) (lf 1711438235534524524) (lf 15436636262))) (node (node (lf 13355901063) (lf 102816619585683) (lf 16980353229) (lf 3244363)) (node (lf 5570453523) (lf 12349472928) (lf 58830516477995) (lf 3416479)) (node (lf 6107127819) (lf 15906611405) (lf 134706483716275) (lf 15435874339)) (node (lf 1515657) (lf 122609976631495) (lf 3162371) (lf 133055269191766))) (node (node (lf 80396297311661228071944203) (lf 31339772698647) (lf 1859683) (lf 3277145)) (node (lf 116558702747794) (lf 116561924391106) (lf 1071986469458493610) (lf 102264245534736)) (node (lf 1279072873654468628) (lf 50033618231379) (lf 139104933028083) (lf 133052584837166)) (node (lf 129205167055019) (lf 12691900403601495457864) (lf 3490065) (lf 128658296356966))) (node (node (lf 1140973579) (lf 66524279136281) (lf 1612345848116297766) (lf 3457383)) (node (lf 118209782161559) (lf 5973286983) (lf 1135039063399416012) (lf 10201096216)) (node (lf 1319069) (lf 133605092909203) (lf 13872528070710125068344) (lf 13087752250)) (node (lf 131403519221931) (lf 1794139) (lf 3326245) (lf 131403519221931)))) (node (node (node (lf 1105927) (lf 16174686353) (lf 68725718605853) (lf 3473723)) (node (lf 720655664502898824) (lf 12550758555) (lf 132506789404873) (lf 3391859)) (node (lf 7969822190145161560200) (lf 1053962173263995074) (lf 1085498367919587504) (lf 126454307012636)) (node (lf 12282290311) (lf 48934106587207) (lf 139104664527069) (lf 16107724912))) (node (node (lf 40133852274697) (lf 102266796662930) (lf 1827035) (lf 3490127)) (node (lf 10403111059) (lf 811075) (lf 1630361895557480490) (lf 3408255)) (node (lf 102814874558603) (lf 581647) (lf 134156727894194) (lf 16643981347)) (node (lf 1400875) (lf 999917878962176150) (lf 3293443) (lf 126458467762266))) (node (node (lf 13624270987) (lf 1396146674501730326) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 3691192343) (lf 56630687899719) (lf 68727060930667) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 50033618214931) (lf 136355885498580) (lf 12214362166)) (node (lf 128655344124075) (lf 14564384969) (lf 3391773) (lf 138553901154406))) (node (node (lf 3154255887) (lf 12416639129) (lf 128108608643271) (lf 3211625)) (node (lf 963853893275631750) (lf 7047159881) (lf 138554573168844) (lf 10201374744)) (node (lf 1319057) (lf 8929206032956583854226) (lf 136905641107641) (lf 126456320278586)) (node (lf 1071953480082866318) (lf 1558296054712582170) (lf 3309867) (lf 1071953480082866318)))) (node (node (node (lf 2617434119) (lf 63225878454323) (lf 12839492372788570325020) (lf 3547567)) (node (lf 1204243) (lf 2072763) (lf 136905372803273) (lf 3252619)) (node (lf 3959660571) (lf 1679437) (lf 1990771) (lf 136349911810076)) (node (lf 127005875364007) (lf 1540279456911474758) (lf 139104597410012) (lf 16644595832))) (node (node (lf 110511187435657) (lf 3825639475) (lf 14967087265) (lf 3277139)) (node (lf 14161240211) (lf 1859779) (lf 130307900334251) (lf 3539327)) (node (lf 120409073868939) (lf 630801) (lf 68727597867123) (lf 11677491246)) (node (lf 58826892337163) (lf 1777753) (lf 3482023) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 133056612294850) (lf 3318163)) (node (lf 3691175955) (lf 98531217821732469624815622) (lf 68726792478765) (lf 133050571571216)) (node (lf 19193348110) (lf 102158438002440724053245970) (lf 70926621122665) (lf 12214640694)) (node (lf 7315234859) (lf 136903762043033) (lf 3440927) (lf 138554169589866))) (node (node (lf 122887) (lf 136901614297241) (lf 1071984270166999238) (lf 3391851)) (node (lf 31337759301641) (lf 1663051) (lf 16040943847) (lf 133051108442136)) (node (lf 811043) (lf 6241853525) (lf 136905573990584) (lf 136351925076026)) (node (lf 26941189365777) (lf 121510733373595) (lf 3506479) (lf 26941189365777))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79a3f6c36b0765 0x1ad42ed47ef80e6 0x1fc635285fa8bb7 0x1a8a3f9c13102b9) (w 0x116423f47f58d4a 0x5842ed86a08fef 0x1fee245856a8ff3 0x1ff63db81310eed)) (q (w 0x1ffe2e286b30b41 0x17b2400c6b50d65 0xb040c086290cbe 0x20162df866e9007) (w 0x2004350480788e6 0x1fec404c5a11003 0xaec15f84ca9017 0x203e2e185e4901b))) (q (q (w 0x7ea2e7c6610b9d 0x1af42d04811839e 0x20562f185c11027 0x205e2fe86930bc1) (w 0x98240cc2d1073d 0x60c133481b81a2 0x207e098815e903b 0x52410c1c303cd)) (q (w 0x152c2c74823846a 0x209e40b815e904b 0x1122414c4e70a29 0xf7c2c0482b886e) (w 0x20be3c28014905b 0x18d22e2c5c50d55 0x85415748318d26 0x20d633086369067)))) (q (q (q (w 0x95c2dec5bd0c15 0x194635a8650906f 0x184a41cc5c10c31 0x20f62ee883b8d5e) (w 0x5241cc8390cb1 0x1944355483f8f12 0x210e3d180149083 0x18aa422c76f0029)) (q (w 0x1ae42d048478b76 0xb3c21784489093 0x212e22583e907c6 0x2136217842b059d) (w 0x20aa427c19f03e9 0x16fc2fe4851884a 0x51c007814490a7 0x440098140828b))) (q (q (w 0xaec15e8402828f 0x118423284b090ab 0x21662e0860c90af 0x191a42dc5e304ae) (w 0x217e2ef885d8d4a 0x1ad432148618746 0x16f42ef48638d42 0x178c42c825890cb)) (q (w 0x21a62e1864c90cf 0x1aea435c7590029 0x16842fe886d8d26 0x1802438c1e910df) (w 0x217431946018b86 0x21ce35786ac8c67 0x56a2e0c5c10bc5 0x1884160487590c2))))) (q (q (q (q (w 0x6042dd85ee90ef 0x17be2a7857e8b77 0x160243cc4390b49 0x73c0fa487b834e) (w 0xae415e83bc90fb 0x22060e784ce90ff 0xa34304c83b0c11 0x153c29b488384b2)) (q (w 0x221e22c84cc910b 0x1914444c6af0ca5 0x1112446c3f51117 0x20c42f0488f909a) (w 0x1eb424a87a89123 0x183c43483a29127 0x2256402864890d3 0x1602305c7f10c15))) (q (q (w 0x16a437e47f1835a 0xf642c048978e06 0xabc1f587f09133 0x227613b889b82ea) (w 0x17f42df85e102c1 0x227e43081608bfb 0xafc24348a18e86 0x122c23848a38572)) (q (w 0x229e0e681f6914b 0x146a454c5fd03d1 0x81c0fc48ab834e 0x47c38b48ad8322) (w 0x198435e48af8eee 0x582458c5e30d7b 0xbf428d48b3902a 0x16fe2df8690916b)))) (q (q (q (w 0xa3a348c4890a35 0x1a9434c48b78386 0x15b245dc6151173 0x146a45ec6a10d22) (w 0xaf41da48bf8362 0x61c3db43b58572 0x171434a48c18eba 0x1a5635085708b8b)) (q (w 0x16ba305c60b03d5 0x1c2f388c38d4e 0x6ec0e288c58302 0x2326244856c918f) (w 0x145234bc6af0d2d 0x16bc00348cb89aa 0x21cc34745af8b62 0x1a3e29e858e8b63))) (q (q (w 0x17e241bc26f106d 0x184e30988cd8d5e 0x233e3bf81c30ea1 0x16422e1c5c30c35) (w 0x61c239461b8a7e 0x16402d84d291a3 0x235626a858e91a7 0x235e02a805709a5)) (q (w 0x167a34ac48b0d29 0x4f420348d989ce 0x1826304828a91b7 0xa3246ec6930d05) (w 0x70c25a48df8446 0x238e357867e91c3 0x1a02472c20903f1 0x149425886990d4a)))))) (q (q (q (q (q (w 0x19fe466867e8d33 0x102a466c18704a5 0x18f2473c2bb057a 0x23a6310863d8d4e) (w 0x164a475c4250889 0xe0c22248ed89ae 0xe0c1c2844491df 0x102a479c2cf11e3)) (q (w 0x110c1db48f586d6 0x23e6352866c91ef 0xb3a47dc4230889 0x108c20148fd8846) (w 0x24061c482ce91ff 0x146247bc8f7080d 0xb3a481c515035a 0xb3a482c3d107ae))) (q (q (w 0x864133490787ce 0xa6c06084069213 0x243648284449217 0x15ea487c385059d) (w 0x108447e49118ab2 0x15ec0d8857e9227 0x245e46e84b4922b 0x99c48cc1a504c1)) (q (w 0x24760fe82ae9237 0xb0400388c30c41 0x31401b80350c43 0x41608281070192) (w 0x230e281850108b5 0x247e10d82211189 0x10d2490c59b0ab5 0x14da491c29f053a)))) (q (q (q (w 0xd143dd4925889e 0x8c413349278dae 0x24ae118829a9253 0x1c42496c38b0b3d) (w 0x15ea497c7a5024e 0x1041674931894a 0x24ce17c82e68083 0x14d249ac36b076d)) (q (w 0xd9c2038937871a 0xef417c83b69273 0x1cec03986cc9277 0x221e27f8886927b) (w 0x5249fc20d03ed 0x101a4a0c0f101e6 0x5024a1c40b0656 0x5724a2c0bd052a))) (q (q (w 0x8c429d494781b2 0x252e35785dc9293 0x2536146883d02bd 0x15ba4a7c1770891) (w 0x14fc400c5a11002 0x254e44486b692a3 0x18824aac5a107e6 0xa3a4abc301060e)) (q (w 0x47c4a38959907a 0x100c02d831a92b7 0x21940b0495d880e 0x14c42ab495f84aa) (w 0x258e19784f492c3 0x2596244853d0ad5 0x12c2264c4c90535 0x125428d496789ae))))) (q (q (q (q (w 0x252c32949698b46 0x4c41fb87f31297 0x25b62d1844892d7 0x3844b7c34f0c41) (w 0x25ba4b8c3a3073e 0xf8c167496f86ae 0xf84483497387d2 0xc1409083f6920f)) (q (w 0x25de4b1851492eb 0x1a0e34186930cad 0x25e618284b707e6 0x57a4bdc11f02b9) (w 0x204458c5a11162 0x1494330869a92fb 0x166427b497f8cb2 0x14d42d181a30a36))) (q (q (w 0xb2c17d83730902 0x11642d184cd05ce 0x260e0d384869303 0x11642d1898588fe) (w 0x261c21c8980930f 0x1d0426983150626 0xc4e00784590b46 0xc4c29d81d3046d)) (q (w 0x1ba2189c00f08b2 0x34406b83b907aa 0x260610c853887ab 0x113242cc8590c95) (w 0xf8c0b98113071e 0x95429e8980930f 0x1984350860d0ade 0xe8c321864b0d6a)))) (q (q (q (w 0x10e43a182d90792 0x9bc189874901ae 0x572321c73b0dd2 0xa044c34981902a) (w 0xd1428d874c930f 0x6cc0d589898b46 0x9524c3c9870d96 0x262e0ae886590ca)) (q (w 0x1c1c29c81210432 0x44413480cd0722 0x139c3a940cd822a 0x263e03a88b2931b) (w 0x261c06681730d96 0x3c07c80e707c6 0x1d0c3a286430e76 0x9a412a40cd8872))) (q (q (w 0x19c423684890afa 0xe8c32586610c1a 0x1ba2321c2190e76 0xb6432183e501ba) (w 0x24541df83d30e86 0x154429a8539089e 0x1d32321c7490e76 0x261e2d585a7131a)) (q (w 0x1d444c384370199 0x582066c3130c86 0x2452189c3a110be 0x572321c55107a6) (w 0x2636073886190c2 0x25bc4ab832507ed 0x264e0e9892a9323 0x6644cac4990901))))))) (q (q (q (q (q (q (w 0x116429a855309ee 0xaba4cbc5a3059a 0x241c48a49998426 0x1d04166899b8aa2) (w 0x115c0c68472933b 0x16dc32f86670be6 0x57407280e1000e 0x187c35285e50cda)) (q (w 0x168409886bf0d72 0x1c8c39f84370e8a 0x11c254851f0e8e 0x264c3a182d90e7a) (w 0x265c3a484390492 0x5d407b499f819a 0x85413a82af04c2 0x8c429c855309ee))) (q (q (w 0x197c2f949a1859a 0x11cc003818d0b6e 0x1fcc33680e501c2 0x198435c85e30d4a) (w 0x268439e88130b42 0x1c8c39f84370e8a 0x113c1248047001e 0xb642d1805909a6)) (q (w 0x17ce4cb87490e86 0x267a4cbc3bf0899 0x33606684390be6 0x17ce4c3899b0ea1) (w 0x3361668741019a 0x1abc4cdc6b70b41 0x26862c7899f8d5a 0x154c3a88753130e)))) (q (q (q (w 0x12f429a853d0aa2 0x22ca066c4d5019a 0x1af432544bd80da 0x268e1d186bd8b42) (w 0x1ba406e89a585b2 0x24543a483bf07ca 0x190c29a874308b2 0x12fc14d43e58aa2)) (q (w 0x46425fc8230a76 0x20543f9815d0e7a 0x10ec174874507aa 0x1fca1eac741019a) (w 0xf144c84643902a 0xe8c1d2807b00fe 0x1794329864702c6 0x1ae430f86af0d4a))) (q (q (w 0x39c09886bf0d6e 0xb6421b87450b42 0x1c8c39f84bf0e7a 0x5404f83790e8e) (w 0x1d0c3a487510e82 0x1634209896e813f 0x1aac03d807f078a 0x1ad40b183a3074a)) (q (w 0x198435985e30c96 0x1d1407388130b42 0x154c3a982d9086e 0x46405e85390a7a) (w 0x1d241ea8743013e 0x13543a387230e7e 0x1d443a080cd002a 0x208c0ea409f87ca))))) (q (q (q (q (w 0xf562d1853b09a6 0xf9616687410be5 0xee64a082e90771 0x19841e4864b0745) (w 0x34407488130dd2 0x1d0400a82330186 0x3a405b891a81d3 0x1d441dc874305b2)) (q (w 0x14e41c585510722 0xf9404f873b0466 0x541ea84590e92 0xc6204fc741019a) (w 0xb3404f8741086e 0xa84383409f819a 0x3a64cf858c819b 0x9ee0cb827b04c9))) (q (q (w 0xe4635686af0d6d 0xaba1dcc62b0581 0x268a1eac09b035e 0x9ec37444bf81ce) (w 0x191c1d180d101b2 0x178e2d086b90d4a 0x1ba413dc0ed04f5 0x1a22f1c5e30792)) (q (w 0xe404b844d085a 0x1b403a86cb02e6 0xd5c37489570676 0xe941df83c50792) (w 0x198431b864b0746 0x178c39d80e71026 0x1d0c16c84370e8a 0x1cfc4ce87510872)))) (q (q (q (w 0xde416687470e46 0x1d2404f80170012 0x13dc0cd89948073 0x178e01884808337) (w 0x116429a85530335 0xf9401c45f3859a 0xe62d1809f0be6 0x27e2d0886d0cdd)) (q (w 0x17ce24583e588da 0x12e42d2462b8e9a 0x198432546378a6a 0x39403f81628c97) (w 0x16841c885928d5b 0x21b60e988228723 0x11124a0c4170e0d 0x112a4c8c38b071a))) (q (q (w 0x3c0ea499582e6 0x170c35f49a3846e 0x26a62d08291134f 0x1afc307c61f0c1d) (w 0x9bc4d5c5a104aa 0x48438349ad81ba 0xecc01783b6935f 0x26ce1c584449363)) (q (w 0xe431b80391321 0xe8c34986488073 0x26de13482ae936b 0x19524dcc1b1055d) (w 0x752351c6a30d4a 0xefc22249bb8532 0x26c417483b2937b 0x27061ec8914937f)))))) (q (q (q (q (q (w 0xe8a4e1c3d90889 0x1ae4352864701b2 0xb644e2c6e90b42 0x11143a183bf07d6) (w 0x1d4c2d4855b1386 0xcbc3a4874d0c6e 0x1d0416784eb09d2 0xfc41d246378072)) (q (w 0x1794323858d02ba 0x1ad430f86a50d56 0x168435986bf0d72 0x4c44d443f181ce) (w 0xfc439d82310e7a 0x14d4269853d036e 0xfac4e245e58432 0x16824d4c915077e))) (q (q (w 0x17cc3a849c58d76 0x1794227852f1352 0x17963a4874d0b52 0x11cc1df89b50cdd) (w 0x9840c1887b01a2 0x1cec2ad827d04be 0x14ec29e844f07e2 0x1d0c16c85e50a72)) (q (w 0x135431b85a30872 0x1d4c3a685a9065a 0xb3c274874909d6 0x26ea2f2c7410072) (w 0x10dc20145f380b2 0xcbc19685e50e8a 0x17963a08039059e 0xc40cc886d1345)))) (q (q (q (w 0x156c24e847f0902 0x13fc29a853b09a6 0xcb427585e508b2 0xe63a08039059e) (w 0x11122f2c0e702b9 0x19be1678637865e 0xb3c48383871229 0x268e404857090db)) (q (w 0x253c36549a984de 0xd1436549b5868a 0x1d3419789b49377 0x271c3a088f2938f) (w 0x13a447949c78072 0x23ce01c8741138e 0x113c4e3c48b08d9 0xefc48a85370ea2))) (q (q (w 0x19b42c7839f0a7a 0x1ad435286ab0c8e 0x3042d086b30d72 0xb3427583730ea6) (w 0xe41a684d50e82 0x1d0c16c84370e9a 0x27263a488f30872 0x262422681730d95)) (q (w 0x2624155844c9313 0x1af41cf83c90dd2 0xe0c1c28751094e 0x1d044e482cf10da) (w 0x1d0c16c8039069a 0x129e3a488f30872 0x1d443a984eb10d9 0x1d3425389870b52))))) (q (q (q (q (w 0xe82253c0390e82 0x113c1f2486d90ba 0x272613a825e9313 0xfe24e5c6bd073d) (w 0x3844ab833b02b2 0x191c31a83a501ca 0x1abc35286930ca6 0x18d635b86b90d76)) (q (w 0x168235dc1750899 0x1d444e583c50c6a 0x1c8c39f82d9122a 0xe0c1bc834d0e8e) (w 0x1d0c1b38745070e 0x129c27482cf06ca 0x27363a480390e82 0x27344c389150ea1))) (q (q (w 0x13a41678383070e 0x129e01c8741094e 0x16024c3c4ff0b49 0x273624e8481034a) (w 0x153c16783831229 0x17cc20449cf89d6 0xb3c196832f09a6 0x17ce27f845906ce)) (q (w 0x952312c6250581 0x127423f49d181ce 0x13fc22c800b05ce 0xdcc16684f693a7) (w 0x129c1f7843913a6 0x23cc3a08039139e 0x274e21b8744939f 0xb9a479c8f3139e)))) (q (q (q (w 0x273e23f84810062 0xea433749d58912 0xe43a083af06ca 0x19be1498236875f) (w 0xe1c18c853709a6 0xbc1328373059a 0x69c0d880090016 0xfbc1d789cf05ce)) (q (w 0x13fc4c280390e82 0x14da1d7c4a708b2 0xb3c2f984eb0ab6 0xebc3a28367086e) (w 0x116401c874111e6 0x12542bd43af894e 0x116424c89ce8be7 0x13a4167836509fe))) (q (q (w 0x129c01c8741075e 0xebe0ba86e88073 0x992253c73b04de 0x153c2cf48f384f2) (w 0x27661ec89be93af 0x4c414849db8e82 0x277e13f826493bb 0x275a4edc43913b5)) (q (w 0x1d042d48753109a 0x278e0bb844a93c3 0xb6425f89e5877e 0x1d341a286cb0e92) (w 0x23fe18788fe93cf 0x10bc4eb49e98e8a 0x4bc1fb49eb8ea6 0xd3c072897112ae)))))))) (q (q (q (q (q (q (q (w 0x194c1cf83a306ae 0x1a9432386b70d5e 0xd0436589e50d72 0x1d1c391873f068a) (w 0x1d2416c874d063e 0xe43a689e10b42 0x27960b686ca92e3 0x1c1c4f6c3450892)) (q (w 0x1d344b8840d082e 0x276c3a18741059e 0x27ac3a082cf13d2 0x25c601c8741059e) (w 0xfc24f4c44f08d9 0x199c22b846d0a12 0xd0416086290cbe 0x191c33683a5069e))) (q (q (w 0x1ae448a86a50a7a 0x39c25f85a1077e 0x1ba21f8c2d90952 0x27c61d189ef81b2) (w 0xfda4f9c3bf07d6 0xbfc39e89f58262 0x27de2d184cb1292 0x27dc227850908d9)) (q (w 0x1aac39d82d90b1a 0x1abc32986b30d6a 0x1ae4352866d0d6e 0xd144f2844c93ef) (w 0x103420b870713cb 0x245429e89f713f3 0x1ae4352864713e6 0x1cfc16c83f10b42)))) (q (q (q (w 0xc7c28f87470e46 0x276c3a18741059e 0x1d2401c874d13c2 0x27ac4b889d312e2) (w 0xfc63a082cf0072 0x14d24b8c6290581 0x11b429e89db889e 0x1a94350866d0ff6)) (q (w 0x16ac35986b90d6a 0x156c29a49eb8916 0x27ae4f585a093ef 0x27f63a889fb8b56) (w 0x17d24ffc7490e9a 0x15240c682c1108e 0x1a8433687fb08de 0x1acc35c86b50d4a))) (q (q (w 0x1c8c39f89a90b42 0x1d4424585ab0e8e 0xb742c289f7089e 0x1d243a689ff05aa) (w 0x26fc1df83db0dd2 0xfc43a082cf063e 0x16ac16c83e48d67 0x1d243a687510916)) (q (w 0xfc42c289f7089e 0x15aa359c6b30e86 0x26fc1df86b59012 0xe4426859f0a7a) (w 0x1d4424585ab0e82 0x1d4c3a4874d07e2 0x26f44fe48478d66 0x211c3a1884d05b2))))) (q (q (q (q (w 0x1d043a486b30ea6 0xf92359c74d07e2 0x18a432f866708ae 0x27ec1e283c10582) (w 0x1d1c391873f05b2 0x16ac18f84a90a3e 0x1d243a687510916 0xfc435984390e86)) (q (w 0x11b21f2c741059e 0x13e42d243f18926 0x484066873c8c53 0xe448140cd8262) (w 0x16921f2c3e509f2 0x211e27c86b3886e 0xd84474c8e90581 0x1966330865893f7))) (q (q (w 0x102a330c99d07c9 0x269c2d0499d827e 0x27f6405874c934f 0x1d224ffc4f91205) (w 0x27f43a44a018c56 0x280e4c883e493fb 0x27aa502c3d107c9 0x1d2427c874d05b2)) (q (w 0x28143a185a5077e 0x18aa4f5c6610ea2 0x1d443a4874305b2 0x26fc27c8535089e) (w 0x27ac50186610e82 0xf444df462b8b4a 0x132c02e831893d7 0x269c1464a03899a)))) (q (q (q (w 0x1d244e3874c940b 0x2826215859e940f 0x282e2d387530aa6 0x28063a482d91401) (w 0x10dc501844f1206 0x1d0c2d187510e82 0x1d44505862b059a 0x10e401c83e50cc2)) (q (w 0x19843a88a0b0c56 0x112a1f2c03907ca 0x254c1fa462b877e 0xe2422546618b42) (w 0x21342cf49538892 0x283614981d49417 0x2832507c4370889 0x14ec27f84cb00ba))) (q (q (w 0xe41f2888708b2 0xf942d188f087cb 0x194c09083f4941b 0x1ade2d086b70d5e) (w 0x27f2508c2610e75 0x168c4f34a13877e 0x30448d873b09f2 0x1d0450683730176)) (q (w 0x1ada4f3c74307ca 0x28362188707081a 0x1d450ac1770d95 0x1abc2ee8a1782be) (w 0x4841fa86538ca6 0xd3435b4a198e0e 0xb3c2188707081a 0x1d144f3874106ca)))))) (q (q (q (q (q (w 0x1d40af49e787ca 0x26d250ec1211437 0x13e44f3874d0b46 0x23ec1df89ca936b) (w 0x1d0c16789cb85b2 0x1d044da836b06ce 0x168c3a483e5069a 0x27842d58750936b)) (q (w 0x13e43a689b513c3 0x1d436549b58072 0x287e13c857e93cf 0x26d401c85331405) (w 0x11b2510c3e50e82 0x191c336839f05ee 0x168431a86b90d4a 0x288429b844f05b2))) (q (q (w 0x1cfc1678379070e 0xd343a087470e46 0x1d143a4874307ca 0x117615f845c86f3) (w 0xb9a1b9c2bd06e5 0xaf41bb42e78572 0xc6615d831886ef 0xba21bac2bd06e9)) (q (w 0xaec18d42e98572 0xc5e15d83168637 0x23d218ec2bb0639 0xae449946358876) (w 0x19b61c689208c8f 0x1fea35cc4391385 0x118c24847fb8b56 0x1536233854c8923)))) (q (q (q (w 0xc3216fc2b105bd 0x5ec0e5430d8566 0x124e23184928397 0x8aa116c17d0459) (w 0x5f4114422b82fa 0x6360bc818c8453 0xd82272c46509c9 0xad41ae4361856a)) (q (w 0xd7e15a835e86bb 0x63a0e4c17b0391 0x5fc22a418f82f2 0x114e0bf845288ab) (w 0x111222bc17f08ad 0x10ec47b48f5885a 0x231e0bd88c691ef 0x25ba490c2b312ad))) (q (q (w 0x16dc0034933856a 0x16e62dc80068b6f 0x1a2d9c5b3000d 0x171c01140078b6a) (w 0x16d62e5804e8047 0x2c2027c5c9009d 0x179c0c040b18ba2 0x17262f481808b8f)) (q (w 0x6022e5c5eb0301 0x181c12341818bda 0x174631182c0848f 0x1682160c6270581) (w 0x1b042d645a18d7e 0x17a636185ac8bcf 0x175a2d6c6c50b59 0x1abc02745d78d5e))))) (q (q (q (q (w 0x175635285d4809f 0x2c2011c6a50045 0x1a4c2da40b18d4a 0x176630f85d88b6b) (w 0x198a123c61f048d 0x1a9c31645eb8d4e 0x16ce35485b28bdb 0x17422e4c6a90b91)) (q (w 0x1a7c33c45d18d52 0x187e34f86248c0f 0x1a311c68b0cc9 0x1a2c2e540078d16) (w 0xb0634582c08b97 0x16da312c65f0c61 0x197c4b845b78cbe 0x17d630e85f48c4f))) (q (q (w 0x11522dcc61d0b71 0xadc2294455856e 0x115e15b845688a7 0x114a22ac46108a9) (w 0x118422b445388c2 0x187615f845a88af 0x52316c38712c1 0x1e3c00a4631857e)) (q (w 0x198e3cb80148cbf 0x52332c79f0029 0x1b4c00a46798f26 0xe9444a846c8d17) (w 0x1cec16c844f01ba 0xa1413c8a030dd2 0x1d442bd857f0912 0xd344da83790b4e)))) (q (q (q (w 0xd943a183670706 0xe1c50587530e92 0x1d0401c83e5059e 0x1d444818a0686f3) (w 0x11b41df84890af6 0x212442e88f9073e 0xd3401c8537089e 0x1a4e3a483e5136a)) (q (w 0x189a34fc9b50b49 0x1cea352c3c50782 0x56419d426384c6 0x20c4353c3f9074a) (w 0x21244e2888910ba 0x132c17f86a99336 0xd3401c86930a5a 0xdcc0608745136a))) (q (q (w 0xb641f28379059a 0x1d2434f84390e86 0x2784481874c86f3 0x1acc4da803906f2) (w 0xb941b94379936a 0xde2349c0c1002a 0xb9c4c1469f930e 0xc6416683730016)) (q (w 0x1a7c21c8437139e 0x221c27f84cb00ba 0xe41f2837908b2 0x20ec14643798e82) (w 0x1abe093828c8d3f 0xde43a0845b0a69 0x1d0416789910d7f 0x1b063a082cf11e2))))))) (q (q (q (q (q (q (w 0x251a361c9b30a69 0x1b160b486e90262 0x1abc38384310892 0x204c4cd85c11076) (w 0x1c1c2188448912b 0x255e4cd883b0d5e 0x26aa4b0c40d0891 0x1cec137896f81ae)) (q (w 0x1cf24b8c2190462 0xf6c374897112ae 0xdcc10c87450896 0x11124abc2cd0182) (w 0x25ba4b8c34d141a 0xfe24b7c73b094e 0x1cf44c1c131060a 0x204c32c896f0462))) (q (q (w 0x25c41ed86e90432 0x14dc060837312ae 0xde43a5874108b6 0xd343a286c1059a) (w 0x49c38349578d7e 0x25be206843107ea 0x266a4abc9570ea1 0xc144aa49719112)) (q (w 0xd34222840d12ab 0x1cea4c8c3790e96 0x192c1d080dd1236 0x1ba405d80c11026) (w 0xf641f5874306e6 0x1afc1a68991077e 0x1d1436082cd12ae 0x1d342768a0a8d7f)))) (q (q (q (w 0x1d042d385ab0ea6 0x264603a895e92af 0x1b2c374873b01ae 0x8640bb817504f2) (w 0x1d442bf82690896 0x1d0422d853712ae 0x26d636086bf06f2 0x270e1b980c10a6d)) (q (w 0x255c3a889b507b2 0x1d0422d86bf0a6a 0x1afe1bc86c1059a 0xb344fb842f0889) (w 0xde4360874108b6 0x1224155851c92af 0x13b43ff86a10ad6 0x27dc21784491426))) (q (q (w 0x1b04166874108b6 0xefc3a8853d06f2 0x200a4abc6bf12ae 0x267c2c849b5891a) (w 0x14f4509c40d141b 0x1afc4ab854f0ea6 0x137c2584a21888a 0x189c49981810616)) (q (w 0x9ac0c5846b05ae 0x26ac12c83a3069e 0x8c439d80dd0742 0x1cf4471864b0c1e) (w 0x22544cd88130b42 0xf641f587430dd2 0x14ec10c8a21077e 0x116c391873f0e8e))))) (q (q (q (q (w 0x1b0418f87490e82 0x1d4c1bc874b0e8a 0x62e35f89570a9e 0x246a44ac40d0b21) (w 0x76414d491b8176 0x288600780bf12af 0x1d044268a130ea5 0x288e35f84450a7a)) (q (w 0x15bc1348261094d 0xdcc1d587ff0d42 0x19b422483bf1442 0x1d440c58531059a) (w 0xde435f853d1446 0x22244c143ab8d82 0xeac39e834d1336 0x62c1bc874b0e8a))) (q (q (w 0x37448d873a8757 0x1ba4409864b0742 0xf641f5874306e6 0x14c451183bf0756) (w 0x1b04166818b069a 0x1d44a6418b8d7e 0x86414f873d0262 0x10bc4a7853b0d96)) (q (w 0x116c3a885a70ea6 0xeae1bc86c10e82 0x4844ba894b128d 0x103422581750dd2) (w 0x1472511c4310e0e 0x289e2b98a25842a 0x2282511c32f1446 0xefc37480d700ea)))) (q (q (q (w 0x253c22281750d96 0x1d0c16c8a230892 0x1d2c4a4873b13b2 0xde43a0845b0e92) (w 0x12b42ca4a238d82 0x2224439828f07ee 0x10c41524a299076 0x105c51485dc9457)) (q (w 0x1ba43838131128e 0x11243a1817502de 0x288c39e8a2b0d72 0x153c3a985a90e9a) (w 0x1b041bc874b0756 0x252c0af43ab8a7a 0xc1403a83f91447 0x1b2c14f873d0262))) (q (q (w 0x169c3a9842f129e 0x1d45114a2b8ea2 0xfcc38386cb0242 0x112c206843102ee) (w 0xdcc1ec86b9060a 0x1d2c3a282cd1442 0x16dc3024a2d869a 0x35c06a822b145f)) (q (w 0x1ba44b580a10482 0x1cfc2258175029e 0x12b451381270e46 0x1abc1478595038e) (w 0x49c2ec85c30d56 0x25bc383865b0ca2 0x1d14206832f0862 0x1d4c1a6853d0e96)))))) (q (q (q (q (q (w 0x28a432283a08143 0x1c1c09880d9082e 0x5d40b783bf0dd2 0x1ae422484450e86) (w 0x1d34516873d0142 0x28ac2a787530b52 0x62c1d5834d0a62 0x1d2c28f86bf0a7a)) (q (w 0x2863a286c106f2 0x2f414a81550281 0x17044a341558a76 0x554224418b9026) (w 0x116c4a184030622 0xe82115c4230e82 0xa32120c56f10c6 0xb641cf43ab823e))) (q (q (w 0x1d0c1a689ca895b 0x284115874906d6 0xe82115c3790d82 0x1afe35e85d981b2) (w 0x250c201831102a9 0x11140ba83ed06d6 0xde43a0845b0892 0x1b040508423059a)) (q (w 0x2784512874c82ab 0x14d42018573065a 0x25be03a816090c7 0x253c36589cb81b2) (w 0xd342ec864d101e 0xfac3a186e910c6 0x55422286b9077e 0xde43a0845b0456)))) (q (q (q (w 0x28636080a10846 0xcea0aac69f0bb9 0x4842f2422b8c66 0x1a7e27689028c67) (w 0xe1449b46c18e9a 0x14dc1c3853a90c7 0x1d450a844c926f 0x20c429a833b0716)) (q (w 0x218c35489c5069a 0x1c1a50ac2d9060a 0x1d14206843112ea 0x277c3744a27886e) (w 0x34406c81830ea2 0xe8c238856b0e76 0x24cc17982f5097e 0xcec29e807b00fe))) (q (q (w 0x20c4402864b0a6a 0x2714409834d0d42 0xb3c18f86a90ffe 0x116c3918747142a) (w 0x1d0c16c83050e82 0x10dc3a287490872 0x277e1bc874b0142 0x15443a985a70ea1)) (q (w 0x20e41464a158aa6 0xa7c066873d07f2 0x2642514c5a70ea6 0x5dc39d86cb01ce) (w 0x15fc226826904f2 0xd341c18a290ea2 0x24dc10c8a150a6a 0x1d0422d82cf10c6))))) (q (q (q (q (w 0x1d1421c8743060a 0xde43a580a1086e 0x85c4f3499193be 0x20c428c89e78676) (w 0x289c4f086570e9a 0x1d1418285a3065e 0xb641bc874b086e 0x1d2405084390e86)) (q (w 0x27da514c9df1322 0xb342ae85ab0d82 0xcec448815e8d83 0x1c1c03a81211457) (w 0x28b60bb816f0d96 0x192428d883113cd 0x28b422689f30ae6 0x153c3a985a90e9a))) (q (q (w 0x116c29a86c10ea2 0x1d1418285a30e82 0xb641bc874b086e 0x1d2405084390e86) (w 0x1b0651489df1322 0x4c41d2888b07f1 0x288439d873d01ce 0xd341b980c11236)) (q (w 0xb644c882cd0d82 0x10dc3a18745060a 0x1d2c3a480a10872 0x13ec2d240a186f2) (w 0x259c4c8c74d0d83 0xc144e288dd13bf 0x1d2c3a2844f0ea6 0x279e210842b10c6)))) (q (q (q (w 0x135450489df0ea5 0x113c4e288dd0962 0x25743a289b3060a 0x1d0416789e70e96) (w 0x14524d9c3790142 0x23744e244f589ea 0x277e3a5874d12ce 0xb3c4f389b30d85)) (q (w 0x1b0e1bc80a10e82 0x28224d9c94b07f1 0x23bc36149f389e6 0x2843a082cf13ce) (w 0x3842dc46c386f2 0x17ca4f3c16101ca 0xb4c3104a298aa2 0x25c44ba4a3185b6))) (q (q (w 0x103421687071467 0x28de20b8974946b 0x113451b816f0e0d 0xb3c51a899b1112) (w 0x1b0c21b87450e82 0x276a51ac3790e96 0x238c1fc84b1069a 0x33426a899b1112)) (q (w 0x28d43a985531412 0x1d141828741059e 0xde43a586c3086e 0x2826098828c93b7) (w 0x20ec39d82310e7a 0x1d4410c899b135a 0x241c1c585390dd2 0x1d144ed838307c6))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c21c84370e86 0x26ea361c741059e 0x194c4ba49db82ee 0x1c1c206844b0242) (w 0x1d2c36184450862 0x25c4513465386f2 0x28d620b8a32944f 0x1d2a4eac44f13a9)) (q (w 0x3644c74a27944e 0x1ba451dc6cb1473 0x28d4383816902da 0x10e43a18a27089a) (w 0xde43a586c30ca6 0x1c1c21889ec8ca7 0x27b63a5874d146a 0x1122513c5b90cd1))) (q (q (w 0x28fe2188a3d82da 0x27b61bc89ed0d85 0x20622d8c5b10b1d 0xb443544819869a) (w 0x113c4fb8985069a 0xc143a1858513be 0x4ac2db4a418e96 0x1ec03f89470cce)) (q (w 0x277c45985c108aa 0xc14391873f1026 0xfac37480d90e96 0x168c21c87431482) (w 0x284234851f13da 0x194c1bc86c3059a 0x19062dc864093db 0x29064f686c10141)))) (q (q (q (w 0x864521c34d0a71 0x156c098828d07f2 0x20ec444829d0e7a 0x203c0b04a459336) (w 0x36425880750d0a 0x1ba426a844f0d96 0xfac28a89cf042e 0x1d04522849512d2)) (q (w 0x28d438383050e86 0x1b0c16685850ca6 0x27b427d8a410872 0x194e1bc874b0142) (w 0x1fc03d82d31265 0x25a60b083a10746 0x153c154849d0af9 0x28d6137880093db))) (q (q (w 0x253c36583451321 0x1d4c050842f1483 0x200a522c6c30ca6 0xa3c1be823f037a) (w 0xfdc1fc848f051a 0x334400856b0e7a 0x1d04505853d053e 0xc7c391873f0e8e)) (q (w 0x222441d8751060a 0x1d4c3ff86a11336 0xde43a586c30ca6 0x12fc13d873a948f) (w 0x113c4c282d10c8e 0xfb452384d50962 0x168c16680a1077e 0x266c47183050e86))))) (q (q (q (q (w 0x1d2c52286c30872 0x251a13dc74d06f2 0x1ba43838a478242 0x1452524c17502de) (w 0x9ec2768a0b12ca 0x1d04524844d077e 0x1d443a185a3085e 0x204c3ff86a10b82)) (q (w 0x291432987530872 0x864492427b8d86 0x20ec471828d0962 0xa7c39e89470bba) (w 0x11341f586e9124b 0x1d2c18284390e86 0x153c06684d506f2 0x10bc13d89d7148a))) (q (q (w 0x259632987530d86 0x1104525c2a90afd 0x291413d854f12ca 0xe4213dc6530ea6) (w 0x1d2c3a6839189ae 0x259624a89768ca7 0x21b62ef83c910d9 0x10dc2118a410141)) (q (w 0x9ee361827b0e8a 0x97a361c3330961 0xd342034a418346 0x251c522c3a10232) (w 0x204c2e0864b01b2 0x7644954a4d886e 0x11141df8a4c949f 0xfac37484370846)))) (q (q (q (w 0x294621186b8949b 0x169c3a68a290ea1 0xe2421587530b52 0x27cc27789e094a7) (w 0xb3c50a83790e9a 0x28a2277c27b0e82 0x1b042774a5587c2 0x29543a844ef8142)) (q (w 0x29562d485a70e9a 0x249437489730d75 0x10e43a18305019a 0x282c26a874b09de) (w 0x1d4c50a8a5306f2 0x9ec3a082cf14aa 0x1acc3a244ef8142 0x1d4c4f984fb09de))) (q (q (w 0x1d041678a1514aa 0x13be13d80a106f2 0x169c27d89650ea1 0x21344f087530e9a) (w 0x2841bc8741065e 0x264250ac27b09de 0x27b43a94a538b56 0x112452987510b52)) (q (w 0x264413d8a150142 0x126428a49918142 0x1d4c3a684ed13db 0x13bc05085a70b56) (w 0x294e4c885a304f6 0x249437483eb0d75 0x1d4c26a854f019a 0x285413d85a913c2)))))) (q (q (q (q (q (w 0x1d1418284390e86 0xde43a58991086e 0x25a213dca530ea2 0xefc1f586e901b2) (w 0x203c42e8a49089a 0x113c25886850d02 0x125428a89cf09aa 0x294c3a8827b0e9a)) (q (w 0x10dc3a18745060a 0x1d044c885a30872 0xde43a587230e8e 0x2854277831f0142) (w 0x14942e2858c84f7 0xde629f845109ae 0x1fea277c35b1241 0xd541e483f50d46))) (q (q (w 0x1a064df87428b8b 0x5d437481210b8a 0x1c1c1c28389081a 0x14fc2108745085a) (w 0x10ac3a9827b0e9e 0x1d343a48741059e 0x1d0416783890896 0x1a1626a858c8b8b)) (q (w 0x1d2c3288a030d56 0xd54090837907ea 0x17142d184390e86 0x1d142168707081a) (w 0x1d4c3a7853f0842 0x11743a082cf0856 0xde63a4874d04f6 0xfd22e2c0d71301)))) (q (q (q (w 0x4842c686a39082 0x240c3a184d506aa 0x1d4429f85a30872 0xe8235dc27b0e9e) (w 0xf2406c83f51116 0x1ba4090868106aa 0x9ec3a7838502ea 0x10b438386bb0896)) (q (w 0x10843a2842b0ea6 0xe243a88379081a 0x112a1bcc741059e 0x1aee3a6868193b6) (w 0x135426b8a030e95 0x1aac292858d089e 0xfd432a86511172 0x10e43a183550242))) (q (q (w 0xe2420686bb0b46 0x10843a2842d0e0e 0x9ec3a787510a7e 0x1d04167842b0ea6) (w 0x135450147fb8e9a 0x1aac292858d089e 0xfd432a86511172 0x90606e82408ca3)) (q (w 0x1d0c35bc3550d6d 0xde43fd86c10872 0x1d142168707081a 0x1d3c3a082cf0842) (w 0xe2448a437984f6 0xde43a082cf071a 0x1fee090818a86f3 0x19c2420c1750dd2))))) (q (q (q (q (w 0xb6423683f30cb2 0x10e44ec488b860a 0x251c4a583f4924b 0x25a60ba86e90242) (w 0x16424c8c1fd136d 0x26de09386a38d46 0x1644357852307e9 0x276629185908d5f)) (q (w 0xe7a4f0c3790889 0x39419c8921078a 0x17044c0815f01c2 0x22241fc88130c96) (w 0x217c0ad4a159336 0x262e111898a94a7 0x113252ac9850e91 0x22241fc4a5786f2))) (q (q (w 0x21b606c886c94b3 0x5d437483551492 0x2976014801494b7 0x1afa40dc2191035) (w 0x29863748a5f877e 0x1492120c26f0481 0x189c33d4a638a7a 0xf2406c831294cb)) (q (w 0x14944ea856a94cf 0x1d0c1aa8a5e93ab 0x266a52fc27b0e9e 0x297c3744a5994b2) (w 0xb3c52b83d107c6 0x1d44584a5f8e82 0x1c1c535c12114d3 0x10e42224a6d82de)))) (q (q (q (w 0xde452d874314df 0x1922538c27b0e9e 0x11441cf84b111ba 0x29ce1aa830505b2) (w 0x29c41e88a5b0e85 0x1d443a082cf14be 0x278252fc27b0e9e 0x1d443a4a71886e)) (q (w 0xb6452a487585b2 0x29c43a24a5585a2 0x1b043a44a7194be 0x1ba41e480d910ea) (w 0x1d45334a7582ea 0x29e60ba8a778dd2 0x29ee29f898713f9 0x29f641589db0e99))) (q (q (w 0x10dc20381190315 0x5dc53a86ca94ff 0x101c08c84370892 0x29fc3744a75886e) (w 0xf441c183e30e86 0xb3c52f874514e2 0x286a52fc3790e82 0x1b2c3838a71823e)) (q (w 0x203c540c17702de 0x105c4db4a838b42 0x138c2708802936f 0x297c1f08a5689c7) (w 0x278252bc741059e 0x297c3a082cf07c2 0x16844078a4893c3 0x2a1e06c88b2950b))))))) (q (q (q (q (q (q (w 0x278421c8a850e85 0x167a4f0c74514ae 0x283c4f04a5789e6 0xb3c52f83e106f2) (w 0xd341db43798e82 0x105c09386ae93c3 0x48429f86a28d5f 0x10c442687070ea6)) (q (w 0xd541bc8741081a 0xfd2351c27b0e9e 0x113252fc121082e 0x112c21c87430d46) (w 0x30448d46a38ea2 0x287650e86ca9237 0x2a262d08177101e 0x266c3a5888912e9))) (q (q (w 0x10c454487069517 0x1b2a544c74506f2 0x29de0b6816914ee 0x286638384171431) (w 0x2854444841107e9 0x1c1c50ac1211336 0x1d0c1aa8a8d94ee 0x1d1c54484450872)) (q (w 0x9ec3a787510e46 0xfca351c7450d46 0xac1de497f92fe 0x2a3e29f8a0c9513) (w 0x1d3c2248a91881a 0x1fd44ea4a9384f6 0x1d044fe88491172 0x145424486b493fb)))) (q (q (q (w 0x1d2235ac53f09d2 0x22e43fa82d913aa 0x1d2c18288490d52 0x1d0c1aa89fd0d6a) (w 0x1d0454985a30872 0x1d3c29f83bf06f2 0xe7a35ac75104f6 0x21242d1885d14aa)) (q (w 0x1d04275845f0892 0x27561bc842f04f6 0x27522abc5570b3d 0x112421c874306aa) (w 0xde4217827b0e9e 0x10bc13d82cd0aae 0x1d1435a875306f2 0xd7a35ac6a3077e))) (q (q (w 0xd344aa435f91d2 0x27561a683f291d3 0x27f626582ff07e5 0xf9422c84ff069a) (w 0x24b61c4892c94ab 0x135c2c64a938aae 0xecc05d8376952b 0x12244654a978776)) (q (w 0x2a66170847e9197 0x1fda54dc2c91405 0x2a6c52a47f789fe 0xfbc3a084ff08b2) (w 0x2a6e10b851a94ab 0xcea54ec45913ed 0x2a7e16d83a30032 0x13fc550c4590995))))) (q (q (q (q (w 0x15c4122854c9547 0x20643fb454d8ad6 0xb2c24b84f5153a 0xd8240cc4fb0592) (w 0x2a961cf83a30152 0x11fc34e84890a99 0x113c3a484550bd6 0x1a76196831a8a9b)) (q (w 0x18fc1f282eb0581 0x1d1c1cf8aa5069a 0x284231fc74f0e7e 0x3442948219049a) (w 0x199c229424d84d2 0x13a418784ca9423 0x2a9e10b82ae954b 0x1a1a414c4f91051))) (q (q (w 0x9341d046078c0e 0x1a1e17083b2849b 0x2aa654e82cb07c9 0x2a52555c43b0b49) (w 0x4e431a4a958a7e 0xe416484f6955b 0x120201cc4ff1542 0xe8a557c48705f6)) (q (w 0xcac5014337866e 0xa6a558c4591542 0xbf44144ab38476 0x102405f8374956b) (w 0x108c18788ff156f 0x29f255cc437059a 0x29f63a8874314ea 0x1b2a548ca910ea1)))) (q (q (q (w 0x1d44415817714f2 0x29f455dc34d0e86 0x29f63a9874f1522 0x1d141aa8a770891) (w 0x1ba2548c7510e86 0x1afe1df83e90d7e 0x248416c80e50749 0x14a41fc8453044e)) (q (w 0x217445c88890a4a 0x189c33388491336 0x4c43288413081e 0x168c35a82c905d6) (w 0x1cfc3a387411522 0x1c1c53b84a90e46 0xd543a9853f136e 0x284c3a887430e8a))) (q (q (w 0x1d4c3a7853f14fa 0x2a0c22446518ea2 0x5bc22449b7886e 0x14fc44a89b694fb) (w 0x266c43987510e9e 0x1d141aa89829507 0x1d2c4cd88891506 0x1d4c3a787430ca2)) (q (w 0x2a0422446518e7a 0xbf4540844a9507 0x21cc2c984d50a2a 0x13e42d0899b101e) (w 0x200a548c27b086e 0x137c26e854b0a92 0x266c43985930b22 0x1cfc3a38a910e96)))))) (q (q (q (q (q (w 0x9ec17587510e46 0x1d4c32889b7081a 0x261c5004a918e7a 0x1524313866708ae) (w 0x21cc2c9859109c2 0x1d3432984a91336 0x10dc4db840d1522 0x1d4c3a8873f0e8e)) (q (w 0xbac28f873d0e86 0x146a270c65104f6 0x125c55789b78346 0x27c2548c4f908b2) (w 0x11324f8c3bf07d2 0x1ab44994a819502 0xfdc1fa8301060e 0x27c4540840d0d5b))) (q (q (w 0x266c407885d1112 0x1d2416c85a11092 0x1c8c3a381311522 0x1d14175873d0e86) (w 0x2a06328827b09c2 0xefc40c845b13ed 0x2554362834d0896 0x1d0c541840d086a)) (q (w 0x13843a282c90e7a 0x194413d82cb0e82 0x212442e85a1101e 0x27da362ca810e96) (w 0x116c1fc8a83869a 0x168c27a84970262 0xc144cd88890d8a 0x1cf43a08a810e96)))) (q (q (q (w 0x194413d82cb0592 0x2752362c4e10e8a 0x275601c8aa905fe 0xe7c1f983010d49) (w 0x115c33389f7069a 0x1d2450082d9089e 0x1cfc3a384a913aa 0xb2c28f87430ea2)) (q (w 0x13843a2865104f6 0x266c444884910ba 0x1b143a986530d8a 0xc64007837293ab) (w 0x115c50080391552 0x147c3a187510952 0x199c36282cb0592 0x1cfc3a3840f0c4e))) (q (q (w 0x1d143a989d50826 0x194413d82eb09c2 0xfe42278a828073 0x1d2c098830512ce) (w 0x266c44488e30072 0x13843a286c50e9a 0x1cf4328827b0596 0x5d41f640398ea6)) (q (w 0x29d2270c449088a 0x19463a187511576 0x1b163a88a5b0891 0x1d3c29f88950ca1) (w 0x266c43987530ea2 0x255420686c48ca3 0x1d2c328874506aa 0x19463a787430c52))))) (q (q (q (q (w 0x10dc35a84410d45 0x1d4453b8a188d8b 0x24824eac74306aa 0x284c2264a1981ca) (w 0xd5436286bf13aa 0x14fc32884370e8a 0x1d0c3a987510e9e 0x1afe1a6839e8ca3)) (q (w 0x1d2422d82d913ee 0x1d0c3a083bf1032 0xf241d748198596 0xb644fb834d073e) (w 0x112c360874908b6 0x18a4424885d1032 0xb2c3a187510e82 0x14e21d7c65104f6))) (q (q (w 0x1cec1a682310ab6 0x20663a184bf073e 0xe941f9812b1431 0x1a1428a4a7587ea) (w 0x113c23684890ac2 0xf0453a834d13ee 0x2924226840d1032 0x23e4444887313e2)) (q (w 0x21244cd880f10ba 0x1d1c3a482d90b42 0x1d0c3a987510e46 0x9ec17582cb0072) (w 0x10dc3a285a30ca2 0x2a4427a4685875e 0xebc2d18685092e 0xebe328827b0592)))) (q (q (q (w 0xde4166842309c1 0x1d144ea86b489c3 0x13863a7875309c2 0xefc54a8a7b0e95) (w 0x1d34224844b081a 0xd3453f46518ea6 0xfa44a886e9049a 0x22e442e8445077e)) (q (w 0x29ea342c53f1092 0x1d2c0ba86e90792 0x1944342840d152a 0x1d4c4cd88730e9a) (w 0x1a160608a208ca3 0x19463a786510e85 0x20663a18a5b0ea1 0x21741df824d12a1))) (q (q (w 0x93629f88491172 0x1d1440c88950891 0x266c43984e10ca2 0x1d4c3a7853f075e) (w 0x5dc51d44e18ea2 0xfa440cc6e90ca3 0x11242228743112b 0x18fa4eac4e104f6)) (q (w 0x13fc3a482d9067a 0x28342a485a50ca6 0x1d4c3a8844b077e 0x1d34424885d0e86) (w 0x1034270851f075e 0x206231fc9d507de 0x18fe3a1863f02ea 0xe2329c7f70e91)))))))) (q (q (q (q (q (q (q (w 0xb2c4ea8435053a 0x18fc270827b0592 0xd54126844c89c3 0x259a126c7450ea6) (w 0xd5c3a5844f1242 0xe843fb847f069e 0xb6416d80d90e92 0xbe417e89f10dd2)) (q (w 0x1c8c3a383bf07d2 0x9343a7844d05d6 0x21743a187530ea2 0x1d344cd88e31092) (w 0x1d1436285a3075e 0xe449184e1086e 0x1b1416582c9086e 0x10dc3a28a4909c2))) (q (q (w 0x1d0c2d0880f09c2 0x93627b84ca8073 0x112a1d7c4390891 0x10e435a84e187ae) (w 0xb2c1708a968c7f 0x9ec1eb8a6e8d6b 0x275621c844a9033 0x13d2510c27b07ae)) (q (w 0x28ee16484fb092e 0x281a4f0c0d113c1 0xecc22782d105c2 0xb2c3a8836b13ee) (w 0xde447d86a2940f 0x23ee1a685288d47 0x98408c8219080e 0x34413484a71436)))) (q (q (q (w 0x22cc4a888b90b82 0x14fc21c88491026 0x1d43a887530e9e 0x1d12253c039075e) (w 0x253c36584a714da 0x10e435183bf075e 0x110c31f44a78072 0xde435184a70846)) (q (w 0x23ea253c0390872 0x284c222463f8432 0x10e425383d70d47 0x1d4c3a7853f0072) (w 0xe451084a78ea2 0x23e43148a0691f7 0x34422d81610bbe 0x27dc1d983b705c2))) (q (q (w 0x1d440c843506d6 0x23ec0b781770d96 0x9ec16482cb07ae 0x1d0401c8439094e) (w 0x129e55a844a8073 0x1d1435b84e10e85 0x213421984250e0e 0xe43a08449081a)) (q (w 0x170450b44e18e9e 0xcb420488130232 0xb3427080390aae 0x206627685568d6f) (w 0x5bc38381771439 0x1adc3a288130b82 0x102235bc4e106f2 0x3c05f88fb8636))))) (q (q (q (q (w 0x1112503c95d06ea 0x1d0c35b84e1112a 0x22541eb8444912b 0x125c22e46b78d6e) (w 0x139c27c88291406 0x1c1c2068a32912b 0x1adc21287450866 0x3544904a138072)) (q (w 0xfdc0ae835306b6 0x5cc374812107ea 0x19644dd87230e8e 0x22543a688130b82) (w 0x1c1c3a28a130e96 0x10bc219842505d6 0x138435b840d109a 0x13863a780390e82))) (q (q (w 0xefc1f489ef0741 0x10cc4d783f48d6f 0x196435b844d081a 0xe436288130c96) (w 0x1d1421c874306aa 0x2a343a784e1086e 0x10dc3a1874506aa 0x1d1c3a784e10872)) (q (w 0x2a2a270c7510e46 0x10cc383840d094e 0x9ec22484250e8a 0x632253c03909c2) (w 0x19a413780db0bea 0x115c2b884710746 0x1d24500848b05b2 0x147c3a884a90fee)))) (q (q (q (w 0x1fd447c885d09c2 0x24ca06dc74d1092 0x2a7c1fb833d024a 0x36c3a5830512aa) (w 0xbe417e87430dd2 0x112c1df83d707d2 0x271442e88891062 0x1c8c3a388491336)) (q (w 0x10cc383840d05d6 0x9ec22484250e8a 0x129c3a6803909c2 0x636118825e824b) (w 0x12243a482db13d1 0x20a452a89210996 0xd3c1ab82ff09ce 0x25d41fa83f70e96))) (q (q (w 0x103421987070242 0x168c17587230e8e 0x10dc3a284390e86 0x153425844a784f6) (w 0xd3c16c84d5060a 0x1adc4f885150e96 0xefc17c82fd156a 0x222447184a7089a)) (q (w 0x266c42e88f90fea 0x147c2c287511092 0x1d1421c87430b46 0x138413d8125086e) (w 0x1ec0b144a78072 0x12c426c8933025e 0x36c2a689210e96 0xd5c1ce82d905b6)))))) (q (q (q (q (q (w 0x1adc4f886e9069e 0xefc1f482f905fa 0x16143a887230e8e 0x9ec175851f0072) (w 0x1d143a185a309c2 0x21243fa885d086e 0x204c2e0899b11c6 0x49421c84a70e9a)) (q (w 0x1c1c09086ac81b7 0x36c226840d0866 0x266c40988890b82 0xbac01c87230e8e) (w 0x10e43a184e104f6 0x36e09284370e8a 0x45408b80b3019d 0x45e4dd874c8167))) (q (q (w 0x10e43a18a8501b5 0x36a092c4370e8a 0x1ba41eb87430ca2 0x9ec092844507d2) (w 0x28641fb412589c2 0x4841a783571302 0x1d1c4cd8889142a 0x103417587510e46)) (q (w 0x10943a284330e0e 0xe4270827b024a 0x26044f083f4873b 0x10344cd88890242) (w 0x10cc3838443087e 0x36c09284250e8a 0xe61ce87430072 0x132c06dc32f09ed)))) (q (q (q (w 0x99e11e8266824b 0x14521cec4fb12c9 0xf4c16744a789d2 0x126c54c43d387ba) (w 0x11fc17c89ce87bb 0x138614282ae89b3 0x12542f9838d1221 0xb2c24f89108a9b)) (q (w 0x17d648789be8be7 0x100a328c49b1221 0xa142c046ad956e 0x1b1609a84068d6f) (w 0x20a6313867b07e1 0x1aea4b2ca0f0e89 0x108c1bc84370be6 0x1aee01c874512ca))) (q (q (w 0x259642488b90a49 0x1d1421b88eb0d75 0x1d0452689068d77 0x1aec1ec87430e8a) (w 0x6a428d46bb8072 0x149422789cc9377 0x9f42c049e98a7a 0x16024f8c49d13df)) (q (w 0x13e425085170352 0x29242264a0189ce 0x170432c89fd081a 0x244424a845d1026) (w 0x17cc1bc82cd09d2 0x1d3c1aa803909f2 0xb341bc49fd8d76 0x276c2264a138596))))) (q (q (q (q (w 0xccc53a4a15865e 0xfcc39187470682 0x113c292854506aa 0xd541f982ff0996) (w 0x19441bc8a1509fe 0x212445c89f90cb2 0x1d3450988130c96 0x1aec01c875313fa)) (q (w 0xd0449046518e9e 0x112a2a2c58d0a8a 0x135426585a31492 0x11c4052801f0a8a) (w 0x1d2422e82d9074a 0xfd41f982ff0ca2 0x192c32c88f913f2 0x204c42486ab0b82))) (q (q (w 0x24443a684890ffe 0xe4391874713fa 0x1d3c1aa87531426 0x1034222401f8d76) (w 0x1d0c2ac89c08a8b 0x7e5098039003e 0x213427589e90b3d 0xde627f874106f2)) (q (w 0x15ea328c44f1405 0x22e41bc849b13d2 0x7c01c84ff1092 0xde635d874f06aa) (w 0x1c8e37480dd0e75 0x14a410c825104c5 0x60c068853d0aea 0x12242388355122a)))) (q (q (q (w 0x9f4143872284c7 0x22e41d282630b02 0x204c424864b11f2 0xd541bc874905b2) (w 0x98e01c874f0d76 0xbec1bcc84d0d71 0x10e454b801f0e82 0x1d0c50986bb07de)) (q (w 0x112a00fc03904c6 0x1d0c2c084390552 0x7e00f803904c6 0x146a131c6b5111d) (w 0x13ec4e6457589f6 0x1ad42d183dc8e47 0x2554290858c87bb 0x1ffc4ef86ab13f2))) (q (q (w 0x135c35d83050e9e 0x125400f874b0e9a 0x1d4c50980391222 0x1d0c21c8a968a43) (w 0x2442447c2d105b2 0x23e4447846d0912 0x14843a484511092 0x7c3a5874f07de)) (q (w 0x148650980390d76 0xfe420689e5135d 0x1d3432c835512aa 0xc143a788130e46) (w 0x7c22f874b0d76 0xde2391c0390e82 0xfbc391874307ba 0x1aec00f874108be))))))) (w 0x1bcc0390a42 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(15,8929282596346788839470),(17,127242025229758921382625287),(28,136351119835182),(32,954875284208885897),(39,126033247002113479417102347),(79,2941056),(80,1094501166711423022),(88,127242468005662085500534803),(89,65289816507427531120648328),(102,1139506369343635483),(109,138554573168861),(116,576529479565672540),(130,3122240455364105195389349438561857214248787978),(139,131953073455150),(146,76171182144862937690120394),(162,119859250954395),(163,107214867234971),(170,157783878418458),(192,1819509228529090594),(197,70374582861849),(198,1094477526137757862),(199,1324114368627269638),(205,76171108353380844201148551),(228,10994520702001000833034),(229,10994736881380184383498),(276,11289668611578937106450),(277,188571210792974),(278,11289920815357093109778),(288,316949224343141682608794427417),(291,15975402816179129434132),(294,76171182144862937689981130),(305,626470808413884785196380381378),(307,8929061901822569136274),(317,133604085973038),(352,14794739153262386675778),(367,12027736550504451858438),(371,117661167575174),(372,126457260597382),(390,12175328519691929477130),(393,396364601467518990),(395,128657491853515),(396,119860459298954),(397,128656552321162),(398,128657491845258),(411,1540279456910983183),(430,12470404365078758055954),(431,2312442308819152052944432278290450),(432,12470512453668838203410),(441,981902380739747986),(442,1089988771796639890),(443,1089990970819895442),(444,8929264581948279357486),(456,576529479364337756),(462,9298280541963685781725),(469,172627285393437),(471,14765711520),(474,999917878962053270),(476,15052993570294320398402),(489,1121515618656944322),(490,96767761850510),(498,8966176081197418266670),(504,7302553858654636807934968194465862),(553,194620672491619),(554,194621209362531),(555,194621209395299),(558,16242229475),(584,1621357445551800392),(585,1621361844068098120),(595,1085498367852478669),(598,1540287703315832914),(606,9597616150),(607,576509136654090295),(612,8670992143371883397274),(620,71939646596776410427867330),(624,136901010129049),(625,2535581007852255610590876081225762),(626,13429788193594314162220),(631,2332724719933960997886116241883142),(634,9298244511517399384268),(656,9298249003018371465262),(674,14899937373),(678,76171514204273961841959128),(683,9335169527061367455956),(698,132506722295984),(720,3539072),(726,1837539574789636208),(727,14351864145614343323654),(728,1661898639633449068),(729,14499438098204019736582),(730,128451098641342737766514699),(731,14942159955973048975366),(732,15089733908562725388294),(733,1842027226665943074),(734,3449143),(735,3481969),(736,3514655),(737,3547451),(738,70372435378201),(739,1747451634491162658),(740,1769969632628015138),(741,1805998429646979106),(743,3514641),(744,14499591248083033849922),(746,3449113),(747,3416349),(748,1540279456911474713),(749,3383583),(753,8781695141208057766023),(754,157236001693722),(755,1801510777770672240),(756,1819525176280154224),(757,3187043),(758,3187015),(759,1139547611231617208),(761,9298280542513911234761),(762,569519521608697314683119009986),(766,20334166030),(768,3547439),(771,2990441),(772,170978017951786),(773,1400645325454360590),(775,3547447),(777,2580783),(781,14020102025499160502364),(782,15705358563),(783,14647165200672710262850),(784,2028448957264014187361744988487686),(785,3285347),(786,3318091),(787,14942313105852063088706),(788,16175161566),(789,14899478617),(790,136355885244595),(792,124804368777350),(793,1288079527045947421),(794,1094495120404332698),(795,130307027828941),(798,3187027),(799,1666447872617250931),(800,12507189738243388162054),(801,70374851567638),(803,119311374540934),(805,3514711),(808,71939794188738999694671971),(809,73450914556247342731542574),(812,3514715),(815,1035908187906162790),(816,576511335945879578),(817,1080944184179867760),(818,1116972981198831736),(822,16645005533),(823,100067572015250),(828,1053922586415644778),(831,2973999),(832,999917876209917998),(833,2974043),(834,1053958323832209555),(835,8523395679932775022793),(837,657604719695413264),(839,1711502557166149740),(840,132507124498537),(841,571994192429384540482069487754),(842,124524082331787358871683128),(843,3416435),(844,35063092006408789468790858),(846,130307833028746),(847,139104396099789),(849,999917873123008628),(850,122408203798455938494070850),(851,856757882665895117662961877062),(852,4722776358269995270214),(854,73148203431966121018425546),(855,7708172398800220013494626989596701),(857,1949915),(858,73148535482366097423524041),(859,136904768684185),(860,16711909591),(861,1089966775925948462),(862,2809984),(863,1540347076943732806),(864,16175128798),(865,1630362445917470791),(866,8191345281055679815827),(1014,8966117539351138853062),(1015,1360113478899417105),(1016,136903694680241),(1017,157236270161942),(1018,3449209),(1019,1094503917638443206),(1020,25300221966),(1021,576510785921196057),(1022,1035947773545725979),(1023,3383424),(1024,576527280542253112),(1025,247613398103517356856889933858),(1026,3481959),(1027,1914086473058533414),(1028,3088512),(1029,4722911482203815600216),(1030,130857723322563),(1031,3547423),(1032,8781708627814261244046),(1033,3506304),(1034,2351232),(1035,2482463),(1036,76473708765689470978261197),(1037,101167351095319),(1038,100617260548135),(1039,157236270161934),(1040,11142315338119512449038),(1041,8965991420966902775942),(1042,14020102025499160444981),(1043,20334198798),(1044,487304290122605574901487301315249060757570),(1045,14765744288),(1046,1121523864993988761),(1047,963850593868234838),(1048,3481935),(1049,16174743712),(1050,3514703),(1051,15532703475857474396182),(1052,2842939),(1053,3416379),(1054,2580767),(1055,981864992377716826),(1056,52594213581338889496674333),(1057,1134987379708313724),(1058,837749804301860922),(1059,16175161563),(1060,3440768),(1061,1139532764535849113),(1062,139103053611202),(1063,8781690611216795689130),(1064,16980336800),(1065,3481903),(1066,122060556427459),(1067,199018786103370),(1068,2810167),(1069,1292563883072208918),(1070,3449175),(1071,2810143),(1072,396364600662245398),(1073,133605831188693),(1074,1292563883072307222),(1075,1292563332980850710),(1076,1400667868462891030),(1077,819735405792378934),(1078,1292599619347955737),(1079,2482304),(1080,576487143736918030),(1081,3416445),(1082,3800425643781877055505),(1083,14315123807345938333762),(1084,1949911),(1085,136903694680231),(1086,8781708627814328426662),(1087,122060220686486),(1088,8781713157803979792559),(1089,2176963526167573512214),(1090,1139547611231699122),(1091,1094504467595583658),(1092,3416411),(1093,264950604278852041718247383122),(1094,1544785255830536218),(1095,599228873441241348969150865454),(1096,2744607),(1097,9187528005075795230806),(1098,626470808782878213464921809090),(1099,1135039057694302232),(1100,136904768676024),(1101,16711614617),(1102,16711606425),(1103,396364600662212622),(1104,64683951212675564973506574),(1105,130857387450534),(1106,13208413754460270542886),(1107,8781492448984833310859),(1108,216198623187353614),(1109,132507124498599),(1110,130854166061198),(1111,1035930179346415643),(1112,8590147598),(1113,8590114830),(1114,1085498366644265136),(1115,1414189110826229786),(1116,3449203),(1117,3039547),(1118,1020135438933228010921683484728),(1119,132507124572336),(1120,8486484158686758821927),(1121,131406874820783),(1122,247607957051759257103510880262),(1123,264949393987766175309473398790),(1124,13873000952519625441336),(1125,132507123949673),(1126,11437445227251558137903),(1127,9150422825756194070571),(1128,13208332681418425950255),(1129,1071985919098314891),(1130,1711498159119638644),(1131,1071985919098216587),(1132,1139544862318485724),(1133,8191345281055680061587),(1134,3481963),(1135,1414193508872806426),(1136,13355929156954310008879),(1137,3416427),(1138,1071952929722867854),(1139,122060489121946),(1140,950329897300754523),(1141,139103120875736),(1142,14020102025498623565916),(1143,122060556378323),(1144,14899912915),(1145,136901479940246),(1146,122060287942813),(1147,8080642293664194969750),(1148,3449191),(1149,70730351792736861997449354),(1150,995415928400838850),(1151,1058467972921311437),(1152,995414828352340162),(1153,16175186156),(1154,119311441690818),(1155,136903761952962),(1156,100616455241779),(1157,67103500542395485540008083),(1158,999920077985382594),(1159,995411529817456834),(1160,9298280542513307254996),(1161,121510733349058),(1162,16712106200),(1163,1914089222441615402),(1164,100617260687510),(1165,14161469587),(1166,12349341745),(1167,2028404386284037923462672724082694),(1168,247615514018863101733507317766),(1169,995415378645057723),(1170,9187514494833246404802),(1171,131956026245210),(1172,1094477526070509718),(1173,1094477526070542490),(1174,139104060383445),(1175,8043744272225300602907),(1176,136905573990601),(1177,2028466291749516060052333485178886),(1178,8966117539351138853014),(1179,133605831123122),(1180,8966135555399117086874),(1181,999917328870744214),(1182,819750799357165583),(1183,1071952929991303310),(1184,6420169567918512365614),(1185,999919527894032538),(1186,98416760938634),(1187,157236001456153),(1188,1094498968359362743),(1189,2842911),(1190,32438948675598),(1191,14899970193),(1192,4722929499351238246456),(1193,14899912864),(1194,576519582350270546),(1195,8633918497494601515146),(1196,157783878352922),(1197,391845605993062425),(1198,70730351792736862400512194),(1199,252231819058135054),(1200,14899478621),(1201,138554371817693),(1202,576524531696156754),(1203,13356005721448725102666),(1204,430851796330162609452084477981),(1205,414381198463688726),(1206,16040820896),(1207,19193315345),(1208,2842752),(1209,119310703411353),(1210,1558304301117038621),(1211,9298244511517399384285),(1212,3948044635120968810538),(1213,157234122432534),(1214,8590319642),(1215,35063091961364546388115530),(1216,8590147606),(1217,1558304301049856059),(1218,130857387704518),(1219,15772475614),(1220,1022387491137445958),(1221,4243016880121228509206),(1222,396364600662482970),(1223,8590114833),(1224,10737885233),(1225,8966176068551893532811),(1226,122060287451281),(1227,14765260889),(1228,12349341841),(1229,3408000),(1230,8191340772507713495179),(1231,3121280),(1232,70377133736044),(1233,576527279736946744),(1234,576517383058546710),(1235,2580608),(1236,4722911475605067718681),(1237,576491542320398358),(1238,4722911466257004249113),(1240,999917878962176135),(1241,1292583126337929242),(1242,20106703344301110340738612848971055138),(1243,132507124957351),(1244,15637807264),(1245,132507124957369),(1246,14899970137),(1247,69521425955105635693035714),(1248,16712106199),(1249,73753441132045579415355603),(1250,3473536),(1251,13208413754460270772294),(1252,12282380454),(1253,157236001447953),(1254,1121527164602958040),(1255,71939646596776410226426050),(1256,1396163716999209010),(1257,122607224176686),(1258,14497276064),(1259,1139547611231781084),(1260,114852675792885822756905011),(1261,95668317069358),(1262,1414180314733232170),(1264,999917878961135639),(1265,14899937425),(1267,123623216985055448723996682),(1269,69521425950600936554037442),(1270,132507124990183),(1271,136904768684215),(1272,136904701575351),(1273,9335151511563212071116),(1274,1558296054712582203),(1275,9298276039463033012434),(1276,65288414289139708428247086),(1277,2312442310028077872559061452996626),(1279,16175169771),(1280,1139547611097555160),(1282,70372704010266),(1283,4908922547125590342974219367317698),(1284,172629432950834),(1285,1139544861982654658),(1286,70377133736028),(1287,14765744344),(1288,222108463186019),(1289,117109666349102),(1293,19193348113),(1295,136905573990583),(1297,23286988814),(1298,16175169768),(1299,13097485548602093813766),(1300,9187573055923462799573),(1301,40686628061198),(1302,6420192067223676305454),(1303,11326598117525976858630),(1304,2028456387322249135360833805762570),(1306,4722911482202137485337),(1307,1558314197728321565),(1308,70374582853649),(1309,1135039612953878729),(1310,122060555919505),(1311,122059549286545),(1312,101167352135857),(1313,134156727500883),(1314,846818090371742449085144326166),(1315,1288079527045734425),(1316,10552321325013819645998),(1317,136905573990561),(1319,73450877460088965743984778),(1320,136903896260813),(1321,188567989174286),(1322,7018315433057865028904292325220398),(1323,9335151511563212128460),(1324,576510785586020378),(1325,52594213549826886513385518),(1326,873790146729861258),(1327,1558314196654506013),(1328,65590645865648801595408430),(1329,1666466560019808338),(1330,13318999627365622546498),(1331,544983389170769934),(1332,8590147601),(1333,70374851321873),(1335,14765719767),(1336,157234122432529),(1337,34760602292582301121052759),(1340,52594213549811492746280977),(1342,14899970205),(1347,70374582853646),(1348,8191322758105713991815),(1351,576529479901274204),(1353,9335169527061367455961),(1355,73148203422957272563351750),(1357,132507124957329),(1358,76171477315286115515269330),(1359,12619077197077225750535),(1360,8966189606292300816586),(1361,1094504467595583690),(1362,8892402629447102718157),(1363,132503500488849),(1365,15973703895),(1366,8966104026352293486731),(1367,1071983720075436198),(1368,601710798886883559748635672770),(1369,8929066404872709161106),(1370,1139543212648243401),(1372,1090000317138518221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c1f8860709c9 0x12dc17a83270a12 0x23e4471846d0962 0x114444788491336) (w 0x14842c283790e92 0x7c3a583051426 0xfbc01c855d0e8e 0x13ba00fc74f0d76)) (q (w 0xbc323437986a6 0x12b61aa84ac87bb 0x1d0c1aa83eb14c1 0x1d3c00f803907b2) (w 0x1af4256401f8d76 0xf9417d83b289df 0x14861b8853a87cb 0x100a303c0d702b9))) (q (q (w 0xef235dc32f065a 0x1afc29a46bd81a2 0xb4416c86528d7f 0x1c8e27c89ba8ca7) (w 0x113c3a3c9c30a69 0x223e3a182d908da 0x1ae4225816d0869 0x23e444789af8872)) (q (w 0xb2450983ef1092 0xf9c24d87490912 0x1b2c01c801f04f6 0x10dc4f1488f868a) (w 0x1b2c44787451387 0x7c13d83e7068a 0x14f4506488f8072 0x11b2447c753111e)))) (q (q (q (w 0x112c3a485a30ca2 0x1d2c524865314aa 0x163426a84d70a12 0x1aac2e0865911f2) (w 0x1d0c3ff88131092 0x284c3a08745135e 0x15ec29e87530592 0x7c13d83e7111e)) (q (w 0x270c1a286cb0072 0x9ec1f383450d96 0x1472328c039003e 0x1aac2c684d5055a) (w 0x13d42d1844b0ffe 0x15ec2c0853d0e46 0xb24328874d093e 0xe400f827b07ce))) (q (q (w 0xf9c4fc46518ea6 0x1d1400f827b0072 0x13d2329c6510ea6 0x11142c085a30e46) (w 0x9ec1f382c9093e 0x1d34507865289eb 0xf9c328840d09ea 0x13d601c801f04f6)) (q (w 0xf9c27a854f143d 0x194601c801f04f6 0x1cf42d284c50535 0xfd429b8119024e) (w 0x204c4d586590432 0xd3406886510e76 0x9a417d83e50776 0x1d1421987070afe))))) (q (q (q (q (w 0x153c2bd8445084a 0xe400f827b07ce 0x21043a143e589ea 0x10cc383844b07ca) (w 0xf9c22284250e8a 0x13d401c801f04f6 0xf9428285a487cb 0x153c2bd849b093e)) (q (w 0x7c13d83e709ea 0x26243a343e58072 0x10e421b874305b2 0x126c3a484891426) (w 0xf9c27a854f0af6 0x13d601c801f04f6 0x13d4222840d07c9 0xe400f827b07ce))) (q (q (w 0xe608c815e803f 0x279a1f2c45108d9 0x160a27ac15f023a 0x13ac2ab465194c6) (w 0x39c0b04653859e 0x1cf619589008e47 0x1fca420c5730e8d 0x8d414d488f81ce)) (q (w 0xfdc4a581629313 0xcac48749af8262 0x270e3018228921f 0xdda362c3710d89) (w 0x192c34d49df8706 0x2066166881893cb 0xe824f4c49d0d6d 0xd541cf49f986aa)))) (q (q (q (w 0x11b446584b093fb 0x3641aa83129197 0x1a563ff86948627 0x194a41cc839051d) (w 0x86412f4653909a 0x284e42688189407 0x15f250ac5970e8d 0x85428e82830b32)) (q (w 0x25a61aa8968942f 0x13a43a18a730e95 0x1d041df890707b2 0x169c3a885a90e9a) (w 0xf9c4264a1989aa 0xc4a50ec44b0892 0x35c4af4a2180ea 0x161c2c4897e9467))) (q (q (w 0x1d3c1aa8a7308a2 0xf9c1ec827b0e86 0xc142d38751077e 0x29265118a368b0f) (w 0x295603a8a4d8242 0x5dc0b786cb0e0e 0x1d243a585870896 0x16a43a684fb09f2)) (q (w 0x28843654587803e 0x1d0c374874f02ee 0xf9c1ec83eb04f6 0x161c3a98741143a) (w 0x9ec40c4a21877e 0xb643a183d7120a 0x1d343a08449145a 0x28b600f87510b56)))))) (q (q (q (q (q (w 0xd54445855f12fd 0x28922afc30508a2 0x1d3c3a3888b8b2e 0xf5c17e87430abe) (w 0x28b4206842b109a 0x1d243a5845b060a 0x16ac3a684fb09f2 0x1d4c3a08a210ea2)) (q (w 0x1d1400f85a50b0e 0x15ea2afc68108b7 0x157c3a6849f1116 0x116c2228741109a) (w 0x1d142d285870ea6 0x48451189748abf 0x1d2c445c0750d03 0x1d340bb84f90d96))) (q (q (w 0x1c1c2af87510b56 0x112c222840d0866 0x1d142c3875308b6 0x1c1a22dc5a5003e) (w 0x167a2afc16f12d2 0x161e27685150ae6 0x25724b4c4a1142d 0x13b427382cf0706)) (q (w 0x13ec24a847e942f 0x228416882d90e92 0x117c365807501b2 0x253c3a18ab90dd2) (w 0xf641f5827b0846 0x1d343a883e7120e 0xefc3a085a90b4e 0x5dc4b481169143)))) (q (q (q (w 0x22843a984250892 0x2a4a08bc01f08b6 0x10943a0827b142e 0x1d0c1a68a78942f) (w 0xb241eb8ab512ba 0x1d340bb86cb142e 0x112408b87510b56 0x22843a984250e82)) (q (w 0x165208bc45b003e 0x13540b085dd10e6 0xab439d851d01ae 0x15ec2c0853d04f2) (w 0x5d436586e900ea 0x1d343a8849f02ee 0x1d4c16785a90b4e 0x103421284210846))) (q (q (w 0x7c3a084450896 0x160222dc11708b6 0x3344a348a18506 0x1d22066c5a90ea6) (w 0x129c50c845f09b2 0x1d0448384a10a2a 0x193440780cd0e9a 0x9ec3a783550742)) (q (w 0x1ba406c83bf07ce 0x168c21c874307d6 0x1d4a28ac01f08b6 0x3343a685150b0e) (w 0xd541d0864d101e 0x9ec374874f01b2 0x1d041f3890707d6 0x10e43a1843d077e))))) (q (q (q (q (w 0x33622d801f0b46 0x9ec54985131371 0x85428d451385fa 0x1d4c3a685130a2b) (w 0x3343a885a70b56 0x168c00f843d0882 0x33622d89d308b6 0x276c14181ad055d)) (q (w 0x157a289c0cd1142 0x1d3c226816f1282 0x33424a849f0142 0x10e43a185130e9a) (w 0x157e22d84370e8a 0xa0c2bf838d0ab1 0x125424f855f0142 0x1d3406687531142))) (q (q (w 0x1964353455f8a26 0x11b433888350c96 0xd543a5830508a2 0x28416c874f1402) (w 0x122424a849f0e92 0x10dc3a284390e86 0x334289874d0abe 0x26ec2c040a188b6)) (q (w 0x168c289874d0142 0x1d22050c0cd08b6 0x48413d8875092e 0x1c1c3a780d90792) (w 0x5bc52d86e90d96 0x16ac3a6817502ee 0x10dc3a284390e86 0x116c00f80a10ea2)))) (q (q (q (w 0x1134251884c892b 0x1d4c0668741092a 0x1d442d5874d0b4e 0x1452066c01f0142) (w 0x1d442d5874d0b46 0x33422d801f0142 0x2861c58558803f 0x115c23640cd8afa)) (q (w 0x152c2a484e288b7 0x127e09383f4892b 0xeea271c3450ec9 0xd14366451387b6) (w 0x161e0e7829a8abf 0x16da338c45909a5 0xb3a353c12b025e 0x13923a0c431085a))) (q (q (w 0xe0c29a4941864e 0x274e22c89bb8716 0x22364fe83551119 0x7ea47ec38911f9) (w 0x36444f49db83b6 0xb6411584ac93fb 0x133419683188457 0xa0415744ad89a6)) (q (w 0x26250bc2131403 0x27204bc0970356 0x13dc5504a198366 0x21ac41185209443) (w 0x6540fa4a2d8eb2 0x29862af876494b7 0x7a2531c12102bd 0x79a536c6010306))))))) (q (q (q (q (q (q (w 0xe242034a738c02 0x277c1dd4a75859e 0x29de05c801493bf 0x163a53cc2370a75) (w 0xbe41744a7b89be 0xdb453fc3bd076e 0x2a0e1b5853a9503 0x2aca542c36b14f1)) (q (w 0x250c53a4a8b839a 0x2a360cf826494eb 0xa2a548c613051d 0x75426946138c26) (w 0x2a6617082ce952b 0x99c0d2823d04c1 0x2a860c488c484cf 0x14a2554c2030d9d))) (q (q (w 0x1a5c2944ab58446 0x2ae61118252956f 0x156255dc4f91529 0xcbc2684abd8b36) (w 0x7aa55fc30f0812 0xac24346138c26 0xb8453a4ac18052 0x2b0e43f83bd076e)) (q (w 0x79414581831405 0xdd2501c6010b86 0x60c4844ac5870a 0x2b1e26b858e9213) (w 0x2b2603080631189 0x48c565c0c5029d 0x2b3622885268247 0x167c195866f09a1)))) (q (q (q (w 0xa4c268466f89d6 0x10221fdc59f07f6 0x1692567c4d30b46 0x2b3a200c4bb0802) (w 0x1004149859d052a 0xf4c3a3823707f6 0x14d4060866f057a 0x24544dd854f0a6e)) (q (w 0xcb426943fb8a9e 0xd143674401899a 0x16941d387468cdf 0x26ec29a84c7061e) (w 0x17f62fe81ea959f 0x16941d384370e8d 0x22ca1d3c5351376 0x108c2044ad181ae))) (q (q (w 0xb3c1ec874715a7 0x14d415e89bb05fa 0x21be43781ea95ab 0x2b3c1d385a315a9) (w 0xaf44dd82cf0532 0x14d406082fd046e 0x20445943a78a6e 0x21c256ac0d7159f)) (q (w 0xf643a34871830e 0xb3c20085a3157e 0x14d415e89bb05fa 0x2b6607383a095af) (w 0x14dc0608295046d 0xe9e29a83a715ae 0x2b4e21b830f15a5 0xe9c56bc2830af9))))) (q (q (q (q (w 0x45e4668116874f 0x23363bd811f0e35 0x2b6e3e882d90675 0x13321d3c3a71229) (w 0x17da56ec40109ee 0x1dea0e4c1c90b6e 0x14c52e4adf868a 0x156a52ec1f703ea)) (q (w 0x7d2570c537126e 0x13f428d4ae389fa 0x2b9e55782e695cb 0x1202574c459090d) (w 0x6940fa4aeb88b2 0x6940f94aed8352 0x230c29b4aef8352 0x2bce337877a95e3))) (q (q (w 0x145a57ac50314fd 0x19a422a4af789ce 0x24142254af98b76 0x2bf61b78a7e95f7) (w 0xc6e20589430635 0x121257fc5010959 0x14fc3ed4b0189fe 0x1b8c29f86de9607)) (q (w 0x13e427d861c960b 0x2c262288760960f 0x2c2e18383011265 0x204257fc1cf15fd) (w 0x73c26948118a02 0x290e29e8a42961b 0x2c3e36d83450fb1 0x1b24588c3450e35)))) (q (q (q (w 0xb2416584349627 0x2c5e14182ae962b 0x2c661db89b101e9 0x8240c9808503e5) (w 0x9c01681f89637 0x97c53b85a3163b 0x69c2be4b1f84ca 0x15641c5887a9643)) (q (w 0x1540ed4b239642 0x6945768b2583f2 0x122c2884b278352 0x144e21c85129653) (w 0x146a0a0c05b0281 0xb5c4014b2b8942 0x2cb618283f685af 0xba2427c1b7109d))) (q (q (w 0x2cbe1bb8a970016 0x2cc617e82f90fed 0x2cce24081ad03f1 0xdca561c43b1585) (w 0x90259ac2e70016 0x5d422542418792 0x2ce613c825e966f 0x201e22888071389)) (q (w 0x2cee3bf83c90dd9 0x2cf63b483c90dd5 0x81c59fc275055d 0x2d0e060823c9683) (w 0x26fa5a2c3050fbd 0x11ba5a3c3b305f6 0x1540fa466b8cd6 0x97c05c823c80ab)))))) (q (q (q (q (q (w 0x2bc42d2423d84ca 0x2d2e28085a49693 0x112a02ac05503f1 0x69c0fc4b4d92e6) (w 0x65430e4b4f835a 0x2d4e28185a496a3 0x20aa5aac11f0e11 0x10c45a64b57884e)) (q (w 0x2d6e40a8a6296b3 0x117a47ec3d711f9 0xafc461445f857e 0x2af61c68abc9187) (w 0x2a923f6c43b0fd9 0x14044404aa589f2 0x285e0b88a169103 0x243a39ec2bb0e79))) (q (q (w 0x13ec4f6490f857a 0x186e2d3861a93db 0x296a476c5a911d9 0x13e457b4a5b8a06) (w 0x1a4e15e869295ef 0x257257ac5a315e9 0xad41af495d90aa 0x7260bd81c886bf)) (q (w 0x2542405c5ab1015 0x13e425349518b4e 0xb0e1618894894f 0x2a82232c4650929) (w 0x118c4da449582f2 0x26d627e85a4912b 0x29d2503c855140d 0x240454a7591ce)))) (q (q (q (w 0x17418c40898112 0x23fa045c4cb099a 0x13fc51048ff886e 0x2a2e0078a8a9443) (w 0xb0a550c4ff1561 0x9c54442c38592 0x2ac6108851a9513 0x1fdc22c85e305cd)) (q (w 0x2d76228846e8bc7 0x287a5afcb2503e9 0xb642384b61920e 0x8ae182822a96c7) (w 0x9925b2c2d90fad 0xd1436c4b67804e 0x2dae1a286e096d3 0x9ce2e4861104e5))) (q (q (w 0x17263eb848b0fd5 0x1334265805d03a9 0x18460d1823c83ab 0x2db63e9848b0fcd) (w 0x164a243cae7090d 0x14fc3d9446588ca 0xc1425b4ae78f5e 0x2dc621b8b5296df)) (q (w 0x3d25b9c4391369 0x64412f4b75816e 0x2de621b840896ef 0x2b825bdc4f90a31) (w 0x1a0c25b4b7d8462 0x2b840cc861c8d07 0x9c4063824696ff 0x2e06251851a848f))))) (q (q (q (q (w 0x13425c1c4311209 0x13de18a8ad309ee 0x1f845c2c3450dbd 0xd261a48626970f) (w 0x1b8a1c3c3870ab1 0x14fc3f04b89868a 0x105c3df4b8b8fca 0x14fc3b44b8d8e3e)) (q (w 0x2cf659e875a971f 0x15b25c8c451138d 0x2fc29d4b938916 0x3140638ac8817f) (w 0x14d25cac151029e 0xdac4d84b9786d6 0x47408d85b89733 0x13403081509737))) (q (q (w 0x2e7e32583a4973b 0x7da5d0c3151339 0xa6a108c4fd0422 0xb41304ba3816e) (w 0x24025d2c231031a 0xedc1de887f05f2 0x2e9e1e489f89203 0x3da014c02916cd)) (q (w 0x15625b3c3d907d6 0x140426945598462 0x204428088d69753 0x2eae078826091af) (w 0x2a3a5d6c19904c9 0x290c2c84a8f8b4e 0x19643558a4387ea 0x27ba5d7c8130ffe)))) (q (q (q (w 0x2ece2508bb1819a 0x2ed60cb80f304c9 0x8545dbc4990a35 0x2eee1038a5a9773) (w 0x160252ec13d14b9 0x1274050c57d0142 0x73c5dd4bbd8506 0x2efe0ba82ae9777)) (q (w 0x110c2c14bc18502 0x88c12a4583957a 0x204c41a833a9787 0x16402e8634978b) (w 0x2f1e08f871280b3 0x1c625e4c15f103e 0xa2c14681c3023e 0x2f2e5e485dd1076))) (q (q (w 0x1dc25e6c54f0af9 0x1df43bb87730456 0x2994249422b8ef2 0x2f1e0988bc694cb) (w 0x7d25e7c2a90899 0x1bca5e8c183036e 0x1d8a5e9c0e701ae 0x1c2a5eac7550386)) (q (w 0x3643b84bd78242 0x3643ad4bd98dda 0x22a25edcbd30dd6 0x35c0398bdd830e) (w 0x2f7e37686cf0eee 0x2f863b481870fa9 0x101a5f1c4fb0901 0xdac480c9431202)))))))) (q (q (q (q (q (q (q (w 0xbf43f64be58876 0x11dc5a34be785f6 0xb3c39e88630fda 0x250c473863517ce) (w 0x1cf61b5843b080e 0xcea5f4c5a91389 0x2fb616c8beb8102 0x181a5f7c0e704ad)) (q (w 0x88412c4bf1823e 0x12744504bf3814a 0x2fde04088a897eb 0x297a5fcc08102c1) (w 0x1e42db4bfb9296 0x2ad61aa8ab480f3 0x20843b181870f9d 0xb1c4fb4bfd83d2))) (q (q (w 0x14e25ffc2bf057a 0x2e41db4c018462 0x230c26281d89807 0x20e641c83f6980b) (w 0x262e3ad8bdb1315 0x4c4603c07302bd 0x302e18a84d29813 0x2be629f854b15f1)) (q (w 0x16ea606c48f0771 0x4cc4174c0f84da 0x122c0c3846e9823 0x30561b888da9827) (w 0x229a60bc09f08dd 0x237425948a78106 0x306e06085349833 0xa3a560cac1090d)))) (q (q (q (w 0x1e9409889a7934e 0x4b609685ae983b 0x30762d284371839 0x22ca60fc3eb0afd) (w 0x47c3884c2181a2 0x135c60c8be89847 0x30664558ae297d3 0x2812612ca3f1699)) (q (w 0x2b1a613c7a50262 0x24dc1b94c298a7a 0x60c12c49378a76 0xd341828a589857) (w 0x1eb429d87ab0b52 0x169427e88c30a02 0x24fc36a4a598262 0x6dc40f8a1b00da))) (q (q (w 0x4c42d08c1d101e 0x30761a286d4927f 0x22245214c2d8f5a 0x8345e04a4390e6) (w 0x1fcc50d8bdb0daa 0x168c49f4c2f8262 0x2f045ed493f94b2 0x83c0fa818304ae)) (q (w 0x6dc49f85a90f5a 0x177c41d85bd051e 0x4c43ad8c2f0bba 0x30be3d28a590b46) (w 0x2bc43d68c290f55 0x30a63c284fd0a02 0x20aa0b3c1671401 0x1c44500c42702de))))) (q (q (q (q (w 0x30a42d24c31823e 0x1eb2614c99b10e6 0x30a661485a9136a 0x30a2592cb2514b5) (w 0x1dc46178c29886e 0xa3c5e88256985f 0x17742ef883b0b7a 0x1104250858097a3)) (q (w 0x1ec43d6820f055e 0x296449f85a70b52 0x9a43b88c290f4a 0x5bc58b493f985e) (w 0x30a60ba84e094b3 0x170410787f317b6 0x16a430c87b10f5a 0x4c4613828d0b4e))) (q (q (w 0x81c0b34c278f4a 0x1d6c1118c2682cf 0x16a46188a04984f 0x309c111820f0f5a) (w 0x30be3b887af0eb6 0x1ec2619c18303e5 0x5742d38bdb1852 0xa3430c85c1140a)) (q (w 0x309c1118c2f1862 0x24fc3b887af0eb6 0x309e41e8162927f 0x30c43d24c29851e) (w 0x38c2d74c2f8262 0x30bc0aa815c9863 0x8643b8816717b6 0x16141524155927e)))) (q (q (q (w 0x14f4464415582aa 0x23264a5897482cf 0xb3a49fc5990a31 0x5a42244b819702) (w 0x3241af4c358866 0x53c091849f0646 0x48e2eb888902a2 0x1e92191c06d03ed)) (q (w 0x5cc2264c37886e 0x30ee21b84069873 0x28125a4c54f1691 0x2bdc5934c3d8446) (w 0x76a61fc1b109fa 0x2b8c02a893f11b2 0x26f42b848d989fa 0x23643d685ab0916))) (q (q (w 0x16f43d482570306 0x181c2ef8b530fea 0x1c445ed8771023e 0x2f04379826f0546) (w 0x1ec410381550f66 0x262c09148d98eb6 0x181c5ed85dd12d6 0x1bcc206875b0f4e)) (q (w 0x1d6c5e086f304de 0xbac38882070f62 0x24bc3d28785109a 0x1ecc2198771084a) (w 0x2fc2091c8d902aa 0x1bcc5ed826f17a2 0x1d6c15187111782 0x24be2d58a6891b3)))))) (q (q (q (q (q (w 0x1dc41038c2f11b1 0x168c3d881550f66 0x203c50d41238246 0x8dc4618c1a91b3) (w 0x1ebc2a78b490b4a 0x1d6c3b8878511be 0x24fe0aa87b30246 0x24fc30c85c117e1)) (q (w 0x2964388811f0eb6 0x48c1038bc10de6 0x20ec46f493f8ee2 0x17bc2ee87af12d7) (w 0x1bcc49f844117e2 0x1d6c5e08b170506 0x81c52c8711023e 0x1dc40aa87b30246))) (q (q (w 0xf9c2cd89308247 0x15d20aac785109a 0x24c63d487ad1126 0x221c1d384d50d1d) (w 0x11cc17884928d1f 0x2fcc50242f188de 0x24fe2d0860f0442 0x146445a832f059d)) (q (w 0x1a3e22c868e9317 0x1b52304c60904a5 0x4a40964a59842e 0x2042d388b0825b) (w 0x37c61848b1985e 0x1d0c45887b09693 0x22c63b881230f66 0x7ac0fe81871261)))) (q (q (q (w 0x266c2d4808103ce 0xa3c30b883b10a6 0x11ba5e8cc2f0eb6 0x12245f9c66708ae) (w 0x1ea41f586b70b6e 0x1a3c5ed80e304a2 0x170435588f902c6 0x1e0c40987ff1092)) (q (w 0x1eac28f875b0e56 0x19f422b82f08d1f 0x7f449885bb0cd2 0x147c39587a703d2) (w 0x61448f49318aba 0x58a60dc1b90382 0x19cc2e3880f1692 0x1cac3d387831262))) (q (q (w 0x88434785a91836 0x1cac3d387830436 0x7040db8c2f0eb6 0x1ada498c1c30372) (w 0x2f6c1f58c318942 0x18643d685c102c6 0x30bc502828d0b52 0x12245f988929883)) (q (w 0x38c1f586b70b6e 0x23e42e0816317b6 0x1a3c2fd85ff0b52 0x31041108c1b1262) (w 0x1d6c39587a70f06 0x7040db8c2f0a3e 0x1ecc4588bd10386 0x20409187430ee2))))) (q (q (q (q (w 0x25ca347c1230e86 0x281235bc4490846 0x30bc4a64893985e 0x1d6c04087af0446) (w 0x48c3b8868f0e86 0x7a44c882568d1f 0x24c6483844a9163 0x2dea4a6c4490862)) (q (w 0x2bdc3d6499189ce 0x2f4622c83fa96f7 0x116429b81670901 0xa8c611416789fe) (w 0x122c5bd4bf3851e 0x7a423881fd0912 0x2bda00cc0190042 0x743d681e903fa))) (q (q (w 0x11bc23984890916 0x95c607866908ae 0x7040dc891f0032 0x1e9c3c187ab17e6) (w 0x2fca00ec1870e56 0x644624af78386 0x9640e081b904da 0x1e9c3c1828b04a6)) (q (w 0x7200cc1870e56 0x2bdc3d580190446 0x20ec300860f11f2 0x266c2d08849127e) (w 0x306c5f94019830e 0x7639587a70f06 0x1e249fc49d15ad 0x30411b407980fa)))) (q (q (q (w 0x1cac3c1807895af 0x2dee30785a095ef 0x17e441d8c2f051d 0xa3c0ac825697e7) (w 0x266c2d0883b0c1e 0x80457b81809883 0x7940fe89910f5a 0x1cac3d38bf303d6)) (q (w 0x59a0f2c2210436 0x60c0c387a91012 0x5d45ed41678f5e 0x221c2cc85368403) (w 0x1ebc00c87a908b2 0x8544c840198eb6 0x7940db80188443 0x88c10c87ab02ce))) (q (q (w 0x31040f540198eb6 0x720b3c1c317e6 0x640b3899b1076 0x2040f540198eb6) (w 0x262a00ec1c317e6 0x20461441678712 0x70c00e8251185e 0x16ac3d682210f56)) (q (w 0x212a00cc75b0032 0x643d8401d82ea 0x8541098c2c8033 0x1bcc0ba8269055e) (w 0x20540b141e584de 0x1dc40f280188713 0x1a3c09187430eb6 0x10c17340198f62))))))) (q (q (q (q (q (q (w 0x12640da8485004a 0x2f6c27d82150502 0x9544cd85ab0f5a 0x60c0c385bd0f52) (w 0xa2c30486151076 0x16ac44946098eb6 0x70c3d582210f5a 0x1dc43ad81e50c12)) (q (w 0x1ec434781230e86 0xa1460f40198032 0x14d41b882368247 0x127430e88850e8e) (w 0xf9c1f08a0b09d6 0xa0c2f78bcd120e 0x6434787850a9e 0x18260bb8a1c83cb))) (q (q (w 0xfac0ba81550899 0x5545ed815c82ab 0x1d6c46f86190b82 0x117c2414155985e) (w 0x5543d746159602 0x1a3c3b8801903ca 0x55640b81e68033 0x97c02a8b1d14ed)) (q (w 0x2fa20f2c19f151a 0x206c146468f88a2 0x206e1058c3e9013 0x14aa425c055163d) (w 0x6b45e6489388a2 0x2a3603986d49317 0x12da57bcc230ee1 0xbc2580c99b11c6)))) (q (q (q (w 0x4c44be4b1d8cfa 0x2fa6040881e963f 0x8f2470c30511c1 0x241c2234bf38322) (w 0x30be0b984489847 0x2a460e18a911041 0x1c8a517ca2f0459 0x6744254c3f80ea)) (q (w 0x3084132419d801a 0x310e04087229883 0xe92622c0731151 0x7a623c2b1056a) (w 0x2ac5174c4983f2 0x29cc2d040ab82fa 0x39c43285e4945f 0x189c302822c94e7))) (q (q (w 0x234616c88d09897 0x22ca626c4a50b01 0x14bc2404c4f80e6 0xd5455b85dc98a3) (w 0x12742424c5394c6 0x315e55e857e98ab 0x7e262cc0d917f1 0xee262dc2090322)) (q (w 0x1c8c3b24c5d9736 0x318603986dc98bf 0x318e3f184e70fb9 0x1a72632c3bf1229) (w 0x2b3a34ec05d0982 0x14c0a14c6781a2 0x1c6c09087ba80a7 0x29b653682648287))))) (q (q (q (q (w 0x31a60d38c6704c9 0x2602635c80f14c5 0x3445364c6d823e 0x25ea536c8b30b42) (w 0x8645024c6f9012 0x31ce0408a6c98e3 0x8f263ac07314d9 0x39c3ae4c778332)) (q (w 0x4ac3104c798f4a 0xafc15c847e98f7 0x304609b8c1098fb 0x6d424e84a10fa1) (w 0x1d5263fc183030e 0x1940ab4c818262 0x320e2aa857e82af 0x22f2467c8cf0fb9))) (q (q (w 0x5e40f548bd8ffe 0xacc5154c8582f6 0x182c12c4c878562 0x187c31d834a8c17) (w 0x18ee2e0881e8697 0x43a644c80f17d1 0x60c243403d807a 0x2b062d18ac0890f)) (q (w 0xfd2256c5a30959 0x11c21bcc3f706f2 0x1a460c382d90d22 0x1a425b1c18716c5) (w 0x4c32f469183fa 0xb6438b4c8b8022 0x1cb43c38802991b 0x1e544014c8f8f6a)))) (q (q (q (w 0x14da401c7330f8e 0x2aea648c53515ae 0x2aee15f80110576 0x15f2306cb9f0c19) (w 0x70c4ee4c938a5e 0x70c34189f493bb 0x4bc18583f88d07 0x32560c38b5c8617)) (q (w 0x57a64bc40d12e9 0x31ac32d4c99823e 0x326e0408a6298d7 0x30263bc8c090db5) (w 0x120264ec0811791 0xa0415781ad0346 0x47c45b4c9f8b46 0x1dec0e187d89943))) (q (q (w 0x204536801e9947 0x70c3094ca5803e 0x2aa6554877a8c27 0x58a653cb890fc9) (w 0x20408f81e9102e 0x1b3c08f86c8902f 0x32ae46682031953 0x1b52604cc090f71)) (q (w 0xb643e84cad989e 0x1efc098877e995f 0x32ce0fe8c729963 0x58265acc590e05) (w 0x203c0ae4cb780e6 0x36465b4cb98cb6 0x251c03986c6996f 0x301c36a4cbb82be)))))) (q (q (q (q (q (w 0x6b40c68bb0997b 0x1eca65fc2750346 0x326c3904cb5996a 0x20ce13a88329937) (w 0x1ecc3d88ae70b21 0x57c4a58b2c9983 0x260442e8a449987 0x13145274a459092)) (q (w 0x246c05b89891292 0x169413080f7001e 0xc4a262c231174a 0x1f043718a4f80e6) (w 0xef40188a7e998b 0x11d4649403184ca 0x331e26184029927 0x11e42ad838b0fd9))) (q (q (w 0x33261b58ae10a72 0x156c166838d12b9 0x11f623e83bc871b 0x332e3c081310f81) (w 0x333636b81310d9d 0x18725bfcb7f1391 0x24a413c8b7d08f6 0x18c223dc23104c2)) (q (w 0x2ec25bec0f101e6 0x25443f04ccf84f2 0x70c3ef4cd18fca 0x246c1334cd38f02) (w 0x334666887e299ab 0x2c825d9c2751765 0xeb43234cd78a9e 0x2bdc65e402f805e)))) (q (q (q (w 0x336e090877299b3 0x18441574cdd8e16 0x1b7426b8b288c23 0x2b3266fc6e30db6) (w 0x2b363f087d91716 0x2b1a581c4d71605 0x1f5c3e987cf0a7e 0x2bc1af4ce18fa2)) (q (w 0x25ec3f9871299c7 0x12060d6848099cb 0x209c0f34ce78332 0x1eea674c203104f) (w 0x14fc4054ceb91da 0x1c4c470871899db 0x33c603b86de99df 0x19c25ccc43b1731))) (q (q (w 0x168c0ce467189fe 0x178e27f85e2833b 0x2ca20f2c50303c9 0x168c4254b298b56) (w 0x2ece4b48bb29097 0x306a57cc17f15f1 0x5946124c1b82fa 0x247e0be891e82cb)) (q (w 0x2be24f9c55313e5 0x2b343e84af988ce 0xb3447d4acd8fc6 0x23ee18d8375070a) (w 0xae544802b13bd 0x2cfa25cc4b90c39 0x2d0c01849df8426 0x2d0e1548a8984c2))))) (q (q (q (q (w 0x344302807902c1 0x86411f82610452 0x9244b2852706b2 0x212445c85a1101e) (w 0x2a1c381407984d2 0xd66582853f00e6 0x309637e8cb70db9 0x1b94543c073150d)) (q (w 0x2a1c37d4cf38d92 0x2b1c65a4cf58db6 0x203c1ac8c2519ea 0x32d63ff85a10d56) (w 0x33de36c8a870df1 0x203c612880b130e 0x27f2612c5a106b2 0x309465a4cf98102))) (q (q (w 0x1b7c54386fe984b 0x252612cc25196b 0x35406982711592 0x32b44a885cd01fe) (w 0x1eb403982030ffe 0x1e0c38887af0daa 0x1bcc3d9872b0f4e 0x2a1c3d845cd984a)) (q (w 0x1734543c6e10e02 0x86414d8b3a8b9b 0x14a40db8119023e 0x22e41cc81e71976) (w 0x21244598853101e 0x1cc10189c50b42 0x1c0c37e86c70a7e 0xe661e486e50dfe)))) (q (q (q (w 0x3541a38c5d1979 0xf342d08cad101e 0x1c4436a87ad0796 0x1bcc39587a70f06) (w 0xe6654385cd0732 0x149c15a817d00f1 0x1e642488b912ca 0xe8c0fe815903d1)) (q (w 0x11fc0c182d10a36 0x114467b84fb17c6 0x2714429845f19ea 0x203c65d884910ba) (w 0x47c03c86290b42 0x15ac2448cf31976 0xd64350880f1002 0x32d41cc87ff0b42))) (q (q (w 0xee420d8a8e80f3 0xf0440985c109ea 0x1b9c37b86ef078a 0x1c0c1e486c700e6) (w 0x1e41e486e50dfe 0x7fc08e88c480f3 0x17045648095197a 0x35406980ff0b9e)) (q (w 0x2544459881304e2 0x1cc3c187a70e56 0x106c66040958daa 0xf3465e8b9b0772) (w 0x3542e086ab0796 0x22cc40987ff012a 0x1c443d786d500e6 0x1ecc39587a70f06))))))))) (q (q (q (q (q (q (q (q (w 0x5d454380790de6 0x131203cc16f02ee 0x19b4522409584ea 0xd3436b86cf1802) (w 0x17040b083a100e6 0x98207fc8130c96 0x3445ec82310552 0x1b841e486c686b3)) (q (w 0xd640b080ff00e6 0x170465d8121023e 0x5dc0ba881319e6 0x336207fc07902de) (w 0x78440985c1012a 0x5dc0b7807901fe 0x1b3a03cc29f02ea 0x33cc08f8bd9189e))) (q (q (w 0x204c2e08cd91976 0x5dc0ba8079012b 0x8cc0a0407982de 0x3fe29d84070806) (w 0x1b1c1acc3450df9 0xf164a5849e8733 0x2ec21e6c0d912f5 0x106e03c827918d2)) (q (w 0x106a23fcb2304c9 0x22740b78095053e 0x131220dc17700f2 0x5bc04a44c584f2) (w 0x227420d84c502ee 0x14d203cc1e100f2 0x80c36d4095857a 0xa3c20dc1c31946)))) (q (q (q (w 0x1dc2262c5dd1076 0x49c39044f59676 0x268c4a885c88a53 0x173e0398a628b9b) (w 0x231637187c10e42 0x1b7c3de85cf0e39 0x2a1e13a8610948b 0x333a35bc6b7166d)) (q (w 0xb643db4bb1835a 0x30061d189f917c7 0x309640985c11791 0x1e0a627c3450d8d) (w 0xa9c6394c5d988e 0x1e603c8b3f03fa 0x31a63d583c90df5 0x1f8a639c1e10a09))) (q (q (w 0x81c00f4cad96d6 0x7cc01480f6996b 0x97c13282930172 0x5bc152801f0322) (w 0x9d403c8cb51782 0x1694281801e9977 0x294e0908a529983 0x2db2003c0071385)) (q (w 0x1be22e6c9a30b9a 0x251a4e1c7a90792 0x251e3d686fd119a 0x1dfc38f80d918d9) (w 0x1b625b6c7b10e02 0x2b72636c8af14d2 0x271a66cc501039e 0x1bfc4bd84510736))))) (q (q (q (q (w 0x7a1cdc3c90dca 0x1d44fe4cf3936a 0x1ecc371870316ca 0x133267bc3c919eb) (w 0x1e400f44cd8a02 0x32ee65d8b3f040e 0x1c5a2e6c5cd19a1 0x1ea43bb86f9079a)) (q (w 0x1dfc1e6871e99a3 0xaba67dc7b10e02 0x2d0400f4cfd840e 0x2dfe1188b7e99ff) (w 0x67c5af4d018c52 0x341663a86e09a07 0x337a683cc750db1 0x34146838cdf98ea))) (q (q (w 0x341e0bb87ff0d1a 0xab60fe82ad003e 0x1a340fe89df19bd 0x1ffc3558ce10ffe) (w 0x337c4ef8d0499bf 0x1732156c1fd055a 0xa9c156462b8c56 0x14fc2d88510855b)) (q (w 0x1d3c3a5848b09ae 0x1d343a887530e92 0x1b6a156c1fd055a 0x80c3718b05158e) (w 0x1cc61082608b63 0x16c456686dd0432 0x1ffc3558d0702ee 0x1b822d8c99b0d2e)))) (q (q (q (w 0x16c43f181770406 0x2b1c3e745b19a0e 0x15b22b0c48b0ac2 0x1a342b085111606) (w 0x2e243ff86ab0d42 0x25944f088b28a23 0x1f4436e845100e6 0x15863f08b8b0fb2)) (q (w 0x80c36c8b051725 0x1a841df85610a22 0x9a40bb87ff0b9a 0x1f8c0bb8b6a8a23) (w 0x2cfc65d85b10a22 0x52156c01f055a 0x23c41bb84f7032e 0xc408c8293045e))) (q (q (w 0x57c132826110fe 0x204c45985c101a2 0x32ec156808108ba 0x2b82156c01f04ea) (w 0xe2227bc2310c3a 0x290c33545118102 0x1d4c3a484170916 0x1c1c3a2874d0ea2)) (q (w 0x113c08c813f0a22 0x3445708993026e 0x2eac13080150306 0x13dc13a8ba5031a) (w 0x32ec156823117fe 0x13de1a286da855b 0xa4c06884bd03e5 0x81c0c8825f04ca)))))) (q (q (q (q (q (w 0x3292156c275055a 0x5bc22544bd83fa 0x16c60b782a48ac3 0x203c4bd811f1011) (w 0x280a2e6c5a10b86 0x2334637466b8386 0x16842e1880f0e36 0x864541468d8ef6)) (q (w 0x152420c858c8e0f 0xd1e1a383488b1b 0x1d437143498302 0x7c5548c748e8b) (w 0xab415247498d9e 0x233450d86dc8e97 0x5dc337475382ee 0x29b4655815e9013))) (q (q (w 0x5dc5c449938102 0x280e5a5801e93c3 0xdac47f8905137d 0xab40b7861094db) (w 0x9a40b7862a855b 0x1122156c74b055a 0x5bc22586119706 0xab465d8bff0e96)) (q (w 0xabc1098b6a855b 0x1f8c3a5827502de 0x3445d642ad855a 0xaa400f82ad159e) (w 0x9d467381e48c57 0x18ac0cf85031146 0x67e156898708be 0x31da0f2c11f14d1)))) (q (q (q (w 0x261c5bf462b84ea 0x203c4c9801e8e97 0x100a451c1770b42 0x105c521499386d6) (w 0x2f2c45b82190f72 0x2f242ee883b023e 0x1c6426b8cee9487 0x2f242ee88e31486)) (q (w 0x67c3a588a29487 0x170460348a3855a 0x22dc0bb86190dba 0x2b1e3bd87d9119a) (w 0x80c581c073104d 0x334c08f81770dc6 0x2c163f287810e42 0x96c29a84790779))) (q (q (w 0x290c1b58cc9071a 0x19bc4c385a50102 0x1d2c00f88a302ee 0x2b1c65d82ad033e) (w 0x67c3a5801f130e 0x261c00f8b05055a 0x2d4c156819f0e96 0x12f4157419f855a)) (q (w 0x2f220cfc275033e 0xe365548cab098a 0x67e1568b53033d 0x5bc0cf44bd853a) (w 0x12f431582ac898b 0xec447a89f6897b 0xeca1d6c483075a 0xeb423c85330c22))))) (q (q (q (q (w 0x6b413285a517fe 0xeb615781991392 0xeb21d8c687059d 0x12f465d82ad04ea) (w 0x277a0cfc19f098a 0x18fc01842ad82ee 0x20445980d104c2 0xc629f899b0d2e)) (q (w 0x354463854b048d 0x1f2437f871d0fb6 0x60c0f580310f32 0x29413082650432) (w 0x204459815f01a2 0x180440985c102ea 0x32ec314801f0b42 0x8a2018c2a9033e))) (q (q (w 0xd3429589650a86 0x4742db88f70c0a 0x34405280d50232 0x114403988b302be) (w 0x1fa438186e3118a 0x1e843ef87d70e42 0x170434b80310e72 0x5d400f88131336)) (q (w 0x32ec31482890492 0x20cc0bb816f033e 0x32843ed4031833e 0x16c2123c71d0efa) (w 0xc60cf88330062 0x14ac4b285470451 0x23dc3ee834d08a2 0x1efc2db86290c0a)))) (q (q (q (w 0x35408c811f023a 0x57c53180d101a6 0x1cc2e086971166 0x1c0437088131336) (w 0x5bc0ba81770e3e 0x1cdc0cf8cbb0492 0x1f9c41987eb0f3a 0x67c01887d50ea2)) (q (w 0x59a018c19f0d82 0x8a62258449042e 0x1dcc38585cf0d9d 0x204c2e08c9d075b) (w 0x218c4fb44bd82ee 0x12f41b580ff098b 0x7c65d86290c3a 0x5bc018819f1a02))) (q (q (w 0x12f610c8ae08063 0xc60cf80311065 0x4c42ee883b116d 0x67c36080308a87) (w 0x2fca018c19f136a 0xa7c018419f84ea 0x173e21584448a8f 0x19ac0e18cab134d)) (q (w 0x1e46338b428c0b 0x2a1c308c547003e 0x109407f463f8a8e 0x19ae10c89dc81ff) (w 0x1f4207fc36b01fd 0x3094579468796d2 0x1814604474b8102 0x1d2440985a10b82))))))) (q (q (q (q (q (q (w 0x18740bb80ff003e 0x3fa302c01f00f2 0x1d261b58425198e 0x2bcc3a480811849) (w 0xaa430281770b4a 0x151c00f80790546 0xaba302c0310c7e 0x181600f86051966)) (q (w 0x181231fc4330891 0x151c5f9860584ea 0x33ec34a8cd08e93 0x2bdc5344751928e) (w 0x31a41cd88a38daa 0x33ec668875109ea 0x9dc0b78177128e 0x170447c874904d2))) (q (q (w 0x2d2c2a388131092 0x294c5d3439b8c0a 0xb6429e86be8e93 0x192c5b68cd11016) (w 0x1afe45188130b82 0x1eb4466818b0df9 0x5d40b7861d0d7e 0x18141cd8b4b02ee)) (q (w 0x794372439b8a8e 0x13d45b683c90d8e 0x5d40bb839b1146 0x18145a0854702de) (w 0x14ac48484728737 0xedc1dd834d05a2 0x151c0cf86048d7f 0x8645e38a048ea3)))) (q (q (q (w 0x19bc405853d0a6e 0x1d4407f8b6916d6 0xe6c5a5861d0a8e 0x5dc0b780310c0a) (w 0x20262a388088ea3 0xddc45280c11039 0xedc1dd88f105a2 0x23e44758ce501a2)) (q (w 0x202440988490b82 0xe6c3a883bf02de 0x34435f43778062 0x21244c0869711f2) (w 0x1c7c228811f1336 0xddc3f387dd0efe 0xe6c5a5854718da 0xefc0bb816f0c0a))) (q (q (w 0xaa413243778ea2 0xeec16888a50306 0x170447c8ce501a2 0xefc33788131092) (w 0xddc07f8b6916d6 0x151c0b781770ea2 0x18141cd8b4b0c3a 0xdde3028b410062)) (q (w 0x2d041cdc16f0ea5 0x18141bb88130b82 0x2f241d643778a8e 0x2040b788130b82) (w 0x5bc30880ff02ee 0xc403c86290c3a 0x20cc2a3801f06ee 0xdde1bb89b506ee))))) (q (q (q (q (w 0x79a2a1c54317d1 0x1704300815f1956 0x2040e188130b42 0x79436d4605803e) (w 0x261c57986050e32 0x151c0bb816f06ee 0x16c5be83bc83cb 0x3fc203840308f2)) (q (w 0x18aa07fc36b084a 0x151e0188377053e 0x209a302c9df15e5 0x2040e1838d178e) (w 0x169430280ff161e 0x79414f801f00f2 0xc42a38377130e 0xc40f2863f13be))) (q (q (w 0xddc360837716a6 0x3fe06c86fc80f3 0x79611889191251 0x74628081d11815) (w 0x224a1bbc2330a41 0xb643e9438d86aa 0x29fa290c9f90746 0x246c29d45479236)) (q (w 0x2f405f42338466 0x18162288b6e817f 0x18fa308c31f0209 0x2c015463f82de) (w 0xb242758a0a8057 0x27bc0d38b388d7f 0x1d4e0788a808ea3 0xeca404c3110805)))) (q (q (q (w 0x1ab240ec2bd0572 0x1022449c2cd065a 0x236a451c311027e 0x20244ae48a586da) (w 0x22ee45d88de9013 0x2072085c10b1631 0xdac47f48f187b2 0x23d61e88653120a)) (q (w 0x23de3f6881d1531 0x24263b188b70ea9 0xf6451483651249 0x24662a78a4a86cb) (w 0x29e248dc797059d 0x24a615f82bd0026 0x1f924a3c4e70115 0x1f024d3c5ab0b4e))) (q (q (w 0x1f02505c7df165a 0x33ac3dc45298a52 0x169c2d487e29453 0x22cc03a86d69487) (w 0x4c41fa4a538c86 0x1fcc4a5c94b1503 0x2a6606b898e950f 0x2b1e18281311071)) (q (w 0x1c22582c1271071 0x2c3e38f86e51352 0x1d7259fc3051609 0x2cfc3df86f51352) (w 0x2cfc38f49a9961e 0x26a64d485a70f7e 0x2d0652183910f75 0x190a5a1c5a90721)))))) (q (q (q (q (q (w 0x31c45d74b6d81ae 0xcbc431843496fb 0x2b1a5bfcaa108b2 0x20f45e44ac78386) (w 0x2e4e5e38081116e 0x2c1438f85a71335 0xc1459681c31112 0x169c5be4b058262)) (q (w 0x2c160988b050fba 0xd341fa8c890cb5 0x4c4582839d137e 0x26d400f840d162a) (w 0x2e4c3dc4b058872 0x10e44da801f160a 0x26d4563801e960b 0x103458287df0f82))) (q (q (w 0x2b1e21c86290872 0x2b1c582c4390ac1 0x2eae10a8b16958f 0x27d2437c18710dd) (w 0x203c444881f066a 0xcd620685a11336 0x2a024fac4fb1a05 0x2fa24b8c34d12e2)) (q (w 0x26fa4a5c34d1296 0xcbc4ff497192e2 0x1c6c5a18718975b 0x2df60938b7c97d3) (w 0x10345be856117d1 0x2fce21c8ac71486 0x2fcc3dc840d1681 0x2dfc4b84bf3958e)))) (q (q (q (w 0x2b1c521840d162a 0x8da4b8c43917e6 0x15844b84bf386de 0x2cdc37a49718872) (w 0x158421c871317e2 0x203c21c80790eba 0x25c45638a430b42 0x1c6c6518b3e92e3)) (q (w 0x14d2605c2890fb2 0x14da23bc57b08ee 0x196c22785c30cd6 0x4c41828b2d0d06) (w 0x1a0e06b87088cd7 0x319e14187f1162d 0x7c5828b7f1815 0x16a421c840d16a6))) (q (q (w 0xf12605cac7066a 0x1c6c492839b069a 0xa242068b150896 0x302c2b08439158e) (w 0x25c419a85a90872 0x1ac45e388d8866b 0x112c0bb85910dae 0x14f42b08439081a)) (q (w 0x1eec2d484391382 0xcd64b88ac7066a 0x23121cdc16d0895 0x196c407844b02ee) (w 0x10345bf85291416 0xcd45828b53003e 0x203c50d86e2878b 0x127c225865b02ee))))) (q (q (q (q (w 0x1c8429489bf069a 0x127e3e0840d162a 0x127a358c9a70fd5 0x10e41e283350ac2) (w 0x290c5be8be8866b 0x12244bb43c58d82 0x1e45a089a909f6 0x1efc3dc85a70386)) (q (w 0xefc2068b7f078a 0x2d4c00f83db07b2 0x137c67743c5866a 0x27fc44a801f0e32) (w 0x1c6c2a58549136a 0x1a84137848b0ade 0x1b943848b0f11c6 0x1c7c38b87050e1a))) (q (q (w 0x1e45be899b0ffe 0x1c7c59f87dc893f 0x169c4da89ff119e 0x127e144849f1486) (w 0x323c4ff84df0f71 0x152c2a4848d0f76 0x164c2c885710d2a 0x1d7443986a104de)) (q (w 0x169c03c899b0ffe 0x127c3df86f50f6e 0x24141e2831f065e 0x10341ec83db1706) (w 0x2c5a1e2c335077e 0xa0467e449f840e 0x15be182896689bf 0xf1619a843d0789)))) (q (q (q (w 0x26d400f8cd3051d 0x266a462c5290512 0x22242e188c5134e 0x14a43f58a0b0cb6) (w 0x1a54137876a8a53 0x1f5c4d387e500f2 0x1c0c2948b7f175a 0xf6c5c189050fd6)) (q (w 0xefc206843907b2 0x27da19ac3c5066a 0xf163ef861d11d2 0xedc53c80b90a75) (w 0x231642d815c8a53 0x44606580eb0221 0x23663dd866b0fb1 0x49c18281c31071))) (q (q (w 0x30240e182909073 0xfd432d880f0b86 0xa42474c2890262 0x70c5e38bc9107a) (w 0x5dc04088e90f72 0x14d410c834d0896 0x7c360861d0a6e 0x8da148c40d136a)) (q (w 0x23a61db853901d6 0x25e24b3c84d0669 0x16ac3ec49718386 0x16ac3dd49778fba) (w 0x2fcc29a49a78f7e 0x2d4c2d2861d15e2 0x23a405c80f49353 0x23a61db89b10a72)))))))) (q (q (q (q (q (q (q (w 0x1efa288cbc70a21 0x14442d589770cd6 0x187417083bb01a2 0x23a41b782370a6e) (w 0xa244d4801f11b2 0xec61d8861c8a23 0x19ae16582c90a6a 0x2bc42278971003d)) (q (w 0x86414648d98a6e 0x2a0432d85c311b2 0x19ac1a689a70262 0x144403c85a512ee) (w 0x10cc206829112ce 0x288c1fa4291866a 0x35c2fe45118262 0xa4633682908cd7))) (q (q (w 0x1d2a1d8c3b10a51 0x1d2e144844b02ee 0x13fc22c82e11309 0x1f542d587d091b3) (w 0x61c286876491d3 0x177c47c847308da 0x344168844f02c6 0xa241db83b30a52)) (q (w 0x14341a685108a1b 0x1d2c4d3813111d2 0x103442688d90102 0xa443148b4b003e) (w 0x143619a8433066a 0x14462b385650209 0x144423881891729 0x1ccc38d86fd0dba)))) (q (q (q (w 0x2daa294c7e30f8e 0x23e429485678b56 0xc0418385d70baa 0x26bc64385dd0bbe) (w 0xb44098808102c6 0xedc1d980d101de 0x23a421989e31296 0x1e44c38629134e)) (q (w 0xa445a5801f0a1a 0x3be21c8335081a 0x3bc0b1c54f1229 0xf5c42640ef866a) (w 0x3be19a80ef0523 0x2c5a19ac93f0c39 0x166c21a450d8426 0x23c2163c2c5058e))) (q (q (w 0x10cc294cbff0872 0xafc15e8535058e 0x1a0c37240ef81de 0x1f7c4648c9a858f) (w 0x255438c46838e42 0x2eb448285f48e97 0xf6c22545f58872 0x252e1c289ea91b3)) (q (w 0x297c3a549678872 0x297a3a5c99b1112 0x169c38f897198d6 0xd3434180810e96) (w 0x2c1c13d896713ee 0x2c5420689b50d82 0x13124d4c4390b4a 0xe141e883b308f2))))) (q (q (q (q (w 0x290c35844c58872 0x1c844ba87de8d63 0x11e435e8ace935f 0x26bc3a5834d13ee) (w 0x1314358899b1112 0x2c542068b5304f6 0xf12262c4390b4a 0x259c4fb834d0e96)) (q (w 0x26a435884c50c3a 0x28a21e2cb15081a 0x13ec262c7ff0d56 0x1f043df85a7081a) (w 0x2f0456886f48d7b 0x9ec040887103fa 0x169c018875d136a 0x1af43db87c10f7e))) (q (q (w 0x2c5421c85a5078a 0x1f043df85a7098a 0x26fa1e2c40d078a 0x181c1a686ed07b6) (w 0x1684444880f07ea 0x1c2c3aa81211336 0x131621c86b10062 0x90c05385491895)) (q (w 0x45c4008257091a 0x1d9413781871346 0x1f1c3ca86fd0fa2 0x168430783bf0fc6) (w 0x1cbc2478464822f 0x1a544d188010f1a 0x1be2232c7ff0d56 0x157a247c26f1826)))) (q (q (q (w 0x23e4227848f0426 0xa4c29b448f9092 0xabc336848f09a2 0x45c206846504d2) (w 0x45e1df88810a3e 0x2044598a63058d 0x1ac42d0880f02ea 0x123e090860688cb)) (q (w 0x1526380871f0ed2 0x1c84381848f0ed5 0x112c1ed8549022e 0x3bc2d0880f08ca) (w 0x220458a827b063e 0xc421a832b065e 0x103426284390d62 0x2c542fa896701de))) (q (q (w 0x15c208bc3c516fe 0x1bd413780d70ff2 0x5dc22583bf07b6 0x122c13d8081124e) (w 0x1edc3dd875d1102 0xcac08b87730f7e 0x1ac421a8031065e 0xf145bf85f512ce)) (q (w 0xc621c8b1501de 0x27ba08bccb907e9 0x297c38c43c58942 0x582232c3f3060a) (w 0x196c4078a63058e 0x1472232c68308ca 0x35c45481fd0942 0x1edc3ae86f5030e)))))) (q (q (q (q (q (w 0x9ec04083c508ca 0x24941a689b502ea 0x10d4225839d065e 0x10e458a840d06ca) (w 0x29221b2c03107b2 0x1a021cec7d90286 0xe7427b83c58102 0x249c3418b130102)) (q (w 0x5dc21c8b5304f6 0x131603a839c88cb 0x1d2c2d4871b0dba 0x16a407444f7994e) (w 0x1ee43dd80e989ae 0x14f41a684f70f82 0x5dc2328915124a 0x2c5420683650896))) (q (q (w 0xd9601883d90872 0xd92232c08110dd 0x1b3227bc4390c52 0x19aa2b8c6d9030e) (w 0x17d637e876518fe 0x33a2341c5a91419 0x1f0439086e30242 0x16040d985f50d06)) (q (w 0x1d4404082830556 0x6dc13d817702ea 0x14b426584d10a02 0x13dc48a853d0a62) (w 0x243c21a844b065e 0xd945bf892512ce 0x2c5421c803107b2 0x300c58c4031881a)))) (q (q (q (w 0x10d627d8bb686cb 0x315227bc43916a5 0x2fe2296c503032a 0x1d9437e85f581ae) (w 0x5bc5c1844a8d07 0x73400a46bd8872 0x1d4628088788e97 0x1d92018c6bd0061)) (q (w 0x1d9235ec7d1030e 0x2b7a232c7d108ca 0x7a3fcc439136a 0x278c36787f9075a) (w 0xc141f9865b101e 0x10341d88779069a 0x10ac21784390ee6 0x1b3a1d6c2910866))) (q (q (w 0x10e431443b180ea 0x1b3c3148ade8ff3 0xa441d689e301de 0xeb607780310872) (w 0x14ea440c85b17f1 0xa7c1d6436586ca 0x6a44c543ad8062 0x1c2c1e2801e921f)) (q (w 0x16ac3bd8433136a 0x10e43bf840d00f2 0x1e42d5877a878b 0x1de421c877f0c52) (w 0xeb40188773078a 0x3be018829f01de 0x3bc2a78291143d 0x14d2018c031075a))))) (q (q (q (q (w 0xafc15e85290b36 0x252c59740318062 0x1ad2077c031137e 0x24ca1d6c7411706) (w 0xcec19f806f00e2 0x2182037c2d9060a 0x244c077407181b2 0xf160fb801e81df)) (q (w 0x334294c4a11141 0x3364b484a10506 0xb3c04ac2bf0129 0x22864eb854f09da) (w 0x249614184a10af9 0x1d524a5c80f18b1 0x61c305496797be 0x24942b985149317))) (q (q (w 0xb6467c49a989f6 0x343c286f11916 0x8cc07b49af877e 0x1140da81a103ca) (w 0x1edc35d8a24808b 0xb643e78717146e 0x6860b085dd1112 0x1b9437a8a4d0df5)) (q (w 0x1aec5ed81a119f2 0xa9428e8045174a 0x20430e8531042a 0x11ec5ed41a199ea) (w 0x177c42e83a101a2 0x24dc204811902be 0x147419682a50d0a 0x8541a684fd0b46)))) (q (q (q (w 0x168c30e81a10a76 0x40a0d0c08109fa 0x10640628627006e 0x7fc2ca8181118e) (w 0x17f443985d504d6 0x17742ef888117ee 0x2f6c3ad8161030e 0x147400b8ba509aa)) (q (w 0x1c4410a82a5008a 0x1eac3d486f30daa 0x68439587830f4e 0x253c0b7808119ea) (w 0x9ec2d1861d0a7a 0x241c224831f09fa 0x168c27e827b135e 0xf641df89a90a2a))) (q (q (w 0x15cc1f388a107d6 0x145201bc9250aee 0x24942b9803709f2 0x22445f640378a52) (w 0x2f3c2bf404597f2 0x33401b83e10aa2 0x68642f83a4806f 0x8ce0d489630a39)) (q (w 0x1c2a13dc2d90749 0xcb63b987790d02 0xdc29484431755 0x33628f80cc806f) (w 0x11ee21b89130889 0x1c5a28ac2d9113d 0x14a637c877712b6 0x2b8a2bbc4410afd))))))) (q (q (q (q (q (w 0x315c2224595834e 0x5743f98bd68d03 0x83c27e8b2a8d77 0x2fea440c01f10bf) (w 0x25c244fc63306aa 0x1eec38d87ad06aa 0x1a5c32848a18b52 0xc4c22885dd077e)) (q (w 0x1f5c3ef835514c6 0x1f0439087030f66 0x69c5de845d15ba 0x1b445081f50506) (w 0x242c559465183ee 0x69c2c1885514ba 0x5bc1418651086e 0xa7c0fa803702ea))) (q (q (w 0x1d9444f87ac8b07 0x19462d487bb0e36 0xe0426d824305ad 0x149429583a5082a) (w 0x217422883f50966 0x1f5c44488e30d2e 0x291c5de85dd0bbe 0x1f943ef83550242)) (q (w 0x1f0439087030f66 0x194439c87a10f9a 0x73c14f86b317b6 0xdc0b78583036e) (w 0xa7c3f442d782ea 0xdc16b87e10b52 0xe0614f87b285af 0x5dc1a2829f0dc5)))) (q (q (q (w 0x23e441445838b52 0x177c19f83430786 0x114416c816113fa 0x1b743d687d100ea) (w 0x1e543e387d90dfa 0x140c2808b870b06 0xdc0bb855d05ae 0x102a16bc17517b6)) (q (w 0x14ec3dd899d128a 0x2b6c1a6806f05fe 0xd0c42e8831074a 0xb640b085df0bc2) (w 0x1b743d687d100ea 0x2f6c39987c70fb2 0x14d42a78b8880df 0x177c42e83a5069a))) (q (q (w 0x25bc3eb82d90b52 0x16a414f86e30f66 0x230c281850100de 0xdc0bb816f0b46) (w 0x1be16b817517b6 0x73c154887b03e9 0x1b7426287ba8b07 0x329c262c5a90e36)) (q (w 0x10dc22089190b06 0x5bc16b806f0b4a 0x1be155803702ee 0x25ba015c0270055) (w 0x109c1d642d7901e 0x160e3a0844c875b 0x32fa328c3d913a9 0x10e446c4829853e))))) (q (q (q (q (w 0x112a485c173113f 0x10ec3a9492582ce 0x5560aa81608ea7 0x3c07b493780e6) (w 0x2b431049718012 0x2c2a3499d86fa 0x26a65de87d28a8f 0x14724d7cc1b04ad)) (q (w 0x306c0f449bf8b3a 0x282e5ac844893d7 0x2e8a3f7c2030fdd 0x6840ad4a0d845e) (w 0x288e32c8b2c943f 0x88c512c11f14e5 0x1f4424e89ce9453 0xb24182869908a2))) (q (q (w 0x135427987d908be 0x1eb43f083550f2e 0x14944f283a489e7 0x2734242844f05a2) (w 0x1a662c081a50b46 0x1f7245dc8bb1569 0x168c48149cf88a2 0x292603a86dc93cb)) (q (w 0xd3422785350fc1 0x21741fc84b113f2 0x177c182888911c6 0x36452387d90bba) (w 0xfac48386fd09d6 0x10dc3dd8915077e 0x135421c87ad0f2e 0x13ce27584f294e7)))) (q (q (q (w 0x177c3e8885d04f5 0x1d9407385e50d32 0x246c48384a513de 0x153c3f0835509e6) (w 0x168c539853d0aaa 0x1eb43cb84370f76 0x9fc08a427b8872 0x1d9436e8173007e)) (q (w 0x18cc50d80d10dfa 0x30e201fc15d148e 0xfc37e86dd109a 0xfe3cb8a471436) (w 0xc1422784cb0fb1 0x1a5c1fc852505fe 0xfac37e427f9112 0x9fc2ee8a47007e))) (q (q (w 0x14f42a787e106aa 0x9fe1958318807f 0x18ca195c0e71151 0x281a265c1211366) (w 0x10bc40c44f3884a 0x11d623a861c8aab 0x1e1234cc22304b1 0xc4222491b903a)) (q (w 0x1e4c27c880c94e7 0x44009868a901b 0x4c44d9881e94f3 0x15162a28cc29367) (w 0x1dca540c3550749 0x563cce50d76 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(12,117660227911766),(14,139103120670873),(15,1425454),(17,127242025229758921382625287),(20,101167351849095),(21,8929224050653896237191),(23,14564253847),(24,133605495619799),(27,2040049),(28,19194404878),(30,6789122479188201341073),(31,344407132515143166584789104841147487068186),(32,954875284208885897),(34,463918595341410326),(39,126033247002113479417102347),(41,981870491076804751),(42,1071953480082833547),(44,1094495120404078731),(55,75263528319747411435331713),(56,396364600662245401),(60,136354341511296),(68,11678122127),(69,8781713157805590659276),(74,16376553667),(75,87970662170764),(79,2941056),(80,1135044011537268920),(85,282270278373146871828672757766),(88,127242468005662085500534803),(89,65289816507427531120648328),(95,133605830647955),(102,16712081523),(109,138554573168861),(116,563013732679901276),(119,69521425977624183921246402),(127,1080947480969535511),(130,3122240455364105195389349438561857214248787978),(133,4503229787095153388458319786729618),(136,65289927079803932852248712),(139,414381199000289302),(145,16712106137),(146,76171182144862937690120394),(150,14351864159359312551942),(160,914332989407846546),(161,1080983767806246939),(162,119859250954395),(163,107214867234971),(170,216198623455789070),(171,66498483964537087903039633),(177,139104933011672),(178,999905780441489553),(179,8892402621749917139120),(192,1819509228529090594),(197,70374582861849),(198,1094477526137757862),(199,1324114368627269638),(205,76171108353380844201148551),(206,8228076619823022727303),(207,133053390708911),(208,1292580927314640918),(228,163425616307353245215308726278),(229,10994736881380184383498),(232,1058470171944280203),(234,8781713157805590397102),(242,133603213631638),(256,117659959304215),(264,1085463728873414798),(272,16980517099),(276,8892402622298129170577),(277,4908922549543368172693783256186894),(278,11289920815357093109778),(281,9298244509318241820857),(286,1089973376754573478),(288,38690090862199362336251929),(291,94909606117824643493412911),(294,76171182144862937689981130),(305,626470808413884785196380381378),(307,1089973376687194258),(313,30225248662413102389936152),(317,626472924366178060860416827418),(319,121510666264714),(328,1139532216323989698),(342,1499281),(352,14794739153262386675778),(353,9335142504913780293833),(355,819740904289173527),(363,29058318353),(367,12027736550504451858438),(371,117661167575174),(372,126457260597382),(376,108816532174566936611143718),(389,1558304301049856011),(390,12175328519691929477130),(393,4243161012903637884942),(395,128657491853515),(396,119860459298954),(397,8634076146023963771018),(398,128657491845258),(401,1071953480082866191),(405,3209981193196400853006),(406,70730204065627242857185294),(410,136905574138083),(411,1540279456910983183),(419,14942371661443848749073),(420,279804675123336578405436243985),(421,33853612676368513775452176),(428,131951596077073),(430,12470404365078758055954),(431,282280555275775397087943393298),(432,12470512453668838203410),(434,601707171592830304607492554904),(441,981902380739747986),(442,1089988771796639890),(443,1094498968963309715),(444,7017998479299053705291418459914246),(448,117660294545494),(451,138554908754131),(452,70370489188366),(454,111829881547431942942285874),(456,576529479364337756),(460,131951597060120),(461,122060287484049),(462,4868357726706999575875812679983118),(467,9187577560622870315190),(469,172627285393437),(470,73148535482367746623684765),(471,14765711520),(472,102264245534735),(474,999917878962053270),(476,15052993570294320398402),(482,1071953479747092526),(486,1288077326143430681),(489,1121515618656944322),(490,96767761850510),(494,119311374540951),(498,13208386729564038815814),(504,7302553858654636807934968194465862),(509,9335174031210683580598),(512,1071985919098724522),(525,594281947880267333963476230187),(538,16175128752),(553,194620672491619),(554,194621209362531),(555,194621209395299),(557,108211921663782136115421254),(558,16242229475),(559,16242262243),(562,72544035498877165318299690),(570,131407344902371),(571,75264635376620353927921863),(573,120411020394690),(574,69823841904471627846181014),(575,9298280542510085759126),(576,1071983720075239590),(579,8781690634858845487143),(583,1288079524898250777),(584,1621357445551800392),(585,1621361844068098120),(586,2089335797133173826439968242941962),(591,16711540896),(595,132506923630797),(598,8670987650769452613770),(604,131407546204387),(606,1135043461848514611),(607,576509136654090295),(610,72544183234974736890994813),(612,8670992143371883397274),(613,3357699279667662872605),(614,1062978719843737770),(620,71939646596776410427867330),(623,11745362073),(624,136901010129049),(625,131953609588753),(626,13429788193594314162220),(631,4722884453457749278807),(633,626470808524565250188259262668),(634,9150548933144977547322),(635,15503909039),(646,16711418001),(648,25577717216070220029365154163137664180975942377482),(649,118210788794518),(650,463919145969434638),(656,103372086837060417840930838),(660,69520097519281709098131498),(662,136904701427887),(673,58829979476015),(674,8191327205076532150286),(675,8486502191233452130451),(676,86447346507247450219020379),(678,76171514204273961841959128),(682,1139547061408899277),(683,9335169527061367455956),(684,9298262511619103187123),(687,100065222729782),(688,14899937437),(691,136349106577521),(695,13356005721448725102683),(696,8486322008206566809616),(698,132506722295984),(699,1121530462600626337),(705,972887483695235229),(707,1058448728716075162),(710,114852675792889122365546525),(714,1085495615113519274),(720,3539072),(726,1837539574789636208),(727,14351864145614343323654),(728,16912957601),(729,14499438098204019736582),(730,128451098641342737766514699),(731,14942159955973048975366),(732,15089733908562725388294),(733,1842027226665943074),(734,3449143),(735,3481969),(736,3514655),(737,3547451),(738,70372435378201),(739,1747451634491162658),(740,9298276032309361516649),(741,1805998429646979106),(742,828762945340530717),(743,139103120851157),(744,14499591248083033849922),(746,3449113),(747,3416349),(748,1540279456911474713),(749,3383583),(753,8966176093294126874824),(754,157236001693722),(755,1801510777770672240),(756,1819525176280154224),(757,3187043),(758,3187015),(759,1139547611231617208),(761,9298280542513911234761),(762,157233854144537),(766,211692274780913678),(768,3547439),(770,13355960682153648021546),(771,157233853972505),(772,1139547609822150801),(773,16624574905800796888285198),(774,1400667318371532822),(775,3547447),(776,3122383375952297372136621685297776514333548554),(777,3947868971642804027406),(778,1089998668676251814),(781,1711436585998639196),(782,15705358563),(783,14647165200672710262850),(784,2028448957264014187361744988487686),(785,3285347),(786,3318091),(787,14942313105852063088706),(788,16175161566),(789,133056410632375),(790,136355885244595),(792,124804368777350),(793,1288079527045947421),(794,1094495120404332698),(795,130307027828941),(797,235851351547918),(798,3187027),(799,16980361373),(800,12507189738243388162054),(801,70374851567638),(803,119311374540934),(805,3514711),(808,16711868576),(809,76473708765686171906408642),(812,3514715),(815,1035908187906162790),(816,576511335945879578),(817,1080944184179867760),(818,1116972981198831736),(821,2029353540382831616014),(822,16645005533),(823,102264245985338),(824,1094503917571096746),(828,1053922586415644778),(831,2973999),(832,1121529363022151864),(833,10552618574138192035887),(834,1053958323832209555),(835,131956831551590),(837,657604719695413264),(838,72542412194436117655715952),(839,4612203994514123972650),(840,886437914690078155915361919023),(841,69823509818040105039192202),(842,4722911480553876947000),(843,3416435),(844,11437499272096353927190),(846,15906463915),(847,139104396099789),(849,999917873123008628),(850,122408203798455938494070850),(851,14942272563556993163270),(852,4722776358269995270214),(854,73148203431966121018425546),(855,7708172398800220013494626989596701),(856,138555110064257),(857,1949915),(858,73148535482366097423524041),(859,999919526819922073),(860,16711909591),(861,1288131758479073302),(862,8855473083357954695207),(863,1139544861915586754),(864,16175128798),(865,1630362445917470791),(866,8966117539901095518355),(899,1094498968963571763),(913,157236001693710),(926,1094502817254269082),(928,121509458231453),(930,138548129792015),(931,9003105606939157643476),(932,299616249482075197641676996622),(933,7158178969948368552070),(936,15772344495),(937,8486488680434569994374),(1014,1094495120471548102),(1015,1360149213027319825),(1016,136903694680241),(1017,157236270161942),(1018,3449209),(1019,1094503917638443206),(1020,16175161559),(1021,576510785921196057),(1022,1035947773545725979),(1023,3383424),(1024,576527280542253112),(1025,72539681625894416395173932),(1026,3481959),(1027,4722884455657577693222),(1028,8634076146574324023435),(1029,544999334170386520),(1030,132506990436458),(1031,3547423),(1032,1058448728514674830),(1033,3506304),(1034,2351232),(1035,2176931999320914501654),(1036,9335169527061703000269),(1037,1139543209359646895),(1038,122060287959235),(1039,157236270161934),(1040,11142315338119512449038),(1041,8965991420966902775942),(1042,14020102025499160444981),(1043,216198623455821838),(1044,136901748514993),(1045,14765744288),(1046,1121523864993988761),(1047,963850593868234838),(1048,3481935),(1049,16174735520),(1050,3514703),(1051,15532703475857474396182),(1052,3948017612971301003293),(1053,3416379),(1054,2580767),(1055,981864992377716826),(1056,616567590404861637347895853268),(1057,1134987379708313724),(1058,837749804301860922),(1059,16175161563),(1060,3440768),(1061,67404772608979124358602918),(1062,139103053611202),(1063,8781690611216795689003),(1064,16980336800),(1065,3481903),(1066,122060556427459),(1067,199018786103370),(1068,2810167),(1069,1292563883072208918),(1070,3449175),(1071,16712081583),(1072,396364600662245398),(1073,133605831188693),(1074,1292563883072307222),(1075,1292563332980850710),(1076,1400667868462891030),(1077,819735405792378934),(1078,1292599619347955737),(1079,4722830383870988599310),(1080,4722830383871055749134),(1081,3416445),(1082,3800425643781877055505),(1083,14315123807345938333762),(1084,1949911),(1085,136903694680231),(1086,8781708627814328426662),(1087,122060220686486),(1088,16712081454),(1089,2176963526167573512214),(1090,1139547611231699122),(1091,1094504467595583658),(1092,3416411),(1093,481935743770664977),(1094,34760011924706101771681818),(1095,1288079527045980215),(1096,2744607),(1097,73148756843296081651089613),(1098,2454431560583041301546289728946210),(1099,1135039057694302232),(1100,136904768676024),(1101,16711614617),(1102,16711606425),(1103,14429716633),(1104,594277113210060625258048544782),(1105,8191345281055344517259),(1106,8191345281056015605907),(1107,8781492448984833335435),(1108,216198623187353614),(1109,132507124498599),(1110,130854166061198),(1111,1035930179346415643),(1112,767614104159522502347782799374),(1113,8590114830),(1114,1085498366644265136),(1115,1414189110826229786),(1116,3449203),(1117,35063091929836598069747738),(1118,72846562074664404805124152),(1119,132507124572336),(1120,8486484158686758821927),(1121,16040878255),(1122,252231818252861462),(1123,264949393987766175309473398790),(1124,1292591923102179357),(1125,7343118714436594789648017815846982),(1126,1080966175620202523),(1127,9150639005139001606187),(1128,13208332681419566800943),(1129,1071985919098314891),(1130,1711498159119638644),(1131,8670987630975357599883),(1132,122060220399769),(1133,8191345281055680061587),(1134,3481963),(1135,1414193508872806426),(1136,13355929156955450859567),(1137,3416427),(1138,1071952929722867854),(1139,122060489121946),(1140,1117024664419311718),(1141,139103120875736),(1142,1711436585461702748),(1143,122060556378323),(1144,136904097587395),(1145,136901479940246),(1146,626472621950174648381113696450),(1147,601708682750118334242934653132),(1148,3449191),(1149,599233709365912283561411625098),(1150,995415928736506050),(1151,129207314825421),(1152,8191340775257029165206),(1153,16175186156),(1154,119311441690818),(1155,136903761952962),(1156,94909310753744476157894682),(1157,14429659281),(1158,999920077985382594),(1159,139104933011633),(1160,9298280542513307254996),(1161,121510733349058),(1162,16712106200),(1163,1914089222441615402),(1164,1139547611231617185),(1165,122060287795286),(1166,12349341745),(1167,247607957310063223078939344902),(1168,247615514018863101733507317766),(1169,995415378645057723),(1170,72846562281881119854297248),(1171,131956026245210),(1172,133603750527158),(1173,1094477526070542490),(1174,139104060383445),(1175,66528036995089),(1176,1121518366697734304),(1177,2028466291749516060052333485178886),(1178,8966117539351138853014),(1179,216198623455789073),(1180,8966135555399117086874),(1181,999917328870744214),(1182,819750799357165583),(1183,16712106215),(1184,1639378441600868396),(1185,999919527894032538),(1186,98416760938634),(1187,76473450493254742402875596),(1188,1094498968359362743),(1189,238050106269721),(1190,1121518366026367133),(1191,14899970193),(1192,563016481593032760),(1193,14899912864),(1194,576519582350270546),(1195,8633918497494601515146),(1196,157783878352922),(1197,391845605993062425),(1198,8634076146574324023500),(1199,252231819058135054),(1200,14899478621),(1201,138554371817693),(1202,576524531696156754),(1203,569508639837186475852587991087),(1204,16980582641),(1205,1878064270491967514),(1206,16040820896),(1207,19193315345),(1208,117657945956491),(1209,119310703411353),(1210,1558304301117038621),(1211,1117024664687747178),(1212,3948044635120968810538),(1213,157234122432534),(1214,8590319642),(1215,35063091961364546388115530),(1216,8590147606),(1217,1558304301049856059),(1218,130857387704518),(1219,15772475614),(1220,1094477525197996179),(1221,31131869222130632009891854),(1222,396364600662482970),(1223,8590114833),(1224,139104396075184),(1225,8966117539901095993546),(1226,122060287451281),(1227,14765260889),(1228,12349341841),(1229,3408000),(1230,16617236416925606785221221818539524102),(1231,3121280),(1232,70377133736044),(1233,576527279736946744),(1234,576517383058546710),(1235,1117024663614005338),(1236,1135044011536302182),(1237,576491542320398358),(1238,4722911466257004249113),(1239,51509613241051774149857492653679403030),(1240,999917878962176135),(1241,409872651033993230),(1242,16175055023),(1243,132507124957351),(1244,15637807264),(1245,133605831155925),(1246,14899970137),(1247,1139543212446949552),(1248,16712106199),(1249,8486466127797655748697),(1250,3473536),(1251,13208413754460270772294),(1252,12282380454),(1253,157236001447953),(1254,1121527164602958040),(1255,9150638968851158327395),(1256,1396163716999209010),(1257,1094503917571219669),(1258,14497276064),(1259,1139547611231781084),(1260,114852675792885822756905011),(1261,71939720181062681064751242),(1262,11585037213481465954351),(1263,12282232977),(1264,138549270642801),(1265,14899937425),(1266,16175169759),(1267,123623216985055448723996682),(1268,136904701575321),(1269,50180385245266858240042181398203031566),(1270,16175169767),(1271,136904768684215),(1272,136904701575351),(1273,9335147007963584700620),(1274,72846414748441684632535215),(1275,9298276039463033012434),(1276,12618090910408166268950),(1277,2312442310028077872559061452996626),(1278,396364600662237198),(1279,16175169771),(1280,1794205),(1281,15772401710),(1282,70372704010266),(1283,599233709365916789913845137612),(1284,172629432950834),(1285,999905780642848921),(1286,842273747041968275),(1287,14765744344),(1288,222108463186019),(1289,76473708765689469971529922),(1290,626471110866718633786099810516),(1291,1253521),(1292,1049435480939176076),(1293,19193348113),(1294,1139547609822150816),(1295,3210102802479558344718),(1296,76171292834334579537576138),(1297,1932103070188789786),(1298,3209999211993493815325),(1299,13097485548602093813766),(1300,4243142982560129671197),(1301,40686628061198),(1302,601707171482019217629267410998),(1303,576487143736950798),(1304,2028456387322249135360833805762570),(1305,252231819058159630),(1306,4722911482202137485337),(1307,1558314197728321565),(1308,70374582853649),(1309,1135039612953878729),(1310,122060555919505),(1311,122059549286545),(1312,101167352135857),(1313,136355549028477),(1314,86447125308448151752818735),(1315,1288079527045734425),(1316,131951059927055),(1317,136905573990561),(1318,563008783400542222),(1319,34759975017706603029930001),(1320,136903896260813),(1321,981863892194385942),(1322,563008783400542225),(1323,9335151511563212128460),(1324,1085485169819435024),(1325,127005405601962),(1326,589325654546643882297691291803),(1327,1558314196654506013),(1328,131953610326070),(1329,157236269916174),(1330,297139463225707137219013705794),(1331,544983389170769934),(1332,8590147601),(1333,70374851321873),(1334,601709891971099366499611640002),(1335,14765719767),(1336,157234122432529),(1337,1094496769873215703),(1338,8191340776356541169818),(1339,873796744135131270),(1340,107212048482320),(1341,14020102025498824892461),(1342,14899970205),(1343,8486502191235264069766),(1344,12618090910408099020822),(1345,1094498968963571890),(1346,73450582456316567458594962),(1347,414381199000559638),(1348,599232500440074639142578217110),(1349,8929066404873044705419),(1350,963849490866233359),(1351,68727597850716),(1352,3947868970543292301326),(1353,9335169527061367455961),(1354,71939757254709658328088714),(1355,73148203422957272563351750),(1356,70372435370001),(1357,132507124957329),(1358,76171477315286115515269330),(1359,12619077197077225750535),(1360,73450951463264434129682626),(1361,1094504467595583690),(1362,1085496717980950733),(1363,132503500488849),(1364,8855274904080005603375),(1365,15973703895),(1366,8966104026352293486731),(1367,1071983720075436198),(1368,1085498367650685073),(1369,8929066404872709161106),(1370,111829918476942290041921591),(1371,1878064824006098994),(1372,11437499272096421175334),(1373,1085496715900305582),(1374,16443654365),(1375,71032730830600308289519770),(1376,8523413698179507732623),(1377,8523382168583801094294),(1378,1089992620221554834),(1379,1288149352678916118),(1380,2028404384167642876792489273040902),(1381,10478164980977407041555),(1382,7505115550093248009750285254524978),(1383,8590319638),(1385,129207314784410),(1386,70372435550233),(1387,116010960470195),(1388,1540279456911474743),(1389,100954161410866409458188302),(1390,9298240007917839073450),(1391,131953878056977),(1392,1135043461848514738),(1394,132506721845423),(1395,9298249001915302977622),(1396,8966189605742276296870),(1397,8966189605742343676070),(1398,130854300278954),(1399,101716571013262),(1400,9003105614084372316335),(1401,131953878761530),(1402,8818512056613516525702),(1403,963872585308356635),(1404,4612231018310575874092),(1405,999917328468033696),(1406,73450730043779953600913542),(1407,8670987648018593210506),(1408,576519582752784426),(1409,216198623455821841),(1411,16175194339),(1412,8486321992267675230262),(1413,247615514129579596624601300998),(1414,8781708649256550097071),(1416,131951864545297),(1417,131951865495580),(1418,1135028616763613340),(1419,16711549088),(1420,67103352950441142543122578),(1421,96218677125255),(1422,123323642009942486707617830),(1423,70374851567663),(1424,136905573728423),(1425,1135044011536875687),(1426,71939720383730712281735334),(1427,1071985366658392239),(1428,13577348635934797389872),(1430,1558304301117038618),(1432,1094503917571219657),(1433,8781690634856228503694),(1434,8043744303020015943879),(1435,14899937433),(1436,136901480038566),(1437,9150422813659485626426),(1438,9150548930945954291766),(1441,68727060914268),(1442,1135035757280059467),(1443,70428415494743934782554306),(1444,14351864157160289263626),(1445,15772401839),(1446,999911280482713753),(1447,130857521504398),(1448,128658095595687),(1449,15503966383),(1450,819740898048262171),(1451,14698152093),(1453,70374851321870),(1454,13208386729564038815782),(1455,8781704123664945242278),(1456,1121530461325639863),(1457,13208337187767973240879),(1458,1135033558256771143),(1459,1121515614361501830),(1460,126453501796454),(1461,136349106503793),(1462,576510784042360857),(1463,1630361895557619754),(1464,15503941807),(1465,16174997679),(1466,819740354534367366),(1467,101167352135855),(1468,120960977551514),(1469,2547840),(1472,8892402616801242398896),(1473,995414829090488477),(1474,133050571571313),(1475,133057014268018),(1476,138548129792113),(1477,9298249016208954138736),(1478,9150566931049000927325),(1479,9150404784419448447030),(1480,108203325485551235583762502),(1481,981870487854866479),(1482,47189622319125794414170373024674619398),(1483,1099011914909573335),(1484,1094495120471548039),(1485,15089733908563463725062),(1486,10478165006266375741451),(1487,1932092074401251350),(1488,8670969634171383144587),(1491,103367622207080622914215958),(1492,1058470170803429546),(1493,16712081568),(1495,73448811159008440918695962),(1496,1135044011536867505),(1497,136905439977655),(1498,118209849516167),(1500,16175186151),(1501,129208119943343),(1502,138555177189607),(1503,12349472921),(1504,1441945),(1505,11437499272096421175318),(1506,70373710807054),(1507,119857236893723),(1508,1288149350664855566),(1509,70730203930465924903460878),(1510,1139547611231748280),(1512,9335174031210683621558),(1513,117657945169943),(1514,8633913996085943459883),(1516,963872585039691799),(1517,117659959230487),(1518,3800277003555106373646),(1520,9150620988537844391975),(1521,1035947767103152199),(1522,1094495120403939478),(1523,1094502817254269129),(1525,183623408468015),(1526,1504258906229653551),(1527,1396163716999208998),(1528,1288061932712206361),(1530,16711999704),(1532,19193520150),(1534,747786514375139103323181146126),(1536,103371644061172647422779414),(1538,131406874632330),(1539,157233317101585),(1542,1010195646232350740450671951938),(1543,123617129618052973334986786),(1544,7896048723000072126550),(1546,8966117539901095764115),(1547,576517933821083686),(1548,1085498363892588714),(1549,247607957310063223079140941863),(1550,117657408774230),(1551,136905573728409),(1552,10134487054),(1553,9187478468784603807904),(1554,981870489264152590),(1555,173174826385422),(1556,265735469504053262),(1557,1396207697397170198),(1558,131955757809750),(1559,122060555886737),(1560,136905372663961),(1561,792729753094307879),(1562,139103120367769),(1563,122609908531286),(1565,120960977617050),(1566,576523978181894170),(1567,157236001693713),(1568,828762947891232782),(1569,157236001693743),(1570,216198623187353617),(1571,188022327369750),(1572,1071953479478657070),(1574,136903694819512),(1575,83572548313112),(1576,74055672641000129959452838),(1577,35063091929836597465554958),(1580,157236001628185),(1581,1071957328373358734),(1582,188030850195478),(1583,10552618574135507476494),(1584,1080943082922696719),(1585,9335169524304802873450),(1586,16712106073),(1587,16711876768),(1588,8634040080387332194393),(1593,1080995317913796655),(1596,981902378725490711),(1597,16617195854582279560451134473835200518),(1598,130857454854339),(1600,837769592356388891),(1601,1139547609419653304),(1602,166029410197518),(1603,4496506894),(1606,1035913682041233436),(1607,65889777961274712714018860),(1608,1099011914909302966),(1609,75264598465117808737321139),(1610,108203104088588605979025455),(1611,1558366974286454813),(1612,157234122432526),(1615,1040455773703110809),(1617,8855491099955487432747),(1620,837755302261776400),(1622,136355549151352),(1623,1080990361923018823),(1624,1117012566838542363),(1626,1450030),(1627,1288077325338091537),(1630,10552501459652729757722),(1631,1135044007845879985),(1632,15503966254),(1633,481935743770640398),(1634,5111707005503254189253835098546201),(1637,1135026965348057115),(1638,981886983012048912),(1639,1135044011537268919),(1640,86446682568592477694132326),(1641,9298212957725321977899),(1642,1089987120784138390),(1643,1139547611231355047),(1644,9298240006267967332527),(1645,981886977240703003),(1646,981886983817609243),(1649,282280555275775397087943393331),(1654,4612231017211802476632),(1655,896339318646545811890508259356),(1656,1089950282311655439),(1657,16175054894),(1659,5111736737221432029928753654849561),(1662,12349464736),(1663,12282232878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc550842b1429 0x176250ac4590872 0x2b0459945d98792 0xf844204ac18b46) (w 0x266a420c439086e 0xc2c63d4ab7956e 0x2224209840f07f2 0x266c4aa82db05a6)) (q (w 0x2592185c3050d52 0x12da230c46708c2 0xc2a0bfc17b02fe 0xd5435484610562) (w 0xc144cd88e302fe 0x1b244e586e482ff 0xe92185c17702ea 0x11861fc815b0672))) (q (q (w 0xf7613283dd0b01 0x55a233c9171389 0xe3c06741578862 0x1e1426c89cc819f) (w 0x11644c385a3093a 0x135c2d489a0871f 0x15f43d9853d09b3 0x1eac24e8283053e)) (q (w 0x11221c7c019071e 0x1c442068417186e 0x1b540bb829d11da 0x16ac3ff86ab068a) (w 0x641c787b10f56 0x1b545ed898e922f 0x245e48b87b29337 0x245c4d0c29f0031)))) (q (q (q (w 0x1bcc0ba8c9e922f 0x2b8410c8a331397 0x1d0c040829f08b2 0x245c1c7875b130e) (w 0x9bc4e54ad18032 0xe3c3d8875b15a2 0xe3e48b8459130e 0x73c0ca848114b5)) (q (w 0x245c22c84ff071e 0xa7c56e438f8032 0x168c2838019039e 0x245e1048c1c8903) (w 0x23b43888417186d 0x643ff86ab053a 0x12043d587b30b52 0x105c5d744819342))) (q (q (w 0x161c08c8a5d0f4a 0x272e3c281cf0b46 0x1c4252ec5a9182d 0x14bc2c389cb1822) (w 0x297424587b11642 0x60c22787a90b52 0x168c30e81cf03ea 0x7d40c981a50702)) (q (w 0x120430e81cf122e 0x64e1c785a30032 0x2a34240c1771331 0x120460e49cb8e86) (w 0x2b46060823a94bb 0x21344cac3e91329 0x2dec12b4ae3985e 0x16a4134875b17b6))))) (q (q (q (q (w 0x297414089a10f66 0xefc61b8446960b 0x2a3c4a8840d082e 0x61c3d4838f0f5e) (w 0x2c5c38887b1160a 0x6415382a9053a 0x297413487430eb6 0x7d252ec9a10f66)) (q (w 0x29740e78501122e 0x245e58281830032 0x14f409184811335 0x1ecc26b85a90b1e) (w 0xa0c48b87ab053e 0x1ecc2d4899f0032 0xd22091c019053e 0x1ea436a8b29040a))) (q (q (w 0x152c0c9838f129e 0x163c2c6840d15ce 0x1ffc2df86ab11da 0x135c09187b1138a) (w 0xa743d987110b52 0x1e9c48b87ab053e 0x6452e87830e56 0x64e0b48a0a8247)) (q (w 0x1ecc2d384fd1179 0x13f460c4205841e 0x2f043794349841e 0x83c102838f84de) (w 0x268409187ad0eb6 0x81442f87b0840b 0x1eb2102c1230f5a 0x14fc3d8812310be)))) (q (q (q (w 0x1ebc4d087b3040a 0x163608c8cbc840b 0x163a2dfc07714b1 0x1ecc25087b115ce) (w 0x217e28c84d50a36 0x22f609182150f59 0x1aac09187ad10be 0x217e00c829f0ffe)) (q (w 0x1ebc3d5809f1929 0x7f42df8870813f 0x1b0a2dfc4fb0f52 0x11442df851d09aa) (w 0x1ebc0c387ab100e 0x13ec3d4809f0912 0x271446e875b0e86 0x81409187ad09f2))) (q (q (w 0xdc3d8409f90be 0x27c1c082058b4e 0x27e09187ad0032 0x180a233c30508cd) (w 0x29c11684570c46 0x61c129825708de 0x12841c787b0845b 0x1d6c09187ad042a)) (q (w 0x15b42a5822c871f 0x21243fa85bd11f2 0x147c144875b071e 0x26843d98205013e) (w 0x6425087b10912 0x48c3d684990f52 0x12ac41285c6845b 0x7ac0b08b4903fe)))))) (q (q (q (q (q (w 0x1b54546811d03d2 0x2014240846f197a 0x27143558601101e 0x61c11687ff0b42) (w 0x6c438887b10f52 0x1e9c14e84a10932 0x8143ad87830e56 0x48c3d689a10f66)) (q (w 0x1ea20ffc4890032 0x8b609187ad0932 0xa4c30e84a115c1 0x7c1058595039e) (w 0x1eb44d0809f03fe 0x8b423480190246 0x8b6107801e83ff 0x9641348201055d))) (q (q (w 0x8142d0860f04a6 0x48c3d689a10f66 0x8643ad8187117a 0x6dc54681ea871f) (w 0x1804407858d0536 0x23e102808f0b42 0x2a6c5838bab15c1 0x1ecc04786d502ee)) (q (w 0x7fc3ad8187071e 0x48c3d6809f1342 0x15d43d440198032 0x7fc09187ad0032) (w 0x2b943a14019917a 0x1eb40ff88bd0032 0x158c55a40198246 0x183c0738ad91786)))) (q (q (q (w 0x195445c885d0cb6 0x4842a2408f86aa 0x1b345388708813f 0x2a4a091c17702de) (w 0xdac11d41ff8522 0x24cc1cf420586da 0x12060bb8a48871f 0x1b743a6820d07a9)) (q (w 0x120403680750102 0x115c0c484728903 0x14042f587d10e9a 0x2c2c4bb887709fe) (w 0xfd45968321069e 0x20c440288890676 0xe8c44686490c8a 0x12863e387330f2a))) (q (q (w 0x16bc22a81c516dd 0x71451344ab8bd6 0xc9c25884b508aa 0xd3c1ab84ab10ee) (w 0x237442e83a113f2 0x195c32a87d90e9a 0x1f441fb84ff0a06 0x128416d82d90666)) (q (w 0x1eb43588425134e 0x1e5417583d707ce 0x103424087c70e66 0x12ac43b44a1877e) (w 0xe844fc834f06ae 0x1f643a688dd10ba 0x13fc28186570caa 0xb6419987d107ee))))) (q (q (q (q (w 0x1ccc3ca82db05da 0x199c22d454b8f8e 0xc1c58585b705ea 0x1ac217ac357060a) (w 0x11243cb8433129a 0xfa407f84a088b7 0xfac03886fc8943 0x1e5c250884d0d62)) (q (w 0xf9c3584563877e 0x15d63cb84251226 0xc7c1f580ff0a95 0x158c42682cf0d62) (w 0xefc20687970942 0x3fe2ba81430f76 0x1e5c1ec82910d61 0x128407f87ac8943))) (q (q (w 0x1124225895308b6 0x50c1fb40ff8b46 0x116e20684250f76 0x2dbc25881bf1281) (w 0x24cc31387d90d12 0xfdc3f0832508b2 0x50c2278749069e 0x112421b89850f76)) (q (w 0x238c42e83a108b6 0x17742ef87d11112 0xb6c17682d90666 0x1c6c4fe816105a2) (w 0x12043e387330f2a 0xf2406c8a430d62 0xc9635882a30fc6 0x115c2b2846d0fa1)))) (q (q (q (w 0x1f842f583a3142a 0xd3c1aa887701ca 0xccc19089771616 0x23e422d8b2d07ea) (w 0x17742ef888910ba 0xbac1f4844b02be 0x109442687bb0286 0x1f1c3998795081a)) (q (w 0xa8c3f184810f2e 0x29043b2454b8d62 0x306c32986bf0a5e 0x1dec6518401051a) (w 0x209c0f4829f036e 0x20ec42981fd0e9a 0x17845e084df0502 0xfa40a1815f0bba))) (q (q (w 0x113421b83e312e6 0xc9437e854b0892 0x1f1c3ca86b10546 0x319a192c4810f2e) (w 0x9ec01f859f087a 0x287421b87bb0286 0x319a2a5c71b0f2e 0xfdc1998071077e)) (q (w 0x1bf452385dd1112 0x1c6c3dd84170286 0x15961f58c668ac7 0x152c3f284370ac6) (w 0x2a843e84563864a 0xe744fe87e105b2 0x1eec37e832f1142 0x15d41df83eb120e))))))) (q (q (q (q (q (q (w 0x1f942b184490896 0x12043cb871b0a96 0x21022a5c325072a 0x12c43ec85e308b2) (w 0x17ac1fb84550b12 0xd3c4998877025e 0x238c42e87d10742 0xb6419987e11112)) (q (w 0x17742ef82db05da 0x1e540b089fd0626 0xe5424087c70e66 0xefc06c84370f76) (w 0x1e5c483831f07ce 0x1e5c4a687e518ce 0x152e192854b0546 0xc942a585650df9))) (q (q (w 0x1124250844a864b 0xc943d644a18872 0x12b207fc0ff0942 0x6fc272432588b2) (w 0x6dc19287d90962 0x115402380610b6a 0x1f442f585af0d12 0x21dc31382db0666)) (q (w 0x27f443a88e30fc2 0x17843a4834f06ae 0x36453383c90bba 0x1eb41a18a1b067e) (w 0x10dc21c87bb0286 0x1c6c3e387330f2a 0x109449087ba837f 0xefc17983cb088a)))) (q (q (q (w 0x6fc35887c70e66 0x5d437e87e31486 0x3fc0b781770dba 0xf5c47a43258902) (w 0x10943d684450797 0xccc3dd897700e2 0x1ac43cb83070612 0x57c2ee804f064a)) (q (w 0x14000811d00c2 0x1f8c52181bf0e36 0x5dc36e81750dfa 0x607f848102de) (w 0x4640a184250811 0xa7c147877a800b 0x140af85dd1076 0x1dea002c16f05fe))) (q (q (w 0x52a192cc29053e 0x12b608184a18122 0x17742eb80c501a6 0x152e0af85db0ba6) (w 0x11c22b1c0d50649 0x1435845758312 0x1bf43f18a43037e 0x5bc0bb86dd02ea)) (q (w 0x52a002c0ff0902 0x3f613880fd1592 0x3242c4c34310ed 0x1f1c3ca80930212) (w 0x426031814a8127 0x12d443b84e50192 0x1e5428087d90686 0x24c413414b8f8e))))) (q (q (q (q (w 0xc9407e814b0e9a 0x16dc2d78689067e 0x11141df854b0ac6 0x222447185d508b6) (w 0x57c2ee85df0bae 0x1c6c3e387330f2a 0x290c0df85a50d62 0x1b740ba86fd0fc6)) (q (w 0x24e240816f02ee 0x24a07ec29f1199 0x1ac407e8001000a 0x101a000c0ff02de) (w 0x1eb2002c4030282 0x13fc2758adb120a 0x2ddc3b240938f2e 0x28ac0de82dd123e))) (q (q (w 0x140c28087d10fb2 0x50610c87c70f2a 0x2e544d9841119c5 0x147c1e582dd0f76) (w 0x1eb41a1833f1456 0x24c3e88adb1526 0x5043a68ca309fe 0xaa414f877b051a)) (q (w 0x1ccc3ca845b088a 0x175c38d87970f8e 0x20c42ee88891076 0x1bf407e815f0bc2) (w 0x5bc0bb86dd02ea 0x60c28884708127 0x506130825f01a2 0x9bc06b81871189)))) (q (q (q (w 0x1f4419981410eca 0x1ccc3ca8ca309fe 0x14420a5c3210f8e 0x504236876501ae) (w 0x1f443ec8333095e 0x52c3a685030a02 0xa7c3bd828d0432 0x1f1c39987950552)) (q (w 0x20ec38d80930642 0x177c47c85d50bba 0x6fc2d280fd02be 0x5d437e87e31486) (w 0x5bc35881770dba 0x24e00080ff0902 0x71c3a6850112ed 0x24c14f877b0382))) (q (q (w 0x290c0df85a50002 0x5bc24087e30d62 0x5d437e81770dba 0xdf40a6400181fe) (w 0xbb431380938192 0x3641d089fd063e 0x11143d683bf120e 0x161422d85e90d72)) (q (w 0x1bf43cb87c70f2a 0x184000855d02ea 0x22242eb81770dba 0x57c2ef885d0bba) (w 0x12040b7871b023a 0x140c3a640fd81fe 0x23fc3ec8adb038a 0xd340a884170f76)))))) (q (q (q (q (q (w 0xefc48380d90742 0x1e5c35c84450f5a 0x1842ee804f0bae 0x178441885df10ba) (w 0x13e2d1811d02be 0x1f94027840d02a1 0x5d437e85a301fa 0x57c2ee85d70002)) (q (w 0x12040bb86dd00c2 0x3fc0b7871b023a 0x50635987ba809f 0x105c0a0414b87ee) (w 0x5bc38d811d0296 0x1eec01f859e8283 0x1ae421b827b0f5a 0x5043f2845b01fa))) (q (q (w 0x57c2ee8889009e 0x5bc38d8481023a 0x27f201fc00101fe 0x24a027c2f305da) (w 0xf0c08183a10122 0x13c19f86270192 0x116c35c87ad01b2 0x1f1c3ca87e50bd2)) (q (w 0x5bc38d81770dba 0x42ae81750dfa 0x17542ee88890bae 0x12040af85df10ba) (w 0x36408140fd81fe 0x1ae422287ad077e 0x3641e181028283 0x1064064814e8297)))) (q (q (q (w 0x1bf40b7871b037f 0x57c2ee85d702ea 0xb743e841c78902 0x1604062849b0b72) (w 0x24413489130206 0xfdc0a881050f76 0xf641dd840d01a2 0x1eb41e784390d72)) (q (w 0x5dc36e87970e66 0x5d437e816f0e36 0x22242eb803f0aba 0x57c2ef85d50bba) (w 0xb44160864f0772 0x407e81c71456 0x120407f87c70f2a 0x10dc489814084f7))) (q (q (w 0x297c2c087bb0936 0x4041df839704d2 0x128406c87970206 0xb6c56d85af018a) (w 0x1e5443b8a2b04f6 0x5dc36e87c70e66 0x5d437e816f0e36 0x177444485d7007e)) (q (w 0x178441885df0baa 0x3f40e3848102be 0x1eea01fc0ff0002 0x1ae4206891307ee) (w 0x1e5c175804f0f5a 0x3f60af85dd1112 0x120407e833f007d 0x5d437e81770dba))))) (q (q (q (q (w 0x313201fc00101fe 0xcfc36e40fd8552 0x2440a9410182ee 0xee420c80c90296) (w 0xcec16d8b9b0b5a 0x17842eb85d51062 0x13c0b085dd0bbe 0x1f1c399879501b2)) (q (w 0x5d437e81770dba 0x4080871b0aba 0x3fc0b7803f0902 0x3f607e8912809f) (w 0x13c3d686b907b2 0x5bc3cb803f0286 0x3f201fc00101fe 0x50c21b84090886))) (q (q (w 0x3fc0b787970232 0x13e01f82ff0002 0xd343d680d9143d 0x27ea07ec40b0c6a) (w 0x3640388a1f0786 0x18744f783648203 0x4043d688f717ce 0xccc25480fd07fa)) (q (w 0x1f1c3ca83ef061a 0xb2419082ff0dfa 0x3f628f82eb0596 0xf9c0b789191629) (w 0x40456580fc8203 0x5d437e816f0e36 0x12040af85dd0bae 0x3f61f38445081a)))) (q (q (q (w 0x122424d83e50fa1 0x109418689110666 0xf9c165832107de 0xb042f341018fc2) (w 0x2c541fa858506a6 0x3f43f081010f76 0x15740b787c70f2a 0x1774444803f0642)) (q (w 0x13c0af85df11f2 0x103417580ff0902 0x3f600083e7088a 0x115c51083f10fa1) (w 0x179c33b86670b0a 0xb042e886270fc2 0x287c3ec83c306aa 0xccc18280d900e2))) (q (q (w 0x10dc21c87bb0f5a 0x1e5416482eb01fa 0x15740ba86fd0f8e 0xfc19082ff0002) (w 0x13c0af85df11f2 0x131207ec0ff0902 0xfc422b84a908f6 0x189c2f386770cce)) (q (w 0xefc1e182c10ba2 0x1e5c3e3879500e2 0x1ae41ec80ee8203 0x4043d681418872) (w 0x1f442ae87970a3e 0x19dc22883f08203 0xf0c1aa85d1061a 0x1eb406c8071143e)))))))) (q (q (q (q (q (q (q (w 0xccc08087e10282 0x1e5c3e387950686 0x1bf40bb86dd02de 0xc84000855d02ea) (w 0x57c2ef88f9007e 0x3f407f8481009e 0x24408141018fa2 0x246064809306f6)) (q (w 0x1f8427f8459090d 0xe7400b80350046 0x1ccc1f7893306aa 0x1eb406c871b0f8e) (w 0x8c23d87ba8047 0xefc1e182c10bce 0x1eb406c8071143e 0x177c3cb87c70f2a))) (q (q (w 0x31c401402382be 0xf3c0a8810300c6 0x35401a82c10c9e 0xfd43f0837906a6) (w 0x103448987bb0062 0xccc01183950d72 0x1e5407e81010686 0x1b743cb87c70e66)) (q (w 0x1bf40b7871b02ee 0xc84000855d02ea 0x177444485d7007e 0x13c0af85df0baa) (w 0x187a011c0ff0902 0x1f1c3ca8343037e 0x57c2ee85d70e36 0x18bc31285e90902)))) (q (q (q (w 0x1bf40b781770dba 0xc84000855d02ea 0xd607f804f007e 0x1114063c40d1739) (w 0x17742eb8071077e 0x3263dd843702be 0x3243d680c70d71 0x5d437e83070666)) (q (w 0x57c2ee85d70002 0x8c01f8481009e 0x1b740b7871b006a 0x198a011c0ff02ee) (w 0x212a01ac133026e 0xa7c358403f84ea 0x644103803f00f2 0x644479804f8f2e))) (q (q (w 0x3260bf87ba818f 0x31c3cb8a7716ed 0xa4c0f940d584ea 0x9c12f80fd840e) (w 0x9d406380d5005a 0x202451b87ba804f 0x1f941c3884b0e36 0x196414f8207053a)) (q (w 0x1f6422885270d36 0x1e5c3e8845d11ae 0x97c10c87e1004e 0x9d40c68abd0a7a) (w 0x27c4017852c805b 0x4344e0897081ab 0x15fc2be81ad162e 0x9c06380d5005a))))) (q (q (q (q (w 0x9e0c88275009e 0x1dea016c98d0ecd 0x101a027c7bb0262 0x16744b140c78cda) (w 0x9e465f82ae81ab 0x40e41e83aa8203 0x1562d1819100a9 0x4c01fc191007d)) (q (w 0x22b401480550d16 0x1562d1820704ea 0x3741d188591785 0x309c146410d8792) (w 0x1b3c364811f0267 0x1e4209bc29f0546 0x50615982b70962 0x1f840a5c0370fcd))) (q (q (w 0x1a20a8c5a90b4e 0x14604d809d00a2 0x3c09e86850635 0x7dc0d18810813b) (w 0x194a0a9c1cf0a02 0x1c8a0c6c3e307d2 0x3da0d0c0e70342 0x3da0dfc3d9183e)) (q (w 0x139c40641c78d72 0x9ee2808b0c84bf 0x8bc21c889d01ed 0x227447880f68583) (w 0x3de11780150582 0x82c02a8345004d 0x3dc014819d18b6 0x93202ac25b0b46)))) (q (q (q (w 0xb3418c849d08ba 0x2ecc08085770ab2 0xa7c05084370b46 0x1b22050c25b0462) (w 0x67636b86d518a6 0x1c6c126c39d0f75 0x14f40ce83450fca 0x15dc00f8081170e)) (q (w 0x2ecc080816f02ee 0x86414f80a1086e 0x96c07b80f30462 0xe0c2bf405580aa) (w 0x1b5a050c38706ea 0x1cc4e58a4513f2 0x2124459880f10ba 0x22820cec01f0b42))) (q (q (w 0xb060a885a90902 0x1fa43d98cc50e05 0xefc00f819d0582 0x67614e868102ee) (w 0x12940ce8913080d 0xabc66780a1052a 0x3cc5d980d1053e 0x3401480fd01da)) (q (w 0x3dc02a822f04b6 0x156414823104ba 0x1d0451f816d1845 0x3b616c8a808143) (w 0x3de004889d038d 0x2af407ec1bf0afd 0x96c02a80f70012 0x320a02ac231045e)))))) (q (q (q (q (q (w 0x22445f540f787c2 0x9f423f419d97f2 0x13320dfc0550462 0x81c01f41c7839e) (w 0x8c631d8812807f 0x96e0d1890f0479 0x1f9438d80810499 0x97610682ae849b)) (q (w 0xa7c08042c182ee 0xbce48385808203 0x25ea183c19116bd 0x2f6462241038206) (w 0x32dc388430d8d9e 0xaba192c6c90dca 0x2aa418643658346 0xdd642889a6861b))) (q (q (w 0x1704192cc990649 0x1fa21bcc1e90bfe 0xc945ec415182a2 0x47c581432582c2) (w 0x2ce402a8264872f 0x18c415e894880ab 0x30144a4439d802a 0x7940078a0d0176)) (q (w 0x796212890c8177 0x17452b862d0535 0x109461d8b791146 0x11f430e43ab827e) (w 0x2ca1ddca8306d6 0x10ec4c943cb8502 0xf862a78534879f 0x22921f1c4ff15d5)))) (q (q (q (w 0xb344f943e58876 0xfd627d8bb887e3 0x1d4a1fec4291031 0x5b40ab44298016) (w 0x116e197889282af 0x2d1a20dc2890835 0x6c41194471903a 0x11ee21c8afa8467)) (q (w 0x632086c26f0219 0x3643a4418d87d6 0xad615a899c88fb 0x3ba0f2c43903c9) (w 0x10e453640ef903a 0xbd619982f488ff 0x994241802f13dd 0xbe24e819904fa))) (q (q (w 0x1afa199c2830d61 0x16ac34a42c5858a 0x121e27c89468903 0x151a250c43b11ed) (w 0x10dc27944af81e2 0x3be21c80ee898b 0x682266c131116d 0x18720d0c2d900ea)) (q (w 0x19fc0f544e5893a 0x5bc22344e7896a 0x1446251851c89e7 0x10944ae88ef0989) (w 0x21540f2855d07fa 0x14b62ae83fd084a 0x151e64c811f12b1 0x169c3818cf70f65))))) (q (q (q (q (w 0x35410a85108a97 0x169c3d18559859e 0x109435884230842 0x15622b1c43700f2) (w 0x158c3cf84230842 0x10dc03c84250d62 0x5d40bb854a8ab3 0x1ac431485588a97)) (q (w 0x156621b8079084a 0x1d416c89bd13f9 0x228c5da80148ac7 0x15fe4828275054a) (w 0x10a40b7879f088a 0x1b843ea85630f62 0x15640ba870102ee 0x10dc03c86b10d82))) (q (q (w 0x163621b85590892 0x16b621b85590891 0x10dc03c86c10d61 0x152c214857e8b7f) (w 0x16fc507844902de 0x1e42c685a70f46 0xa7c214c559086e 0x159e2b380008aff)) (q (w 0x16ac38f811f0efd 0x16ac36e458d919a 0x159c03c45bf8dc2 0x20622e8c177086e) (w 0x16002895d06ee 0x7941bbc5630f61 0xff438086e10faa 0x1b040ba88550a5a)))) (q (q (q (w 0x10a40bb85d1108e 0x1f520f2c4370ab2 0xdde38086e106ee 0x17641cf82d90df1) (w 0x2bdc45b877087fb 0x21741bb83fd0f56 0xc942ee85df1076 0x283c00f83bf0102)) (q (w 0xd340f2836b136a 0x1b04423861d000a 0x5bc0bb857f0ba2 0x156421b842902ea) (w 0x13f418340058b5a 0xc2c38841e5841e 0x1b22183c43902de 0xc2e36386d50ff6))) (q (q (w 0x1e9437a8a390dad 0xc1e531830686ef 0xc2c03a83fd902a 0x5bc0ba800506ee) (w 0xc2e03c843902ee 0x10e42a5879f007d 0x1ac410784350616 0x10d4358403f8616)) (q (w 0x85435843778616 0xbd2296c30b0853 0x28ac47c83550aea 0x48416c85df143e) (w 0x1ec43df80d918b2 0x1f2c380871f0faa 0x12242a5879d0e6e 0x14296851b06ee))))))) (q (q (q (q (q (q (w 0x168c358816f02ea 0xfc00f80810872 0x222c3ee403f8616 0x1c7c37087bf171a) (w 0x169c3e042f58fd6 0x104431343778f7e 0xfd43eb452d882a 0x210c02385af05ba)) (q (w 0xd6c1de80f301e2 0xb441fc8877069a 0x105420888890686 0xc1466185dd1456) (w 0x1b8c3ef812114c6 0x1e8439c87cd0e42 0x5bc31482f50b4e 0xddc01f86b102ee))) (q (q (w 0x12b22acc0050616 0xfe41af80d30146 0x175c44485d50686 0x177c20a8411077e) (w 0xc1466185450bba 0x1b8c3ef812114c6 0x169c3e687030e42 0x5d42ac862905ea)) (q (w 0xfc358817702de 0xe54002830b06ee 0x1b8c2d386e081a7 0x169c31482f4895b) (w 0x1401f86b102de 0x152a2acc1770616 0x34c2ac87eb0d82 0x1ac401f84ad00ea)))) (q (q (q (w 0x1dda01fc1770616 0x177441d87cf099a 0x1bec634807081a7 0x1c65f682d9060a) (w 0x1c43b889dd0f55 0x252400f821901a6 0x2c1c27e84fb0a76 0x177441d81210b4a)) (q (w 0x1c653185e11062 0xf2406c86c10a41 0xd3403887af0dfe 0x1c653185df10ba) (w 0xc143d58a670df5 0x1774444807107f2 0x3232038c12114c6 0xf242d289fd09f6))) (q (q (w 0x2f8a069c7110dca 0xf242d289fd09f6 0x34c03887a50dea 0x12c40ef894080e3) (w 0x199c3448455096e 0x24619f80910c4e 0x18c20e80a30299 0x21dc647865d0b5e)) (q (w 0x1ed43c3872d0c3e 0x24c1a88ac880c7 0xc0c082827100c6 0x1cb42d580910612) (w 0xf2406c87b50f0e 0x2f1c14f877280c7 0x175c47185d500c6 0xb6416d85dd0bbe))))) (q (q (q (q (w 0x299c4fe816105a6 0x1b5c3dc83c901b2 0x143d286f50e26 0x16140bb816f02ea) (w 0x2441a54063807e 0xc144ba841510ae 0x177447188890bae 0x48464385df0baa)) (q (w 0x7c11689f48123 0x16d414f87790382 0x2c2c19f893300c2 0x1cc43e286db0f9e) (w 0xb4c16c82db0122 0x3642ec89fd069e 0x17842d585850792 0x24609085df10ba))) (q (q (w 0x16d400f822d109d 0x21dc37c80610956 0xb6416d83571266 0xfe420a84110686) (w 0x1b1c18289751456 0x24437386fb0dee 0x177447188890bc2 0x7a030c121190e)) (q (w 0x25243b881e513ba 0x2bc16f84690c3a 0x21dc1af85ed0006 0x10542088343069a) (w 0xc144ba8a2b07f2 0x1b543d387af0f56 0x168c0908c8700c2 0xc1c2ee88891076)))) (q (q (q (w 0x5dc01f807100c6 0xe002817502de 0x4bc32e841f1985 0xb4c19f89330c3e) (w 0xc141a789fd153e 0x1b9438c8a670792 0x1c1438a87110d92 0x217441880030e1a)) (q (w 0x1c418385df0bc2 0x5dc0b78175000a 0x4031803f0b0a 0xaac4c840038b56) (w 0x18601f81770ace 0x69c4e440038006 0xaac5e5851d0432 0x2414276829f0ee6))) (q (q (w 0xc427e801f088a 0x1eec3de86290b4a 0xfc0b780050f12 0x4240c040638872) (w 0xd7c31382710146 0x17541fc8343020a 0x105420885d71112 0x177c1828121008e)) (q (w 0x1db4422832d0bba 0x1de438587270eea 0x4dc5e581610dda 0x99410c80d101e6) (w 0xaac28e81a71392 0x111414f83bf0552 0x5bc0ba80050062 0x18c1ca803f02ee)))))) (q (q (q (q (q (w 0x13f4257801f0b56 0x1c6001843909f6 0x1c743cd81ff013d 0xfc0b780710fb6) (w 0x16ac00180630872 0x1c600184390b4a 0x1e6c09089050a89 0x24621c87db0e3a)) (q (w 0x111448285990129 0x1c427680910062 0x10e401f816f000a 0x42d5800300c6) (w 0x8f2001c0610b56 0x9d410a829f1156 0xc28f803f0b46 0x1bec23e87b880c7))) (q (q (w 0x33bc14781c30f56 0x2a4c11584d5178e 0x1c628f8445077e 0x167428e81a70479) (w 0x177441d88e300e2 0x5bc0ba8005064a 0x9d403186c102ee 0xa7c0cf801f042a)) (q (w 0x184001851f007e 0x19e40e185fc80e3 0x34407988450306 0x1c454484af047a) (w 0x7c04481d700be 0x9d414f8145033e 0x18418b80630d82 0x147c2aa806b000a)))) (q (q (q (w 0x5bc0bb803f0006 0x159a000c5ab0002 0xd0c296400382ee 0x1f7202fc1211986) (w 0x17a402f8c6313fe 0x1b843df80030a0e 0x43ce87cb0e3e 0x16140bb816f000a)) (q (w 0x36437a4001807e 0xe0ba8161060e 0x403c8005102a 0xfc1fe87a4807f) (w 0x403c8439000a 0x16fc27e88ac8003 0x20403a86cb0616 0x60bb800100da))) (q (q (w 0xfe000808119fd 0x17e3bf85a70f01 0x3102030c0011065 0x9d41b2829f0d62) (w 0x18e030803f0002 0xe6406c8a431165 0x28141a2804e80d7 0x56a038cadf1486)) (q (w 0x204c2e08071199a 0x2724132821901a2 0x30b4035827706ca 0x290c21c803f0002) (w 0x1ae002806300c2 0x1aa038ca63124d 0x1c6a035c00113be 0x159a044c71f0b56))))) (q (q (q (q (w 0x2f1c66d4091855a 0x17042b388128127 0x18401f809302be 0x184588800500c6) (w 0x27e6658a688127 0x24c2df8c250d9d 0x18c030803f000a 0xfc00089de807f)) (q (w 0x1ac404f86e2807f 0x18c03080050546 0x44ef803f00d6 0x1dec2d5877e8003) (w 0x40488078800b 0x16a44f0400180c2 0x69c14f823c807f 0x27f41df85810bde))) (q (q (w 0x227413c83450d8e 0x96a030c1770002 0x182031c00104f2 0x18c157406185b2) (w 0x18403cc10100d7 0xa92030c00104f2 0x18401f80918202 0x201fc1490002)) (q (w 0x27840a480618122 0x64400f40918b52 0x12745e6862a8127 0x2da404fc00104f2) (w 0x24403c8177053e 0xfe01f800104f2 0x16a41c083d910f5 0x1e6000827900aa)))) (q (q (q (w 0x413c83d90fe1 0x2460bb803f183a 0xb140ed81f30a09 0x2d8400480290b4a) (w 0x153c04a80fd0aee 0x2ce4132823d0172 0xa6000809f04f2 0x1b543b8820306f1)) (q (w 0x69c00f89ef07b2 0x24401481830322 0x22740a4803f00f2 0x5dc5c481770002) (w 0x18c030403f8b52 0x9e401f8101055e 0x24a01fc1490002 0x18603180290102))) (q (q (w 0x18403cc1770e89 0x413c806a80c3 0x1862d48061054a 0x184080829f00f1) (w 0x52400085a9007e 0x16a438d403f8046 0xab458940618e42 0x2e22035c03f0546)) (q (w 0x24e07f80918b52 0x1ac030816f13be 0x26943e8403f807e 0x26945b4406b8f5a) (w 0x1ac4ef8c2d077e 0x6b42be852f005e 0x9940688bb11672 0xf6413c82af0346))))))))) (q (q (q (q (q (q (q (q (w 0xfc0008c67077e 0xd142e686c8805f 0xbc0bb816f04f2 0x5dc3378001007e) (w 0x413c868d005e 0x1ae017816f007e 0x11045b380bb0b49 0x2c8c0d389ef04c2)) (q (w 0x1ac02a8197037e 0xbe0008279005e 0x7c040803f1841 0xa7c15780290322) (w 0x1560008279005e 0x335405e8a751849 0xc3402a826104ce 0xf9c1ec84410102))) (q (q (w 0x69c0c889ef003e 0x5dc014818319ae 0xfc13c82af053e 0x401782a3113a) (w 0xa414f80628053 0x5dc5534029805e 0xa401b8000805f 0xa62a884768003)) (q (w 0x1d7201fc4e91205 0x67202ac6f501ae 0x25645e44063860a 0x9bc3df406b978e) (w 0x2f2466e815e813f 0xdbc11a853a8147 0x34e18289b2815f 0x3ce005800f010d)))) (q (q (q (w 0x1f0207ec1210e11 0x17143b24101968a 0x205405141058dfa 0x4de01f84868213) (w 0x1d743b185430ea9 0x5260368152828b 0x168c30e8b511649 0x3ac061414d840e)) (q (w 0x1024562840a8187 0x65e30682588323 0x2ca0cfc0e70ec1 0x400c40b38086) (w 0x75e18a8aac837f 0x29dc05b86310a75 0x26c418a83b7080e 0x79621c83cf06d6))) (q (q (w 0xe841cf82d9033d 0x7fe01d809a833f 0x2132115ca3f08f5 0x10cc14089730166) (w 0x246a059c42f0856 0x1d9a11ec7850872 0x28a43ae425b8002 0x99e16c8b9084c3)) (q (w 0x9d609081310e15 0x2ca13bcbc719b9 0xa0408940b3887e 0x3400980f9019e) (w 0x10f421f84330166 0x45a059c4390002 0x2cc0008bdb081a 0xb4c58540cf8872))))) (q (q (q (q (w 0x263444482db07ee 0x1bfc2f283c90bba 0xd543e487350ece 0x400c840d019e) (w 0x1dfa067c4390166 0x21b456340f9950e 0x6429c829f069a 0x1ef410c81178002)) (q (w 0x9bc3b98261144a 0x319c3df859b1246 0x64389875d0dea 0x2742130c00117b6) (w 0x16f4504875504de 0x17742ef82191076 0x400c8ac7022e 0x84c0208050822f))) (q (q (w 0x1b1c49786fc8083 0x9d40008bdb022e 0x2544f28041195a 0x319c2cd859d1246) (w 0x10fc21e80b304c2 0x10dc219842b085e 0xd5407c40518872 0x248c13a80cf0fce)) (q (w 0x2f6c00c840d18ce 0x10f405982610002 0x10cc215842f087e 0x1460288439086e) (w 0x6fa04ac0810211 0x2b1a059c4390316 0x63422640cf8b82 0x4262e080a281f3)))) (q (q (q (w 0x168c03680810789 0x170450d86cc822f 0x62e4c0881301ce 0x269c00288e112ed) (w 0x7c2b3809484c3 0x41204ac2070426 0x204a082c3450ace 0x2db436b427591d2)) (q (w 0x29842df86c70d9e 0x6545604105820a 0x7562d1845903aa 0xb640bb899710c1) (w 0x2b1c2e08275020a 0x7a082c2770002 0xa3c0db81c314b6 0x20ec409800512ee))) (q (q (w 0x4142ee85c103aa 0x2545e08bdb158e 0x6fc2a7859913ca 0x421b82770872) (w 0x24fc130409580a2 0xe242ee88e307ea 0x2040a280a301ce 0x6fc22c814d003e)) (q (w 0x324421b82770872 0x241c0b141458002 0x170416c8274829b 0x25cc5ed8ac710c2) (w 0x7560df8277077e 0x41402181750795 0x8dc05a8393059e 0xb641d2834d0a72)))))) (q (q (q (q (q (w 0x177c2e0885d04ea 0x10e0008929158e 0x2f6c0738a1714c1 0x13ac0a681d50086) (w 0x6fc0a2861d0442 0x13540008c911252 0x10e421b80950b3e 0x25ac2ee404380a2)) (q (w 0x1d745d38768812b 0x177c42e8001012a 0x12640c18614820b 0xb42908bef05a2) (w 0x1d9c3f383c904de 0x16f442e81050f7a 0xb6000897b0bbe 0x4341fc833902b5))) (q (q (w 0x1c241aa8105011e 0xb4389871d0e3e 0x264437d402d8002 0x1bfc1aa808f1306) (w 0xb437a86eb0e02 0x10dc0218277037e 0x2f0421c800117b6 0xce4265402d92d2)) (q (w 0x1d541aa8313131a 0x1dcc3be870b1676 0x6fc4b4802d0dda 0x10c13b80010872) (w 0x1dda016cbc1086e 0xe941df82d917ea 0x2cc42e800513f2 0x1c2c52383550bbe)))) (q (q (q (w 0x9dc37687730efa 0x2f6c0df8043086e 0xb45e084390002 0x2b1c04a8a60811f) (w 0x10dc13b8b1702ee 0x10e40008bc117b6 0x1c2411189ac8167 0x4141e680890e3e)) (q (w 0x10dc13b81bf0166 0x10e40008bc117b6 0x4160bb8b868167 0x26042d587e7162e) (w 0x45e08bdb0fc2 0x254563410d8872 0x23c08680b30dd6 0x45e08bdb005a))) (q (q (w 0x10e4021843704ee 0x27e446f875c805b 0x159c2c083bf170e 0x177441d81bf086e) (w 0x2f6c0ad85df10ba 0x2bcc04084390002 0x9dc0008bdb159e 0x27a2047c439086e)) (q (w 0x684002877707d6 0x1b3c1aa80e70712 0x2ce3b9877d0eaa 0x31f464f80f908bd) (w 0x1460ba80510b46 0x89c3af84950ec1 0x2b6a07cc8df043e 0x134c17f80f9170a))))) (q (q (q (q (w 0x7a4028845d17fa 0x214c418828d188e 0x6e40e0883b10ba 0x17742ef85e1036e) (w 0x2cc2d1815b1852 0x7f40d481ad011e 0x854103801f0102 0x9dc021802d0426)) (q (w 0x10dc21c81bf0002 0x1d640c6876280a3 0x14406880e7022a 0x23c0ba80b31522) (w 0x6ac0d6801f0102 0x81c10982150352 0x10e40df802d03fa 0x10c21b82770002))) (q (q (w 0x10e03f8932805b 0x1d72016c2a30059 0x2d3c00f40519902 0x22cc5fc806d011f) (w 0x2ce40985c10b46 0x57a07cc29f0059 0x2fe40738c7901fa 0x182086c0810032)) (q (w 0x129c4824145806e 0x9bc0008708829b 0x63631a803082b7 0x756005843915f9) (w 0x17ca0adc15b0dc9 0xc9c25842278a3e 0x2c243b142618642 0x9e607c844484eb)))) (q (q (q (w 0x2ba2156c06d1465 0x17dc0e542c589fe 0xb4e41185868397 0x188216fc9951225) (w 0xd4c5b7804b05ba 0xcec13082ed06b6 0xc144aa8451165a 0x19644e288dd1062)) (q (w 0x2cc416742dd9026 0x237446542ed93a6 0x1f4c52786f88607 0xc1e36c87b70f52) (w 0x2b8a184c64b0741 0x21400f430b81f2 0xc36547871e810b 0x25840b983450d91))) (q (q (w 0x1a9416c8a1082e7 0xd544fc83a512ca 0x1c44073841302fe 0x5cc21b84390e26) (w 0x1c3438a80010e12 0x204c325830d0a7e 0x1c420b9c71f0b56 0x103437283c914de)) (q (w 0x56c4a883bf061a 0x112a0adc71f02e6 0xa441d7417381f2 0x3e4224417382e6) (w 0xb3c01483b2861b 0x2b92014c43907a6 0x5b41154313841e 0xc5e10c853a8457))))))) (q (q (q (q (q (q (w 0x2552190ccf1145d 0x24da193c40f069e 0x9bc0a5433981ae 0x1d9c0ba86ff1466) (w 0x1b7c03982190002 0x52e3a78b850fc2 0x96414f81871351 0x2fe43f385df0b7a)) (q (w 0x1d9c06b8a3304de 0x6ac15743438002 0xd0c37f8281021e 0x1d3c36f80730296) (w 0x43e05a80b90432 0xf60b882810079 0x6bc37f82ad0135 0x43b382690426))) (q (q (w 0x43c01e81771332 0x8ec10c80b9016a 0x261c3e9410f8002 0x177c2de8259030e) (w 0x43b380d70c0e 0x181c13788648297 0x7f419041ab81ae 0xa040db82af0426)) (q (w 0x43c3a781750536 0x1fa42d385a0821f 0xa0640787e7053e 0x1d3c6038a170dbd) (w 0x169c08742818502 0xa0408c829f0fd2 0xcac3d7410f8fce 0x6b43e9882d030e)))) (q (q (q (w 0x13840fe829f177a 0x1cc14280010ece 0x1d3c0878a170dbe 0x80c49b410f82ea) (w 0x456a87668503 0x43e3a7810f0dfe 0x43e087829f02a1 0x2e4a156c08100d5)) (q (w 0x1df40a8802d0c7e 0xc8431487da8643 0x43c0a8802d0e9e 0xcae06b8c448643) (w 0x1b7c10180d7102d 0xd0e000876702ee 0x61c3be879b143a 0x43c01689870fa6))) (q (q (w 0x1c7400087670e9e 0xfac59b434b8546 0xb41a586ff06a3 0x1704247434b821e) (w 0x1c74093828f0c32 0x70c00087670546 0x1df43de834b0fb6 0x1f9c1a886ff0e9e)) (q (w 0xb419087e10b56 0x1df2016c151021e 0x43c3a787bd163e 0x10dc35b402d805a) (w 0x1e6c1a5c1750643 0xd6e415802c86a7 0x21441ad84270549 0x1f6a1adc10f005a))))) (q (q (q (q (w 0x1fbc4108c1b0296 0x1f243cc83430406 0x47c36f80010ece 0x10dc64c85e110a6) (w 0x5dc678816f0e3a 0x214c4f583968297 0x1f821a1cc990bc2 0x20ec0a582470c52)) (q (w 0x33c438e8c990bba 0x1bfc1ad817702de 0x1df43a7843706a6 0x160a016c02d021e) (w 0xfe2087c3eb0be6 0x196409589810152 0x15a4532414b9026 0x2d2c016424785ee))) (q (q (w 0xd6e0d38b5e86a7 0x2d2a1afc0f90c7d 0x3e42d2436581f2 0xd5c070846086f3) (w 0x1c7414e877c81c3 0x10dc3de81210262 0xd5c2f2825a86af 0x5443d788130b82)) (q (w 0xd4c1abc0f90872 0xb41ab8b5286a7 0x54414f835a8703 0x1bfc36f80d7131e) (w 0x59c224817502ee 0x13f428d83570f36 0x258a0b3c02d041e 0x14640b38445109a)))) (q (q (q (w 0xb43cd84fd041e 0x5441c8416786ae 0x1e6c206884d0fd2 0xe460b387e10fb6) (w 0xe4422481670209 0x83c5c0410586ae 0x59e16582c909fa 0xe464f18a990dbd)) (q (w 0xd5c1378481077e 0x2d321c9c3810fa6 0xe4437f439982ea 0xd5c08282c90732) (w 0xe4c3f343918f36 0x1bfc01681670fc2 0xd5c08282c90732 0x241c1c841678f36))) (q (q (w 0x1e6c08282c902ce 0xe46464848e82cf 0x1f8427e820f1169 0x112c50e87e70b56) (w 0x5441ab802d0f36 0xf5c29087ae805b 0x177c222885d077e 0xe041c8848f081a)) (q (w 0x35c0b7871d0fb6 0xd5c16483990dfe 0xf5c26243818f36 0xe043de8425088a) (w 0xb2c1648357005a 0xd4c082816702a2 0x10dc205402d84b6 0x5461df8a34820b)))))) (q (q (q (q (q (w 0xd3461d840d0c35 0x192c0ae85d90232 0x168440986ab101e 0x40a8875d0ffe) (w 0x59e4a78c4e82a3 0xf5c21c847f0062 0x33b4381425b8de2 0x1c04378802d0ca6)) (q (w 0xf441eb83bf04b6 0xfa12dc3d90df2 0x241412d86fd09f2 0x10e44c3403f8de2) (w 0x303c606403f807e 0x3a4400856b081e 0x15bc23381bb15f2 0x23743ff84d70d42))) (q (q (w 0x59a074c5ab138a 0x1b9c07486f51226 0xc7c37886f70dde 0x59a074c0010dd6) (w 0x1bc40748703109a 0x1c0437e86e90df6 0x11a45a985a509f6 0xf5c3788905007e)) (q (w 0x3a621c83bf07b2 0x5bc3638a550dc9 0x14fc26c4167929e 0x2e5c018894e84b7) (w 0x202c1a2853d0d8e 0xfc30e83bf0872 0x3a437c83d90e02 0xa7c38143538dfa)))) (q (q (q (w 0x1bf41df880b0a7e 0xd4c01683d90e02 0x12ca1abc0e90df2 0xee42dd84db037a) (w 0x150446e89c705aa 0x202c4e288f9048a 0xd5c37688491346 0x122c1a9802d08a2)) (q (w 0x1bbc37386fd0b56 0x241418f83bf0dee 0x1be401f86fb0de2 0x6f61ec870101d2) (w 0x149c111821f04e5 0x212435588b914f6 0x169c4a8853f0ffe 0xb42288a130e06))) (q (q (w 0x1be437886f70dce 0x13f400f421f8e02 0xebc0b786e4848b 0x1642139c40d0832) (w 0x225216ac7010b4e 0xb54375827304da 0x20042b58a7b0002 0x241418f86ef0dce)) (q (w 0x1aac35083bf0de2 0xfc37d85a70ffe 0xf6438080e90df2 0xb561ad851a84e7) (w 0x1bd40188167075d 0x9cc29e8167972e 0x87c30e84390e06 0x1bec07481bd0dda))))) (q (q (q (q (w 0xf5c3788905007e 0x184a139c3bf07b2 0x2040c3806b0e0e 0x70c000816f0dd6) (w 0x1a7c1d784fd0dd2 0x1bb410f8273109a 0x1bec48283d7077e 0x3a437c803f0c3a)) (q (w 0xa7c37881bd07b2 0x1ba403b8870843f 0x437581fd041e 0x9cc46a851c84e7) (w 0x15ac01784890d8e 0x200435086ab04d2 0x3a437c83bf0ffe 0x87c38185a7037a))) (q (q (w 0xb20dec3d90e02 0x6f429e853f02ce 0x3a430e821f0e06 0xf64380803f0df6) (w 0x2e5c539403f8872 0x10e429e853f005a 0x59e30e8701007e 0x169c01f84390d45)) (q (w 0x1fe438181670e02 0x6320dec6b902cf 0xbfc07a8b07017e 0x18e419d80010b4a) (w 0xb445cc82d700ea 0xfc49a80d10fda 0x1b1a10fc0310872 0x17cc225821f02ee)))) (q (q (q (w 0xfc21c81bd01de 0x1fb401840ef82ce 0x244c4c38a3a82cf 0xecc1c28167152e) (w 0x1b1a0b3c439088a 0x1c042d3817714d6 0x1b9437a80310a9a 0x59c17087411226)) (q (w 0x1c0c21c84450896 0x3be378803f01de 0x10e422284250061 0x1ba20b3c03f01de) (w 0x3442d284fd00c6 0x1bec54b82d10dea 0x10940b3884d0586 0x1bc401f8439088a))) (q (q (w 0x150444a406381de 0x1c0413081df0486 0x15ec23684b10a56 0x14f440288dd1172) (w 0x25fc4bc86570caa 0x18c1db834d07e6 0xb0c37d8451060a 0x1b9c54b82d105f6)) (q (w 0x103437c802d0dde 0x111421286f5109a 0x3bc378803f0872 0x10e407785cf02ce) (w 0x10e44754063807e 0x98a0dec0ef007e 0xfc07786f10872 0x18e0b381bd00c6)))))))) (q (q (q (q (q (w 0xd62077c4510add 0x10e44f1416780c6 0x59c363403f807e 0xb14016403f807e) (w 0x196032809682cf 0x1b3204bca830059 0x1d437041bd80ea 0xafc15d827a843f)) (q (w 0x98607c89b48487 0xd5437a83c90f7d 0x6aa131c3a3074a 0x6ae08f826f135e) (w 0x5ec2e3812d0265 0x306c0c281e30372 0x2f540e187910f8a 0x4b6000801f0512))) (q (q (w 0x6aa099c0370fb1 0x2fc406b85df0b7a 0x43b1816f0e32 0x95a0d5c7910f8a) (w 0x61c16c81e390d2 0x6406e86c10f9e 0x6ac2258173077e 0x1e4c000876304de)) (q (w 0x7437d417381f2 0x169c66980f902e6 0x7843bc8133119e 0x1f7200ec7d90f26) (w 0xa7c3ef85a7006e 0x4b200ec7d9003a 0xd0c4548a3304d6 0x1b6c20d808101ae)))) (q (q (q (w 0x5bc0bb86fb0e32 0x43b181e102ea 0xa7c3bc87910f8a 0x7428385a90fbe) (w 0x25dc3ef80f9143a 0x1e4c00e85070b52 0x1094219832c803b 0x85c4df412d881a)) (q (w 0x1b3c03b812c8267 0xc3442682fd0266 0x1dbc07c80050896 0x1dbc50e801d0386) (w 0xa7c07c801d0386 0x1e8c2d3879e825b 0x85411982ae8267 0x84c04941738d62))) (q (q (w 0xabc0d5c0370127 0xa9c139c12d02e6 0x35428e83328587 0x5cc13985790586) (w 0x25b428d4173825a 0x9ce35882150362 0x5ce09681730506 0x5cc157812d0355)) (q (w 0x4b40b982af0852 0x146c2d1844a82e7 0x5cc10a82af0362 0x44ea80188357) (w 0xb0e63386b08363 0xb1637185a90db9 0x614112821d118d 0x1d92112c25704aa))))) (q (q (q (w 0xb5e000876b0b52 0x4b40b981ab0585 0x1e8c2d48796825b 0x6ae2d4802282e7) (w 0x2f6c161c0d7007d 0x1f5c1018bdc85fb 0x6ae0d580730fca 0xa7c048c0910045)) (q (w 0x1da2186c12d02ee 0xcb600087650b56 0x2c40a7837d068d 0x60446380c50236) (w 0x6ec0bd8a3304d6 0x175c45481850bbe 0x1cc06b81610bba 0xefc30889068163))) (q (q (w 0x92c112802d02c6 0x177c2ea85bd0162 0x35c03981611152 0x1c2c3678aa919a6) (w 0x5bc0bb85a90dda 0x1db4651800502ea 0xc345ea87750ede 0x7140e1817b0002)) (w 0x58c12d003a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,10552542032736339812366),(2,1117024661466521658),(3,1338782651207984607975840436797446),(12,14362787926),(14,1053913238418612267),(15,1425454),(17,16107184240),(19,1080966727188471920),(20,616567590331025117058237530306),(21,8929224050653896237191),(22,1982578),(23,16174743697),(24,133605495619799),(26,8855279414832968810608),(27,2040049),(28,19194404878),(30,84122707067025),(31,14429650968),(32,7822338328240200056977),(33,2028466291749516060052333485219850),(34,463918595341410326),(39,1080983769819512859),(40,981886985562406939),(41,981870491076804751),(42,981884784526180375),(44,1094495120404078731),(47,1135043458022514746),(48,1135039057962737692),(49,132505580797976),(50,923325895078453390),(53,981870484633501710),(55,75263528319747411435331713),(56,10552618593928863784974),(60,138549270642703),(66,79724190687278),(68,1117024659453255708),(69,8781713157805590659276),(71,130857521233966),(72,138554572406913),(73,1135039059372277889),(74,1292596318933803034),(75,1017933926738837618),(78,8634076146022420430995),(79,9150566894760553275417),(80,9187478457788816138385),(81,1288149352678916110),(85,282270278373146871828672757766),(87,1094498968694907027),(88,1080992562086797355),(89,128108070961174),(93,1094506113641406611),(95,133605830647955),(97,64987511238522682488291475),(99,9150688564529132617882),(100,594277110037081025294103306327),(102,16712081523),(103,1932164099392897046),(105,481935193411117070),(106,15906717917),(109,138554573168861),(112,104584702257691367991099411),(116,1040450825363849240),(118,12618090917005437362198),(119,109412398879118454434881627),(121,9866182799),(123,139104932765880),(124,2072799),(126,819740900195745819),(127,131952133808240),(128,1135035763588563019),(129,32438948700182),(130,120410617757850),(132,1932164099392897038),(133,4503229787095153388458319786729618),(134,10552519512540589555759),(135,623997044361412275064269938841),(136,65289927079803932852248712),(139,122607359049743),(145,1288129559791099958),(146,76171182144862937690120394),(150,1053930282392346667),(153,138555109695617),(155,9335137999664885547226),(160,199027308986435),(161,1080983767806246939),(162,1135044005765062684),(163,107214867234971),(164,129205167054863),(165,70374851690515),(166,8892389116998349152450),(168,36057905843616694573881031557210382358),(169,129205167054990),(170,216198623455789070),(171,923324245609709713),(173,9150287690829002579996),(177,139104933011672),(178,999905780441489553),(179,1058472919313989746),(185,138554572824705),(191,4722929496052166516823),(192,1819509228529090594),(197,819734305609277466),(198,1094496219915960474),(199,1324114368627269638),(200,73148203427459771806204050),(201,122058811089049),(203,26297162157928486757777430),(205,76171108353380844201148551),(206,40686628233238),(207,12618608874393092939858),(208,463918595878346769),(213,623994323835091804797689577489),(216,14496825430),(222,100065222246415),(223,1753174),(227,1062978719843836079),(228,163425616307353245215308726278),(229,14905446625006609326090),(232,1058470171944280203),(234,1094501167717859475),(235,8966176086146227085451),(241,26599578080273431238328342),(242,73450914502215694894686402),(255,792721505079378055),(256,117659959304215),(258,986406530055585971),(264,1085463728873414798),(271,136349106503695),(272,16980517099),(275,9298280541962477576307),(276,8892402622298129170577),(277,999917327796641937),(278,16174686254),(280,70374851567630),(281,1135039612953796793),(286,14497112150),(288,38690090862199362336251929),(289,129205704024239),(290,16175194158),(291,277330306792439746886575341625),(294,76171182126839188633288751),(301,563016481593237611),(302,101166815117457),(303,1139543212648063082),(304,16980517039),(305,846825948315481241548315213846),(307,108203325485551235583762519),(313,9298276026815897403521),(314,8634112154473641828406),(315,119859250954267),(316,16980345048),(317,1058470170803527855),(319,121510666264714),(320,508932599234871313),(328,1139532216323989698),(342,981870484633542698),(346,2028471242300489109506482273075206),(352,12349464721),(353,118207700983831),(354,1135039057157431312),(355,819740904289173527),(361,601709890642776143012215996550),(362,8892402628894662197423),(363,138554572283958),(366,21269980674613375845249318367881609230),(367,8191349784654233411729),(371,117661167575174),(372,126457260597382),(374,8966176092743431454914),(376,108816532174566936611143718),(377,1121523864255873208),(378,76171477274744367986376824),(382,100065759125527),(385,8620910519466650026356694646865990),(387,4908912642396128577608841161277487),(388,1932092624492707862),(389,139101241286801),(393,16175136943),(395,133605831098419),(396,119860459298954),(397,8634076146023963771018),(398,128657491845258),(400,120409543671961),(401,1071953480082866191),(402,708166386865478340437516607502),(403,4722929491653046231125),(405,2029358046731238055953),(406,136355549028406),(409,138554572742785),(410,136905574138083),(411,1540279456910983183),(412,2029358046731506491409),(417,16616688732438838669024236502295650318),(420,16174669994),(421,14698430617),(424,16711925913),(430,12470404365078758055954),(431,2072733),(432,12470512453668838203410),(434,16980467887),(441,981902380739747986),(442,9335169525956754808922),(443,1135043460169998426),(444,2072814),(451,138554908754131),(452,70370489188366),(454,111829881547431942942285874),(455,465522895143708307142464802077541291606022),(459,2176931999321182937105),(461,122060287484049),(462,8965959893568273334406),(467,9187577560622870315190),(469,626472622134709645861667168395),(470,73148535482367746623684765),(472,102264245534735),(474,999917878962053270),(476,15052993570294320398402),(477,601709589444483044662576472214),(487,1094495670428688586),(489,1121515618656944322),(490,96767761850510),(494,75264192524140601371189414),(496,1139547611231699154),(497,1094503917638443174),(498,990912328974688403),(504,1139544312495554773),(506,1974503),(509,9335174031210683580598),(512,1071985919098724522),(538,16175128752),(553,194620672491619),(555,194621209395299),(557,8929291606847599067341),(558,16242229475),(562,72544035498877165318299690),(563,576520133112717354),(568,8597218688323234226386),(570,131407344902371),(573,118211191783584),(575,73450914547251691101159618),(576,544997684231733304),(584,1621357445551800392),(585,1621361844068098120),(591,16711540896),(592,73450766923757856256327884),(598,1135043455203942416),(599,1035949974515802259),(604,131407546204387),(606,1135043461848514611),(607,576509136654090295),(610,76473487368719694414119116),(612,8670992143371883397274),(620,68727262290027),(623,11745362073),(625,131953609588753),(626,136904903041251),(627,32644945066118975328665614),(631,4722884453457749278807),(633,122060556402845),(634,9150548933144977547322),(635,15503909039),(646,16711418001),(648,132506990485680),(649,118210788794518),(650,463919145969434638),(660,69520097519281709098131498),(673,58829979476015),(674,8191327205076532150286),(675,32438411829262),(676,86447346507247450219020379),(677,9298194958722458984569),(682,1139547061408899277),(683,9335169527061367455956),(687,100065222729782),(688,14899937437),(690,16711418009),(691,136355549151361),(696,8486322008206566809616),(707,1058448728716075162),(708,14315123807345938284561),(710,9150666026735557943323),(714,1085495615113519274),(720,3539072),(727,14351864145614343323654),(728,16912957601),(729,14499438098204019736582),(731,14942159955973048975366),(732,15089733908562725388294),(733,1842027226665943074),(734,3449143),(735,1117024658647949328),(736,3514655),(737,3547451),(739,1747451634491162658),(740,9298276032309361516649),(741,1805998429646979106),(746,3449113),(753,8966176093294126874824),(754,157236001693722),(755,1801510777770672240),(757,3187043),(762,157233854144537),(766,211692274780913678),(768,3547439),(770,13355960682153648021546),(772,1139547609822150801),(773,16624574905800796888285198),(775,3547447),(778,1089998668676251814),(781,1711436585998639196),(782,15705358563),(788,16175161566),(790,136355885244595),(792,124804368777350),(793,1288079527045947421),(794,1094495120404332698),(795,130307027828941),(798,3187027),(800,12507189738243388162054),(801,70374851567638),(803,119311374540934),(805,3514711),(808,16711868576),(812,3514715),(815,1035908187906162790),(816,576511335945879578),(817,1080944184179867760),(818,1116972981198831736),(821,2029353540382831616014),(823,102264245985338),(824,1094503917571096746),(828,1053922586415644778),(832,1121529363022151864),(833,10552618574138192035887),(835,131956831551590),(839,4612203994514123972650),(840,886437914690078155915361919023),(841,69823509818040105039192202),(843,3416435),(844,11437499272096353927190),(846,15906463915),(851,14942272563556993163270),(852,4722776358269995270214),(854,73148203431966121018425546),(855,7708172398800220013494626989596701),(856,138555110064257),(858,73148535482366097423524041),(860,16711909591),(861,1288131758479073302),(862,8855473083357954695207),(864,16175128798),(866,8966117539901095518355),(913,157236001693710),(926,1094502817254269082),(928,121509458231453),(930,138548129792015),(931,9003105606939157643476),(933,7158178969948368552070),(936,15772344495),(1014,1094495120471548102),(1015,1360149213027319825),(1017,157236270161942),(1019,1094503917638443206),(1022,1035947773545725979),(1023,3383424),(1026,3481959),(1027,4722884455657577693222),(1029,544999334170386520),(1031,3547423),(1033,3506304),(1034,2351232),(1037,1139543209359646895),(1038,122060287959235),(1039,157236270161934),(1041,8965991420966902775942),(1046,1121523864993988761),(1047,963850593868234838),(1048,3481935),(1050,3514703),(1051,15532703475857474396182),(1052,3948017612971301003293),(1053,3416379),(1054,2580767),(1055,981864992377716826),(1058,837749804301860922),(1060,3440768),(1062,139103053611202),(1064,16980336800),(1065,3481903),(1066,122060556427459),(1069,1292563883072208918),(1070,3449175),(1073,133605831188693),(1075,1292563332980850710),(1077,819735405792378934),(1079,4722830383870988599310),(1080,4722830383871055749134),(1081,3416445),(1082,3800425643781877055505),(1083,14315123807345938333762),(1084,1949911),(1085,136903694680231),(1086,8781708627814328426662),(1087,122060220686486),(1088,16712081454),(1089,2176963526167573512214),(1090,1139547611231699122),(1091,1094504467595583658),(1092,3416411),(1095,1288079527045980215),(1099,1135039057694302232),(1100,136904768676024),(1101,16711614617),(1103,14429716633),(1105,8191345281055344517259),(1107,8781492448984833335435),(1108,216198623187353614),(1111,1035930179346415643),(1112,767614104159522502347782799374),(1113,8590114830),(1116,3449203),(1117,35063091929836598069747738),(1119,132507124572336),(1120,8486484158686758821927),(1121,16040878255),(1122,252231818252861462),(1123,264949393987766175309473398790),(1126,1080966175620202523),(1127,9150639005139001606187),(1128,13208332681419566800943),(1129,1071985919098314891),(1132,122060220399769),(1133,8191345281055680061587),(1134,3481963),(1137,3416427),(1138,1071952929722867854),(1139,122060489121946),(1140,1117024664419311718),(1148,3449191),(1149,599233709365912283561411625098),(1150,995415928736506050),(1152,8191340775257029165206),(1154,119311441690818),(1155,136903761952962),(1156,94909310753744476157894682),(1157,14429659281),(1160,9298280542513307254996),(1161,121510733349058),(1162,16712106200),(1165,122060287795286),(1166,12349341745),(1167,247607957310063223078939344902),(1168,247615514018863101733507317766),(1170,72846562281881119854297248),(1171,131956026245210),(1172,133603750527158),(1173,1094477526070542490),(1174,139104060383445),(1176,1121518366697734304),(1177,2028466291749516060052333485178886),(1178,8966117539351138853014),(1180,8966135555399117086874),(1181,999917328870744214),(1182,819750799357165583),(1185,999919527894032538),(1186,98416760938634),(1189,238050106269721),(1190,1121518366026367133),(1191,14899970193),(1192,563016481593032760),(1194,576519582350270546),(1195,8633918497494601515146),(1196,157783878352922),(1197,391845605993062425),(1199,252231819058135054),(1201,138554371817693),(1202,576524531696156754),(1203,569508639837186475852587991087),(1204,16980582641),(1207,19193315345),(1209,119310703411353),(1211,1117024664687747178),(1213,157234122432534),(1214,8590319642),(1216,8590147606),(1217,1558304301049856059),(1218,130857387704518),(1219,15772475614),(1220,1094477525197996179),(1221,31131869222130632009891854),(1223,8590114833),(1228,12349341841),(1234,576517383058546710),(1235,1117024663614005338),(1237,576491542320398358),(1240,999917878962176135),(1242,16175055023),(1243,132507124957351),(1244,15637807264),(1245,133605831155925),(1249,8486466127797655748697),(1250,3473536),(1254,1121527164602958040),(1255,9150638968851158327395),(1256,1396163716999209010),(1259,1139547611231781084),(1260,114852675792885822756905011),(1261,71939720181062681064751242),(1265,14899937425),(1266,16175169759),(1267,123623216985055448723996682),(1270,16175169767),(1275,9298276039463033012434),(1276,12618090910408166268950),(1280,1794205),(1281,15772401710),(1282,70372704010266),(1283,599233709365916789913845137612),(1285,999905780642848921),(1291,1253521),(1292,1049435480939176076),(1293,19193348113),(1294,1139547609822150816),(1296,76171292834334579537576138),(1297,1932103070188789786),(1301,40686628061198),(1302,601707171482019217629267410998),(1304,2028456387322249135360833805762570),(1305,252231819058159630),(1306,4722911482202137485337),(1307,1558314197728321565),(1309,1135039612953878729),(1310,122060555919505),(1317,136905573990561),(1318,563008783400542222),(1320,136903896260813),(1321,981863892194385942),(1323,9335151511563212128460),(1325,127005405601962),(1327,1558314196654506013),(1328,131953610326070),(1329,157236269916174),(1332,8590147601),(1335,14765719767),(1338,8191340776356541169818),(1339,873796744135131270),(1340,107212048482320),(1342,14899970205),(1343,8486502191235264069766),(1345,1094498968963571890),(1346,73450582456316567458594962),(1349,8929066404873044705419),(1351,68727597850716),(1352,3947868970543292301326),(1354,71939757254709658328088714),(1357,132507124957329),(1358,76171477315286115515269330),(1360,73450951463264434129682626),(1361,1094504467595583690),(1362,1085496717980950733),(1364,8855274904080005603375),(1365,15973703895),(1367,1071983720075436198),(1368,1085498367650685073),(1369,8929066404872709161106),(1370,111829918476942290041921591),(1371,576524531696025650),(1372,11437499272096421175334),(1373,1085496715900305582),(1374,16443654365),(1375,71032730830600308289519770),(1377,8523382168583801094294),(1379,1288149352678916118),(1382,7505115550093248009750285254524978),(1383,8590319638),(1384,133055068422323),(1385,129207314784410),(1387,116010960470195),(1388,1540279456911474743),(1390,9298240007917839073450),(1392,1135043461848514738),(1398,130854300278954),(1399,101716571013262),(1400,9003105614084372316335),(1401,131953878761530),(1402,8818512056613516525702),(1407,8670987648018593210506),(1408,576519582752784426),(1411,16175194339),(1419,16711549088),(1420,67103352950441142543122578),(1421,96218677125255),(1422,123323642009942486707617830),(1427,1071985366658392239),(1430,1558304301117038618),(1434,8043744303020015943879),(1437,9150422813659485626426),(1438,9150548930945954291766),(1441,68727060914268),(1445,15772401839),(1447,130857521504398),(1449,15503966383),(1450,819740898048262171),(1451,14698152093),(1453,70374851321870),(1454,13208386729564038815782),(1455,8781704123664945242278),(1457,13208337187767973240879),(1458,1135033558256771143),(1461,136349106503793),(1462,576510784042360857),(1463,1630361895557619754),(1464,15503941807),(1465,16174997679),(1466,819740354534367366),(1468,120960977551514),(1472,8892402616801242398896),(1473,995414829090488477),(1476,138548129792113),(1477,9298249016208954138736),(1478,9150566931049000927325),(1479,9150404784419448447030),(1481,981870487854866479),(1483,1099011914909573335),(1484,1094495120471548039),(1487,1932092074401251350),(1488,8670969634171383144587),(1491,103367622207080622914215958),(1492,1058470170803429546),(1493,16712081568),(1501,129208119943343),(1502,138555177189607),(1503,12349472921),(1504,1441945),(1505,11437499272096421175318),(1506,70373710807054),(1507,119857236893723),(1510,1139547611231748280),(1512,9335174031210683621558),(1513,117657945169943),(1514,8633913996085943459883),(1517,117659959230487),(1520,9150620988537844391975),(1522,1094495120403939478),(1523,1094502817254269129),(1525,183623408468015),(1528,1288061932712206361),(1530,16711999704),(1532,19193520150),(1536,103371644061172647422779414),(1539,157233317101585),(1546,8966117539901095764115),(1554,981870489264152590),(1556,265735469504053262),(1557,1396207697397170198),(1559,122060555886737),(1560,136905372663961),(1561,792729753094307879),(1562,139103120367769),(1565,120960977617050),(1566,576523978181894170),(1567,157236001693713),(1569,157236001693743),(1572,1071953479478657070),(1576,74055672641000129959452838),(1582,188030850195478),(1583,10552618574135507476494),(1584,1080943082922696719),(1586,16712106073),(1587,16711876768),(1593,1080995317913796655),(1596,981902378725490711),(1598,130857454854339),(1602,166029410197518),(1609,75264598465117808737321139),(1610,108203104088588605979025455),(1611,1558366974286454813),(1612,157234122432526),(1620,837755302261776400),(1622,136355549151352),(1623,1080990361923018823),(1624,1117012566838542363),(1626,1450030),(1632,15503966254),(1640,86446682568592477694132326),(1644,9298240006267967332527),(1657,16175054894),(1662,12349464736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c062c6c10eed 0x5842ef85bd04ae 0x17c039826f01f2 0xdc37686cf119e) (w 0x70c0f0817502ee 0x53e058812d003a 0xfd45f085a70fad 0x95c0c3829f006e)) (q (w 0x16f40a780b10002 0x61603981610bbe 0x18745f084bd04b1 0x177c2de800107ea) (w 0x896058807302c2 0x2f843ea845105e1 0x89401683f50002 0x5842ef88f90a0e))) (q (q (w 0x19f4058826f00e6 0x740dd826b0b76 0x179a112c17b030a 0x9bc28382250b0a) (w 0x6ec13585cb0162 0xdc0c2817b003a 0xacc5f5417b8162 0xa7c3e641858562)) (q (w 0xdc3e542258b4e 0x53c058817b044a 0x89601b80b082f7 0x5d438185a70e01) (w 0x9ae0ba803e8497 0x5ec112829f0495 0x12b20bdc14f025a 0x5ec14f8177006e)))) (q (q (q (w 0x53e058812d029e 0x1da42d3829f0ed5 0x1d540bdc001006e 0x35c13542258002) (w 0x8940a780e70032 0x740e1812d0162 0x169c3b4401d8002 0xb0c00c40b18ed6)) (q (w 0x17ec2de89d104aa 0x4b6000807303ce 0x1bf20a7c3970b7d 0x4b403982031466) (w 0x48c14f8754825b 0x28cc05841c38002 0x4256824b00e6 0x4b4162425582ee))) (q (q (w 0x5dc12a803705ae 0x10bc020412d82ea 0x16a43e840418892 0x9417342558fae) (w 0xf9c2418025836a 0xccc6498bf5093a 0x39c30581830d62 0xb5c10c80010032)) (q (w 0xf645fa42f18102 0x1ac45de82f10d62 0xc3603982c485e3 0x2efc0bb82fd0c16) (w 0xb5c0008333055e 0xb5c1788255030e 0xbc62d28219003a 0xd1e5e684e507c1))))) (q (q (q (q (w 0x16fc145883d180d 0xd1c1a9c0050b1a 0x86400e81770552 0x8dc06082390546) (w 0xd4a1abc001053e 0xfc41ab8b170082 0xa8c11b82390026 0x7400082f1053e)) (q (w 0x53c00242f18432 0x30410983470112 0xa7c15182370472 0xa9c0fe801d0002) (w 0x2f6c0aa414f85e2 0xfac1a9c00100e6 0xb143588c6707b2 0x7f4155814f0426))) (q (q (w 0x15f20a7c01d05e2 0xa9c0d68bbd18a2 0x2c5c2208bf4854f 0x262c0c18255054e) (w 0xb5c07380810c16 0x10e407c80190d62 0x74000814f0b46 0xa9e01b814f8432)) (q (w 0x27dc43189bb0899 0x8dc15280c102de 0xaae1fa861d0002 0x9bc0398be10bf9) (w 0x92c0bd84ad01ae 0x4b60008177025a 0x257a058c0010161 0xabc134808105fa)))) (q (q (q (w 0x2f040588001025a 0x86400e82ab025b 0x5ee153814f07ea 0xfd40bd812d0471) (w 0x86400e8001054e 0x4b60a78215029e 0x14a20bdc4251875 0x128c1f642a79316)) (q (w 0x112428e817503aa 0x166c2cc8553088a 0x3e421a861d0a6a 0x30405c821512d2) (w 0x414f8239046e 0xb2096c12d029e 0x1cc335414f95c2 0x92c05884ad030e))) (q (q (w 0x7458b824b806e 0x16f417e82568557 0x2f0403b81eb0bf6 0xaac05884ad030e) (w 0x412582af04d2 0x169c3ea424b803a 0xbc61fa82ab8fae 0x1cc2a34357806e)) (q (w 0x92e125835686b3 0xabc5d5823304e5 0x92e10a824b02ee 0x9ce3ef85a70fb9) (w 0x5721abc53b0059 0x20e43b7435b812a 0x1e4c3c4870f053e 0x4242ff437d8496)))))) (q (q (q (q (q (w 0xdf4288884c8213 0x854206842501aa 0x1dda06ac24b0546 0xc14273818707ea) (w 0x1de43aa87730102 0x74156801d0002 0x167c26a82a3053e 0x892156c24b01aa)) (q (w 0x61c460876301a6 0x2e4c3bb40d38002 0x4240f580d30f9e 0x742ab853b069a) (w 0x27b430e8969025a 0xa8c15685990102 0x34e12580d5053e 0x9dc03585450ef1))) (q (q (w 0x24b408481eb1182 0x16644f6808101a6 0x3e400e8001055a 0x1ae12582a3053e) (w 0x170403185f50385 0x7ac2fe85ff17b6 0xc92069c1750002 0x22ba06ac5f5007e)) (q (w 0x314084cc290d82 0x18e07c806301ae 0x6d41378033020d 0x12643bf86ed09ea) (w 0x645ed85290212 0x3542ef85d500c6 0x3e44b48001030e 0x1c22019c183042a)))) (q (q (q (w 0xcc11286cd06b2 0x5dc154808101a6 0xa8c035885102ea 0x92c00e8001053e) (w 0x3e421288548067 0x1f7c2d487d880c7 0x246019809080d7 0x31625a850b01fd)) (q (w 0x2662011c2030045 0x1eea069c1770666 0x5dc28640d58b52 0xcc358809101ff) (w 0x221423a8bcc8123 0x7f40128614820f 0x960f581e70306 0xa3c145822316a9))) (q (q (w 0x19ba084c02d0002 0x20ec084877b129e 0xf9c2cd80250bf2 0x2fd4083857d07b2) (w 0xcc096801d0506 0x244151829f0b46 0x15c410186bc804b 0x1412083c1eb03ce)) (q (w 0x9601981e1004a 0x9424e803318e5 0x5dc1ac85be804b 0xdd2084c033003a) (w 0x8c2df4127824e 0x42409389771522 0xa7c00282a30112 0x8e01980250122))))) (q (q (q (q (w 0x100c22383830081 0xc144d3842500c6 0x237401180c505fe 0x424093828f0c2e) (w 0x944bb80050112 0x74048829f0546 0x8e04085a30066 0xf6448d402586f2)) (q (w 0x3e430440918032 0x22142a78334818b 0x10dc101824c8213 0x7443c85a506a6) (w 0x5dc0b782c50046 0x8e019802502ea 0x94096cb170d61 0x6c20dac0230066))) (q (q (w 0x1c0c0d8c0e707d6 0xb14186833902aa 0xb5c358801d01a6 0x7f40118033004a) (w 0x6c437e41c3836a 0xb14186833902aa 0x740e185a901a6 0xcc01282d70d62)) (q (w 0x760da81fd0046 0x8e3bd85a90f01 0x37416c8355032d 0x88c0c387890122) (w 0x5cc016878f00c6 0x2aec29d85a309fe 0x7843b78237152a 0x4415e82bf003a)))) (q (q (q (w 0x43ac82bb0026 0x2eac14f8172804b 0x1f02012c6f1004a 0x24c157403381aa) (w 0x9450e40918666 0x9601b809101f2 0x20ec08f83430519 0x1c8c14f85dd0dda)) (q (w 0x225c00c80730406 0xfc36386e50dfa 0x437586ef0dee 0x9401b816f02ee) (w 0x34e4c3801c8127 0x35616280d70355 0x5560008aa912cd 0x6ae221859b1495))) (q (q (w 0x134417f80450d0d 0x11600e851f08ba 0x88c02281b7054d 0x55406a89d7005a) (w 0x45ed80190102 0xefc28a8306808b 0x16641fd86ad1496 0x2f6c02284b90976)) (q (w 0xa7c0b780010032 0xaa407b801d0102 0x24c06980d50356 0x1ae40128177006e) (w 0x24c06980d50356 0x16940128177006e 0xdc0bb800114c2 0x2fd406a4045804a))))))) (q (q (q (q (q (q (w 0x11407c844105ae 0x940bb80370126 0x1161fa86b0804b 0x91c462409381f2) (w 0xd3c1808be110ea 0x2e340908a5f07ee 0x43f587cb0e3e 0x1ac428383770162)) (q (w 0xaac5b1854b0556 0x217447c8c5d0126 0x12b42ee85df1112 0x640bb816f0006) (w 0x2c4000843917b6 0x9407c8081086e 0x9bc1e481e28007 0x7a2069c5a70e06))) (q (q (w 0x192430088050d22 0x124a06ac1870c9a 0x147c22b85eb0cea 0x252c33988d116c6) (w 0x1c0406a83a3078e 0x12a40c382d901a6 0x1ac428380b1003a 0x183c45840d38102)) (q (w 0x24c15540d58c02 0x10e45ed801901a6 0x9407c85a30002 0x61c02282aa8127) (w 0x11607c80250162 0x19341d282d905e1 0xb41aa804501aa 0xddc04080030126)))) (q (q (q (w 0x645ed86b10162 0x421c80f9086e 0x2f9c4894003804a 0x16ac37e40458062) (w 0x16ac12f87968127 0x34e254879f0266 0x35600e8003130d 0x18a20aacaa10059)) (q (w 0x9400e86b10006 0x24e04987008007 0x22a422b850f08dd 0x247c2e3807d0bd6) (w 0x7425481c10372 0x1e743e58223030e 0x23e4137828f0fc6 0x17742ef88c51076))) (q (q (w 0x220c10d817d17e2 0x354474832d030e 0x22414f8005024e 0x35c00180250546) (w 0x1f8a093c025065a 0x58410185df106e 0x16fc039832b01ae 0x23a40c3812702ee)) (q (w 0x24c06a8025065a 0x7401280030442 0x1ac418585668007 0x7600e80d30006) (w 0x2f02012c0f9130d 0x159400e8003042a 0x7a001c00302ea 0x2f4a00ec00304c2))))) (q (q (q (q (w 0x2545f840738586 0x1c4c3b986f504ee 0x7a049c0010eba 0x32d2069c00306ca) (w 0x22ec04940d58006 0x24e14f82a3178e 0x3cc1a68c33032d 0x22bc47d894305b2)) (q (w 0xc440ed835b0232 0x645ed86ad140e 0x34c14f82a30002 0xd440d5850302ee) (w 0x7c06a8b1701f2 0xa0c1bc80f70006 0x6ac35c802d0446 0x3ce2a780d5162e))) (q (q (w 0x3cc04986b90031 0x429e854f005a 0x2c5c07c83510356 0x2f1c1ad409381aa) (w 0x295c151802d08b6 0x6ac2cf896901a6 0x24c48a83d917b6 0xd4400080d5162e)) (q (w 0x2b5c084409381f2 0x41418093068e 0xb52049c0d3053e 0x26d42b340f389fa) (w 0x7c16080f90126 0x1042b340f78006 0x3dc154881b07e2 0x34c14f82a3057a)))) (q (q (q (w 0x3e4001801f0126 0x20ec18b828c8083 0x1cc08f815d0bba 0x2d4c30e82a30112) (w 0x2f0402080d301f2 0x354001801f0126 0x7c069829f01e6 0xd6a020c0d50006)) (q (w 0x740448073023e 0x3540498bc10546 0x157a020c041005a 0x743b2832d018a) (w 0x7600080410eb2 0x81c58b817715e5 0x744b48003003e 0x216c0b04041853e))) (q (q (w 0x2d7c03a818300e6 0x2f0436786ed04de 0x1dfc27e881b005e 0x1d541038041000a) (w 0x414f80d3003a 0x16c4002c003003e 0x4c45ab8376803b 0xa9457681b7051e)) (q (w 0x1ac410784fd055e 0x1402f8003003e 0x762ee883b003a 0x1ac2017c9b90a35) (w 0x14001801f0626 0x23e45ae814e8083 0xa4c15584890bbe 0x16540e7861d04e6)))))) (q (q (q (q (q (w 0x74001801f041e 0x1435880410932 0xddc4898b7880bf 0x4cc25b8b6f05fe) (w 0x258c5bc4089800a 0xbfc182851906ee 0x17c044846b0676 0x178441885dd11c6)) (q (w 0x2d3c03682ab0946 0x9cc14b81b709fa 0x83c24c8595039e 0xc00f80410d62) (w 0x25ba00ec005003a 0x2c416084ad00e6 0x7c358820f1782 0x22fc002801d0006))) (q (q (w 0x1435884fd041e 0xb200ec003003e 0xd2400f40418a6e 0x14096805f8006) (w 0x62049c2a90113 0x260c0d080331506 0xb410c853b069a 0x408f8095051a)) (q (w 0x95400e816f028a 0x20ec280806b1186 0x7c4b785dd1112 0xb1416b80730006) (w 0x17c044817502ee 0x14c14d4033800a 0x14c41b781f31506 0x160423881a7070e)))) (q (q (q (w 0x8c03783d91496 0x42d188c30066 0x17c044816f003a 0xc00f8093000a) (w 0xa9444c806e8067 0x24c01981f5034e 0x74001801f0002 0x296c002808902de)) (q (w 0x7c1038003003e 0x1404840338006 0xa9435c806e80a7 0x74000805302de) (w 0x14e0028003003e 0x1bc2c080450d01 0x40b7843f054a 0x5cc00e8003003e))) (q (q (w 0x33f402980050666 0x14001801f0666 0xde01b801c808b 0x256c0114045808a) (w 0xabc0b7806f00c2 0xcc0db8003003e 0xfac44b80010032 0xccc002801d008a)) (q (w 0x74002803707b2 0xc00f8207008a 0x1794002c8150007 0x20c1058cac803b) (w 0x25ba011c1fb03ea 0x14cc56e403390ce 0x18d453f89b505ea 0x34407387b10872))))) (q (q (q (q (w 0x1b8414e829f0066 0x68c0fb88a700ae 0x24ac3b480230306 0x8e004829b0432) (w 0xce5cb8205018d 0x1b84617822b0a91 0xc440985c1068a 0x168c3cf80330f7e)) (q (w 0xc27e87e31186 0xd0419e80428067 0x1efc18286a91166 0xb643ee87370f96) (w 0xd345cf40378006 0xeac00189f71026 0x39c16c80371272 0xa6c3ea80330f62))) (q (q (w 0x168c023892b0ed2 0x13f43f185011186 0x87c45940238046 0x1c0406b80031636) (w 0x81c5e040338ed2 0x208c4958033006f 0x8e3cf829b0046 0x2c01180010475)) (q (w 0xb7410583228067 0x1e74077858b0fc6 0x22e429387370f96 0xc1425882191092) (w 0xc4e288dd08a2 0x167c64b871e8087 0x2bd402187eb0542 0xe3425887b109aa)))) (q (q (q (w 0x3043cf8a77060a 0x204c32c80330cca 0x149c29e89c511ba 0x8c01687d508a2) (w 0xc10c88491172 0x11621b831a8087 0x3043ee80430f7e 0x1faa021c0330cca)) (q (w 0xf94206859d0b26 0x1b419d82d90f62 0x71c17f84d502a6 0x1aac021827b15fe) (w 0x1f5440987ff106a 0xcc332802308ba 0x454540338006 0x8e14d80230066))) (q (q (w 0xb2019c9890059 0xc459404383aa 0x198435589d8808f 0x105c00187ff140a) (w 0x15e001897c80a7 0xc3ec80c90fc9 0xbe107802e80bf 0x2592030c3c11241)) (q (w 0x1ae00183550a7e 0xb2037c12b01c1 0xdac0164083910e 0x24629a802c8113) (w 0xb2049c5390059 0x208c016409588b2 0x31e001856a8163 0xb2064c0030ad9)))))))) (q (q (q (q (q (q (q (w 0xdc401640d386ce 0x386001858e81ab 0x8e2077c0030b21 0x8d401640f38a3e) (w 0x42631a802c81ef 0x2442093c51f08b9 0x24e4016412d8a3e 0x5164fb802c8267)) (q (w 0x12fa0b9c0031355 0x2a74016417d8006 0x68628f8556832f 0x1ffa0d5c7f70059) (w 0xc2d041b18006 0x6e60018848836b 0x27120e0c0031025 0xc4aa41c38006))) (q (q (w 0x78e001824083ab 0x26020f3c8630059 0xc35741e98006 0x7de551802c83eb) (w 0xb2102c51f0d69 0x1d1c016420b8fda 0x88600184ee8437 0xb2112c9bb0059)) (q (w 0x2a1401642358d8a 0x8e61d3802c846f 0x2a2a11dca210059 0x28b401642418a3e) (w 0x92e28f8abc848f 0xb2126c003100d 0x178c016425595e2 0x9865cc802c84bf)))) (q (q (q (w 0xb2139c51f1715 0xc502405980b2 0xa3639e802c84f7 0x2f12147cbe50059) (w 0x2f4401642978006 0xa8e338802c8543 0x29a2153cc150059 0xc43842a98006)) (q (w 0xab60018ace8557 0x30f2161c003131d 0xc61242c58006 0xb5e23f802c85ab) (w 0x164a16ec51f1599 0xc32142f18006 0xae28f802a85eb 0xb205fc0bf0059))) (q (q (w 0xc43740318062 0xc1e1e7802c8603 0xb2186c4a10059 0xc52943119252) (w 0xc8e0018464862f 0x23ea192c51f0aa9 0x147c262432b8a3e 0xcce0018b6c865b)) (q (w 0x269219ac3e30059 0xc0bf43398006 0xd0e0018b5a82ff 0x119a1a3c0031601) (w 0xc1c443498006 0xd461ce802c869f 0xb21a9c51f1565 0x2ec01643598776))))) (q (q (q (q (w 0xd6e0018ab68177 0x62a0c8c51f0321 0x794016418b8006 0x6360c6802c83cb) (w 0x28d2059c0030165 0xc11843658006 0x75e0eb802c8463 0xb2057c0af0059)) (q (w 0xa401642ed85da 0x43e28f810e8053 0xb2169c2d30059 0x147c5684367926a) (w 0xc9e001832686d7 0xeb20a5c0030295 0xc0a8436f8a3e 0xb60b1802c8007))) (q (q (w 0x7020a8c2df185d 0x13f401740cf819e 0x105c51181c0805f 0xb7e044831a82c7) (w 0x1ca1b8c53d01dd 0x1d64148437582ea 0xa44547876a8523 0xa4620683d90ed2)) (q (w 0x1d8c12d83130ec9 0x382189c4890ed6 0xdde107851709aa 0xddc66c8bbb024d) (w 0x31c24483130a02 0x2e3c0d886a10d56 0x1da41df829f0ed6 0x228c435431387b2)))) (q (q (q (w 0x24f41a1875d07ca 0xd4a1bbc439129e 0x180408c87ef036e 0x13ec0da80570eca) (w 0x2c366801f10f2 0x241421c894f06ee 0xc4c14887090eb2 0x47408d800686fb)) (q (w 0x53413a8c070a4e 0x22e43b280c70912 0x202c13886a10b82 0x25440d881c10372) (w 0x5c14f876b171e 0xfc4a783770d9a 0x1c9421c890507b6 0x1c241df87590eae))) (q (q (w 0xc4c00f82910512 0xdf43b083d90ed2 0x10e41488448800f 0x1d540e085c10246) (w 0xc942714007800e 0xfac4b9830b0d9a 0x2f6a00bcbdb0eb2 0x1c00b411b87d6)) (q (w 0xa7c4bd8754802f 0x5c38481c10b82 0x30ec08c81e8802f 0x241c21183a1069a) (w 0x192c4fc875d0eb2 0x1c00c83bf0382 0x1d7208dc0070236 0x1d6430d84170642)))))) (q (q (q (q (q (w 0x1c245ed811d82ea 0x1da400381b10d56 0x53600b876b0236 0x1da45c780030dd5) (w 0x192c0a689f90236 0xefc00b876b0382 0x1da408e80070032 0x1dac0d886ab0236)) (q (w 0x1d92001c709002e 0x38415782150a12 0x1a8435580c702de 0x14fc4a881b104d2) (w 0x1b32003c003077e 0x1d7421b80a112de 0x7042e0864b13f2 0xf9c1f5801917b6))) (q (q (w 0x1d64003876907b2 0x1daa003c003077e 0xe001800706be 0x27e4003c85d0371) (w 0x2860ab8972802f 0x3643f9829d0ea9 0x46c50b86ea8237 0x1d7400c81c10b82)) (q (w 0xab208ec439086e 0x46c375414d97b6 0x11a08dc1c10b82 0x46c00c415797b6) (w 0x8ac22484270eba 0x1d6408e816d02ca 0x2f6c5c18a7c8237 0x55a08ec759008e)))) (q (q (q (w 0x1b3403a811d0872 0x46c366411d8236 0x1841f9421589c6 0xd5411080e50ed2) (w 0x196400c822700de 0x70423d85c10c96 0x109c02382eb0eba 0x103421987410862)) (q (w 0x46c0b7844d037a 0x1c943af8761042a 0x1aa030c0030eb2 0x43c334876908a6) (w 0x2f6c0bf89e702d2 0x3e421c876b0032 0x11a43ac87570e4a 0x286c097896f00c2))) (q (q (w 0x7042e0811b0d9a 0xdbc222410f8eba 0x25bc087819317b6 0x1d6408d86cd037a) (w 0x7042e080610006 0xc2224061842a 0x1860308437084e 0x6f2087c4270061)) (q (w 0x1d5440f817f8236 0x5b40328904842b 0x21ac366806d04c2 0x46409c8a1b02be) (w 0x1d6400c8089080e 0x18421b8427046a 0x5840c98bda80cb 0x10dc032839502fe))))) (q (q (q (q (w 0x143ac82150eba 0x4e65ed82c280cb 0x16220bfc0f91869 0x27942748763064e) (w 0x16bc224855f0eca 0x62c05280e5025e 0x6f40bf876b008e 0xf6c4b98019063e)) (q (w 0x1d5c392875f089a 0x2d5c3ae811b0d9a 0xd340a2417f8eb2 0x1d8c51d81d50c3a) (w 0xe3c1e083b8842b 0x39442e812f0b72 0x6e40c5833f014a 0xcd2052c2d9008e))) (q (q (w 0x1d8424b851b0346 0x1d7c3b48215014a 0x103436687570e4a 0x6f42d1875d05d6) (w 0x64c61884390032 0x10cc0308b570236 0x5fc3a083e9085a 0x46c36684e30eb2)) (q (w 0x11340878156814b 0x18408d811d037a 0x43c09c40a5814a 0x2940b486cd00c2) (w 0x29bc09c40e58236 0x46c366811d01ca 0x70a052c0a502d2 0x1dc15540e5900a)))) (q (q (q (w 0x43e1aa835a80ef 0xa3a08dc12100ad 0x8dc04b80bf0172 0x250c3ac8904817f) (w 0x24c208ec4390112 0x10940a282f30216 0x4cc2038943023a 0x22421c8759051a)) (q (w 0x187405f809701ee 0x241414a89428217 0x47604b80890872 0xc344358ba10215) (w 0xa3c4a183d304c2 0x3dc04484390eb2 0x98207bc0bf012e 0x42e09f8247023a))) (q (q (w 0x51208ec0bf0eb2 0x2240f380f7084a 0x42c20340f7823a 0x10e43ac80bf01ee) (w 0xb5c30e40bf8112 0x1d641de82e305ca 0x3de05f80890872 0x46407b80d103d1)) (q (w 0x3de21c8089080e 0x1b404089db0e75 0xba41ac8a2b08f2 0xbe41c582cf061e) (w 0xef41b3809305a2 0x21ac15380b7017a 0xbfc08c805b01ee 0x10e43ac8307080e))))))) (q (q (q (q (q (q (w 0x23f202dc0bf0112 0x1daa05ec05b0eb2 0x177443982f1084a 0x1c24267897b09aa) (w 0x2e840eb80590eaa 0x10341ff80b710d6 0xd9c068826100b6 0x1660448439017a)) (q (w 0x25ec2ee887301dd 0x67439d82d30eaa 0x29421287090ed6 0xc5453b80930a7a) (w 0x1d6402c810905fe 0x98402d840d0112 0xd9c068820b05a2 0x244a02cc439017a))) (q (q (w 0x2fc30e80ef85c2 0x1d6402d80bd0416 0x5442af405980b2 0x130c0c680b71632) (w 0x2c1c23c87650c3a 0x2f4105836700b2 0x10e404480bf00b6 0x1d641a540598eb2)) (q (w 0x78a02dc05917b6 0x9bc4a840bd8a7e 0x5e1df8016817f 0x4b207bcb9f0381) (w 0x7a084c2cb0936 0x80c03b410b838e 0x51c213885480ef 0x1e00383a0823b)))) (q (q (q (w 0xaba096c8cd03d1 0x19041b04133964e 0xce407b837b015a 0x7a4024807f05b2) (w 0x39c62e40ad808e 0x20d40c241398f06 0x2ac436841478382 0xcec23680750912)) (q (w 0x31743248831100a 0xadc15982b101ce 0x13e41fa878d0f06 0x11ca0abc4f910f2) (w 0x39639f818701ca 0x1e3415b82b102ae 0x23e4181415787ea 0xacc15881b90386))) (q (q (w 0x1e441fa878d056e 0x1e3407284fd02ae 0x39615b82b107ea 0x4e20a3c1470e7d) (w 0x11b428481410ea2 0x70c42e88f911ba 0x51c15b82b10372 0x39607287950f1a)) (q (w 0x51c07284f70271 0x1d5a072c1c10c96 0x2612072c0e50002 0x69c0d5413989fe) (w 0x165c222414182ce 0x27340cb414781f2 0x86c0078373028e 0x20c16782e10632))))) (q (q (q (q (w 0x13fc20082ed0546 0x51e0a082b9012a 0x20c0cd8a6f05cd 0xae427f840105da) (w 0x51c0f382cb0282 0x51c0f38279012a 0x25427f840105da 0x2cd20a3c1410572)) (q (w 0x15cc12f41578752 0x55c04881970d72 0x55e0128141012a 0x55c04a84ff1399) (w 0x65c349814e82cf 0x22c0aa82c902ce 0x50415c809509fe 0x51c0fb805d004a))) (q (q (w 0x174166808a80bb 0x97a02ec09509fe 0xb2c22284390932 0x130401282cd0476) (w 0x8940f3814700ba 0x29bc59a408b812a 0xcbc0ab8167032e 0x940a082b9059e)) (q (w 0x8ea045c08b00ba 0xb2455782fb136e 0x940a0809509fe 0x22c0a3805d0982) (w 0x1ec097815e804b 0x22e104811680bb 0x2b0a08bc4390455 0x3c6257836d01e2)))) (q (q (q (w 0x21f20a0c95902b9 0xa1c44d41478b46 0x3441328bda82ab 0x217419b804682af) (w 0xf7424241678372 0x12742d1827d0332 0x1104059858082ff 0x414182af17b6)) (q (w 0x1a1a059c43902aa 0x55c0df82130672 0xefc21c81550346 0x2cc0d481ad0b02) (w 0x19c0be80a482af 0x6b42c083bf0426 0x2418e83310352 0xbcc00c82d10c8e))) (q (q (w 0x55c63e817f090a 0x10e42d180f909e2 0x6b42c0843d0346 0x11045d580b30352) (w 0x2cc0d481ad0b02 0xa9443d814680cf 0x81c24f816f0882 0x7a059c28301f2)) (q (w 0x2f6c0598147855a 0x55421c80670002 0x2ce21b8b4a80cf 0x123423682ef018d) (w 0x55e34e81a0818f 0x1c8a0bec0e51461 0x6bc08941498292 0x32c1ed81690222)))))) (q (q (q (q (q (w 0x1dec08c82c48223 0x44e0008765027a 0x1eb2021c0b70085 0x1d9408c8043003a) (w 0x54200ec1130002 0x2046604043886e 0x1dec0e085c11932 0x7409a871b027a)) (q (w 0x2de0008764803b 0x1eb40f4811381ce 0x7608c801d0876 0x7a013c02712ad) (w 0xc6c168819d0166 0xa3c06888fd0766 0x102c17f800f0026 0x2ce06a801d080e))) (q (q (w 0x86443983710125 0x39c4bd81030bba 0x109c0bd871b0fca 0x35400e8407081a) (w 0x1d9405987ad0ef6 0x13241ab40938002 0x24c009800b0162 0x3c00e80d50816)) (q (w 0x18745a989568167 0x2c05880b306ae 0x7406a80930026 0x3cc049c437001e) (w 0x29dc48040b38002 0x10dc005800f0026 0x310a079c0c1003a 0x7c081c1c10b82)))) (q (q (q (w 0x2d2c3d6822f0eca 0x74060800f0636 0x2ce07980b3086e 0x9e007822f004d) (w 0x3c414d81b70645 0x30600e843b1586 0x34406081130f59 0x161c02240c1855a)) (q (w 0x7400780c1003e 0x2040008c5e8183 0xdb43d68587003e 0x740e085c10182) (w 0x140c0ca88e481e3 0x25bc00f806d0dba 0x7042e08103008e 0x39c1d28caf01ce))) (q (q (w 0xd3407880270eca 0x192c060836d0f5a 0x9e059801d0382 0x1d940738a010259) (w 0x3063d680270002 0x5ac341825d003d 0x5cc38d86dd04d2 0x1bf406b8bf112de)) (q (w 0x1d9411181c10b82 0x32c466827a81e3 0x1d9411180f10186 0x9c3bd801d0002) (w 0x3041b680b30126 0xa74199877a803b 0x1bf2013c01d0f76 0x9e00980271416))))) (q (q (q (q (w 0xbd2049c0bb0b49 0x2ce11587ad01b2 0x2cc36e80750461 0x1eec00980930ef6) (w 0x1bf40138765003a 0x9c0098a0a804f 0x223c3bd402782de 0xa740da880f0f76)) (q (w 0x9c21c87ad0eca 0x2ad2013c001003a 0x1914139877b0d2e 0x28456c87e3006a) (w 0x1d9400583bf07d6 0x4c18580cb0002 0x743dd802706aa 0x42403587e2806b))) (q (q (w 0x9fc092844f024e 0x17c01a844d0e82 0x3c2d184390f5a 0x5a4013801d0f76) (w 0x594009830b0fca 0xb0c36e40358026 0x1d94073803500d7 0x3ac08840358002)) (q (w 0xb0a01ac0350f5a 0x1b74000876500e6 0x1cc00b4093806a 0x9c01a80010eca) (w 0x49a050c01d0f76 0x2f409287e30212 0x11343f2874104fe 0xe6c2d180f900be)))) (q (q (q (w 0x3c00983550142 0x1d94013801d0f76 0x24c01a86fd0002 0x9c08b87ac804f) (w 0x1aa013c0130126 0x1d94039802702da 0x7a2013c0350002 0xd600e80270286)) (q (w 0x39c3d6890b00e5 0x1d41a14035806a 0x1c6c3dd80350dba 0x9e05b801d004e) (w 0x16da01ac0e5118d 0x3942dc405f81ca 0x24e072887680d7 0x16ca050c0e50b5d))) (q (q (w 0x39435340b381ca 0x2ee07281c8816f 0x2b2055c0e50155 0x9ac46c40ad81ca) (w 0xd9a05ec0fb0872 0x410040c18876 0x32e00081228187 0x4ca072c43b05bd)) (q (w 0x22420340eb841a 0x12c40ef80ba81e3 0x15a05dc30516de 0x148c18440f38232) (w 0x3741b281730382 0xbd43df40dd84de 0x42602b801e81f7 0x762088c2b91309))))))))) (q (q (q (q (q (q (q (q (w 0x18c409c81110a06 0x3d2088c0150572 0x21fc40e80f587b6 0x20ba089c82f0872) (w 0x964068887f01ce 0x6e42de85a3030e 0xaf41498356824b 0xc02096c0150c62)) (q (w 0x44432f81b70102 0x43ac4133803e 0x4ce00a8133026b 0x1e8c18280630f11) (w 0x198c228868f068e 0x4cc12184fd0cf2 0x197c00a81b7025a 0x14040ed412d8222))) (q (q (w 0x41884139825a 0x21ac1118124827b 0x4e400f813d0002 0x197c00a812d108a) (w 0x46447341258222 0x6940fc412d82be 0x1b409cc20d0582 0x49409980750da6)) (q (w 0x4744734125802a 0x10dc096411d886e 0x5409281c10b82 0x4f616c8296825b) (w 0x181409e83510225 0x6dc1218679060a 0x70c46e883f024a 0x197c00a8133025a)))) (q (q (q (w 0x8c442241118222 0x494096883f0222 0x44e06b82ac8223 0x2fe3bf80bf0f01) (w 0x56a092c26f0901 0x4b62ae8a8f082e 0x253a0a8c1170549 0x56c38d41698872)) (q (w 0x6cc08a415b8e42 0x5ae0f9801e822b 0xc320b6c91d0555 0xa61e980290596) (w 0xd1a095c12b03d1 0x3ea026c04b009a 0x2f6a07dc3c901b2 0x3ec37a82f50002))) (q (q (w 0x10dc21c84f5037e 0x61621c81be82ff 0x6dc04984dd0691 0x52404580a10fba) (w 0x4bc00f821f00fe 0x4ac15680470b82 0x459e81c103d2 0x1f2c39b80d902fe)) (q (w 0xf1c1e187bf0fd6 0x10dc21c81850792 0x10dc033408b81f2 0xa74372408b8116) (w 0x17040008b3d0c66 0x10e4379817f0382 0x19c04584370dea 0x2f6c00c8167086e))))) (q (q (q (q (w 0x22e0a9801e80cf 0x2943ae80fd03d1 0x10e400080668127 0x2864b786ce80cf) (w 0x1b6206cc0e70d31 0x29207cc761187e 0x10dc08680810e46 0x1c2207ec4390032)) (q (w 0x1407e410d814a 0xde01b806681fb 0x401b80fd003d 0x16e073805a806f) (w 0x2d2a033c12f1265 0xdc4da40fd806e 0x52608b81be8257 0x261a095c12b003d))) (q (q (w 0x52435d4153806e 0xc2c3768073174e 0x18438441498ede 0x5fe01b8b5282cf) (w 0x280a041c4d50105 0xdc2d2418580ae 0x3f607e801e832b 0x6fa0bfc17f003d)) (q (w 0xdc2224197851e 0x108c47e830c8333 0x6f464c419b8842 0x4de27c8136833b) (w 0x2f0a0d1cc33003d 0xdc51e41a580e6 0x6ae1ed81be8353 0x65a0d6c0370c51)))) (q (q (q (w 0x6120cbc0d101ce 0xab46794185806e 0x22449d82d6835f 0x3b43df41b3806e) (w 0xcf449941c78faa 0xccc04f41c98682 0x16f41ed80e9034a 0xdd4563409f8372)) (q (w 0x21340d2c44709e6 0xdc1ca82051236 0x25bc0a486ce83af 0x27c039877f0ee6) (w 0x192c2e081d707b6 0xdd422541498382 0x158456341d7806e 0x3a20ecc03703ae))) (q (q (w 0xefc1ed809f017e 0x5240e085c103b2 0x2f0c13482c0813f 0x2fe0dc85bd062e) (w 0x1dcc36780170735 0x2b1c00f896f017e 0x27c0df80e717f2 0x5e01b81c10b82)) (q (w 0x28c04fc9e30379 0x170400b80610006 0x5e01b80010382 0x45a051c0370349) (w 0x52619983170f12 0xf6c07485f51981 0xc40e085c10146 0x1b3a074c037002e)))))) (q (q (q (q (q (w 0x3302075c0eb062e 0x6960e085c117f2 0x3a40edc1bf01ce 0x150c66040e9806e) (w 0x77e3ae87550ec6 0x400b802501d2 0x3bc2234017806e 0x3441ba80730a26)) (q (w 0x3a601b83951236 0x3a4077c0370349 0x3ba0d2c01701d3 0x3be0d283db00e6) (w 0x2cc2f882ad031d 0x4a406c81790036 0x11c0f485bd0092 0x37200dc0e70372))) (q (q (w 0x1b3c02186ed1676 0x1dbc073804700ea 0x3bc0df801b0efe 0x326200dc01708d2) (w 0x70438485c1013e 0x6c03080030eaa 0x30ea00dc0370002 0x474044819b01e6)) (q (w 0x5c00d8b71003e 0x27e01b89e28037 0x7c00d8103037d 0x15a00dc01716e2) (w 0x1d540528709023e 0x5c5b8801f0036 0xf640ec40178002 0x2fc3b7894c8037)))) (q (q (q (w 0x2b1c5fc816f003e 0x170400d81bf01ce 0x2ce01b80170382 0x6f40fa80c50ed5) (w 0xb5435586590b86 0x1d640d881c1036a 0x403087090eba 0x5c00080b30eaa)) (q (w 0x25bc28180ea8167 0x2b1c5fc816f003e 0x170400d81bf01ce 0x2cc01280170382) (w 0x4059802503be 0x2944014401b806e 0x20c07040258112 0x8e40a0853d036e))) (q (q (w 0x47c484809500b6 0x32642ee88731076 0xa63aa87090102 0x1d945ea8bdb0501) (w 0x25a415083eb0d9a 0xa43b5802d018a 0x940df810300ca 0x45b8811d003e)) (q (w 0x3a2012c01b002e 0x76c00d801707b2 0xaa43664017806e 0x1d54384809f023e) (w 0x9400b80610006 0xf6c03940178002 0x454416401b83ae 0x5b2012c28507be))))) (q (q (q (q (w 0x56402a826902e2 0x1dc12c8ab90dae 0x4c43fe804f1182 0x6e42de801f0002) (w 0x25ba014c223002e 0x4643fe86d9032e 0x95c11f80aa805b 0x1240c3807d04b2)) (q (w 0x77402f81ca8093 0x56418082ab0096 0x15c025c0df01c6 0x1240b04057803e) (w 0x126407860f02ba 0x1cc1ba88d9037d 0xdd426f406581ce 0x15c000875500e6))) (q (q (w 0x5c3bb87270952 0x4e202bc0010eaa 0x1b400f86cf0a02 0x15c02382ad12de) (w 0x19203ec1c10b82 0x3ec0924065806e 0x13c3fe8cb10dea 0x6fa027c1e905ea)) (q (w 0x27c0ce4083913e 0x19400180610e12 0x7042e0807d0002 0x16c0d981be80cb) (w 0x28a02dc0d1023a 0x6fc2e0803107b6 0xc607380730382 0xc404ac0510309)))) (q (q (q (w 0x5c000806500b6 0x7ec0db828a80cb 0x16f411182590306 0x1b40da85c30372) (w 0x14040b380a3808e 0xab40f4801f023e 0x1c1405640ab8002 0x10c5ab802d0167)) (q (w 0x7042e083ef02ea 0x3342016c01703d2 0x6fc0168a010166 0x170408f85011556) (w 0xab40e081e9003e 0x2ac08e83ef002e 0x1c2408f8184805b 0xb6000802d014a))) (q (q (w 0x7a402880bf0051 0x1f4032802d0002 0x45c05681be8053 0x9dc3fe87890e5a) (w 0x5c0f482f5062e 0x19401680290157 0x402d402980fa 0x286454d405b802e)) (q (w 0x2804367806902ee 0x7c03a820f03a2 0x1bb40398113008e 0x4741a584f90eaa) (w 0x5c0938aa50002 0x1406540658052 0x45ed807308f6 0x2a94032802d0696))))))) (q (q (q (q (q (q (w 0xa408e8017024e 0x16c0d78028800b 0x6fa002c037000a 0x25bc07686cf02a2) (w 0x70402b85c10c96 0x49c09b87770ee6 0xb60148005002e 0x2f401f8149019d)) (q (w 0x15e01680050036 0x6fc07380a3028d 0xb401484f900ae 0x1c24029876a80af) (w 0x15c030875d00a2 0x49c09b8001005a 0xb60148005002e 0x1e243ac81310589))) (q (q (w 0x14000802d0ede 0x83c49281a8805b 0x25bc00f816f0d9e 0xc42e08049158e) (w 0x5c3bb81c1036a 0xc40554049806e 0x1401484f90092 0x1404a402d805a)) (q (w 0x2ea2002c001005a 0x4c15d8abb0222 0x1415f800d0022 0xdc11440058052) (w 0x280442882a48053 0x7a44b78ca8805b 0x1d52018c1c10b82 0x5dc01883750246)))) (q (q (q (w 0x40e085c1005a 0x4943bf402d9402 0x13c3bb877b0dda 0x1cc07381aa8063) (w 0x2f6c1df80308093 0x5944a6839b037e 0x2940b7802d022e 0x5e01b80170002)) (q (w 0xc603980e70105 0x13e0b78001014a 0x5c02783170141 0x5e0e085c1005a) (w 0x5c13b803103d1 0x5a45ed4031805a 0x1dac596830b081a 0x40e081630cb2))) (q (q (w 0x1d8c3ae87090126 0x9dc00280010062 0x112a027c02d002e 0x2982028c1e90092) (w 0xc6000804f0062 0x2984027c37503d1 0x9dc000803102ee 0x8ca00bc02d002e)) (q (w 0x85c0d482af0866 0xc5c1d8403182de 0x64c0398031008e 0xb40008005014a) (w 0x422002c037002e 0x9dc00b802909fa 0x14200bc02d000a 0xdc016800504ee))))) (q (q (q (q (w 0x1d740de82308053 0x5c01480318eaa 0xc200bc02d0002 0x9dc00b8177009e) (w 0x16000802d000a 0x1e2438784270809 0xaf408c8131023e 0x6fa00bc0370576)) (q (w 0x17940688049076a 0x5c0e085c103d2 0x143ac80370ede 0xdc1de40058002) (w 0xa601b8854802f 0xed2016c03710fd 0xdc4d84031806e 0x13e01b86368093))) (q (q (w 0x29d2028c03711b5 0xdc55f4053806e 0x16e01b8b1880af 0x2e82030c03714fd) (w 0xdc40e4065806e 0xae01b802a80fb 0xcaa041c0371145 0xdc04e4093806e)) (q (w 0x27601b8190812b 0x7a01bc03701e1 0x73c00f40a18a02 0x2ae0e6801e8147) (w 0x232056c1f1003d 0x7b400f408d83c2 0x2fe104801e8167 0x7a062c1ef003d)))) (q (q (q (w 0x90400f40cb9186 0x366577801e819f 0x7a06ecaff003d 0x84400f40e984aa) (w 0x3b65b9801e81d7 0x7a04ac1e10129 0xb4c00f40ef8582 0x8e011801e81e3)) (q (w 0x7a07dc243003d 0xbc00f41038e96 0x4260f08132805f 0x300200fc49f003d) (w 0x98c16c81c71386 0x4564b786da8227 0x12021c04317b5 0xa7c00241178512))) (q (q (w 0x33c1b58044823b 0x1208fc0050536 0x28c002412383a6 0x2c605880048147) (w 0x12092c13f0009 0xa6400241298276 0x4ce14e80048263 0x1209bc29b0009)) (q (w 0xa4c00240ab8156 0x14602880048273 0x12019c0330009 0x37400240cf819e) (w 0x196032800481bb 0x12041c0830009 0x254002410b8216 0x4ee1f28004812b)))))) (q (q (q (q (q (w 0x1209fc3530009 0x3c400240af815e 0x8e011800481e3 0x1207dc0fb0009) (w 0x22c00241038206 0x22e08b80ba800b 0x14aa025c1170095 0x37c05380a904ea)) (q (w 0x2c406a8356814f 0x4c407240a98206 0x1b40d140b1812e 0x203c073872304b2) (w 0x2e3c29240bb8c1e 0x1f5206ac2750ed6 0x1a3c3b540df939e 0x156c07440e58ec2))) (q (q (w 0x234c06e40e98272 0x33c06e41178142 0x52c04540dd822e 0x37609380dc8117) (w 0x1f7c08084510115 0x1740e188dd0fae 0x11202ec1b5101e 0x22e051810306da)) (q (w 0x108406d80bf1701 0xdb409d808702f6 0x28400284010216 0x33c045811f027e) (w 0xcb402781a0800b 0x99c36d404f884a 0x1c8c07c8345043e 0x20140e085c1013e)))) (q (q (q (w 0x354095801d0386 0x22e40cf83bf009e 0x6e41a683690c96 0x28c08180450382) (w 0x49c0028019019e 0x1407e811e800b 0x10940ab8b78800b 0x1b7412d86e2809f)) (q (w 0x7fa045c1150dc2 0x1cc4b7808b02ee 0x2b4062808b9782 0x13c06a80ed10f2) (w 0xd341b185c11172 0x11404981c10372 0x14005813f0146 0x34c61d4005819e))) (q (q (w 0x194078404f8842 0x23f402481450c3a 0x13c044803702f6 0x12605580a8806f) (w 0x20c316824514ad 0x196212817b06f2 0x192c05d8b3d033d 0x2f0400c81c1036a)) (q (w 0x86401b8083996a 0x18740248137069a 0x156c048800501fa 0xcc09b801500ca) (w 0x3f430e804f0092 0x192c0cf4015800a 0x10940cc81c1077e 0x652019c045069a))))) (q (q (q (q (w 0x64027803301d2 0x3f400a8009006e 0x8640414033800a 0x1141a68033026e) (w 0xdc07e80150012 0xd0c02a4005800a 0x260e085c102c2 0x1edc3e0868f0f71)) (q (w 0x1524096805c802b 0x56c1a18bc100fe 0x540e085c10266 0x9c019c0dd036e) (w 0x32d4002811d0206 0x146c043808e804f 0x914017822d02ee 0x146c0d38c48806f))) (q (q (w 0xdc0134045848a 0x543dd40278156 0xcc0458764802b 0x32d40e085c101ba) (w 0x2f040398a608067 0x1b4059808502c2 0xce0e085c10066 0x17040b08009058d)) (q (w 0x11403680098382 0xbc116817502de 0x1408e80270066 0x6f41ba8258804f) (w 0x5bc09b80090432 0x3bc1578bbf0306 0x6d430780d902d6 0x285c004402f996a)))) (q (q (q (w 0x1b40678133010e 0x2c09f4009805e 0x1401380098012 0x47409c814e804f) (w 0x9e051861d004e 0x1c8c63c81210219 0x170400c804702be 0x9bc0b9402f8382)) (q (w 0x28dc3b540338036 0x1d7401bc7630e12 0x4cc5e0803f0066 0x70432c81370432) (w 0x1d7405280368067 0x2ec0198018806f 0x70432c8037036a 0x47465a81370432))) (q (q (w 0x9c011800501fa 0x1d8c0728764800b 0x1b6c34786d88047 0x112013c7450dba) (w 0x17040af806d045a 0x2f400c40338382 0x1262f2804580e6 0x1d8c3b5825b0ec9)) (q (w 0x7a4024804f8ed2 0x3f40e085c10232 0x4640198005023a 0x251404b4033800a) (w 0x7a2024c1250252 0x464021c18b0086 0x10c00c40558032 0x187402480548087)))))))) (q (q (q (q (q (q (w 0xce002803301fa 0x17945ed830b006d 0x19642e0818b03d2 0xda024c0190382) (w 0x19640f4811d0036 0xcc00281190382 0x3f4019804901fa 0x9a002c0050232)) (q (w 0x5dc1ba804712de 0x4744408023003e 0x140db81c10b82 0x6e07e811f01fa) (w 0x1c8438b868f0e31 0xdd40f481430242 0x5bc44080150046 0x140db801f023a))) (q (q (w 0x2607e801b0012 0x32bc5b284d90229 0x30c0e080f70b82 0xd340bb80b10032) (w 0x45426c8078802b 0x1cc0f480470286 0x7042e08659006e 0x14f400a816f02ee)) (q (w 0x7c09c83570082 0x32c07e812b0156 0xa3c0614015832a 0x30ac0b5401b81a2) (w 0x183c023806d037a 0x4dc10c801f836a 0xa0c0778b170036 0xdc039801e8037)))) (q (q (q (w 0x3bc00d81c10cb2 0x4dc10c8cb50506 0x3f408e8155002a 0x10a004c0050012) (w 0x2400281190ca2 0x57c03981bc802b 0x5d40e085c103d2 0x2408c801502ee)) (q (w 0x1cc1ba8024802b 0xdc0f4804901a2 0x46408e81c10cb2 0x14004801501fa) (w 0x41a002c17f0002 0x260e188530102 0xf5200ac5490f7d 0x241404e401b82ee))) (q (q (w 0x44a00fc09f15a6 0x70400c8bdb0c96 0x5dc04d801f0056 0x131c09181090076) (w 0x6dc0048a170426 0x6a00fc195000a 0x84c00f800b011a 0x6dc00281230012)) (q (w 0x7e002819518e6 0x6dc00280ff0011 0x5dc04c4009803e 0x192c089805700d2) (w 0x2f6c09981270382 0x3c0468a170426 0x2e40308019000a 0x3e09f800b026e))))) (q (q (q (q (w 0x2dac2068a8f1711 0x1704038801d00a2 0x3c040815b0382 0x4cc09f813706d6) (w 0x3e004811d000a 0x7612d812d0f71 0x7e3ea80770dc1 0x1f5c3ef85c91929)) (q (w 0x7e00f801d803a 0x7c6308a630f75 0x1704099804f02b6 0x7e0e188050382) (w 0x13c16e801d0029 0x86405a80b9007a 0x4cc09f8137012a 0x20140e085c1023a))) (q (q (w 0x560dc88b90386 0x47409f8095003d 0x24002800f002a 0x24542528052801f) (w 0x56028824b0afa 0xd5429e8c65033d 0x7043258927021e 0x18400c80ff002a)) (q (w 0x8641b580b90506 0x3c09f81370016 0x12c0af40098012 0x6b4004400b808e) (w 0x1704642800a801f 0x2e0e188530382 0x5610e826d04a5 0x325402f84630301)))) (q (q (q (w 0x29c07181c50376 0x11c64283010016 0x22e40e1880510a6 0x6e42de8187002a) (w 0x2c72005c0050102 0x29c07181c500d6 0x6e445c80470602 0x2040e18805030e)) (q (w 0x2c39b80df0fba 0xd72005c0050a0e 0x19d433d863d016e 0xd6c1bd82f70922) (w 0x93c12889510192 0x38c29f81b10d42 0x5401a81ea8033 0x57c05380e30032))) (q (q (w 0x7042e080470e46 0x22e42de81c310a6 0x1f3c3e1872f0372 0x2c3ea87d70102) (w 0xad2005c507000a 0x5654780e10652 0x540c480210499 0x1704023815f009a)) (q (w 0x201406386ab0382 0x2040d886a10386 0x9d43b48b8f0ec6 0x1d7c3b080d50ed6) (w 0x6e445c800b0e4a 0x4740048005001e 0x140798009019a 0x170439180448013)))))) (q (q (q (q (q (w 0x1404080470382 0xc04f855e8017 0x2c00483f50eca 0xab400240038002) (w 0x1d72005cbdb0013 0x3e05287090236 0x2ba00ac2fd0559 0x16c5ba818d0986)) (q (w 0x4060826103ca 0x2200cc0030112 0xf5c00c400981ae 0x66001887905ae) (w 0xfc00c8009001d 0x2c0a98001000a 0x400a40098002 0x1640a6400b800a))) (q (q (w 0x2943848a4d0eba 0x2c040876b0ec6 0x14004811d0002 0x261a580038006) (w 0x140048081005d 0xc0008175113e 0x2001c00d0003 0xae40004005857a)) (q (w 0x2e00880008013 0x2006c0130001 0x1ca4000400f8576 0x4e3c580008023) (w 0x2c001800d0221 0x140798104802b 0x760bf8019801e 0x3400b80f500f9)))) (q (q (q (w 0x2400280010006 0x20409a8249005e 0x1a00ec001003a 0x5f403381d506fe) (w 0x4bc1a0833d05b6 0x39c182834f0676 0x192c2e0806f106a 0x4c00881c10cb2)) (q (w 0x7600e817e800f 0xaac53c81fd0035 0x4d4001800100ee 0x1e3c3318081011a) (w 0xc0058001003a 0x10345a1401b801a 0x1e4c03180290f46 0xc200fc00101f6))) (q (q (w 0x11c06882fd07b6 0x412480070f0a 0xb407a823c800f 0x4001800d0f0a) (w 0xb640e480f68043 0x1ec03f802101ce 0x3ec3c98249000e 0x44009801f0f12)) (q (w 0x198c00d81350002 0x34000801d0f1e 0x29e2003c0030016 0x34400b400b81d6) (w 0x143c282ad001b 0x11a008c0010012 0x240028785001a 0x1d400540098002))))) (w 0xc000800700da 0x3802a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,194),(1,376847),(2,211),(3,240),(4,704526),(7,203),(8,704559),(12,1794095),(14,231),(28,19194404878),(130,120410617757850),(158,56630687907854),(191,1892398),(214,1974507),(224,428),(736,3514655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x1400780390209 0x4f400e878e800b 0x4400c8789060a 0x1c0d687930102) (w 0xc004400b8002 0x5fc3c740098016 0x143c48305027a 0xc00481c10b82)) (w 0x1c0d687930016 0x2 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h84 h94 h95 h96 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1186,Z2313,Z3543⟩,⟨(R u39 (R u15 Z320 15) 39),(R u96 (R u84 Z1437 84) 96),(R Z2642 u123 123),Z3805⟩,⟨(R Z586 u16 16),(R u39 Z1854 39),(R u127 Z2847 127),Z3938⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128),Z4064⟩⟩,⟨⟨(R u1 Z103 1),Z1247,(R u112 Z2356 112),Z3632⟩,⟨(R u1 Z414 1),(R u94 Z1536 94),(R u84 Z2691 84),Z3858⟩,⟨(R u15 Z622 15),(R u40 (R u34 Z1906 34) 40),Z2920,Z3960⟩,⟨(R Z969 u81 81),(R (R Z2193 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4101⟩⟩,⟨⟨(R u84 Z186 84),(R u18 Z1296 18),(R u112 Z2468 112),Z3706⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z2736,Z3890⟩,⟨(R Z665 u79 79),(R u40 (R u39 Z2017 39) 40),Z2968,Z4021⟩,⟨Z1037,Z2226,Z3337,Z4132⟩⟩,⟨⟨Z249,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u15 Z525 15),Z1780,Z2767,Z3916⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2089,Z3085,Z4044⟩,⟨Z1129,(R u112 Z2261 112),Z3464,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u84 Z1214 84),(R Z2326 u125 125),Z3574⟩,⟨(R (R Z350 u79 79) u103 103),Z1447,Z2647,Z3816⟩,⟨(R Z591 u16 16),(R u39 Z1868 39),(R u40 Z2871 40),Z3944⟩,⟨Z936,(R u98 Z2154 98),Z3191,Z4084⟩⟩,⟨⟨(R u65 Z126 65),Z1256,Z2363,Z3639⟩,⟨(R u1 Z421 1),(R u96 (R u94 Z1644 94) 96),Z2700,Z3868⟩,⟨(R u15 Z630 15),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3990⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2198,(R u63 Z3266 63),Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3721⟩,⟨Z472,(R u98 Z1735 98),Z2745,Z3896⟩,⟨Z671,(R u40 Z2030 40),Z2977,Z4028⟩,⟨Z1044,Z2233,Z3363,Z4147⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1394,Z2594,Z3774⟩,⟨Z541,(R Z1795 u103 103),Z2782,Z3922⟩,⟨(R u112 Z816 112),Z2097,Z3091,Z4048⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2267 112),Z3489,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1218,Z2336,Z3582⟩,⟨(R u40 Z366 40),(R (R Z1473 u31 31) u61 61),(R Z2670 u20 20),Z3829⟩,⟨Z613,Z1887,(R Z2881 u55 55),Z3950⟩,⟨(R u84 Z948 84),(R u98 Z2163 98),(R (R Z3200 u30 30) u61 61),Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R u112 Z2370 112),Z3668⟩,⟨Z429,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨(R u15 Z634 15),(R Z1955 u104 104),Z2948,Z4007⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2211,Z3318,Z4122⟩⟩,⟨⟨(R u65 Z221 65),Z1355,Z2499,Z3733⟩,⟨Z512,Z1746,(R Z2751 u125 125),Z3904⟩,⟨(R (R Z695 u16 16) u30 30),Z2068,Z2994,Z4032⟩,⟨Z1065,(R u112 Z2250 112),Z3405,Z4154⟩⟩,⟨⟨(R u39 Z307 39),Z1410,(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨Z554,(R u34 Z1802 34),(R (R Z2801 u86 86) u114 114),Z3927⟩,⟨(R u96 Z820 96),Z2109,(R Z3096 u59 59),Z4054⟩,⟨Z1171,Z2283,Z3500,Z1171⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,Z2348,Z3595⟩,⟨(R Z403 u104 104),Z1490,(R u84 Z2680 84),Z3837⟩,⟨Z618,(R Z1900 u103 103),(R (R Z2909 u104 104) u128 128),Z3956⟩,⟨(R u84 Z952 84),Z2174,(R u94 Z3221 94),Z4097⟩⟩,⟨⟨Z172,(R (R Z1283 u81 81) u90 90),(R u127 (R u112 Z2414 112) 127),Z3688⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1689 65) 98),Z2727,Z3883⟩,⟨Z653,(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨Z1025,(R Z2220 u123 123),Z3327,Z4128⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1367 u31 31) u59 59),Z2525,Z3739⟩,⟨(R u15 Z519 15),(R u39 Z1763 39),Z2756,Z3912⟩,⟨(R u15 Z735 15),Z2080,(R (R Z3016 u90 90) u114 114),Z4037⟩,⟨(R (R Z1072 u81 81) u86 86),(R u112 Z2255 112),Z3458,Z4158⟩⟩,⟨⟨(R u15 Z314 15),(R u96 Z1427 96),Z2632,Z3795⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),(R u127 Z2834 127),Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),Z2117,Z3117,Z4060⟩,⟨(R Z1180 u95 95),(R (R Z2302 u47 47) u61 61),Z3538,(R Z1180 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1192,(R Z2323 u125 125),Z3559⟩,⟨Z329,(R u96 (R u84 Z1438 84) 96),(R Z2644 u123 123),Z3806⟩,⟨(R Z587 u16 16),(R u39 Z1855 39),(R u127 Z2850 127),Z3939⟩,⟨Z917,(R u98 Z2145 98),(R Z3123 u128 128),Z4081⟩⟩,⟨⟨Z113,Z1248,(R u112 Z2357 112),Z3633⟩,⟨(R u1 Z415 1),(R u96 (R u94 Z1542 94) 96),(R u84 Z2692 84),Z3860⟩,⟨Z625,(R u34 Z1912 34),Z2922,Z3981⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2195 u47 47) u59 59),(R u127 Z3260 127),Z4102⟩⟩,⟨⟨(R u84 Z187 84),(R u18 Z1297 18),(R u112 Z2474 112),Z3716⟩,⟨Z455,(R u98 Z1730 98),Z2738,Z3891⟩,⟨(R Z666 u79 79),(R u40 (R u39 Z2018 39) 40),Z2969,Z4023⟩,⟨Z1038,Z2227,Z3339,Z4141⟩⟩,⟨⟨Z261,(R Z1391 u123 123),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R u15 Z529 15),Z1781,Z2768,Z3917⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2091,Z3087,Z4045⟩,⟨Z1141,(R u112 Z2262 112),Z3465,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1215 84),(R Z2328 u125 125),Z3575⟩,⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2652,Z3823⟩,⟨Z597,Z1872,(R u40 Z2873 40),Z3945⟩,⟨Z937,(R u98 Z2157 98),Z3194,Z4089⟩⟩,⟨⟨(R u65 Z127 65),Z1259,(R u112 Z2367 112),Z3641⟩,⟨(R u1 Z423 1),(R u96 (R u94 Z1646 94) 96),Z2707,Z3873⟩,⟨(R u15 Z631 15),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3995⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2200,(R u63 Z3269 63),Z4119⟩⟩,⟨⟨(R u1 Z211 1),Z1343,(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3722⟩,⟨Z486,(R u98 Z1736 98),(R Z2747 u125 125),Z3900⟩,⟨(R (R Z692 u16 16) u30 30),(R (R u40 Z2037 40) u48 48),Z2978,Z4029⟩,⟨Z1048,Z2239,Z3366,Z4149⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1397,Z2610,Z3786⟩,⟨Z542,Z1799,Z2787,Z3923⟩,⟨(R u96 Z817 96),Z2102,(R Z3092 u59 59),Z4049⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2268 112),Z3493,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u84 Z1225 84) 96),Z2337,Z3591⟩,⟨(R u40 Z372 40),(R u94 Z1478 94),(R Z2673 u20 20),Z3830⟩,⟨Z614,Z1888,Z2898,Z3951⟩,⟨(R u84 Z949 84),Z2166,(R (R Z3201 u30 30) u61 61),Z4094⟩⟩,⟨⟨Z141,Z1277,(R u112 Z2371 112),Z3683⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨Z650,(R u40 (R u39 Z1959 39) 40),Z2958,Z4009⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z2217 u123 123),Z3319,Z4123⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1363 u31 31) u59 59),Z2511,Z3735⟩,⟨(R u15 Z513 15),(R u39 Z1751 39),(R Z2752 u125 125),Z3905⟩,⟨(R (R Z697 u16 16) u30 30),Z2070,Z2997,Z4033⟩,⟨Z1069,Z2252,Z3432,Z4155⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1415 u20 20) u32 32),(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨Z558,(R u40 (R u34 Z1810 34) 40),(R (R Z2802 u86 86) u114 114),Z3929⟩,⟨(R u112 Z821 112),Z2112,Z3111,Z4055⟩,⟨(R Z1176 u95 95),(R (R Z2297 u47 47) u61 61),Z3505,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2349,Z3596⟩,⟨(R Z404 u104 104),(R (R Z1499 u95 95) u125 125),Z2681,Z3840⟩,⟨(R u15 Z619 15),(R Z1901 u103 103),(R (R Z2910 u104 104) u128 128),Z3957⟩,⟨(R u84 Z953 84),Z2179,(R u94 Z3222 94),Z4098⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z1285 u81 81) u90 90),(R u127 Z2420 127),Z3691⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1692 65) 98),Z2729,Z3884⟩,⟨Z654,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨Z1027,(R Z2221 u123 123),Z3328,Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R (R Z2537 u81 81) u114 114),Z3741⟩,⟨Z521,(R u39 Z1764 39),Z2757,Z3913⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2083,(R (R Z3017 u90 90) u114 114),Z4039⟩,⟨(R (R Z1074 u81 81) u86 86),(R u112 Z2256 112),Z3460,Z4159⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u84 Z1428 84),Z2633,Z3799⟩,⟨Z565,(R u98 Z1828 98),(R u127 Z2837 127),Z3935⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128),Z4061⟩,⟨(R Z1181 u95 95),Z2307,Z3539,(R Z1181 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1198,Z2324,Z3560⟩,⟨Z332,(R u96 Z1439 96),(R Z2645 u123 123),Z3809⟩,⟨(R Z588 u16 16),(R u39 Z1866 39),(R Z2855 u103 103),Z3941⟩,⟨Z934,(R u98 Z2148 98),Z3177,Z4082⟩⟩,⟨⟨(R u65 Z118 65),Z1251,(R u112 Z2358 112),Z3635⟩,⟨(R u1 Z417 1),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u84 Z2693 84),Z3861⟩,⟨Z627,(R u40 (R u34 Z1916 34) 40),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2196 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4114⟩⟩,⟨⟨(R Z189 u66 66),(R u18 Z1303 18),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3718⟩,⟨Z460,(R u98 Z1731 98),Z2739,Z3892⟩,⟨(R Z667 u79 79),(R u40 (R u39 Z2021 39) 40),Z2971,Z4024⟩,⟨Z1039,Z2231,Z3341,Z4143⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨(R u15 Z530 15),Z1792,Z2779,Z3918⟩,⟨Z814,Z2093,Z3088,Z4046⟩,⟨(R (R Z1151 u31 31) u55 55),Z2265,Z3467,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1216 96),Z2329,Z3578⟩,⟨(R (R Z352 u79 79) u103 103),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2655,Z3826⟩,⟨Z598,Z1877,(R u40 Z2876 40),Z3947⟩,⟨(R Z938 u20 20),(R u98 Z2160 98),(R Z3198 u61 61),Z4091⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R u112 Z2368 112),Z3642⟩,⟨(R u1 Z424 1),(R u96 Z1649 96),Z2710,Z3874⟩,⟨(R u15 Z632 15),(R u98 Z1937 98),Z2946,Z3997⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2205,(R (R Z3290 u32 32) u48 48),Z4120⟩⟩,⟨⟨(R u1 Z212 1),Z1344,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3724⟩,⟨Z498,(R u98 Z1739 98),(R Z2748 u125 125),Z3901⟩,⟨(R Z693 u16 16),Z2064,Z2990,Z4030⟩,⟨Z1063,Z2243,Z3392,Z4151⟩⟩,⟨⟨Z300,Z1398,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨Z546,(R u40 (R u34 Z1800 34) 40),Z2793,Z3924⟩,⟨(R u112 Z818 112),Z2103,(R Z3093 u59 59),Z4051⟩,⟨Z1158,Z2273,Z3495,Z1158⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u96 (R u84 Z1226 84) 96),Z2338,Z3593⟩,⟨(R Z374 u16 16),(R u94 Z1479 94),Z2678,Z3833⟩,⟨Z616,Z1898,(R (R Z2906 u104 104) u128 128),Z3953⟩,⟨(R u84 Z950 84),Z2170,(R (R Z3202 u30 30) u61 61),Z4095⟩⟩,⟨⟨Z146,Z1280,Z2380,Z3684⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨Z651,(R u40 (R u39 Z1962 39) 40),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R u84 Z1021 84),Z2218,Z3323,Z4125⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1364 u31 31) u59 59),Z2512,Z3737⟩,⟨(R u15 Z517 15),(R u39 Z1752 39),Z2753,Z3907⟩,⟨(R u94 Z700 94),Z2076,Z3003,Z4034⟩,⟨(R (R Z1070 u81 81) u86 86),Z2253,Z3434,Z4156⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u96 (R u84 Z1425 84) 96),Z2621,Z3793⟩,⟨(R Z559 u79 79),(R u40 (R u34 Z1811 34) 40),(R (R Z2804 u86 86) u114 114),Z3930⟩,⟨(R u112 (R u96 Z822 96) 112),Z2114,Z3112,Z4057⟩,⟨(R Z1177 u95 95),(R (R Z2299 u47 47) u61 61),Z3506,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1239,(R Z2350 u48 48),Z3613⟩,⟨(R Z405 u104 104),(R u96 (R u94 Z1529 94) 96),(R u84 Z2682 84),Z3842⟩,⟨(R u15 Z620 15),(R Z1904 u103 103),(R (R Z2911 u104 104) u128 128),Z3958⟩,⟨Z960,Z2185,(R u94 Z3223 94),Z4099⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1286 u81 81) u90 90),(R u112 Z2462 112),Z3697⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1694 65) 98),Z2732,Z3885⟩,⟨Z663,(R u40 (R u39 Z2014 39) 40),Z2965,Z4018⟩,⟨Z1032,(R Z2222 u123 123),Z3333,Z4130⟩⟩,⟨⟨(R u65 Z239 65),Z1381,(R (R Z2538 u81 81) u114 114),Z3745⟩,⟨Z522,(R u39 Z1765 39),Z2761,Z3914⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2086,Z3071,Z4040⟩,⟨(R u18 Z1077 18),Z2257,Z3462,Z4160⟩⟩,⟨⟨(R u15 Z317 15),(R u84 Z1429 84),Z2636,Z3800⟩,⟨Z568,(R u98 Z1839 98),(R u127 Z2841 127),Z3936⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128),Z4062⟩,⟨Z1182,Z2309,Z3540,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u84 Z1213 84) 96),(R Z2325 u125 125),Z3570⟩,⟨(R (R Z348 u79 79) u103 103),(R u84 Z1440 84),(R Z2646 u123 123),Z3813⟩,⟨(R Z590 u16 16),(R u39 Z1867 39),Z2859,Z3943⟩,⟨Z935,(R u98 Z2151 98),Z3188,Z4083⟩⟩,⟨⟨(R u65 Z125 65),Z1254,(R u112 Z2359 112),Z3637⟩,⟨(R u1 Z420 1),(R u96 (R u94 Z1643 94) 96),(R Z2694 u114 114),Z3866⟩,⟨Z628,(R u40 (R u34 Z1917 34) 40),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2197,(R u63 Z3265 63),Z4116⟩⟩,⟨⟨Z194,(R Z1311 u30 30),(R (R u112 Z2484 112) u128 128),Z3719⟩,⟨Z471,(R u98 Z1732 98),Z2742,Z3895⟩,⟨(R Z668 u79 79),(R u40 Z2027 40),Z2972,Z4026⟩,⟨Z1043,Z2232,Z3343,Z4145⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u15 Z531 15),(R Z1794 u103 103),Z2781,Z3920⟩,⟨(R u96 Z815 96),Z2096,Z3089,Z4047⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2266 112),Z3488,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1217 96),Z2335,Z3579⟩,⟨Z353,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2664,Z3827⟩,⟨Z612,Z1886,Z2877,Z3948⟩,⟨(R Z940 u20 20),(R u98 Z2161 98),(R (R Z3199 u30 30) u61 61),Z4092⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R u112 Z2369 112),Z3665⟩,⟨(R u1 Z426 1),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2719,Z3875⟩,⟨(R u15 Z633 15),(R u98 Z1948 98),Z2947,Z4005⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2207,Z3317,Z4121⟩⟩,⟨⟨Z218,Z1349,Z2488,Z3729⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2750 u125 125),Z3902⟩,⟨(R (R Z694 u16 16) u30 30),Z2065,Z2992,Z4031⟩,⟨Z1064,(R Z2244 u48 48),Z3397,Z4153⟩⟩,⟨⟨(R u39 Z304 39),Z1404,(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨Z548,(R u34 Z1801 34),(R Z2800 u114 114),Z3926⟩,⟨(R u112 (R u96 Z819 96) 112),Z2106,(R Z3094 u59 59),Z4052⟩,⟨Z1159,Z2276,Z3496,Z1159⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1228 96),Z2339,Z3594⟩,⟨(R Z401 u104 104),(R u94 Z1481 94),Z2679,Z3835⟩,⟨Z617,(R Z1899 u103 103),(R Z2907 u128 128),Z3955⟩,⟨(R u84 Z951 84),Z2172,Z3220,Z4096⟩⟩,⟨⟨Z159,(R (R Z1282 u81 81) u90 90),(R u127 (R u112 Z2411 112) 127),Z3686⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨Z652,(R u40 (R u39 Z1965 39) 40),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z1023,(R Z2219 u123 123),Z3325,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1366 u31 31) u59 59),Z2513,Z3738⟩,⟨(R u15 Z518 15),Z1754,Z2755,Z3908⟩,⟨Z719,Z2077,(R (R Z3015 u90 90) u114 114),Z4036⟩,⟨(R (R Z1071 u81 81) u86 86),(R u112 Z2254 112),Z3452,Z4157⟩⟩,⟨⟨(R u39 Z310 39),(R u96 Z1426 96),Z2623,Z3794⟩,⟨(R Z560 u79 79),(R u34 Z1813 34),(R (R Z2805 u86 86) u114 114),Z3932⟩,⟨(R u112 (R u96 Z823 96) 112),Z2115,Z3113,Z4059⟩,⟨(R Z1179 u95 95),(R (R Z2300 u47 47) u61 61),Z3524,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1242,(R Z2355 u48 48),Z3620⟩,⟨Z406,(R u96 (R u94 Z1530 94) 96),Z2690,Z3854⟩,⟨(R u15 Z621 15),Z1905,Z2912,Z3959⟩,⟨Z961,(R (R Z2191 u47 47) u59 59),(R (R Z3224 u125 125) u128 128),Z4100⟩⟩,⟨⟨Z185,(R u18 Z1290 18),(R u112 Z2465 112),Z3703⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1695 65) 98),Z2733,Z3886⟩,⟨Z664,(R u40 (R u39 Z2015 39) 40),Z2966,Z4020⟩,⟨Z1033,Z2223,Z3335,Z4131⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3756⟩,⟨(R u15 Z524 15),Z1770,Z2762,Z3915⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2088,Z3082,Z4042⟩,⟨(R u18 Z1083 18),Z2259,Z3463,Z4161⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1430,(R Z2641 u123 123),Z3803⟩,⟨Z573,Z1852,(R u127 Z2843 127),Z3937⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128),Z4063⟩,⟨Z1185,Z2311,Z3542,Z1185⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
