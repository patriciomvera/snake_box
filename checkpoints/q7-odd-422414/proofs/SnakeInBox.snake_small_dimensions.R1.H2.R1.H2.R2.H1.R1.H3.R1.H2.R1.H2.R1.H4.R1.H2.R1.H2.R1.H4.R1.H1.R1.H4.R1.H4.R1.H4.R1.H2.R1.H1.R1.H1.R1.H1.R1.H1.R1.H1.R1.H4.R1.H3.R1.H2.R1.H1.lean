import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414163272302936090) (lf 136905574121656) (lf 119860592590926)) (node (lf 10403111059) (lf 1908937) (lf 3440955) (lf 10403111059)) (node (lf 1315106070263595042) (lf 136353804779672) (lf 3187075) (lf 1315106070263595042)) (node (lf 1466419) (lf 15772246187) (lf 12482723875) (lf 1466419))) (node (node (lf 84122371432583) (lf 68723570860061) (lf 8658067569) (lf 14630559834)) (node (lf 5838659591) (lf 1679437) (lf 3490127) (lf 5838659591)) (node (lf 1908913) (lf 2072781) (lf 95667175669776) (lf 1908913)) (node (lf 133053122240658) (lf 1974479) (lf 11677769774) (lf 133053122240658))) (node (node (lf 112710479093899) (lf 4362543153) (lf 3383707) (lf 131957099724906)) (node (lf 3959644171) (lf 1728595) (lf 3514795) (lf 3959644171)) (node (lf 3288703019) (lf 15705358563) (lf 95667712540696) (lf 3288703019)) (node (lf 101717107957911) (lf 1990771) (lf 138550679928886) (lf 101717107957911))) (node (node (lf 927837190414786698) (lf 1630279) (lf 3440943) (lf 927837190414786698)) (node (lf 1812127759) (lf 1540282755446259734) (lf 3408241) (lf 1812127759)) (node (lf 35737416622125) (lf 66528037642343) (lf 95667980976156) (lf 35737416622125)) (node (lf 12953526455) (lf 68727597867093) (lf 12885729344) (lf 12953526455)))) (node (node (node (lf 9799024774) (lf 103916399583387) (lf 1711438235534524524) (lf 131955220676686)) (node (lf 14161240211) (lf 58829979623499) (lf 3350935) (lf 14161240211)) (node (lf 56628540137479) (lf 1558297154224275530) (lf 3416479) (lf 56628540137479)) (node (lf 32439284424723) (lf 62129722712141) (lf 14630469667) (lf 32439284424723))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 8657969217) (lf 133055537627226)) (node (lf 118209782145171) (lf 1941709) (lf 3408215) (lf 118209782145171)) (node (lf 1400875) (lf 6376087639) (lf 113259361976336) (lf 1400875)) (node (lf 4094107701) (lf 1925295) (lf 133052584837166) (lf 4094107701))) (node (node (lf 5301739535) (lf 106115490054320) (lf 3522847) (lf 133057014022256)) (node (lf 102814874558611) (lf 63228026216531) (lf 3342691) (lf 102814874558611)) (node (lf 1433647) (lf 860261) (lf 10201096216) (lf 1433647)) (node (lf 101167352037526) (lf 1666395641519685682) (lf 117660227125306) (lf 101167352037526))) (node (node (lf 401425) (lf 56630687948871) (lf 3162419) (lf 401425)) (node (lf 237593) (lf 14430036119) (lf 3391859) (lf 237593)) (node (lf 62125695688721) (lf 16712016103) (lf 10469531676) (lf 62125695688721)) (node (lf 16711622839) (lf 16645005554) (lf 133053792796736) (lf 16711622839)))) (node (node (node (lf 4764917767) (lf 103366643761306) (lf 16980549869) (lf 119861129461846)) (node (lf 3691192343) (lf 99739700883462732043010058) (lf 3547567) (lf 3691192343)) (node (lf 12282290311) (lf 14698569883) (lf 3383707) (lf 12282290311)) (node (lf 92487031301390908245950482) (lf 59930564993069) (lf 16912449571) (lf 92487031301390908245950482))) (node (node (lf 5033287691) (lf 139100906021021) (lf 3293443) (lf 16241279077)) (node (lf 828746454143238280) (lf 52232104534031) (lf 3539287) (lf 828746454143238280)) (node (lf 58827831894059) (lf 778327) (lf 126453501706256) (lf 58827831894059)) (node (lf 31339772796951) (lf 1080992568866095278) (lf 12214362166) (lf 31339772796951))) (node (node (lf 3154239495) (lf 106115490054320) (lf 3309861) (lf 138554706460786)) (node (lf 1286173) (lf 133605092909203) (lf 3506535) (lf 1286173)) (node (lf 1360113478899417102) (lf 57731273482279) (lf 10201374744) (lf 1360113478899417102)) (node (lf 66524279136309) (lf 134156727894226) (lf 128655343566906) (lf 66524279136309))) (node (node (lf 96766755192972) (lf 118211393151111) (lf 3408183) (lf 96766755192972)) (node (lf 532505) (lf 2040023) (lf 3277173) (lf 532505)) (node (lf 11879702673) (lf 1925227) (lf 10469810204) (lf 11879702673)) (node (lf 136902151184537) (lf 70926621122665) (lf 14362001475) (lf 136902151184537)))) (node (node (node (lf 11208417415) (lf 35738222026781) (lf 139104597409980) (lf 131955757547606)) (node (lf 3691175955) (lf 129206375243915) (lf 3293509) (lf 3691175955)) (node (lf 1450151) (lf 2072795) (lf 3506559) (lf 1450151)) (node (lf 133602945163411) (lf 131957302051020) (lf 11677491246) (lf 133602945163411))) (node (node (lf 11476787339) (lf 1581121) (lf 3449251) (lf 131956831289446)) (node (lf 50029725442059) (lf 7583948873) (lf 3473755) (lf 50029725442059)) (node (lf 129205167055019) (lf 106993846205060452603936802) (lf 136349106503696) (lf 129205167055019)) (node (lf 1396146674501828630) (lf 8657969261) (lf 126456051843126) (lf 1396146674501828630))) (node (node (lf 113809185431691) (lf 811075) (lf 3162411) (lf 113809185431691)) (node (lf 12684861581) (lf 7852433491) (lf 3391851) (lf 12684861581)) (node (lf 11745452199) (lf 1612345848116068390) (lf 133051108442136) (lf 11745452199)) (node (lf 66524816023605) (lf 2007157) (lf 12885450816) (lf 66524816023605))) (node (node (lf 3422740499) (lf 598087) (lf 3211577) (lf 3422740499)) (node (lf 319523) (lf 2040009) (lf 3408249) (lf 319523)) (node (lf 12953460881) (lf 1630362445917470762) (lf 133051376877596) (lf 12953460881)) (node (lf 33539064422427) (lf 1693423836756607032) (lf 16107044931) (lf 33539064422427))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 2072701) (lf 13825253454)) (node (lf 12013723795) (lf 1646729) (lf 3473723) (lf 12013723795)) (node (lf 1368103) (lf 1794139) (lf 3219847) (lf 1368103)) (node (lf 32439284441139) (lf 1062978719843958954) (lf 12885426211) (lf 32439284441139))) (node (node (lf 9731907719) (lf 68723839311925) (lf 8658067521) (lf 126458467762266)) (node (lf 5838921751) (lf 630859) (lf 3539279) (lf 5838921751)) (node (lf 1515657) (lf 1679517) (lf 100065222246416) (lf 1515657)) (node (lf 133053390676114) (lf 1974447) (lf 126455514972206) (lf 133053390676114))) (node (node (lf 112160656171146) (lf 11806492703664571351088) (lf 3408159) (lf 133056611369066)) (node (lf 6107127819) (lf 50033618231379) (lf 3162467) (lf 6107127819)) (node (lf 4094009387) (lf 16242229475) (lf 100065759117336) (lf 4094009387)) (node (lf 100617327796375) (lf 64329148424243) (lf 105565599039546) (lf 100617327796375))) (node (node (lf 927837190414786694) (lf 47834058006599) (lf 3457327) (lf 927837190414786694)) (node (lf 6375563279) (lf 12617996332616565440534) (lf 3441009) (lf 6375563279)) (node (lf 62125695688749) (lf 66527500755017) (lf 100066027552796) (lf 62125695688749)) (node (lf 106115288719513) (lf 68727597867061) (lf 126456722931776) (lf 106115288719513)))) (node (node (node (lf 1105927) (lf 102816351084699) (lf 14020102025498824900668) (lf 133054732320846)) (node (lf 14161436819) (lf 58829979639883) (lf 3375425) (lf 14161436819)) (node (lf 10846928735012479320070) (lf 1558297154224275482) (lf 3441021) (lf 10846928735012479320070)) (node (lf 63225878470707) (lf 62129722712109) (lf 15435874339) (lf 63225878470707))) (node (node (lf 13490069641) (lf 68723570745373) (lf 3162371) (lf 136354072559706)) (node (lf 118209782145159) (lf 1679501) (lf 3424599) (lf 118209782145159)) (node (lf 32438747504683) (lf 6376087631) (lf 117657408552976) (lf 32438747504683)) (node (lf 7852204085) (lf 1892559) (lf 136351119769646) (lf 7852204085))) (node (node (lf 43433863553039) (lf 12953551032) (lf 3178789) (lf 136355548954736)) (node (lf 102814874558603) (lf 50033618214931) (lf 3359079) (lf 102814874558603)) (node (lf 26941189349415) (lf 893029) (lf 113259898847256) (lf 26941189349415)) (node (lf 100617260679318) (lf 1666395090623021106) (lf 119859250413626) (lf 100617260679318))) (node (node (lf 792713258540826760) (lf 47834057990151) (lf 3277107) (lf 792713258540826760)) (node (lf 237585) (lf 118211661586583) (lf 3424627) (lf 237585)) (node (lf 62126769446929) (lf 136905372803273) (lf 113260167282716) (lf 62126769446929)) (node (lf 136901614297241) (lf 16913441010) (lf 136352327729216) (lf 136901614297241)))) (node (node (node (lf 10134610055) (lf 846779546229620890) (lf 139104664527037) (lf 14362124374)) (node (lf 5838675991) (lf 120410416455883) (lf 3178821) (lf 5838675991)) (node (lf 15503646887) (lf 120410684874907) (lf 3408255) (lf 15503646887)) (node (lf 92487031319405306755432466) (lf 68727060930637) (lf 100067235512366) (lf 92487031319405306755432466))) (node (node (lf 2885902347) (lf 139101174472861) (lf 3326211) (lf 16643981413)) (node (lf 1269787) (lf 12322848423038629232654) (lf 3359067) (lf 1269787)) (node (lf 58827026554891) (lf 778319) (lf 128652524994576) (lf 58827026554891)) (node (lf 31339772698647) (lf 1974385) (lf 113261912113206) (lf 31339772698647))) (node (node (lf 5301723143) (lf 581699) (lf 3326245) (lf 138555109113976)) (node (lf 4093878299) (lf 119861130453138) (lf 3539303) (lf 4093878299)) (node (lf 1360113478899384334) (lf 56631493189671) (lf 126454038577176) (lf 1360113478899384334)) (node (lf 35737953558553) (lf 134156727894194) (lf 131953878499386) (lf 35737953558553))) (node (node (lf 96766755192968) (lf 963883583378350214) (lf 3424567) (lf 96766755192968)) (node (lf 532497) (lf 1761433) (lf 3309941) (lf 532497)) (node (lf 106114751783057) (lf 59930565173291) (lf 126454307012636) (lf 106114751783057)) (node (lf 1531963) (lf 66528306077753) (lf 14630469699) (lf 1531963)))) (node (node (node (lf 13355901063) (lf 68723839311931) (lf 1056863) (lf 133055269191766)) (node (lf 5838659603) (lf 120410416439435) (lf 3342661) (lf 5838659603)) (node (lf 1515687) (lf 1794205) (lf 3539327) (lf 1515687)) (node (lf 133603213598867) (lf 138554371817676) (lf 113261375242286) (lf 133603213598867))) (node (node (lf 11476885643) (lf 35738222010417) (lf 3482023) (lf 133056342933606)) (node (lf 50031738724379) (lf 7583948817) (lf 3490139) (lf 50031738724379)) (node (lf 129205167022219) (lf 106994141352965631956762658) (lf 138548129792016) (lf 129205167022219)) (node (lf 1396146674501730326) (lf 7584194609) (lf 128655075131446) (lf 1396146674501730326))) (node (node (lf 96216999387271) (lf 11953940565911115726914) (lf 3309867) (lf 96216999387271)) (node (lf 221207) (lf 47834326425623) (lf 3457387) (lf 221207)) (node (lf 11745452175) (lf 1612345298024710182) (lf 136349643374616) (lf 11745452175)) (node (lf 66524816023577) (lf 68727597867123) (lf 113262583201856) (lf 66524816023577))) (node (node (lf 5570224147) (lf 7047028807) (lf 3309881) (lf 5570224147)) (node (lf 352291) (lf 1646745) (lf 3424633) (lf 352291)) (node (lf 16174817457) (lf 1630362445917274154) (lf 136349911810076) (lf 16174817457)) (node (lf 32439015923739) (lf 1693423836756508728) (lf 16643981379) (lf 32439015923739))))) (node (node (node (node (lf 1204359) (lf 103916399648939) (lf 70926889558125) (lf 126457662455886)) (node (lf 14161207443) (lf 1663051) (lf 3506491) (lf 14161207443)) (node (lf 30239724199943) (lf 52232909840411) (lf 3375485) (lf 30239724199943)) (node (lf 63225610018867) (lf 1941613) (lf 13825064995) (lf 63225610018867))) (node (node (lf 10268778631) (lf 68723839311917) (lf 8658034801) (lf 128657491050586)) (node (lf 100615582834823) (lf 893005) (lf 3244369) (lf 100615582834823)) (node (lf 1908921) (lf 2072733) (lf 102264245534736) (lf 1908921)) (node (lf 3825639475) (lf 1925351) (lf 128654538260526) (lf 3825639475))) (node (node (lf 1171471) (lf 106115557171377) (lf 3440927) (lf 136355146301546)) (node (lf 6107389979) (lf 63227757764691) (lf 3260771) (lf 6107389979)) (node (lf 7315234859) (lf 16242262243) (lf 102264782405656) (lf 7315234859)) (node (lf 101167352135846) (lf 1666395641519816786) (lf 12482797626) (lf 101167352135846))) (node (node (lf 927837190347636870) (lf 56630151028807) (lf 3522863) (lf 927837190347636870)) (node (lf 6375530511) (lf 14430134471) (lf 3457393) (lf 6375530511)) (node (lf 35737416622097) (lf 66528037642313) (lf 102265050841116) (lf 35737416622097)) (node (lf 136902151184567) (lf 112434676543674628493180980) (lf 128655746220096) (lf 136902151184567)))) (node (node (node (lf 1543626759) (lf 103366643826858) (lf 1711438235534524476) (lf 136353267253326)) (node (lf 1237015) (lf 50033081278475) (lf 3473729) (lf 1237015)) (node (lf 12282355879) (lf 1558297154224209946) (lf 3473789) (lf 12282355879)) (node (lf 63225610002451) (lf 68726792478797) (lf 15704342563) (lf 63225610002451))) (node (node (lf 1812062219) (lf 106115557187741) (lf 3187075) (lf 138553095848026)) (node (lf 963853893275631750) (lf 1695823) (lf 3473751) (lf 963853893275631750)) (node (lf 58827026571307) (lf 778331) (lf 119856431841296) (lf 58827026571307)) (node (lf 1499191) (lf 1892527) (lf 138550143057966) (lf 1499191))) (node (node (lf 3154239499) (lf 12953551024) (lf 3195173) (lf 138554572243056)) (node (lf 120409073885339) (lf 102158438020455122562727954) (lf 3424615) (lf 120409073885339)) (node (lf 25841409253391) (lf 958565) (lf 117657945423896) (lf 25841409253391)) (node (lf 1515577) (lf 134706483716275) (lf 12483076154) (lf 1515577))) (node (node (lf 79724123619464) (lf 56630151012359) (lf 3309875) (lf 79724123619464)) (node (lf 532509) (lf 118211594469526) (lf 3473779) (lf 532509)) (node (lf 11216124835161333661712) (lf 16712081641) (lf 117658213859356) (lf 11216124835161333661712)) (node (lf 12953526425) (lf 16913465589) (lf 138551351017536) (lf 12953526425)))) (node (node (node (lf 11208351879) (lf 102816283967642) (lf 16980549821) (lf 126458199326806)) (node (lf 47830433718279) (lf 113813212455051) (lf 3227973) (lf 47830433718279)) (node (lf 100617059360903) (lf 120410617757850) (lf 3441023) (lf 100617059360903)) (node (lf 102816619585683) (lf 68727060930605) (lf 102266258800686) (lf 102816619585683))) (node (node (lf 9597722763) (lf 138551150198940) (lf 3350935) (lf 16912449637)) (node (lf 3959660571) (lf 113813011087502) (lf 3391835) (lf 3959660571)) (node (lf 90068884532266470469812234) (lf 1859683) (lf 131951059927056) (lf 90068884532266470469812234)) (node (lf 30239992635415) (lf 7584194665) (lf 117659958689846) (lf 30239992635415))) (node (node (lf 5301985295) (lf 614467) (lf 3211559) (lf 5301985295)) (node (lf 103914386186389) (lf 133055269986450) (lf 3342697) (lf 103914386186389)) (node (lf 1360112928808026126) (lf 1612345848116297798) (lf 128653061865496) (lf 1360112928808026126)) (node (lf 66524816023607) (lf 134156727763122) (lf 136351925076026) (lf 66524816023607))) (node (node (lf 96766755176584) (lf 1035941177416278150) (lf 3506487) (lf 96766755176584)) (node (lf 1946361873) (lf 16711868617) (lf 3252619) (lf 1946361873)) (node (lf 132504104607919) (lf 58830516477995) (lf 128653330300956) (lf 132504104607919)) (node (lf 33539064487979) (lf 1693423836756607080) (lf 15435874371) (lf 33539064487979)))) (node (node (node (lf 13356032135) (lf 68723570860085) (lf 25636634718) (lf 136353804124246)) (node (lf 47832446984211) (lf 1053955576194228362) (lf 3342667) (lf 47832446984211)) (node (lf 1515697) (lf 14698520733) (lf 83572547584016) (lf 1515697)) (node (lf 102266796662930) (lf 1974507) (lf 117659421818926) (lf 102266796662930))) (node (node (lf 13624500363) (lf 4362575929) (lf 3514795) (lf 136354877866086)) (node (lf 3959644179) (lf 7583899665) (lf 3539291) (lf 3959644179)) (node (lf 128655344124075) (lf 106994141370980030466244642) (lf 85772107743256) (lf 128655344124075)) (node (lf 1396146124410372118) (lf 13577380161132188991536) (lf 131953610063926) (lf 1396146124410372118))) (node (node (lf 113809185431687) (lf 1679561) (lf 3359023) (lf 113809185431687)) (node (lf 221199) (lf 1540282755446358086) (lf 3285391) (lf 221199)) (node (lf 792729753094504590) (lf 1044962122311188646) (lf 138548666662936) (lf 792729753094504590)) (node (lf 11511056563710617616408) (lf 66528306159701) (lf 117660629778496) (lf 11511056563710617616408))) (node (node (lf 3422773267) (lf 860233) (lf 3359035) (lf 3422773267)) (node (lf 417827) (lf 2039961) (lf 3449251) (lf 417827)) (node (lf 16174686353) (lf 1630361895557480490) (lf 138548935098396) (lf 16174686353)) (node (lf 1414163272303001642) (lf 16712114409) (lf 16912449603) (lf 1414163272303001642))))) (node (node (node (node (lf 1204363) (lf 103916399648923) (lf 68727329366077) (lf 128656685744206)) (node (lf 12013756563) (lf 50033081294923) (lf 3522875) (lf 12013756563)) (node (lf 56628540203047) (lf 50033349713947) (lf 3391869) (lf 56628540203047)) (node (lf 63225878454323) (lf 68727060930667) (lf 14362001443) (lf 63225878454323))) (node (node (lf 10268844169) (lf 68723839311901) (lf 8658034753) (lf 131956025983066)) (node (lf 118209782161559) (lf 1679563) (lf 3277139) (lf 118209782161559)) (node (lf 1908873) (lf 138553096503452) (lf 105562780467216) (lf 1908873)) (node (lf 7852171315) (lf 1925327) (lf 131953073193006) (lf 7852171315))) (node (node (lf 3154255887) (lf 106115490054320) (lf 3490079) (lf 138554169589866)) (node (lf 50031738707979) (lf 63228026200147) (lf 3309923) (lf 50031738707979)) (node (lf 7315365933) (lf 827491) (lf 105563317338136) (lf 7315365933)) (node (lf 101167352135830) (lf 1666395641519816754) (lf 113262180548666) (lf 101167352135830))) (node (node (lf 1187857) (lf 56630687899719) (lf 3244337) (lf 1187857)) (node (lf 1288081172219478030) (lf 14430134423) (lf 3482023) (lf 1288081172219478030)) (node (lf 62126769446959) (lf 13282196226605860028488) (lf 105563585773596) (lf 62126769446959)) (node (lf 12416639129) (lf 139104933028083) (lf 131954281152576) (lf 12416639129)))) (node (node (node (lf 4764852231) (lf 103366643826842) (lf 1711438235534458940) (lf 138552290541646)) (node (lf 47830433718291) (lf 58829979607051) (lf 3522881) (lf 47830433718291)) (node (lf 11745419399) (lf 12765570287405265141786) (lf 3359103) (lf 11745419399)) (node (lf 92484965266054652776169490) (lf 68726792478765) (lf 16107044899) (lf 92484965266054652776169490))) (node (node (lf 2885804043) (lf 139101174472891) (lf 3260675) (lf 16107044965)) (node (lf 1253401) (lf 43435743043599) (lf 3490135) (lf 1253401)) (node (lf 32438747488267) (lf 6376054863) (lf 9664503824) (lf 32438747488267)) (node (lf 31339772796967) (lf 1695919) (lf 105565330604086) (lf 31339772796967))) (node (node (lf 5301723147) (lf 12953518256) (lf 3227941) (lf 136355683172466)) (node (lf 120409073868939) (lf 133605361377491) (lf 3457383) (lf 120409073868939)) (node (lf 1360113478899417126) (lf 1892455) (lf 119856968712216) (lf 1360113478899417126)) (node (lf 31339772813337) (lf 134706483585203) (lf 126456320278586) (lf 31339772813337))) (node (node (lf 792713258540826760) (lf 56630687883271) (lf 3359031) (lf 792713258540826760)) (node (lf 204817) (lf 1761481) (lf 3506547) (lf 204817)) (node (lf 12953460911) (lf 16175145161) (lf 119857237147676) (lf 12953460911)) (node (lf 16711688377) (lf 2039929) (lf 13825065027) (lf 16711688377)))) (node (node (node (lf 13355835527) (lf 1548349) (lf 16980484285) (lf 128657222615126)) (node (lf 47832447000599) (lf 129207314784459) (lf 3260741) (lf 47832447000599)) (node (lf 127005875364007) (lf 1794253) (lf 3473791) (lf 127005875364007)) (node (lf 133603213631667) (lf 139104396091597) (lf 105564793733166) (lf 133603213631667))) (node (node (lf 10403045515) (lf 138551351550108) (lf 3416479) (lf 128658296356966)) (node (lf 6107144219) (lf 7583948877) (lf 3440987) (lf 6107144219)) (node (lf 102816082649227) (lf 63229100089443) (lf 133050571571216) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 62129722695729) (lf 119858981978166) (lf 1396146674501828646))) (node (node (lf 96216999387275) (lf 680003) (lf 3326247) (lf 96216999387275)) (node (lf 103914386186381) (lf 133055538421906) (lf 3359083) (lf 103914386186381)) (node (lf 11879702699) (lf 1612345848116297766) (lf 131951596797976) (lf 11879702699)) (node (lf 66524279136281) (lf 133605831098546) (lf 138550948364346) (lf 66524279136281))) (node (node (lf 1812127763) (lf 1646665) (lf 3522871) (lf 1812127763)) (node (lf 4362313753) (lf 14430052505) (lf 3375481) (lf 4362313753)) (node (lf 132503030849681) (lf 1630362445917470794) (lf 131951865233436) (lf 132503030849681)) (node (lf 33539064487963) (lf 13872528070710125199416) (lf 15704342595) (lf 33539064487963)))) (node (node (node (lf 7305658333200028598407) (lf 68723570860077) (lf 8658067577) (lf 138552827412566)) (node (lf 3691175943) (lf 1053962173263995018) (lf 3457359) (lf 3691175943)) (node (lf 1450121) (lf 16980336797) (lf 85771570872336) (lf 1450121)) (node (lf 133053390700723) (lf 1974503) (lf 119858445107246) (lf 133053390700723))) (node (node (lf 7453250302387237781643) (lf 4362575921) (lf 3547567) (lf 138553901154406)) (node (lf 6107127827) (lf 1513252360850833424) (lf 3318163) (lf 6107127827)) (node (lf 128654538793098) (lf 133606435250403) (lf 10200834072) (lf 128654538793098)) (node (lf 101717107957927) (lf 132506990739632) (lf 136351656640566) (lf 101717107957927))) (node (node (lf 113811198713999) (lf 1671368) (lf 3408175) (lf 113811198713999)) (node (lf 778267) (lf 1540282755446358038) (lf 3375473) (lf 778267)) (node (lf 1450033) (lf 1908841) (lf 10469269532) (lf 1450033)) (node (lf 11511308769138242387992) (lf 68727329415253) (lf 119859653066816) (lf 11511308769138242387992))) (node (node (lf 12013707411) (lf 1646791) (lf 3391803) (lf 12013707411)) (node (lf 811043) (lf 16711753881) (lf 3473785) (lf 811043)) (node (lf 132504104607889) (lf 15772442795) (lf 11677319203) (lf 132504104607889)) (node (lf 1414163272303001626) (lf 16712114361) (lf 117661569302606) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae0b4816b0b2d 0x5ac29081670a4d 0x3e407f835682d7 0x195602381508a43) (w 0x1182265c5110995 0x1444245465789fa 0x123e21f848e8cb3 0x13ea32dc0b3041d)) (q (w 0x13f4271465d89fa 0xbdc12f44e389f6 0x13ee288845c85ef 0x173a32fc36107e9) (w 0x1072330c623018a 0x13da331c4410a1e 0x144428746658a22 0xd5426584f68ccf))) (q (q (w 0x11f2334c3610cbe 0x12fc228466b8a22 0x19b612d81010932 0xd6c337c43b099d) (w 0x19ce08d81c68ce3 0x199c27b46758396 0x197c33bc41d0ccf 0x117632c845c8cf3)) (q (w 0x112232cc66508dd 0x41c0a74449887e 0x19ee0cb820c8ccb 0x54233ec5190839) (w 0x1404234467f8262 0x64608081910896 0xef2234c21b0485 0xd84271c3fb09c6)))) (q (q (q (w 0x196a340c41f070e 0x13d424a465b842e 0x1a0e0f380b0892b 0x6f224fc4e7093d) (w 0x5ec127468583f6 0x128626084a08d0f 0x2221cc43908e5 0x12ca344c0c90196)) (q (w 0x10f424244b38a22 0x1a36284847e8d17 0x1412345c68b0975 0x8d412544b38966) (w 0x1a4621a849a8d1f 0x97a349c5150839 0x1a5e17d86958642 0x54c34cc43b08c5))) (q (q (w 0xebc2cb448d891a 0xcc430f469b8bb6 0x1a7e19885fe8d3b 0x1a7a350c3310bb9) (w 0x1444237469f8666 0x11d621e84748d47 0x145a352c4fd0955 0x107423186a789ce)) (q (w 0x1192354c15308c7 0x12c40a98465887e 0x16d40ea861c8d57 0x142428346ad8bba) (w 0x10f621e84468d5f 0x10d6080843508a5 0x7fc223c68d08e1 0x142425a4453837a))))) (q (q (q (q (w 0x17aa359c4a90d63 0x187235ac423083e 0x10a42f546b7884e 0x195c23946b9884a) (w 0x195e198859c88e7 0x1aee198832d0c21 0x89e2b082270b59 0xd6235ec32d0c55)) (q (w 0xcc430e46bf86c2 0x173c05a85728d83 0x146626085188d87 0x135a272c43b09c9) (w 0x1b1627b84d78a22 0x1b1e11081310401 0x7a275c4fd09d5 0x41c311401f84e2))) (q (q (w 0x13dc1fd42718b6e 0x11ce23981548d93 0x112c365c5010855 0x13a2366c1010002) (w 0x7542f244e98a12 0xa141bb46cf8c8a 0x10b421580008da3 0x110423781b88857)) (q (w 0xf22216c4f70302 0x19641fd446f87b6 0x7542ad46598376 0x4c42d541d383a6) (w 0x41c0aa46d38baa 0x10fe21f84868dab 0xd6a243c3db0819 0x19ac28246d7820e)))) (q (q (q (w 0xe161c2840a8db3 0xfea364c3610d91 0x111c0db46db86c2 0x1b7e22381fc8dbb) (w 0xdea273c4e709b5 0x142426c46e18262 0x1b8e21f81fc89b3 0x183a372c107036d)) (q (w 0x59429a46e787b6 0x5960a481670b4e 0x103a36dc41b0db5 0x75c2f546e9870e) (w 0x1bb6177825e8dd7 0x1bb2377c4fd0999 0xc5c12f46f1862e 0xcb437885de8de7))) (q (q (w 0x7415a46a18d42 0xbe412f46f5802a 0x1be609885c28def 0xef40a7835106f1) (w 0x10ec26f845f09b6 0x11fc2418441086e 0x8841c3820108fa 0xfe21a8c1310836)) (q (w 0xcdc2f2443787b6 0x139c1bd443b8bc6 0x11f634c81508883 0x96c00086cb0925) (w 0xeb41d4834088ff 0x60c0c486cc8927 0x1b2e20a83ec89b7 0x93437dc11d0495)))))) (q (q (q (q (q (w 0x1bfe0cb81ca8dfb 0xa7a380c25d0601 0x85214fc3a7054e 0x7841254703832e) (w 0x166c197859c8e0b 0x184405d856c8e0f 0x1674194859e8e13 0x1c3620a82368e17)) (q (w 0x9ca015c02b04bd 0x2ac004427384fe 0xa9c18a470f8152 0x1c4e0cb83d68e23) (w 0x1c5620e866707f1 0x1ac4289471787b6 0x1c6e20e83090e33 0x1c76143828d08fd))) (q (q (w 0xdda1cdc2a90735 0x1254252471f870e 0x11fa15fc2bf04b6 0xb7404d84958586) (w 0xb2c24a44a585c2 0x1c8617d825e892b 0x1c8e14580b70619 0x1c9628e80eb0a79)) (q (w 0x12ec1e284c109dd 0x1c9e0cb83d289df 0x1c0a23ac475095d 0x5e412747298276) (w 0x1cb60f0824e8e57 0x144c20e472f82f6 0x1cce28385090e63 0x146620e8519095d)))) (q (q (q (w 0x1ccc204473585c2 0x4440f381c88e6f 0x141c28485128e73 0x126e24d825a8a0f) (w 0x1cee0398123049d 0x1ce239ec0a30e69 0x1a9c2674739814a 0xd84267c355083a)) (q (w 0x130425746a78b4e 0x1074283840e895f 0x1cfe21f851a8a0f 0x11da3a0c41d0406) (w 0x6e428d84778922 0x25c0eb8491883a 0x1d1611085068e87 0x93a3a3c22103fd))) (q (q (w 0x4941274749839a 0x1d360bd824c8e97 0x1d023a7c4770379 0x145c20e4751818a) (w 0x19de33b83fa8a2f 0xd841aa475383ae 0x1d5e0f081c48eab 0xf4a3acc51905b9)) (q (w 0x7940e4475b87da 0x1d7e34a85ac8ebb 0xc5c2cf47618842 0x1c74061830c8ec7) (w 0xb2c16180a1094a 0x142425a82dd05c2 0x145427e84ab0a26 0x16842bf85990572))))) (q (q (q (q (w 0x168c13485a70542 0x97c2d38761083a 0x16741d3859b0e0e 0x129612f876305e2) (w 0x16b2255c0c50619 0x126412d47658642 0x1d9e196841c8933 0x75c3b3866707f5)) (q (w 0xf6419a83d08ccf 0x13dc266865f06aa 0x143c28a851109fa 0xf423b4c361084a) (w 0x1da420e476b87da 0x168c2d385ab084a 0x96c34884568ed3 0x197c1ab83e10216))) (q (q (w 0x144427e84f7099a 0x199c3b3850f0a2a 0x10942d0857f0b32 0x1dac19a85ab06c2) (w 0x1da4132826d0806 0x1d8c2d185a70656 0xe9c2cd82f30a82 0x996252825f0542)) (q (w 0xe9c2cd8269099d 0x16ac1b084250652 0x1dac19a85a30b4e 0x9942ce84a50806) (w 0xe743af825f0ec6 0x9b626084ba84cb 0x1072252c0cf0629 0x19e42d344bb8e7e)))) (q (q (q (w 0x133635385a28983 0x7fa260c4c10b45 0x9a426644bb8976 0x107438c830a899b) (w 0x13f6116820e899f 0xc2a132c3a504c9 0x142425a850f816e 0xb0425ac41d0a26)) (q (w 0xcac12f83230ac2 0x9941d3859b0b3e 0x144626085aa8a13 0x144e0e380190389) (w 0x167438382690eb1 0x9941608509059e 0x1d841d3859b0b46 0x197a284c39d0b4e))) (q (q (w 0xd341f24515884a 0xa4612a829087cb 0xd9a09ac0fb0269 0x3f40c943678692) (w 0x63e07e818e8327 0xb32085c0f90215 0x3fc19d42cd84ae 0xce607f83388677)) (q (w 0x19a219ec0ff0679 0x3f40c8465f884a 0x199e12a871c8323 0x224ac2570929) (w 0x10cc00044318862 0x621780008867 0x402217c44b0201 0x113c080444b889a))))))) (q (q (q (q (q (q (w 0x4062288100889b 0x107212dc49704b5 0x1404261441d8a36 0x11462808458889f) (w 0x1132225c5030895 0x1374262444d89ea 0x626e800088b3 0x10c212dc4dd04b5)) (q (w 0x12fc24c4431897e 0x115e2448456892f 0xcea219c4890865 0x96419c433b84b2) (w 0xcf612c833c8673 0xce219dc3470675 0xd1c19e4339868e 0x11a62118468867b))) (q (q (w 0x1422244c3310e79 0x2ec3a34499874a 0x12641a083d0897f 0x8ee11d83f68987) (w 0x1abc27b83bd0816 0x145c398866309ca 0x13761918560898b 0x12fe398868d097e)) (q (w 0x13d60eb80910921 0x164a280c32d0b3d 0x13d60c0819709ea 0x13d42ca84bf0ec9) (w 0x167c17985410a02 0xf4c04582d30302 0x130c12f84990682 0x1ac439844f58b56)))) (q (q (q (w 0x1426145871a8a07 0xb7c04b86750b25 0x214045867d095e 0x167438582d30a82) (w 0x130c16082f105fa 0x107c3af44c389ea 0xb4c04583d289eb 0x13d42d582f10a37)) (q (w 0x12641a084c307a2 0xd04190876a8987 0x19b227ac49904be 0xe3c1bb466986c6) (w 0x125c24a8101051e 0x73c084835304ce 0x12440de82e10586 0x65c2c9809705be))) (q (q (w 0x165426c84af08ee 0x12fc398867d083a 0xbf42ce870b0a82 0x16841eb818105e2) (w 0x168c1a0857f0b32 0x16942cf825f0542 0x13d41f385ad0932 0xec09f41098986)) (q (w 0x12fe34a83ec839f 0x85227ac0850ce9 0x1c0448675827e 0x103432d830a8d23) (w 0x198c39885050d62 0x1a9e0fc837a8cb7 0x164a383c4bf0985 0x12bc16f809709ea))))) (q (q (q (q (w 0x1c2c16985410cfa 0x1c1c17882fd0b3a 0x130c08482c1079e 0x16ac20f87648213) (w 0x5ec1df43cf84be 0x97c15483fd0e0f 0x108421185a70b2e 0x4241e783e70b5a)) (q (w 0xb7a084c6f30986 0x166a1e7c5190126 0x139c28b44c38756 0x1c2e2d285a70e3e) (w 0x11fa38cc2250869 0x1c8a38dc26b04c6 0x21416945038a06 0x73e0e7820e8e3b))) (q (q (w 0x140c26e473d841a 0x85c20744dd8b4a 0x1cc40e686af0496 0x65c2c980970922) (w 0x137412f45038302 0x126608484c30932 0xf52261c1ed0495 0x98c24a44dd8582)) (q (w 0x169c1c3850684c7 0x12643b145078b4a 0x4640e2449984be 0x1d1e09f87028e7f) (w 0x97c24c83170a01 0x1d841cf85a68933 0x1032084c4990212 0x12cc18544998e66)))) (q (q (q (w 0x1d660e6824a8967 0x134225ac2c90969 0x9a41aa830904da 0x57c3a444d18516) (w 0x2ec259840c8e93 0x88424c44b38442 0x1d861e1840c8933 0x196c27481810791)) (q (w 0xf3c2a0465b8e62 0xddc27384ac879f 0xa2c134833705ba 0x1b1438f44ad8592) (w 0x1b161ed83370a2a 0x1d8e1ed83a50981 0x1d961ca83930cd9 0x13d23b3c2170495))) (q (q (w 0x1ac439144f58116 0xc223b4c7310b4a 0x78c12544ef89de 0x5e00b82ec83c7) (w 0xf6c259865b0b29 0x165a259c3230ac2 0x7340ed840d0ece 0xf6c39887170d5e)) (q (w 0xb242ce82f30a82 0x4242d4825f0966 0x12ce2cf875f0b56 0xaca32dc3870811) (w 0x1d7e13582e1001a 0xfd41fd81ab07c9 0x1db608981c887cb 0xb74170807b0599)))))) (q (q (q (q (q (w 0x99413b825a80f7 0xb7403d82c1094e 0x1ee2d485990b42 0x96e16f82c107a1) (w 0x196a132c17f049d 0x8bc10842cd87b6 0x196e0d08214894f 0x8423b7c1810371)) (q (w 0x12642b047718196 0x16a42d583db0636 0x7dc20644998b5a 0x1ac435783c90616) (w 0xb24349873109d6 0xf6c2ce84990b3e 0x16542d585ad0b52 0xf8c1f0866c83ef))) (q (q (w 0x103c206838f071a 0xe742d287310d5e 0x16ac2bf85990b42 0x1584110810904ee) (w 0x16542d681f70636 0xf2626685a2871b 0x125c263833d074a 0x103c206839307c2)) (q (w 0x141c1b887310d5e 0x1584110838d0b4e 0x16ac2cc85a10636 0xf042ca859d0b5a) (w 0xe360fb810904ee 0xb041cf83410ed5 0x7dc1c6859f0a12 0xb721c9c39d0b4a)))) (q (q (q (w 0xcd424cc76b0582 0xe942d183c904d2 0x1a940fb859d0b56 0xc320fbc3930d26) (w 0x141c14583870d4e 0x16542d681f70b4a 0x1364358838d0b3e 0x7de1c985a70e62)) (q (w 0xe3612581cd0e29 0x103410b82270b2e 0x16ac2d483db0636 0x89e39886af0b5a) (w 0x89c2cf82c90a11 0x16a42ce839d0b4a 0xe4e13482dc844f 0x168c1a082690931))) (q (q (w 0x1a4c352859d073e 0x1692113c227073a 0x16b42d382cd0ec6 0x1a4224cc7310d5e) (w 0x12642d444cd8116 0x158224cc5ab044e 0x85c206459581ee 0xe3639886af071a)) (q (w 0xe1c10b85030e79 0x140e2d385a50a0e 0x168c13482b700f5 0xe341f08503074a) (w 0xbec2a085950b2e 0x7dc2ce85ad0b56 0x89c2d386930d4a 0xc0c24c81090782))))) (q (q (q (q (w 0x113c19d407b8636 0x894145842f0e16 0x1d941d2840f0b4a 0xd841f183e10b46) (w 0x15040ed83fb0e2a 0x15fc2cc85a105f6 0x1a4c32e85ad0b56 0xf042d387310d5e)) (q (w 0x8962cb810904ee 0xd8428183a50b45 0x169c17d83fb0a82 0x73408486930cba) (w 0x16ac112822d0496 0x89c0fb859d0b5a 0x1264084825d064e 0x1d9203dc07b0b3e))) (q (q (w 0x10340fbc3e307c2 0xbbc2594225881e 0xbbc03d825f062e 0xbbc2ce407b80f6) (w 0xc642b0859f096a 0x16a403d8695064a 0x15841ce8768844f 0x1ec18c859f064a)) (q (w 0x25422b810a8607 0xd6417084c903ae 0xd84134833d07f6 0xdc41d285a30792) (w 0x1a9411383c10b56 0x169c349865d0dde 0xadc05c8494812b 0xa2c284875f061a)))) (q (q (q (w 0x16742a080950b4a 0x1ac424f82ef05f6 0x1a4c39885170d4a 0x158413b857f0b42) (w 0x42418c859f064a 0xc0c2d3807b044e 0x2560cb81c480f7 0x97a05cc1a30395)) (q (w 0xbfc12f422785ea 0x7c60f8824a85eb 0x83410880870341 0x1a4c27583c485ff) (w 0xe3618b86f68607 0x72a1e4c07b0b3e 0xb241c94457832a 0xb2417e83ce8727))) (q (q (w 0x1ec1e7c2f10b3a 0xe4a1e4c3c90b52 0x65c10744998a32 0x12d628d83d08967) (w 0xf24281c2f90211 0x36c185407b80f6 0x141e117820c8793 0x92a28cc1a50321)) (q (w 0xf6425a451b83ca 0xf64257825a8ac3 0x63a12dc4c10cfa 0x125c279418f88d6) (w 0xf641f3851088d7 0x144616482de89e7 0x13022cac2c905b9 0x198c364469187b6)))))))) (q (q (q (q (q (q (q (w 0x1a2e34582008d4f 0x99c1ef808f08fd 0x16541e282df0022 0xbf42ce85410592) (w 0x15fc2cc85a105e2 0x12bc275828f0512 0xcdc33e86930e16 0x16941d585a30b52)) (q (w 0x1ec2cd83a1074e 0x23e2cf85030b5a 0x1abc1d082cd0b4d 0x169404785ab0e62) (w 0x16b403d859b074e 0xbbc2b084c088ff 0xe9c1d583410742 0x23c2d5807b0b36))) (q (q (w 0x23e23f85a90212 0x23c1c686910b55 0xe842d683ab0b52 0x96a047c07b0b36) (w 0x16ac2ce85410126 0xd0417c82ef05f6 0x166c1d383a10756 0x23e047810900f6)) (q (w 0x6040e2425b8d2a 0x75c1e5859308ff 0xbec2ce85410592 0x40c0e6825b05de) (w 0xcdc1b0835707f6 0x168c37784eb0cba 0xe9c1d586930b4a 0x166c2d383cf0b56)))) (q (q (q (w 0x96e2cf85a900f6 0x96a1e7c2f90d29 0x96e03d859b0742 0xeac1a084f30969) (w 0x1ec2cd82ef074e 0xe8412d8109011e 0x23c18c807b0b36 0x23e090824e80f7)) (q (w 0x12b419b840509dd 0x4242ce85a90592 0x107c2d582f905e2 0xe742d185a50516) (w 0x1ec21085a7073e 0x96c1e785ac84b7 0x13441f884ee880b 0xfc614583370592))) (q (q (w 0x16a425a84110e0d 0xbbc140859d07e2 0x168c2d283410d2a 0x165c2d3839f073a) (w 0x10142d58427084a 0x166c03d825b0b5a 0x10fc100425b8b3e 0x101623b81ba87e3)) (q (w 0x1084256c3a10b4d 0xf3c03d85ad04b6 0x16ac21284ac8983 0x96e12d807b0982) (w 0x12b620f838d0b55 0x1ec25683190b59 0x7bc047407b84b6 0x12b61f5840084b7))))) (q (q (q (q (w 0x22260c0bb0615 0x842268c019010a 0xaec29144ef826e 0x140e0ed85be89e7) (w 0x1d922b0c221081d 0x304219457f86ca 0x30c2184593817a 0xc8c12f4597817e)) (q (w 0x5860b081008b37 0xf922cfc0cd0421 0x7b4127446b88d6 0x1c822d1c1790b43) (w 0x49c03a45a58646 0x1b1c36c86e8824f 0x62c1e345a78442 0xd5c0a583788b53))) (q (q (w 0x139433784e7077a 0x143628685ab8836 0x102a2d6c0830011 0x9fc13a4691871e) (w 0x4dc32d427585da 0x1b1e36e81fe84ff 0x2e408d81a3038d 0x1146228842e8173)) (q (w 0x6da364c465029d 0x11740a746d98316 0x9641a386cc8dbb 0x122c35181b68e0f) (w 0xfae20a83ea8e17 0xa5e14b82a90705 0x11fa252c2d50949 0x10fc0a781fd0206)))) (q (q (q (w 0x8740fe447f88ca 0xe1c20547638306 0x1dce19b83c68ed3 0x1dd62e382bb0a49) (w 0x14a602a80470a51 0x1aa2231c46302a9 0x28c16f46a9820e 0x1b96372807a8eef)) (q (w 0x176a371c6e30839 0x9a42ee477980aa 0x46c0ae477b8bc6 0xaec2e3411b823a) (w 0x1dfe3ba85d28efb 0x1e0621a84c90675 0xa723c1c3230dd9 0x72a14ec3150e22))) (q (q (w 0x1b9c3054115822a 0x190e1ed86428dcf 0x1c461ce839f0681 0x12523c2c2690b65) (w 0x152a143c28d050e 0xaa41cc47878576 0x13761ec84dc8733 0x1e2628f82bb0aed)) (q (w 0x93a12ec25d064d 0xe6420c478b83de 0x1e36117824c8733 0x5c4087805b02b9) (w 0x1c2e3858242821f 0x59c3c7c3610779 0x94608c82508f23 0x8023c9c28b0619)))))) (q (q (q (q (q (w 0x13ec3358151005a 0x4c41bc402d8262 0x1e5e0f281c48f2b 0x19c619b86710a2d) (w 0x191a3ccc16f0e59 0x20c0d1479b8516 0x1c720d1c1c9038a 0xcb425542e785ce)) (q (w 0x121e20f84868957 0x1dda374c4210dd1 0xca4288471d8662 0x45605581148a23) (w 0x143a391c32b0e45 0xcac1c9450f865a 0x1c1e07f87068727 0x12623bbc4250f21))) (q (q (w 0x10842d344998656 0x19e621286788b4f 0x1d7a38bc41f0e2d 0xd2c3b2475f865e) (w 0x15fe1a4857e8ecb 0x19a20fbc34b03ed 0x107c26246698692 0x1840018062898b)) (q (w 0x18e194859480c3 0x9fa166c4250599 0xcac284427f800e 0x5e00980168a13) (w 0xcf22cac33706ad 0x9a431f47918992 0xaec29c479d8c1e 0x7723d0c60d0f3f)))) (q (q (q (w 0x194a0eec44b08f2 0x68a23cc63f06c2 0x99c24a47a38232 0x18ec1b0864e8f4b) (w 0x18dc1b086448f4f 0x1eae145830e8f53 0x1eb620681f7081d 0x1ebe30d83db0c3d)) (q (w 0x8323d8c28b06f9 0x20410741bf837e 0x1ed60cb875a8f67 0x1ede3ad81130681) (w 0xf123dcc197012a 0xaf43b243c58592 0x1d961158100857b 0x5723ddc1190129))) (q (q (w 0x183a0dfc037037e 0x19223dec53b0576 0x9223dfc64d07b6 0x1d523e0c1ef02de) (w 0x2241eb47c3866e 0xb3e16783d08113 0x71a3e2c0810429 0x1f1e0cb80950032)) (q (w 0xe62188c31105a5 0x2a40e3439987d2 0x107c3998486838f 0xc2c26e840c87d3) (w 0x19f4331826d0a0a 0x1cce28287ac89bb 0xf6c1b0850d0815 0x1962286c3870842))))) (q (q (q (q (w 0x6e232cc1d7012e 0xcc42a647c98316 0xcb42a747cb8de2 0x123412147cb8f96) (w 0x133626683d4891b 0x90a3e6c10d0391 0x16ca22ec15108ba 0x15ba3e7c605020e)) (q (w 0x2d42ba47d1816a 0x100420983be8fa7 0xdb60bd824b06da 0x1f42209c3e70801) (w 0xdac34a47d1818a 0xdae1b68245077e 0xdb41b583ff0831 0xdac1cb86f686d7))) (q (q (w 0x28c048854c86d7 0x6e4223820286db 0x150c04985b4872f 0x1b2420e441986da) (w 0x1f5621085168d93 0x90a3ebc0a30375 0x6240de46dd8dba 0x40203bc0770fb3)) (q (w 0x10c23edc34d0356 0x5ac2f347dd809a 0x11a42f2416582ca 0x109c325416b8c8e) (w 0xe1c3ca47df8852 0x1f8e2d2856c8fc3 0x3c42a947e585e6 0x1fa60b9824c8fcf)))) (q (q (q (w 0x4fa3f5c19707a9 0xc323f6c49306fe 0x88c38c468b8d16 0xf6c1f187808447) (w 0x1e060e884348e33 0xfce1de83f30815 0x1fbe1fb84070779 0x1fc61b0810706ad)) (q (w 0x16a630d87af0b51 0x18523f9c4e706f1 0x10aa3fac107073e 0x2d42b647f78182) (w 0xe1c3f987d48ff3 0xfc61f8841c8ff7 0x100e24984030eb5 0x1ff61e983d90e29))) (q (q (w 0x3c42a680ed0fc5 0xf5a3ffc5dd0fc7 0xaec295480185a6 0xc6c2b648038c32) (w 0x1682403c0b5100b 0x8d4126480982de 0x31440386109017 0x5bc3c58402900f)) (q (w 0x37c24844038ffe 0x1a3430e81ff083e 0x10643e484710f16 0x100c30d818b0b42) (w 0x9341278217039a 0x1ffc2e485b502de 0x100e04f842a81bf 0x1aea215c16f0499))))))) (q (q (q (q (q (q (w 0x10640dc44718636 0x120421c85b51012 0x85c0e6880703fe 0x17240b7842b049e) (w 0x37e3ff80df0302 0x12ea215c3190d75 0x5bc3ff480d8316 0x2046074856c901f)) (q (w 0x187c2d0854d0466 0x9343ff880f01be 0x153206fc7ff101e 0xe7c30c480f81d2) (w 0xd9a40ac6151027 0x9ee1ab835b04f6 0x11dc0c480770975 0x49c1df4077883a))) (q (q (w 0x6da093c2a90556 0x27c36643678dbe 0x7ee0c181fb01ce 0x6dc04f81d10d99) (w 0x41c03b81fb037a 0x107423b867d087a 0x1d020fdc12b025e 0x6f236fc0bd0312)) (q (w 0x1c1a40bc15501c2 0x30410f8817020a 0x1d8c36f874103fa 0x107421f847708ca) (w 0x26404f87068183 0x107423b8107037a 0x10d4264409f8316 0xfa410e809f0672)))) (q (q (q (w 0x4bc2c3861306e2 0x27e0c580c10256 0x39a060c1310c2d 0x1fda0dac155036a) (w 0x87c082842f017a 0x1d040fe8763102e 0x107421f847708ca 0x1c1e1d3869e8dbf)) (q (w 0x187420f868d0e62 0xe8430c47638c3e 0x1a7c3b186170dd2 0x19ac34685050e62) (w 0x107c2e488070402 0x136a3b1c61f0c3a 0x6d402687f780a2 0x10743a0843d08ca))) (q (q (w 0x161c30985f10cfa 0x201c06f859d0b6a 0x1d8c10f861d083e 0x15b423885c90c3e) (w 0x187c2e487630442 0x6c419f87fc836b 0x17c40fd80e70c2a 0x4c430b85870c26)) (q (w 0x12ec0c0867d087a 0x17c425d87f7083e 0x201c2da85870c26 0x6c620f812b025e) (w 0x6f204cc0990805 0x10bc04c80e7029a 0x11dc0d8821d03ea 0x17c433e841d087a))))) (q (q (q (q (w 0x201c2da85870c26 0x1c1c095812f083e 0x18740da81310c2e 0x172406f861f0b3a) (w 0x6d608388148363 0xe842ff41fb82aa 0x18640fd821d80aa 0x1a3434c87310842)) (q (w 0x7c420c433f8906 0x100e19186f683e3 0xcfc10082210ada 0x1aea19fc8070b6a) (w 0xcfe19f8471871a 0x1d8e07382fd0831 0x1ff633e87f7887a 0x132426a833d04f5))) (q (q (w 0x161c3098815086a 0x136a13dc3ef0782 0x1356095812f020a 0x10bc224809901cd) (w 0x184c2f8827b09a6 0x1ff421084d50b0e 0x161c30985f10306 0x4ac09788070b6a)) (q (w 0x1fdc24240998262 0x26604c880703fe 0x19f40de84210369 0x39c222843d0872) (w 0x26410b81f503e2 0x6c419f88070b6a 0x16742e4861f0ffe 0xe9c2ff409981be)))) (q (q (q (w 0x1c1c04c41b580aa 0xcfc0988617036a 0x37c30f859d0362 0x141424340998b92) (w 0x6c60c581fd0cd6 0x6c60d882211009 0x1aea0fac3170e41 0x17c420f86df0362)) (q (w 0x62c30f85870c26 0x1a640fd41b18c36 0x80c10e85b50906 0x16d40c58619100e) (w 0x108423886de83f7 0x17c40d8861d03f6 0x62c30f85870c26 0x16a20d8c5b50c36))) (q (q (w 0x186c349809f09d6 0x27e383861f083e 0x16d40f887590f91 0x1a3421c81ff042e) (w 0x201c3b18443088a 0x18740da861b0316 0x4c430b85b5013e 0x1874238859d0362)) (q (w 0x6c40988617013e 0x16742da85c90132 0x1b8a04cc7ff01be 0xe7430c409f8262) (w 0x18420dac1670363 0x1fe2063c0c7063e 0x6ec0e682490466 0x53c0aa815f01c2)))))) (q (q (q (q (q (w 0x7ee08381f18402 0xd640d8c3610361 0x6c41ab427b8022 0x6ec3c084c9067a) (w 0x4bc09584db04f6 0x184c2f8861703f6 0x7c20d8c1070b0e 0x9ec36641f18262)) (q (w 0x6f4097812b03a2 0x184c2f881fd036e 0x6c20e8c1070b0e 0x7c430b81d10316) (w 0x1a3423284770dde 0x1cc420e869300ee 0xe2c4094077820e 0x136c263833b0f2a))) (q (q (w 0x185c3fc80c70862 0x62426a83a50402 0xf042c386130be2 0x136a063c1050c2a) (w 0x1443ee41d1801a 0x7ee19d84c703e3 0x6ea18fc3a50c2d 0x1a8c26584db04f6)) (q (w 0x1b74245812f0256 0x17c430b81b50486 0x41c21385870c26 0x161c2f881f084f7) (w 0x80406d81ba867f 0x117c230868d0872 0x1b740b0833f0daa 0x60c0c4827b0262)))) (q (q (q (w 0x41c21385870c26 0xd9c0da80c082c3 0x41c21381610e16 0x864192856c8183) (w 0x6ea060c0c102c3 0x4bc09586a303a2 0x90c24686dd0916 0x161c30985f1036a)) (q (w 0x59c409412f884e 0x185c09886dd036b 0x30430a8427025e 0x26430e85dd0d5a) (w 0x17242da80df0b3a 0xc141588290825f 0xcec3ca837d0722 0x10c421984c7093a))) (q (q (w 0xb4331820109b6 0x1174245866b09ae 0x6d40c4818b0486 0x41426a83a50c2e) (w 0x161c30985f1025e 0x1ab40608615084e 0x167404c861d0bba 0xb62e485b501be)) (q (w 0x4be060831f0c29 0x19ac24581b50485 0xb4097813103fa 0x1ab40608615084e) (w 0x167404c861d0bba 0x5842e485b501be 0xb604c85c90bba 0x117c34688070401))))) (q (q (q (q (w 0x80407081ba8183 0x1cc420e868d08ee 0x4be1d2861481c3 0x6c203bc5b500ee) (w 0x13ec351866b0996 0x13dc36d41618316 0xe7430c812f02c2 0x1de2da861700ee)) (q (w 0x39410084470375 0x3040aa80e101c6 0x136406340e18262 0x62c30d87310d1a) (w 0x1dc070842b020e 0x8740aa40778b6a 0x185c3fa81310182 0x1dc2128619073a))) (q (q (w 0x1a5c20c40778b6a 0x31e215841c8183 0x130c2a683251021 0x1de30e8077042e) (w 0x3860eb86970a99 0x16742da85c900ee 0xb430e809901be 0x30606081b880ef)) (q (w 0x16d40fe84810872 0x4bc08386c681c7 0x38c0988617100e 0x3862da80e10b6a) (w 0x16d2063c477018d 0xe5a060c0c70182 0x4c42da88070832 0x18641ce84c30c2e)))) (q (q (q (w 0x38410b80c1084a 0x172407082170eb2 0x187404c80df0b3a 0x1682016c077005a) (w 0xf3c04c407782f6 0x4c40fe402d805a 0x7f403e85188133 0xcdc1e540c18402)) (q (w 0x37e0908412818f 0x1e3a070c7f90b91 0x38e21383610476 0x1ffa072c28b0dc1) (w 0x1ffc395802d03c2 0x4be164846e805b 0xb8a0b0c1370ee1 0x64a0d8c25304ae))) (q (q (w 0x1b5a0c9c49708da 0xb2428741b584d2 0x74c281854283a3 0x74c37585468433) (w 0x876023853483a7 0x8ee08382690ce1 0x9ee2ed804b0a4d 0xa462bb80b70c4d)) (q (w 0x15aa158c1810975 0xfd2182c6010176 0x72218fc34d0692 0x54219fc103039a) (w 0x1b4c322435983f2 0xe4623981bc86cf 0xd6a1cbc0270161 0xe1c30443cb84d2))))))))) (q (q (q (q (q (q (q (q (w 0x9c03a442b8c0e 0x16cc0ea860c804f 0x16242f9866c8887 0x4c43a844458c42) (w 0x111e0c081970b86 0x117616f87a505c1 0xf2616483c90a21 0xa3e061828f061d)) (q (w 0x103222fc1070b29 0xdac322446d8ece 0x1f3a1b5c6470c82 0x1542e3447380aa) (w 0x127608c81c8891b 0x1dba261c2bb0a75 0x5e412644cb8146 0x13560bc878a89a7))) (q (q (w 0x46409080950959 0x3a42be44d783c2 0x183a27dc55d09b7 0x4c37f45038856) (w 0x175c062862c8a33 0x16263db87568b0f 0x167632687170c91 0x16a62eb81310c8d)) (q (w 0x7122cec59d0c95 0x1f1c004425184a2 0xdfc38984f503c2 0x65c107803b0762) (w 0x4021bfc22f0cf6 0xba4139466b82c6 0x2dc2e542738036 0x1e8c127466d8aca)))) (q (q (q (w 0x149404f85328ce3 0x173c04f86368a4b 0x175404f86448d1b 0x19043df87728d5b) (w 0xe1c32146c78c92 0x18dc1ed87688c87 0x18ee31c863f0c76 0x189a366c3870e6d)) (q (w 0x3942b546d38dd2 0x592072c56f0aea 0x3e43ed41658292 0xa3e196828e8dab) (w 0x1e3a36bc0830f65 0x3fc38c46dd884a 0x66e0cd84cc8dc3 0x12b211dc32f0475))) (q (q (w 0xcdc286432f83ca 0xf2619483c8895b 0x11aa194c32908b9 0x10a4112445d863e) (w 0xcae1958792844b 0x111a214c34d0dc1 0x1b1c31c4447865a 0xb5414e446b8c96)) (q (w 0x5e16b8016899b 0x15d2286c1790e59 0x1b1e04f84bb0176 0xef41f183e10579) (w 0x73c33d42bd87ea 0x155a370c22f032e 0x15f2371c51d0f0e 0x1c5c23c46eb8176))))) (q (q (q (q (w 0x3bc2ad47078cee 0x3bc2ae470b8a72 0x14b4077854e8e33 0x1d4607485788e57) (w 0x3bc28f47598ab2 0x1c2c1f487588ec7 0x85c116850d09f6 0x3ac2be47678e0a)) (q (w 0x1dbe1f487698a76 0x1dc629b80eb0af1 0x18742bd81d10c55 0x1cc435887710ede) (w 0x1d9c0f18217045a 0x1c6429d41d18a1a 0x3bc29b41e38e2e 0x7440f086708c3b))) (q (q (w 0x1c66074857683a3 0x1d9e0e881f50ecd 0x78a2cfc22d0b3d 0x78e385824b039a) (w 0x78c0e8831b0469 0x15e20f1c50d0ece 0x78c2ac80e90636 0x7d40e841e383a2)) (q (w 0x3a43b141d183c6 0x48419741e38e4a 0x7440f2824f065f 0x1444134862283a3) (w 0x8bc338470b85c2 0x7460f081d10496 0x1b7427086af0dd1 0x85c2eb85d1070e)))) (q (q (q (w 0x137c27b82bc89c3 0x198c323858d0bee 0x1a341b084e1013e 0x143429286ad02be) (w 0x1eec08c87570302 0x1c1410b81d1048a 0x16342fb8732857b 0x1df404f86630c8e)) (q (w 0xaf41d5830104ee 0x60428685250d5a 0x9143dd81190eae 0xaf6382821703a2) (w 0x13862e9809f0c81 0x1892338c6e90ba1 0x19c404f80c503ea 0x10f40a880e70b52))) (q (q (w 0x19f402385050d32 0x138415e86630a2e 0x7240c0808d0a4a 0x85c28681190eae) (w 0x1c1412287bb02be 0x6c42f842bd83a2 0x149613b87ac8363 0x2414c8041007d)) (q (w 0xfe39c872100c2 0xfc18085250f41 0x11fc07d81290362 0x107405985050d4a) (w 0x52425d86630d26 0x6640c0850d074e 0x8d410b87bd03a2 0x4640e4808d0eae)))))) (q (q (q (q (q (w 0xaf41d3850d0efe 0x74438282450f76 0x9a439a403f82be 0xfc30c86390c12) (w 0x91408c81c9011a 0xaf41d283a70e0a 0x12d201fc72f0e5a 0x1061a083190d96)) (q (w 0xeac270850d0ee9 0x60410b822f0082 0x92c12781190eae 0x1060e8803f03c2) (w 0xc6404f86c70c49 0x1d5c0c082330082 0x92c10b824f0232 0x188a020c03f03c2))) (q (q (w 0xb82030c5730176 0x1c24182806104d2 0xc6434984bb0d4a 0x604046877f042e) (w 0x8cc08c87570392 0x784286824b049e 0x1041d283a706fe 0x1cbc0a4803f03a2)) (q (w 0x1060ca8008807f 0x1e9a000c001031d 0x1ea030c6770e0e 0x63e396816f007e) (w 0x14e20d8c0e90ae5 0x3ac29a40f581ea 0x15cc075853083a3 0x186030859c8533)))) (q (q (q (w 0x1abc15ec2170dd1 0xfec0af84f9049a 0x155a1bfc3610d02 0xd043da447f8e32) (w 0x1b74321867889c3 0x57c31d847f09f6 0x141426f824b042e 0x3a42bd45258cc6)) (q (w 0x1496292859d8ab6 0x3d231dc1cd00c1 0x18ec2ad857b09a6 0x63c3c18525048a) (w 0xfa43a840f58e5a 0x92c10b86e309b6 0x92c116850d0b3a 0x3d60f080f5074e))) (q (q (w 0x3d40f087bb049d 0x134e15d853081eb 0x3d60c782f301e9 0x92c37683230469) (w 0x3d60f080f5031e 0x1272292c0e90ab9 0x3bc29a449d814e 0xe940cb85888c77)) (q (w 0x1db4174835c8b13 0xd1412781130242 0x7840c780f5074a 0x16240f0868e85d3) (w 0x63a07ac0f505d2 0x3d639780f50f06 0x1c120c7c1810eb5 0x3a42b242e9845e))))) (q (q (q (q (w 0x12740bc81e2868b 0x3d4125824f0466 0x1e640f0807b007e 0x65c33986fe807f) (w 0x6543398456893b 0xbae17582b488af 0x176a2c4c041041d 0x190e2f285df0f56)) (q (w 0x9d2063c2c9018d 0x13d41eb42d785ae 0x76c1fc44f58332 0x13be27785888ce3) (w 0x2222c4c77b0bb5 0xcdc3d84087810e 0xbc423840898bb6 0x185e198861688e3))) (q (q (w 0x15b2149c2930ded 0x3842e486190b4e 0xc6418d869d0662 0xe9c1d0861701c3) (w 0x169e34f83af0cae 0xcce19683330c01 0xebc23886e109c1 0x13862d3869f0756)) (q (w 0x1dcc0e6818104a1 0x16ac27f84ed07ee 0xe1c1b08337042e 0x185430d8619095a) (w 0xc64198869d0f5e 0xebc1d5865709c2 0x185c23886c10836 0x1f8a128c69f0742)))) (q (q (q (w 0xe9c12886a10662 0x3c42a542518d3e 0x946378825088e3 0x1aea189c3130569) (w 0x1f441a844ad84a2 0x15bc316852d02d2 0xcb431386250b96 0x1386196862286a3)) (q (w 0x1bd2276c32d0c59 0xcb4395429f853e 0x724091801f00ba 0x12b405582f304a2) (w 0xccc1288003053e 0x1400b401f84a2 0x7c0fa80ac802f 0x38214fc34109ea))) (q (q (w 0x185c1d78657093a 0x1a7c1d3869f053e 0xcb4313429f8de2 0x13d619086ec895b) (w 0x1daa27fc29f0d76 0xcca173c2f105ce 0xb9a2d3c341074e 0x169c14f86bb09fe)) (q (w 0x197c35e42e7853e 0xbc41ec833504c2 0xb441ea83d705da 0xc8c1a841998332) (w 0x16424e86950a02 0xa5417282b5075e 0x66400482ef04be 0x1aec17384e1095a))))))) (q (q (q (q (q (q (w 0x12fa02cc01f053e 0xe9c02c83d105e2 0x169c14f86bb05de 0x16614f8333053e) (w 0x185430c86c50c35 0xa1418c869d0662 0x1b040408085062a 0xc5c39086f7015a)) (q (w 0xcc430a40818d76 0x97e19886188333 0x7c02c80810c2d 0x195c22b80e0852b) (w 0x1a7c1d786170d76 0xe9c00f8009052a 0x1c25240e18d3e 0x7c04080b8852b))) (q (q (w 0x1a7c14d8295000e 0x7e02c86bb01c2 0x185a040c2d50629 0x7e34f83a7003e) (w 0x106c285865d07e9 0x1bc400f40b986c2 0xa6e196862881c3 0xb3214fc32d0c49)) (q (w 0x7a05cc3db0172 0x2e427642d189ea 0x12b427086bd05a2 0x38414f80590536) (w 0xccc1d3801f05e2 0x1a7c00fc3a101c2 0x164378833280b3 0xcca00fc3ab003e)))) (q (q (q (w 0x16d200fc01f04a2 0x1eba02cc01f0662 0xcb42db40b98662 0xe8412f40e1803e) (w 0x13e43578409070e 0xe9c0eb861707f2 0x16420d87210f96 0xc5c34f83190d3a)) (q (w 0xc6405c82518de2 0x1bdc36040b98de2 0x2e637883170172 0xc5c0eb87210f95) (w 0xf4a14dc6f100b2 0x6641a086db085a 0xf641d0825f0756 0x1c841288419074e))) (q (q (w 0xc5c34f8059003e 0x1bc4360829b0172 0xcca00fc3170dee 0x1a8202cc01f0742) (w 0x75c271837f02ce 0x106c1c382f30f96 0x12b41b080e10d76 0x13b205cc01f0d7a)) (q (w 0x138428080b909ea 0xccc02c83ab075e 0xe9c00f829f0d76 0x1aec178801f0666) (w 0x10c036401f803e 0x1b600f866280b3 0x193205cc1d30b5d 0x18b2070c425083e))))) (q (q (q (q (w 0x666323860f0656 0x18920e9c6eb0c59 0x75c2aa42518da6 0x107c210864a84bf) (w 0x3cc076851e8537 0x7c062830a853f 0xb5600f867c85a3 0xb962b380e90a8d)) (q (w 0xfc2173c0f10a79 0xc14098841f0442 0x181c307860d0ad6 0x88434542ed803e) (w 0x158a182c01f0176 0x7c2bd853d0ea6 0xc161458304862b 0x189c2b783870e89))) (q (q (w 0x1ba2196c01f0536 0x14141bd832b03f2 0x19f433184e704da 0x7c1c384210faa) (w 0xac426e41f98516 0x5ec3c542b1803e 0x31410d82b08663 0x7c08384628667)) (q (w 0x15dc0fc857486a3 0x88405d82b083f3 0xdfe07086528563 0x153c2ef80f70add) (w 0x1ad415885668813 0xb9e07682e68837 0xbc435a83330835 0xcce3c182f30812)))) (q (q (q (w 0xe7c14d82b103f1 0x18941cf832c83f3 0xbc41d282ed03f2 0x7e600f83ad00f6) (w 0x18342b5841f0561 0xe3c07242ed8c02 0xe74334807b0aea 0x15dc1f183e10746)) (q (w 0x13dc0eb836107f2 0x14f42b1831509b2 0x15ec2b9855f0ad2 0xfc15887310cc6) (w 0xc1432240e5803e 0xe8c1ce83670af6 0x7cc072829b083e 0xe3c31240e585da))) (q (q (w 0xd8c3138445073a 0xfec35383e307c2 0x13dc0eb8561081a 0x1cc433185b70d5e) (w 0x188c20f8221007e 0x394315854f0ade 0x1e0c37681f90542 0x7c17882f30666)) (q (w 0x7e6145871e81cb 0x63a07bc0f70af9 0x16a41be8203066a 0x74c0f983a300f6) (w 0x1cc20c7c01f0c8e 0x10fc273818f01c2 0xa2c25e84b90d62 0x18b430786470332)))))) (q (q (q (q (q (w 0x63e00f81d30ca6 0xfc35381d70b81 0xe7431f80e10c9a 0x3dc2f6818f074a) (w 0xbcc3c186530aba 0x39600f80e505e2 0x63e2ed84270c19 0x74e31584270bbd)) (q (w 0x80e35c87df0bcd 0x1822176c1670485 0x1902182c60d084a 0x189a18ac645084a) (w 0x18e2196c62b084a 0x1e7a199c63d084a 0x13d4072438f884a 0x194c21385ec81cb))) (q (q (w 0xb9c17244098d6a 0x15ac284857485cb 0x15f407685ec8837 0x115e17982e4885b) (w 0x1cc4358850f0835 0x1d2c1df441b803e 0x118c0bf81e288c7 0x115c19382a905e6)) (q (w 0xa6e14d837e894b 0xdfe2b580e90a95 0x7e42aa80e90ae9 0x1cc426c847f06fe) (w 0x1c8c32344ad803e 0x12b225cc60f0afa 0x106c160876b066a 0xa6c39886b10972)))) (q (q (q (w 0x106e25282f3003e 0x94411582b90889 0xa8428283e307c2 0x189c19386630d9a) (w 0x107c312856f073e 0x8ae00f862d0c56 0x154354815f08c5 0x3d42db83a30212)) (q (w 0x188c316862b083e 0x180411583270552 0x7c12e84570836 0x14b410b87e8888b) (w 0x198c28282bb04a2 0x8ac22286270762 0x1804316862b083e 0x8ae00f84570836))) (q (q (w 0x159407482f30a89 0x1e41f0819284a3 0x1c540dd8363034e 0x75c08386770dca) (w 0x17e42ab86390b7a 0x107423b864b0c5e 0x75c3534193803e 0x18342a586050b66)) (q (w 0x1d942074363803e 0xf8c1f081f7092e 0x17d42c5857306ca 0x141435386770e2a) (w 0x7c33184f7063e 0x75c3f885528837 0x11140bc84f2888b 0x7c34986ef066a))))) (q (q (q (q (w 0xe0c10283d2866b 0x93c12586cb066a 0x64c1b1841b039a 0x167427d83a90782) (w 0x42415080e505e6 0xa9c15483a904ba 0x7c14d80f5064e 0x115c1ce80e504a2)) (q (w 0x153a072c22b074a 0x12c15940f581d2 0x176c2f285270516 0x108c2ef4109803e) (w 0x143c2b541938c5a 0xa2c28785748457 0x94600f83090456 0xd42072c2f101c9))) (q (q (w 0x41c291432780aa 0xd442d743358a62 0x3921b1c7790bc6 0x41c2de40e58f06) (w 0xc9c2de43838c72 0x13d407243278c72 0x111600f86928837 0x177a22bc0ed0b5d)) (q (w 0x133a252c56f01da 0x47406f44ad803e 0x12cc01d867a81bf 0x12ce373860c8077) (w 0x72c08a80a90011 0xb7600f82dc8153 0xc32073c01f01cd 0x7c185430d803e)))) (q (q (q (w 0xc2600f83088617 0xb8a170c01f05c1 0x7c16f42e3803e 0xc3e00f830e85bf) (w 0x1c5a159c01f0565 0x7c24844b9803e 0x12f600f87428923 0x131225fc01f0e29)) (q (w 0x7c20e44c5803e 0x133e00f8730883b 0x1d0226ec01f0a2d 0x7c03d44e1803e) (w 0x130600f84c080f7 0x19e2181c01f0605 0x7c39b44e3803e 0xfa600f83e889db))) (q (q (w 0x1a2a25dc01f0975 0x7c3fd44f3803e 0x27e00f809e89f3 0x1b2227dc01f0dbd) (w 0x7c35444ff803e 0xfc600f83f08a03 0x182285c01f1019 0x7c3534061803e)) (q (w 0x147e00f86cc8a2f 0xfa2b0c01f0e15 0x7c321403f803e 0x108c1e78650803f) (w 0xb822d3c3310bd2 0x108c2ee45ab895e 0x108c2d745b38c3e 0x108c2ae45b58b82)))))))) (q (q (q (q (q (q (q (w 0x108c2f145b78a8e 0x41c1c845c98c7e 0x151c07785268c2b 0x41c35582e08c2f) (w 0x108c2ed461b812e 0x88404c46298c1e 0x17b42f285670b86 0x190e21180f68c5f)) (q (w 0x1cfc3dd81810c5d 0x186c25185b5087e 0x190c0be827b0212 0xff41ff83bf02be) (w 0x18a425a807b04d2 0xe841ce87110746 0xe7c2e485b30326 0xbe42cd82fd0b6e))) (q (q (w 0x42637b82a90b4e 0x3920c9c0bb09e5 0x3962d381090742 0x42608e839b077d) (w 0x12d2072c38d01c9 0xbc41f383190e22 0x9ec19880e484f7 0xb2411540e58b4e)) (q (w 0x15e2115c5ff0c02 0x8bc26b427b8b4a 0xc00380ac87cf 0x1d406c824c87fb) (w 0xc0414180d982f2 0xc8e19186f70dda 0x39c251c4490839 0x1564191861c89e7)))) (q (q (q (w 0x1b428243238eb2 0x16d60f683228b67 0x15e407581790a6d 0xc8c2d285b5049e) (w 0x1b428282248647 0x9ea29bc4230436 0x9ee19185e901da 0x17a413d80f10ab1)) (q (w 0x4c427043238646 0x15e60b486548ab3 0x1f122dac5110bbd 0x3bc2a345c9832a) (w 0x18a6358830e8c3b 0xb82317c2c90959 0xb24187447588ea 0x194607585268c87))) (q (q (w 0x15da32ac0ed0af5 0x3c42ae465781da 0x3dc20184088cbf 0x17b420482fd0b6e) (w 0x3a4201856681ef 0x108c20482fd0b6e 0x109c32740f781ee 0x109c2f244098bd2)) (q (w 0xf3c10144238c8a 0x16de07b83a10407 0xa52327c6b70bb9 0x102209fc13f007a) (w 0x1bdc31e42958b4e 0x802204c5e3084e 0x2e20a3c147028a 0x1ac418440b98432))))) (q (q (q (q (w 0xa2c1c982c90952 0x1024327831903a6 0x16dc0c780f70dda 0xc841ce839f0846) (w 0x3da0c7c29501ee 0x78a0c7c18f079e 0x12d420883bf02fa 0xe74140839f0682)) (q (w 0xc6419284f505f6 0x80c07b818f0d2a 0x3c42f340f781ee 0x63e0c581bc82fb) (w 0xc2a09ec13f0279 0xb24171413f8592 0x80e133835483a7 0xb7a10cc4430bb5))) (q (q (w 0x108430742818126 0xbee23885da852b 0xb8a1c9c1ef01ed 0x16cc2054409895e) (w 0x108e07b82d48823 0xaca213c0ed0ad5 0xb6e25080e705b6 0x39a221c2c90a11)) (q (w 0xabc17144a980aa 0x203a157c30f01ce 0x93c116856d03da 0xb60168179049a) (w 0x1ffa220c44109b9 0x3443f2402d805a 0x3ac077856d0a9a 0x1a0a016c02d0a56)))) (q (q (q (w 0x842012c025014a 0x139c26e454d845a 0xe1c21084108b4f 0x68604581a08823) (w 0x12fa2d9c06d09ed 0x8b437e45b783ae 0x110614584408c9f 0x83c1eb80870621)) (q (w 0x12dc352871c810f 0x16ac16a43118592 0xf6c27644b784d2 0x19a60b9873a8cc7) (w 0x19ce07b82330df9 0x14d233bc29b0e32 0x155c33cc0eb0b46 0xa6c33985770cee))) (q (q (w 0x135407b467781ee 0x155a31dc6770c76 0x18ee33b863b05fa 0x179a33bc0ed0bcd) (w 0x79414d467d8cae 0x15c29a468181ee 0x90c0af80f302ba 0xfa341c5e701ee)) (q (w 0x1b4245868303ca 0x1a02341c217039a 0x43434180f7045e 0x190a341c7cd026e) (w 0xb54145861904da 0x2cc067862705ae 0xea427786090c82 0x1bfc32483af075a)))))) (q (q (q (q (q (w 0x1a0c08680070006 0xb5e07985e6819f 0x6fc25344ef8a6a 0x33c07b868102de) (w 0x33e3e681370d06 0x5bc01f878d0535 0x11aa0dfc10d0eba 0x1a061cc844509d6)) (q (w 0xe6439c823108fd 0x11ac06781950012 0x6fc07b844509d6 0x43437f83a9075a) (w 0x6fc0be40cf8302 0x1f3406781eb0aae 0x5f2067c10d0396 0x6fe0f3855703c2))) (q (q (w 0xa6a0f5c10d038a 0x19f2341c03f045e 0x1114275846b0462 0xeb434180f70752) (w 0x7ae0f581970302 0x15dc0ae816f0ced 0xde1088161006e 0x5740b780f70d01)) (q (w 0xea401b85ad0026 0x19ec0c081c3075a 0x58606781eb041a 0x1c4a0e1c10d0389) (w 0x25408b84d10682 0x189a08bc1370272 0xa6c30c81eb8886 0x82c1cc80ab099a)))) (q (q (q (w 0x18240ca85ad040a 0x19241d78159038a 0x4e409b8641022e 0x45e0df80cf02c2) (w 0x182409cc4b70c71 0x33c04683af075a 0x3dc067870f0c32 0x33c2d681c282c3)) (q (w 0x8140ae41c3837e 0x4c0e2816f0f82 0x6fc06781c30032 0x133a009c161022e) (w 0x2541f5401981ee 0x1e2c16b40cf837e 0x4840ae80570a6a 0x4c09b80cf0802))) (q (q (w 0xda067c1bf022e 0x43400980cf026e 0xde2d3837c8027 0x33e2ba80ed0bc9) (w 0x45e2b784ab0ac9 0x129413d83c90059 0x133c16a86b1095e 0x19542f5416181ee)) (q (w 0x70e1a084b4837f 0xe9c17981610756 0x16940fa869707da 0x174a0b0c17905fa) (w 0xe6a13dc627018a 0x1d3c20e42d7882e 0xe6e0c584e086fb 0x93a0a7c167029d))))) (q (q (q (q (w 0x14721f5c1e509ae 0xddc2fb43ed81e2 0x10a20bc25504b2 0xd60398075006a) (w 0x2b203ac0550565 0x17fa266c2f105fa 0x182c3038605018e 0x70412744d18c02)) (q (w 0x7041f3851a8383 0xf9e20182e48383 0xf9a0e9c26903a5 0x70602081c1014a) (w 0x17a426bc5b50bb9 0x169e11882e489c3 0x89e11382f50159 0x6540e080030999))) (q (q (w 0x7062d58422832b 0xb9217ac5610c01 0x79412744cd85fa 0x46406f81a28ac3) (w 0x5ce0b9824e81bf 0xfaa170c09705c1 0x93a1f5c51b045e 0x8cc28d45ab8232)) (q (w 0x104c20182348b5b 0x146c2d581a30242 0xfc2b0803f03ca 0x15860f085aa8a37) (w 0x15840d1808f0825 0xa54304408f83c2 0x104e201868e852b 0x68a047c1e1011e)))) (q (q (q (w 0x10541d583a70386 0x464125831909ea 0xc1414d81e1049e 0xcb2047c51b011e) (w 0x1cbc04741a38632 0x70e20f860c811f 0x23c01f82e90535 0x6560ca81c883c3)) (q (w 0x1cbc04783eb03c1 0x1c3420186ca811f 0xe8c38883d30e7a 0x7860cb808f073a) (w 0xba600e801b0dfd 0x2200ac0150a31 0x1fb438945198dae 0x127400385c9010a))) (q (q (w 0x1c4c18988008a37 0x109e21385da8627 0x8da2b0c51b0011 0x2b42b080cb0d2e) (w 0x8de24e851b011e 0x29c04780cb05c9 0x146c004849d046e 0x2b617580ac846f)) (q (w 0x1b2c386831d044d 0xf4c05680a71002 0x4dc1a083b10e26 0x2401c803d0e52) (w 0x146c04782370e06 0xe60cb81e1093a 0x44c04a81e708e1 0x23c01c83ab0bb6))))))) (q (q (q (q (q (q (w 0xf604782fa8073 0xeac1a083130e8d 0x146c0cb803d074e 0xf600a82e90006) (w 0x5241d784710d35 0xe405280ab007a 0x21a01cc49d011e 0x19ec01d81970fda)) (q (w 0xe401d85190156 0x31c2ef4039893a 0x17942f185dd0bd2 0xf60ca81c48077) (w 0x159a043c11103d2 0x3da04ac29f0ca2 0x107c21b40ab8a1a 0x4260928108815b))) (q (q (w 0x1fba092c4210a3d 0x3840304195884a 0x724139835c80c3 0xda408983ab03d2) (w 0x44e1c9829a81c3 0x198a0f3c4250a2d 0x3dc1b14227883e 0x9ce07b8446846f)) (q (w 0x1a42030c3ef00c1 0xdbc1df42e9843e 0x1134233816c85d7 0xc4e1c7863a82db) (w 0xc7629c84250a69 0x15da1aec0eb0add 0xc4a1b1c57b084a 0x10942ea40ab8156)))) (q (q (q (w 0x2ac01f43698ba6 0x37a01fc08f0e5e 0x1492055c03f03ca 0x37e210803f05fa) (w 0x93a086c10d00f5 0x37c055c3eb0156 0x11fa06fc03f03ca 0xfc06880df05fa)) (q (w 0x15f4210857681a3 0x16b4286878881bf 0x34601f80d1011e 0xdbe31d84210985) (w 0x346068850d011e 0x134a09cc1390c31 0x1434401808f096e 0x10041e680e10272))) (q (q (w 0x23419787970242 0x79412781190392 0x23c068803f05e2 0x23c0f280aa811f) (w 0x78a01fc72f007e 0x161c0cc406f80de 0x180406285c6811f 0x3463cd862c8157)) (q (w 0x16f42f381d50c95 0x46602a860881c3 0x16e2090c26905b9 0xb7438e87850146) (w 0x12dc2ed413985be 0x169a0ccc0f70bc6 0xfc00c41e5845e 0xc9434b81e2865f))))) (q (q (q (q (w 0xc76023831c871f 0x19b21c9c2690f85 0x3ac2ba43cd8fa2 0xac01a43d38a66) (w 0xd60f1802b82f2 0xfc216dc43d05b5 0x6c42a943eb8262 0xfc607485628363)) (q (w 0x156a21bc3390605 0x11362f5844781e2 0x119e2ef80f30a59 0x153a261c22f0df9) (w 0x3dc2ef862b0ce2 0x15ec271857289a7 0x1622286c0ed0aee 0x127c26e4517874a))) (q (q (w 0x108c16d86288a33 0x146e02a828b0032 0x189430883930c45 0xfc2b3451f8c56) (w 0x76e0eb81db0ac6 0xb2428886b30981 0x76e0ed853c8983 0xdda04ec09d0fb1)) (q (w 0x11a2151c2a3054a 0x27c27f848b035e 0x27e10d813100da 0xe1c13b86950bd9) (w 0x125c36a8594835f 0x17642f081af08ba 0x3dc22286ef0cba 0xe2c27181e706c2)))) (q (q (q (w 0x42a0d7c389070e 0x16bc22a87270df2 0xd4c0d9844b006e 0x442c185e101ee) (w 0x3dc1dd84fe8023 0x441ab83730d36 0x177409082dd05be 0xc242f485df059e)) (q (w 0xe2c0d782d907ba 0x1bbc35284cf0d62 0xf641b080f7088a 0x178c0f384e30356) (w 0x42e25082b28023 0x11141ba86ef0369 0x9a428c82b306a2 0x6ae1b0845e8243))) (q (q (w 0x6be29385a50c39 0x3c407985a50a39 0xb420d7c095035e 0xad20d9c2c90622) (w 0x40c2ca83b50da2 0x1374273801d0cde 0x179c2f4833701ee 0x7602e803f0bca)) (q (w 0x17b4046831909c1 0x14540e683db0392 0x179c1d585e303ce 0x17a403684f70742) (w 0x7220dac03f01ee 0xa4c15a41c983d2 0x724046801b09c2 0x12bc00e81b50bd6)))))) (q (q (q (q (q (w 0xeac1d085e305aa 0x2402e80f7074e 0x442f5401d807e 0xa142b3837b0806) (w 0x6c2a382b501d2 0x179c1a0805d014a 0x170c2f281310742 0xe9c26e84e70d36)) (q (w 0x4601f80f7055a 0x2d42ef831b0acd 0x72c0c0855904e6 0xe9c34d85e50022) (w 0xfc2e180f7055a 0x4441d582ad0072 0xc3a008c009003a 0x15e42f3401b818a))) (q (q (w 0x1a6409885270742 0x170c01f80f709ba 0xab434d803f0bca 0x25200ec3a7007e) (w 0x44052c03f0636 0x1f404d80e6836b 0x69c023828f0002 0xec2ef82c90606)) (q (w 0xeac2f18337036a 0x133c21e826d09d2 0x1ec01c85e90846 0x176407b81ad055a) (w 0x149c004800b0b06 0x1774008801d03e6 0xebc01f83a70bca 0xc5c01080588003)))) (q (q (q (w 0x17401f831b05ca 0x184a005c003014a 0xd1c3108631078a 0x4bc29d4011869a) (w 0x65200ec52d0a72 0x14e4298853b06c2 0x254201838f01e6 0x137c27b824309de)) (q (w 0x59420e806d091e 0x14000803f01ee 0xee0e683ab0006 0xec02cc3af00f5) (w 0x14c406385328077 0x4016846701e6 0x133c2748003000a 0x2c1d5803f01ee))) (q (q (w 0x29615680390646 0xec05281810a25 0xe201dc3a1074e 0xf7415f40a5855a) (w 0x1ddc28a8267054a 0x153c2a4855700c6 0xc8c3f3844701e2 0x13dc2748011005a)) (q (w 0x1b426784af09be 0x401f80f70846 0xec0338003000a 0x2c05282ad00f6) (w 0x58403940018742 0x401d805d0042 0x604383af0756 0x1c4c40080850939))))) (q (q (q (w 0xaac3904003832e 0x1ddc15c81f68017 0xe742b9850d0aee 0x13942b4855f074a) (w 0x1d7c131402189ba 0xcac14580c300ea 0x9b4010857504a2 0x3dc21184a1095e)) (q (w 0x15ac2af85710ace 0x8617282fd037e 0x9a01dc05b00f5 0xb9c14f81610016) (w 0xf8425f405b8ad6 0x122c12182230936 0x137c1de836500da 0xedc205405d80da))) (q (q (w 0xc5c17b40858486 0xb1c162856f0ada 0x10d426483390606 0x89c0d483950afe) (w 0x15a42af857107d2 0x76c1ed8125084a 0x138c21283f907ea 0x15ec21285b307b6)) (w 0x14b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,963884132261617799),(1,8966135553199758074039),(5,1253517),(8,1666464917665529957),(9,1080966727188471920),(10,1094477526070321287),(11,1089990971020664967),(12,3408064),(13,1558295504352788539),(14,7505115550092362133623752429551632),(15,856725237389638869256136818714),(16,4178651794480048754223060177248284),(18,100615582810247),(19,96767292088460),(21,112163139322001),(22,1753174),(26,112163139322008),(27,576519582752784426),(28,133603213631566),(29,79724190687278),(30,1121499123901980838),(31,1581239),(32,842273747645841542),(44,1695790),(45,85767141990428),(46,1427417853996285966247357308516076471347183650),(48,9298249016216269037624),(49,1540294300586926150),(54,3383424),(55,6493956559060046282888),(58,1504245711217672239),(59,16174817433),(61,1425454),(64,8929210537655118545042),(66,63144820487807105766540395606845128760),(67,136901748514951),(68,7342742365850772844723108072390698),(71,104581381609640746624172156),(74,12886179984),(76,11585037196439035723823),(78,11437373171306787553299),(79,316950432936816305724792897583),(82,9150287690829002579996),(84,7932924208295196278922),(85,981897980947316763),(86,1693422187489157176),(92,1116998272919207993),(96,6368958896100940945220406138470442),(103,128655746629738),(104,9298212975317508284491),(108,106113409360008),(111,1135039057962737692),(112,9150666030035837517881),(113,7627097171416228316220263823319101),(114,136905371951218),(115,157231907782670),(122,119856968712221),(123,1572993),(128,1819509228529090594),(132,138554640253113),(133,1932087675817869326),(134,12282290222),(135,96218677125255),(137,138554572742785),(138,968374537145409671),(139,12766128785990827458588),(140,1080977167783157775),(141,101716571013262),(144,316944992623153177490748727310),(146,68727262290027),(147,132504909906065),(154,10994736881380184383498),(156,12618608887593540706386),(158,8929278094399113642155),(159,1558308699096408090),(163,1414190210337841178),(167,11142342363015744405542),(176,113811332997265),(181,792357796103220073476047437872),(182,277328794306833002863205302288),(185,106115221545105),(190,131954281152537),(199,11437499272096353927190),(200,34458075451054643992690706),(201,3357640720776872411165),(204,8486430120988587327510),(205,9003105611335123452051),(208,133055068422323),(209,1139547061273763930),(213,886401642377635721902182293551),(215,1573008),(216,126454307422310),(217,517963990765625399),(223,136352328024184),(224,105558955311126),(225,1117005965943611470),(227,968375087236792467),(231,8633923006042299809963),(232,131951059927069),(233,103367400792108542871592982),(238,247607352773361936419642425368),(240,1094507213153034318),(241,10470228112),(242,139100906021016),(243,66528037625912),(245,594277110037035987648226451535),(248,14942159963120948363279),(250,1794201),(252,109412398870107956041179215),(253,282281160218219465731658104847),(257,13208337187768711700553),(268,9150512907648506642489),(270,1080943082922696719),(274,63140865400599605772873078772827914274),(277,104580127140965141401460814),(283,69520835551190734189486122),(285,316947410622438421332469669935),(296,12766200854579981803602),(301,16712016065),(302,138553096478876),(303,8633760840166997958711),(305,16617195862012035674647215093927985158),(306,132504104665233),(310,3514715),(312,8486484158686758821927),(314,8486470663288824971398),(317,1080983769819512859),(319,8929066404873044705419),(320,188022327492633),(323,2028466291749516073564784185065478),(328,1080983767806246939),(330,1135039061318180942),(331,1058470171944525994),(332,126454307356774),(333,138555110064257),(334,8634062630277010899082),(337,199018786078797),(343,7018560560291902968519433935601686),(344,8965694149300729634845),(345,1504245711217672206),(350,1711471770639147115),(351,30226244894692669781458960),(358,14020088512500852465771),(359,1099011914909573335),(362,3506304),(363,15906717885),(365,129660504260980009196535822),(366,188022327492678),(367,188022327492630),(368,1540278906014588953),(369,1540278906820018198),(370,12886179992),(372,114852675792886373519155245),(373,132506990485680),(374,96718788444595699669467183),(378,846820508149536170097108508694),(381,113262583808078),(383,1089974476467519658),(385,576524531696156754),(386,1117024662808698958),(389,190221619183642),(390,190221619118106),(391,1558295504352788506),(393,1117024658647949391),(394,1117024664687747178),(398,9150666003644001148943),(399,206716776947813),(401,1982578),(403,594280738806801738289658585130),(404,56826586155609843818239467277732888582),(405,1558304301049831450),(406,1117024663614005338),(407,3408055),(408,16712081601),(409,1117024664419311718),(410,8486322008206566809616),(412,194620672491619),(413,194621209362531),(414,194621209395299),(415,100615380738087),(418,102265050841113),(424,4722830383870988599310),(428,91276150149420264703877134),(430,119857237147665),(433,1117024659453255708),(435,9150639005139001606187),(436,1117024661466521658),(437,8633945489401927565418),(438,117657945169943),(439,1135039057157431375),(446,576490992228941846),(447,113260167888974),(449,8855473083357954695207),(450,14020592919508079771708),(454,2040027),(456,16624574905800796888285198),(457,886401642377635721902182555727),(459,828746454143238289),(460,9335169527061636006076),(461,4722884429266077171738),(484,1558433495276806231),(485,13208332681419566997542),(486,119859250954267),(487,2072825),(489,128653330612330),(498,931043344366755122988932989012),(499,16711680152),(500,68727597850684),(501,4722848401019082498074),(502,83572547919888),(504,100066027552793),(505,63145794043468081231188187460934246448),(510,117657945956491),(513,2039965),(514,1950089428668301334),(516,1932092074401251350),(520,563013732679901244),(521,1135044008248557752),(523,199027308986435),(524,117659959230487),(525,133605294268622),(526,3539072),(529,3506368),(531,113262583840846),(532,4612231018310575874092),(533,8855491110951476633678),(534,138551351279740),(535,1747451634491162658),(536,14942159955973048975366),(537,15089733908562725388294),(539,106994657924858337414660178),(540,3449143),(541,8634112159971199967296),(542,3514655),(543,3547451),(544,4722852930459380867114),(545,4722884455656772526159),(546,3440768),(547,136349643374657),(548,3547423),(550,136352327991416),(551,3187043),(552,1346631267655188514),(553,18136064257745605194104854),(555,105565330522141),(556,3285347),(559,108203104088588605979025455),(561,132506990420144),(562,3547439),(565,7505115550093248009750285254524978),(566,14020394791911002447988),(567,13651153631026661179442),(568,113259898847297),(569,8486430115488344629263),(570,170979897163798),(571,3547447),(572,9298276032309361516649),(574,1914056233065988110),(575,131951865561200),(579,1711436585998639164),(580,70374583222327),(582,927843781712404495),(583,3547457),(584,576491542320398358),(585,1859759),(586,2028466291749516060052333485178886),(588,4722884453457749270607),(590,133603213631638),(591,3481935),(592,3514703),(593,2351232),(594,119859653607514),(595,1139516821147566234),(596,1288072927291588630),(597,190221619118139),(598,70374851756058),(599,3514711),(601,9298276038911934242894),(602,1099011914909565142),(603,576517382991372310),(604,68727597850680),(605,576493741612089370),(606,4722911466257004249113),(607,70376865300536),(608,4243161012352003055638),(609,16980123835),(610,37783396497502685851615297),(613,1396214296614469687),(614,16711680156),(615,3408000),(616,7505090787060779112545627602010162),(617,113648177610725984444514394),(618,16711688337),(619,103371201321342812893478934),(620,3416427),(621,138548935098393),(622,3473536),(625,66528239034471),(626,3481969),(627,3481963),(629,3449203),(630,70377133736044),(633,70370489188366),(634,2072791),(636,563012083009732650),(637,21270183481367067735327128900281384994),(638,869297544366366874),(639,576487143736950822),(640,4722830383871055749134),(641,9298240005716868702286),(643,1139516821147631786),(644,576519582283087951),(645,4722884429816101527578),(647,190221619183645),(648,1540294300586926102),(651,8670933598226329690176),(653,58032387354609374378450970),(655,59487983428382150590640564383324520527),(656,196819561537571),(660,113259361722383),(667,2535600816101809942243409511538722),(678,869297543829495962),(703,2535600816102142132265419658395682),(707,1135026965348057115),(708,8486466157489234174016),(713,15089733922307694616582),(715,14942272563556993163270),(717,1638557),(718,136349912072312),(719,986394433816969373),(720,12953452697),(721,12953264273),(722,1286297),(724,9298212957725321977899),(730,103371201222221288014610454),(731,576527280541982745),(778,31131869222130632009891854),(779,105563317993536),(781,255041944812156849504045441038),(791,576523980329639962),(797,16107184240),(801,12765664862997775466522),(807,12953542813),(811,131951865233473),(812,38690090808156164995727385),(813,8929066404872709161106),(814,3449209),(815,138548666662977),(816,1035947773545725979),(818,11142297321521979711530),(819,2028466290842674116885172300431366),(820,106114617319566),(821,122105677195626758332080162),(823,3481959),(825,16979828865),(826,8633918497494601515146),(828,1080970023709573149),(829,1094478076094898346),(830,131954281513072),(831,11142315338119512449038),(834,93693927983656080322551830),(835,16174817464),(836,102814874558598),(839,1135013221453201564),(842,2072776),(843,2072729),(844,3481903),(849,3383607),(850,3449175),(855,3416445),(856,3416411),(857,2842967),(863,13208413754460270542886),(865,1035930179346415643),(871,9150639008432972570679),(874,1819518574713471015),(876,11437499272096421175334),(878,13577348635934797389872),(884,1711436585461702716),(886,1761484),(887,3449191),(888,1794263),(889,1794248),(891,2040012),(893,12953551025),(894,1581244),(895,1094477526070509718),(896,136353804820632),(897,1094477526070542490),(903,118209782145162),(909,16617114724944771795730637837180223498),(910,188022327492663),(911,13356005721448725102666),(912,1671321),(917,119856969154650),(925,106114684428430),(926,1053945679448522926),(932,12952477745),(934,16174817468),(938,13208413754460270772294),(943,12619077196526933065735),(944,114852675792885822152736819),(948,138548935262332),(949,1135043461848514770),(959,1080977172750008378),(961,1761437),(965,16711688368),(968,224308023345251),(974,9298194954321929101383),(976,1117005966950203505),(980,9150639029324163661929),(984,13355924648408021327914),(986,9298276039463032807607),(988,76171477315285562806436023),(990,1135020365459718257),(995,1094477526137757831),(999,8486430115490425069607),(1001,1053928081825685531),(1003,1396163716999208998),(1008,109412398870107956040917039),(1011,126454038577217),(1012,106115489980561),(1013,1099011913835569335),(1017,1914089222441812010),(1028,12953444505),(1029,1135013221453136028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ea063c6b30615 0x4be098867f0cca 0x113c0f883510675 0x4bc0b1842f0202) (w 0x10da080c1310fc2 0x10c433384c707be 0x1632097c28d0516 0x58e07d80ff0f62)) (q (w 0x14220b2c2310cf5 0x7b41cb41958586 0x6a60eb81ba834f 0x26e165809b055d) (w 0x8420d6c0c501cd 0xe1c1bc8129057a 0x7260698486836b 0x152a0e5c3a70a95))) (q (q (w 0x93c2a341db8742 0x57c1d7807b02ce 0xe1c0f383bd039a 0x137c0ed855706c2) (w 0x13d42ae841f00da 0x156c2a985550a96 0x72c2a583ab05e2 0x72c156841a8397)) (q (w 0xf6c27141db8de2 0xc8c0fbc6950aba 0x154c17781db0ab6 0xe742ab41db85e2) (w 0x4920edc3a503b6 0x7e4220812d0852 0x109426e84e7070e 0x494379854e824b)))) (q (q (q (w 0x49434a855c824b 0x156c2ab85410aaa 0x76c1a783ad073e 0x49617882ef0396) (w 0x106a096c3db0821 0x88e1ec81fb859e 0xd040e582ad09c6 0x154c178855b03b6)) (q (w 0x7da113c557024a 0xbc42ad855705de 0x4942a982270646 0x77410d840c83ef) (w 0xba41e3818b030e 0x1b4222850509d6 0x157420f84b907b6 0x14fc19183370d2a))) (q (q (w 0x61e2ad85530aa2 0x4c40eec3a300f5 0xba40ea821b0182 0x107c23640c1883e) (w 0x73406085470ab6 0x61c1e08551097e 0x107421f82ef03ee 0x151420f806d0a0a)) (q (w 0x156c09281db0aaa 0xab42ae822305e2 0x4942a281870682 0xbbc0ed85550396) (w 0x306177869505e2 0x154081824102a5 0xcdc1e38181038a 0x13ac0e687b90646))))) (q (q (q (q (w 0x107422284bf08ca 0x107c2aa85530a82 0xe8c2a3855b0aba 0x40c05c84be8207) (w 0x40e2ad855d083e 0x5d42a0804b0a01 0x12e01f854302be 0x9241df82170709)) (q (w 0x9941af851d0096 0x13dc28281cd07ea 0x72c081806d097e 0x3040fb81250aa6) (w 0x13d42ae841f03b6 0xc8a025c2f10ab6 0x12c1ec83db03f6 0x4941a084f50aba))) (q (q (w 0x156c0e582ad03b6 0xcdc0fc404b85e2 0x40e09884fa8183 0x62c0c181890201) (w 0x1374081846509ce 0x25c0164101883a 0x2ec11082f108a6 0x18dc08384030aea)) (q (w 0xbf4312839f0aaa 0x3941b5818b071a 0x3dc01f85bb07de 0x11d40dd40e58c82) (w 0x18dc081c10704d2 0x181c0168097073e 0x16ec0eb83a109ea 0x1552092c0f7007e)))) (q (q (q (w 0x107c2d481250d2e 0x5242e880e506ce 0x130c07b40e58c82 0x107c1988644824b) (w 0x190407281250c8e 0xf3c32340e581ee 0x3941d98421062a 0x1514192834481cb)) (q (w 0x39409883210e42 0x118a092c0f70986 0xa6c37682a902f6 0x61e09280f705e2) (w 0x5ec0c4c109049d 0x3da0e2c0f70536 0x108431d41cb8662 0x1184352832883b7))) (q (q (w 0x25c30d815304de 0x18d431f8047020e 0xfc2e0802d0a76 0xaec14a41f781ee) (w 0xa8431681f70756 0x14ec2ae86f70de6 0x72c0bc81db0c9a 0x4cc07d824f02be)) (q (w 0xbe417e80f701ca 0x7bc0928187038a 0x39609281c501ee 0x14d2092c1c30c1d) (w 0x12a099c53b0842 0x70e20c81878122 0xfc2de84250b7d 0x107c2df41c581ee)))))) (q (q (q (q (q (w 0x10842ae41db8b82 0x7de06f80e908fe 0x3da0fdc6fb01ed 0x4ca0fdc1fb049a) (w 0xc84015422381d6 0x44c127422781ee 0x89c0f1423181ee 0x3dc11882330b42)) (q (w 0x2c40f1423183f6 0x20c03f8179023e 0xfc1178233033a 0x7ec11880f7048a) (w 0x47e20980f68163 0x47c116822301bd 0x914058829b02f2 0x2c60fd80f70462))) (q (q (w 0x22c3b540df8396 0xe7c1a0803f033a 0xfc0ed411f81ee 0x18540d841db81ee) (w 0xe8409280550386 0x3dc2d081db007e 0x39408f8125845a 0x3dc1cf81fb0302)) (q (w 0x67a08fc0df0162 0x37c1cf811f024a 0x60407280f7007e 0x3dc0bd80b103f6) (w 0x10541e840df8162 0x674045839f0682 0x2c401f822f033e 0x22e0fd80f701be)))) (q (q (q (w 0x10e433287490db1 0x7f424184810d32 0x2c608380f70316 0xc8a06fc18901ed) (w 0x5ec06f411f87ae 0x1c840f140df81ee 0xb5c1758694824b 0x37e07b80df02f6)) (q (w 0x37e06f874d01ed 0xc120c4c1cf0a0d 0xee431d419d8626 0x100c0fb419f86f6) (w 0xa6c17e80df0536 0x105420041b181be 0x3dc0fd81b103de 0xcd40b483828387))) (q (q (w 0x3da0e7c15502a2 0x68a0e1c1c304b6 0xa2c0d141db8176 0xccc1d58305033e) (w 0x1a642738155020e 0xd8c0ed82010906 0x70c0e2831506d2 0x85c0d8822f0466)) (q (w 0x37c07280f703f6 0xb04058811e82ab 0xeac18583410666 0xa2c242830504da) (w 0xcb405d81930402 0x22c07283690632 0xc941b18315038a 0x622058c0df0536))))) (q (q (q (q (w 0xc7205dc0f7045e 0x85c12680f702f2 0x3dc14d80bb0162 0x55406f808b0292) (w 0x11c1e781328117 0x3dc0aa80df02f2 0x3dc0f7824f0116 0x5e41b7408b8116)) (q (w 0xe9c14a8113049e 0x72c1e7808b01ee 0x2ee07483628163 0xa6a06fc4250aad) (w 0x396058808b073a 0x2ea06fc0df0ab5 0x37c07280b10ce6 0x22e04580b1073a))) (q (q (w 0x2c604586970535 0x2c407b80770115 0x6b2045c08b05fa 0x61c1b640b180aa) (w 0x37e1d4807a8177 0x22c072c16f00f5 0x3dc3c5811381ee 0x1ec1d7819c823f)) (q (w 0x8cc1d182270116 0x22c03d811f03f6 0xe8c14d411f81ee 0x1e2c045807b023e) (w 0x22c03d80f702ea 0x128c045c1130462 0x20242d281be81ef 0x17ac116857a8227)))) (q (q (q (w 0x44c2ad844701d2 0x7d417241138422 0x47c15885de823f 0x159c17286970bda) (w 0x14143b041338116 0x22c03684bb095a 0x88405a81f50bbe 0x159c17286970bda)) (q (w 0x17205ac1330646 0x8fc11e84bf080e 0x141415c82250116 0x15a42b8805b00da) (w 0x22c07686570abe 0x145c24485ae80b7 0xf642f287eb074e 0x22c2f3840d0dd2))) (q (q (w 0x3c01884948267 0x28c24484f304f2 0x160c1ec87eb0b5e 0x3e04582c10bc2) (w 0x3c276857f07e9 0x1ac418681330452 0xb04161865d0a0a 0x12b4222806d099e)) (q (w 0x2d42f380b70b86 0x16c2b385830bb2 0x10b415081f5094a 0xb40df86970e42) (w 0x22c26682e505e6 0x1d7c13182b2801f 0xcac14580dd0186 0x1a9421380cf04a2))))))) (q (q (q (q (q (q (w 0x1ac426e849f088a 0x1ea018c08b099e 0x9c0b081770042 0xb400587210542) (w 0x7d4179857d094a 0x3c17280ed0d2e 0xe740184021812a 0x1c84150802702c2)) (q (w 0xb42f085830016 0x3c0fa84a505e6 0x2e01082e5012a 0xbb2007c0b50b85) (w 0x7ac32040218116 0x3cc1f640278116 0x3f407c83908063 0x1ea4320405b81f6))) (q (q (w 0xb241ed8302812b 0x86c0ff40b58116 0xa341874133818a 0x2fc04d41558186) (w 0x62c0a6837c8137 0xc8a05fc08b0736 0xf54191414d87a2 0x5d6045824282df)) (q (w 0xfea0bbc08b07f1 0x22c1fb41878116 0x64e045840e8313 0x102a0cec08b0779) (w 0x65c191419f8116 0x68e1e08342832f 0x12420d6c76b0645 0x1bfc19141b18116)))) (q (q (q (w 0x70e04584bc837f 0x1b20e2c08b0911 0x22c25f406d8116 0x76e045841c8397) (w 0x133a0f5c08b0889 0x22c16a41ef8116 0x7ee04584dc83ef 0xc8a100c08b07c9)) (q (w 0x22c24c4221896a 0x8961e0827e8447 0xc8a113c08b0605 0x1f1c19142298f6a) (w 0x8c633d8322845f 0xe6211fc08b0cb1 0x66c19142438782 0x91604584fe8337))) (q (q (w 0x1402124c08b063d 0x22c11d42518116 0x96e1e082fe8477 0x182131c08b0a15) (w 0xf0423540618782 0x5e1e0801684cb 0xd42137c41b0645 0x22c25642738116)) (q (w 0x9fe045832684f3 0x18ba147c3c10965 0x1c0c19142938116 0x4f61e0813c852b) (w 0x110a14dc08b096d 0x22c01b429f8116 0xa8604584f2806f 0xc8a01cc0390645))))) (q (q (q (q (w 0xf0426841e183c2 0xaa624e8322854b 0xc8a155c3c10cb5 0xf040404015802a) (w 0xabe04585b68103 0xfaa0b2c1650645 0x22c09042b18116 0x461e080108243)) (q (w 0x172042c08b0109 0x22c097405d8116 0x6861e081a0825f 0xc8a04fc08b013d) (w 0x22c0ca40038006 0xaf604583f2832b 0xc8a045c08b0201 0x10e40f5400b8016))) (q (q (w 0x178c04485de8203 0xb1635881ee8113 0x6c2163c3db0311 0xcdc3f942cf8316) (w 0x181430382d183f6 0xb5e036848a85ab 0x148a073c05301cd 0x1a940f540ef81de)) (q (w 0xc941f842d98a22 0x148a173c6970a86 0x3a407585430b46 0xba62b184570ac6) (w 0xa42cd42eb8b4a 0x5be0c0816e8053 0x16bc17580f10a85 0xba42cd828301b2)))) (q (q (q (w 0x366175854301de 0x942077c66f03f5 0x2fc1504283808e 0x15bc0d98564817f) (w 0x1514260854e8367 0xb9c05d81b301d2 0xb94261802d007e 0xc9419086ed0632)) (q (w 0x31c28841b38d2e 0x1b541e340c78592 0xf640b742e78672 0x80e13e820282df) (w 0x5d213ec40903ed 0x1abc0f7417585ae 0xe1c16842d78dd2 0xba60a2813485a3))) (q (q (w 0xa0a175c49f03f5 0x14a4150416982d2 0x6a2176c07b0507 0x85c15e4097812e) (w 0x734127824b02be 0x8f4265820e8353 0xf6c113423d842e 0xda113c25704b2)) (q (w 0x96412a807b0262 0xbac03a40378b8a 0x95c12a801a8263 0x95412981308037) (w 0xd6a175c5ef057b 0x1664077c10701de 0x96412980ee85ef 0x17d41d182f681df)))))) (q (q (q (q (q (w 0xbde12c8253073e 0x3bc2fa83ab05d5 0x9b400d40ef8b32 0xea420b401b83ee) (w 0x1bbc2738355076a 0x96412981eb03f6 0xbdc2fc85f501de 0x17f2077c0ef075a)) (q (w 0x96412a871f0632 0xcbc2d842598bee 0x17e412c84d901de 0xbae1d483a304b3) (w 0x9541d381310bdd 0x4c617582530b32 0x16c401b82bd03c1 0x17dc175859901de))) (q (q (w 0xde09882590262 0x1712098c4930451 0x234154401b8036 0x16c412b825304fa) (w 0xaa42d841e181de 0x3c42a4425581de 0x7842f88255014e 0x3bc2d8803f0bb2)) (q (w 0x6e01b85f30036 0x17f411382f10bf5 0xb7200dc01b09ea 0x95c12981f7095e) (w 0xa0a00dc01b0be2 0x1ac046870f0002 0x474091807b037e 0x8bc04381310222)))) (q (q (q (w 0x59406b8689002a 0x606580b30462 0x1f9a00ac0310c2d 0x1e0c26d40318536) (w 0x186405182d8806f 0x21e1b0818680d7 0x3e407f83cb0b15 0x35e00d871a814f)) (q (w 0xc6c077c1f508fd 0x47610b81fc8223 0x5ba098c107012d 0xa0415781c30582) (w 0x1e0c20186190c96 0x155a0b2c1f7095e 0x5960b281bf8b4a 0xa60b0802900e5))) (q (q (w 0x5942de803f02f9 0x6fa0b0c5a50aae 0xfc2f3816581e2 0x189c179806a82fb) (w 0x5840be85bd0222 0x16f405d82d880d7 0x189c0b0806b02fa 0x1e0c30c406b8222)) (q (w 0x31c30c406b80d6 0x46415040c785e6 0x189c063847e8233 0x31e088806b0522) (w 0x28c30c82f30175 0xfc33e40c7818e 0x31e03580c70b7a 0x1ac2bb86790015))))) (q (q (q (q (w 0x1ae035847f018e 0x10ca063c01b0861 0x6c2cb41618036 0x6fe00d859282fb) (w 0x14da0e1c01b03e1 0x6c15f41e18036 0x17600d805c83e3 0x22a097c01b025d)) (q (w 0x10140ed401b8036 0x22e2de807b0706 0x143a000c0010529 0x5bc0d84227858a) (w 0xc6c005416f8396 0x49618b81248397 0x159407481f50a89 0xe94327808e845f))) (q (q (w 0xa6c31f81ef0d62 0x23e30f80930c1e 0x19340f383ab0c7d 0x75c18d808f0742) (w 0x17b4329803f0b82 0xdc26d80f10806 0x6e2047c7210aba 0x5de0ea81770786)) (q (w 0x7fa07bc0f70951 0x195a019c1fd0066 0x64a0b2c5e702ca 0x152a0a3c21f028e) (w 0x7da0dcc60d03ae 0x170a085c2690216 0x202a0ffc5df018a 0x75c0f3421f82fe)))) (q (q (q (w 0x9bc17880a483cf 0x13d4376857d062e 0x8d611a87e88463 0xe8c1d7823108fd) (w 0x8c63c1804b01d2 0x94e24982cf0359 0x61a12ac78303c5 0xd840dd86a309ee)) (q (w 0x15ec1d28573020e 0xfc06c80e90122 0x8c403d87830096 0x60410b873c830f) (w 0x6c0d882d70aca 0x3640488695006e 0x8c403d85710abe 0x12c0748575007e))) (q (q (w 0x15ec0eb8783030e 0x3a401f80d905e2 0xde025878305de 0x11fc0bf81270dd9) (w 0xde12a8783006e 0x12e2be80a50aed 0x14ec1f482170df9 0xda048c0eb0a72)) (q (w 0x1e0c172403785e6 0x49e0ae807a814b 0xde17980370149 0x177a042c0850311) (w 0x18aa052c1ff0526 0xc40cc415d8a22 0xa7c306403185f6 0x80a0c3c62b0c8a)))))))) (q (q (q (q (q (q (q (w 0x62614381610f22 0x10e4352817705bd 0xb6417a41778cba 0x1a940bb815c8333) (w 0x5de35284d702bb 0x18a0c7c0a3031d 0x1f5a0ebc1f7095e 0x58426441018202)) (q (w 0x2c42e74203867a 0x92431940b18c46 0x926404807a8463 0x153a12ac01b0c49) (w 0x96607882578b4a 0x109a137c5df094a 0x151213ec2fb0b4a 0x9ac03142838b4a))) (q (q (w 0x55419c84c7018e 0x9b414f80b50136 0x7dc2eb8449095e 0x17542a2869703b6) (w 0x18e16485810b8e 0x3c403180c50525 0x18e1a78037005a 0x3c403182570949)) (q (w 0x29401640638756 0x18e0318037014b 0x2d61a4834b0339 0x3c403182830015) (w 0x9ae2d2844c82ab 0x5aa143c5a50aa9 0x1a5c0a9808d067e 0x181c2aa80550952)))) (q (q (q (w 0x1a5c307408d81e2 0x146c15882fb0436 0xeb403d8167011a 0x123c232844902ca) (w 0x55406283a503b6 0x95c01b802d073e 0x23607880630016 0x5ae07882870015)) (q (w 0x59c02a809f0c1d 0x5ac19283ad00f6 0x55406282a102ca 0x36405180630016) (w 0x2341d28037005a 0x18c0058257073e 0x7e2046c3ab01e2 0xc9426485ed0676))) (q (q (w 0xb6c029804f02c2 0xe942f2801f0516 0x12bc13684d90136 0x76c0fb80190892) (w 0x18c005834f0bb6 0x179c0ff85df0b06 0xdc016808d073e 0x13e1708546803f)) (q (w 0x116a00fc3ab003d 0xc6c08f4053818e 0x2361d6807a80c7 0x27e07c814f0b1d) (w 0x12a02ec2b700b9 0xc6407681558636 0x58418d800e82c3 0x7c0e5801f073e))))) (q (q (q (q (w 0xd341a5819e803f 0x18ac111860c82c3 0x5ae01b802d0c7a 0x15cc0cfc5a50fcd) (w 0x3c414141cb81da 0x31413741f9879a 0xa4c01641f983f2 0x7e60fc826f006e)) (q (w 0x13dc13c82c30401 0xb422c84f100da 0xf8c0424201806e 0x7c0cf408583b2) (w 0x2a0cfc1f90016 0xb8a0ecc1f904d6 0x42e134810b060e 0x2c07880c50505))) (q (q (w 0x2840c4426b83f2 0x29c195829b051a 0x7ac37781f704da 0x62601b802d0596) (w 0x624146c3a104f9 0x13dc13c830d0462 0xabe0fb826d00da 0xac62a286970bad)) (q (w 0x9b419582010679 0x183c3ce875503ee 0xb40b28361064a 0x7ac377800b006e) (w 0x9ac15781648403 0xaf600f81f9033e 0x9b4186818904f1 0x1694238418983ee)))) (q (q (q (w 0x67c135800b0312 0x58215fc01f03f2 0x38e1a6834b01c6 0x137c10082bd057e) (w 0xabc036850509ee 0x7e40cf81d904d6 0xe9c1434201803e 0x17c03d81670cfe)) (q (w 0x14ec2ae8029008a 0x3cc0b282b1064a 0x76c232800b01e2 0x7e40cf826b055e) (w 0x64202fc201003e 0x51c0428267038a 0xa0c10d813303c2 0x13dc24582790596))) (q (q (w 0x76c21f806d0a0a 0x7ac37783610a42 0x38c01b80f1005a 0x9ac157805f00d6) (w 0x67c0fc800b03b2 0x1b428284f709be 0x2c0788257003e 0x62202fc06303f2)) (q (w 0xb42ef81ff0446 0x17c2ed85e30bc2 0x3c18d801f006e 0x17c052406b80be) (w 0xe9c0354085806e 0xe1c034819c814b 0x5429386970bda 0xb0c14481f080d3)))))) (q (q (q (q (q (w 0x166c13c830d04ee 0x1a403381f704da 0x179c1b080a50bca 0x1b426f8085055e) (w 0xdc01685df03fe 0x178c00785eb0bc2 0x1ac156801f00be 0x3e02f800f0636)) (q (w 0x3fc2c684f90b21 0x97c322401f81f6 0x14b4201835c80bf 0x52c08e824680d3) (w 0x1324173406b82be 0x2f40df812b018e 0x98c04c803303fa 0x10fc0f584eb0316))) (q (q (w 0xce08280f903b6 0xcc05f80dd06b1 0x76c21f846500d6 0x62c05181b1039a) (w 0xb40f58439031e 0xce01f80d9006e 0x161c02d862104a9 0x28c06e80c504f6)) (q (w 0x183a035c037005a 0x12a400f86030036 0x10f4051806b0232 0x21601b802d03ee) (w 0x7c254801b0fa5 0x3bc1bf8231011e 0x7d418b83190636 0x13dc03d80a3071a)))) (q (q (q (w 0xb40fb843d00da 0xeac01f80d9006e 0x21425486068037 0x7dc21e80a300d6) (w 0xdfa00fc037005a 0xc94035c3cd0952 0xeac00d801f0d2e 0x28c03d81f7087a)) (q (w 0xfc01b802d01b2 0x6e1cf83a5075a 0xc6406986e90bad 0x1c72042c31b0aca) (w 0xadc03a80d70586 0x172c04d828b0186 0xeac2e384a9010a 0x16042e680a300f6))) (q (q (w 0x1b4282801b0ba2 0x9b425784a1087a 0x36401b802d03ee 0x6c2e983ad007e) (w 0x63a00dc39f074a 0xb406c8033020e 0x80a019c03f006e 0x1a14139407581fe)) (q (w 0xd840ef4085820e 0x70c03a847b06ae 0x6f40dd809d0306 0x46430285850f9e) (w 0x1bbc21c803f0472 0x7dc21e84a903d6 0x28c150804d00a2 0x18340dc808680a3))))) (q (q (q (q (w 0x171a03ac6090c0a 0xb405185cf0536 0x6c01f803701b2 0x21c01980de810f) (w 0x21e1d381db08ee 0xa6c254831b0d85 0x28c0fa838d00ea 0x7dc21e80d9005a)) (q (w 0xfc01b806d09ee 0xe741d380df0036 0xb0c2978666811f 0x39c13c84ab0092) (w 0x26c05382770542 0x1cac03a8301018a 0x10f401b802d0146 0x13dc0fb826d095e))) (q (q (w 0x1260f586ef00da 0x169403a829b0161 0x13dc0fb843d0146 0x144246407580da) (w 0x1ac1e680af0542 0x36401680a306e2 0x7dc21e808f010e 0x6c01f8037074e)) (q (w 0x1d6201807480a3 0x23c06c802d00a2 0x6c01f8037074e 0x6b2028c39d01be) (w 0xc640a6868f07fe 0xb0418d822f0066 0xdc01680d90e3a 0x7dc25783af00f6)))) (q (q (q (w 0x1441a081db08ee 0x8d2043c01b007e 0x14404383b10632 0xc6c092831b0036) (w 0x78c18c821e810f 0x21e04381f50636 0x174c2a281e70ba9 0xcc0d6408f8b9e)) (q (w 0x23c19283af00f6 0x12bc23b871d0582 0x1e0c01681f703b6 0xd0406c84030b4a) (w 0xce028801b007e 0xc3408b872101e9 0x98415a8285054e 0xf341508045038a))) (q (q (w 0xb406c80a3010e 0xfc01b81f704da 0x8cc12940338066 0x5cc3f482c1039a) (w 0x1d403d8139011e 0xcc04385a50806 0x28c00d81f7095e 0xfc06c8037005a)) (q (w 0x14a4042866080eb 0x76c23b807b05da 0x20242018048810b 0x28c03a877f010a) (w 0xfc06c8037005a 0x126019801b010e 0x8d403d801f0919 0xf3401680a30542))))))) (q (q (q (q (q (q (w 0x14401f80d9006e 0x1ac334807a803f 0x10f4019801f0d2e 0x28c150804503ee) (w 0x21c02483cd005a 0x7e01f80d9006e 0x7c0f1880905d9 0xdc01680d90146)) (q (w 0xfc0198049079a 0xc94084401f810e 0x2aa019c17f049e 0xb406e86610216) (w 0x14a40ee4049806e 0x1cac02482a100d7 0xcc1d081f7095e 0x6c06c85a50176))) (q (q (w 0x7c043803f00a2 0x1ac0bf873a8037 0x36405182a1008a 0xfc1d08037005a) (w 0x21c00d83cd003e 0x12c423b81308037 0xce1b0823e803f 0x12609883610aad)) (q (w 0x1ea028c13700f5 0x524032406b82b6 0x15e02b807a80cb 0x1ea03ac17100f5) (w 0x55c03d408582b2 0x23e249807a810f 0x1ea04cc22500f5 0x43c03d409d8236)))) (q (q (q (w 0x29e08a807a814b 0x19d2055c1490335 0x2a403d40af8292 0x2c60a4813c8153) (w 0x1ea05dc1490e79 0x5cc03d40138026 0x1ee089807a817b 0xb2045c1490115)) (q (w 0x12e432240bf806e 0x191c1c681f500be 0x3e00d800e80bf 0x13a062c5a50015) (w 0x1e4029404f8b12 0x3407d8143026a 0x1b640db81bb005e 0x8408382510cca))) (q (q (w 0xbf41f3400d82ce 0x177c06085e48043 0x178c2f685e70bb6 0x14e20180ce805f) (w 0xb9203cc0fb013d 0x131204fc3250d2e 0xe4c147860f0856 0x3060fd866f06c2)) (q (w 0x3e007801b0041 0x7dc00dc4af0331 0x33e0f9800e818f 0x38e31e82d10ca5) (w 0x191c04a86cf058d 0x1b427b85bb0c8a 0x39e2cf800e812b 0x85404c81a10539))))) (q (q (q (q (w 0x4ec00740ef801e 0x336066800e81e7 0x3a07ac20b001d 0x32c00740f9840e) (w 0x3ee116800e8197 0x3a064c0c9001d 0x84400740ff841a 0x42e109800e8213)) (q (w 0x3a087c20f001d 0x65c0074113842a 0x146028800e822b 0x3a08bc205001d) (w 0x26400741198412 0x46e253800e8133 0x3a055c0ab001d 0x2bc007411d8452))) (q (q (w 0x49614a800e815f 0x3a095c25b001d 0x13f400741318a9a 0x2ee05d800e8267) (w 0x3a009c013001d 0xf400740398072 0x4d6154800e807b 0x3a09bc2ab001d)) (q (w 0xc007413b83ca 0x4f6261800e8007 0x3a0a1c1b5001d 0x193c007407b80f6) (w 0x33e06782e8828f 0x3a0a4c23d001d 0x400740418082 0x7a4086803c8003)))) (q (q (q (w 0x16e416885c0801f 0x60410b810a807b 0x180428f86268217 0x53616480df0297) (w 0x90a0abc50305a9 0x2242f24159822e 0x18b416886248113 0x16f20adc6270c46)) (q (w 0x14c201ec5bb007a 0x5c629a853305a2 0x16ec2e0812d0b79 0x4f404f41738b7e) (w 0x4b40a4843a813f 0x2fc08880e30286 0x7b4091806e825b 0x1ac0438043049e))) (q (q (w 0x3bc18d8099062e 0x36405f80a3018e 0x4e2035c0df00b2 0x2fc04c829d0582) (w 0x37c02c81f7095e 0x224051815c80df 0x139c0f580d9017e 0x1ac06f805903f6)) (q (w 0x1a5c09d408980de 0x224094812b0133 0x188c14f860481df 0x2540b2802f0182) (w 0x3bc0fd84e7017e 0x1ec037805901be 0x1ac0ee80890252 0x464043824c80d7)))))) (q (q (q (q (q (w 0x24404e80bc80df 0x114066804b00de 0x36405f80a30542 0x1ac059813d03ba) (w 0x36405f80a3018e 0x33408f406f80b2 0x1ec0a6813880f7 0x19bc035806f03ba)) (q (w 0xdc0fb81fb095e 0xd2035c059017e 0xd60a383170492 0xd412e82490601) (w 0xd601b813d028e 0x28c05f85a50061 0xd400580d9017e 0x18da018c06b00b2))) (q (q (w 0x56c0ab81d3053e 0x106402c80c6806b 0x2fc018838d05fa 0x394127406b806e) (w 0xbf411083ff07ce 0xdc035808f071a 0xfc03140318062 0x452037c03100d7)) (q (w 0x264087408782b2 0x21e06f8031010e 0xae40688223025d 0xb2406d80a1061e) (w 0x9b425780bf006a 0x7ec273816303ee 0x13ac008815b02ae 0x74295401183d6)))) (q (q (q (w 0x2fc04d8010806b 0x12bc21e815702b6 0xc008c1f704da 0xd040948087006e) (w 0xc400980df00b2 0x264084408780de 0x15c0204089810e 0x1d408681270076)) (q (w 0x60415282bb006a 0x13ac04480370226 0x1bc043812503d6 0xc400980df00b2) (w 0xd60ee8031001e 0xee05381c70011 0x6cc00180850151 0x37c1a080310632))) (q (q (w 0xe01a80f500a2 0x182020c0e30c89 0x144018803b039a 0x4201dc03501ea) (w 0x1bc020803b00b2 0x37c01880130252 0xc4001811d0006 0xe0ee80df0682)) (q (w 0x3fa008c0f90485 0xc01a80110132 0x4005401181be 0xc4001803f0022) (w 0x29401280148023 0xc401f80d50012 0x3fc01a80cb0192 0x16401780ed0096))))) (q (q (q (q (w 0x44001803f00de 0x37c01881fb09ce 0x5ac23780d08007 0x52c152814d0c86) (w 0x16401b80bf00f6 0x19bc27580030302 0x7dc0fd81eb04da 0xd40598031007e)) (q (w 0x4408e801101be 0x77406f83410062 0xe0468031001e 0x17942ef829f0bb5) (w 0x1a6429481ce801f 0x19439d401183f6 0xc5c37680808027 0xb420c801a802b))) (q (q (w 0x1cc00a801703ee 0xe0407980090046 0xe9c00885a302f2 0x4a004c0030252) (w 0x440bc8009000a 0x4a400180f3074e 0x16741f4855c8013 0x168c0b887688023)) (q (w 0x12c07480eb0022 0x460878133042e 0x2400881170df9 0x78a004c13d0252) (w 0x1354201801185fa 0x10c03840098012 0x7dc2578199052e 0x5e420c81310346)))) (q (q (q (w 0xc00380650b46 0x44c0418275005a 0x1e1d38137000a 0x4443d083e90f79) (w 0x4c075801c8027 0x1c02581eb09d6 0x6840418275005a 0xe9c10b80050302)) (q (w 0x4ac09881370226 0x14e2002c0090236 0x117a003c63d02d2 0x4e31f864708f2) (w 0x5e003801587d2 0x742009c0130b81 0x3ec0b9804b002e 0x5e0fd866f042e))) (q (q (w 0x5cc13280150b39 0x60403f8083034e 0x4ac09b8113042e 0x7ec337811b0262) (w 0x4aa00ac1eb09d6 0x1400a811b002e 0x42002c0090006 0x24002813109aa)) (q (w 0x18fc0b4853a800b 0x3843eb40098b82 0x11cc0a840118706 0x182200ac167029e) (w 0x7ec34c801504fe 0x5600183a7046e 0x108c25780a30b69 0xa4a00bc0d9017e))))))))) (q (q (q (q (q (q (w 0x53c0a8827101ba 0x2fc0fd869902ce 0x5200bc003002e 0x4a00ac129000a) (w 0x25401e8111025a 0x19bc00c86af09b2 0xc0f5843903f6 0x5c070808a8037)) (q (w 0xf405f80a30036 0x4a40028003002a 0x6ac2f240158366 0x5e2f185eb0b5e) (w 0xdc00dc0a302ed 0x36418c81eb017e 0xe9c2c4401d800a 0x17ac00b81070d7e))) (q (q (w 0x440fd866f0bc6 0x86200bc1eb0872 0x59c128800d00aa 0x5d408581b0801b) (w 0xe9c006863d03aa 0x1a64036848b0146 0x2fc0f5843903f6 0x361b8816701b2)) (q (w 0x1142268029000d 0x1e00182510dba 0x1abc00382cd0c79 0xc1c381670032) (w 0x1832003c06d09be 0x172011c23b0182 0x8c31e860503aa 0x2540098387000e)))) (q (q (q (w 0x2d4076800d0096 0x4400b816700f2 0x10e401b80bf01b2 0x7ac26f86990cde) (w 0x5400e806d03f6 0x33a003c0050006 0x19aa006c14508a2 0x41c13982450386)) (q (w 0x4e09481128023 0x6040c681850022 0x160c2f08107037a 0x28c0f584390bc6) (w 0x41c20185728023 0x60400940158006 0x3b400a81bd029e 0x36405f80a30022))) (q (q (w 0x7ac21c81fb0d32 0x1c00281650006 0x5042f0816c800b 0x1e12882730482) (w 0x1a008c1cb0bc5 0x57c12781af00ce 0x1e0e683b304a2 0x1c02a86870519)) (q (w 0x6f40e680fd030a 0x36405181070376 0xc0f58439017e 0x18f40e680ac800f) (w 0x18fc0bd8331049e 0x13dc0038011027a 0x912002c00500da 0x11f40fd4007820e))))) (q (q (q (q (w 0x179416685e68027 0x100c08f40158bd6 0x7620184a4802f 0x156a011c1f50ab9) (w 0x6c0f5402583ea 0xc6400a85ec8037 0x39a00ac06d0a0a 0x7d41bf40298162)) (q (w 0x8c01281c90952 0x4f4014804b01d2 0x28c01b838d002a 0x14140fb843d01b2) (w 0xc05f83a500da 0x8e00780be802b 0x9631680b70af9 0xa62ba829f0add))) (q (q (w 0x2dc06986e90c49 0x9c25480250052 0x9b421e80370456 0x2fc036850503ee) (w 0x8c09e8403004b 0x2fc1d280d90146 0x2ea011c0150006 0x92c0e681b10302)) (q (w 0x6c09e802501f6 0x28c01b80150046 0xe9400180bf01b2 0x5411c8016802b) (w 0x54076831902aa 0x57411c8020802f 0x28c0f58015002e 0x561cf80bf01b2)))) (q (q (q (w 0x3340fa80f706fd 0xc05f80d90146 0x5400280c70166 0x5605f80d90146) (w 0xe94007401780d6 0x5c00a803f017e 0xa7c2018426801f 0xfc00e83a500a6)) (q (w 0x6e00a8017017e 0x3b417286970095 0x134c14f8554803b 0x8e1ed85a5017e) (w 0x61c01185a50cbd 0x2fc03684f7074a 0x6c00e832501e2 0x5400b800f007e))) (q (q (w 0x8c2d282fa8047 0x3c01f801b003a 0x9ba007c39f002a 0x9f4134801703ae) (w 0x5401f800f0022 0x461d5800f817e 0x154c2ad804908bd 0x17c02581f501d2)) (q (w 0x7ac23b86ef071a 0x141d380cd03b6 0xfc09e80d90022 0x3c05f800300c6) (w 0x12c1648226802b 0x27c00a80bf094a 0x168c29640178042 0x9642ef401b8a9e)))))) (q (q (q (q (q (w 0x9b425783c8803b 0x5c00e80bf03ee 0x13540344017802a 0x6a00ec0bf027e) (w 0x2fc138862b012e 0x7416c803f01b2 0x28c05982a1008e 0x5c01f80d9000a)) (q (w 0x7dc0ed826d08ee 0x2fc00180150022 0x4a002c00f0742 0x7c027400f82ce) (w 0x1f9a008c5470bc6 0x2e422680110206 0x36417d84190806 0xe9401b80bf0016))) (q (q (w 0x702008c0050006 0xe942a385890126 0x155a009c0bf006e 0xe402a80f1001e) (w 0x1400081290006 0x441ce800b0026 0xb041404001800a 0x151c0fb816f095e)) (q (w 0xcec151400f800a 0x30c15984c701ae 0x4140ca828b02fa 0x1f418d87d70a9e) (w 0x6c4250847709b2 0x76c00c81210542 0x3c42a8855503ee 0x2e4226805b001e)))) (q (q (q (w 0xbec20c840300aa 0xdc05f800b01b2 0x2e0018001000a 0xc09a83fd015d) (w 0x3da007c005022a 0xc2a385dd0126 0x3c05980050072 0x46000800b006e)) (q (w 0x1ec2aa851b0a9d 0xe400180bf01e2 0xdc00780b3000a 0x600880010016) (w 0x178c2f581070065 0x2e2a385af0bce 0x2a007c3ab0001 0x2fc001800f0742))) (q (q (w 0x1400082ad0072 0x41c080400b87ce 0x2fc001800f0fce 0xe41f380b901b2) (w 0x2c0028001055a 0x13540a381e28003 0x1c04015400b8002 0x51c0f180370016)) (q (w 0x1406280018002 0x3e00085a30017 0xfc00180090c99 0x7d400040098016) (w 0x403b800a8023 0x5bc05582d28027 0x10443d081a907b2 0x1da41e98291070e))))) (q (q (q (w 0xa8437e8147042e 0x4f41d583a50a52 0x7ec27281ef0d5e 0x4c17e80030022) (w 0xbcc01680d90146 0xfc0008005001e 0xe1c00640058016 0x5840c9821d009a)) (q (w 0x57c10b8153000e 0x69407e824f0496 0x41c3eb81bd039a 0x1400485a50532) (w 0x11dc35780d90146 0x4c0ed81ef08ca 0x3c179813d005a 0x2c000803f0006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h55 h59 h61 h79 h84 h90 h95 h97 h111 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u31 31) u61 61),(R (R Z3119 u123 123) u128 128),Z4104⟩,⟨(R u65 Z443 65),(R u108 (R u98 Z1839 98) 108),Z3593,(R u65 Z443 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u108 (R Z2273 u106 106) 108),Z3866,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1235,(R u119 Z2742 119),Z3985,Z1235⟩⟩,⟨⟨Z172,Z1510,(R u63 Z3266 63),Z4125⟩,⟨(R u15 Z530 15),Z1905,Z3686,(R u15 Z530 15)⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u112 (R u110 Z2369 110) 112),Z3900,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u127 (R u119 Z2840 119) 127),Z4026,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z282,(R u16 Z1623 16),Z3341,Z4158⟩,⟨(R u15 Z632 15),Z2064,Z3763,(R u15 Z632 15)⟩,⟨(R u18 Z1077 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3922,(R u18 Z1077 18)⟩,⟨Z1370,Z2912,Z4049,Z1370⟩⟩,⟨⟨(R Z350 u79 79),Z1746,Z3539,(R Z350 u79 79)⟩,⟨(R u15 Z735 15),(R (R Z2195 u44 44) u59 59),Z3827,(R u15 Z735 15)⟩,⟨Z1184,Z2652,Z3943,Z1184⟩,⟨(R u84 Z1425 84),Z2977,Z4071,(R u84 Z1425 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1481,(R (R Z3198 u46 46) u61 61),Z4110⟩,⟨(R u65 Z450 65),Z1860,Z3613,(R u65 Z450 65)⟩,⟨Z937,(R (R Z2297 u46 46) u61 61),Z3875,Z937⟩,⟨Z1247,Z2756,Z3997,Z1247⟩⟩,⟨⟨Z185,Z1519,(R u63 Z3273 63),Z4130⟩,⟨Z554,(R u110 (R u98 Z1948 98) 110),Z3718,Z554⟩,⟨Z1023,(R u63 Z2394 63),Z3906,Z1023⟩,⟨(R u18 Z1299 18),(R u127 (R u119 Z2847 119) 127),Z4031,(R u18 Z1299 18)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1654 u95 95) u128 128),Z3467,Z4162⟩,⟨Z650,Z2076,Z3774,Z650⟩,⟨Z1129,(R u34 (R u18 Z2557 18) 34),Z3926,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2935 u59 59) u61 61),Z4054,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z1763,Z3553,(R u40 (R u16 Z373 16) 40)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u108 Z2205 108),Z3835,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1192,(R u84 Z2682 84),Z3947,Z1192⟩,⟨(R u84 Z1429 84),(R (R (R Z3015 u90 90) u106 106) u114 114),Z4076,(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1497 u95 95) u125 125),(R u110 Z3220 110),Z4114⟩,⟨(R u15 Z518 15),Z1874,Z3620,(R u15 Z518 15)⟩,⟨(R u84 Z951 84),(R u110 Z2309 110),Z3881,(R u84 Z951 84)⟩,⟨Z1259,Z2763,Z4015,Z1259⟩⟩,⟨⟨(R u1 Z207 1),Z1536,Z3325,Z4147⟩,⟨(R Z612 u80 80),Z1973,Z3724,(R Z612 u80 80)⟩,⟨Z1038,(R u63 (R u15 Z2401 15) 63),Z3912,Z1038⟩,⟨Z1344,(R u119 Z2855 119),Z4036,Z1344⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1658 u80 80) u128 128),Z3495,Z4166⟩,⟨Z671,Z2106,Z3791,Z671⟩,⟨(R (R Z1153 u31 31) u55 55),Z2598,Z3932,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1398,(R (R Z2959 u123 123) u125 125),Z4060,Z1398⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z1790,Z3574,(R (R Z403 u80 80) u104 104)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u112 (R u108 Z2255 108) 112),Z3847,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u84 Z1214 84),Z2700,Z3953,(R u84 Z1214 84)⟩,⟨Z1439,Z3082,Z4081,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1503,(R (R Z3225 u125 125) u128 128),Z4120⟩,⟨(R u15 Z524 15),Z1888,Z3639,(R u15 Z524 15)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u112 (R u110 Z2358 110) 112),Z3885,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1277,(R (R Z2802 u86 86) u114 114),Z4020,Z1277⟩⟩,⟨⟨(R u65 Z232 65),Z1606,Z3333,Z4154⟩,⟨Z627,(R u40 Z2017 40),Z3738,Z627⟩,⟨Z1064,Z2511,Z3916,Z1064⟩,⟨(R (R Z1364 u31 31) u59 59),(R u40 Z2873 40),Z4044,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z330,(R u34 (R u1 Z1669 1) 34),Z3517,Z330⟩,⟨(R u110 Z717 110),(R u34 Z2125 34),Z3803,(R u110 Z717 110)⟩,⟨(R u119 Z1168 119),(R (R Z2619 u55 55) u59 59),Z3937,(R u119 Z1168 119)⟩,⟨Z1407,Z2965,Z4065,Z1407⟩⟩,⟨⟨(R u1 Z420 1),(R u40 (R u34 Z1800 34) 40),Z3582,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 (R u108 Z2266 108) 112),Z3859,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u84 Z1225 84),(R (R Z2722 u55 55) u61 61),Z3958,(R u84 Z1225 84)⟩,⟨Z1455,(R (R Z3094 u44 44) u59 59),Z4095,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),Z3177,Z4106⟩,⟨(R u65 Z446 65),(R u108 (R u98 Z1840 98) 108),Z3594,(R u65 Z446 65)⟩,⟨Z917,Z2276,Z3868,Z917⟩,⟨Z1236,(R Z2751 u125 125),Z3987,Z1236⟩⟩,⟨⟨(R u84 Z173 84),Z1513,(R u63 Z3268 63),Z4127⟩,⟨(R u15 Z531 15),(R u40 (R u34 Z1906 34) 40),Z3688,(R u15 Z531 15)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u112 (R u110 Z2370 110) 112),Z3901,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u127 (R u119 Z2841 119) 127),Z4028,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1628 u31 31),Z3462,Z4159⟩,⟨(R u15 Z633 15),Z2065,Z3765,(R u15 Z633 15)⟩,⟨(R u18 Z1081 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3923,(R u18 Z1081 18)⟩,⟨Z1381,Z2922,Z4050,Z1381⟩⟩,⟨⟨(R Z351 u79 79),Z1751,Z3540,(R Z351 u79 79)⟩,⟨(R u15 Z739 15),(R Z2196 u59 59),Z3828,(R u15 Z739 15)⟩,⟨Z1186,Z2655,Z3944,Z1186⟩,⟨Z1426,Z2978,Z4073,Z1426⟩⟩⟩,⟨⟨⟨Z88,Z1490,(R Z3199 u61 61),Z4111⟩,⟨(R u65 Z452 65),Z1866,Z3614,(R u65 Z452 65)⟩,⟨(R Z938 u20 20),(R (R Z2299 u46 46) u61 61),Z3876,(R Z938 u20 20)⟩,⟨Z1248,Z2757,Z4005,Z1248⟩⟩,⟨⟨(R u84 Z186 84),Z1520,Z3317,Z4131⟩,⟨Z558,(R u110 (R u98 Z1949 98) 110),Z3719,Z558⟩,⟨Z1025,(R u63 Z2396 63),Z3907,Z1025⟩,⟨(R u18 Z1303 18),(R u127 (R u119 Z2849 119) 127),Z4032,(R u18 Z1303 18)⟩⟩,⟨⟨Z310,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3488,Z4163⟩,⟨Z652,Z2077,Z3784,Z652⟩,⟨Z1130,(R u34 (R u18 Z2560 18) 34),Z3928,Z1130⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),Z4055,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u80 80),Z1764,Z3559,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2211,Z3837,(R u16 (R u15 Z779 15) 16)⟩,⟨Z1202,Z2690,Z3949,Z1202⟩,⟨Z1430,(R (R (R Z3016 u90 90) u106 106) u114 114),Z4077,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1498 u125 125),Z3221,Z4116⟩,⟨(R u15 Z519 15),Z1880,Z3632,(R u15 Z519 15)⟩,⟨(R u84 Z952 84),Z2320,Z3882,(R u84 Z952 84)⟩,⟨Z1260,Z2767,Z4017,Z1260⟩⟩,⟨⟨(R u1 Z211 1),Z1542,Z3327,Z4149⟩,⟨Z618,(R Z1984 u55 55),Z3733,Z618⟩,⟨Z1039,(R u63 (R u15 Z2402 15) 63),Z3913,Z1039⟩,⟨Z1349,Z2859,Z4038,Z1349⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R u1 Z1663 1) 34),Z3496,Z4167⟩,⟨(R u16 Z674 16),(R (R Z2112 u97 97) u106 106),Z3792,(R u16 Z674 16)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2610,Z3934,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1400,(R (R Z2960 u123 123) u125 125),Z4061,Z1400⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z1794 u97 97),Z3575,(R (R Z404 u80 80) u104 104)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u112 (R u108 Z2256 108) 112),Z3848,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1216,Z2707,Z3955,Z1216⟩,⟨Z1447,Z3086,Z4083,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1504,(R u63 Z3235 63),Z4121⟩,⟨(R u15 Z525 15),Z1893,Z3641,(R u15 Z525 15)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u112 (R u110 Z2359 110) 112),Z3886,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1280,(R (R Z2804 u86 86) u114 114),Z4022,Z1280⟩⟩,⟨⟨(R u65 Z237 65),Z1617,Z3335,Z4155⟩,⟨Z628,(R u40 Z2021 40),Z3739,Z628⟩,⟨Z1069,Z2512,Z3917,Z1069⟩,⟨(R (R Z1366 u31 31) u59 59),(R u40 Z2875 40),Z4045,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R u34 (R Z1729 u2 2) 34),Z3524,Z332⟩,⟨(R u16 (R u15 Z725 15) 16),Z2185,Z3806,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u119 Z1171 119),(R (R Z2620 u55 55) u59 59),Z3938,(R u119 Z1171 119)⟩,⟨Z1413,Z2966,Z4067,Z1413⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1802 34),Z3586,(R u1 Z421 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 (R u108 Z2267 108) 112),Z3860,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u84 Z1226 84),(R (R Z2724 u55 55) u61 61),Z3959,(R u84 Z1226 84)⟩,⟨Z1464,(R (R Z3096 u44 44) u59 59),Z4099,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1478,Z3188,Z4108⟩,⟨(R u65 Z447 65),Z1852,Z3595,(R u65 Z447 65)⟩,⟨Z934,Z2291,Z3873,Z934⟩,⟨Z1239,Z2753,Z3993,Z1239⟩⟩,⟨⟨(R u84 Z175 84),Z1515,(R u63 Z3269 63),Z4128⟩,⟨Z546,(R u40 (R u34 Z1917 34) 40),Z3691,Z546⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u112 (R u110 Z2371 110) 112),Z3902,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1290 18),(R u127 (R u119 Z2843 119) 127),Z4029,(R u18 Z1290 18)⟩⟩,⟨⟨Z300,Z1643,Z3463,Z4160⟩,⟨(R u15 Z634 15),Z2067,Z3771,(R u15 Z634 15)⟩,⟨(R u18 Z1083 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3924,(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),Z4051,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z352 u79 79),Z1752,Z3543,(R Z352 u79 79)⟩,⟨(R u15 Z742 15),(R u108 Z2198 108),Z3829,(R u15 Z742 15)⟩,⟨Z1190,Z2664,Z3945,Z1190⟩,⟨Z1427,Z2990,Z4074,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1495 u95 95) u125 125),(R (R Z3200 u46 46) u61 61),Z4112⟩,⟨Z512,Z1867,Z3617,Z512⟩,⟨(R u84 Z948 84),(R (R Z2300 u46 46) u61 61),Z3877,(R u84 Z948 84)⟩,⟨Z1251,Z2761,Z4007,Z1251⟩⟩,⟨⟨(R u1 Z205 1),Z1529,Z3318,Z4132⟩,⟨(R Z560 u79 79),Z1958,Z3721,(R Z560 u79 79)⟩,⟨Z1027,(R u63 (R u15 Z2398 15) 63),Z3908,Z1027⟩,⟨Z1341,(R u127 (R u119 Z2850 119) 127),Z4033,Z1341⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3489,Z4164⟩,⟨Z654,Z2089,Z3787,Z654⟩,⟨Z1141,(R u34 (R u18 Z2561 18) 34),Z3929,Z1141⟩,⟨Z1394,Z2947,Z4057,Z1394⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z1765,Z3560,(R (R Z401 u80 80) u104 104)⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z2222 u111 111) u123 123),Z3839,(R u16 (R u15 Z780 15) 16)⟩,⟨(R Z1208 u20 20),(R u84 Z2691 84),Z3950,(R Z1208 u20 20)⟩,⟨(R u84 Z1437 84),(R (R (R Z3017 u90 90) u106 106) u114 114),Z4078,(R u84 Z1437 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1499 u95 95) u125 125),(R u110 Z3222 110),Z4118⟩,⟨Z521,Z1882,Z3635,Z521⟩,⟨Z960,(R (R Z2328 u111 111) u125 125),Z3883,Z960⟩,⟨Z1273,Z2768,Z4018,Z1273⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1551 u86 86) u90 90),Z3328,Z4151⟩,⟨(R u15 Z621 15),(R (R Z2006 u104 104) u111 111),Z3735,(R u15 Z621 15)⟩,⟨Z1048,Z2488,Z3914,Z1048⟩,⟨Z1355,(R u40 Z2871 40),Z4039,Z1355⟩⟩,⟨⟨(R u15 Z320 15),(R u34 (R u1 Z1666 1) 34),Z3500,(R u15 Z320 15)⟩,⟨Z703,(R (R Z2114 u97 97) u106 106),Z3800,Z703⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z3935,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1401,(R (R Z2961 u123 123) u125 125),Z4063,Z1401⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z1795 u97 97),Z3578,(R (R Z405 u80 80) u104 104)⟩,⟨(R u16 Z788 16),(R u108 Z2257 108),Z3854,(R u16 Z788 16)⟩,⟨Z1217,Z2719,Z3956,Z1217⟩,⟨Z1452,(R (R Z3092 u44 44) u59 59),Z4091,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1507,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4122⟩,⟨Z528,(R Z1901 u97 97),Z3670,Z528⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u110 Z2364 110),Z3895,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u127 (R u119 Z2834 119) 127),Z4023,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u16 Z1618 16),Z3337,Z4156⟩,⟨(R u15 Z630 15),(R u40 Z2030 40),Z3741,(R u15 Z630 15)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2513,Z3918,(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2881 u55 55),Z4046,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z333,(R u98 Z1735 98),Z3536,Z333⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R Z2191 u44 44) u59 59),Z3823,(R u16 (R u15 Z726 15) 16)⟩,⟨(R Z1176 u95 95),(R Z2644 u123 123),Z3939,(R Z1176 u95 95)⟩,⟨(R Z1415 u20 20),Z2968,Z4068,(R Z1415 u20 20)⟩⟩,⟨⟨(R u1 Z423 1),(R u40 (R u34 Z1811 34) 40),Z3589,(R u1 Z423 1)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 (R u108 Z2268 108) 112),Z3861,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u84 Z1227 84),(R (R Z2726 u55 55) u61 61),Z3960,(R u84 Z1227 84)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u108 Z3111 108),Z4101,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1479,Z3195,Z4109⟩,⟨(R u65 Z449 65),Z1854,Z3596,(R u65 Z449 65)⟩,⟨Z935,Z2294,Z3874,Z935⟩,⟨Z1242,Z2755,Z3995,Z1242⟩⟩,⟨⟨(R u84 Z184 84),Z1516,(R u63 Z3271 63),Z4129⟩,⟨Z548,(R u110 (R u98 Z1936 98) 110),Z3703,Z548⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u110 (R Z2380 u106 106) 110),Z3903,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2846 119) 127),Z4030,(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1653 u80 80) u95 95),Z3465,Z4161⟩,⟨Z638,Z2070,Z3773,Z638⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2551 18) 34),Z3925,(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),Z4053,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z353,Z1754,Z3547,Z353⟩,⟨(R (R u15 Z750 15) u31 31),(R u108 Z2200 108),Z3830,(R (R u15 Z750 15) u31 31)⟩,⟨Z1191,(R Z2673 u20 20),Z3946,Z1191⟩,⟨(R u84 Z1428 84),Z2992,Z4075,(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1496 u95 95) u125 125),(R (R Z3201 u46 46) u61 61),Z4113⟩,⟨Z516,Z1872,Z3619,Z516⟩,⟨(R u84 Z949 84),(R Z2302 u61 61),Z3880,(R u84 Z949 84)⟩,⟨Z1256,Z2762,Z4009,Z1256⟩⟩,⟨⟨(R u1 Z206 1),Z1530,Z3323,Z4145⟩,⟨Z565,Z1971,Z3722,Z565⟩,⟨Z1037,(R u63 Z2399 63),Z3910,Z1037⟩,⟨Z1343,(R u127 (R u119 Z2852 119) 127),Z4035,Z1343⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3491,Z4165⟩,⟨Z664,Z2102,Z3789,Z664⟩,⟨(R (R Z1151 u31 31) u55 55),Z2594,Z3930,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1397,Z2948,Z4059,Z1397⟩⟩,⟨⟨(R Z402 u104 104),Z1766,Z3572,(R Z402 u104 104)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u112 (R u108 Z2254 108) 112),Z3840,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u84 Z1213 84),(R u84 Z2692 84),Z3951,(R u84 Z1213 84)⟩,⟨(R u84 Z1438 84),Z3071,Z4079,(R u84 Z1438 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1500,(R u110 Z3223 110),Z4119⟩,⟨Z522,Z1886,Z3637,Z522⟩,⟨Z961,(R u112 (R u110 Z2357 110) 112),Z3884,Z961⟩,⟨Z1274,Z2793,Z4019,Z1274⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1552 u86 86) u90 90),Z3331,Z4153⟩,⟨(R u15 Z622 15),(R u40 Z2014 40),Z3737,(R u15 Z622 15)⟩,⟨Z1063,Z2499,Z3915,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),Z2872,Z4040,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1668 1) 34),Z3506,Z329⟩,⟨Z705,(R (R Z2115 u97 97) u106 106),Z3801,Z705⟩,⟨(R u119 Z1159 119),(R (R Z2616 u55 55) u59 59),Z3936,(R u119 Z1159 119)⟩,⟨Z1404,(R (R Z2964 u123 123) u125 125),Z4064,Z1404⟩⟩,⟨⟨(R u1 Z417 1),Z1799,Z3579,(R u1 Z417 1)⟩,⟨(R u16 Z789 16),(R u108 Z2258 108),Z3858,(R u16 Z789 16)⟩,⟨Z1218,(R (R Z2721 u55 55) u61 61),Z3957,Z1218⟩,⟨Z1453,(R Z3093 u59 59),Z4093,Z1453⟩⟩⟩,⟨⟨⟨Z139,Z1509,(R u63 Z3265 63),Z4123⟩,⟨(R u15 Z529 15),(R Z1903 u97 97),Z3684,(R u15 Z529 15)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u110 Z2365 110),Z3896,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u127 (R u119 Z2837 119) 127),Z4024,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z244,(R u16 Z1620 16),Z3339,Z4157⟩,⟨(R u15 Z631 15),(R (R u40 Z2033 40) u48 48),Z3756,(R u15 Z631 15)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2525,Z3920,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1369,(R (R Z2911 u104 104) u128 128),Z4048,Z1369⟩⟩,⟨⟨Z336,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z3538,Z336⟩,⟨(R u16 (R u15 Z728 15) 16),(R (R Z2193 u44 44) u59 59),Z3826,(R u16 (R u15 Z728 15) 16)⟩,⟨Z1182,Z2647,Z3941,Z1182⟩,⟨(R Z1420 u20 20),Z2971,Z4069,(R Z1420 u20 20)⟩⟩,⟨⟨(R u65 Z440 65),(R u108 (R u98 Z1827 98) 108),Z3591,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 Z2269 108),Z3862,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1228,(R u119 Z2739 119),Z3981,Z1228⟩,⟨(R (R Z1470 u31 31) u61 61),(R u108 Z3113 108),Z4103,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
