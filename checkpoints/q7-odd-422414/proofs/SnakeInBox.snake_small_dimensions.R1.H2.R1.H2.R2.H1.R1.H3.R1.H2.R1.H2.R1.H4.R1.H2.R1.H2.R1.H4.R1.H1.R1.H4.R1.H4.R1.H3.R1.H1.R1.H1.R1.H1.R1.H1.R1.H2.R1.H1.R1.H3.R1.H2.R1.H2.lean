import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12550815898) (lf 3277117) (lf 9518817198302440800262)) (node (lf 14161207443) (lf 14027432139) (lf 1597470) (lf 14161207443)) (node (lf 18143888220177) (lf 1117015867454455960) (lf 15033172035) (lf 18143888220177)) (node (lf 35737416622097) (lf 7449927727) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 84122371432583) (lf 106115221553312) (lf 102264245534736) (lf 84122371432583)) (node (lf 47830836371463) (lf 13893165199) (lf 102266258800686) (lf 47830836371463)) (node (lf 123708011454609) (lf 70375254458400) (lf 136353267253326) (lf 123708011454609)) (node (lf 133602945163411) (lf 133605898215603) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13758505101) (lf 56630687948871) (lf 102264782405656) (lf 13758505101)) (node (lf 7969822186296669536392) (lf 8265082710607389065360) (lf 117659958689846) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 893029) (lf 133056611369066) (lf 3825541159)) (node (lf 100617327796375) (lf 576527280676470840) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 783705509597364358) (lf 14027399305) (lf 102265050841116) (lf 783705509597364358)) (node (lf 720662262378037388) (lf 972895731106496662) (lf 133053390143546) (lf 720662262378037388)) (node (lf 1433647) (lf 16712016073) (lf 1433647) (lf 1433647)) (node (lf 66524816023577) (lf 974959) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1204363) (lf 35738222026781) (lf 3318163) (lf 1204363)) (node (lf 86321931657363) (lf 1695823) (lf 15435874334) (lf 86321931657363)) (node (lf 53328528777233) (lf 67075712827418) (lf 15436636262) (lf 53328528777233)) (node (lf 1450159) (lf 1900752) (lf 1450159) (lf 1450159))) (node (node (lf 109961364447366) (lf 680003) (lf 113259361976336) (lf 109961364447366)) (node (lf 100615582834823) (lf 53331750412305) (lf 113261375242286) (lf 100615582834823)) (node (lf 1008911880453030032) (lf 1843409) (lf 128657222615126) (lf 1008911880453030032)) (node (lf 133053390676114) (lf 8121147507) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 43433863553039) (lf 127008023109831) (lf 113259898847256) (lf 43433863553039)) (node (lf 32437673631771) (lf 7718232147) (lf 128655075131446) (lf 32437673631771)) (node (lf 11745452171) (lf 128108608643271) (lf 11745452171) (lf 11745452171)) (node (lf 101167352037526) (lf 136904768684216) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 6493974569610265067656) (lf 8560262142083443769480) (lf 117658213859356) (lf 6493974569610265067656)) (node (lf 17044175241230) (lf 66526426882073) (lf 113262583201856) (lf 17044175241230)) (node (lf 61026049810447) (lf 4501501009324950700074) (lf 61026049810447) (lf 61026049810447)) (node (lf 136901614297241) (lf 8657838145) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 10134560903) (lf 576496490458316848) (lf 3285391) (lf 10134560903)) (node (lf 17044108140563) (lf 495439944778072078) (lf 12214255651) (lf 17044108140563)) (node (lf 53330676293649) (lf 1679517) (lf 16643981379) (lf 53330676293649)) (node (lf 12953460881) (lf 1990771) (lf 12953460881) (lf 12953460881))) (node (node (lf 10403045515) (lf 1728707) (lf 128652524994576) (lf 10403045515)) (node (lf 118209782145159) (lf 114912858284177) (lf 128654538260526) (lf 118209782145159)) (node (lf 56628540203047) (lf 1859683) (lf 128657893703776) (lf 56628540203047)) (node (lf 65424767508503) (lf 7986896999) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 43432789794823) (lf 8486430125394151096454) (lf 126454038577176) (lf 43432789794823)) (node (lf 2080595979) (lf 117661905731730) (lf 12482797626) (lf 2080595979)) (node (lf 102816082649227) (lf 127558852821190) (lf 102816082649227) (lf 102816082649227)) (node (lf 35737953558569) (lf 1007723) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 7674638256168252850312) (lf 5302214667) (lf 128653330300956) (lf 7674638256168252850312)) (node (lf 35736342749213) (lf 123709622509769) (lf 126456722931776) (lf 35736342749213)) (node (lf 495421800352890894) (lf 15772434602) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 136351858475160) (lf 3326211) (lf 136351858475160) (lf 136351858475160)))) (node (node (node (lf 11208417415) (lf 106115221553312) (lf 85771570872336) (lf 11208417415)) (node (lf 47832447000599) (lf 14027448519) (lf 14362001443) (lf 47832447000599)) (node (lf 106113677893777) (lf 1761487) (lf 13825253454) (lf 106113677893777)) (node (lf 1466419) (lf 4501537041969656250418) (lf 1466419) (lf 1466419))) (node (node (lf 13624369291) (lf 1679555) (lf 10200793112) (lf 13624369291)) (node (lf 48932092846103) (lf 14027432081) (lf 105565330604086) (lf 48932092846103)) (node (lf 127005875298439) (lf 128658297348290) (lf 16643981413) (lf 127005875298439)) (node (lf 531454995955236886) (lf 7986798647) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 113809185431687) (lf 14027399367) (lf 10469228572) (lf 113809185431687)) (node (lf 85772310036618) (lf 531473140380483654) (lf 123157785346106) (lf 85772310036618)) (node (lf 1450155) (lf 1908841) (lf 1450155) (lf 1450155)) (node (lf 66524279136281) (lf 1056887) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 12013707411) (lf 129206509461643) (lf 12214255646) (lf 12013707411)) (node (lf 53328528793625) (lf 136904298930377) (lf 13825065027) (lf 53328528793625)) (node (lf 96768768655502) (lf 7449960551) (lf 96768768655502) (lf 96768768655502)) (node (lf 549472143847800858) (lf 3260709) (lf 549472143847800858) (lf 549472143847800858))))) (node (node (node (node (lf 1138823) (lf 12550750362) (lf 3350935) (lf 1138823)) (node (lf 12013756563) (lf 1679563) (lf 13825064990) (lf 12013756563)) (node (lf 35736342732825) (lf 8187953226) (lf 15033983072) (lf 35736342732825)) (node (lf 35737416572945) (lf 7449731119) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 110511187370119) (lf 1597507) (lf 105562780467216) (lf 110511187370119)) (node (lf 47832447049751) (lf 936862535504150670) (lf 105564793733166) (lf 47832447049751)) (node (lf 1008894837687255184) (lf 70375254392864) (lf 123159664394326) (lf 1008894837687255184)) (node (lf 133603213598867) (lf 133605831098546) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1171471) (lf 113812943986823) (lf 105563317338136) (lf 1171471)) (node (lf 7969822190145161576584) (lf 1728595) (lf 123157516910646) (lf 7969822190145161576584)) (node (lf 1400875) (lf 1892455) (lf 136355146301546) (lf 1400875)) (node (lf 101167352135846) (lf 16712016089) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 927820697673220230) (lf 15638143177) (lf 105563585773596) (lf 927820697673220230)) (node (lf 17594266632214) (lf 1777753) (lf 136351925076026) (lf 17594266632214)) (node (lf 26941189349391) (lf 136355080093896) (lf 26941189349391) (lf 26941189349391)) (node (lf 94300641405253634983526424) (lf 70376932425838) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 1597579) (lf 35738221977629) (lf 3195235) (lf 1597579)) (node (lf 10201768082) (lf 61028331806795) (lf 15704342558) (lf 10201768082)) (node (lf 53330676293661) (lf 1843405) (lf 15704342595) (lf 53330676293661)) (node (lf 106114751783057) (lf 1900720) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1138699) (lf 811075) (lf 117657408552976) (lf 1138699)) (node (lf 118207768879239) (lf 14027448525) (lf 117659421818926) (lf 118207768879239)) (node (lf 811043) (lf 1843361) (lf 133055269191766) (lf 811043)) (node (lf 1499191) (lf 8121147495) (lf 1499191) (lf 1499191))) (node (node (lf 25840603750411) (lf 127007486173319) (lf 117657945423896) (lf 25840603750411)) (node (lf 2080612379) (lf 5839151123) (lf 133053121708086) (lf 2080612379)) (node (lf 15772016811) (lf 128108608643239) (lf 15772016811) (lf 15772016811)) (node (lf 100617260679318) (lf 8255332459) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674566190327676371080) (lf 1663051) (lf 123155772080156) (lf 7674566190327676371080)) (node (lf 1318945) (lf 53332287332377) (lf 117660629778496) (lf 1318945)) (node (lf 495422350444281894) (lf 4501501008774590709802) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 136902151184537) (lf 3162371) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 11208302727) (lf 576496490458316832) (lf 3187075) (lf 11208302727)) (node (lf 17044108140551) (lf 495439944778039310) (lf 12482723875) (lf 17044108140551)) (node (lf 88521223381137) (lf 15034056860) (lf 16644595832) (lf 88521223381137)) (node (lf 1581233) (lf 549504033443561554) (lf 1581233) (lf 1581233))) (node (node (lf 11476787339) (lf 1859779) (lf 133050571571216) (lf 11476787339)) (node (lf 963853893275631750) (lf 15101206735) (lf 133052584837166) (lf 963853893275631750)) (node (lf 100617059360903) (lf 63229100089443) (lf 133055940280416) (lf 100617059360903)) (node (lf 65424633159703) (lf 7986896983) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 43433863667727) (lf 8486466154191170060422) (lf 128653061865496) (lf 43433863667727)) (node (lf 3959676955) (lf 133055068520594) (lf 13087752250) (lf 3959676955)) (node (lf 129205167055019) (lf 127558852821158) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953558553) (lf 8255266875) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638256168252833928) (lf 129206509478091) (lf 133051376877596) (lf 7674638256168252833928)) (node (lf 53328528793629) (lf 136904298930391) (lf 128655746220096) (lf 53328528793629)) (node (lf 97318524510351) (lf 15772237994) (lf 97318524510351) (lf 97318524510351)) (node (lf 136352328261784) (lf 3350935) (lf 136352328261784) (lf 136352328261784)))) (node (node (node (lf 13355901063) (lf 12953518256) (lf 9663922192) (lf 13355901063)) (node (lf 30238650327059) (lf 114912858267791) (lf 15435874339) (lf 30238650327059)) (node (lf 123708011454621) (lf 15034138830) (lf 126457662455886) (lf 123708011454621)) (node (lf 63225878470707) (lf 16309313747) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624500363) (lf 1679561) (lf 10200834072) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 15101206729) (lf 12214362166) (lf 6789122479188201341064)) (node (lf 100067236438150) (lf 133056343859394) (lf 128658296356966) (lf 100067236438150)) (node (lf 101717107957927) (lf 7986667575) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 113811198713999) (lf 15638012103) (lf 10469269532) (lf 113811198713999)) (node (lf 1286173) (lf 531473140380483606) (lf 12483076154) (lf 1286173)) (node (lf 1400973) (lf 16712016103) (lf 1400973) (lf 1400973)) (node (lf 66524816023605) (lf 1056879) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 14161191059) (lf 927853687049044106) (lf 12482723870) (lf 14161191059)) (node (lf 35736342749201) (lf 136904298930329) (lf 13826023502) (lf 35736342749201)) (node (lf 96218677297294) (lf 7449960527) (lf 96218677297294) (lf 96218677297294)) (node (lf 549471593488007194) (lf 3309861) (lf 549471593488007194) (lf 549471593488007194))))) (node (node (node (node (lf 1204359) (lf 102816283967642) (lf 3178821) (lf 1204359)) (node (lf 14161240211) (lf 1712333) (lf 14362001438) (lf 14161240211)) (node (lf 53328528777241) (lf 8187953178) (lf 1597541) (lf 53328528777241)) (node (lf 12953460911) (lf 13503516619794991923246) (lf 12953460911) (lf 12953460911))) (node (node (lf 110511187435657) (lf 581699) (lf 9664225296) (lf 110511187435657)) (node (lf 100615582834835) (lf 1712209) (lf 11677491246) (lf 100615582834835)) (node (lf 1008911880453062808) (lf 576514084523606048) (lf 14362124374) (lf 1008911880453062808)) (node (lf 102266796662930) (lf 2040051) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 25840603766799) (lf 127008023060679) (lf 10201096216) (lf 25840603766799)) (node (lf 7969822190145161560200) (lf 5839167571) (lf 12214640694) (lf 7969822190145161560200)) (node (lf 58827831894059) (lf 4353927054535982596166) (lf 136355683172466) (lf 58827831894059)) (node (lf 101167352135830) (lf 16712016057) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 927837190347636870) (lf 14564270217) (lf 13087506460) (lf 927837190347636870)) (node (lf 17594266632206) (lf 66526963769431) (lf 12885450816) (lf 17594266632206)) (node (lf 61026184060967) (lf 1925227) (lf 61026184060967) (lf 61026184060967)) (node (lf 106115288719513) (lf 8658034785) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 1597587) (lf 1423171021246464028) (lf 3342701) (lf 1597587)) (node (lf 10470203538) (lf 61028197556239) (lf 16241279006) (lf 10470203538)) (node (lf 53328528744465) (lf 15101173917) (lf 15705071722) (lf 53328528744465)) (node (lf 12953460911) (lf 1704112) (lf 12953460911) (lf 12953460911))) (node (node (lf 2885804043) (lf 1630403) (lf 123154966773776) (lf 2885804043)) (node (lf 118209782161559) (lf 114912858316945) (lf 123156980039726) (lf 118209782161559)) (node (lf 1315106070263562274) (lf 15101206689) (lf 136353804124246) (lf 1315106070263562274)) (node (lf 31339772796967) (lf 8121147479) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 43432789794827) (lf 127008023044231) (lf 123155503644696) (lf 43432789794827)) (node (lf 3959660571) (lf 7718199315) (lf 136351656640566) (lf 3959660571)) (node (lf 12550758539) (lf 128108608413863) (lf 12550758539) (lf 12550758539)) (node (lf 1515577) (lf 1007731) (lf 1515577) (lf 1515577))) (node (node (lf 7674638247921714299016) (lf 5302231115) (lf 10469810204) (lf 7674638247921714299016)) (node (lf 18144022470681) (lf 53332287234073) (lf 123158187999296) (lf 18144022470681)) (node (lf 495422350444281870) (lf 129207851638955) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 105565532897432) (lf 3187075) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 10134610055) (lf 576496490458251296) (lf 3219847) (lf 10134610055)) (node (lf 30238650343447) (lf 495439394686681102) (lf 12885426211) (lf 30238650343447)) (node (lf 106113677893785) (lf 1843415) (lf 117661569302606) (lf 106113677893785)) (node (lf 1450129) (lf 549504033443561522) (lf 1450129) (lf 1450129))) (node (node (lf 13624270987) (lf 11953940565911115726914) (lf 136349106503696) (lf 13624270987)) (node (lf 963870385950048390) (lf 14027448465) (lf 136351119769646) (lf 963870385950048390)) (node (lf 127005875364007) (lf 106993846205060452603936802) (lf 136354475212896) (lf 127005875364007)) (node (lf 531455546046693414) (lf 7986896951) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 96216999387275) (lf 8486466157489704943750) (lf 133051108442136) (lf 96216999387275)) (node (lf 102814874558611) (lf 1761367) (lf 113262180548666) (lf 102814874558611)) (node (lf 129204361715851) (lf 127558852591782) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524816023607) (lf 1007675) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10134659219) (lf 113813212455051) (lf 136349911810076) (lf 10134659219)) (node (lf 18144022437905) (lf 136903762043081) (lf 133053792796736) (lf 18144022437905)) (node (lf 96768768688294) (lf 129207784521898) (lf 96768768688294) (lf 96768768688294)) (node (lf 1531963) (lf 3178789) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13356032135) (lf 12953518240) (lf 95667175669776) (lf 13356032135)) (node (lf 47830836371475) (lf 14027448463) (lf 16643981347) (lf 47830836371475)) (node (lf 106113677861009) (lf 1843297) (lf 128656685744206) (lf 106113677861009)) (node (lf 102816619585683) (lf 16309313715) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 86321394720907) (lf 13691846850) (lf 95667712540696) (lf 86321394720907)) (node (lf 7969714099905612644488) (lf 14027399313) (lf 13087719478) (lf 7969714099905612644488)) (node (lf 126455515504774) (lf 133056612294850) (lf 133056342933606) (lf 126455515504774)) (node (lf 101717107957911) (lf 2039929) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 113811198697611) (lf 14564335817) (lf 95667980976156) (lf 113811198697611)) (node (lf 10805813403) (lf 531473140380385302) (lf 126456320278586) (lf 10805813403)) (node (lf 1450125) (lf 15638257865) (lf 1450125) (lf 1450125)) (node (lf 35737953443865) (lf 1007735) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 10403111059) (lf 1053954476615417994) (lf 12885426206) (lf 10403111059)) (node (lf 53328528793617) (lf 136903761928345) (lf 14362001475) (lf 53328528793617)) (node (lf 1450033) (lf 7449960495) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 3326245) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1597575) (lf 35738222026805) (lf 3342661) (lf 1597575)) (node (lf 14161436819) (lf 1679501) (lf 15033171998) (lf 14161436819)) (node (lf 35736342732817) (lf 8187887642) (lf 15435874371) (lf 35736342732817)) (node (lf 11879702673) (lf 15638077617) (lf 11879702673) (lf 11879702673))) (node (node (lf 109960827576454) (lf 614467) (lf 13087408144) (lf 109960827576454)) (node (lf 118207768879251) (lf 53331750412365) (lf 13087653934) (lf 118207768879251)) (node (lf 1008911880453062800) (lf 1843417) (lf 126458199326806) (lf 1008911880453062800)) (node (lf 133053122240658) (lf 2031858) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 43432789811215) (lf 118210990497927) (lf 13087473688) (lf 43432789811215)) (node (lf 1269787) (lf 7718215763) (lf 126456051843126) (lf 1269787)) (node (lf 12550791339) (lf 4353927054535982596134) (lf 12550791339) (lf 12550791339)) (node (lf 828762948696850582) (lf 136904835801273) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 97317584773257) (lf 15638012041) (lf 113260167282716) (lf 97317584773257)) (node (lf 17594266599438) (lf 53332287348761) (lf 13087801408) (lf 17594266599438)) (node (lf 61026184060943) (lf 61030076604459) (lf 61026184060943) (lf 61026184060943)) (node (lf 136902151184567) (lf 8658034753) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 106662426919046) (lf 1581121) (lf 3211631) (lf 106662426919046)) (node (lf 1237015) (lf 495439944778072134) (lf 16643981342) (lf 1237015)) (node (lf 53330676293657) (lf 1843357) (lf 16241942642) (lf 53330676293657)) (node (lf 11879702673) (lf 15570960560) (lf 11879702673) (lf 11879702673))) (node (node (lf 10403029131) (lf 1663171) (lf 126453501706256) (lf 10403029131)) (node (lf 118209782145171) (lf 14027448521) (lf 126455514972206) (lf 118209782145171)) (node (lf 1368103) (lf 15101206689) (lf 126458870415456) (lf 1368103)) (node (lf 65424767508519) (lf 8121147447) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 25840603750407) (lf 7896134315035445444742) (lf 10201374744) (lf 25840603750407)) (node (lf 2080595987) (lf 133605092909203) (lf 105565599039546) (lf 2080595987)) (node (lf 15772115115) (lf 127008828350631) (lf 15772115115) (lf 15772115115)) (node (lf 31339772813337) (lf 8255332411) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 7674638256168252850316) (lf 7181295691) (lf 126454307012636) (lf 7674638256168252850316)) (node (lf 18144022470673) (lf 66526963769369) (lf 12885729344) (lf 18144022470673)) (node (lf 495422350444249102) (lf 15772434634) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 136352328261814) (lf 3293443) (lf 136352328261814) (lf 136352328261814)))) (node (node (node (lf 11208351879) (lf 576496490189815840) (lf 83572547584016) (lf 11208351879)) (node (lf 47830836387863) (lf 14027448523) (lf 13825064995) (lf 47830836387863)) (node (lf 123705863938201) (lf 1843407) (lf 123159127523406) (lf 123705863938201)) (node (lf 12953460881) (lf 549504033443430450) (lf 12953460881) (lf 12953460881))) (node (node (lf 11476885643) (lf 1646787) (lf 85772107743256) (lf 11476885643)) (node (lf 1253401) (lf 15101206733) (lf 102266795671606) (lf 1253401)) (node (lf 127005338427527) (lf 133606435250403) (lf 15435874405) (lf 127005338427527)) (node (lf 531455546046693398) (lf 7986798679) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 96216999387271) (lf 1646665) (lf 136349643374616) (lf 96216999387271)) (node (lf 102814874558603) (lf 65426915254295) (lf 117660227125306) (lf 102814874558603)) (node (lf 129205167022219) (lf 127008761233574) (lf 129205167022219) (lf 129205167022219)) (node (lf 31339772715033) (lf 1056891) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 10403094675) (lf 129206375243915) (lf 11677319198) (lf 10403094675)) (node (lf 35736342749209) (lf 136903762043033) (lf 136352327729216) (lf 35736342749209)) (node (lf 96768768688270) (lf 200118431940684) (lf 96768768688270) (lf 96768768688270)) (node (lf 549472143847866394) (lf 3195173) (lf 549472143847866394) (lf 549472143847866394)))) (node (node (node (lf 7305658333200028598407) (lf 12953452704) (lf 100065222246416) (lf 7305658333200028598407)) (node (lf 30238650327047) (lf 13893197967) (lf 100067235512366) (lf 30238650327047)) (node (lf 123708011454617) (lf 70375254458448) (lf 133054732320846) (lf 123708011454617)) (node (lf 133603213631667) (lf 16309182643) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10537279629) (lf 1630279) (lf 100065759117336) (lf 10537279629)) (node (lf 7969822190145161576596) (lf 15101206673) (lf 113261912113206) (lf 7969822190145161576596)) (node (lf 126456052375686) (lf 827491) (lf 136354877866086) (lf 126456052375686)) (node (lf 101717107859607) (lf 576527280676601912) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 113811198697607) (lf 15638077641) (lf 100066027552796) (lf 113811198697607)) (node (lf 10537361549) (lf 14430036119) (lf 128655343566906) (lf 10537361549)) (node (lf 11812552844) (lf 136904835915977) (lf 11812552844) (lf 11812552844)) (node (lf 66524816023593) (lf 1007727) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 12013723795) (lf 1679437) (lf 548894) (lf 12013723795)) (node (lf 53330676293663) (lf 1117015867454570696) (lf 14362894422) (lf 53330676293663)) (node (lf 35737416622121) (lf 7449927759) (lf 35737416622121) (lf 35737416622121)) (node (lf 12550815914) (lf 3211577) (lf 12550815914) (lf 12550815914))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd122a3c25d0479 0x1140b645498756 0x15360c082168a97 0x3fc2a7c0d301c5) (w 0xf8a2a8c48f09c6 0x7540da455387aa 0x155e119836e8aab 0x7340e24559845e)) (q (w 0xab4158823c8ab7 0x157e0a9817a8abb 0x158605481330391 0x153a2b1c2a50649) (w 0xeb429345658146 0xedc29645678756 0x3922b3c5670a7e 0x15ae07f856981a6))) (q (q (w 0x15b625a83ad0955 0x15be1d683bb0999 0x15bc29683af0981 0xeac1d784c68ae3) (w 0x13341dc853e8ae7 0x5140b645758ae6 0x3fc07d842c8aef 0x15ee0d1800e8af3)) (q (w 0x15f600e82450279 0x39a2bfc03506e5 0xd4a2c0c0f9012a 0xbdc1e44583826a) (w 0x161e27f800e8b0b 0x45424383e908f9 0xfa426c4117822e 0x139c0074589899e)))) (q (q (q (w 0x1636281800e8b17 0x8f22c7c4d3001d 0x4d40ba45918616 0x16560cc81f68b27) (w 0x165e29083af097d 0x166627583bb0971 0x87a2cdc4bd001d 0x754296459d830a)) (q (w 0x72a2cfc4eb0982 0xb9426645a1826a 0x14d22d1c4c30982 0x169626184ed03aa) (w 0x4b41ff841507ed 0x148c1d6853487ef 0x12141d6848e87ff 0x11e41d7848e8b4f))) (q (q (w 0x4b41f983fc8b53 0xff6018817a87e7 0x7fc04181bb001e 0x7fa2d5c1470406) (w 0x7fa2d6c21b02b2 0xdca2d7c201006e 0xea427a45b182a6 0xebc27b45b389ee)) (q (w 0xecc27a45b58972 0xcdc1b845b789d6 0x16ee1ad85268b73 0x16f624383e5091d) (w 0x16fe27683e509ed 0x16fc1f483e70a69 0x130c1f284cc8b7f 0x170e1ad84ae8b83))))) (q (q (q (q (w 0x8722e2c193043d 0x137a2e3c1e5023e 0xd522e4c3d107aa 0x4d40bd45cb826a) (w 0x12241bf84828b9b 0x120c1bd848a8b9f 0x1374104846e8ba3 0x11cc10484e08ba7)) (q (w 0x128c1c184e88bab 0x8b411983568baf 0x78e1fb81e28bb3 0xfde0a883fd0405) (w 0x149a1fec4a7001d 0x3a2edc51506fe 0xccc29845dd89f6 0x1786065846a8bbf))) (q (q (w 0xe341c5825f06c5 0xedc1d8852a8bc7 0x1224064846e8bcb 0x2940ce81c48bcf) (w 0xe41b9833c8bd3 0xb9425a45eb8016 0xdf429845ed8956 0xba41e045ef895a)) (q (w 0x17ce0cd81f68be3 0xe522fac2ef0781 0x6640ff45f78336 0x6641ca45f98286) (w 0x104e20983ea8bf7 0x9a2fec359077d 0xfac00045ff84ca 0x7642fa43eb87da)))) (q (q (q (w 0x17d60be821687db 0x18060e981d508ad 0x180e27181450969 0xdd2302c2af0479) (w 0xb02303c0370072 0x18261c5838d04be 0x6d2305c1d5042d 0x2540db460d8336)) (q (w 0xe22308c1d90c1f 0x6640da461386ba 0x185e0ec84f68c2b 0x8f21b1c3630711) (w 0x66c1cb42f985f2 0x186e0e681b68c33 0x101230ec447001d 0x101611a80010826))) (q (q (w 0x8f2209c1f10439 0x67c0e5461f8576 0x188e10482148c43 0x107a312c2e70641) (w 0x1b2313c49f008a 0x38a143c285050e 0xebc1f64629818e 0x18ae04b80e287db)) (q (w 0xf8a316c19f0745 0xb24182462f8752 0x1012319c3d50c63 0xd5231ac26d04e2) (w 0xe3a31bc25f04b2 0x34c183463986b6 0xb2c16284048c77 0xb2e15b861e858b)))))) (q (q (q (q (q (w 0xf4413780cb060d 0x187e02380e4880b 0x10da31ec0c901c5 0x39231fc41701de) (w 0xe0c1f1464181fe 0x19161d583e28c87 0xa42323c0cb01c5 0x39a324c0470552)) (q (w 0x28c071464b808e 0x193e17783208c9b 0x12bc328c37f07c5 0x8d620382348ca7) (w 0xc92203c2a50645 0x94c151465581fa 0x6409e42538632 0xb7232bc1c3038a))) (q (q (w 0x34c18242dd812e 0x196e12082d88cb3 0x3ac07f821f0945 0x20604081c48cbb) (w 0xc1232fc24b06ad 0x9ac1b94661818e 0x199604a80e28cc7 0xc822a4c2410a91)) (q (w 0xa141b1466781f2 0x129c11e83a50cd3 0x19b617183208cd7 0x3f425181970839) (w 0x28c0db466f81fe 0x18ee1ea863a8ce3 0xd12339c4070719 0x33418346758482)))) (q (q (q (w 0xec13d467787aa 0x178a33cc37106de 0xd641c5467b8cde 0x129c141823c8cfb) (w 0x19ae335833706de 0x12d233fc35b0711 0x74c10b4681874a 0x71400c81c28d07)) (q (w 0xcee119833a8d0b 0xb42343c0790119 0x8b412a42d18462 0x93e116824e84ab) (w 0x9ea169c23105a5 0x8b4128427b845e 0x9f6117827c84a3 0xcd21bbc34106ed))) (q (q (w 0xf941f6412b8256 0xfb61138634866b 0xb1231ac3e90641 0xfbc00042c58452) (w 0x61f8800087df 0x4b21f8c3f50259 0xfec09643f587f2 0xe162078384825b)) (q (w 0xfd21fcc4150815 0x10241f743f58822 0x6201800087df 0x4ae19f822b0255) (w 0x3a19cc2330671 0x88c007433f8466 0xfee240800e8447 0x3a201c509001d))))) (q (q (q (q (w 0x143400744098a1e 0x103e213800e8817 0x17aa208c3af0aa9 0x3f430f4415806e) (w 0x1556141827a884f 0xf8a2f5c37907c5 0x9bc181468987a2 0x1a3604282008d17)) (q (w 0x1932347c0d303ed 0x129c11e46918196 0x1a041de83628d27 0x1a22340c693056e) (w 0xdec1f1469386f6 0x15b62b683e28d2b 0xa3a34bc3ad07c5 0x7841094699847e))) (q (q (w 0x1a7605082c48d37 0x72234fc6950961 0x17d41c646a18272 0x1a961d783e28d47) (w 0x18aa353c1f30389 0x6642ad46a981ee 0x1aae05180e68ab7 0x1642356c3d307c5)) (q (w 0x3bc30f46af894e 0xb3616683ec8d63 0xc121f6c3150955 0xde433a46b3819a) (w 0x1ad61e683e28ceb 0x18ba35bc199072d 0x5c007462f879a 0x1aee06580e48d73)))) (q (q (q (w 0xf8a32dc2c90cb5 0xf3c1f146bd8796 0x1b0616483928d7f 0xf8a361c09701cd) (w 0x1b1e25786c58762 0x38a364c0c70c99 0xf3418146cb811e 0x1b3e141836e8d9b)) (q (w 0xdc2368c10b0c69 0x19bc23b46d3829e 0xc7c19082a5071a 0x19be188823c863f) (w 0x11dc25380cb08ba 0x19ac258826f060e 0x1b56367867888bb 0x12bc25886d7866e))) (q (q (w 0x12a4253837f06f6 0xfce1f9840c8db3 0xdcc206c1590719 0xd4236dc283050a) (w 0x1b7e12286dd86ba 0x87a370c391074d 0x9141a846e3832e 0x1b8422e84b28dcb)) (q (w 0x96c12c838888bb 0xa2436c83e28dcf 0xe2a36cc6e10966 0xd5a374c38d04be) (w 0xb82375c24d0272 0x117437386df0736 0xebc257849f015a 0x17b417186d90756))))))) (q (q (q (q (q (q (w 0xbbc21e86e10966 0xdba18fc31f096a 0x96c1a9445d866e 0xa2418d46d986ae) (w 0x98c1c446ed863a 0xcdc33c46ef84ba 0x80a378c23b094e 0x1bd60ab86f381ae)) (q (w 0x12c41e6866b0965 0x802335c31f07a2 0xb841ce808f0c52 0x1b9c377867b0cf2) (w 0x11dc378823b094e 0xa2437683cd0966 0x12841e884b10cd6 0x19e2250c31f07aa))) (q (q (w 0x19ac11d84a10736 0xf341e884b30962 0xc7e14484a7063e 0x39a1cdc14f0405) (w 0xd7419d44a1811e 0x1a7c314c3890cf2 0x12d41d484a70576 0xf3414486af0476)) (q (w 0x19ae259831f095a 0x12ba33dc19f0385 0x15b234fc37f0c26 0x1abc15d869f062a) (w 0x12ba2b6c31f095a 0x1b5c1ac83310a92 0xf4425883890cf2 0x129c15d869f0ada)))) (q (q (q (w 0x1abc11d84b50512 0x12b418a84ab0cd6 0x1d4046431f863e 0x80203ac0c3018a) (w 0x6c06c80bd0d0e 0x9a412a8003000a 0xec432840c5804a 0x79c10d4255895e)) (q (w 0xd4400e813a84d3 0x31c072401d86a6 0xe240ca82c08a93 0xbd411e42c18716) (w 0x15b61af86e485eb 0x151a328c2fd0479 0x20c0d34547850a 0x72a335c1ff0406))) (q (q (w 0x5643314679833a 0xb241ad838b0d9a 0x4ae09583928cc7 0x107425181110645) (w 0xa1416082bd0326 0xd6c1c58389054a 0xb0618f84ad0512 0x952357c4a70da9)) (q (w 0x95625983cd0582 0x194c2598663063d 0xfb425983cd0766 0xf3434a425584aa) (w 0xb0612a84b10966 0x12cc16083b10b85 0xa9434c42c1863e 0x129c19e838906a2))))) (q (q (q (q (w 0x954258826f06f6 0x12cc1e686c70582 0x95612a84b106f6 0x196a160c2c70599) (w 0x43c31a42c78762 0xfb605486a0859b 0x1a22e1c19f0401 0xe9412a4653807e)) (q (w 0xb2416c4255863e 0x9ce139823c863f 0xdba32dc3330689 0xd6c09e46638676) (w 0xe141fc812a8d2b 0x6541c6412b8686 0xf240f4801c8687 0xfe606980e8870b))) (q (q (w 0x12ba17fc6ef05fd 0x9ac33145eb8bd6 0x181615586048cc7 0xe1234cc6ef0479) (w 0x10f42f5838586b6 0x64432e443d85ce 0x3fc25180fd083a 0xc0c0958662883b)) (q (w 0x12cc1e6825507c6 0x12cc16483b306ca 0x6641cc412b8956 0xb8c21e85ec8607) (w 0x4ac258833d0642 0x129c25983b3079a 0x95425483190956 0xc841d285ec8257)))) (q (q (q (w 0x4ac12a84a90632 0x12b423b841d095a 0x107609c865e8257 0x10f609c824b06a9) (w 0xf8a16dc2c905b5 0x15ec10045eb8ace 0x17b604b82da8af7 0xc5c254465d8766)) (q (w 0xe32095c12b04aa 0xa1411e42558326 0x1a86253825f0cc7 0x1a8635081930715) (w 0x952319c0cd0c65 0x196c25842558d42 0xcec12084b30d5e 0xd6c1b084af0d02))) (q (q (w 0x12a41ed83d906b2 0x12b418a84ab062e 0x4ac12a84a307d2 0x12bc1658388895f) (w 0x95425183e9095a 0x128a256c12b094e 0x12b425a83e704aa 0xf44264412b8256)) (q (w 0x12b60a1816c84ab 0xc92257c1e10999 0x63c20f44b185ce 0x196e02980e4896b) (w 0x4b2186c30d0479 0xec435f417f82fe 0x18d607f86348d03 0x12d2350c18902ed)))))) (q (q (q (q (q (w 0xe0c065849f084e 0x117c18c84bf08f2 0x164418884c305fe 0xf0c25e86990dde) (w 0x39217fc389071a 0x15c0bc44b58086 0x11e406984268d5f 0x107c26185b1096e)) (q (w 0xbfc15c8281056e 0x1bbc11e8383093e 0x63c0bb42b7897a 0x127e0a98202884f) (w 0x1bbc25e82ab0479 0xade15b84bf05fe 0xa941ed82e30ca9 0xad420f82b30986))) (q (q (w 0x13241bd84bf05fe 0x5ea159c479056e 0xe3a15bc17902b2 0x5e217fc35b0312) (w 0x6241c64655831e 0x68e0d182008d8f 0x7fa36ac3e907c5 0xb6a372c2030106)) (q (w 0x9bc18342db8766 0xda60a283688ddb 0xdaa378c12f02dd 0x6242f146f7828a) (w 0x1bee03f800e8df3 0x7220d2c1a50745 0x4ec1ab46fd826a 0x1c0608386228dff)))) (q (q (q (w 0x1c0e0c082b50859 0x85a124c24906ad 0x64c10d47058b3e 0x1c2609781708e0f) (w 0xd4a385c12f02d5 0xd3409e435386b6 0x1c3e1b083888e1b 0x1c4602480530835)) (q (w 0x1c4424180450851 0x1c4e02980e68e23 0x3f42114715812a 0x119a38bc4ed08fa) (w 0x135438cc4830192 0x13a4029847c8e37 0x10cc0c584f48e3b 0xc437283fa8e3f))) (q (q (w 0x80c0bb8175002e 0xc435c4721828e 0x1b9435cc17702ea 0x1c960a387238406) (w 0x1ae21cbc2c9072d 0x6ec0f746b98312 0x1ca615483228e4f 0x93a00fc24b003d)) (q (w 0xcdc1ab424f8db2 0x13c412084ea8e57 0x1cbe0a583708e5b 0x10da398c1470405) (w 0x72a399c47505de 0x9b416247358266 0x54c1b842c584e2 0x1ce60a983748e6f))))) (q (q (q (q (w 0x1bec00a801902f1 0x1cf60e481c30e77 0x2f239fc19f03fd 0xfa410b4741804a) (w 0x1d1614283128e87 0xc8a3a3c35b0715 0x64c23e811107d2 0x106c15d8487054a)) (q (w 0x5d23a4c6e9057a 0x1d24331474b8696 0xf5435947498902 0x1164368847c8d67) (w 0x1d3e15e823c8e9b 0x5643a8c7490719 0x11323a9c33706e2 0x14d2174c2e505d2))) (q (q (w 0xba6174845705ce 0x1d5629182ef0895 0x1d5e1cf80870351 0xba617487550a59) (w 0x1d5622a82e70a65 0x5d23acc1850435 0x79c3ac40338066 0x70c03f81a88eb7)) (q (w 0x4d42f1475d8392 0xce01981788ebf 0x1d8624487530919 0x19923b1c3ab0752) (w 0x444243466581da 0xf8a2bcc5790836 0xdf41f147658ae2 0x15de1be85768ecf)))) (q (q (q (w 0xb4a19ec2330679 0x15e438b4769810a 0x1a7e1c1869e8e2f 0x1cd2157c2af0e1d) (w 0xecc18f47358162 0xda61e98368863f 0x18a216ec2e705b9 0xf9434d4629846e)) (q (w 0x1dae1f283248d37 0x9ea3b6c3e70d45 0xee1b783710076 0x18a21b4c37d06d1) (w 0x43c34d46298476 0x1dbe1d986bc8d37 0x86a13ec03904f9 0xa0413d477183e2))) (q (q (w 0x1dd61ac83468ee7 0x1dde0d480050279 0xe8a3bcc0150391 0x5642dc477b810a) (w 0x1dfe16483088efb 0x148a127c24f06ad 0x1f406c478185b6 0x1e160a581748f07)) (q (w 0x80a3c3c0dd0245 0x1f410047898062 0x1e3605681c48f17 0x1d423a2c7450719) (w 0x1406c478f8326 0xfd61fa84008f23 0x1b94101803901b1 0x10060a3866a8073)))))))) (q (q (q (q (q (q (q (w 0x23c9c1530e45 0xcec1b847958126 0x1e6602b817a8f2f 0x67c33d80190389) (w 0x19ee17483208033 0x53c3cdc73f074d 0x17ee2fd81fe8f3b 0x48a3cfc2e10635)) (q (w 0x5c3bc47a18322 0x97c12e83c88ef3 0x90e12182a284bb 0x7123d1c13302f5) (w 0x2bc0e247a580fa 0x1ea609a81c28f4f 0xc823d5c2410905 0xd6c00e47ad85ca))) (q (q (w 0x1ec602385688f5f 0x14ea3d9c1470dc9 0x19d23dac38106fa 0xda233ac3b10666) (w 0x9bc28b43698666 0x1ee61e981f88f6f 0x18ea2f9c3cf0be5 0x4c430647bb84de)) (q (w 0x50c0ba47bd8772 0xf141c547bf825e 0x137a3e0c1930e0e 0x14f23e1c3cf0796) (w 0x25422547c58772 0x51426447c78146 0xf941f147c9896e 0x11041f2864e8f97)))) (q (q (q (w 0x34c22c47cd89b2 0x32c23047cf819a 0x10fc04b84c08fa3 0x3e421647c78f8e) (w 0x11435d47d381ea 0x1334098853e8fab 0xdf40a2854a8faf 0x5aa3ecc48d0a97)) (q (w 0x53c39f47db8286 0x1f7e02985168fbb 0x1f861c1805302dd 0x39a3f1c38107c5) (w 0xb2430c47e5808a 0x1f9e30283888c33 0x1fa61da83bb0a55 0x1fae1c1837d0a39))) (q (q (w 0x5d20c5c18b043d 0xa4a3f6c1ff0376 0xc1a149c24106fe 0x11407247ef87aa) (w 0x15a23f9c0d30fe3 0x11424247f58086 0x1fe61c8875c8fef 0x161a32fc1370cbd)) (q (w 0x9ac31d47fb81aa 0x1ffe06a82008ffb 0x1212400c05d02ed 0x17c15b480381a6) (w 0x201e15f838c900b 0x87a168c2d10745 0x112c404c185022a 0x202e07980f908d2))))) (q (q (q (q (w 0x1d3a0d8c1b10425 0x203631c874f8572 0x19ba407c7c70a9d 0x204e27f88118dd2) (w 0x20560bc82a106ad 0x204a40bc3a50b3d 0xf9c30548138312 0x206e1f383e29033)) (q (w 0x14b200bc017027d 0x205c10983e7074a 0x204c234820909d6 0x1c209fc4eb09ae) (w 0xde42934813804a 0x66c09f852a902f 0x1a3a09fc4c109ae 0x7ea347c48507aa))) (q (q (w 0x26c04f83eb005a 0x34c1ea80e301ca 0x13f40e883f1005b 0x13ac26084990a4a) (w 0x44c15e88128137 0x10c1f881830856 0x149427e80e5005a 0x85c0be80d30932)) (q (w 0xc3c29183e90136 0x82410384690cde 0x13ac26084ff0d1e 0x135c09f880f090a) (w 0xc3c234402d890a 0x3fc29180f10137 0xb601684eb090a 0xb40c2880b0ce5)))) (q (q (q (w 0x1214296852307ca 0x27c195821e813f 0xb43e0802d030a 0x27e1d2852a805b) (w 0xee43f1413f879e 0x746306852a8307 0xf541c083b90da9 0x183626084eb0a46)) (q (w 0xe041dc86d50a45 0x12ac30684d68ce7 0xa5c1c6460d805a 0x1a3e19b877d06de) (w 0xdf41c185290a2a 0xf8c405c02d0956 0x135c0e8852307d2 0x59410841d18982))) (q (q (w 0xb425581d107c6 0x596293852307d2 0x5920e8c0ff0909 0x167c306857107aa) (w 0x19fa0b2c4d709d6 0xe0c28a880f8c0a 0xf8c409c52709fe 0x130440ec3a50fd2)) (q (w 0x148c1f4802d0956 0x135c3068165027e 0xfa43f1413f89d6 0x19bc1ae87e682cb) (w 0x13fc1c185150c1b 0x59429383e30fc7 0x148c1f4802d0956 0x135c09f820908d2)))))) (q (q (q (q (q (w 0x135c1ea857109d6 0xfa4339881c827f 0x13ac09f83d50a46 0xb425584c109ae) (w 0x19ce31b8612827f 0x12e027804b07dd 0xee429187cb0a59 0x130409f87c10702)) (q (w 0xe9a027c02d0956 0x15c41f283e31016 0x13c29385230a5a 0x135c1ea813f0f82) (w 0x604403842a809f 0x167c1f3821102fa 0x12ac027852d09d6 0x1f1c242413f805a))) (q (q (w 0x4fc104809a87df 0x26e02784d709d6 0x13fc0c982cb0719 0xe52027c09b009e) (w 0x51429483710662 0x121406981fb0286 0x14ac3f484c10336 0x12ac26084d7074a)) (q (w 0x135c1ea804f005a 0x13e13787ee805b 0xdca04dc14b06e5 0x1d3c1c6413f82b2) (w 0x1f9e047854e872b 0x1bf40e180330e75 0xa740bc473b826a 0xa7609a8189071a)))) (q (q (q (w 0xe34405c6e90cc5 0x207e27f8189103b 0x14aa39ec0330e79 0xfa42f548218752) (w 0x208e1ea86d48bd7 0x14aa412c66f0625 0x207c25546818d02 0x135c1ea87ca903f)) (q (w 0x207c29383810a46 0x184a3e5c5670a5a 0x1df440e4827857a 0x14523bec3a709fe) (w 0x1f2a414c3e30706 0x4bc3ed477d8efa 0xdde1f983768f97 0x135c1e985eb0a45))) (q (q (w 0x5b21f9c52906fa 0x20440ca842b0fee 0x13fc10a820908d2 0x5141be852307d2) (w 0xaf41c745eb89ae 0x198c1c642bd86ba 0x10ac15e84ff0fef 0x14a42f5817d0302)) (q (w 0x207c275877d07e6 0x135c1d2868087e7 0x149c1c0852707d2 0xfa420383888bd7) (w 0xfcc29185eb06b6 0x19ba1f9c4eb103e 0xbf41e445eb904e 0xfca340c1e906be))))) (q (q (q (q (w 0x746275852303a2 0x204a1f9c0530ad1 0x196c255477d8702 0x13fc16586c69027) (w 0x121428a881303a2 0x74426b83171006 0x11a407884849007 0x744275830f1027)) (q (w 0xdec28f41d19006 0xecc2a248038a82 0x604305481f875a 0x20b602286aa9057) (w 0x1cf600381330e79 0x80a0a8c1510de5 0x193424746f382b2 0x1a44266482f899a))) (q (q (w 0x1dba418c475091e 0x1ebc3da476f86fa 0x4ac1be84c89067 0x38a41ac147029e) (w 0x83216bc32105ae 0xfb4204420d87ea 0xfb61db83b30a7a 0x4ac0a781390f69)) (q (w 0x2a42b081c90406 0xeec1d984ca87eb 0x1b2e36580c0906f 0x173e2e887530b9d) (w 0x19c23ccc1530f31 0x1ca420f48398776 0x20f602986aa9077 0x11aa41fc05f02f5)))) (q (q (q (w 0x11420c48418d22 0x10d2421c6910d56 0x131a422c32105ca 0x1bcc10d484786b6) (w 0xe0c1c0851a9093 0x213617282da9097 0x213e05181d5036d 0x131a428c0dd0401)) (q (w 0x109a429c3bb076e 0x4ec2ec4855828e 0xb5418d4857800e 0x1804257843e90b3) (w 0x180430b8442895f 0x1f1c04c84388c03 0xd6c1e4461785aa 0x53c1d2854090b7))) (q (q (w 0x69a42ec3cd07a2 0x5b242fc083074a 0x122a430c143106a 0x21741f148638d12) (w 0x53c1d2833d1066 0x219609582031067 0x219e25c882d0845 0x20da42fc85f10c9)) (q (w 0x217e42f8837874a 0xc82432c3a50919 0x20b4216486981d6 0x130c075811310d7) (w 0x7fa420c4c31082 0x1502419c12b1066 0xf8c436c3cd07a2 0xdbc117827290df))))))) (q (q (q (q (q (q (w 0x217c41b883284e7 0x20de3da83e29067 0xcec139885f90da 0x21c609582af06b6) (w 0x35c439c14d0405 0x1bca43bc3ed10eb 0x21c6438838b01ba 0x21c22b1c563071d)) (q (w 0x17a443b4871833e 0x21c40cf887783d2 0xdca419c8511066 0xd0a01cc14f0072) (w 0x21e60938871856a 0x36410048339066 0xfa4433487b8b5e 0x21f443584c290fb))) (q (q (w 0x45e08b811301d6 0x21ae1e483610cdd 0xbf643582fd0cdd 0x21f60f483e909ce) (w 0x7a443e850305f9 0x4ac4198879022e 0xbf62568202822f 0x1df4022818101ba)) (q (w 0x149c340866e9067 0x44c419842a90f3 0xf3404f48338256 0xe943f4409f8632) (w 0x1df404f887d87c6 0x148c1f483190982 0x19c365409f8632 0xab4020840d02be)))) (q (q (q (w 0x13fc0758687047a 0x7a424284690196 0x149c33686810632 0x1df429586b50bca) (w 0xc640cf80eb07d2 0x4ac4198127013e 0x45c29184eb090a 0x217443e40418632)) (q (w 0x4ac3be84c103fe 0x16bc2c340678632 0x19c0f485e90d0a 0x148c27583e90082) (w 0x14fa020c319022e 0xa5c3b64067909e 0x10d421881d508ba 0x45e309866e813f))) (q (q (w 0xdf403387e5013d 0x10ca033c0a30702 0x19c3f28435109a 0x80a033c0a307c6) (w 0xf8c06e809f906a 0x16fc09580eb00ce 0x10d2033c56f0332 0x1b2e42782ad905a)) (q (w 0x6041ce886106e1 0x107c31384cb0992 0x19c1e683d10d96 0x15bc0cc812b01d6) (w 0x19e09580eb10ce 0x20ce247882b0835 0x44c033847d08f2 0x4ac02085bf01d6))))) (q (q (q (q (w 0x213c348847480cf 0xc822b7c56f0332 0xc642b788358b46 0x1a4425c456f8b7e) (w 0x123a2b7c56f08c6 0x3ac033856f0f5a 0xe9a033c0410b7e 0x1ad42a2456f833e)) (q (w 0xc7e11f831e909b 0x19e020856f00cd 0x20c2430c2b50ed9 0x75443048318f5a) (w 0x3ac428883090c3 0x20c603380410b7e 0x219e1be80390a85 0x150a43ec2d707c5))) (q (q (w 0x213443e83d10fba 0x11d406582d710ce 0x213609580eb091e 0xeb4323868908e1) (w 0x7140e683c090cf 0xb941d68867011e 0x1eb442648678072 0x19c418885101d6)) (q (w 0x14c2033c0410b7e 0x3ac420483187a2 0x21362b788509083 0x14c243fc0390bdd) (w 0x21fc1f183d10072 0x121c1ff8841109a 0x16fc095831900ce 0x20ac21540678082)))) (q (q (q (w 0x130443884eb01d6 0x1042df80670a5a 0x149a420c3190256 0x22061c087e38fc6) (w 0x18bc295819f10a1 0x19c29681271102 0xc6409580410b7e 0x147a020c8711082)) (q (w 0xc6a033c51d0796 0xf4428e48418082 0x220e34484f29103 0x221610181591039) (w 0x221e290882b0851 0x75420f4889897e 0x1af4246488b886a 0x223e1d986b4911b))) (q (q (w 0x224627480490845 0x122a2b7c56f0401 0x1dc04648938d26 0x225602986ba80ef) (w 0x10a244bc6bb08c5 0x36244cc4e90a9a 0x944170489b8062 0x12fc44384e8913b)) (q (w 0x1fac06e839a910f 0x22861d2851e913f 0x22961f188a3876a 0x2294450c3cd1141) (w 0x227e09584bf113e 0xed4452c3a50865 0x22961e688a4914f 0x1ca445388a987c6)))))) (q (q (q (q (q (w 0x229e41d812b0706 0x227a455c7290845 0x1040758127114e 0xa942fe8388913f) (w 0x10d40ea83af0646 0x221c455883b0e52 0x20ee07585fd8256 0x20ea443c82b0a59)) (q (w 0xdca41dc041113e 0x9ac13784f3029e 0x108c15480490522 0x20ec1ed83e909d2) (w 0x14ca41dc12b0082 0xf8c1da889f874a 0x140c06e8884914f 0x1d1a41dc83b024e))) (q (q (w 0xe0428d88ab832a 0xe3415c8312915b 0x44c458c195115f 0x146c36b83a69167) (w 0x22d627d87eb0702 0x75410b817d115d 0x22cc41d48af88ea 0xb84116886a9077)) (q (w 0x2b4093819f05a6 0x10418d878d05ee 0x10641d81e90bd2 0x4f41a682d305c1) (w 0x1a1c060802110d7 0x2b42c2819f0392 0x44c420878d05ee 0x20ec0f485e90082)))) (q (q (q (w 0x18840a187088083 0x20ea384c0ad0e7e 0x1060938041109a 0x10241dc62f0a65) (w 0x1aac15940419166 0x20b641684209083 0x213606983d510f9 0x114051854f0841)) (q (w 0x1aac25b48b38c4e 0x22cc45cc569116f 0x154c21048bb8256 0x4ac31380450776) (w 0x22ec0e848b99172 0x12243a4867e9177 0xad433f48bd8702 0xe22460c4dd117f))) (q (q (w 0x22fc26348c3856a 0x23061c088c10aca 0x12dc462c69108c1 0x4ac1f488c1109a) (w 0x130c2b284d89183 0x11ea460c1d11182 0x20f625b84d5107a 0x28c389863d08cd)) (q (w 0x23260be8750918f 0x231c22c8209042a 0x32606480e4918f 0x20b625b882d08f5) (w 0x107a419c5651065 0x16fc41984790fe6 0x232e368845e9067 0x392462c5651189))))) (q (q (q (q (w 0x168c46548cd82ce 0x23160e888c50986 0x155e14b85570c09 0x137c465c35b0712) (w 0x233e1c0837d09ba 0xf34468c3a509c1 0x235646783e311a7 0x74446a83b311a1)) (q (w 0x2356020812b0636 0x5bc105814103c5 0x10c20a0c215042e 0xe5a0f1c42f1196) (w 0x78a105c3e107be 0xe041be88cb8fe6 0x213246bc12b01d6 0xecc35f48d981d6))) (q (q (w 0x74446b88d891b7 0x174a46bc8d50082 0x233410a48bf917e 0x4ac1c080d3117e) (w 0x235c089884d117f 0x235402081d101d6 0xecc43248cd8636 0x23341ea88bd07c6)) (q (w 0x10409581d111aa 0xe04407852e919b 0x236c44f48d58a06 0x5f4381838c913f) (w 0x4ac46a889e8e07 0x10446684d903a2 0x145c1c1889e91ab 0x13640e8812b11aa)))) (q (q (q (w 0x21a244fc041119a 0x1040e884e305ca 0x59c2b44869913e 0x235634783a6919b) (w 0xe043f98431085e 0x21a4075812b06fa 0x1eb423a48d7913e 0x44c46682150412)) (q (w 0x227c43480eb11ae 0x2336020812b03a2 0x213246bc5c907c5 0x7440758869119a) (w 0x1fcc21648698082 0x136409580eb119b 0x44c311846a91b3 0x10426c80eb11b2))) (q (q (w 0xc6c434812b0e06 0x122c3a983a68c47 0x1c0e1c0837d0912 0x11ec2d383d507c6) (w 0x188c44f80410256 0x3ac43888cc8c47 0xfa402085890256 0xfa424386230636)) (q (w 0x1fcc21145898c46 0x133c095887101d6 0x11f418d85890082 0xfa439445898b12) (w 0x21a637881c88c47 0x3ac26a87290841 0x15aa44fc3e90632 0x4ac466c3190e22))))))))) (q (q (q (q (q (q (q (q (w 0xfa418c888891b3 0x4bc0e681c89113 0x227a46dc16f042e 0x1624020812b119a) (w 0x13641f98516913f 0x4ac075889f11bb 0x227e2c483190082 0x237e26a889508c1)) (q (w 0x22b618c83831159 0x82410a816303f1 0x14c38c846707aa 0x9420b1c3e90632) (w 0x58c2b4434d869a 0x117c1d7847482c7 0x3ac0b188de8e33 0x162418c80410256))) (q (q (w 0x3ac46e889f0226 0x162418c80410256 0xf8c1da88648227 0xd3244fc38307d2) (w 0x6a417080050afa 0x16143c683a50eae 0x11e405681e90392 0x120c1ea82f7113e)) (q (w 0xd3623d812b0632 0x6041c183e911b5 0x123c3058479015a 0x106c3888181069a) (w 0x120c24383e901d6 0x104089812b0632 0x6543a8434d8b12 0x7342ca878c8afb)))) (q (q (q (w 0x15f41a645958426 0x1c742b441138226 0xc6408984cf08fa 0x3ac020812b0b12) (w 0x44e07f864c8083 0x10c408980c70735 0xdf431380450856 0xd3632081138256)) (q (w 0x1df42bec0ff0d55 0xd34063809f0256 0x16bc19f409f8226 0x67c00c82d10227) (w 0x4ac0228640869b 0x14ec37a84028b13 0x102437a85408c17 0x189c105877c8c4f))) (q (q (w 0xd34100819907ea 0x17a40f18589018e 0xe041be809f03d2 0x31c17e409f8256) (w 0x11407f80e50302 0x107c1dd86d48417 0x2294095820b0856 0xe6a105c12b0416)) (q (w 0xbf607f886d0a92 0x179443b84ff10f1 0x1141a682fd07c6 0xbf60f485e907d2) (w 0xd34452887707c5 0xbf421581e90bd2 0xfa4095809f0416 0x144c306853e813f))))) (q (q (q (q (w 0x4ac1f483810f5a 0x27c1c087e301fe 0x6b4365420b8256 0x1140c080ff02de) (w 0x3fc1f48217106a 0x60438281810ae2 0xf020d6c0ff07d2 0x107c21a82e503aa)) (q (w 0xfa42b881ad0856 0x17a41a683a6835b 0x3fc1f48217039a 0xbf60958181035a) (w 0xf3421887dd0865 0x10d41d683e307a2 0x82c0d682fd0856 0xc6c1f4812b013e))) (q (q (w 0x4404680be813f 0x1d41338027000a 0xfa42a640278792 0x210401341ad81fe) (w 0x3fc02081ad039a 0x15f2105c12b008a 0x50422f42fd808a 0x3fc1f484c50922)) (q (w 0x604022820b05fa 0xef404f812b016e 0x82c421841e8417 0x82e04f80ff0256) (w 0x82c21587d508d1 0x82e04f80ff0256 0xfa444380ff1085 0x1a4420c42fd81fe)))) (q (q (q (w 0x82c41a82fd0856 0x27c07f83e90256 0xfa433680268417 0x223a17ec1e901fe) (w 0x1aec234434d87d2 0xdf401c847087eb 0x150c19b862c8923 0xb2417285450a7e)) (q (w 0x32c18283210586 0xf7c1c0837d0922 0x219a248c0ff07d2 0xfa423a8473033e) (w 0x4ac248834d01fe 0x3fc09580450d76 0x4ac02282fd07ea 0xdf40f142fd81fe))) (q (q (w 0x32c16b88a90702 0x10ac20c88450856 0x3fc1f4812b05fa 0x10404f820b0636) (w 0x8cc1168350813f 0xe940a7866a83c7 0xb5e07f87428417 0x27a17ec8570bd5)) (q (w 0xb4204fc31b10e2 0xd360cf8019067e 0x72c09c87dd0f69 0x354168833f0152) (w 0x7a1fac19f01ae 0x8405480590272 0x124606b87fa803f 0xfd62b783f5074d)))))) (q (q (q (q (q (w 0xcfc00f87dd0671 0x35406b819f05a2 0x162600187908afb 0xdf43da801f0815) (w 0x80c0ad80e08c1b 0x190605a80be8c4f 0xe2a336c64d097d 0x21c445d46cb832a)) (q (w 0x1c1604f831b01fe 0xc4433786510e81 0x65440847418112 0x1f8e1b083c88f23) (w 0x94a3fdc651047a 0x7a43fd40318062 0x195c0e080c284a7 0xf2411e868104ce))) (q (q (w 0x152a3fdc1e90ca2 0x103c2c7850d0302 0x2c006822f06de 0x1d722a5c233000e) (w 0x7a418883a50ff6 0xf8a2a5c54b106b 0xdbc2c783cf0c1a 0x3411783ed0812)) (q (w 0xe9411980070016 0x152c0f4812b106a 0x10418d83e90256 0xf3e382809f03a2) (w 0xfb607f83e91171 0x233c01385650565 0x6b420f402781fe 0x9c45b81cd0aca)))) (q (q (q (w 0x10446083ed1166 0xf3c0e880ff0256 0x1c6c3364027813e 0x32422f41ad81fe) (w 0x6b4029883d118e 0x3fc1f4812b004e 0x9e1e7809f03a2 0xe041be88cb119d)) (q (w 0x502064c0ff0256 0x10842308181008a 0x3fc1f4849309b6 0x4ac05b80c9109a) (w 0x6ac1de80ff07d2 0x4ac45f88ce8193 0x21f20a0c0ff07d2 0xfa423080cb11a6))) (q (q (w 0x3240a0884d01fe 0x9c18d80ff07d2 0x9e04f81d1079e 0x20b425b886109c5) (w 0x21c441940c981fe 0x3fc09581d10192 0x1eb427140c98636 0xf7c0b481fa8283)) (q (w 0x23c0e2856b0332 0x34c3a181cd0a9e 0x3240a0812b01fe 0x3fc04f81d1004e) (w 0x59c2b540c987d2 0xfa409581410192 0x27c01381d101fe 0x50617286348193))))) (q (q (q (q (w 0x138a0b3c2b50719 0x180c2a141418282 0x3fc1f4884c82d3 0x9c0e880c90282) (w 0x1b2c44c4027813e 0x146c1ad8585039a 0xc6409583830702 0xfa40958383116a)) (q (w 0x27e013831901fe 0x27c064c8a30da9 0x22840138319097e 0x17720a0c0270632) (w 0x17a4009868710ea 0x7240e280c3017e 0x1040a080ad03d2 0x50601382f70632))) (q (q (w 0x85c0d6c1af0fc1 0x211a0d7c0ff07d2 0x16141d284cb0762 0xfa40d78217039a) (w 0x21741b843cf81fe 0xe94436835b0676 0xfa410b81cd0b0a 0x4ac1e786d501fe)) (q (w 0xe14119880c879f 0x4ac0d9817087db 0x1d020d9c2030286 0x117c1d281a7001a) (w 0x31c10081b3083e 0x39c07286bb011e 0x3fc36a812b00a6 0x27c0a083cf0302)))) (q (q (q (w 0x69e0958041004e 0x394063885d0405 0x69c095805301fe 0x67c43541418282) (w 0x17a42c280c30026 0x2b40f481c9038a 0x9c02082f70282 0x69e0d786d48283)) (q (w 0x1b5428985eb0ae9 0x69c0c084351162 0x9c18c8521013e 0x69e0a084cd0256) (w 0x144c36b87d70fc1 0x150c09583190a42 0x69c1e6854507a2 0x20720d3c141004e))) (q (q (w 0x50428981a702fa 0x14c38483a6834f 0x27c0d383190a42 0x5060a0812b004e) (w 0xb5a0d3c3af0da9 0x1d3c21441b383aa 0x5f40c0838d05af 0x18820d9c4fb0366)) (q (w 0x147c1e7c73f0f96 0x2b418c86d50752 0x180e1d4851e8a97 0x22041e687dd0a3d) (w 0x2044458460d8632 0x10a418c84fb0c6b 0x18342a5817d0302 0x6ce18c81b3097e))))))) (q (q (q (q (q (q (w 0xa941548343083d 0xfa410b81d50646 0x1c405454b81fe 0x17aa305c60b071a) (w 0x68c305860d8bb2 0x10620d1c3190bfa 0x182e07f83e9115e 0x17f40d1860d0a79)) (q (w 0x5c409781310c16 0x39406382030286 0xef407f83e90d76 0xf441e6818100a6) (w 0x152c0be8319034e 0x50409580270366 0xbf42b941a3813e 0x68c20f88b10daa))) (q (q (w 0x9c0d9854b0302 0xbf6095809f0282 0xae433182330075 0x13241c682b98dd2) (w 0x68c20f82fd07a2 0xc642a5817d0302 0x9c04f81410366 0xef41d341a38256)) (q (w 0x68c09580530e12 0x27c0a0812b0366 0x22b446c409f804e 0x4ac1c184d50a42) (w 0x1c3417041418632 0x72406187570026 0x68e0f485850f1a 0x14841ea80c9097d)))) (q (q (q (w 0x1082064c31909aa 0xfb426e41b391b2 0x5f40c081b307e6 0x3fc09581af0772) (w 0xfcc25b41af85ee 0x32407f86d5035e 0x4ac013809f0282 0x6bc1f984e2835f)) (q (w 0x27c0a080c901fe 0x138a064c12b004e 0x5061ea83cd11a2 0x68e05682f70345) (w 0x68c27183f30a41 0x4ac02081410192 0x27c013831901fe 0x6be2f5851a8193))) (q (q (w 0x12fc1d7816302ca 0x3fc26a84fb1112 0x12da0b2c3bd0632 0x5941f98383034e) (w 0x8cc3c8416581fe 0x69e21083110076 0xf5426a88df0c46 0x3fc09581650b92)) (q (w 0xe0c36a41658632 0x2b40e688688367 0x85c18c84d50706 0x135402980ff07d2) (w 0x6cc09542fd8632 0x137426985ea87db 0x60421083ed0756 0x3fc26a88df05fa))))) (q (q (q (q (w 0x59609581650632 0x13ec1c081af1199 0xeac0d742fd8632 0x58c17e88cd07c6) (w 0xc6407f83e909f6 0x3fc0b283f30256 0x4ac013809f0192 0x76c0ef820c82c7)) (q (w 0xfa410b84db0926 0x69a06dc0db01fe 0x36e2e480db0302 0x6041c682b90841) (w 0x237c06d821502fa 0x172418c80ff07d2 0x27c064816307aa 0x10b2013c12b004e))) (q (q (w 0x1aac022809f90e2 0xc6c064c12b0986 0x94a06dc0270a46 0x1aec23541638622) (w 0x10b4022816302cb 0x140c09580db10e2 0x58e01385350636 0xc6a0d3c2e305b5)) (q (w 0x8362bc81af90e2 0xeb4427416382c6 0xae6364820084a7 0x9c26182530332) (w 0xf8c1de83f484a7 0x4ac29183ad07ce 0x4ac216804502ca 0x9c291816304a6)))) (q (q (q (w 0x16340ce87fe85fb 0x17bc297801f0dea 0x1a14007401f8702 0x7c1f143bd8b5e) (w 0x148c1d683e70256 0x21fc1f1401f8636 0xf9c12982fd003e 0x9c2918163075a)) (q (w 0x3542c6401f841a 0x1f74064416381ae 0xf4429883cd0a66 0x9c00f8523004e) (w 0xac412140c98636 0xb4402c836d0cde 0x8040ff80d502c6 0x169433840598a06))) (q (q (w 0x1640cf81990986 0xf442998531074a 0xc6c1ee8523079a 0x324078857908d6) (w 0x15e200fc027003e 0x20d202cc0db10e2 0x235429740c98a06 0xffc1f183810bde)) (q (w 0x4ac02080c90b7e 0x16602c8027003e 0x3260e280a505a1 0x4ac04f87f309b1) (w 0x7c02c846b01e2 0x13641ea831b004e 0x221200fc027003e 0x136428180e5018e)))))) (q (q (q (q (q (w 0x27e31b866280b3 0xc6428b805300b1 0x15e43c8846a80b3 0x166281805901e2) (w 0x60421685030c69 0x16400f40db82fa 0x1a5202cc0270256 0x161406181c90026)) (q (w 0x16fc17b81e90027 0x9ec1b9420d815a 0x1bd418c8311029e 0x130c352853484a7) (w 0xc6428b8383114e 0x19fa158c4c307aa 0x4bc098852f013e 0x140c15885bf02de))) (q (q (w 0xc6428b80530706 0x1914297409f8986 0xbf629a83830563 0xdb628b80530aed) (w 0x145c28186d705f9 0xdb4298883b0632 0xf5418c85170706 0x27c0d1820d0a6a)) (q (w 0x1640fa812b0082 0x9c06d8027003e 0x1ad4246401f8256 0xeec45e8027874a) (w 0xdf43444059890a 0x185206dc3bb013f 0x1f6c0ff420d83aa 0x12241c08131041a)))) (q (q (q (w 0x122c24283bb0ea6 0xe042f58488841b 0x834246862f0902 0x42c2bc845901b6) (w 0x16424781d50e86 0x106202cc3e9090a 0x11da06dc10b0222 0x7c23c801f00b2)) (q (w 0x123202cc01f08f6 0x12041d983bd033e 0x8360f485e9090a 0xbf640f88210a59) (w 0x17a41de819f1119 0x12041f481e9041a 0x11621b6c48b06fa 0xc8408585790afa))) (q (q (w 0xfa40cf82010636 0xfb43b7848c87db 0x122c1b6848f05ca 0x1ad21b6c48507d2) (w 0xef40cf848d117a 0x83424081e90bd2 0x11dc1f4836d0f3a 0x7c02c847b003e)) (q (w 0x122c1e881b280b3 0x16a2106c3190906 0x8341b6c3b510ca 0xed43b0420d88f2) (w 0xe0c01343bd8772 0x11e41de83190906 0xc1c1608304804f 0xef61de81b28583))))) (q (q (q (q (w 0x4c40b585f90821 0xf3424687530912 0x834013848f077a 0xe0c23d83e908f2) (w 0x1232013c3190906 0x1fea0b5c3a9079e 0x1e340e486870622 0x120417b81e9017e)) (q (w 0x5ac0d9420d815a 0x122c1e8820d091e 0xc64241838308f6 0x1d8c1f1416b815a) (w 0x12341e6820d091e 0xe0c013816b0fba 0x16418c847b0906 0x10400f847707d2))) (q (q (w 0x2c0068402804f 0x9c00f88c880b3 0x12fc0ea8520804f 0x149c1dc84c082d7) (w 0xf4424541b390a6 0x149c1d9853c841b 0xeac24443bd8bca 0xb241cc43cf891e)) (q (w 0x208c45e870287db 0xfd600f8477004e 0x169a1ffc6e91049 0xecc2468493874a) (w 0x9c0fa801f03a2 0xdb423c44db87ea 0x2b438581c886db 0x1d2408b84588a97)))) (q (q (q (w 0x152c0e682110412 0x514244848107d2 0x122c1d583e11192 0x68c1b6848f0ec6) (w 0x7d41fa84db06da 0x7c0208477004e 0x45e367803a804f 0x50c108c39d03fd)) (q (w 0xdb6198833d06d6 0xdbc11d828106c5 0x9c24342818076 0xe9427a401f803e) (w 0x128a1fac3cd004f 0x13c427983d10306 0x12e40c184f088ef 0xe8c34682d08307))) (q (q (w 0xee40dc819909b7 0x11f405182d50262 0x13d41ea84cf0972 0x3cc34841b9879a) (w 0x230a2b9c4630a97 0xc8438b834706b2 0xcc41d284f705ca 0x21641e684f50372)) (q (w 0x4c41dc838109da 0x6e60c184b909e2 0xf3427a83a50501 0xd1c0be867c8503) (w 0x1c74140833102de 0xe040dc84eb0632 0x12e427881310772 0x12e425184770306)))))))) (q (q (q (q (q (q (q (w 0x6542114131803e 0x5be15282a9071a 0x13b40c1c26f0522 0x13c41c0871d09d2) (w 0xccc1c941b989e6 0xee41d284f50592 0x12e418c84eb07ae 0x16fc27884f30372)) (q (w 0xa061d2833a8373 0x4c40dc85bf022e 0x10320dcc01f0946 0xd1e1b8836f052e) (w 0xabc275866f0ae5 0x4c42df81b90632 0x11f425c84e709da 0xe9419e4131803e))) (q (q (w 0x4c418d82f7070a 0x128c04f84f28373 0x27e00f81b90b6a 0x27c18c85990d11) (w 0x7c25184f306fa 0x6e62eb83e2813f 0x12e40dc83b5004d 0x6e21c2c01f07ea)) (q (w 0x1b4c26741b98b6a 0xf3427a833707aa 0x4c400f83850372 0x21c421141b9813e) (w 0xe16251847d008a 0x13ac35586cb0e2d 0x12e41ad847d0632 0x7c09881b9070a)))) (q (q (q (w 0xfd605182da8727 0x13dc172847d0972 0x6e418c84eb0726 0xfe21c9c01f09da) (w 0xfe618c84eb0146 0xfe426783370da5 0x6e41c2839309ea 0x7c23e84b9013e)) (q (w 0xcc42fb409f8262 0x82c26741b98f5e 0x13d43d7833d0372 0xf5c1ec85bf074a) (w 0x7c25c8131013e 0xe041d886bc813f 0x13c4013801f0946 0x1912098c01f09e6))) (q (q (w 0xe0434441b98702 0x4c427b83ab0946 0x4c600f84f109e6 0x1ad2105c1e90cad) (w 0x7c25183810762 0xe1600f84f509e2 0xe4e1ea879d099d 0xe4c25181b909e1)) (q (w 0x27c1c283a509ee 0x118a098c131003e 0x2b400941b981e6 0xc6c009c1e905ee) (w 0x10404f81310b7e 0x13c419983ec870b 0x4c27583d907ae 0x16fc10581990082))))) (q (q (q (q (w 0x9c00f809f0262 0x7c09885bf09e6 0x4c14083468027 0x4e09885bf070a) (w 0x2fc2f483110119 0xbdc05681a3047a 0x10418d868103d2 0x27c009801f09ce)) (q (w 0xd44171831e804f 0x27e07986468083 0x7c01384e7101d 0x1c740c140278026) (w 0x128c279837d09da 0x1a22098c01f09d2 0x4c418c84eb075a 0x16fc25184f306fa))) (q (q (w 0x4c600f802709ee 0x13d42df85d70d69 0x7e00f80270b66 0x4c00f8337022d) (w 0x35c2c5401f8262 0x1a3c01383a68307 0x4e0098131003e 0x7e24683b508f1)) (q (w 0x9e1da83b1098d 0x9e01387c50995 0x1f0c27083d30a81 0x68e0ac866a8263) (w 0x87a098c13107c5 0x150a0d1c1150346 0x1f041d3420b8f82 0xc7e08a85c48503)))) (q (q (q (w 0x4c18f81930e89 0xe3414283fe8027 0x150a1a3c193063f 0x1c4435d438587a2) (w 0x1354029847a8727 0x15a435d846087db 0xffe1ea847a87f3 0x121a206c2ab0719)) (q (w 0x3f43f944778c9a 0xf341ea84e0898f 0x3fc07c84428ae7 0x3fc08784388af3) (w 0x16ce1ea84408afb 0x13aa2ebc3cd08a9 0x11f422185790c4a 0xc6418e81610026))) (q (q (w 0x17a635a852a8bcb 0x1b8a2fbc1e70e0d 0x4c33d45f98232 0xc642fb831d02c2) (w 0x182e3d0821c8bfb 0x86a134c1e704d2 0x3cc21b460b8c16 0x41422c460d81f2)) (q (w 0x1712306c60d0872 0x17962f285fd01d6 0x17f622482ef0a41 0x4c1908733112a) (w 0x182a30ac31d02c2 0x9a430a46238026 0x9a618e81610026 0x123a30ac3d10dd9)))))) (q (q (q (q (q (w 0x18d621c81e70c9e 0x9a431a831d0c45 0x183418e81610026 0x9a618e81610026) (w 0xc442fc81930c11 0xbbc2714609863a 0x9a630482688c47 0xaa421a82ef082d)) (q (w 0xbbe19083230bfa 0x4c2bc816f0645 0x11f4274831d02c2 0x13520b7c5e504d2) (w 0x1102134c4d70632 0x1c6c31545e58c46 0x25c2a746098892 0x3f408684388c47))) (q (q (w 0x106c07c8416821b 0xeb4234410d821a 0x64410c463588ea 0xea41d5853c8433) (w 0x19161d885448c6f 0x193e28f82a90865 0x18de31b86450a7d 0x147a301c6030a41)) (q (w 0x1d72322c51b0762 0x5ba32bc6570eee 0xedc234466d841e 0xeac2a1467188de) (w 0x1bc13080288cf7 0x124290426180d2 0xa0c13e468d886a 0x185e0d5861684fb)))) (q (q (q (w 0x17c2347c07f0f15 0xf3430c45f1875a 0xd061a083768c33 0xdb21bbc3e50781) (w 0xf34160436d86ca 0xf061dd86188583 0xe5230cc3e71055 0x3cc35d4395832a)) (q (w 0x10ac1d684348d2b 0x1aae3d584888d4b 0x1b2e24283b30919 0x10e236ac0f50831) (w 0x3b436a463f8c7e 0x56410f46d58c7e 0x136237ac73f0ddb 0x1cea26bc4d705ca))) (q (q (w 0x14f2381c1350bb2 0x14a2382c54106f2 0xdfc28b4709902e 0x11c361470b8a5e) (w 0x137c1bc84dc8e1b 0x11843ea84208e37 0x8860f282208e3b 0x362399c37b0a35)) (q (w 0x40420d47418236 0x64436a863f08b2 0x135e26b84e28203 0x121a31fc71d08f5) (w 0x6743d346d587e6 0x1d0e0d087a68e3b 0x56e0bb815b04c1 0x9862bc857d08f9))))) (q (q (q (q (w 0x15e6267810f0881 0x13ca3a9c13d0cf1 0x3540c1475787a2 0x60e23e80f308c6) (w 0xb42102c4ad0409 0x154c26a44ad833e 0x1d8e1ea858e8ec3 0x15aa0dcc1b908f9)) (q (w 0xf2c27a456b8086 0xf5426743cb89e6 0x42c07f84588edf 0x3fc1fd410b8372) (w 0x13a407f84828373 0x2fc2ff80ba8eef 0x60c06a81b88bff 0x6e42c541838216))) (q (q (w 0x13c41bc84f28373 0x100c1bc840a8f17 0x20604380808f23 0x14ea043c72d09d1) (w 0xdfc28e472d8e66 0x13d2396c72d06f2 0x13cc27884cf06d2 0x1dee041877a8e67)) (q (w 0x1e7624586150905 0x60e08580d70305 0x36c23181090845 0x84c2ad81f681b7) (w 0x7de0be87008213 0x20122adc1e10a99 0x51c0bd47018266 0x68416783a282f7)))) (q (q (q (w 0x1eae0f981c88f43 0xfba128c25b04a1 0x74c2a6425b8c2e 0x8c400681a487df) (w 0x23405e46178466 0x1f161d784c88f87 0x1852300c6010971 0x10623e5c48b0f9e)) (q (w 0x120a3eac0fb01e2 0xebc34947db9126 0x14841d5851a8fc3 0x1fee16186588fe7) (w 0x121a3ffc3b90d25 0x201629887b70c76 0x43422687d3090d 0x1dde3bb8516821b))) (q (q (w 0x1f4e29880ff09e5 0x10a2405c0f70899 0x203628b84e90222 0x11f240bc7d30915) (w 0x3b6231844301da 0x208624580f108e1 0x150a411c0f7086d 0xdec27947c58f8a)) (q (w 0xa141c6482589d2 0x13a41bf84f09057 0x1403f889c905b 0x13dc1d584f080ff) (w 0x20d632c87da9067 0x120a411c0f11045 0x10b241dc4490cce 0x7d446b47b18f62))))))) (q (q (q (q (q (q (w 0x19ee33d853a907b 0x19da420c3f30255 0x19de298846b0f6e 0x13b423580f1090d) (w 0x16fc41e47b78216 0xf3c3dd867a9087 0x7d42e48834908b 0x145c1bd8530906b)) (q (w 0xc1c1b387b8908f 0x8243e781f50b92 0x1fda3dcc4670a3a 0x10c4427c18f057a) (w 0x4ac3dc837b0c3e 0x20f441287eb0b9e 0x11223dcc7cf0b7e 0x165c104869b0b2a))) (q (q (w 0x16fc274852108ce 0x213c0094595862a 0x10c4104869b08a6 0x1eec18a84710a86) (w 0x118a34dc7cf0c3e 0x1f2c34d84f3080a 0x17243dc88050b2a 0x16563e7831503ea)) (q (w 0x20f433d86150fe5 0x16fc3e785950e5a 0x1fec1704595862a 0x7d42e480e3011e) (w 0x19ee122848301a6 0x19bc33d872d0ec1 0x165418a85bf03ea 0x1a6e18a88428cf7)))) (q (q (q (w 0x19bc3b0c18f0579 0x4ac069861f0862 0x1a6c3f585cf06f6 0x106a33dc67b0b2a) (w 0x1cb41f1469b832a 0x16fc0fa85c90cf6 0xd742e5467b862a 0x91419085fd0026)) (q (w 0x145c3f985970cde 0x1bdc09547b9862a 0xd7436f85cb0662 0x16a4337826f048a) (w 0x1f1237bc3e10916 0x21023e5c0d30c2a 0x1f2c122835d0b96 0x16fc3dc866f0dee))) (q (q (w 0x19ec3dc8845062a 0x16fc0fa85c90b2a 0x61c03445cb862a 0x2ac0dc803d00aa) (w 0x20d416182e1014e 0x4c3db80eb048a 0x16fc4028261004a 0x1ba2055c3150e2e)) (q (w 0x29c05e4245831e 0xcc007467b8112 0xb843938247030e 0x19ec0d280ad0186) (w 0xce441a82c30746 0x19bc00980250156 0x16fc0fa880504c2 0x172c3db871701d6))))) (q (q (q (q (w 0x1d8400940ab862a 0x3dc297844d0187 0x13b4243866f0756 0xc543db87170a6a) (w 0x30e18a80c2834b 0x30c1e780ff1065 0x2ac0d282610cde 0xc542e587170f6e)) (q (w 0x1b5c38582b08157 0xf5418a85bf0a6a 0x8ec18940c38156 0x6942038362834b) (w 0x178a123c6d7063a 0x16fc12342b1831e 0xf5432c4247863a 0xeae36b80aa8747))) (q (q (w 0x154c42586f90255 0xe8a203c31d0b7e 0x1b9c3f382e10586 0xc4411e8407079e) (w 0xeac05580c3048e 0x91e02a81b88157 0x30c13082450025 0x1c5c3db8311047a)) (q (w 0x121a055c0ab062a 0xe9405540c38a9e 0x14843dd820a8157 0x91640283e50b7a) (w 0xeae28b83e50a41 0x5140b483e50a61 0x1d121e7c1f50256 0x16a2203c315031a)))) (q (q (q (w 0x1f1438c8597080a 0x4ac3f58245107a 0x154e0558315080e 0x154c36b86690625) (w 0x4322a9c315034a 0x1ba22cbc0eb0316 0x154c2d4c66f0326 0x91433645538156)) (q (w 0xc54203812b100a 0x1b5c3318362848b 0x91618a81a5048a 0x154a203c1e50eb1) (w 0x2aa122c0ab048a 0x62a055c2450b52 0xe94055418b8232 0x91617885908157))) (q (q (w 0x19a2178c1d50ed9 0x11222a9c1a50dae 0x1652166c4e9059a 0xc9c3db83130aa6) (w 0x1bbc33745958156 0x165605585950b97 0x91605582450ced 0x916122830f1009)) (q (w 0x196634c83110aa5 0x9160558245062a 0x1654009818d0719 0xc4c14281a50602) (w 0x916122831d0156 0x165607586e30219 0x9122a9c5530625 0x2ae1d280ab0b96)))))) (q (q (q (q (q (w 0x34c1b786150a19 0x8cc11784fb0902 0x101423e40ab8156 0x91627484f308c6) (w 0x208c21c810308b1 0x101423d40ed81da 0x2ac23084df09aa 0x15ee0a8857a8207)) (q (w 0xb3628b85fd0599 0x3a2e5c1370d5d 0x185606b80d581aa 0x135426f87e1096d) (w 0x4e405886208cd3 0x170c01b80d48cef 0x3fc23d467b8e7e 0x130a357c4cf09b2))) (q (q (w 0x1bbe298852f0ffe 0xd5a0c1c18302c5 0x15ea126c24d026e 0x7c206ac15101aa) (w 0x15e43e64151822a 0x5f4391457989b2 0x1bde14185b08af7 0x19a2385c83b0a2d)) (q (w 0xc5426c84e307ca 0x154a334c3a50156 0x1ba2334c669062a 0x136427183e50bea) (w 0x19bc23d80ff0e33 0x12dc26781d50cd2 0x2ac18a84d909c6 0xfb61f686948e4f)))) (q (q (q (w 0xe9439385a90cd1 0x150c202848e8b53 0xa143b6466988ea 0x14840b583130e4f) (w 0x1d1618a87b709d2 0x19a418981d50e4d 0x1d1418a87b7048a 0x19a62df8692848b)) (q (w 0x11e2393c38507c5 0x12fc264845f080a 0x41c20d4245848a 0x85a20dc7d508b2) (w 0x154c122457b8af6 0x3fc23c4245862a 0x51c10845538986 0x1132108c0d5049a))) (q (q (w 0x10c23a2c4870e2a 0x5f40c082bd0d12 0xaf625782170fd6 0xf743e2826f06d9) (w 0xb343f586df057a 0x16fc108812b0026 0xc3c33786f9057b 0x114a1b6c5a9048a)) (q (w 0x19a2344c48b0e2a 0x1a2634486698aea 0xb3434486690991 0xaf41b6812b0026) (w 0x9142d4866f061e 0x35402b8854857b 0x15f4405848681ab 0xaf438b80d50026))))) (q (q (q (q (w 0x94c12285a9061e 0x220a06ac2450b52 0x94c2da85bf104a 0x16a4122830f01aa) (w 0xb3c1cf887a81ab 0xeac2fe870a848b 0xbbc37742bd8a2e 0xf9422b42cd857a)) (q (w 0x16f42e0860f0e8a 0xb3610d81cd059a 0x35418a81f10c15 0xbbe0c28724859f) (w 0x16a406a82cf0026 0x84437c42cf862a 0x2142108c5a9059e 0xb321b6c6df073a))) (q (q (w 0x6642ba82bd0326 0x3ac08c885106da 0xc54108812b0826 0x16a406a82cf0cde) (w 0x4542ce80128423 0xc5406a82cf0422 0x35412982ce81ab 0x4a06ac3a50b52)) (q (w 0x209c2bc82118df2 0x138c23d86490842 0x9bc26c84df06f6 0x40c187866f09be) (w 0x1a2a081c0ab09aa 0xdc39f42bd87a2 0x1d0c00740378b86 0x62400985af03e6)))) (q (q (q (w 0x67c41583630cee 0x6941898285062a 0xb3606a8103062a 0x64167c01303e5) (w 0xb34187867b0e6a 0x40e06a8103033e 0x11ec15883ed0255 0x32c30f842108c2)) (q (w 0x135408184610dae 0xc5426c847b01fe 0xb82158c0ab099e 0x1104056878d0742) (w 0x1b9c01d81cd03c2 0x138c06a87190cb2 0xc5426c847b01fe 0xac4188866f0156))) (q (q (w 0xac608180ab099e 0x40c15887dd01a9 0x11042f286668207 0xf940b7812b080e) (w 0x83c18a84d908f6 0x2ac06a810309c6 0xd3c18082e08563 0x1e8433c81e50672)) (q (w 0x21ec122871d015e 0x1bd2122c19f034a 0x40c18a824510a2 0x1f7406a82b1033e) (w 0x3561d280d50562 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(9,15033811097),(11,126456052375695),(12,1094477526137757831),(14,1044962122311057582),(15,133053121749022),(19,133056343490679),(22,117660227911766),(24,4665469254465591466191652786364550),(25,96768768655499),(27,133603213631627),(28,15772115100),(29,129207784554700),(32,8560329705974532038743),(37,122406174417886809864421391),(39,58829174169626),(44,126456924520550),(51,1089999766509543502),(58,7969822190145362927752),(59,10470252693),(63,569517707998579937309007175827),(64,116010826260627),(67,8486466157489234174016),(77,15772237999),(79,53328394559510),(85,133605092868155),(97,1008859097048809494),(98,2587199538700616384697763089001288994284314769),(100,73450582433781526690152601),(106,133605092868290),(109,864776900026572833),(118,105563586494497),(128,869292045331791905),(132,3712052378170168827653900531400730),(133,105563586043937),(134,123155504037921),(137,1022419931696873606),(139,15772434638),(149,1425454),(150,1819509228529057826),(152,8929278076251399962734),(159,15772238001),(160,12483256440),(168,9150454357005060808861),(173,53199193144128995025076358),(177,8264983604474263158880),(178,8264843959342454792206),(179,13892976785),(180,9150639005139001606187),(181,9150512902143969075257),(183,824229107063062575),(189,102816082608270),(191,122105197422654854925770786),(193,67706930290402990635401249),(197,106114617417873),(209,8929093429220057784473),(210,15034032284),(211,119304729845782),(214,35968457975834282608156703),(215,15034138769),(216,38690016845524641283047447),(217,126458199982199),(220,7084207325725359611937),(232,117660630597718),(241,15571148995),(251,6530723898583572258833),(258,56523849801488973494083598),(261,128655813443690),(262,15704481822),(264,136354878718105),(268,106115221422225),(272,869295345208918169),(273,80273610948675),(282,15052993570294320398402),(289,7674777890850203615367),(291,475421870977296535680889659425),(292,1040455773166624934),(294,1040455773166362759),(295,8523413693231168536710),(296,1049465170840576134),(297,129207046201501),(298,128655075270710),(301,963870386016411671),(302,136903225057464),(304,105563317608481),(308,102260353384506),(313,129207784562888),(317,113263389532298),(318,15705137307),(320,1982657),(323,923334690366144648),(329,463918595744325646),(334,127007486042287),(342,614061785242665164097852801055),(343,16711803081),(345,119309226336310),(347,11745411214),(348,6899883972133491310623),(350,7181320271),(352,34760307018559285945909254),(354,247614305056168015007240699910),(355,517970587902730319),(357,15101206722),(359,1117015865776611502),(360,1094498968627724434),(361,16242073746),(363,941365584837853200),(365,63227824889878),(366,4353868498392762802201),(372,1117015867252736089),(375,106665581437103),(376,936815247309070368),(378,1121515618656944322),(380,1121520016837673154),(382,136355683942519),(383,136904701509807),(385,6604483882421463040082),(390,123708481487005),(399,15033974960),(410,66526963490841),(412,15705358563),(413,16242229475),(414,16242262243),(415,124804368777350),(416,490934144315228194),(417,1704081),(419,15033974977),(422,73450139590326567721648266),(425,136904701657254),(433,136354878587080),(436,4243237584543737667631),(443,545000432608149560),(450,136355146326136),(457,7600707102555347607581),(458,1589393),(459,549504033443471410),(461,15772115098),(465,5503410207),(469,1117015866715676750),(478,133056343752823),(480,63227757551671),(485,1089999765570019392),(487,74962034901235487602073643),(501,14351864145614343323654),(503,38688024552121536008626193),(504,1747451634491129890),(505,355816809309667359),(506,517962341498150943),(507,102816082608267),(508,837755294745616398),(509,80273610948638),(510,783706608773414958),(511,12483256350),(512,133053457809583),(513,1035908187906162790),(514,58829173940253),(516,1089951383434608754),(517,1053922586415644778),(518,13893214384),(519,657604719695413264),(520,544971292731129894),(521,1116998822675087512),(522,133056141942923),(525,85771571175457),(526,1040455772629557383),(531,96218677125262),(542,1044962121035997319),(558,133606435250378),(571,8264573738418553749530),(584,7896048723000072126550),(585,133605025046558),(591,129205167055002),(592,83015275634702),(598,8966135550998922846354),(599,1116992773347090489),(600,4722803379867624931353),(602,78617229123610),(611,436881602602328081),(619,9150593984536695742522),(621,1094498968627798194),(675,14564335810),(676,85214298890254),(677,436896996301987869),(678,4722659247634904252433),(679,32437740757014),(680,9150422796067836272662),(681,1008906376451637281),(682,13826089098),(683,15772295375),(684,1925315),(685,38690090632493787752112145),(686,114912858226833),(687,1058448728514674830),(688,828762948495417479),(689,8560081954110903615520),(690,391845606865502239),(691,136354878636151),(692,32437740757006),(693,644068077390487583),(694,1121523315976626377),(695,136351992701082),(696,136353804632183),(697,16241868923),(699,481917598943272974),(701,480377258981920638682880475168),(702,83569393803297),(703,129204025942155),(704,436879402505281550),(705,1044962122311065775),(706,1121523864993988761),(707,963850593868234838),(708,10470252679),(709,864771402066083904),(710,1008886590141939808),(711,837749804301860922),(712,15101132994),(713,1040432131049119914),(714,123158255566881),(715,1008912431148367905),(716,963875885588340800),(717,819735405792378934),(718,12953444512),(719,9150548936445525671993),(720,1040432131183337622),(721,9150593984536427307062),(722,9150593972441799458873),(723,136353804115998),(725,7158178975446732234886),(726,106115422945458),(727,12550815883),(728,129206173786287),(729,102264782938136),(731,1089988770453708864),(732,133606435250346),(733,1121524414682021974),(734,136354475286558),(735,136354475802753),(736,1117015865105063990),(737,133603213631642),(738,1581216),(739,123708011634841),(740,15704998011),(741,1040428282691068039),(742,1040432130981970062),(743,133604488110110),(744,128656685785118),(745,8486340029205837258813),(746,8929061886975671803965),(747,133051108515864),(748,15503745190),(749,1035945575864721494),(750,927821796849270862),(751,8634085096041432768608),(752,1008892084880662555),(753,16644882608),(755,1035913683047768091),(756,8929187972372344193110),(757,127006613414033),(758,4353949563736952135705),(759,1053965469784858720),(760,576527278595833881),(761,517946946456313882),(762,797207507151290400),(763,16711688375),(764,12953297041),(765,6899847962582154371170),(766,9150512885652569923662),(767,55616491349509745386061958),(768,9150449851754151936057),(769,1117025762320244814),(770,14027448514),(771,129207784136843),(772,510087516992257499489793998879),(774,85772108308513),(776,4464643520833666670617),(777,15503851721),(778,873801142584434822),(779,133603750527158),(780,4464404830053214715921),(781,833230805940977686),(782,684627416971264024),(783,355801964828901393),(784,1094477526070509718),(785,391845605321990169),(786,576514084456103961),(787,842261101785858196),(788,1090000316400255177),(789,391830761847865369),(790,1094498968359362743),(791,70376865292398),(792,67077927526426),(793,63227757551645),(794,1117010365802012700),(795,136355684073591),(796,136904701509808),(797,4966539295),(798,265729972281516054),(799,6862891436130552897568),(800,4381530368342877992106098368331910),(801,576527830432210991),(802,1089997567486255182),(803,17594266656790),(805,355801964828868625),(806,391843406298734618),(807,8929151952371149709393),(808,1121515617918664857),(809,6493974576207536177288),(810,96218408689806),(811,8929260061856649109678),(813,355810211233259546),(814,517962341497954329),(815,1040455772629491847),(816,10402873426),(817,14027391170),(818,247715023881977881),(821,133053457809578),(822,869295341987176495),(823,13423362205),(824,1035945572509343772),(825,15503794342),(826,4243233079294843084879),(829,8965991420967171367046),(830,1441897),(831,16711999696),(832,1121523314298642585),(833,4722659247085215547417),(834,101167352135815),(835,12013764757),(838,9150512881256066572303),(839,12550594707),(840,391843406298734621),(841,70376663900239),(842,53328394559502),(843,576527830633791575),(844,14564294850),(845,11878514704),(846,2028456387020017684943183752126474),(847,936859235089506383),(848,11745443982),(849,936819095599775776),(850,1117010364996706320),(851,9150449852305653301398),(852,391848903789723673),(853,1035941169831927838),(854,576525630872313915),(855,1008911882129981473),(856,355801414938869777),(857,5503410205),(858,70376663965806),(859,806211411428401234),(860,873794546387083410),(861,17594266656782),(862,576525631207882859),(863,576525631207882811),(864,549504033443561559),(865,391830761847857166),(866,576527830231138407),(867,1704111),(868,698105774689484831),(869,133055269232670),(870,7718191178),(871,15772434637),(872,53332220059677),(873,15772434619),(874,8264573734020775796768),(875,1094503917571129538),(876,127008761258150),(877,1925325),(878,127008761258182),(880,2031731),(881,12953321617),(882,12550750355),(883,1646791),(884,1646768),(885,1040455773166428295),(886,12953411744),(888,752161614132011022),(889,12550807706),(891,129206375112879),(892,16644882607),(893,873796744135131270),(894,1040432681274695830),(895,8523413684433464967302),(896,113811735830663),(897,1040432681274704047),(898,1089999768120082543),(899,1581240),(900,1053968771004096598),(902,3210089270790290874385),(903,16711811273),(904,113259361722383),(905,355810211233259542),(906,2914833287466285522969),(907,123158188392481),(909,1053968769125048378),(910,968376736571383955),(911,8929021365024385925136),(912,102816149790750),(913,873801143859667114),(914,106665178693807),(915,9150638973249540505710),(916,576514083919233041),(917,1094503917571063974),(918,128658297176175),(919,15772434607),(920,12550791322),(921,599233709660938576154574979119),(922,968374537145409671),(923,129207784399023),(924,1058470170803527855),(925,8523269561548874842287),(926,828762948562706567),(927,133603213631658),(928,8301904116418469838986),(931,16711999664),(932,1712158),(933,8597223194668955984042),(934,864776896872382494),(935,14027341969),(936,1441822),(937,69520134534379144305860742),(938,8929233021562488823895),(939,128655746359360),(940,12953518255),(941,136902151168175),(942,1089973376754573478),(943,1116993324714418343),(945,837749804301860987),(946,9150548930944343949422),(947,576527830432440367),(948,16242073755),(949,544988887132012576),(950,936815247309078560),(951,105565599522880),(952,1116998822675218584),(953,114912791191690),(954,8596714223584733315110),(955,1008919579114192929),(956,101167351849095),(957,133605830647955),(958,1121513962409213999),(959,549502382296875034),(960,8265105178570498179094),(961,85772310077578),(962,129204428857510),(963,1008894837620146320),(964,102815746875531),(965,1053968769527701568),(967,1581086),(968,8634112134683976319087),(969,1058452577610760367),(970,1012654900665982928595003260938),(971,133056679428266),(972,8670811983992216232071),(973,136351992701098),(974,128656685121562),(975,8265114238003938115734),(977,824254950485901447),(978,828762948696760467),(979,968375087236792467),(980,1040432681274720431),(981,9150449852304847995030),(982,576527279267176480),(983,1121523315976356014),(984,67705158993101461030961183),(985,12550791315),(986,128658296397871),(987,123158188490785),(990,4243215040154167599151),(991,96768767647783),(992,2040001),(993,65287897919939227067498632),(995,963870386016215063),(996,8633913996085943459883),(999,10469466139),(1000,837755296490446875),(1001,8634085138372831223839),(1003,9150620988537844391975),(1004,73144218426251469790765073),(1005,1053955571093258270),(1006,133606434889911),(1007,8265069139324829949967),(1008,576527279938199607),(1009,136903694819512),(1010,211686776753012753),(1012,133055269232695),(1013,128656685785135),(1014,6899915550115562381482),(1015,4966539290),(1016,211686776753045521),(1018,78619041071135),(1019,13423362224),(1020,837770698042949747),(1022,13623582751),(1024,932341891634380939),(1025,1089999766509469807),(1027,15100936337),(1028,106114617417881),(1030,8265069192107898028065),(1031,136904701501634),(1032,13020561565),(1033,963856087936147489),(1034,8523413689380864647334),(1035,1053965470992777249),(1036,544971292731113504),(1037,549505682912428097),(1038,1589424),(1039,136355683164247),(1040,1053928081825734689),(1042,1053955575388168256),(1044,64685131984468859614314543),(1046,1035941176878686272),(1047,9150404781668655431706),(1048,128657893843040),(1051,8634112124787297796143),(1052,391843957598208031),(1055,932341341542989959),(1059,1053965471932342368),(1060,106115422945434),(1061,126457662529583),(1062,38689684948261346262384671),(1064,102816283893917),(1066,102816082436238),(1069,136904701575352),(1071,8929278100440655773743),(1073,1053912689468620830),(1078,16242262139),(1079,1089999761275011182),(1080,1695889),(1081,12550619275),(1082,12550643851),(1085,102816283852946),(1090,13020651674),(1093,9150404794861318774800),(1095,70376462598231),(1096,7600923328665922953231),(1099,7084252321032857444366),(1101,85772310036623),(1109,16711999633),(1122,41210611658979982150685779228593750047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432081c3e50fc1 0xc54281810306de 0x18b42cd83a50a26 0x3411784fb09a6) (w 0x8cc00382310016 0x1512055c0ab01aa 0x133206ac3af076a 0x40e06a84cb0752)) (q (w 0x916183828b0645 0x14ca145c0150f45 0x101428f42b1862a 0x1c3c2878590859b) (w 0xe7e28782ca86db 0x4aa1d0c17b0255 0xe7c1b643af82ee 0x1f1c12d847886db))) (q (q (w 0xe7e08d85c484b7 0x5da1b6c3a506d9 0x1f4200bc175002e 0x5b21f6c0e30a9e) (w 0x254323416d87b6 0x11cc0d58455003e 0x101e0758119023a 0x216a264c3190fd1)) (q (w 0x9c3f482f703d6 0x57a2bac0d50356 0x6c431e4579828e 0x13841ec84730baa) (w 0xdcc3fe84e08363 0x4c0d2814b04a6 0x9c2b6833d003e 0x1fa406a83150356)))) (q (q (q (w 0x7c20081b084a7 0x6ac2ba84f50026 0x94c33787e9062a 0x3fc15841b18a1e) (w 0x15d427a81b1003e 0x10ca0d8c7e90356 0x1c4c28f42538c96 0x115407b80950992)) (q (w 0x63c3a342b18362 0x7c158812b01aa 0x8d206ac1ab004e 0x85a11ac2eb05da) (w 0x35412942b187b2 0x254264851f01ee 0x6c422a81ab003e 0x11c07a80e681ab))) (q (q (w 0xbae065866484a7 0x4ac38f85cb02b5 0x56e219804300a6 0xbb606a840709e9) (w 0xc540ad85810a65 0x147c01387e905da 0x3540d884550992 0x94c21981ab003e)) (q (w 0x7c04a84c90a3e 0x7e0d884550356 0x143c06ac2cb0cfd 0x56c18a83bc82b7) (w 0x6c602180e682b7 0xc5417e42538b9a 0x99c1e4415b82b6 0x1b401f81248597))))) (q (q (q (q (w 0xbb60f4885a80db 0x1d541de801f0996 0xb8c16a815b103e 0x56c0b080128803) (w 0x14c18c851e880f 0x15b6295848d0993 0x15b407380b9042d 0x3fc200840708aa)) (q (w 0x132c1ec866d09ea 0x56c299848d003e 0x51c2b484e08173 0x1234021845501f2) (w 0x1cec0ba817903ca 0x6342878637026a 0x132c1ec866d0256 0x13d40ad8533003e))) (q (q (w 0x18a203c4f50f82 0x15b60048319072a 0x15b40d4850f0e45 0xef40bb8133038a) (w 0x143c00f84cb0e76 0x14cc24680ff0942 0x5dc021840702b6 0x1286250848c82ef)) (q (w 0x2042a3831900fd 0x1ba41c6800f0f4e 0xef409981770292 0x143c00f84cb0e76) (w 0x5de057840880ff 0x5e401981c90ef2 0x132c39d83bd00fe 0xef203fc50f003e)))) (q (q (q (w 0x5642e6456d8632 0x1fc00f84cb0aeb 0x5da2b6c56d00ba 0x56414541778162) (w 0x4d40e186fb0517 0x143c2b68177077a 0x15b603f801f0996 0x63c21980470941)) (q (w 0x3fc03f856d0a3e 0x56c2998407091a 0x11cc18c82cc8943 0x21cc30380d70a82) (w 0xcec0e280090352 0x132c25086fd077a 0x19ba166c48d003e 0x4a417b80c10596))) (q (q (w 0x20c03c85d501c2 0x854166800f0e3a 0x4cc1de818702ba 0x12840e486fd038a) (w 0x1fc0be848d01fe 0x56c29983d90a1e 0x7c2658407041e 0x10c2b4848c80f3)) (q (w 0x7a422a810f056e 0x1384203815b0a66 0x7c26580790376 0xadc0d8848c80ff) (w 0x115408781cb011e 0x7c265807903d2 0x1e6203815b0a66 0x9ac137836f0a81)))))) (q (q (q (q (q (w 0xc6428f848d0c76 0x4d41de833b09c2 0x1fc03c801f0996 0x80c3d986b880f3) (w 0x143c03c807f828e 0x3061ec85f480f3 0x2b4246826101cd 0x56c29986fd011e)) (q (w 0x10c17e8407041e 0x132c03c86370b9a 0x44410b41bb803e 0x6ec0e681870866) (w 0x14cc1ec817502fa 0x18dc09a840702b6 0x44600f84cb00f2 0x175419e86d90cdd))) (q (q (w 0x143c10981470296 0x734088840707b2 0x1e431b81350392 0x1232088c01f0996) (w 0x14cc08881bb81fe 0x10ca088c40702b6 0x39c28f8047031e 0xcc24682610632)) (q (w 0x4440478177015a 0x1e431b82fd026a 0x56c299801f0996 0x14ca00fc407041e) (w 0x1e6203815b0376 0x56c29983d90ac5 0xef41ad819500f2 0x446295840105fa)))) (q (q (q (w 0x2e600f80b90965 0x123400f84c90965 0x1e404780e70222 0x1f942194111891a) (w 0x23c03c848d0222 0xc8203cc01f0966 0x4460ad853307b2 0x1c20bbc3190a55)) (q (w 0xd841c7406d80da 0x2e40be838c8397 0x1a54239420f8222 0x6043a784328427) (w 0x143c088820f0172 0x6ec00f84b3080e 0x7e0ad8533080e 0x190c28f40b987c6))) (q (q (w 0x2f42a380728223 0x56e07c848c817b 0x1d3a0ddc0530529 0x1152107c3430a1e) (w 0xc64009852b0c4a 0x1f042a242cb8a66 0x105413d42cd87ca 0xe6c2d886f704f7)) (q (w 0xa7c2e6436f8da6 0x1b4c1b785b10676 0xdbe2b9886d02a6 0x15cc200c30f0071) (w 0x4cc2af440790da 0x5ee02f817a8943 0xd5a264c0f50885 0x5bc2764563826a))))) (q (q (q (q (w 0x160631884f48adb 0x16a618b830b0075 0xe241e281890cad 0x15da2dac38d0cfe) (w 0x5f40c4812b1122 0x16d43a786630dd2 0x175626785bf09ce 0x9740f681890025)) (q (w 0x7b627386630dd2 0x110c0e781d70681 0x4c3de8733039f 0x9fc36d81890256) (w 0x19fc38784f1047a 0x139c25c81ed071a 0x133c2df84f5092a 0x18142ea84f283af))) (q (q (w 0x139c2df81d70b6a 0xb2417084ea8683 0xd5436681bf0586 0xdc409f833b04d6) (w 0x97c12e81590682 0x198c12c85470dd2 0x13d427381d70b6a 0x6fe2df83a50b7e)) (q (w 0xe6c369827b027d 0x198c14286050dd2 0x1b4a0ebc3a509ce 0x75c33f825f8676) (w 0x5642fd41d7874a 0xe3433f84f10666 0xe9427a83d907ae 0x16fc0df81d709e6)))) (q (q (q (w 0x1da40de879e83af 0x9740ac888503fe 0x96430285470dd2 0x139c0df81d70cc6) (w 0xda20dfc5bf074a 0x13cc26787bd039e 0x1b6c335812b0026 0x8f413f81590312)) (q (w 0xe3433f870f09e2 0x13d40df84b903da 0x125427385bf074a 0xc641c98486837f) (w 0x73c3608522839f 0x11ac08385310666 0xc4421683710256 0xcec29981590312))) (q (q (w 0x14bc1d2823d072a 0xf5c1c6867f0e1e 0xfa428185bf07b2 0x9ac36641cf837e) (w 0xaf429881d786e6 0xe9429981590592 0x198c15786e90a2e 0xfa428185bf0a46)) (q (w 0x3820f6c1cf037e 0xb843b482d300f6 0x6940948713011e 0x4ac00985470dce) (w 0xe940ae81890cc6 0x1c5c24386050a2e 0x73c2df874f03da 0x1ee0df83e90a06))))))) (q (q (q (q (q (q (w 0x11c03d881102c9 0x10b428b84870e2e 0x73c281874f0c0a 0xe8203dc1bf07d2) (w 0x148a070c04300a6 0x1ac421141658d86 0x1240778896837f 0x1be40ca812b0846)) (q (w 0xc5c23e846309d2 0xd841ae86e900f6 0x139c03d830f0b22 0x1ec19483888093) (w 0xc3c03d40498092 0x62432d812a839f 0x123c28985910dd2 0x32c18b83e70a42))) (q (q (w 0xf9c23a848f01e2 0x16433a840a83db 0x3427f84fb0b52 0xcec1ac80070016) (w 0x1c3c33f83890b22 0xe4418b83150652 0x12403d81ed06da 0xd6c0f14049839e)) (q (w 0x1ee257860080b3 0x1d720e7c2090be5 0x156428641ed878a 0x98407b84ec84b3) (w 0x9fe152829084f7 0x20340c4854d0951 0xe5406a87470852 0xd6c0f1804909d2)))) (q (q (q (w 0x78c407885b039a 0x9c43741e386b6 0x62409587b50092 0x5641d2833b06e2) (w 0x174c10a4291871a 0x71c43780790762 0x1c5c01882030352 0x8f413a866f0b22)) (q (w 0x1ed41d28049078a 0x4f40ca817d0522 0xcec1b881890256 0x3c1c68159074a) (w 0x1b12018c38906c2 0xc427884f50796 0x624024812b0f6a 0x5641d2833b06e2))) (q (q (w 0xe940f64031871a 0x4c203cc13d0dca 0x4ac3da80270092 0x6241c4803100f2) (w 0x5641d2833b06e2 0xc403c866b071a 0xe340c481590712 0x19ac0984027874a)) (q (w 0x624024812b0f6a 0xe340ac833b06e2 0xc61d28319077a 0x162203cc3c50d09) (w 0x1e40d482030cde 0xe9401380050062 0xe241b0838d02b2 0xc602483e2804f))))) (q (q (q (q (w 0xf8a013c1e3004d 0x3400580070f22 0x15641e68509076e 0xc6427f83a50a1e) (w 0x78c024802700f3 0x18140248078804f 0x198a013c1e3004e 0x1ed401840798ab2)) (q (w 0x212c39784a88263 0x19141f1813d8e5a 0x19a0e3c3a50676 0x1afc26a81c70da6) (w 0xcec09e851f0c8a 0x9c02481e3074a 0x1cc012830c80cf 0xc5c36b4073807e))) (q (q (w 0x5ae0b584e8827b 0x5e20e3c14b084d 0x1e941a641e3830a 0x1c3421b41ed833e) (w 0x3ac090811f0832 0x9d61c3874a842b 0x6240ba834b0715 0x84038429182a6)) (q (w 0x13fc03f42af80ae 0x744110802c857b 0x8860c780eb057a 0x13aa161c0f70909) (w 0xb0e07582c30dc6 0x1b8a110c2210896 0xafc039430d81d6 0x3ac27f801300e7)))) (q (q (q (w 0x204c161844b0442 0x8860ca830d09d6 0x10ac29180fd0909 0x121215fc30f0442) (w 0x10ac15f846901de 0xe9433542218442 0xa441b842bf82b2 0xdec0958529028e)) (q (w 0xa4628a85db0706 0x112a0d6c1ad0561 0x145418b80130d06 0x13041ec8221035a) (w 0xbfa0d6c48502c2 0xf641108323054a 0x6b409585710366 0xee42dd41ad8a46))) (q (q (w 0xf2417d844a8563 0xac410b81cd03a6 0x15c41ec8221035a 0x64c3a341ad8982) (w 0x6b427585710366 0x74e15e802c835b 0x5f42b887470365 0x6ce1f181ad835a)) (q (w 0x1ad2158c11f0025 0x1b8a15ec52b035a 0x4dc41f42c3823a 0x53c335802c85ff) (w 0x10aa186c33d005a 0x6b441443338c32 0x14a42ab81d30956 0x74c25581b306fa)))))) (q (q (q (q (q (w 0x720d9c52b079a 0xe04293830d03a6 0xaf60e984ab057a 0x13ac2cf82210d45) (w 0xa0415e835b0366 0x149c1c085e88367 0x74c25581ad0366 0x6ce1408048835b)) (q (w 0xac40f841ad835a 0x13fc03f85c50e0e 0xcca0e9c7c1005a 0x88427f86a30e9e) (w 0xe94255852d0b3e 0x6b426084ff00fe 0x74c2758049005a 0x6b607580e4805b))) (q (q (w 0x11820c5c18b0025 0xf8a0e9c4590c76 0x1fb2158c0490b4e 0xaf63ac8185028e) (w 0x7a186c69900cd 0x7c32143338762 0x5de05181768683 0xf3432783d70645)) (q (w 0xf5c16583cd041e 0x1022107c4070a66 0x105419d855505fe 0x1b940a983710b62) (w 0x15cc1078153093e 0x56c2eb420f90da 0x83c20385330026 0x54c1b7866a82b7)))) (q (q (q (w 0x56e436857302b6 0x8f2041c0831135 0x2ee05d80bf04ca 0x153205fc3cd02b5) (w 0x1e24030415b87ae 0x86c3ac81590322 0xfea030c1bd002a 0x6240ba420f81ce)) (q (w 0x100c1bc825884cb 0xd2e02486bc8597 0x83a1a6c739094d 0x10c18b858d0372) (w 0xd2e1a5840a841f 0x23c10780650e72 0x100c1998409067e 0x1e441c0834c80cb))) (q (q (w 0x1842ec840300ca 0x8bc19f81c1033e 0x129a030c19d001e 0x100c3c883810abe) (w 0x2fc1cb858680cb 0x1772107c409062a 0x187418c80f90e26 0x83c2c680130166)) (q (w 0xfec047819907fa 0x17640cf84030666 0x2ce0ce81c1001e 0x2cc39c81e30695) (w 0x1764201833300ca 0x67c204833f0382 0x1840ce800f045e 0x184145873c80c3))))) (q (q (q (q (w 0x3740924065837a 0x5640ae820300d6 0x64410d406d80da 0x1e1c10e406d80da) (w 0x90c18d40b39092 0x189c0d240dd84fa 0x1b4059812901ba 0xd54036c33b0da6)) (q (w 0x1de40e0819f04c6 0x97400d80110162 0x184054808b037a 0xd7c03640b3833a) (w 0x1de40cf80b30792 0x6f412e80110162 0x67403080a90116 0x4417c87e28023))) (q (q (w 0x6f403080070476 0x18400385908023 0x9ec243406d8022 0x217a045c261089a) (w 0x67c03080b1077a 0x3762ef852e8167 0x2cc092c7c10091 0xc6c19d82728167)) (q (w 0x2c40cf80b30022 0x194095806d00c2 0xe6c33780d880cb 0x2ce071848480db) (w 0x1941ab806d0679 0x7040ce819f0022 0x46030801b000e 0xf8c00dc3b3003d)))) (q (q (q (w 0xccc1c0803080c3 0x1fc244812b017e 0x67c3e087490cfe 0xc2032c0110016) (w 0x1fc2036c0bf0f82 0x11bc278842f01e2 0x57c0ca806d0666 0x31c01780d70256)) (q (w 0x2c0a6887300fe 0x194008819f0f82 0x441fb812b0f6a 0x67c19e83530382) (w 0x1a6442d402f8382 0xdc41b9833b04ee 0x2c0cf802f02ae 0xd5a008c1bd0022))) (q (q (w 0x1c5a017c24f05be 0xa02032c0eb00d2 0x79c2d64069833e 0x1a42d6406d80d2) (w 0x10c170816481af 0x18843a98287069e 0xc0401480850ef6 0x21ec3c181230b12)) (q (w 0xe9c42881a50626 0x113407581590b5e 0x804376848703ca 0x35c03482bd03fe) (w 0x35e336802980da 0xa606b83e50051 0x56401485131039 0x4ac036806903fe)))))))) (q (q (q (q (q (q (q (w 0xc640554029857a 0x165c1f2832080d3 0x1d640f2806905d2 0x61418f406d874e) (w 0x9fa036c06d0a26 0x1d7c0f140d784de 0x1b63ad806c8247 0x15a2091c1850245)) (q (w 0xa426c821f01d6 0x1b43ad81230086 0x1b60368487030a 0x145c04b83190a45) (w 0x19b2091c3f30a9e 0x1652094c4870b7a 0x4a20abc06d0026 0x136409585f70246))) (q (q (w 0x1b4009844d0052 0x144c1a3412382ae 0x17dc091866d07ca 0x1362036c06d0256) (w 0x48e0b483cf07ca 0x1bea094c7c10755 0xbec1e4415780ba 0xf9421a415f83d2)) (q (w 0x1f642a04165885a 0x171c075860882d3 0xc5428a8483043e 0x64c0368317073e) (w 0x4600881c88383 0x17140c9832d0719 0xa60e0802903c7 0x3c19f82310c59)))) (q (q (q (w 0x70a0f2c68f0383 0x51c39f40118022 0x1aa427941c390da 0x14c20f3c453018e) (w 0x79c33686ed0e82 0x122c05880a90a52 0x170c1eb868f03ca 0x2a6436873f006e)) (q (w 0xa437680530359 0x14c0b3851c8163 0x56c21883df02e2 0x11c4039843082b7) (w 0x3dc07880fb08a6 0x14340ad80eb0fa6 0x31c05884f3039a 0x4bc0ac81430b86))) (q (q (w 0x4ac39f80a90c42 0x1ce245886d0386 0x1cc00c81e50389 0xdda039c86d006e) (w 0xf4403940a985ca 0x133c1e984f280e7 0x1ce03985c88163 0x118c23e80ef0845)) (q (w 0xf4440b40f78836 0xc3c41040fb863a 0xf4407d883109e6 0x3ec37681fe81f7) (w 0x12207dc5c901d6 0x1b4024415b859a 0x19e3e0806682e3 0x6ea094c1290091))))) (q (q (q (q (w 0x1c16541ad8706 0x5c60b8856c8377 0x1d4a06ac05901a9 0x40407641c3800a) (w 0x7963e0830c8203 0x9120f3c0f90c49 0x2ac062420f87b6 0x52c2bf86a08157)) (q (w 0x6ee00581ba818b 0x20ba10ec3d10a19 0x3ec15c42438152 0x83403982550b92) (w 0x9161e8847081f7 0x3ec127c0690059 0x1bb212ac07310da 0x854234425d822a))) (q (q (w 0x3ac35d83150236 0x856014806d0f1e 0x1ce039819f0b91 0x3ac18a862b0855) (w 0x1064065811f082e 0xa410a80470236 0x171403681210f1e 0x1b637880108053)) (q (w 0x46e24483b70909 0x6241c6877306e5 0x1f4a062c14b018a 0x137a10ac0eb0b3a) (w 0xf7c10780d30e4a 0x4ac0c4837b0a1a 0xe0c09582150706 0x135210ac84706f6)))) (q (q (q (w 0x712131c48301a6 0x9ce01485a1059e 0x4ac31f87110ad1 0x1674009810c84ef) (w 0x121a13dc0eb0bf2 0x1a405f427d8fbe 0x744014802c84ff 0x13b4083842c83a3)) (q (w 0x2fa06dc0db08d6 0x843294107874a 0x12042c8428180ae 0xcec1d286f8850f) (w 0x212c396812b0076 0x13fa145c3170616 0x19d403342b9862a 0x143c28682b90a12))) (q (q (w 0x64401842b986b2 0xd842c842bd8036 0xae61d280d50572 0x8bc2c8835f0f2d) (w 0xe940ac82b906e6 0x33405f83068573 0x1ab42a042cb88e6 0xb360c2872f0092)) (q (w 0x10cc135837302d1 0xb3425982bd0596 0x6c05f815902fa 0xe9419d828b061e) (w 0xaf600d803082d3 0x138415e80290cd5 0x2fc0ac828b02d2 0x117a06ac0d5074a)))))) (q (q (q (q (q (w 0x5a618786330782 0x10dc080862308b1 0xae40b4815f061e 0x11ea080c0d50c66) (w 0xc1406380cb0406 0xe9405f81590592 0x7fc16486b682bf 0xc3c0ac815f08c2)) (q (w 0x4041d2801b017e 0x88410b40d581aa 0xb401484eb0092 0x5f406a83c9039a) (w 0xb1206ac3150572 0x406359863b04ae 0x10c035815d00e1 0x1c6195832900d7))) (q (q (w 0x7e4135814306e5 0x33410483070f3a 0x116423d847d07fe 0x95c34e80e882bb) (w 0xe8c3e7827104da 0x119c23081d30b22 0xc5c236845b08ca 0x57e18a81d1061e)) (q (w 0x133c05081010b21 0x139c277849509d2 0x57c06580f101d2 0x744038815d07f2) (w 0x1c61878315062e 0x3a61a283310075 0x13c40438359076e 0xc5c09e828b0156)))) (q (q (q (w 0xcac194830b061e 0x164418a84eb064e 0x2fc2c0408789ce 0x32c20284f3010e) (w 0xc5c23184eb09d2 0x1642043c30f062a 0xca418784650c52 0xa3428f4101862e)) (q (w 0xc1418386bb0592 0x11c20b4c0cb01e2 0x5a4233810106f6 0xc5c05f801b07c6) (w 0x1a0422f4101861e 0xf8c1dd86710c6a 0x11c4122859106f6 0xc5418b846508ce))) (q (q (w 0x1aea0b4c049061e 0x3a2035c0f100d6 0x19c423783590482 0x164409e828b0156) (w 0x1ac232846702d2 0xc3c18a83170202 0xc9c19583290616 0x5a603880870092)) (q (w 0x21c0b4806b08d1 0xcac194830f062a 0xd64074406b80e2 0x2ac35584890236) (w 0xca4185830f027a 0x121424083270656 0xc5c2e78287062a 0x83424983e2810f))))) (q (q (q (q (w 0xc5418b85cf010e 0x63c40340878092 0x2fc00d83e30d3e 0x12142418287010e) (w 0xc5418b807100d6 0x7ba035c0490652 0x3540ac80750e7e 0x21e347887a80e3)) (q (w 0x20e101808303fd 0x103a01ac0350aa9 0x2c00684fb0c3e 0x1a0420f40ab800e) (w 0xedc1dd86a5085e 0x62409540d58856 0xc5c35d871101d3 0x4f6035830f01ee))) (q (q (w 0xcac080807102bd 0xc542348049064e 0x1ac20c804708c6 0x4f4187831708ce) (w 0x6f415f81ee80d7 0x5643724071810e 0x57403a80710f86 0xcac187831700d6)) (q (w 0xca41c6406b864e 0x7ba035c06b00e3 0x139c2c84075874a 0xc3c2328590810f) (w 0x4f626985908203 0x32c012861f0841 0x118426a847b027a 0x4f6035830f062e)))) (q (q (q (w 0x15a43f7828d07c5 0x12418a861f01aa 0x9418787cf07aa 0x7dc1c740d580d6) (w 0xc5c06a84670852 0x99c0248329061e 0xc5c0ae806b004a 0x143206ac13d061e)) (q (w 0x8cc3e7803b009e 0xc2c18b859109f6 0xee09e80d5061e 0x11f40438025037d) (w 0x1f3c01d846309d2 0x1ac1878317027a 0x21c07881008077 0xc3c07b8025050e))) (q (q (w 0xe940f78640810f 0x127c09540d58382 0x223c34983830a1a 0x1a1c06a801b0812) (w 0x13fc27d80d90402 0x842c8800b001a 0xcac1878315062e 0x21c01d8049064e)) (q (w 0xc5c055402180d6 0x164414381010196 0x8603580870042 0x3c372815900e1) (w 0xec01082370046 0x2d2038c06b010e 0xc9c05d83c90f36 0x240a6808d04ce))))))) (q (q (q (q (q (q (w 0xc2c19582370046 0xec010830f062a 0x1e6a010c06b010e 0x1ac043803b03d2) (w 0x8c03a866a8047 0xec038814d0042 0x860f1806b010e 0x840f180ed07d9)) (q (w 0xe6c2384023861e 0x31c06584670d26 0xef201dc01b01c6 0xa441f182fd0cfe) (w 0xc5418b80230076 0x78c07680490652 0x8e05f830f0042 0x32c04982570581))) (q (q (w 0x1454295844b0b22 0x13fc23485250932 0xc3c0108315062e 0x18a4229403b8046) (w 0x111c22485910d26 0x8c01d801b012e 0x1240108329062e 0x18a43ed402383c6)) (q (w 0xc5c01182870d96 0x78c0248329062a 0x57420088628047 0x12141878049075a) (w 0xc5c2e781e3062a 0xec1d2848e8077 0xdec3b2403b8046 0x874286862d074a)))) (q (q (q (w 0x124119823109f6 0x1c603f812a80d7 0x148203ac0ed0e26 0x96c03a84e90eda) (w 0xca426d83a5033e 0x1004035830f01da 0x840f180230076 0x7b203ac317062a)) (q (w 0xce201bc56f006e 0x164419480750c26 0xc5c0f1840100d6 0x1ea035c3150046) (w 0x1ac0e683a5006e 0x8c18a81e30042 0x6240ca82768047 0x3b41948317071a))) (q (q (w 0xc3c01d802103c6 0x14c1d740218046 0xf4401840238086 0x440e8403189e6) (w 0xdc201bc01b05fa 0xee1c5838d04ea 0x54c119822f06e9 0x8f430281ca80d7)) (q (w 0x21e23b84c280eb 0xc6a046c82507c5 0x1e41c440938042 0x2ee3af81788157) (w 0xeb427b835b0879 0x13ac01483b709e2 0x5e206ac0290b16 0x34c18440d982b2))))) (q (q (q (q (w 0xa418b817081db 0x3de024876681e3 0x13ca080c4c901cd 0x3de01480b101ee) (w 0x162c07b87010255 0x52c41f40f78052 0x3dc014858b0266 0x3c6078812a81ef)) (q (w 0x17c25040f781ee 0x536099817a827b 0x162c06a80f701e2 0x1aa422940d58052) (w 0x4c2078c5290916 0xb9416c40f78052 0x57601487168263 0x2fa07bc0f70255))) (q (q (w 0x3de07b807380e6 0xce407b84ad0779 0xf1400840f7800a 0x53407b8139087a) (w 0xcf40f9801881ef 0xc5c0098029083a 0x642b388368033 0x1cc01480490256)) (q (w 0x53c00cc14d01ee 0x1234315845481ef 0x80c06380b305b6 0x1eaa059c01305d2) (w 0x3dc059414d8052 0x4c0ae814d011e 0x92c3958317027a 0x10f41ad80190272)))) (q (q (q (w 0x2cc3ee825e8167 0x197424740198032 0x2ce296854508ae 0x641a182b50031) (w 0x141d281a88033 0xe2207bc6850032 0xa41448027078e 0x1c302831901ee)) (q (w 0x16cc2b0801281ef 0x4f60a081cd03c2 0xdcc22e81590bc5 0x1db20a6c0bf01ee) (w 0x35418b834302ba 0x53414b8003000a 0x6406a8141027a 0xc05f831700d2))) (q (q (w 0x1362002c073000a 0x2142e140d587aa 0x2160cf862d05a2 0x1f40e1815303fd) (w 0x1a40428337033e 0x44c0cf82550b86 0x140cf8069010a 0x2a40e8407d817e)) (q (w 0xc5c0e680d500d2 0x1f40a083dd038a 0x1f400287630342 0x79c2d94113817e) (w 0x3541ff8013027b 0x2fc03481d1062e 0x5040aa83728283 0x124089807304f2)))))) (q (q (q (q (q (w 0x4f2089c07d0052 0xa40248763014a 0x50206ac1d101aa 0x1f408380490df2) (w 0x9e406a41078052 0x1a4089800508ba 0x1cc083831707fe 0x82a002c07d017e)) (q (w 0x150a039c04907ca 0x93a027c4e3009e 0xed400f81ab0776 0x3560a181fa80fb) (w 0xf8a083c28900cd 0x39a089c53302b6 0x2543f2413d82ee 0xa409e84ca8283))) (q (q (w 0x1c5422a413d808a 0x3ac01484cb023e 0x115408a8212829b 0xa42658713012a) (w 0x53429980eb008a 0x1234259813d0a3e 0x4562e280eb0866 0x25400f861b0431)) (q (w 0x25601484cb08aa 0xa426582eb08a9 0xb0c04a811908e6 0x2562468199022a) (w 0x10ca077c0ef0fe1 0x3be25980ef0586 0xa407781a308e5 0x45612e81fc81df)))) (q (q (q (w 0x31c08a80cb08e5 0x256246809501de 0x1232065c19702cd 0xa426580eb0282) (w 0x254065843308aa 0x2fc08885c50966 0x14ca04ac4b3003e 0x254077c15b0042)) (q (w 0x44605f8340812b 0x147a08ac3170a3d 0x131c21941198196 0x1384259848d0232) (w 0x190c0108533012a 0x2fc00f80ef0966 0x3be1a084b2812b 0x2e200fc01f0225))) (q (q (w 0x12407741138092 0x25408940ef812a 0x147c1c181128233 0x25405f84b310e2) (w 0x4f6087855a8227 0x151433f82ab03c9 0x143c1c0853d027a 0x13d422a80490966)) (q (w 0x147c0898433012a 0x141f784ca827b 0x12428f813d0232 0x44c2198455021e) (w 0x43e259809509ea 0x25402481110965 0x3bc08a4095821e 0x25429980ef817e))))) (q (q (q (q (w 0x2540778012812b 0x10c072848c812b 0x12340bb80e281df 0x1e2087c1350996) (w 0x43c0bc40798dd2 0x1e4401870501de 0x252077c095071a 0x2e4077810f8312)) (q (w 0x7a05cc0bf0366 0x2024239401f8042 0x3fc079845509ea 0x7a077c09501f2) (w 0x34c270401f817e 0x44606381590406 0xdfc0a5803b0a79 0xee04a851f1006))) (q (q (w 0x444069872509c1 0x3bc05c80950a1e 0x7c01d83170a66 0xe3200fc48d021e) (w 0x4dc3cc403b80f2 0x25609a826480f3 0x1e1401481890945 0x2e601484a3026a)) (q (w 0x2342b1829b0719 0x2e419e886d0092 0xa52046c0290946 0x2e427984e904de) (w 0xa42518563047e 0x2341f085b70492 0xcf409a804302e6 0xadc01484a30172)))) (q (q (q (w 0x23601484a3026a 0xa400780a503e5 0x128c046809481df 0x294080408d8052) (w 0x162c0d085a1011e 0x128c02f805d08fa 0xca02fc08d0052 0x5600a80630312)) (q (w 0x2c4034869709d5 0x209402480150c42 0x234211805f0172 0xa427b84a3026a) (w 0x17e0c48746802b 0x5601484a3002a 0x54031c0d90b99 0x5601484a3026a))) (q (q (w 0x4d400a804300c5 0x128a00ac0290946 0x25600a8029030e 0x168438183a501dd) (w 0xcc046858b0342 0x2542e5813509ce 0x5601484a3002a 0x7a019c0cd08c5)) (q (w 0x4d4008408d80d2 0x2c62be844c812b 0x2e61f287c108ad 0x120206cc0210985) (w 0x3ac39880c70c9a 0x87c1778029097a 0x3be0c28029005a 0x80205cc0b90899))))))))) (q (q (q (q (q (q (q (q (w 0x21b416486610d6e 0x7c00d866b029e 0x1dc200dc029005a 0x4060148159074a) (w 0xa410f82bf0825 0xb41218086821f 0x7342e280eb0042 0x21e01481eb0ae2)) (q (w 0x2a42618839090d 0x21c06382010332 0x15c40e68021005a 0x123a043c02903d6) (w 0x7ac04384cd055a 0x3bc014812b005a 0x1c1c2e2811d01d6 0x86c0c88786810f))) (q (q (w 0x404101810f0042 0x7c200dc01b010e 0xa4043801b0f82 0x21e3e081228037) (w 0x3be03980210a61 0x21e0b080870091 0x148434682930a7d 0x43e2e280488203)) (q (w 0xa400d80690cd5 0x11ea088c1430092 0x48422084210282 0x4443e48087023e) (w 0x3bc0a280490052 0x122043c10f01d6 0x1cc29840b98172 0x3be0be816c80e7)))) (q (q (q (w 0x1712087c7c701cd 0x1f04014870702a2 0xc64086810e8223 0x5840b280450026) (w 0x1f042de81290052 0x12406580210092 0x144a022c0210252 0x16f2065c50307ca)) (q (w 0x21c077410d80a6 0x1243e08045021a 0xf6c06b838c810f 0x21c02487c1021a) (w 0x116010804500e6 0x502039c3a5003d 0x4c05c408781ea 0x17040b085bd010e))) (q (q (w 0xec0cb81650052 0x11401081250092 0x634065881c808b 0x8402480450256) (w 0xf8c022c0490f82 0x21e02287268093 0x13c205cc0210f6d 0x16641db8171002a)) (q (w 0x152c25c40cb89d6 0xc43c5837d002a 0x13ac231847d09e6 0xc603480cb09da) (w 0x13b4065c0450641 0xe9427b40d78172 0x13b427580d705ca 0x1832034c02100d2))))) (q (q (q (q (w 0xc6a06bc31d04f6 0x5e2077c01300b6 0x16e400f40f58fea 0x43e19b801e821b) (w 0x7a089c3910679 0x11410b4115873a 0x47602283248233 0xc8a090c045077d)) (q (w 0x67c00f4123808a 0x4a60d0801e824b 0xcea09bc3910829 0x188400f413d8722) (w 0x516022862e8283 0x17c20a6c73f003d 0x1144264151808a 0x5761c882fc82b7))) (q (q (w 0xef20afc3910cd5 0x1140b741658722 0x326064801e82d3 0x180a0b6c3910c89) (w 0x114084416f8722 0x40e1c881028213 0x7a0b9c0450e51 0x1142bd41778cf6)) (q (w 0x63630b801e82f7 0x12c20c8c045111d 0x11435a4197808a 0x68602287ac833f) (w 0x1161c8804500c1 0xb4a030c391017d 0x70400f40bf8722 0x6a62e1801e8347)))) (q (q (q (w 0xda0d9c39110d9 0xe4405940378722 0x216042801e8167 0x7a018c031003d) (w 0x222c211401f80d2 0x6f61d8804880d3 0x1220dfc72d0091 0x20b402441c1876a)) (q (w 0x72e15281228387 0x74e26a837b09bd 0x4aa0f1c7eb0091 0x1f402441e786fa) (w 0x7b6159804883d7 0x57a0f9c2e30195 0x4140f9415f828e 0xbdc21f82f30986))) (q (q (w 0xacc0cf410588be 0x642082c1050206 0x416082802d0566 0x3ce23c80f301b1) (w 0x842a9818b0971 0x62c079845e8317 0x11e407c80d881e7 0x362079c0f3087e)) (q (w 0x3cc20f847901fa 0x3ce010850281b3 0x8441885ef0091 0x20740c4815906e2) (w 0xbc41c240f381e6 0xbc427940f98eae 0x3e4024837d0a86 0x4ac1b8866f01b6)))))) (q (q (q (q (q (w 0x64c0c481590c26 0x1cc40e8605032a 0x1cc207ec0f3063a 0xc4c0c4857901be) (w 0x8b411c818d0dfe 0x3e402440df800e 0xd741c3866f01b6 0x45c095801d0fd6)) (q (w 0x3f40ca81930312 0x3cc18e80df103a 0x2342b8401d80e6 0x1a200ec073003a) (w 0x2a43b5816b0552 0x16943b6406985ca 0x122034c06909da 0x4041c1810f01f6))) (q (q (w 0xf0c03340db8a42 0x37e396838b0512 0x171438b8021035d 0x232079c0eb0042) (w 0x6e428140fb8dc2 0x1e003800b001a 0x122079c0fb01e5 0x18400680590376)) (q (w 0xe5438b410180e6 0x3cc3e0807d0202 0x6243d740f38042 0x45c0df41018e8e) (w 0x1f433f810f827a 0x19c144807300c2 0x1cc030810e8317 0x1dca087c0670512)))) (q (q (q (w 0x19cc09f813b0006 0x40433781890226 0x62c08780590e8e 0x1f40d580670512) (w 0x32c281400380e6 0xc4400182e30d32 0x1b72001c0f30042 0xc37040598dce)) (q (w 0xb40ea80a8821f 0x6ac13f88310eae 0xc3c03e80490153 0xc37c812b0f6a) (w 0x1be409587b5010e 0x4aa043c00300fa 0xa94302811501b6 0x184c02c802d0312))) (q (q (w 0x19bc04685eb1022 0x18140f140598a26 0x7206dc2370c26 0x7608781ab0466) (w 0x19bc40880db01d1 0x21c02c80a9003a 0xc3c001807d0356 0x20640e1401d821e)) (q (w 0xe0417884f080b3 0x16602c86050092 0x16440c81ff0edd 0x1dd41c44059821a) (w 0xe040b985210c0a 0x14fc29a84350fae 0x434198811500b2 0x6240ac812b06e2))))) (q (q (q (q (w 0xec12c817d032a 0x1f40d5801d06ca 0x43c187800301e6 0xcbc18940038222) (w 0x1fda00ec239071a 0x1c1c0f8811f034a 0x17140c987c1003a 0x16600181ab003b)) (q (w 0x624043c1e70091 0x36e0a488008153 0x7aa086c147002d 0x1ed4038410f80c2) (w 0x1c626e85090da6 0x624397810d0e35 0x43c03883810256 0x37a038c13d0356))) (q (q (w 0x4ac0c486f90e5e 0x73c27840df8702 0xc06f85e708de 0x43c038813d00b2) (w 0x2ac15d81a480e3 0x4041ad867f0226 0x5ac09085208157 0x1c405586e081bf)) (q (w 0x482038c1ab0006 0x33423a40ab83aa 0x3cc0e540cd8156 0x2ac2764101871a) (w 0xe2c1ac81010a6a 0x1c4039805900fa 0x37c034804e8203 0x13e1c4835903ea)))) (q (q (q (w 0x10c018857701e1 0x3f41a482a30026 0x5f4079807d009e 0x1640c4812b032a) (w 0xb41c482830db6 0x1cc1428363011a 0xc4c11c8071034a 0xc60d580030202)) (q (w 0xd6401880cd0065 0x1cc02c807d0712 0xc189828500e2 0x2ac054867c8063) (w 0xce27184df0b92 0xd640f380ab0a85 0x1fc07c83890092 0xcc1898239050a))) (q (q (w 0x16400180f300fa 0x1b6c18940338062 0x21a019c0030066 0xc4c36d84f30eae) (w 0xcc27384cf00fe 0xc402c800300fa 0xe010807100e6 0x1cb4284840d00e9)) (q (w 0xc629d81e70312 0xb2019c2a50239 0x12f41d9810305ea 0x19ba027c06103da) (w 0x13c082823b097a 0x560b88014809f 0x13da02cc06b0f25 0xc26140698aa2))))))) (q (q (q (q (q (q (w 0x664100406b8052 0x6b423f40719072 0x129203ac227044a 0x89c076407d835a) (w 0x894098407f8452 0xf5403f40878452 0xa24049407f88fe 0x1418440a9811a)) (q (w 0x6a406380a909f2 0xc25d8229044e 0x2a403f84d08153 0x8a4115839880ff) (w 0x18403f40a980fe 0x144417684448157 0xb6404382e305ce 0x12ec114822509fa))) (q (q (w 0x1cba043c3e10006 0xde4285807f027a 0x3362838381094a 0x141c05581bd00fd) (w 0xb7422240ab819a 0x11fc28082250026 0x13f403f83b302c2 0x1d603a84f90632)) (q (w 0x4d41d483530a21 0x12ec03f83650226 0x2ac03a84a50006 0x173404781b0819b) (w 0xdac0cc81430b42 0x8ac11380cd0152 0xa4272847f01fe 0x2ac28080030976)))) (q (q (q (w 0x21a054c075094a 0x2a41bd84f90492 0x140403f83650226 0x2ac03a84a5026a) (w 0xc0a054c0030976 0xf8403f82290456 0x88c0aa8252819b 0x23c0438735015e)) (q (w 0x11fc07f80cd0b42 0x12ec280802909ca 0x2ac03a84a50006 0x1092043c0a90a16) (w 0x11c054c0430caa 0x13f418c84f9052a 0x89c11280490766 0x12ec09a847f00fe))) (q (q (w 0x2ac03a84a50006 0xaa40544047810e 0x89c112828f052a 0x13e41ef8501026a) (w 0x12ec02380ab000a 0x1427c807d0006 0x89c112847f008e 0xe01080030976)) (q (w 0x11e02680d101c9 0x13600180910f29 0x1b8203ac08d0635 0x84009407d8e8e) (w 0x21e010808a80ff 0x2a604781c904b5 0x31404d829f0d41 0x31c398409b8296))))) (q (q (q (q (w 0xc00040ab8c9a 0x2be00183ea8003 0x8d2025c0030095 0x6640db40038006) (w 0x37e0fa81d0819b 0x742076c49103a1 0xa40b840f18522 0x56014801481e7)) (q (w 0x852046c08d0191 0xedc02440c98512 0x3f60b2804881f3 0xb207fc3170f6d) (w 0x1840de4045808a 0x40e2ca808a8203 0x4aa05bc0b7063a 0x15c12341058702))) (q (q (w 0xabc01e81b880af 0x42c13080eb00de 0x15e18e871700ae 0x48c24182a90d35) (w 0x1d4418a84870632 0x43e09e81168217 0x72c31c41118e5a 0xc6418a80750222)) (q (w 0x1dca08ac1890223 0x1b4c33f8203026e 0x1fac4258159027e 0xc6403a81150256) (w 0x1bca08ac111062a 0xe0c0744117818e 0x47618c826301d3 0x47410781f300cd)))) (q (q (q (w 0x44608a811104fe 0x145c1c180c50255 0xc640888115908e 0xc6408a4111862a) (w 0x17ac3884115862a 0x212c36880e508ce 0x7d41c1826309f6 0x12fc0cd8610823b)) (q (w 0x17f4290811d002a 0x4c1c1884b0892 0x1d40c4811d8256 0xf8408583150632) (w 0x1d208fc1150222 0x2ea08ec3e1023a 0x47c08e84e90ad6 0xc540858111022a))) (q (q (w 0x5e205dc0290632 0x3240878135096a 0x47c08e80750176 0xc540858111022a) (w 0x2ee08580d30632 0x43e20887bf03f5 0x42c13f80d3041d 0x43c2744121822a)) (q (w 0x43e25f819b0a42 0x5d40e6812f0369 0x66c0fd81430436 0x34c09084bf021e) (w 0x1d408f811d0176 0x42c13f83150632 0x2ee08a811107c2 0xbbc0b5817b09d1)))))) (q (q (q (q (q (w 0x9a408884fb028e 0x6ac18c82d50176 0x4760a38592821f 0x474396813d0e6d) (w 0xc6403a810f097e 0xb5405d8269062a 0x4ac03e884a821f 0xc5418c8075021e)) (q (w 0xe0c02c812a80fb 0xc5403e810b0192 0x16406281d280b3 0xc6403e83830256) (w 0x3a426a40598176 0x9fc08b820e80fb 0x45405d805900fa 0x62402c407d8632))) (q (q (w 0x2ee0f0837680b3 0x16400984490bfa 0x148408a83e1062a 0x1f401484e90222) (w 0xcd422440c58632 0x31425f80590026 0xc5418c807d0a42 0x12202cc1150222)) (q (w 0x624408407d84fe 0xbc1e286fc818b 0x5bc089824d0b06 0x5b41da84bf026a) (w 0xbe18a831900ea 0x52c2e6803506e5 0xed425f802f0632 0xc6418a807502da)))) (q (q (q (w 0xbe02c827f0092 0x5fc09681dd0231 0x5a424b8519040e 0x135402483b5097e) (w 0x9fc02c80130892 0x145c017812b00ea 0x18e201ac3150632 0xd408440c982fa)) (q (w 0x125c04780910096 0x1241da84bf02d2 0x4c22484d504c6 0x145c03a827f00b2) (w 0x4ac08583150632 0x42c13180e3005e 0x42c26a85690632 0x73403640358632))) (q (q (w 0x5a401a80590232 0xc6428b802f0256 0xb5c0644035862a 0x145c0b484fb0302) (w 0x4ac01a83150632 0x13ec1ca4035805e 0x4ac18c80350e22 0x40428d4035805e)) (q (w 0xc6402c8075006a 0x206c2904035862a 0x1d40b4803502de 0x4ac28b805904fe) (w 0xbe18c8315005e 0x1d401781c1097d 0x16413f83150632 0xd602c807c805f))))) (q (q (q (q (w 0xc023804d01c5 0xbc0658123054e 0x14407340478216 0x344067804d0002) (w 0xa9c001810b008e 0x6065802f0246 0x424d867f0939 0xea41d88123054a)) (q (w 0xc5418c8075006a 0xe0e5867e8003 0x4609a80110ff1 0x11e18a831900ea) (w 0x12e188869508d9 0x14e4282810b05ea 0x1d400080350752 0x8f2026c3150632))) (q (q (w 0x1341e4835f0096 0x42c023812b00a6 0xea429c8505005e 0xed426283b10a6e) (w 0xc6403a8001006a 0x3043a3404b862a 0x14dc1d48539002a 0xd41da84c50762)) (q (w 0xc5418c80750002 0x11a000c04b039a 0xd618a801303d2 0x2fa023c10108a1) (w 0xbdc12882e10102 0x2b40f485610b0a 0x1d400180470026 0x402c83150632)))) (q (q (q (w 0x11e06984ce8007 0x10fa001c00301f5 0x63c1c6404b8382 0xc0258013083e) (w 0x1d413f80590002 0xaa415283150632 0x1d40e0802f0246 0x16413f83150632)) (q (w 0x14bc09a80f48003 0x1640e084c30762 0xc6403a827f0216 0x16402483150002) (w 0x61c3d8400384fe 0x42c01784d90006 0x4aa001c3150002 0xbc26c80030daa))) (q (q (w 0x14ba001c3150002 0x60421688ab0202 0x13b402c831900ea 0x12e18a80010052) (w 0x140c02587250255 0x12e0018001062a 0x1d402581450a69 0xc5400080590632)) (q (w 0x163408986ea8097 0x14bc1018875029e 0x814024819d0762 0x16413f831900ea) (w 0x408583150bc2 0x4aa026c003018e 0xc063804d0e62 0x12e08580e50096)))))))) (q (q (q (q (q (q (w 0x4d413780dd06d5 0x50c0a981790a62 0x10c02980230256 0x9fc18c80750096) (w 0x401780590216 0x130a011c003062a 0x1d401180438382 0x16413f83150632)) (q (w 0x13407240238002 0x9f422687150986 0x42c18c812b0026 0x5f418a8001005e) (w 0x1524379404b8046 0xec4297813501c2 0x9fc18c80750092 0xc01780590216))) (q (q (w 0xc54000804b0046 0x1d402c80010086 0x613f83150632 0x9fc024803b108d) (w 0x14d2001c3150632 0xea429784c3006a 0x408183b1076a 0x8e18c831500ea)) (q (w 0xbe0c381850e2d 0x8c00180358026 0xe18a80010206 0x1c5c0dc81870501) (w 0x8e00980eb0f6e 0xee075802f043d 0xd600083150069 0xec38b803f0f6d)))) (q (q (q (w 0x10e18a80010026 0x29c05e80250cdd 0x10c38b8089006a 0x1edc011800d01d6) (w 0x400180130076 0x9411e400d862a 0x15402b8065050a 0x340058009007a)) (q (w 0xec3db8717006a 0xc5400980030002 0xc5406b808a8013 0x600480030002) (w 0x6a001c05b038d 0x64422540098002 0x159421c400b8002 0xb42d58094801b))) (q (q (w 0x8e00084ff03a2 0x7441cd80ed0071 0x41c18d40258002 0xd600082e305d2) (w 0x9409580230e11 0xb407880f70efa 0x5740cf40238002 0x8401a40258002)) (q (w 0x40658522806b 0xd400080b28073 0x65c152876c807b 0xe40d0803c8087) (w 0x17b4243403d806a 0xe4000815d007a 0x11c3154039806a 0x121c04b8780807b))))) (q (q (q (q (w 0x401c8221016e 0x23c3534039806a 0x640bb8469013e 0x13fc0148075090a) (w 0xe400081d1024a 0xa41d68068808f 0x140248047012e 0xac2025c03900ea)) (q (w 0x5dc23a404d8002 0x21411983ad013e 0x25c02580190092 0x403a8005009a) (w 0x11e02380290072 0x1a2019c0330ed9 0x12e24780970052 0x12c026c01902ed))) (q (q (w 0x123c04b809f08ea 0x144c000852d00ea 0xa401e847c8097 0x10a01ec00103a2) (w 0x40e8804383c2 0xf601c804b007a 0x14601480bb09d5 0x142029c1e102a1)) (q (w 0x10e00083e10086 0x4ac0a681530f15 0xf402180f3002a 0xe4023804b0052) (w 0x14c2914015806a 0x5427685350002 0x56014808b0052 0x136201cc0350195)))) (q (q (q (w 0xb426180990186 0x1b24038403d8002 0x130c0ec803d090e 0x5401680390a6a) (w 0xf605b80158002 0x5401e806b0115 0xb6c22540158042 0xf600a80350002)) (q (w 0x38c06380cd0401 0x1104026843f00f6 0xeb4223803d0a9e 0x10dc000844b08ae) (w 0xfc201ec015013e 0x1142021c43b089e 0x187409c8133020a 0x12402180af0056))) (q (q (w 0x76c05481c50252 0xeb421d81cd03be 0x27412d808f08ae 0x5422584390142) (w 0xd437080330002 0x1400a844308ae 0xc6c01e800104b6 0x110c000844d0162)) (q (w 0xae01080150872 0x112a019c0010635 0x1104014843f001a 0x54000802b0036) (w 0x3601580210b2a 0x401080390a45 0x3200ac19f0766 0x5600a802b80e6)))))) (q (q (q (q (q (w 0x3201cc09b0e35 0x4fc3a340238046 0xa6414b83510226 0x8a01ec67f06b6) (w 0xac00a80350cba 0x8e0008092802b 0xd418b80cb090d 0x3f200ac0150046)) (q (w 0x21c00a40238002 0x543e0800c802b 0xc6c01e800c802b 0x54005402b8002) (w 0x114c36781e48017 0x111c006800b06f2 0xd4000844b058e 0x540158451027a))) (q (q (w 0x2e010800d00e6 0x7a409a80370091 0x9400580130002 0x360308001008a) (w 0x5602d813500c5 0x96005809b0025 0x158c40a82a10ae9 0x4c09a80250226)) (q (w 0xfd425b40258016 0x57c000802d09ae 0xcc012800b0026 0x37c2b285a28057) (w 0x9400080cb006b 0xd2015c0330056 0x2ac26c82db0002 0x130c051800b0026)))) (q (q (q (w 0xac01280010a46 0x7a400840258066 0x52c0eb40118016 0x13c033402b8592) (w 0xcc0838024806b 0xa2401a80a3034e 0xcc0128011005a 0x46000800b0026)) (q (w 0x961ad8041020d 0x121c00081a10909 0xd6008848f0022 0x4c000802b0909) (w 0x92015c0110016 0x121401a802b0226 0x4600080330022 0x4c03c81830e61))) (q (q (w 0x4438b87b70016 0xcc406a8374804b 0x66c3bf839904d6 0x5406c82c901a6) (w 0x4c01286af0066 0x341f083df0016 0x4438b80010442 0x4c30a8730804b)) (q (w 0xd9c0fd402b8016 0x1abc069819b0efe 0x5432f80d90056 0x205c089837b0eee) (w 0xf7c0058013004a 0x1edc0008221001a 0x5600880070e2e 0x4c38b80030065))))) (q (q (q (w 0x59a001c0110016 0x5400185d1031e 0x4c00680110e2e 0x1cbc00940038016) (w 0x36001813d0016 0x40018165037d 0x8a008c00d0366 0x56001800d0366)) (q (w 0x4c02480310df1 0x6cc00181650016 0x1942011c001001a 0x143437c8027081a) (w 0x624011801506f2 0x34001800b0026 0x432001c0110512 0x84001400d8312))) (q (q (w 0x4319802c8007 0x117a008c0030052 0x2c25b80111012 0xfb2008c0030052) (w 0x2c00880a31012 0x40018029005a 0x4400480028023 0x1fc01080030076)) (w 0x118016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,1572979),(2,13893034107),(3,123158390112289),(4,1581243),(5,152),(6,126456388042927),(8,942111),(9,15033811097),(11,1035927981665935530),(12,963884132261617799),(13,14362878139),(14,12953501852),(15,105563586183232),(16,225),(20,1581239),(22,14362787926),(23,123157182013473),(28,1035930180621557818),(36,8188248174),(47,16711999663),(57,2039922),(58,15034073202),(59,10470252693),(65,102815746982031),(70,8338757084265414074482),(77,1925295),(92,12886179873),(98,13020553373),(109,113811266068619),(119,1008923974544007311),(123,136903090692231),(124,67077592113239),(127,113812339654689),(141,126458199466014),(148,100617327632498),(160,842273746773524594),(166,102816619511922),(171,62569069307998209798430854),(173,4058720593212671787039),(177,8264983604474263158880),(198,107214867447922),(209,6899906522572792053874),(220,7084207325725359611937),(232,14362820694),(264,136354878718105),(313,9150625515231444877462),(334,127007486042287),(347,11745411214),(383,1040445325121503367),(412,15705358563),(511,12483256350),(686,114912858226833),(710,1008886590141939808),(711,837749804301860922),(717,819735405792378934),(748,15503745190),(767,55616491349509745386061958),(770,14027448514),(793,63227757551645),(806,391843406298734618),(840,391843406298734621),(867,1704111),(868,698105774689484831),(882,12550750355),(894,1040432681274695830),(896,113811735830663),(907,123158188392481),(912,102816149790750),(920,12550791322),(934,864776896872382494),(968,8634112134683976319087),(980,1040432681274720431),(985,12550791315),(1028,106114617417881),(1066,102816082436238),(1082,12550643851),(1122,41210611658979982150685779228593750047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x202423d863308b1 0x40018029005a 0x6c00580130022 0xe01080010006) (w 0x4c001829d00e9 0x446240118016 0x17c0088003003e 0x2a008c00b0026)) (q (w 0x56c2c640158422 0x234094858f0f22 0x26c0c4833901b6 0x74400580130006) (w 0x3e4297401b8002 0x7a407b801a8047 0x44462800b002a 0x40018075003e))) (q (q (w 0x9ca008c00300e6 0x1740078129014a 0x17640018701056e 0x3e0058013026a) (w 0x1ea437e8157056d 0x176400781e901ee 0x3e0058013026a 0x560018075002a)) (q (w 0x4c26e803901f1 0x4005800503a2 0x40ad81d08037 0xc03a800f0036) (w 0x400281d10046 0x160018075001e 0x36c04681290f21 0x2c04d81890672)))) (q (q (q (w 0x3dc002801b8006 0x4c007801503d2 0x1600180750016 0x63400580c50025) (w 0x160018011000a 0x1b1a007c00300e5 0x63400580130c0a 0x157403740118006)) (q (w 0x1d40098187007e 0x1c00180b901d6 0x2c000871701de 0xb943a64005800a) (w 0x4c0628487091e 0x40e884810016 0x17c0094007800a 0x12200ac0070016))) (q (q (w 0x46c0f480f70036 0x2c00980750002 0x1d400a80110006 0xc003800507fe) (w 0x4c404801c800b 0x1600280290016 0xadc052805d0345 0x409a80190282)) (q (w 0x17fa003c0030016 0x2d442a8077024e 0xbfc37280830e62 0x1c00081ef028e) (w 0x4c001800500ea 0x1b242cd40118016 0x1cc43d987210372 0x21d40a3818905fe))))) (q (q (q (w 0xc03a8007005a 0x40058013000a 0x532007c00f0022 0x34008c1470006) (w 0x2c0098005001e 0x11ac07f8690801b 0x130c24380010a46 0x140018075000e)) (q (w 0x1e006800b0026 0x1cc40b1814705fd 0x34002800b0026 0xe003800300ea) (w 0x5c261802f0c99 0x1cc406381470022 0x140008523090e 0x34001800b0026))) (w 0x1080050012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h79 h84 h86 h94 h95 h109 h119 h120 h123 h125 h126 h128 h136
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u118 := (R u126 (R u120 (R u86 Z2794 86) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u122 := (R (R u126 (R (R (R Z3225 u94 94) u118 118) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3227 u94 94) u118 118) u125 125) 126) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R u122 (R u110 (R u98 Z2160 98) 110) 122)
  have u46 := (R u110 Z2329 110)
  have u47 := (R u111 Z2382 111)
  have u58 := (R u122 Z2965 122)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3602,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),(R Z3968 u79 79),(R u65 Z447 65)⟩,⟨Z788,(R Z2275 u106 106),Z4085,Z788⟩,⟨Z1190,(R u63 Z2824 63),Z1190,Z1190⟩⟩,⟨⟨Z172,(R (R Z1657 u95 95) u128 128),Z3902,Z172⟩,⟨Z530,(R u111 Z2002 111),Z4018,Z530⟩,⟨Z823,(R (R (R Z2458 u46 46) u47 47) u176 176),Z4112,Z823⟩,⟨Z1277,Z2958,Z1277,Z1277⟩⟩,⟨⟨(R u86 Z289 86),Z1763,Z3924,(R u86 Z289 86)⟩,⟨Z615,Z2059,Z4039,Z615⟩,⟨(R u18 Z972 18),(R u34 (R u18 Z2560 18) 34),Z4159,(R u18 Z972 18)⟩,⟨Z1381,(R (R Z3094 u58 58) u188 188),Z1381,Z1381⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1838 98),Z3945,(R Z347 u79 79)⟩,⟨(R Z718 u94 94),(R Z2220 u123 123),Z4062,(R Z718 u94 94)⟩,⟨Z1129,(R u120 Z2690 120),Z1129,Z1129⟩,⟨Z1413,(R u63 Z3241 63),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1503,Z3756,(R u65 Z28 65)⟩,⟨Z486,Z1958,(R Z3975 u79 79),Z486⟩,⟨Z792,(R (R (R u45 Z2302 45) u47 47) u173 173),Z4092,Z792⟩,⟨(R u120 (R u86 Z1212 86) 120),(R (R u120 (R (R Z2906 u118 118) u119 119) 120) u128 128),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u34 (R u1 Z1668 1) 34),Z3906,(R (R Z191 u66 66) u84 84)⟩,⟨Z546,Z2020,Z4022,Z546⟩,⟨(R Z828 u79 79),(R u111 (R u110 Z2463 110) 111),Z4119,(R Z828 u79 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 Z3019 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z310,Z1789,Z3928,Z310⟩,⟨Z621,(R u45 Z2076 45),Z4045,Z621⟩,⟨(R u86 Z1052 86),Z2623,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3122 u123 123) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z400,Z1850,Z3950,Z400⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z2233,Z4067,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨Z1145,(R Z2722 u181 181),Z1145,Z1145⟩,⟨Z1430,(R u63 Z3274 63),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1628 u31 31) u160 160),Z3823,(R u65 Z116 65)⟩,⟨Z513,(R (R Z1982 u47 47) u167 167),Z3983,Z513⟩,⟨Z797,(R u126 (R u110 Z2375 110) 126),Z4099,Z797⟩,⟨(R u86 Z1222 86),Z2912,(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1694 65) 98),Z3913,(R u65 Z231 65)⟩,⟨Z558,Z2044,Z4029,Z558⟩,⟨Z935,Z2488,Z4136,Z935⟩,⟨Z1351,(R u63 Z3029 63),Z1351,Z1351⟩⟩,⟨⟨Z318,Z1795,Z3934,Z318⟩,⟨(R u45 Z633 45),(R (R Z2112 u106 106) u109 109),Z4051,(R u45 Z633 45)⟩,⟨Z1063,(R (R Z2641 u119 119) u123 123),Z1063,Z1063⟩,⟨Z1399,(R u63 (R u45 Z3138 45) 63),Z1399,Z1399⟩⟩,⟨⟨Z404,(R u45 Z1867 45),Z3956,Z404⟩,⟨Z780,Z2254,Z4073,Z780⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R (R Z2748 u118 118) u119 119) u125 125),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3327,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1653 u94 94) u95 95),Z3896,(R u65 Z128 65)⟩,⟨Z522,(R u111 Z1989 111),Z3995,Z522⟩,⟨Z817,(R u127 (R u111 Z2425 111) 127),Z4106,Z817⟩,⟨Z1235,(R Z2938 u185 185),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1731 98),(R Z3919 u79 79),(R u65 Z238 65)⟩,⟨Z575,(R u120 Z2053 120),Z4035,Z575⟩,⟨Z963,(R (R Z2537 u81 81) u114 114),Z4149,Z963⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z3036 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨Z333,(R u98 Z1826 98),(R Z3940 u79 79),Z333⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z2191 u47 47) u171 171),Z4056,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2647,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1404,(R u63 Z3233 63),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z440 65),Z1894,(R Z3964 u79 79),(R u65 Z440 65)⟩,⟨Z784,Z2266,Z4079,Z784⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2817 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u157 157),Z3493,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z3613,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),(R u110 (R u98 Z1936 98) 110),(R Z3969 u79 79),(R u65 Z449 65)⟩,⟨Z789,(R (R (R (R u45 Z2297 45) u46 46) u47 47) u173 173),Z4086,Z789⟩,⟨Z1199,(R u63 Z2826 63),Z1199,Z1199⟩⟩,⟨⟨Z176,Z1659,Z3903,Z176⟩,⟨Z531,(R Z2007 u119 119),Z4019,Z531⟩,⟨(R Z825 u79 79),(R (R (R Z2459 u46 46) u47 47) u176 176),Z4115,(R Z825 u79 79)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨Z300,Z1779,Z3925,Z300⟩,⟨Z616,Z2064,Z4041,Z616⟩,⟨Z1023,Z2594,Z4160,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u122 Z3111 122),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1839 98),Z3946,(R Z348 u79 79)⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z2223,Z4063,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨Z1132,(R (R Z2697 u84 84) u114 114),Z1132,Z1132⟩,⟨Z1418,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1512,Z3767,(R u65 Z30 65)⟩,⟨(R (R (R Z509 u66 66) u90 90) u106 106),Z1961,(R Z3976 u79 79),(R (R (R Z509 u66 66) u90 90) u106 106)⟩,⟨Z793,(R u126 (R u110 Z2369 110) 126),Z4093,Z793⟩,⟨Z1216,(R (R u120 (R (R Z2907 u118 118) u119 119) 120) u128 128),Z1216,Z1216⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1669 1) 34),Z3907,Z194⟩,⟨Z547,(R u120 Z2040 120),Z4023,Z547⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 (R u110 Z2465 110) 111),Z4121,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1341,(R u63 Z3023 63),Z1341,Z1341⟩⟩,⟨⟨Z314,Z1791,Z3929,Z314⟩,⟨(R u45 Z622 45),(R u45 Z2077 45),Z4047,(R u45 Z622 45)⟩,⟨(R u86 Z1053 86),Z2624,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3135 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z401,Z1852,Z3952,Z401⟩,⟨Z777,Z2236,Z4068,Z777⟩,⟨(R (R Z1151 u31 31) u151 151),(R Z2726 u181 181),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1439,Z3317,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1629 u31 31) u160 160),Z3866,(R u65 Z117 65)⟩,⟨Z517,(R (R Z1983 u47 47) u167 167),Z3985,Z517⟩,⟨Z814,(R u110 (R (R Z2377 u106 106) u109 109) 110),Z4100,Z814⟩,⟨(R u120 (R u86 Z1223 86) 120),(R (R Z2933 u58 58) u185 185),(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1695 65) 98),Z3915,(R u65 Z232 65)⟩,⟨(R Z560 u79 79),(R u120 Z2045 120),Z4031,(R Z560 u79 79)⟩,⟨Z960,Z2499,Z4138,Z960⟩,⟨Z1361,(R u63 Z3030 63),Z1361,Z1361⟩⟩,⟨⟨Z320,Z1796,Z3935,Z320⟩,⟨(R u45 Z634 45),(R (R Z2115 u106 106) u109 109),Z4052,(R u45 Z634 45)⟩,⟨Z1064,(R (R Z2642 u119 119) u123 123),Z1064,Z1064⟩,⟨Z1400,(R u63 Z3139 63),Z1400,Z1400⟩⟩,⟨⟨Z405,Z1881,Z3958,Z405⟩,⟨Z781,Z2255,Z4074,Z781⟩,⟨Z1158,(R (R (R Z2750 u118 118) u119 119) u125 125),Z1158,Z1158⟩,⟨(R (R Z1446 u84 84) u90 90),Z3328,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z3897 u79 79),(R u65 Z129 65)⟩,⟨Z524,Z1991,Z4005,Z524⟩,⟨Z819,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4108,Z819⟩,⟨Z1248,(R u122 Z2946 122),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),Z3920,(R u65 Z239 65)⟩,⟨Z612,(R u120 Z2054 120),Z4036,Z612⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2538 u81 81) u114 114),Z4153,(R (R Z964 u81 81) u84 84)⟩,⟨Z1369,(R u63 Z3037 63),Z1369,Z1369⟩⟩,⟨⟨Z336,(R u98 Z1828 98),Z3941,Z336⟩,⟨Z671,(R (R Z2193 u47 47) u171 171),Z4057,Z671⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u120 Z2678 120),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1407,(R u63 Z3234 63),Z1407,Z1407⟩⟩,⟨⟨(R u65 Z441 65),(R Z1900 u109 109),(R Z3965 u79 79),(R u65 Z441 65)⟩,⟨Z785,Z2268,Z4080,Z785⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2820 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u157 157),Z3495,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1499 u95 95) u125 125),Z3632,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u110 (R u98 Z1942 98) 110),(R Z3970 u79 79),(R u65 Z450 65)⟩,⟨Z790,(R (R (R (R u45 Z2299 45) u46 46) u47 47) u173 173),Z4089,Z790⟩,⟨(R u86 Z1210 86),(R Z2829 u56 56),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z185,(R u34 (R u1 Z1663 1) 34),Z3904,Z185⟩,⟨Z541,Z2011,Z4020,Z541⟩,⟨(R Z826 u79 79),(R (R Z2460 u47 47) u176 176),Z4116,(R Z826 u79 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u126 (R u122 Z2992 122) 126),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z308,Z1780,Z3926,Z308⟩,⟨Z617,(R u45 Z2065 45),Z4042,Z617⟩,⟨Z1038,(R Z2615 u179 179),Z4165,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u122 Z3112 122),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1840 98),Z3948,(R Z352 u79 79)⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z2229,Z4065,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨Z1136,Z2700,Z1136,Z1136⟩,⟨Z1426,(R u63 Z3270 63),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1525 u22 22) u62 62),Z3817,(R u65 Z32 65)⟩,⟨(R (R (R Z510 u66 66) u90 90) u106 106),Z1974,(R Z3978 u79 79),(R (R (R Z510 u66 66) u90 90) u106 106)⟩,⟨Z795,(R u110 Z2370 110),Z4094,Z795⟩,⟨(R u120 Z1217 120),(R (R u120 (R (R Z2909 u118 118) u119 119) 120) u128 128),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R u65 Z1689 65) 98),Z3909,(R u1 Z206 1)⟩,⟨Z548,Z2041,Z4025,Z548⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u111 Z2470 111),Z4122,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1343,(R u63 Z3024 63),Z1343,Z1343⟩⟩,⟨⟨Z315,Z1792,Z3931,Z315⟩,⟨(R u45 Z628 45),(R u45 Z2083 45),Z4048,(R u45 Z628 45)⟩,⟨(R u86 Z1057 86),Z2630,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1394,(R u63 (R u45 Z3136 45) 63),Z1394,Z1394⟩⟩,⟨⟨Z402,(R u45 Z1854 45),Z3953,Z402⟩,⟨Z778,Z2241,Z4070,Z778⟩,⟨(R (R Z1153 u31 31) u151 151),Z2745,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R Z1441 u84 84) u90 90),Z3318,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1630 u31 31) u160 160),Z3868,(R u65 Z125 65)⟩,⟨Z518,(R (R Z1984 u47 47) u167 167),Z3987,Z518⟩,⟨Z815,(R u127 (R u111 Z2414 111) 127),Z4103,Z815⟩,⟨(R u120 (R u86 Z1224 86) 120),(R (R Z2934 u58 58) u185 185),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R Z1729 u2 2) 34),Z3916,(R u65 Z233 65)⟩,⟨(R Z564 u79 79),(R u120 Z2047 120),Z4032,(R Z564 u79 79)⟩,⟨Z961,Z2511,Z4139,Z961⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 Z3031 63),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z329,Z1798,Z3937,Z329⟩,⟨Z650,Z2170,Z4053,Z650⟩,⟨Z1065,(R (R Z2645 u119 119) u123 123),Z1065,Z1065⟩,⟨Z1401,(R u63 (R u45 Z3140 45) 63),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z434 65),Z1882,Z3959,(R u65 Z434 65)⟩,⟨Z782,Z2257,Z4076,Z782⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,Z3488,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3900,(R u65 Z130 65)⟩,⟨Z525,(R u111 Z1993 111),Z4013,Z525⟩,⟨Z820,Z2435,Z4109,Z820⟩,⟨Z1273,(R u122 Z2947 122),Z1273,Z1273⟩⟩,⟨⟨Z275,(R (R (R u98 (R Z1745 u66 66) 98) u106 106) u114 114),Z3922,Z275⟩,⟨Z613,(R u120 Z2056 120),Z4037,Z613⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2539 u81 81) u114 114),Z4155,(R (R Z966 u81 81) u84 84)⟩,⟨Z1370,Z3071,Z1370,Z1370⟩⟩,⟨⟨Z342,(R u98 Z1836 98),Z3943,Z342⟩,⟨(R u110 Z701 110),(R (R Z2195 u47 47) u171 171),Z4059,(R u110 Z701 110)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u120 Z2679 120),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1411,(R u63 Z3237 63),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z443 65),(R Z1903 u109 109),(R Z3966 u79 79),(R u65 Z443 65)⟩,⟨Z786,Z2269,Z4081,Z786⟩,⟨Z1182,(R u63 Z2821 63),Z1182,Z1182⟩,⟨(R (R Z1494 u94 94) u95 95),Z3496,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1501,Z3641,(R u65 Z27 65)⟩,⟨(R u65 Z452 65),(R u110 (R u98 Z1949 98) 110),(R Z3972 u79 79),(R u65 Z452 65)⟩,⟨Z791,(R (R (R (R u45 Z2300 45) u46 46) u47 47) u173 173),Z4091,Z791⟩,⟨(R u86 Z1211 86),(R u120 Z2904 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u34 (R u1 Z1666 1) 34),Z3905,(R (R Z190 u66 66) u84 84)⟩,⟨Z542,Z2013,Z4021,Z542⟩,⟨(R Z827 u79 79),(R u111 (R u110 Z2462 110) 111),Z4118,(R Z827 u79 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u122 (R (R (R Z3015 u90 90) u106 106) u114 114) 122),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z309,Z1781,Z3927,Z309⟩,⟨Z618,(R u45 Z2070 45),Z4044,Z618⟩,⟨(R u86 Z1051 86),(R Z2616 u179 179),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1391 u123 123),Z3117,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z396,(R u98 Z1841 98),Z3949,Z396⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z2230,Z4066,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨Z1139,Z2716,Z1139,Z1139⟩,⟨Z1427,(R u63 Z3271 63),Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1606,Z3820,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z512,(R (R Z1979 u47 47) u167 167),(R Z3979 u79 79),Z512⟩,⟨Z796,(R u126 (R u110 Z2371 110) 126),Z4098,Z796⟩,⟨(R u120 Z1218 120),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 (R u65 Z1692 65) 98),Z3912,(R u65 Z225 65)⟩,⟨Z554,(R u120 Z2043 120),Z4028,Z554⟩,⟨Z917,(R u110 Z2476 110),Z4135,Z917⟩,⟨Z1350,(R u63 Z3025 63),Z1350,Z1350⟩⟩,⟨⟨Z317,Z1794,Z3932,Z317⟩,⟨(R u45 Z631 45),Z2106,Z4050,(R u45 Z631 45)⟩,⟨(R u86 Z1058 86),Z2636,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1397,(R u63 Z3137 63),Z1397,Z1397⟩⟩,⟨⟨Z403,(R u45 Z1866 45),Z3955,Z403⟩,⟨Z779,Z2242,Z4071,Z779⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2747 u118 118) u119 119) u125 125),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3325,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1631 u31 31) u160 160),Z3895,(R u65 Z126 65)⟩,⟨Z519,(R u111 Z1986 111),Z3993,Z519⟩,⟨Z816,(R u127 (R u111 Z2416 111) 127),Z4105,Z816⟩,⟨(R u120 Z1228 120),(R (R Z2935 u58 58) u185 185),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1730 98),Z3918,(R u65 Z237 65)⟩,⟨Z565,(R u120 Z2051 120),Z4034,Z565⟩,⟨Z962,Z2525,Z4141,Z962⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z3035 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z332,Z1799,Z3938,Z332⟩,⟨Z652,Z2180,Z4054,Z652⟩,⟨Z1069,(R (R Z2646 u119 119) u123 123),Z1069,Z1069⟩,⟨Z1402,(R u63 Z3232 63),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z437 65),Z1888,(R Z3963 u79 79),(R u65 Z437 65)⟩,⟨Z783,Z2259,Z4077,Z783⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2779 u22 22) u56 56) u62 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3489,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3901,Z139⟩,⟨Z529,(R u111 Z1999 111),Z4017,Z529⟩,⟨Z822,(R (R (R Z2456 u46 46) u47 47) u176 176),Z4111,Z822⟩,⟨Z1274,(R u122 Z2948 122),Z1274,Z1274⟩⟩,⟨⟨(R u86 Z287 86),Z1746,Z3923,(R u86 Z287 86)⟩,⟨Z614,(R u120 Z2057 120),Z4038,Z614⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 (R u18 Z2551 18) 34),Z4156,(R (R Z967 u81 81) u84 84)⟩,⟨Z1375,(R (R Z3093 u58 58) u188 188),Z1375,Z1375⟩⟩,⟨⟨Z345,(R u98 Z1837 98),Z3944,Z345⟩,⟨(R u110 Z706 110),(R u111 Z2214 111),Z4060,(R u110 Z706 110)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),Z2681,(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨Z1412,(R u63 Z3238 63),Z1412,Z1412⟩⟩,⟨⟨(R u65 Z446 65),Z1905,(R Z3967 u79 79),(R u65 Z446 65)⟩,⟨Z787,(R Z2270 u106 106),Z4082,Z787⟩,⟨Z1187,(R u63 Z2823 63),Z1187,Z1187⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3582,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
