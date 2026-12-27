import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456284 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12215238710) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637881001) (lf 1695823) (lf 66528306077753)) (node (node (lf 5301723143) (lf 131955757547606) (lf 5301723143) (lf 5301723143)) (lf 92487031319405306755432466) (lf 1089990970819895442) (lf 3326251)) (node (lf 118207768879251) (lf 101717107875993) (lf 121510666272924) (lf 3318163)) (node (lf 270365) (lf 47834057990151) (lf 8855486620552901755048) (lf 9664503824))) (node (node (node (lf 4765048839) (lf 113261912113206) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 113813011087502) (lf 208914994790492)) (node (node (lf 7674638247921714299016) (lf 16241279072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 1540282755446259734) (lf 3473723)) (node (lf 10268893321) (lf 1414163272302936090) (lf 1859683) (lf 3342697)) (node (lf 352291) (lf 1646665) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 97318524477583) (lf 101553901283135817486237712) (lf 3514795)) (node (node (lf 14161191059) (lf 16107044970) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 136353670561944) (lf 3342661)) (node (lf 102814874558611) (lf 4094124061) (lf 2007269) (lf 3252619)) (node (lf 1876149) (lf 58829174317131) (lf 132506990739632) (lf 15369207836))) (node (node (node (lf 86321394720907) (lf 16643981379) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 50033618214931) (lf 3473695)) (node (lf 117108525703317) (lf 100617260679318) (lf 53332555817037) (lf 3277139)) (node (lf 8117414157133615939732) (lf 614467) (lf 62129454243913) (lf 3441023)) (node (lf 1384489) (lf 5436448843) (lf 2007157) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 14362722390) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 43435743043599) (lf 206716307046456)) (node (node (lf 96216999387271) (lf 14630559834) (lf 96216999387271) (lf 96216999387271)) (lf 102816485367955) (lf 7852433491) (lf 3162419)) (node (lf 118209782145171) (lf 136901614182553) (lf 794719) (lf 3490145)) (node (lf 270353) (lf 98531217785703672605851654) (lf 58830516477995) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 53331750412361) (lf 3129438)) (node (node (lf 1204243) (lf 868453) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 14430036119) (lf 3375425)) (node (lf 6789122479188201341064) (lf 12685107371) (lf 106994141370980030466244642) (lf 3506539)) (node (lf 1400995) (lf 5436416009) (lf 62129722695761) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 132505178595529) (lf 3162383)) (node (node (lf 12013756563) (lf 136355548954736) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828646) (lf 51133398212635) (lf 3424585)) (node (lf 120409073885339) (lf 499741) (lf 1612345848116297766) (lf 3506553)) (node (lf 56628540137479) (lf 58829174300683) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 13825253454) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 1677910023) (lf 3825655849) (lf 6241869901) (lf 3408215)) (node (lf 2214813719) (lf 630857) (lf 66528037642313) (lf 83572547584016)) (node (lf 7046766631) (lf 7315529805) (lf 7852679253) (lf 1335392)))) (node (node (node (node (lf 1105927) (lf 1876142) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 12322848423038629232654) (lf 136905574121656)) (node (node (lf 113811198697607) (lf 131956025983066) (lf 113811198697607) (lf 113811198697607)) (lf 133602945163411) (lf 1745107) (lf 3359031)) (node (lf 963870386017198226) (lf 1531963) (lf 6376054863) (lf 3342691)) (node (lf 53328528744465) (lf 127008023060679) (lf 1630361895557480490) (lf 11678187544))) (node (node (node (lf 9740061028098951421958) (lf 131953610063926) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 11879686285) (lf 62127843434513) (lf 3227907)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 14430150809) (lf 3506497)) (node (lf 3959660571) (lf 846779546229620890) (lf 1876069) (lf 3457393)) (node (lf 1384611) (lf 1646791) (lf 1657386792527921232) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 132505178546321) (lf 3211543)) (node (lf 10182981059645553156114) (lf 101717107957927) (lf 12765570287405265141786) (lf 3359055)) (node (lf 981886983818403986) (lf 4094107697) (lf 127558852821190) (lf 3375485)) (node (lf 127005338443943) (lf 120410416455883) (lf 63228563054643) (lf 12215148598))) (node (node (node (lf 918828891648401546) (lf 133054732320846) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 118211795902611) (lf 3326245)) (node (lf 3691175955) (lf 66524279136281) (lf 6510321741) (lf 3359067)) (node (lf 1288047087359016974) (lf 1745097) (lf 108807751488355205353373736) (lf 11678122000)) (node (lf 7046897705) (lf 15906480331) (lf 112434528969722038816768052) (lf 868387)))) (node (node (node (node (lf 2617368583) (lf 16241770610) (lf 2617368583) (lf 2617368583)) (lf 783720904639398026) (lf 114363102478534) (lf 16242131130)) (node (node (lf 79724190736521) (lf 1876064) (lf 79724190736521) (lf 79724190736521)) (lf 1482805) (lf 1761367) (lf 3211577)) (node (lf 10330428900450345598996) (lf 32439015923739) (lf 1585320401457348688) (lf 3539303)) (node (lf 10805805208) (lf 127008023044231) (lf 7315742765) (lf 113259898847256))) (node (node (node (lf 110511187435657) (lf 113262180548666) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 62128917192777) (lf 3326211)) (node (node (lf 5570453523) (lf 15435907174) (lf 5570453523) (lf 5570453523)) (lf 16443220149) (lf 16711852185) (lf 3195205)) (node (lf 3959644171) (lf 4094124061) (lf 958565) (lf 3391859)) (node (lf 1482921) (lf 1908937) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 11476885643) (lf 15435874371) (lf 11476885643) (lf 11476885643)) (lf 7583703081) (lf 50033618231379) (lf 3244315)) (node (lf 99516339626131) (lf 828762948696850582) (lf 14698504347) (lf 3244369)) (node (lf 103914386186389) (lf 175925887434784) (lf 127558852591782) (lf 3539325)) (node (lf 127005338427527) (lf 113263389532298) (lf 1666395090623021106) (lf 1335363))) (node (node (node (lf 1140973575) (lf 14362124374) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 133605092909203) (lf 3309863)) (node (lf 5838921751) (lf 8120639513) (lf 121510733455517) (lf 3539291)) (node (lf 1288081172219478030) (lf 47834058006599) (lf 136904835915977) (lf 113259361976336)) (node (lf 15637749927) (lf 15906611405) (lf 1117027414004498644) (lf 16241279011))))) (node (node (node (node (node (lf 1138823) (lf 12483674170) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 44535523139655) (lf 206716307144808)) (node (node (lf 9961593089371192508422) (lf 133055269191766) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 102816619602099) (lf 1089990970954113170) (lf 3178801)) (node (lf 100615582834823) (lf 136901614297257) (lf 6510338139) (lf 3375457)) (node (lf 6509830173) (lf 56630151012359) (lf 9150634525732254580904) (lf 15369109520))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 1712209) (lf 208914994790460)) (node (node (lf 7674638256168252850316) (lf 16643981408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852204085) (lf 12617996332616565440534) (lf 3506491)) (node (lf 10268876937) (lf 1414162721943142426) (lf 63229100089443) (lf 3359083)) (node (lf 417827) (lf 5436416071) (lf 131957302001836) (lf 10201415704))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 96218744414351) (lf 101553901350691461164236816) (lf 3547567)) (node (node (lf 10403111059) (lf 16241279082) (lf 10403111059) (lf 10403111059)) (lf 31339772796951) (lf 1794139) (lf 3162439)) (node (lf 120407060603027) (lf 499765) (lf 1892455) (lf 3375481)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 132506990543024) (lf 126454307012636))) (node (node (node (lf 112709673787531) (lf 117661569302606) (lf 112709673787531) (lf 112709673787531)) (lf 97318524493969) (lf 63227757748243) (lf 3490079)) (node (lf 954862087250813074) (lf 1515577) (lf 6510321755) (lf 3293523)) (node (lf 8117414157133615939724) (lf 680003) (lf 62129454243881) (lf 3473791)) (node (lf 3288670247) (lf 6241755211) (lf 8121131123) (lf 14630469667)))) (node (node (node (node (lf 1335435) (lf 14631157850) (lf 1335435) (lf 1335435)) (lf 10994520700901422022666) (lf 12322848423588720623686) (lf 16712114409)) (node (node (lf 113809185431687) (lf 15369715802) (lf 113809185431687) (lf 113809185431687)) (lf 133602810945683) (lf 7852499029) (lf 3277107)) (node (lf 118209782145159) (lf 833265998702641304) (lf 6376087639) (lf 3514795)) (node (lf 6509830161) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 133050571571216))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 62127843434569) (lf 3162371)) (node (node (lf 1812111379) (lf 1876074) (lf 1812111379) (lf 1812111379)) (lf 12685058227) (lf 118211661586583) (lf 3408193)) (node (lf 1269787) (lf 12550824107) (lf 126459139874978) (lf 3244397)) (node (lf 1466531) (lf 7047028745) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 114912858284177) (lf 3244303)) (node (node (lf 14161240211) (lf 136355683172466) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828630) (lf 12765570287955625001034) (lf 3162443)) (node (lf 120409073868947) (lf 103916399665309) (lf 1612345848116068390) (lf 3539321)) (node (lf 10846928731713944436742) (lf 58829979607051) (lf 64329148555347) (lf 1425443))) (node (node (node (lf 112710479126669) (lf 126457662455886) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 102158438020455122562727954) (lf 3227941)) (node (lf 3691192343) (lf 3825655833) (lf 6241869853) (lf 3424599)) (node (lf 2214813711) (lf 696393) (lf 66528037642281) (lf 85771570872336)) (node (lf 3825606697) (lf 7315628109) (lf 7852679221) (lf 1876003)))) (node (node (node (node (lf 1006706695) (lf 15436464230) (lf 1006706695) (lf 1006706695)) (lf 102815948431499) (lf 114912858300615) (lf 1990875)) (node (node (lf 927820697673220230) (lf 133055537627226) (lf 927820697673220230) (lf 927820697673220230)) (lf 8929061901273753084066) (lf 1810645) (lf 3424567)) (node (lf 963870386017198214) (lf 33539064487979) (lf 778327) (lf 3359079)) (node (lf 6509830169) (lf 127008023109831) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 62128917192781) (lf 3260675)) (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 16711868617) (lf 3522881)) (node (lf 6107144219) (lf 1548349) (lf 827491) (lf 3482023)) (node (lf 1417379) (lf 15638012103) (lf 1657386792527921200) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 14630469699) (lf 10403045515) (lf 10403045515)) (lf 3288702993) (lf 941365585509941392) (lf 3375385)) (node (lf 86321931657363) (lf 101717107957911) (lf 14832853203) (lf 3457359)) (node (lf 981886983818403978) (lf 4094107681) (lf 127558852821158) (lf 3391869)) (node (lf 127005875314855) (lf 113813212455051) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 918828892453732493) (lf 136353267253326) (lf 918828892453732493) (lf 918828892453732493)) (lf 63225878454323) (lf 120410819158163) (lf 3162407)) (node (lf 5838659603) (lf 3825639449) (lf 53332555702301) (lf 3391835)) (node (lf 1288081172622163990) (lf 1745101) (lf 136905372803303) (lf 100065222246416)) (node (lf 11879653543) (lf 14832771277) (lf 136905641320661) (lf 1335402)))) (node (node (node (node (lf 4764852231) (lf 16644423800) (lf 4764852231) (lf 4764852231)) (lf 837764100167843978) (lf 936862535504150670) (lf 7852630109)) (node (node (lf 114908697059469) (lf 15435874400) (lf 114908697059469) (lf 114908697059469)) (lf 3825639475) (lf 47834326425623) (lf 3359035)) (node (lf 10330428900450345598984) (lf 11584825526706189451290) (lf 1585320401457348640) (lf 3178857)) (node (lf 10805772432) (lf 963883583378350214) (lf 7584194637) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 117660227125306) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488486540) (lf 53331750363153) (lf 3350935)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 16443154581) (lf 16711753881) (lf 3227973)) (node (lf 6107127819) (lf 499771) (lf 1876195) (lf 3424627)) (node (lf 1876137) (lf 1646729) (lf 132507057660081) (lf 119857237147676))) (node (node (node (lf 13624369291) (lf 868419) (lf 13624369291) (lf 13624369291)) (lf 7583703057) (lf 63227757764691) (lf 3359007)) (node (lf 117108525670547) (lf 101167352135846) (lf 990912328639266970) (lf 3260753)) (node (lf 103914386186381) (lf 175925887369248) (lf 127008761233574) (lf 3359103)) (node (lf 127005875298439) (lf 119860459298954) (lf 16443662563) (lf 13825064995))) (node (node (node (lf 43431850270727) (lf 15369683030) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 1089990970954121427) (lf 3162411)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 121510733389981) (lf 3244381)) (node (lf 1318945) (lf 56630151028807) (lf 136904835915945) (lf 117657408552976)) (node (lf 12416589993) (lf 14832738445) (lf 1103514964915290292) (lf 16241680498))))) (node (node (node (node (node (lf 1204359) (lf 1425475) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 44535523139599) (lf 1693419988130267192)) (node (node (lf 96216999387275) (lf 136353804124246) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 1744981) (lf 3211569)) (node (lf 118207768879239) (lf 136901614297241) (lf 6510338135) (lf 3408225)) (node (lf 270361) (lf 56630687883271) (lf 9150666052578913616040) (lf 126453501706256))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 53331750412365) (lf 208914994659388)) (node (node (lf 7674638256168252850312) (lf 15435874405) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074901) (lf 14430134471) (lf 3522875)) (node (lf 12416393365) (lf 12685107379) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 811043) (lf 7047028807) (lf 130307430383788) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 132505178595533) (lf 3383707)) (node (node (lf 12013723795) (lf 16643981418) (lf 12013723795) (lf 12013723795)) (lf 31339772698647) (lf 51133398278219) (lf 3211591)) (node (lf 102814874558603) (lf 4094009373) (lf 57731273482311) (lf 3424633)) (node (lf 1368103) (lf 58829979639883) (lf 132506722107568) (lf 10469851164))) (node (node (node (lf 112710479093899) (lf 119860592590926) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849705) (lf 63228026183699) (lf 3522847)) (node (lf 1237015) (lf 3825655861) (lf 53332555816989) (lf 3342675)) (node (lf 8117414155484147122316) (lf 811075) (lf 66527500755017) (lf 3506559)) (node (lf 3825541159) (lf 7315497035) (lf 66528306159701) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 1425504) (lf 1335443) (lf 1335443)) (lf 10994736873683535806474) (lf 12322848423588720623630) (lf 16712114361)) (node (node (lf 113811198713999) (lf 126458467762266) (lf 113811198713999) (lf 113811198713999)) (lf 102816619585683) (lf 6241820693) (lf 3309875)) (node (lf 819738705199775878) (lf 1116994424628740264) (lf 6376087631) (lf 3539297)) (node (lf 794657) (lf 118211393167559) (lf 1630362445917470762) (lf 136349106503696))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 15906218155) (lf 62128917192783) (lf 3187075)) (node (node (lf 3422724115) (lf 16107044965) (lf 3422724115) (lf 3422724115)) (lf 12148170901) (lf 118211594469526) (lf 3440961)) (node (lf 1946378259) (lf 12550824091) (lf 1089997568963535010) (lf 3285391)) (node (lf 1859747) (lf 12101532530700077023240) (lf 62129722499121) (lf 10940022812))) (node (node (node (lf 10403029131) (lf 136351925076026) (lf 10403029131) (lf 10403029131)) (lf 96768768655502) (lf 132505178595473) (lf 3178773)) (node (lf 14161436819) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3244363)) (node (lf 120409073868939) (lf 103916399599773) (lf 1612345298024710182) (lf 3187075)) (node (lf 10847144904496058220550) (lf 99739700883462732043010058) (lf 64329148555315) (lf 1425571))) (node (node (node (lf 112711552868493) (lf 13825294414) (lf 112711552868493) (lf 112711552868493)) (lf 1080961228892078224) (lf 120410953392339) (lf 3260709)) (node (lf 5838675991) (lf 8120639543) (lf 6510321749) (lf 3490135)) (node (lf 2214780943) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 9663963152)) (node (lf 3288670217) (lf 14027432139) (lf 8121131093) (lf 15435874339)))) (node (node (node (node (lf 2617319431) (lf 1425514) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 114912858267791) (lf 1990843)) (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 2007253) (lf 3506487)) (node (lf 963870385950048390) (lf 33539064487963) (lf 778319) (lf 3424615)) (node (lf 6509830161) (lf 118211393151111) (lf 7584194667) (lf 102264782405656))) (node (node (node (lf 92919001325703) (lf 136351656640566) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 53331750395921) (lf 3285391)) (node (node (lf 3422773267) (lf 16643981413) (lf 3422773267) (lf 3422773267)) (lf 16443187381) (lf 14430052505) (lf 3547567)) (node (lf 3959644179) (lf 4094124085) (lf 860261) (lf 3506545)) (node (lf 1482915) (lf 1712329) (lf 1657386792527724592) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 786499) (lf 11476787339) (lf 11476787339)) (lf 7583703085) (lf 1080978823225868432) (lf 3490073)) (node (lf 99516071190675) (lf 101717107859607) (lf 14832853195) (lf 3490127)) (node (lf 981886983751221386) (lf 3825606689) (lf 1044962122311188646) (lf 3416479)) (node (lf 100617059360903) (lf 120410282221707) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 32439284424723) (lf 133604958691475) (lf 3211559)) (node (lf 3691175943) (lf 8120639541) (lf 6510321693) (lf 3440987)) (node (lf 1288081172622163982) (lf 125358554317000) (lf 132506789404873) (lf 102264245534736)) (node (lf 12416524455) (lf 15906513101) (lf 136905641320629) (lf 16107044899)))) (node (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 114363102478478) (lf 7852630077)) (node (node (lf 6493974569610265067656) (lf 868448) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 1540282755446358086) (lf 3391803)) (node (lf 84122774184073) (lf 1414163272303001642) (lf 12986944728738600452128) (lf 3211625)) (node (lf 1335331) (lf 1035941177416278150) (lf 7584194605) (lf 119856968712216))) (node (node (node (lf 900812294652502150) (lf 119859250413626) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510375) (lf 62127843385361) (lf 3449251)) (node (node (lf 10403094675) (lf 133056342933606) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759956) (lf 136353804878024) (lf 3260741)) (node (lf 6107389979) (lf 4094124085) (lf 1908965) (lf 3309941)) (node (lf 1482925) (lf 1663051) (lf 132506789224625) (lf 10469769244))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 11216124826914660876304) (lf 63228026200147) (lf 3408159)) (node (lf 117110136283283) (lf 101167352135830) (lf 1810525) (lf 3342673)) (node (lf 6936696433977169445004) (lf 175925618933792) (lf 1908841) (lf 3383707)) (node (lf 6715398561535624495238) (lf 119860593516682) (lf 16309313715) (lf 13825761358))) (node (node (node (lf 5301739535) (lf 126458199326806) (lf 5301739535) (lf 5301739535)) (lf 92484965266054652776169490) (lf 981902380739747986) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 101717107974297) (lf 121510666338508) (lf 3293533)) (node (lf 2214830105) (lf 56630687899719) (lf 136905372803273) (lf 119856431841296)) (node (lf 11879653513) (lf 15906480269) (lf 1117027413064843444) (lf 16643981347))))) (node (node (node (node (node (lf 1335431) (lf 13825851470) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 44535523106831) (lf 206716307144760)) (node (node (lf 113809185431691) (lf 14630518874) (lf 113809185431691) (lf 113809185431691)) (lf 133602945179827) (lf 6241820755) (lf 3244337)) (node (lf 118209782161559) (lf 136901614280857) (lf 6510338127) (lf 3440993)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 59930564976683) (lf 9664544784))) (node (node (node (lf 11208351879) (lf 12214599734) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 62127843434573) (lf 208914457788476)) (node (node (lf 7674638256168252833928) (lf 15436914790) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 14430134423) (lf 3350935)) (node (lf 12416393353) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3457387)) (node (lf 1368227) (lf 7047094345) (lf 1974385) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 12483117114) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 114912858316945) (lf 3178761)) (node (node (lf 14161207443) (lf 133057014022256) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 51133398278171) (lf 3342663)) (node (lf 120407060603019) (lf 499757) (lf 1612345848116297798) (lf 3449251)) (node (lf 56628540153895) (lf 50033081278475) (lf 1085497268139327664) (lf 131951865233436))) (node (node (node (lf 112711552835723) (lf 13825212494) (lf 112711552835723) (lf 112711552835723)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 1677910035) (lf 66524279136309) (lf 6241869909) (lf 3359063)) (node (lf 8117414157133615890572) (lf 598083) (lf 66527500754985) (lf 3539327)) (node (lf 2751782921) (lf 6241787981) (lf 66528306159669) (lf 786467)))) (node (node (node (node (lf 89070240874630) (lf 1425509) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 12322848423588720590862) (lf 16712016057)) (node (node (lf 113811198697611) (lf 14630600794) (lf 113811198697611) (lf 113811198697611)) (lf 133603213631667) (lf 7852433429) (lf 3326259)) (node (lf 963853893275631750) (lf 1116994424494424216) (lf 778331) (lf 3309923)) (node (lf 6509830173) (lf 127007486189767) (lf 1630362445917274154) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12214681654) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 53331750412305) (lf 3195139)) (node (node (lf 1812127763) (lf 16108003440) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 16711868629) (lf 3473729)) (node (lf 1946378251) (lf 12550758555) (lf 133056209641634) (lf 3375473)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 62129454063665) (lf 11678220316))) (node (node (node (lf 11476770955) (lf 13825065027) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 132505178579089) (lf 3277077)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3342667)) (node (lf 981870491076804746) (lf 103916332548268) (lf 128108608413863) (lf 3219847)) (node (lf 100617059377319) (lf 99740291233316286277107722) (lf 64329148424243) (lf 12214255651))) (node (node (node (lf 112711552966797) (lf 131955220676686) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 133605092925651) (lf 3309861)) (node (lf 47832447000599) (lf 66524279136297) (lf 53332555767837) (lf 3539287)) (node (lf 1812127759) (lf 1679561) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 7046832169) (lf 14832738507) (lf 8121131061) (lf 15436374118)))) (node (node (node (node (lf 1543626759) (lf 16107552880) (lf 1543626759) (lf 1543626759)) (lf 837765199746654370) (lf 113813078204559) (lf 1794235)) (node (node (lf 44532435656719) (lf 827488) (lf 44532435656719) (lf 44532435656719)) (lf 8929061900174174208146) (lf 1745045) (lf 3522871)) (node (lf 1253401) (lf 33539064422427) (lf 53332555735073) (lf 3457383)) (node (lf 88521223381137) (lf 127007486173319) (lf 7315742797) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 62127843418129) (lf 3293443)) (node (node (lf 5570256915) (lf 16644874360) (lf 5570256915) (lf 5570256915)) (lf 12685058197) (lf 16711868569) (lf 3178821)) (node (lf 6107127827) (lf 4094124077) (lf 893029) (lf 3359091)) (node (lf 1417385) (lf 15638077641) (lf 1657386792259289136) (lf 113260167282716))) (node (node (node (lf 13624270987) (lf 1876035) (lf 13624270987) (lf 13624270987)) (lf 3288670225) (lf 1728595) (lf 3522841)) (node (lf 117108257235091) (lf 100617327796375) (lf 14698569931) (lf 3539279)) (node (lf 86322065875085) (lf 175925887434800) (lf 1044962122311188646) (lf 3473789)) (node (lf 127005875364007) (lf 120410416439435) (lf 1666395641519685682) (lf 548899))) (node (node (node (lf 1140973579) (lf 14362083414) (lf 1140973579) (lf 1140973579)) (lf 63225878470707) (lf 120410953375891) (lf 3260711)) (node (lf 5838659591) (lf 8120639529) (lf 105180088500219139439820828) (lf 3490139)) (node (lf 1288081172622131214) (lf 1630279) (lf 132506789404841) (lf 9664225296)) (node (lf 11342766217) (lf 14027432077) (lf 136905641074869) (lf 16107462768)))) (node (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 114363102445710) (lf 7315628093)) (node (node (lf 7674566190327676371080) (lf 16107044960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171315) (lf 1540282755446358038) (lf 3440955)) (node (lf 10268893333) (lf 1414163272303001626) (lf 1585320401457250336) (lf 3309929)) (node (lf 319523) (lf 1035945575462789254) (lf 110016382146554406048989228) (lf 10201333784))) (node (node (node (lf 1138699) (lf 12483035194) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 62128917192721) (lf 3482023)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 117661972889752) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 4094124077) (lf 1941733) (lf 3342709)) (node (lf 1876141) (lf 50033081294923) (lf 132506990739664) (lf 10469810204))) (node (node (node (lf 7453250302387237781643) (lf 16241279043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 63228026216531) (lf 3440927)) (node (lf 99516339658901) (lf 101167352037526) (lf 53332555817045) (lf 3162451)) (node (lf 8117288054694580748428) (lf 581699) (lf 66528037642343) (lf 3408255)) (node (lf 8486322021408760414342) (lf 1679437) (lf 1099011914909499570) (lf 14362001443))) (node (node (node (lf 5301723147) (lf 14362165334) (lf 5301723147) (lf 5301723147)) (lf 92487031301390908245950482) (lf 1089988771796639890) (lf 3309867)) (node (lf 100615582834835) (lf 136901614297269) (lf 121510666338460) (lf 3342685)) (node (lf 2214830097) (lf 56630687948871) (lf 136905372803241) (lf 9664462864)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 2039929) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x151a466c25b0ee1 0x1522467c35f06ca 0xdd2468c19f034a 0xebc20e48d3876a) (w 0x1d7438948d58842 0x196e3ae865a91af 0x236e0b988d98d52 0x237644d855f1145)) (q (w 0x5ca46fc75d0d51 0x140c0c688e1827a 0x1072471c895109a 0x1aca472c08d088e) (w 0x190435846b38c86 0x1d12473c66306ba 0x23ae35688e98e8e 0x20fa476c25b06b9))) (q (q (w 0x12d41ba48ef827a 0x1d143a3870691e3 0x23ce284851e8e8b 0x157c30148f5831a) (w 0x23e632d870291ef 0x1916322875b0c51 0x1c0a47dc75d0e85 0x1d743ad48fd8eba)) (q (w 0x18a4480c70311ff 0x1d0a482c51f1207 0x157c47b854711ae 0x1a6e3ae869a920f) (w 0x242645d843f0f09 0x6bc35f87010cdd 0x18fc38b490b86da 0x1d0a486c54d0e2f)))) (q (q (q (w 0x243e31488ff91fe 0x1d0c302491191ee 0x23ee47d86909227 0x161248ac2e305b9) (w 0xfb4469491783f2 0x1cba48cc41f11a7 0x24763ad891b8eba 0x112e223844b06e9)) (q (w 0x247e07f829105b9 0x18a2490c6430cc9 0x190c3b349238eca 0x199633289258c52) (w 0xb72493c3390f8d 0x4f40ba492981ca 0x246648c84209257 0x24b6284850f110d))) (q (q (w 0x24be0c681890efd 0x2232498c7030a3d 0x1a22499c8750726 0x9fc33386898e9a) (w 0xbb4164427f835e 0xecc2a78582926b 0x24e619d8356926f 0x188a15ac2b50bf9)) (q (w 0x17022fec5ef067a 0xf249dc5c507ea 0x246c38940238046 0x3ac0bb47138b62) (w 0x1a6c354491b830e 0x24fe2b985c0927b 0x1aea469c49111a5 0x13dc1b686fb0e82))))) (q (q (q (q (w 0x25060eb85528df7 0x4a24a1c7e1001d 0x1c2c38449458602 0x1b4a4a4c6b1128f) (w 0x1c2c36a494b8e66 0x18f631e86928dab 0x1a4e3a987550d55 0x25360a18147001d)) (q (w 0x1c0c4a7c75d0de1 0x254e32086a292a3 0x197434ec7550d39 0x254e4a986f692ab) (w 0x25363ea894d1079 0x5143f2c7e5001d 0x25364a681490282 0x3a4abc94f0ea1))) (q (q (w 0x1f5400749598fd2 0x256e1c984188fab 0x1a5a3b0c7610c51 0x12c44784925924a) (w 0x54c004815091e3 0x54e3ae869082a3 0x1aa2348c8eb0c0d 0x257616688eb82a6)) (q (w 0xb344afc6410d29 0x1d1c37549618cc6 0x1b9e3ae86e68dd7 0x3a4b1c63d0cbd) (w 0xbb444247d18fa2 0x75c17049659046 0x25a6373870292cf 0x198a4b5c7550ea5)))) (q (q (q (w 0xbb445146418c82 0x1d3c3344663904e 0x1a2a34cc1af0d32 0x18d633682810c6a) (w 0x1f8643d87e10385 0x19c24b6c6b706d9 0xd6a31dc1af0c76 0x6ac17046719292)) (q (w 0x1d74368496f834e 0x1d5437946d18e06 0x1334374c6e912e3 0x25d64a5866092e7) (w 0x25de440857310f9 0x21d24bcc515100d 0x15624bdc5130a1e 0x75c127497d83ae))) (q (q (w 0xd6c46f875a92ff 0x260e1a489818c52 0x5da4c2c3490f89 0x1a6417d498791ce) (w 0x1f3400742fb916a 0x25be4b7800e8d33 0x21da3eec7dd001d 0x226a4c4c5130a12)) (q (w 0x148c44e498b8a12 0x263e28488a1131b 0x1fa24c8c5091131 0x4cc44347e98a12) (w 0x85412549938f7a 0x160a4cbc08f132b 0x26662e185c1076e 0x266e42281310f85)))))) (q (q (q (q (q (w 0x5da3b2c70b0ec9 0x1504308499d8cca 0xa3416e499f8a7a 0xee42e249a181fe) (w 0xfb422a49a3876a 0x269620f8421076a 0x221a4d3c63f0e61 0x11524d4c7bd09d6)) (q (w 0x1c8a4d5c37106e6 0x107a391c7430eba 0x1d1c39d49ad872e 0x26be1f683da8e77) (w 0x1cda4d8c41f0842 0x1a4c1ac47378eba 0x107a3aec3490c4a 0x14fc2d249b38846))) (q (q (w 0xd6449e831e936b 0x26e63a6862a936f 0x26ee0d780010cce 0x1ce24dec5e50c0d) (w 0x1cdc3a147398eaa 0xee1dd803a937f 0x24e0c2ed1189 0xe7a315c62d0c56)) (q (w 0x178c2eb462d875e 0xb3447d86089387 0x1084316841c938b 0x934114821a8c5b) (w 0x6a412749c7849e 0x271e4e389c9834e 0x272e17582ed0f51 0x10824e6c93d0641)))) (q (q (q (w 0x11241ba49cf87a2 0x190e32186a493a3 0x181a352c5e30c49 0x14ec29649d385e2) (w 0x1454433452d835a 0x275e176835c93ab 0x275231fc63f0d5d 0x18fc39849d58a12)) (q (w 0x1cc6284879e8c7f 0x3a4ecc509104d 0x142440647e98fd2 0x1b7c3a6866693b7) (w 0x142444e49dd835e 0x1c9e399872693bf 0x8bc12549e18d42 0x7cc125422b8456))) (q (q (w 0x3c4e487cc93c7 0x272613b831e8f9b 0x1632392c7550e49 0x16424f0c32113c2) (w 0x190c18e49e58a46 0x27a62c985be93cf 0x1b7a4f5c2510b89 0x27b635b86df8e9a)) (q (w 0x1adc365c74d0d95 0x205a4f7c36d079a 0x165431348cd919a 0x12b41d8839c93e3) (w 0x27ce2ca85b4873b 0x108238ac7470e29 0xbc25649f58726 0x124c1ba49f78056))))) (q (q (q (q (w 0x27ee1f983b513f3 0x9b24fec38d0831 0x7fc2c149ff837a 0x12b2500c5bf0b86) (w 0x1c9c2c74a03872a 0x44dc86b6940b 0x9d44dd46b786da 0x6c400749b984e2)) (q (w 0x14ae29d852a8363 0x146a503c3b10735 0xdcc28046718ce2 0x10fc28f44ff89fe) (w 0x1cd638587348a03 0x6ba504c28f05c1 0x3b40b946358c6a 0xa1416e4a0b8a26))) (q (q (w 0x283e3aa865c941b 0x23fe31488ff0c0d 0x240c28d4a118bc6 0x28564b8875e9427) (w 0x138c50bc6290996 0xf1c35b4a198a06 0x258c0bb4a1b877e 0xd241ac4a1d8596)) (q (w 0x1a463488358943f 0x17622d2c3f90b49 0x162a510c5910632 0x15cc2e24a238b2a) (w 0x12844b4851e944b 0x1bce50786f292d3 0x283e23084590d6d 0x289e1e28133099d)))) (q (q (q (w 0x17142df82330b49 0x17042d083749453 0x23e428f4a2b9346 0x28be0988172945b) (w 0x133a518c3930959 0x278c1274a3389c6 0x16c029841c93c7 0x13344a8851a946b)) (q (w 0x1c2639a870892a3 0x1cd62b084390b61 0x1bb2492c9250595 0x1d8c314495f92be) (w 0x104436987330ec7 0x1cce33281728da7 0x267251bc9630595 0x28b40b94a3980fa))) (q (q (w 0x28ee21685b0945b 0x154a51ec06100bd 0x147a51fc1d30aee 0x1d943764a418852) (w 0x290e25087658c52 0x284a522c75f0c51 0x138c5094a4789ea 0x1d4c3aa875e9493)) (q (w 0x1d5631087538c52 0x290a360c6c106d9 0x1a4c313475f81f2 0x1c4e38985468d27) (w 0x1462521c33b1005 0x1bb23adc75b11fa 0x190c3b346ed8e16 0x292e314832311fb))))))) (q (q (q (q (q (q (w 0x293638686b3143d 0x284a34bc6b50d2d 0xa420c4a4f8326 0x942104a51883a) (w 0xe7a529ca03072a 0xb7a52ac41914a2 0x5ca52bc02f005a 0x24743144a5981f2)) (q (w 0x296e2af8546923b 0xb7252ec1fb05bd 0x74c2a94a5f818e 0xdb2531c57b14c3) (w 0xbc1cd46bb8d76 0x156a532c5510aa6 0x245c2ad4a67872e 0xef452a49178aa2))) (q (q (w 0x7e42c04a698846 0x29b609e84ce94d7 0x18a235fc6bf06d9 0x1d143014a6f8a1e) (w 0x29ce22785c294e3 0x151c2a681e90ae1 0x1d6e3ad862894eb 0x1f420686d10a39)) (q (w 0x27b64f6836c8da3 0x18a237bc70b0ded 0x237c37848fd91fa 0x237e07c82ca8de3) (w 0xc7a526ca4d0a35 0x240428e4a7791fa 0x1472480c4e314de 0x285426649039206)))) (q (q (q (w 0xdfc2054a158c52 0x29e62b985be94df 0x8a53dc07d02e9 0x6b4295402383ee) (w 0xa5e0d582968a57 0x17e20eec1a703b9 0x15042fd45f98a82 0x14be0d6852e8bf7)) (q (w 0x85a14ac1ab0529 0x6a410d42178352 0x8660d482188437 0x24da0efc1a703bd) (w 0x6ac14949378a7a 0xad62a082b48527 0x16122c0c53d0b01 0x14fc2d145858a7a))) (q (q (w 0x160e29e85828b47 0x15b2106c1a10419 0xd7c1c5456d8a6a 0xf3e1b083ce8717) (w 0x15ba1e6c3610799 0x14d42b8456f8a6a 0x17c629c85f08ae3 0x9f2140c1a30501)) (q (w 0x67c0e5427d8346 0x167e29b859e8397 0x119a235c36308d5 0xd8c234446786c6) (w 0x82e0d0820a88d3 0xe220e6c19f0399 0xd7c1c3438986be 0x149e0d28526870f))))) (q (q (q (q (w 0x14a2292c1a50a49 0x142448d4529834a 0x238628788e09237 0x9fa519c5031465) (w 0x1ff417d427f8346 0x1416282896885f7 0x29224b4c3611435 0xd8c5074a1b8a06)) (q (w 0x28b62848a2c941f 0x24024a8c50312a1 0x18dc00049018a12 0x18e631c80008c6f) (w 0x2317c62f0001 0x18cc00046318c62 0x18ce33381ae8003 0x6ba333c669035d))) (q (q (w 0x19b40d746698cd6 0x6be33781ae8cd7 0xdb2336c6b906d9 0x1b241d6436d8d7a) (w 0x18a63b38628875b 0x19521d6c7470759 0x1ad432b46558e16 0x19be3a686c28caf)) (q (w 0x19ca324c74d0c91 0x1d3433d46738e9a 0x18be3a7862e8cf7 0x19b2333c74f0ccd) (w 0x1d04318466d8e9e 0x19a63a086688c63 0x19da35ac7410d75 0x1cb436d46778e5a)))) (q (q (q (w 0x639680008d73 0xdb2335c72d0cd5 0x1c04371436d8e5a 0x1af638086fc8d77) (w 0x1afa31bc7010c6d 0x1a9c34046bf8e02 0x1a3e353868e8d03 0x3a31cc6a70c71)) (q (w 0x6d400741a7834e 0x6b60d6800e836b 0x3a0cec19d001d 0x6ac00741a98352) (w 0x6ce0d9800e8357 0x3a353c7d9001d 0x1fec00746c38fde 0x1b6e3fb800e8d93))) (q (q (w 0x3a371c7ad001d 0x1fcc00746fd8ffe 0x3e3b7800e8e03 0x70a003c0070385) (w 0x340e1400b8016 0x70e1b28526801b 0x14a2292c3650a49 0x14cc0e1452786ca)) (q (w 0x149629985248387 0x14ba293c5330a4d 0x7e449b45298a76 0x1c2e2898a588a5f) (w 0x1042396c5130ebd 0x252c26884a302de 0x1d843b189710dd6 0xf145374741948a)))))) (q (q (q (q (q (w 0x1d362ca85b08e8f 0x8cc0db85830b89 0x1d7e500874f936a 0x1d9e00580070355) (w 0x29123b7c33906b1 0xf1450b47ad92e2 0x1fbe1fc85c28fb3 0x1fce2b285671215)) (q (w 0x16d23fbc6450d51 0x18fc2da47fb923a 0x1ffe31b868c8c7f 0x5d249bc3d114a9) (w 0xf6a50bc41112ea 0x8cc4da4a5980ae 0x1d8a537c5bf0b8a 0x205440b8a230e4e))) (q (q (w 0x3dc079863894fb 0x18ea540c17714ff 0xde435b4a83868e 0x24742d84a858702) (w 0x289e2758a26923b 0x11f2543c69306b5 0x18fc1ad4a89818e 0x2a2e0f7863a8c7f)) (q (w 0xd6a546c7f706b9 0x81c4854a8f8d52 0x2a4e2b98a289523 0x2a1a48ac26f1229) (w 0x16fc2e2859304a2 0x184c4054a878ae6 0x1fee2ca87fa952b 0x107254bc04b0799)))) (q (q (q (w 0xe642564a9987a2 0x25a623289689537 0x18923fbc7f706b1 0x173c3124a9d8ea6) (w 0x2a8601381a6953f 0x15b2494c26f1251 0x288a551c6670e3a 0x178c29188f70e46)) (q (w 0x16742cd890a8e47 0x2a9e2b98a64954b 0x1332554c33b1301 0x12b2555c13309d6) (w 0x15742df4aad8052 0x27b42344aaf8c06 0x132c201851893db 0x1bac4b88947093a))) (q (q (w 0x2ac63b08a451246 0x15b2559c42d0eb5 0x23fc3018ab583e2 0x2ae6291858a956f) (w 0x147255dc45f1561 0x251c267840d02d6 0x291449189710daa 0xd620b5c815078a)) (q (w 0x108c5004abd8326 0x16dc0f58604957f 0x16543104ac18ad6 0x2ace2718ab29587) (w 0x15422cfc72b0b3d 0x2b161c8872b8aea 0x18844f4c55d13d1 0x1d8447485e30c06))))) (q (q (q (q (w 0x14642118a4512d6 0x205c40d8923128e 0x1542559c4e31566 0x10b40b543918722) (w 0xecc1d785be82d7 0x11a435d870e958f 0x122431046bb8386 0x10a421289ed0b26)) (q (w 0x251c2678519016e 0x2914491897112d6 0x203c40a83c50fb2 0x2aba564c499100a) (w 0x10a421289ed0912 0x133c28c80b70846 0x248c4748971128e 0xf143ec8761148a))) (q (q (w 0x203c24c8ac9102a 0x205c559881b100a 0x5c208416b82d6 0x70a4f6c3810942) (w 0x11c208859106fe 0x1c3c4f6862b0082 0x10a421286bf12da 0x1b544a384cf0a32)) (q (w 0x248c37589710e4a 0x20541e28761148a 0x2024558846108b2 0x2014407816b08b3) (w 0x5ae2718ab30f96 0x79c00982c50395 0xeb4207854b0c12 0x19dc1b684290aca)))) (q (q (q (w 0x23a438a8805101e 0x1afc1a381ae83cf 0x188c0f885650542 0x11ac2f18a110c06) (w 0x164c27881e70dc2 0x23a43e58805101e 0x248c36a8a4512d6 0x127425080b3090e)) (q (w 0x19de1bf87610dd6 0x2abe1f383e30815 0x1dc4022807b0c71 0x108c228840f0816) (w 0x1ee3e588050b7e 0x1dc62a18811157d 0x102c02280170c71 0x1ec3b84ab1881e))) (q (q (w 0x128424e80b31562 0x20143e5880906fe 0x180c2ae85650d82 0x79c370846b0bc6) (w 0x121c0598677155e 0x23a436a849d0942 0xdfc3b089230dd6 0x5ac40d8805101e)) (q (w 0x2cc235407b9012 0x20620f3c49d0942 0xfc41ec4677952a 0x1d844748ab68ee3) (w 0x2ace30988189563 0x2ac6336871d1561 0x147c250816d081d 0x178c558842906f2)))))))) (q (q (q (q (q (q (q (w 0x2014407867709e2 0x169c404816b1036 0x1b543b086eb00f6 0x1ee2768923128e) (w 0x19de3018ab50c0d 0x188a55ac66d0e3a 0x6bc2ce85b5044a 0x1c3c29285d50536)) (q (w 0x2b0430185690d7e 0x23a439d85e31422 0x269c522896b0ec2 0x186c3014ab78ec6) (w 0xd545084abf8b62 0x6bc2fe820a9583 0x29f42c683c9043e 0x16542da8ac10386))) (q (q (w 0x1c943e5880f102a 0x1d8c4d38a4512d6 0x19f42af870f102e 0x15ac2b486b50d7e) (w 0x203c27884ed157e 0x269c3b088e9100a 0x248c4a3851f0ec6 0x206c03d8817085a)) (q (w 0x174c05c846680f7 0x51c34c45fd8baa 0x10a40c6851e957f 0x201440785e31562) (w 0x150c2d38923128e 0x5ac405881b1566 0xd6a559c4ed09e2 0x6bc1a38623044e)))) (q (q (q (w 0x1f2c407851705ea 0x102c02283ce9593 0x17f42a28523081e 0x25b436686df1592) (w 0x159c2b286b50d7e 0x203c50885e30c06 0x1cec31486b3100a 0x29144b5876111d2)) (q (w 0x13b427889230daa 0x10a42168ab10a8b 0x13b42788805101e 0x15144094ab18bc6) (w 0x206424c881b1566 0x5ac405807b0c26 0x165456085b48a8b 0x151440b88f7156e))) (q (q (w 0x20642f18ab10a3e 0x203c27884ed0c26 0x202c40d87cb100a 0x23a403d849902d6) (w 0x269c49189470ec2 0xcec311407b8ec6 0xfac1f1858a8a8b 0x2ace31d87209563)) (q (w 0x25ac31286171485 0x20642f1880b148a 0x5ac405807b0c26 0x178c561407b9036) (w 0x290e01b820282d7 0x2ade2ad83b30aa5 0xd72560c07f0d6d 0x164c2e34ac98d52))))) (q (q (q (q (w 0x2b361bf849c9597 0x2a9417b825906ad 0x189c31285ef0bda 0x166e2cd85b0959f) (w 0x2032565c55d1595 0x15d4537407b80f6 0x13e41ba4ad186de 0x17843084ad389f6)) (q (w 0x25ac1ac862505c6 0x147438687050d66 0x832543ca870846 0x2a1a56ac6690cfa) (w 0x186c2c54a878ae6 0x2b6625284da95af 0x16fc5378a6507e2 0x14a42b9855115a2))) (q (q (w 0xb7c154829695b7 0x2a4c40b4add85c2 0x2b7e4088423085a 0x128a570c2e30c21) (w 0xdd2571c46301e6 0x10945604ae58afa 0x102c208845b0852 0xdfc4f68ae3093a)) (q (w 0x12cc257837493db 0x2b9e2bc85509583 0x29921c8c5790721 0xdd2574c5510762) (w 0x17ea25dc4bb0972 0xc1430882dd055e 0x3b407c87911002 0x6344824aeb81ca)))) (q (q (q (w 0x2bbe19d835895db 0x108c56d8143157d 0x1c0c27a851f0f5e 0xe6420086451426) (w 0x1ec29485730aa2 0x2afe19d835a8f5f 0x12dc3c881870f5d 0x1ec200857315d2)) (q (w 0x10b457647af8a52 0x17523d7c7af102e 0x18ec10585eb04e6 0x2b6e3e5880f0d02) (w 0x1b0427685e90c41 0x16d410f856315b6 0xf0439a858d0b62 0x29f421685950792))) (q (q (w 0x148c402880f102e 0x1cec32287510e5e 0x205452287250ec2 0x100c56b85fc95b7) (w 0x1c7c36f8a7506fe 0x109427686bf12da 0x148c28f8a130852 0x1cec38a86450e06)) (q (w 0x63452287250ec2 0x1ebc4098adb0b4e 0x1ec2ff8805101e 0x2054406880b1032) (w 0x1bb436a89ec8f5f 0x72c31b867893db 0x12841e481e9003a 0x151c2a68ae30e5a)))))) (q (q (q (q (q (w 0x2014407837f13da 0x72e37685230f96 0x137403d8adf0eb5 0x1e4425b880883d3) (w 0x284c38a81870396 0x7a440989230ec2 0x137440a881900f6 0x7320e5c80d0f5e)) (q (w 0x19ec10541e98cea 0x1cec2e946758c66 0xa34170475b8ec2 0x25a24f6c1090f5f) (w 0x61c50d496988ba 0x20243c8c4b70f22 0x138c40c807b1576 0xcec33841cb8396))) (q (q (w 0x72e0e5880c9577 0x1d963b2845f1599 0x2a1a566c4230b85 0xed45684a878676) (w 0x2b6e075817295af 0x1164406879100f5 0x1f2c402880f09c6 0x2a5440681cb0b92)) (q (w 0x15f4537407b8396 0x11660c68a128397 0xe4c2a84791901a 0x27be02589ee952b) (w 0x151a56fc13d1465 0x199c3424aed8a46 0x96431d468584ba 0x127400f838895e3)))) (q (q (q (w 0x15420e4af3893e 0x2bde2f1860295eb 0x11b457cc1091461 0x9c1ba869903ba) (w 0x107c1dc83d107ae 0x7e41c9881112b6 0x35e06b80ce8d33 0x12b23a2c7450a35)) (q (w 0x19b4362481188ae 0x2bc612a8af08cdb 0x2bee2b381c70a91 0x107257ec0f902ed) (w 0xddc2a34aff877a 0x2c0e01381dc9603 0x1cf635f873d0be1 0x27e21c4c01b0711))) (q (q (w 0x1d420e4b0587de 0x2c261f885be960f 0x2c2e222857312b6 0x72a4e8c44513a1) (w 0x27f20e5c3750892 0x296420f49fd8892 0x12f252cc39312b6 0x7a2586c36f06e6)) (q (w 0xfc43a741e983c6 0x2c265848a6e8e9f 0x18223a7c74f1401 0x1c2428f490f921e) (w 0x157434c84230b62 0x1a661c98a950ab6 0x269c2c6873513dd 0x29143b18a7d0e4a))))) (q (q (q (q (w 0x1ec402880f0a46 0x27be40a88170b2a 0x1ec40386991019 0x12841c4899c8d33) (w 0x5d21c4c7610dd6 0x82409c858f008a 0x19bc53f838894fb 0x13b421c86c112da)) (q (w 0x248453e890509e2 0x202452286290e4a 0x16544f788130d32 0x1f2c402880f102e) (w 0x200c27884ed00f6 0x138c40588150c2e 0x2a521c4c80d0f22 0x157453746998ae6))) (q (q (w 0x10741bb83d10a8e 0x105c26d49ef883e 0x1632587c4ad14ff 0x174c2ec861b0632) (w 0x3940958b0f08ae 0x27bc03a899d02ea 0x108c34c88130a46 0x1c5449087030a3e)) (q (w 0x18a432287250e72 0x200c26e8a450ec2 0x14a41c488150c2e 0x20343c884e31016) (w 0x2c4603d88071032 0x148c53e83cd0b15 0x25b455a85930d96 0x15741d384230b7e)))) (q (q (q (w 0x248438186030a3e 0x18a4322872511d2 0x178c2d38a450ec2 0x203c5888a7d9036) (w 0x200c27884ed100a 0x14a41c488150c2e 0x20343c884e31016 0x2ad6404807b1032)) (q (w 0xdcc1bb8aeb0941 0x14a42b98a6f0aa2 0x2c461d3854695d7 0x4e431c86c10746) (w 0x26740ba80f701e6 0x204c29189ef00ea 0x1c0c28f842315d6 0x191437587151242))) (q (q (w 0x201440787610c52 0x205403d88070f96 0x20144078a7d1032 0x200c03d84f109da) (w 0x14a41c488150c2e 0x20343c884e31016 0x299a03dc819156a 0x184c03d438983b6)) (q (w 0x1e4440684e31016 0x1e46248848080f7 0x1f2e06580c31461 0x200e2a883b9122d) (w 0x147a403c7430c05 0xe3c573480b94e2 0x204e0f981dc901f 0x147c30485af06b9))))))) (q (q (q (q (q (q (w 0x19144a388e90d52 0x1ea28fc9230ec2 0x127a03dc80d031a 0x117c24e480d88be) (w 0x132c37484a2902b 0x254e4a983208dd3 0x27be13e868f0d81 0x1ca2538c0eb1439)) (q (w 0x190c19047298daa 0x2ad62b9855094fb 0x18422fdc4950bf5 0x17b45524ae78572) (w 0x198c3024aeb8bde 0x2aee2718aba9627 0x19c2526c4f51499 0x20d258ac34909ea))) (q (q (w 0x111c1ed4b1785f2 0x8141254b198842 0xe5424889189637 0x15ac5524a039406) (w 0x1a4c55f456b8ad2 0x4d409c86388d27 0xbd41a18358963b 0xd641518624963f)) (q (w 0x273455f4b218686 0x4ec31b49cd8676 0xbcc1ac4b23826e 0x2c3e84b25866a) (w 0x174a593c82b001a 0x9044094b298bc6 0xfc420d4813804e 0x2c9e0038b268837)))) (q (q (q (w 0x92a595c0890499 0x9841254b2d84ce 0x2cc63098528965f 0x93a599c08f0841) (w 0x25ca59ac9e303be 0x93a4b9c81508be 0xa2c2ef4b37805e 0x2ce610d82468517)) (q (w 0x2a2259dc2670499 0x20ac5934a898922 0x2cf60a08160964f 0x2cf259fc08d0499) (w 0x2f40b34b3d81b2 0x7e40ef40bd82c6 0x2d0e0e882469683 0x57c0b0823500e1))) (q (q (w 0x2d1e12889f2968b 0x2d26099850f02e9 0x1e7a5a5c38f06e9 0xbac3318b4d896e) (w 0x19045838170969f 0x5c64ea831f0d46 0x2c1e4ed81c5049d 0x2d4626d80c30fd1)) (q (w 0x2624084810b0fd1 0x26245298b5096a7 0x136a529c92d13aa 0x106421089fb00a6) (w 0x27ec5294b5187ae 0x2c1e583854c94a7 0x2d562f585e91215 0x2d5e04780910fd1))))) (q (q (q (q (w 0x27125acc6690d99 0x15442ad855d038a 0x1cc445182f11662 0x276407284b1095e) (w 0x14241c98b5116a6 0x26245188991125a 0x184c49649c593aa 0xf44529895a9663)) (q (w 0x14a42a883b906ea 0x28c45a889c51662 0x27544c489910726 0x294c20c49c5925a) (w 0x24b44c48b51095a 0x20fa529c99113aa 0x39416582770c2e 0x276456088a305e2))) (q (q (w 0x1cc42568b5116a6 0x275452983d111e2 0x26242848991125a 0x1d0c2f1860696b7) (w 0x228c1788b5b02a6 0x2d445a989d91582 0xf444788731095a 0x24b428488a114a6)) (q (w 0x184c4c8898913aa 0x104c3a742f1925a 0x16ec116824a8827 0x9844cc45bb936a) (w 0xb8c3484a53836e 0x294c10d8b3505ba 0xd043af84150b76 0x50c3de89db02fa)))) (q (q (q (w 0x227c20984db0192 0x124c45185e3120e 0xe341bb89911582 0x2cc44c783731142) (w 0x12c439889c51316 0x275417883950fd2 0x24b430b883f1312 0x262417884a90a12)) (q (w 0x18941a087bc8827 0x92a2ddc4dd09f2 0x13e43de46918b7a 0x1cc6095813109b6) (w 0x276c4d38b470495 0xd042ca86230eae 0x1d7e25789888eaf 0x81c139856713b9))) (q (q (w 0xc8418f85470bfa 0xd0432188d70e6e 0x16ec3de87590ea2 0x24b4261851309f2) (w 0x121428487e7112e 0x94455f45678bc6 0x1acc4ed824b0b77 0x1dfc0bf8b070e32)) (q (w 0x108c3ab889f089a 0x1640a38a350f7a 0x178c2b384db00a6 0x20fc398875f1146) (w 0x263c20983d70c2e 0x27144c5892d13be 0x22844ea82f106ee 0x23b2209c5091662)))))) (q (q (q (q (q (w 0xb8c2a687190d66 0x159e17082dd038a 0x1a6c26e875113e1 0x9bc064831f09b6) (w 0x12dc46e85468bfb 0x3ac350879f0e2e 0x276413b8171063e 0x23c3f485fd0ace)) (q (w 0x22841ca8377083a 0x262c598898f13be 0x185c41f8341138a 0xf44472877f02fe) (w 0xbc41c6841306ea 0x275449689911312 0x15845aa45678a12 0x105438987570ac6))) (q (q (w 0x81410385670846 0x225c42a834113c2 0xf7c45083770fce 0x185c41f898b131e) (w 0x104c1ba89df0b2a 0x26444c482f1071a 0x24b44e28b310a12 0x50c3f4456793aa)) (q (w 0xe5456984db028e 0xe34209837507a2 0x27544c8898905e2 0x12a42b345fd925a) (w 0x1ef4098889f13b6 0xbc430b883f0bfa 0x159e284892d1312 0x2d4c4ec827702e1)))) (q (q (q (w 0x178c45146a181ca 0x1e7c39d84b70baa 0x5c418f80eb0d3e 0x5c6284898904ee) (w 0x28a417080c909b5 0x151c2a6855d038a 0x24ec30785828d3f 0xb8416e81cf0482)) (q (w 0x1c64321831f04de 0x1a840b889d90d3e 0x23c3bf87e902fe 0x111420e89db11ca) (w 0x1ef409883410ace 0x263c30b883f0bfa 0x2284209837507a2 0xddc1ca838d1662))) (q (q (w 0x27544c4899105e2 0x27144c58509125a 0x26445ab891882e3 0x24b4236847713aa) (w 0x276c0b88989094a 0xbc64ae835c82e3 0x107a1c6c0c50355 0x234c20f4413935e)) (q (w 0x17f62cc86228acf 0xb7a34fc4770739 0x69c12746a183ae 0xbac17847138352) (w 0x156c0fc81dc85e3 0x2d3c41341dd8aa2 0x1cc61c9855a8e33 0x12b20eec39303b9))))) (q (q (q (q (w 0x19b41c347378f22 0xfcc22a438786be 0x175e39c85d688ab 0x229a336c2770591) (w 0x1d5e29d853d152a 0xe4c4fa85671461 0x124425289188acf 0x1fa61e9841c8ebf)) (q (w 0x234e1b285331375 0x156a46bc3bd0b21 0x1812476c0270052 0x1ce42ec49078bc6) (w 0x24ee21185b4925b 0x107a4aec42315fd 0x26262248a6f0766 0xc724c5c5730aa5))) (q (q (w 0xf6a19ec271067a 0xecc1cf498f87de 0x26461d8839e8767 0x16fa4d7c5230ba9) (w 0x25e403d49c58afa 0x275607c849e92f3 0x1f1a4ecc3490f79 0x10324edc8490262)) (q (w 0x279c31449dd885a 0x18dc33f49df8676 0x1c364467f8416 0x91a4f0c8b30016) (w 0x69c00580070352 0x1f524f3c00b000e 0x28a6421800b000e 0x92c12380531541)))) (q (q (q (w 0x28a60068a289543 0x2c1e19886150529 0x279a598c2150351 0xfd44da49e7801a) (w 0x2d3e2e085c5168f 0xe6a3a2c7450c0d 0x7d41234b53956e 0xddc2ad4b5583f6)) (q (w 0x10bc21f886e96af 0x2d760ea824e96b7 0xe725afc3c50815 0x7541704b6188f2) (w 0x138c27a87ba96c7 0x2d9e2f1887096cb 0x1cda5b4c5e30f15 0x31458347378c2a))) (q (q (w 0x148c4164b6b8662 0xf1c1df8a0e96db 0x1c61fd8070941f 0x9324d4cb651351) (w 0x154a5b2c8ed03b2 0x9325b7c6150a52 0x2dc61c680250056 0x29ae30883b914d5)) (q (w 0xdcc2294b738bf6 0x2dd611e82da88a7 0x16ca5bbc42d0a39 0x1b542064b798abe) (w 0x2dee28683c51246 0x133a5bec0750495 0x11441ba4b7f878a 0x23c048838c9703))))))))) (q (q (q (q (q (q (q (q (w 0x2e0e12682db05be 0x2aea48ec5951239 0xee42c24abb82e2 0x154a5c2c60f0402) (w 0x1423e4b878af6 0x23420e4b898736 0x64c1758a8c9717 0x148c4868762971b)) (q (w 0x2e3e1db8584921b 0x16025c8c2d7049d 0xb6a1dbc3b70d22 0x1541234691855e) (w 0xb6c062829680ab 0x154126429785be 0x7fc0fc824c80ab 0xecc1db841e9727))) (q (q (w 0xede1b789888767 0x26261b783db11a9 0x2b6a5cac57f169d 0x10b44104adb82fa) (w 0xdcc25f4b979062 0x129c5444b9986de 0x169629f85a49513 0x2cf2536c50f14d9)) (q (w 0x343b34b3d8696 0x112622489c48ecf 0x20324e2c51313a9 0x42c5b1480d8a16) (w 0x1d1e286874693ab 0x29ea555c50f1555 0x14345134a7b8a2a 0x24ae287892a944f)))) (q (q (q (w 0x2bf2571c51315c5 0x14244914afd8a26 0x234e0d288d296c7 0x1d9239ec5390e79) (w 0x68433f47658a1a 0x29ae4cf8a6a8cff 0x2e5258ac18f1629 0x70425d4b95836e)) (q (w 0x28ae0df8a2a9737 0x2a9249bc36f126d 0x142c3744aa58a6e 0x15ae29a856a8dd3) (w 0x1fca575c53715d5 0x144c54047f38a6a 0x1d0628a87408a27 0x44608880050225))) (q (q (w 0x2772089c50b1029 0x185c39b48158a0e 0x27762838b768e6f 0x1f62529c1bf14a5) (w 0x142c4b947d98a1a 0xece4f183b28a17 0x25ce318864b0105 0x2ab2514c8431451)) (q (w 0x75456e4a81804a 0x2dde2918548955b 0x2d06017854f1681 0x2e763b5842f0f6d) (w 0x91c02a822d0435 0x2e861b789b4973f 0x2d3a293c7110a4d 0x14fc2e04ba38aba))))) (q (q (q (q (w 0x10542ad4ba58a7a 0x2ea601282de974f 0x29aa2c1cba10b05 0x26241cf4ba183ae) (w 0x2eb65d082de9757 0x16125d7c0591541 0x15ba55bc553156e 0x26a4285456f9566)) (q (w 0x1dfc21888668a17 0x2ace14282da8863 0x2ec630882af05b9 0x232a5d9c2870a51) (w 0x23125dac8bd0abe 0x1c4a5dbc8b90abe 0x3437e4bb9801a 0x2eee45b80070016))) (q (q (w 0x21da5a9cb530ab5 0x2ef64508887101a 0x16425dfc5e31105 0xff45374bc1878a) (w 0x30c0a74bc38b7e 0x2f1e08382dc978b 0x22ca5e4c45f0ba5 0x27825e5c8b70bc6)) (q (w 0x2c00686fd0bc6 0x6b24f0cbcb000e 0x14ec003800b001a 0x2f360eb8ab69797) (w 0x69a5e7c2830ecd 0x178c4634bd1801a 0x2f56110867497a7 0x20d25ebc1a10096)))) (q (q (q (w 0x148c52d4bd98bc6 0x4bc096863897b7 0x4be0748638825b 0xcc25eec34913e1) (w 0x1b025efc34b0506 0x9c5d44be195e2 0x2f7e0a28bde9753 0xa3419880c305b9)) (q (w 0x160e2c18b4e97c7 0xb6a5f2c10905b9 0x1d4c3524be783ae 0x2fa60a58aa08ea7) (w 0xb2a5f5c5fb0c21 0xc0c5e54bed84ee 0x1c3804bef85fe 0x2fc6455800d0016))) (q (q (w 0x2fce00680070351 0x22325fac1310f75 0xf144434bf78a46 0x4f45fa4bf990ce) (w 0x3e4075879a97eb 0x5c450988a097f7 0x34003895897fb 0x3b441d4bff8016)) (q (w 0x3b44114c018f2a 0x3a5fdcbfb0f26 0x22645ff4c038016 0x3400386c297ff) (w 0x1712602c8a70016 0x145450b4c07889a 0x302607c82cc942f 0xad256dc13115b5)))))) (q (q (q (q (q (w 0x6141ac42b5892a 0x11c1064c0b85d6 0x6ba106c31d063e 0x303629c81e50546) (w 0x303e08081050351 0x5840ae806b09f9 0x2ef63768bbc9823 0x103a546c2ed1519)) (q (w 0x254c2674c1386fe 0x8e411980a292a7 0x305626e81628473 0x218c495807511a9) (w 0x1a8c1de83c50c82 0x1afa351c32112a6 0xbe455e495389da 0x2a0e1a18a82982f))) (q (q (w 0x166a60ccba91285 0x2bc439f459b8866 0x13c427686c09837 0xa8c60d85f0983b) (w 0x307e54186229837 0xa5a4a9c4f112a5 0x7645334c218b92 0x308e1d3860294cf)) (q (w 0x2ada612c01d0399 0x250a613c5531726 0x18043114c298282 0x18742d94c2b8b66) (w 0x22c4d64c2d8c0a 0x26b603a8afe8117 0x265246bc20511ad 0x1c9c2c64aff810a)))) (q (q (q (w 0x30c6271851c985f 0x271a619c08f0495 0x7541264c358122 0x30745094c378122) (w 0x1c0c58f8a410c76 0x30e632286a90c8a 0x30ee04383d70839 0x184261ec1390c55)) (q (w 0x7445c34c3f8ae6 0x167e334859e970f 0x310649f822d169d 0x310e2ca8c2f0ec5) (w 0x1f8253eca7d0c51 0x1fda622c26504c2 0x24e2284c509031a 0x1b8423347f784a2))) (q (q (w 0x17542ec866b0bd2 0x1ce41038135027a 0xcec52289df14ee 0xcec28488768cd7) (w 0xb3c00c899c988f 0x81c09a88d301ea 0x19ac0c686970412 0x21dc31489df14ee)) (q (w 0xcec3ef887902e2 0x63443b4c4984ee 0x29dc16187329897 0x25ec09e8c471896) (w 0xcec411861310ea 0xb94624887e92f7 0x25ec4418c4705d2 0xb3a4bdc83b1046))))) (q (q (q (q (w 0x161c2674c47838a 0x1d458d4c498c4e 0x93258dc1750642 0x23f458d4c4d80ea) (w 0x254c0d748fd8cca 0x24843218b1a989f 0x31460e282449637 0x18aa618c43f1861)) (q (w 0x8141244c5381ea 0x315e309887498ab 0x2f8262cc2e30a11 0x19cc3194be18866) (w 0x316e24b81668ce7 0x107262ec05d138d 0x29ea22ac8d508aa 0x125451546658cca))) (q (q (w 0x22044bb8c3f169e 0xe942b8497790fa 0xdd22b8c5490a9a 0x28ae2e189a307f2) (w 0x18cc61ec1351879 0x314e0788c5298bf 0x6bc29285e70ba9 0x124c51545258e1e)) (q (w 0x18a60b886288e1f 0x31861ac8a2b8d66 0x21dc41d833b0a11 0x284c2718c5698c7) (w 0x21dc0c6887702e2 0x3074611890498cb 0x1d4431182270c76 0x1d4c3228aa90e86)))) (q (q (q (w 0x21e4428818d0676 0x20ec43b81710fbe 0x31945df8883110a 0x221463182f705ea) (w 0x25ac624832098c7 0x1aa4355869b129e 0x14743518a6898cb 0x1d640eb8c4914da)) (q (w 0x2c6c5c186f90e1a 0xd6455f82e304a2 0x21d4271813d18ca 0xcec0b8861310fe) (w 0x25ec43b818d1076 0x138c632887e8d47 0xf145364759827a 0x4f458d887f0df2))) (q (q (w 0x1d6455f82511076 0x20ec19d817109c6 0x1a8c4318877031a 0x168457246a398ae) (w 0x2e023acc5c30b8a 0x2b963ac8a69889e 0x2602351c6a31011 0xcec58dc17104a2)) (q (w 0x102a624c83b1703 0x1b041e7837b0852 0x254c38f4c578d9e 0x24342a48571074a) (w 0x2acc60c4c658a46 0x714126829700aa 0x1d8438a8a1318ca 0x2afc17181eb12ee))))))) (q (q (q (q (q (q (w 0x21fc6248a2b06b2 0x21dc0b8887910a2 0x318c2ff883b0676 0x25ec40486a31106) (w 0x5c44c049778b4e 0x20ec624c33b1833 0x2bc4139820c98c7 0x1a4051420d8d02)) (q (w 0x20ec19d8c5898cb 0xb6c02a8b7098b3 0x19aa5b8c1d70d42 0x1d4418c86230bd6) (w 0x148c3228c4311fa 0x21e462c8b7110fa 0xcec43b81710fbe 0x25ec40488831076))) (q (q (w 0x94443f85950d46 0x25dc4408c6304b2 0x29ac1578b728cd7 0x21dc0c6866a8d47) (w 0x2384494831e8cd7 0xd6c354865b0d36 0x148c2ec483b827a 0x25de02a8b3891fb)) (q (w 0x8045304b39839e 0x15d422885c494c3 0x2914392859098b3 0xac416d4c638a46) (w 0x73c14b4c678556 0x26b64d6858e98d3 0xa02635c2ed0f61 0x138c44a4c6d8ffe)))) (q (q (q (w 0xd2c1a68b2698df 0x18c432c813e98e3 0xd7c1b184a2827f 0x714126807a8cb3) (w 0x31b2639c25100ea 0x171205ac1a3016a 0x95c1ae4c6d8afe 0x1c2a63bc2e918eb)) (q (w 0x278a51bc0f9146e 0x138c3124c79811e 0x31f61a487b698f7 0x4fa63fc2e50c65) (w 0x24fa640c07f0102 0x1412641c237045e 0x93a282c3790852 0x18f46234c858122))) (q (q (w 0x15cc4184c478cbe 0x10b43c44c87905a 0x15623bccb5b0ef2 0x10bc432457b8af6) (w 0x2a762718a9c96b7 0x3226107825f0495 0x272e4e58b170f25 0x93258bc7e3027d)) (q (w 0x2fca645c263039e 0x2c0a74bf38016 0x131c24f414f801a 0x248c50987330dda) (w 0x1e341768772898f 0x1dc602e8770991b 0x1df2647c1a705b5 0xd243e34c9189c6))))) (q (q (q (q (w 0x1f1c09988909927 0x13cc27786c0992b 0x13ce1a4875289df 0xa5a64bc13d0e65) (w 0x14d43014c9983a6 0x3e44124c9b8a72 0x4dc35b4c9d90ea 0x32863208b48993f)) (q (w 0x133a632c26918c9 0x2914481897107c2 0x5146144ca389c2 0x32965418c1c9853) (w 0x300e003800d1805 0x57a653c13d1039 0x323a27cc4f901c2 0x292444a4c8f8356))) (q (q (w 0x3f632880fc9493 0x2562328c3a70e79 0x188a39ec1450282 0x9dc53b4ca98546) (w 0x133c4b484cc9957 0x32b6176860892d3 0x18da657c37f0a99 0x16544374cb18086)) (q (w 0x27ec0af4cb390da 0x32de1a587e0996b 0x21ca635cc6b0f91 0x2eea65cc82105da) (w 0x1b8a65dcb2705da 0x32f60058007001a 0x2c003800d0db5 0x1f8c429890a997f)))) (q (q (q (w 0x21744854cc19112 0x2d3a661c7f5115a 0x223a662c5c1046e 0x8d40af4cc789c6) (w 0x8cc04e4235869e 0x332e22d86b69993 0x333609d83cb09a1 0x1daa114c22917e5)) (q (w 0x1ef23b5c1830316 0x3b42634ccf82fe 0x2c00387e4898f 0x22bc65f4cd1801a) (w 0x33464458cd0997f 0x2412601c7831805 0xfbc02f4cd3885a 0x335e1b984c099ab))) (q (q (w 0x1e2a66cc14709b5 0x231a66dc871085e 0x1d5c4014cdd9422 0x326266fc5430726) (w 0xccc0b04c998372 0x338e29e855099c3 0x229a66eccdd1191 0x2eec5e789e111ee)) (q (w 0x23da453c283197e 0x1e34484878916d2 0x2c0038bd09213 0x2da62af890e93c3) (w 0x281a5e8c577169d 0x20f2503c02d0952 0x2832672c7b30266 0x2dcc14b4a0d81fe)))))) (q (q (q (q (q (w 0x2f4c4d74297933e 0x27ca673c8c71182 0x16543aa4ce9887e 0x33b60ff855299d7) (w 0x1f0465e4cef83a6 0x32f61eb8c8e8f83 0x284c48284f51739 0x33ce2f1891099e3)) (q (w 0x304a606c19f1819 0x14345af45118a22 0x143e2878ccc96bf 0x29025d8c2ff1761) (w 0x140c6184a418a0e 0x26665d289989827 0x19d22b7c5350add 0x6845ea46758342))) (q (q (w 0x167e29b859e97ab 0x26e258bc853162d 0x6fc3ac49b98346 0x2b960df8ae48eb3) (w 0x1b4a5b9c99f16e5 0x267c35146d38a1a 0x145628a86648d47 0x1c3a332c50d16fd)) (q (w 0x9a4572470f974a 0x140e2818a9c84d3 0x25a2526c18f1499 0x141c62b450d8a1a) (w 0x114e1b884528a0f 0x21bc4358b6711ed 0x232467388ba92d3 0x242621f8908953b)))) (q (q (q (w 0x2fca540c7911501 0x165444e4ae5845a 0x30c624884da96ff 0x1f1a0bfc17f1691) (w 0x1964428417d82fa 0x333614681aa98af 0x2ed64878a111769 0x1dfa2c1c5831331)) (q (w 0x33723b5c76b199e 0x291c3d94999976a 0x10f435f4bb5907e 0x286c3098890999f) (w 0x5f60be87a499eb 0x2d3c2c181f912ed 0x1524010838699ef 0x158c2b0890a8043))) (q (q (w 0x33e621f8c909217 0x10de0d78437199d 0xc7a634c1b918d1 0x2be21a0c3410262) (w 0x19c1ff4af988f2 0x333e0e289c680cf 0x2fca67dc37714b5 0x24244824cfd841e)) (q (w 0x24aa484c76111d2 0x212a67fcc1311f2 0x3406424884519e6 0x2f92681c1cf00a9) (w 0x1840cc4d058522 0x1e9a0ccc0a50142 0xbe43d287a119e6 0x34260c987949a0f))))) (q (q (q (q (w 0x305a685c6131079 0x343642487a50676 0x1854683cd071331 0x1e7417c8b689a1f) (w 0x343430984e3111a 0x6343228a130d52 0x1b0a683cd0f1a0e 0xcc2679c6c919e6)) (q (w 0x94445389810666 0x265c51a8c791912 0x1d0c211808512d2 0x1914482890919a6) (w 0xb8c4cc48a7842a 0x341c4538cf31342 0x2242453c18d00f6 0x63450d89098c2e))) (q (q (w 0x188a453c615114e 0xcec55485e30b5a 0xcdc4c04969917a 0x1afc36081af15e2) (w 0x233c46889110916 0x10e464d89690abe 0x1c5417b82f50866 0x241450987430ea2)) (q (w 0x63432287611332 0x2602467c8a71a02 0x188c3f98227031a 0xbd427884ed0c06) (w 0x26643a987430ea2 0x22ec42e87f50c8a 0x233c19d88c717a6 0x2b72467c8a71a02)))) (q (q (q (w 0x342a468c2e1019a 0x184c66049699436 0x10e412c8255163e 0x2aa435484f109da) (w 0x191450989051436 0x229c467818d12d2 0x21403080a2914f 0x63467a4969832e)) (q (w 0x4a2453c8cf114e 0x152467c0d3032e 0x19244b6499984a2 0x4a2324c4390106) (w 0x5c658403b8076 0x229c40d49a1835e 0x265c1288b149037 0x1394481842d10e6))) (q (q (w 0x31e640d88a71192 0x2144f18c891775 0x1c0c10a8c130f1a 0x31e43e48bdf0c8a) (w 0x206c10a88a71192 0x32c630b889498f3 0x284a63cc8a718f2 0x4240674cf389ca)) (q (w 0x132c22f8457110a 0x2eec1de88cb01b2 0x3224645841d0c2a 0x1e342118873011a) (w 0x138c609890313ba 0xa344648cf30f92 0x1bdc32287030dfa 0x229c63c8cb11246)))))))) (q (q (q (q (q (q (q (w 0x1c0c2804cb19036 0xef405984d099eb 0x184325805f0c62 0x81467a878d0106) (w 0x5c16e826f1496 0x238c09e892b01ca 0xfc40d8401011e 0x1f2449186f70c82)) (q (w 0x1ff4430889519e6 0x1914354835d05c6 0x229c658884d1192 0x138426f890a99eb) (w 0x21cc21689dd0b6e 0x260419b833519ea 0x1c0c45a88610ffa 0x232445f86450e5e))) (q (q (w 0x229c44a8cb1109a 0x19a414c8bba9217 0x322c125864b0422 0x22d43fe84010106) (w 0x20e3c68085007e 0x20c325ccd310e5 0x964471892b002e 0x242c128825b04aa)) (q (w 0x248c320881b112a 0x229c4648cb1109a 0x107421189048107 0x20c40d808f07ae) (w 0x242e65483588107 0x229c46480830c95 0x192621f86488107 0x232a654c3370c75)))) (q (q (q (w 0x115c22f80cf0522 0x34c31683bd09a2 0x24ac07287a900ea 0x1bf447184c7027a) (w 0x1bdc32088850106 0x225467987c91246 0x192c4538cb1109a 0x232a263c8a71192)) (q (w 0xddc0e2890d0c26 0x23420f88c5138e 0x2414211843f0f1a 0x22fc65880831036) (w 0x192c26388a71192 0x151a263c8a71192 0xcd42e8863b0ac6 0x29f45258469066e))) (q (q (w 0x11402186df09a2 0x1924360896d070e 0x1c5449186f70872 0x284c26f89050ec2) (w 0x328c320892b002e 0x21843fe8923192e 0x4f424c80a9116a 0xacc092830e870f)) (q (w 0x341417080cf039e 0x496084829108f2 0x23141de85ad1571 0x241426e84db1552) (w 0xe1c44a84771426 0x1c9409288cb0802 0x131c32588c9148a 0x32c442680830dfa))))) (q (q (q (q (w 0x229c46488bf1036 0x4964538a488107 0x142453b80e51229 0x21343e483390e66) (w 0x31e40928147061f 0xe1e041812b114e 0x52c3e48cf31129 0x229c1c386fd0282)) (q (w 0xad42ef44c78106 0x4940a1830e856b 0x229c1c386fd098e 0x20e0c680830256) (w 0x174c2b280b913dd 0x13b42f186030baa 0x1cec3928ab1163e 0x291450986a90e86))) (q (q (w 0x223c32285230ec2 0x22244298311057e 0x185450d8893111a 0x1ce2228072824b) (w 0x2cb2187c05d15e9 0x26a42794387810a 0x117c47e44c78f76 0x192617b8c7489e7)) (q (w 0x1fca325c2651a05 0x2c7c3018623044e 0x13b42f1833b1552 0x19143a887430d52) (w 0x206e4828a1307ce 0x229e13281cf048d 0x22343f188531035 0x49450d883d1126)))) (q (q (q (w 0x33041d1854a91c7 0x23f63f188530fe6 0x23f412989690ef9 0x9442118055038a) (w 0x23f448f87e491fb 0x305c17182f70f3a 0x13c42768b1f06b2 0x2aa435487151352)) (q (w 0x19143b08a13120a 0x20f4446807b0676 0x49450d88e311fb 0x217c3fc8c38824b) (w 0x188a471c5e316ce 0x49248ac6031596 0x164c60f491f8c2e 0xe9c1b285bf183a))) (q (q (w 0x1d6c17b81a30aba 0x178c50889c30c06 0x108c3b0873b0ea2 0x25a632287431936) (w 0x2e7c297841911c5 0x170c2e28915043a 0xd6412882f719ee 0x25a4425833b1552)) (q (w 0x1d4435484db08ae 0x24142118a1309ba 0x14be32287431936 0x30742c782070c75) (w 0x212c42f87f91186 0xbdc30d85e30742 0x14f448786030e9e 0x14bc1de8b090aba)))))) (q (q (q (q (q (w 0x1c942118b1f1936 0x284c48286a90e86 0x297a297c645148a 0x14bc03d474f819a) (w 0x184c0418125123e 0x274420c4125824a 0x224c4a684c68a5f 0x186409283111436)) (q (w 0xd2427a8752898f 0x52c0a686e30d92 0x108c51a46e38292 0x1ec1c3890519e2) (w 0x206a471c059028e 0x1b2435386c3033a 0x178c48a46a78faa 0x9440f5821f04fe))) (q (q (w 0x260453e83590536 0x108c64d833b14ee 0x241435487430ea2 0x2a40a18645176a) (w 0x4ac15f88e30d4e 0x49404184c70dc6 0x9fe17b8684824b 0x18b2263cb5b0ef9)) (q (w 0x492353c05b00a6 0x286c47e46e38c2a 0x2f92371c6e3024a 0x184c09242b5856a) (w 0x148c5e041258dc6 0x4960c681248dc7 0x332a40dc08d1659 0x113461d48e388c6)))) (q (q (q (w 0x4940c68a4891fb 0x247e0ea8c34922b 0x93412781fb19f9 0x26061f885c692d3) (w 0x16fa4e1c0051501 0x1a7a4f7c53d0a7e 0x338c401469f8212 0x29265308c989007)) (q (w 0xd7252fc251048d 0x6c455b4a6184a2 0x15cc5744a81834e 0x2ae64f781ca9553) (w 0x1ee443f8bdd1101 0x2bd60f98b949597 0x38a596c2151669 0x8c41364b5b8182))) (q (q (w 0x2f765cf85c2976b 0x305e0b8813d0999 0x227261ac18d10cd 0x99c4bc4c39831a) (w 0x30ee0c6888692f3 0x31d60c681850f3d 0xcec536895713e1 0x227c443889d17f2)) (q (w 0x1be435985ba92af 0x2fe41f98a6d0e1e 0x137427e8887113a 0x1be626e89570926) (w 0x19943d6c1710f59 0x31e60c087ba94db 0x24bc1f989790e1d 0x1e3a4bcc49309fa))))) (q (q (q (q (w 0x25e44ab4c99830a 0x1e8a37cc4dd0df2 0x5c450949578326 0x1be426e818d12f3) (w 0x137422c883e8df3 0x11660b886150df2 0x5c460580eb11b5 0x1fbe1f987ee8df3)) (q (w 0x191246dc305178d 0x5c4481464582e2 0x284e0c08c989207 0x2af25bfcb7f113d) (w 0x10b44484abd85d6 0xf145114bc790ca 0x255e4ab889c9817 0x32660c681810f79))) (q (q (w 0x25860b8896102e5 0x18ca62cc26718b1 0x272c1ae4cb185ea 0x1ee0b8807a9983) (w 0x1b423dbcaab0f6d 0x6dc5e846d1885e 0x1b460b886d097a3 0x2caa549c9ef1525)) (q (w 0x10b44604b2b83b2 0x15ee0e8857a9997 0x338e1cc81d90ab5 0x104420783c51995) (w 0x5043ee4ccb82e2 0x62c3684cf1828a 0x1b460c688a28317 0x2852679c18d104d)))) (q (q (q (w 0x2a2416e4a1582e2 0x2d9e5b3887299eb 0x6a23a2c1710e89 0x33de17089d50212) (w 0xb84171826f136d 0x5ca4dbc1d70d42 0x5c40bb417382e2 0x12760b8849c82ef)) (q (w 0x5d228dc1710a35 0x5c40bc417582e2 0x133e0b884ce82f3 0x132a266c1710999) (w 0x5c428e44cb82e2 0x14660b885188a3b 0x128a250c1710941 0x5c424f44a382e2))) (q (q (w 0x13460b884d0893f 0x1032498c1711261 0x5c4207440d82e2 0x102e0b8840a881f) (w 0x2672208c1710821 0x5c44c3499d82e2 0x260e0b88982930f 0x19c250ec1711439)) (q (w 0x5c4280467182e2 0x28460b88a108a03 0x2492517c171145d 0x5c447f492582e2) (w 0x1d860b8876091ff 0x248a522c1711489 0x5c43b1492382e2 0x292e0b88a4a8ec7))))))) (q (q (q (q (q (q (w 0x1cca0f3c17103cd 0x5c4557473382e2 0x2a1e0b88a86955f 0x2412579c17115e5) (w 0x5c44ef490582e2 0x2c560b88b1493bf 0x243248ec1711239 0x5c43ad490d82e2)) (q (w 0x202e0b8880a8eb7 0x2e32527c171149d 0x5c44884b8d82e2 0x1d560b887549223) (w 0x29da3a9c1710ea5 0x5c456d4a7782e2 0x2a360b88a8c95b7 0x1fea621c1711885))) (q (q (w 0x5c463147fb82e2 0x29360b88a4c98c7 0x328a639c17118e5 0x5c453e4ca382e2) (w 0x19660b8865894fb 0x29c251cc1711471 0x5c46554a7182e2 0x2da60b88b689957)) (q (w 0x33aa66ec17119b9 0x5c44874ceb82e2 0x291e0b88a46921f 0x49262bc17118ad) (w 0x5c4041412582e2 0x334e0b88cd28107 0x325a28fc1710a3d 0x5c448a4c9782e2)))) (q (q (q (w 0x24562fd8c3e82e3 0x2d7267ec1ff00a9 0x32844914b5d804a 0x1eb63d68a269943) (w 0x1ea680c6171125 0x1bb42504d038496 0x33d667a85de9a0f 0x1ea685c26100f5)) (q (w 0x9c0ef4d0d849a 0x117c3db4d0f8496 0x15c23dbc86310ca 0x1f40bb4d11838a) (w 0x34561e8895a9a27 0x147211dc20f0475 0x1840af48f991f2 0x15cc57a8b6e9a2f))) (q (q (w 0x34665b8807a95eb 0x34761718d1b84a2 0x2d4a68fc35b06b2 0x348612f8b2b0a52) (w 0x19a691c28517c9 0x138428e40678b42 0x1a411d4d25884a 0x4c40ba4d27869a)) (q (w 0x34ae0fd8c689a53 0x1a4617f8691187d 0x34b60018009021d 0x1ada697c65b1261) (w 0x1ada698c487016e 0x28c2246c48d0156 0x2a0c4854d3388ee 0x290a485cc1d0c76))))) (q (q (q (q (w 0x74e0e985770602 0x290e53c82331449 0x5ca69ac1f10add 0x2ae07381190156) (w 0x34de49189470a31 0x29a69cc41910e1 0x24843144d3b93f6 0x2b3a69fc1791a7b)) (q (w 0x18a432286b30ea2 0x6344504acf8676 0x350e4b58a449a83 0x30225d7c009175d) (w 0x48c0534d458d2e 0x5da6a3c06b02be 0x286c4494d499242 0x352e37f84f69127))) (q (q (w 0x353632f863d1811 0x6aa6a7c2250c75 0x26c26a8cc85011e 0x2e841224d5386ee) (w 0x355e12189b09aab 0x1ce20e807300bd 0xb740ea828d034d 0x75c2ad4d5985be)) (q (w 0x357601789b09ab7 0x1ea6afc45f1429 0x1bb40894d6184ca 0x359622f84d09ac7) (w 0x13426b3c5231189 0x1c5c57646f38de6 0x2c0038bb895db 0xc241838bf29773)))) (q (q (q (w 0x343e68782469ad3 0x1ea6b5c2771091 0x93c03d4d6d92fe 0x35c6047807a9adf) (w 0x25026b9c26700f5 0x22ec41886a10c1e 0x35de4a0807a9aeb 0x25d6206897514f5)) (q (w 0x24aa2bec57d0b89 0x2b2253dc13d0de6 0x117c2664ac98c8a 0x35e603a89c6899b) (w 0x128a6bdcb3500f5 0x1dbc3de4d7d88be 0x264c37c4d7f907e 0x1d8237cc8270f3e))) (q (q (w 0x6141784d818e76 0xebc2a842f181d6 0x191439743af94ca 0x151a6c2c5b71b07) (w 0x96c2da4d8786fa 0x362e07c87329b13 0x188a6c6c6ed0945 0x126c2084d8f9a86)) (q (w 0x29126c8c6d502f2 0x143c64f45d78bae 0x25c427484e709a2 0x29143ec838106f2) (w 0x1d6a1bcc3c50e82 0x16421c0c5390a66 0xde2287c1a1034a 0x117c3a0838106be)))))) (q (q (q (q (q (w 0xf1452287250a1e 0x5e420484a286f3 0x11342e1438189a2 0x22401980a48813) (w 0x28165028762993f 0x25126c9c0891011 0x20224a2c0350206 0x23326cac12916aa)) (q (w 0x80c04e82450afe 0xd6c171896504a2 0x5cc32d86a906b2 0x3654072802b004a) (w 0x56c3f08035128a 0xd341a58159064e 0x30a40958c4b0666 0x566271851a806b))) (q (q (w 0x52443a815b90ee 0x3940b9865b0e06 0x80e3358c4b0256 0x56a122c2631011) (w 0x196c0adc7031896 0xc9e335814910ea 0xd6c2bfc2270c4d 0x18dc59081af068e)) (q (w 0x1c1402286b312d6 0x5642718a330e1a 0x3c40ad894f10ee 0x21e4193817502e6) (w 0x4ac62588510fbe 0x30a40f088230022 0xc9e335814910ea 0x37c0ab8cc90fc1)))) (q (q (q (w 0x78c2e782c8919b 0x1b84319835d08d2 0x314c244834705c6 0x189c46681290002) (w 0x3c402286211642 0x1acc4b5807501ca 0x1c140ba8173099e 0x196c0a9894f0e1a)) (q (w 0x138c0ad815912a2 0x312c42887df10f2 0x440a488750256 0x30a401983271046) (w 0x62c988770cd6 0xd74358894702b1 0x18ca234cc4b05c6 0x1141ae8c5305d2))) (q (q (w 0x5d40b98a330d66 0x196c4a7870d0686 0x138c0ad81590ce2 0x4a406f87e1043a) (w 0x1f7c43c84690406 0x21d40958c4b10a2 0xcc19388230292 0x11a643b866b1852)) (q (w 0x55c3f0823b1011 0x22120abc25101be 0x18cc25d81ef0c12 0x274629834700d6) (w 0x1d402283591642 0x28cc359896b11d2 0x1c14383817502e6 0x56432d894f0e1a))))) (q (q (q (q (w 0x4a417184e302b6 0x21443ef88790406 0x52443a812b1896 0x21dc61480331046) (w 0x11a40ab825110f6 0x19ac01a83270002 0xd61e2818a8003 0x20abc34d196d)) (q (w 0x26c65a415b832e 0x62e04288088137 0x12f20d8c0d30362 0x8041dc812901c2) (w 0x1ac22780a68407 0x26c0708a688477 0x35243a54327832e 0x1574101860901ca))) (q (q (w 0x22144b283270b8a 0x312c43d823b0976 0x1d40ad8037032e 0xc9e625851e8407) (w 0x11a619984dd02c1 0x12ec4428965064d 0x220443b887b00d6 0x6c404d42038406)) (q (w 0x65c43d8203014e 0x26e6c9815b006e 0x26a0d8c0d302bd 0x33841ac409b848a) (w 0x12ec1ba896501c2 0x1c3435989fb076a 0x274211806b11ea 0x312c43d8245014a)))) (q (q (q (w 0x56c01b8877032e 0x124c608409b8136 0x32243f080df02c2 0x25ec04d81570c2e) (w 0x640481970002 0x1c0c0b084dd0a35 0x30a408a865b01a6 0x312c072802502ee)) (q (w 0x26c0ab8877032e 0x80e000807512f6 0x19a4343851f04b9 0xd64304822503de) (w 0x1c1c35988e906ba 0xb8c442851b0e1a 0x1f8409482991736 0x13741fd80690132))) (q (q (w 0x1f7c43c816102ba 0x21dc0cb80951896 0x44bd809b02ae 0x62c4a140998406) (w 0x56c04c80d31b26 0xac457340018002 0x26e39387628133 0x2d0a0abc5951b1d)) (q (w 0x1d8a0adc1d119da 0xf445a5418b8e2e 0x80e225841d083e 0x1472122c0cd0529) (w 0xa7431a4327887e 0x19a621688f287f7 0x2b2a338c1d91909 0x23ca343c7b909ea)))))))))) (q (q (q (q (q (w 0x96c67446b18872 0x293c358890a8e0b 0x1e6c5c6825904aa 0x1654382877b0002) (w 0x21443ef88790d0e 0x1aa42d388231896 0x21dc3a8872f0e06 0x1552000c87f0c8a)) (q (w 0x74412685c5082a 0x15563f08c450aee 0xbc2343c1ef1545 0x7140de8b4f04a2) (w 0x83c20a824a8d63 0x15446228555144a 0x1e6a2aac8850ae6 0x2ba42aa83070d62))) (q (q (w 0x22142b985530c22 0x2c24409841c8aab 0x12540de89d1169e 0x25ec2aa8ae90bf6) (w 0x15cc2a9887b1046 0x15560008881110a 0x312c43b84e30e89 0x17fc30b887512ca)) (q (w 0x191448946b192f6 0x15545df86b08e97 0x1c8416085708aab 0x1cec1748a830baa) (w 0x1d845648c190e2e 0x21e443f85230ec6 0x1dee43e8c4b0fbe 0x1b54491479b84a2)))) (q (q (q (w 0x22045ca8d0e8fbf 0xb1c0bb47e18002 0x1cec2a485d518e6 0x1d842ae89210e2e) (w 0x1dec29186290ec6 0x1f84107887f169e 0x220c4118c4b0f36 0x21f4000888112f6)) (q (w 0x1ac635888850aaa 0x170c211890310ed 0x1c9c2c685930c36 0x81443f85230ec6) (w 0x44408c4b0fc2 0x62f1888510fa 0x18742c58bd70b19 0x2b2460c872705d2))) (q (q (w 0x94443f85230ec6 0x21f435885eb0002 0x208c62588790aaa 0x14a4441897b0622) (w 0x204c20f40019012 0x1ac61e28a048aab 0x5d40bb80f50259 0x25ec30a80008ef7)) (q (w 0xd341a589e68003 0x1f861e284d08f37 0x2084417880988be 0x1bac4e24813904a) (w 0x189a37ac45f0dea 0x81c4dd48239a86 0x5d41908043002e 0x1a7449186410e66))))) (q (q (q (q (w 0x1f44ba4321948a 0x1d1e3ef874690f7 0x109e21584270d81 0x306243ec4f51205) (w 0x341c49148cd84b6 0x3122489c37f1217 0xa944dd494384b6 0x4640f68013044a)) (q (w 0x5dc08d835d0156 0x7b619d88228157 0x32c2152c5e30ea9 0xd6c1ac825304ae) (w 0x10d421d896c9047 0x107c1d88b04928b 0x185c42443b1883a 0x1dbe0c0876e92cb))) (q (q (w 0x2f3c65f82b105b9 0x2a724bac1cf115e 0xb8c16e826f0d46 0x18a439d86b306b2) (w 0x1f1a4bdc3330ec2 0x18544bd89bb8302 0x25d60eb8975069a 0xb7417f82e319b9)) (q (w 0x25ee4578bcf197e 0xb443518d811539 0x25ec107833104de 0x25d40eb81cf0c2a) (w 0xddc40888808d47 0x20464868d5f142a 0x25d60a081450db5 0x224446084eb1021)))) (q (q (q (w 0x4ac45d81c50296 0x75435189750f8e 0x25ee30a81d7118e 0x94412f876b1305) (w 0x14c10787c70496 0x1a8c4ba897b0db6 0x2044460497b83aa 0x224430a84eb118e)) (q (w 0x204609588bb029a 0x18544648bd30eb9 0xb8c17e82ff02fa 0x22442758d590f8e) (w 0x32fc40886db0296 0x73c0eb81c512f6 0x75435189750f8e 0x32fa351c2df02fb))) (q (q (w 0xac41238b55045e 0x20460c48ac88ebb 0x91c04282510f12 0x85435182e3049e) (w 0x944564497b82fa 0x6241718247138b 0x5f44b480890f12 0x1b6c45786a30506)) (w 0x502c97b051a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(16,487301631484064890391735115939970007236679),(17,109962371203209),(26,3948040131521341415441),(29,455612715245090992391564951686),(42,96768768655499),(51,72845898136035275971076235),(56,995390085313699978),(57,40047192331988312521137636160897663115),(61,174),(65,9150666050926625734753),(69,1040445877024596103),(76,136904768463029),(77,363),(85,3568508561317665513106861113458077236994424842),(90,282270278373146871828672757766),(94,8117414157133615882380),(107,64383048328715367900954771),(126,118477903405421912725274630),(136,117659959230615),(137,1540294300586926150),(146,9150620989088540336225),(150,15089733908563463725062),(151,123615100178949695544115210),(159,1825580289944514897476308764278790),(167,68916815309192502525001883),(168,119859250954395),(169,3383607),(171,63779258589244),(172,193520556793888),(173,1040455770481967273),(181,14020070494803673833564),(184,9150621008333282263137),(185,157232310468630),(186,157232310468622),(187,157232310435854),(188,157231907782670),(190,72542449083416268139315312),(191,1288079523153321998),(197,359),(204,62870636558501530330816648),(206,80273610948643),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,14905419600110310195234),(216,66496823744058005826723980),(217,95117554827398),(218,99515601338502),(225,194621209362531),(229,9187564041576107335884),(230,1324114368224616454),(233,72846303851798961763590289),(238,69823804979453883109982342),(239,1035927981128999046),(243,103375628089504463476916294),(244,1765467132310904838),(246,7248511035),(257,69823878784447326914224270),(261,1342104577746755594),(262,556754126814246795083136765732381461413922),(267,102266259734699),(268,95669055742090),(269,102266125508746),(276,1026919682966642856),(277,103915594293390),(282,544750745893543643508466991252),(284,8744693534779314937998),(285,72845344589573134576918664),(290,1089987120515678387),(308,1121528812594897041),(318,11289668611578937106450),(319,2454448890835900699883448677187600),(320,11289920815357093109778),(325,9003105606938620502163),(329,1089973376620331187),(330,1089971177462849682),(331,616567288431679147526644490420),(338,66528171884636),(346,614091710067986915769934299283),(376,30239791300633),(381,614054529363309102598229131288),(391,114363102224523),(400,145657469730896578290034604044681839067154),(403,12987016787981905428497),(414,1414162722278776874),(416,172627285393437),(438,14794739153262386675778),(444,517972787127312463),(448,7018560560291902968519433935601686),(451,1085463728873414795),(452,1040455772629557383),(453,12027736550504451858438),(454,98416425255046),(456,1121523315976626377),(462,8486470663288824971398),(470,15532626928410053623816),(471,8560329705974331482318),(472,1026942225035681934),(473,576949579437753854169768378502),(475,132505044328590),(486,12175256455500821782538),(487,12175328519691929477130),(509,2312442301262406305528384630046738),(516,1085497266461343889),(517,1504246261309063238),(518,1504246261309063182),(519,1504246261309030414),(520,1504245711217672206),(521,8043712772873949134986),(525,8744693553474032943246),(531,123314603015258981840576578),(536,927820695659610193),(539,18777373889420711654804180977653661713),(548,1121528814205788361),(549,1026937277300465809),(553,117112015798416),(554,8855432564711244300430),(556,133605495619790),(563,12470404365078758055954),(564,5903665253400881897533),(565,12470512453668838203410),(582,16617236399593237087901235419493253126),(590,188022327492678),(591,188022327492630),(592,188022327394326),(593,1540278906820018198),(605,136904500150425),(611,8043708236831950323793),(613,1558296054712647754),(614,12765664863547799822362),(615,1558296054712582170),(616,1558295504352788506),(631,123314123386407213708361757),(633,111829881547431942942285874),(636,66196547657538609962229900),(639,14832844956),(640,1585329197751205905),(641,63778184716348),(642,3579060206902842753046),(643,4549806655356813774617112663118893514687528970),(644,6510051384),(645,65892213071112278167306266),(646,57491443542417847953778846112267059206),(647,199018785882147),(648,12322888959833724805134),(649,1012721393541574235948188811274),(650,43432856993809),(652,193520556802128),(653,193520556802080),(654,1585320401323032608),(655,544997683828817952),(658,549957784193497929607120731413282958934050),(659,224308023345251),(660,1982691),(661,1884387),(662,16242229475),(663,8892357580805170086086),(674,208914994790459),(682,7674777888649905578151),(691,8523422700980246069390),(693,299615645683329272013247643682),(694,13282160193960348811304),(695,297137347494716228791800496162),(696,891425031574052344718489354278),(701,1121523314097250473),(702,1121528812326690992),(703,1711418439962599469),(704,1080992019110232232),(705,9150670554525783654568),(706,1117024664621220008),(717,1657386792259428429),(719,277331515939561726010775109666),(721,16108069036),(722,15906611372),(733,175933739196448),(747,63779392602162),(760,13724918087124272185396),(764,136355885498580),(765,16443654324),(766,1711431637256339501),(788,432),(789,14351864145614343323654),(790,8486466158039661658246),(791,14499438098204019736582),(792,14647012050793696149510),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,3449143),(799,4169450593402606714912),(800,3514655),(801,3547451),(802,413),(804,1441218403963764753),(805,1085468127255666827),(808,2434178864865653283477311055216692),(810,3514649),(811,3547417),(812,188022327369750),(813,3383583),(817,136351656443961),(818,12765628834750780792858),(819,14499591230488700059682),(820,1585329197751590944),(821,14362820694),(822,11437499272096421175334),(823,3187015),(824,1040445325121503367),(825,10884029392041627942946),(826,30225285546889652440727562),(827,113652309244507547402813512),(829,3186987),(831,19949416044135956002979846),(832,3350827),(834,277328793864097631546246447120),(835,2271889873848535090615370587144226),(836,3186995),(839,3350835),(840,9187564043223428407462),(841,3984911084076289884192),(843,3547447),(844,9187564043226314367183),(845,3383611),(846,3416379),(847,69521315270132644193656966),(848,1040432681274695830),(849,72542449087924266350067824),(850,1711434386572542012),(851,8486466158036507517062),(856,486447589735653418),(857,3547457),(858,14647165200672710262850),(859,2028448957264014187361744988487686),(860,3285329),(861,34458149440711615975153682),(862,3318109),(863,14942313105852063088706),(864,15052993570294320398402),(865,1035908187906162790),(868,1089951383434608754),(869,3187019),(872,16643981345),(873,409871001766641678),(874,3514703),(877,1080944184179867760),(879,3187027),(881,109412029908202684592807978),(883,3383639),(884,27808651550416138681237526),(885,3449175),(886,3514711),(888,2842945),(889,1292583126337929242),(890,1562812298723778615),(891,3514715),(892,65893172486485231494725664),(893,2028478672963555933725056765018140),(894,1116972981198831736),(896,80273610948714),(898,1657386792460754961),(900,3023201),(901,1288077325875019802),(903,132505983910064),(905,788210208669253766),(906,3449191),(907,3481959),(908,118209714585657),(913,4464630041924447559754),(914,3416427),(915,3481963),(916,2974031),(917,1085494518957547718),(918,5839044663),(920,1040455773166624934),(921,2147696662),(922,13577312604388663763017),(923,968382784086392978),(924,3416435),(925,3449203),(926,842259452384034912),(928,3357699279667998572614),(930,4464634536726974890016),(931,3948067152569081397327),(933,66528238960696),(934,1657386792460812368),(935,116010826260627),(937,66528171753532),(938,7785513052),(939,125908511481958),(940,9187564032779745624237),(941,63779392733266),(942,72542522879399762433720432),(943,1026938926702125198),(944,420),(945,424),(946,517970588104056911),(947,1026919683100868776),(949,10470162465),(951,175925820325917),(952,130305953980587),(956,1080977169931051089),(957,1012721392766761445256486690830),(968,133055538421906),(973,68915745429563624255717533),(982,58829979639837),(983,842273746773524627),(987,104580127140965141401460814),(992,810742502202245148),(997,1040449725315375251),(998,80273879416966),(1000,819735405792378934),(1002,837749804301860922),(1004,481935743771099215),(1006,927821796849270862),(1007,335),(1008,12765628834200420999194),(1010,981864992377716826),(1012,936862535705018507),(1015,132505983885488),(1017,2454431560583041301546289728946210),(1019,175933739196472),(1021,62129588273200),(1023,11326598117525976858630),(1025,1117024664487215302),(1027,226507516444776),(1028,104576326629737570555781146),(1029,4464634540575601328160),(1030,1540294300586926102),(1031,1121523315976560841),(1032,3758489617),(1033,856720401243530424248489656346),(1034,12322934001327489499150),(1037,1085481321395208337),(1041,960738189015586722443776229393),(1053,55617339620464475131740192),(1085,2951834876848168452113),(1086,53331682918429),(1097,1089990964242292768),(1107,1085468127255675049),(1126,62126433763345),(1127,55616380669045303061651592),(1128,8929174493463661822102),(1129,29922832695026112912244742),(1130,113813011112078),(1131,1630414677014831202),(1132,2629919),(1133,1121514516997619865),(1134,1117019159009239136),(1135,1396163716999209010),(1136,1288079525166710806),(1137,19109680895795185690677187267669344262),(1138,932357836364963985),(1139,157783677075488),(1140,3449209),(1141,2629943),(1142,127008760782983),(1143,102261024579611),(1144,125358755643545),(1145,193520556703776),(1146,23623114832),(1147,1693419988130340967),(1148,1292586425543950368),(1149,3088695),(1150,1085487920612253835),(1151,8121122872),(1152,53332421509152),(1153,53332488618016),(1154,6510215200),(1155,1693419988063158328),(1156,131953945608282),(1157,5839044630),(1158,517972787932479526),(1159,8121024568),(1160,66528239034471),(1161,56630687948822),(1162,9187568552323835166900),(1163,74962256293719262832951494),(1164,1026937277166174350),(1165,1288082823433101326),(1166,62129588469840),(1167,7637789816663504404615),(1168,3547423),(1169,428),(1170,30790016974870),(1171,1080949679992578107),(1172,101167351095319),(1173,1288079525166710798),(1174,1878064273109434418),(1175,1179681),(1176,226505905537056),(1177,8043712770668483002454),(1178,1396182408629731366),(1179,8486488679886492393677),(1180,175925820325936),(1181,1657439569421631536),(1182,2629947),(1183,1121528814205984944),(1184,1044962122311065775),(1185,62126366654481),(1186,117269494288329120636485649),(1187,3514721),(1188,2892097),(1189,3481935),(1190,707150362641645626),(1191,3383643),(1192,3579082731498653351962),(1193,14942313113000029519938),(1194,2580767),(1195,10201415713),(1196,80273610948704),(1197,1040449725382910154),(1198,113808983597131),(1199,2810167),(1200,2066283055127843782678),(1201,2547999),(1202,131956093091898),(1203,1040432131183337622),(1204,68915671633582329186009230),(1205,3416445),(1206,14315123807345938333762),(1207,824241204979908742),(1208,3416411),(1209,193138594659002634868287946758),(1210,8855279414832968810608),(1211,837766299459616934),(1212,6510313504),(1213,72542449083416266998374512),(1214,1044962120432017583),(1215,1040432130981970062),(1216,8892375593004522102960),(1217,3221487645),(1218,10469851197),(1219,252227969559478286),(1220,981898531710288010),(1221,1121528813870399654),(1222,63228831621216),(1223,121510666264714),(1224,126458200121478),(1225,119857237196827),(1226,842269899086741643),(1227,932347939015483531),(1228,96218408640561),(1229,1035930179346415643),(1230,2147663886),(1231,16711983288),(1232,16616688715104353277841031299877453839),(1233,16174882992),(1234,1080977723311128718),(1235,3481969),(1236,14631010397),(1237,131955691233424),(1238,109415461452963107158966287),(1239,13651113095330943262770),(1240,981898531508961418),(1241,113812742193233),(1242,15906472108),(1243,571983612963129055019895357466),(1244,2028404386284037923462673126735878),(1245,131951865233441),(1246,1693419988063002680),(1247,3088755),(1248,136346555850807),(1249,1089990971020664967),(1250,11878727712),(1251,837765749099577482),(1252,11585073225236054728730),(1253,136351656902713),(1254,265738769112760346),(1255,986402131606552718),(1256,1085492868750647503),(1257,1693419988129865753),(1258,968374537145409671),(1259,1441218404903419936),(1260,10469769277),(1261,1080966175620202523),(1262,12987016787981905813536),(1263,3959832618),(1264,1026919682631073959),(1265,96218677321870),(1266,13355960682153647882282),(1267,8412526042313250930856),(1268,132505110683753),(1269,132506722107441),(1270,968376736504135827),(1271,16175112400),(1272,1711429987989159996),(1273,1657386792460615728),(1274,1040449725315760270),(1275,118211594215559),(1276,125359158296776),(1277,15302631633),(1278,1085485721589465289),(1279,1080963428250878096),(1280,74962293209726508034818248),(1281,8412683685340961161351),(1282,594267742891364087395169517680),(1283,13826056343),(1284,1094477526070509718),(1285,1288077324331466777),(1286,828762948898070675),(1287,2028466291749516073564784185065478),(1288,8121114680),(1289,10470228001),(1290,50583642456090),(1291,2914918868503589240846),(1292,53332421525578),(1293,6510305312),(1294,2066283061724913516558),(1295,175925618802717),(1296,7505387856700126030729720984199195),(1297,1630365194696540234),(1298,1121528813870252208),(1299,1558304301049831453),(1300,837768498281513018),(1301,321),(1302,436893146467745814),(1303,1288061931168702486),(1304,1040449725517127830),(1305,1558298803491651610),(1306,114363102093451),(1307,3209985700644520198170),(1308,43432856961041),(1309,13577312604388730871887),(1310,61057026490673648194666635),(1311,1085494518957400233),(1312,1585320400450560032),(1313,1121528813870252205),(1314,416),(1315,6509821981),(1316,8929264587446643253417),(1317,32438948806682),(1318,6510018589),(1320,114363102478471),(1321,9150670557827942441133),(1322,8486466158589753508040),(1323,109413756493959),(1324,8523377664984039940300),(1325,13208413754460270772294),(1326,824256049930616982),(1327,96218677297201),(1328,175933739171872),(1329,1121523315976364201),(1330,8560329705974331457736),(1331,1040455772629491847),(1332,1085492868750647441),(1333,9187577558973266985127),(1334,481935743771074586),(1335,132506722107596),(1336,2066283061724913541134),(1337,1085497266327126161),(1338,7302553858654636807934968194465862),(1339,32989308665882),(1340,1121528814205984976),(1341,3357676757270472687630),(1342,32989308600346),(1343,66499000698578623949652111),(1344,74962256293718157952106630),(1345,1842027227269890082),(1346,16617114724944771795730637837180223498),(1347,75264524642039040540368928),(1348,14631461015),(1349,123616539322239865447612450),(1350,66524144861216),(1351,226503422246944),(1352,145657470096019569166547312004427082432546),(1353,1121528813870358736),(1354,1044962122311327951),(1355,12175256455500821782571),(1356,986402681496641678),(1357,1040449725516660871),(1358,111834788989416825252872242),(1359,14020043460559512240179),(1360,792729753094414482),(1362,279807395206457740615961870370),(1363,75264524642109967228846280),(1364,9187564043226314358990),(1365,190221619183645),(1366,73146875099735434166681735),(1367,1504253408134668358),(1368,1630361895557636173),(1369,828762948898177171),(1370,1121528813870399686),(1371,9150666051479267508390),(1372,9187564032779745878220),(1373,436899195593818144),(1374,1441205211099488281),(1375,175925820260384),(1376,136904500240588),(1377,1711431637659377756),(1378,1085494518957662409),(1379,132506990485703),(1380,3758489632),(1382,132506990280785),(1383,299615645351229325294250188834),(1384,132506654998729),(1385,1026942225773822109),(1386,262473513392650549699564290058),(1387,16175128777),(1388,8117553798961654456474),(1389,1288061932712206361),(1390,8929061901822569136274),(1391,1558298803491651643),(1392,136905574121529),(1393,1540294300318351379),(1394,1067478468093370536),(1396,1044962122311319758),(1397,299616854756740847033538379810),(1398,15680250435441118732358),(1399,175925820325920),(1400,15089945614031377539106),(1401,103375185313601849316196424),(1402,1121528813870080169),(1403,206716307136616),(1404,8966158069548157690003),(1405,13208413748962376736809),(1406,1288077325875019790),(1407,842269899086766219),(1408,1612398074985767010),(1409,819750800968704143),(1410,125359158288584),(1411,56826413423925238221193362),(1412,132506722107595),(1413,9187564043225576104141),(1414,16644751565),(1415,544759813907237043329574289551),(1416,13208332681419164295238),(1417,113648177448557362780373088),(1418,6509953053),(1419,539769060099315557196938428422),(1420,65894168840374084862853258),(1421,11878760480),(1422,15089733922307694616582),(1423,175929981050912),(1424,1711543786435682336),(1425,14942272563556993163270),(1426,1441184319908610073),(1427,819754099772031030),(1428,1666398390298886226),(1429,1040428282691068039),(1430,69520134529876093897367686),(1431,1085463729074946190),(1432,842269349062525062),(1433,932356186829086859),(1434,8486322025257252274310),(1435,896312544523829383),(1436,6863013050920530706601),(1437,1085463728604979342),(1438,8117409665079062012051),(1439,932341891634348177),(1440,128106460790951),(1441,1040428282691272873),(1442,544755278406032920444406988938),(1443,15906513068),(1444,1288079523354746894),(1446,136903626850328),(1447,132506721845420),(1448,8412701701392563749003),(1449,8523413693231168536710),(1450,101716571013289),(1451,127008760971335),(1452,12212194965348715659298),(1453,954879131560116373),(1454,824254950485975175),(1455,12322906976431257542726),(1456,73450730012249808406995078),(1457,3506273),(1458,1040455770549117063),(1459,1117025762320228430),(1460,66528037625912),(1461,56826413423925238221193367),(1462,8486321992267675230262),(1463,127558852501670),(1464,1040432681274704047),(1465,75264561576132708304060583),(1466,6789226075725338370219),(1467,13208386729564038815782),(1468,13577348635934797389872),(1469,481935193277063182),(1470,96768768688143),(1471,16107020384),(1472,11878752288),(1473,7637780809464317075622),(1474,16108036281),(1475,1121523315976298665),(1476,65894353330339971014918343),(1477,936862535503962257),(1479,1117024664621293736),(1480,6752314571529672384654),(1481,128104850071694),(1482,136905372336297),(1483,8855364996965891448886),(1484,14362976408),(1486,7600761199081552486428),(1487,1067455378080784550),(1488,75264635363083714307678375),(1489,132502963716201),(1490,16175112368),(1491,8523413690482456576143),(1492,101167351849095),(1493,569518312424582741825109966982),(1494,75264635363083714307678358),(1495,96768768565387),(1496,1121523862846480534),(1497,124806852157619),(1498,1080961228623446157),(1499,1117019159009247337),(1500,8412526041763293757582),(1501,1116991675178483832),(1502,15828396406213748457494),(1504,13355924648408021327914),(1505,132506722107533),(1506,981870491076845706),(1507,8855419053355559501905),(1508,13651113095330339184727),(1509,124806650757288),(1510,74962256293718160435437736),(1511,8412557571359201657000),(1512,132506654736553),(1513,1090003059340124272),(1514,30225396254380090508771338),(1516,1116992770998689846),(1517,108203325485551235583762502),(1518,8892267494516890919078),(1519,6899906541816393212043),(1520,18777373921608059924081185396179214370),(1521,6936818046012461760659),(1522,968375087236792467),(1523,1040432681274720431),(1524,8080516174183870578843),(1525,1121529363692978356),(1526,11437499272096421175318),(1527,1121521114201645228),(1528,98967590600810),(1529,1026919682631098536),(1530,119857236893723),(1531,8486484121854260568154),(1532,981897975645864011),(1533,117659959230487),(1534,133048558125088),(1535,98967590600800),(1536,963872585039691799),(1537,810742502202146832),(1538,1035926881885814886),(1539,1085495067438088337),(1540,1396163716999208998),(1541,13355951674954057736271),(1542,1819518574713471015),(1543,968367938397724810),(1544,539805937133561809179447034001),(1545,12987016787981838319633),(1546,6936696433977169379421),(1547,1558296054712647739),(1548,4026925088),(1549,2434178864865948503441732438204450),(1550,15052993577442286829634),(1551,123626685103568789487026210),(1552,6863017558368784269427),(1553,1693419988130078793),(1554,1324114368224616471),(1555,74962256293718159898493070),(1557,940945655496914586780666634288),(1558,931042135182631542382517485616),(1559,1914089222441812010),(1560,990912328840593562),(1561,932341891634380939),(1562,13825064993),(1563,932345739992227975),(1564,868385),(1565,14630469665),(1566,14351864159359312551942),(1567,1121530463808970936),(1568,9187564043776405405867),(1569,62129588420650),(1571,1292624905967648790),(1572,3959816224),(1573,14362001441),(1574,96768768655375),(1575,2028481148842970340620963707944994),(1576,792729753094307879),(1577,14351864157160289263626),(1578,792729752825872427),(1579,188030850195478),(1580,1085494517279613073),(1581,8117526762517664342156),(1582,7490215859675513274510),(1583,2028404386283927211470834052063238),(1584,4026990624),(1585,517972787932512298),(1586,72845455256526777952116878),(1587,103916131229862),(1588,8929061902373466005673),(1589,1116992773615460380),(1590,1121528812326486185),(1591,1117012562409168989),(1592,6973711533059362496566),(1593,3288653839),(1594,1245217),(1595,1441182120080048145),(1596,119857237147681),(1597,1711431636585504828),(1598,113260167282749),(1599,117269494108169190139822114),(1600,1825612478804273427330400673480719),(1601,1121528813870096557),(1602,932341341542989959),(1603,9187527987483609186358),(1604,842269349196734606),(1605,824254950418817166),(1606,1116992772810154000),(1607,828762946549137542),(1608,981863890114289680),(1609,131951865233469),(1610,1080983767806246939),(1611,50031738748950),(1612,1277985),(1613,25233924197),(1614,981902378725490711),(1615,62870636662092568835793031),(1616,50029926785038),(1617,436899196801646618),(1618,247617327739620402908436430882),(1619,837769592356388891),(1620,123616354679162591376637986),(1621,517946946456313882),(1622,206716307046455),(1623,13208332681419566997542),(1625,131955220652110),(1628,1117005969499996217),(1629,9150404814659709632569),(1630,66196326490279354777616518),(1631,1080962878159519856),(1632,11807033199947459985440),(1633,594245071879327059109264850984),(1634,132506721951920),(1635,119853881761885),(1637,100954160811876113608917006),(1638,842273747645841542),(1639,837765747488931879),(1640,981883686357368922),(1641,62128917176352),(1642,66800715464475091397607563),(1643,136353200799896),(1644,8117553796212875042955),(1645,8929151952371149709393),(1646,1117025764601888824),(1647,9150666051479267893455),(1649,1040455773166362759),(1650,981886983817609243),(1651,111834567619415312622739506),(1653,63779258589276),(1655,1040455771018895529),(1656,7600900817820719300686),(1657,12214255649),(1658,73753441132045577401852082),(1659,64986515114354248252702858),(1660,8043428996612623147089),(1661,13208765039629923311714),(1662,1049434931787513995),(1663,34155733482323577669820430),(1664,133053457252442),(1665,11812552846),(1666,1094492919300546707),(1667,235851083202582),(1668,837753100084658209),(1669,16174686381),(1670,11812520078),(1671,8486322025807343861928),(1672,891425033308082321392344514600),(1673,1288072926284922897),(1674,8523382168583667310797),(1675,66496823744058005491163275),(1676,127005942538416),(1677,127005942538289),(1678,127005874397233),(1679,1441278886632980512),(1680,599232802376341099175820443793),(1681,968375087236817043),(1682,12986944727088460570656),(1683,71333523232276441975726225),(1684,1288061931168702478),(1685,8929061901823307538601),(1686,117657945956491),(1687,157786428801056),(1688,16617236416925606785221221818539524102),(1689,8523382168583599734931),(1690,297137347494716231541116469282),(1691,6510313552),(1692,8929160991461878939726),(1693,68916925971635947659427976),(1694,287),(1695,1745010702),(1696,16241279009),(1697,381),(1698,1950106471165780006),(1699,4462645157823652441288706662539409),(1701,123313975794438577060413468),(1702,1292580925569687590),(1703,123616354679158742884614178),(1704,62568515887658852229988495),(1705,981898527750832199),(1706,5050924178590775604089392517693582),(1707,65894095012852750739628170),(1709,1040455772025577647),(1710,8043712753078981705863),(1711,517964540790104090),(1712,16174686377),(1713,1932107468168159302),(1714,12765664862997775466522),(1715,1116958686003912803),(1716,9187505471138766872729),(1717,8855274888140710928435),(1718,127005875323022),(1719,11409866894),(1720,13892706443),(1721,16174686353),(1722,616566683452012788372642512950),(1723,127558852821175),(1724,837765749099544591),(1725,1035927981263011974),(1726,12618090910408099020822),(1727,11806753962473153822752),(1729,369),(1730,62129386946608),(1731,13208337187768711700553),(1732,1657386792527724561),(1733,47832447057946),(1734,1932092074401251350),(1735,7785513020),(1736,1062238995113066032879649374222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456284,get4 s2456284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8445d873b19cd 0x22bc4b4852911da 0xa3436d828304de 0x282446486a312f6) (w 0x83c502497b82fa 0x1a8c4bd8303197e 0xc0465f46a38506 0x1a8c170497b85fa)) (q (w 0x2ac1ac417d82fa 0x10432a86410d52 0x267449186450e66 0x22b43fa885d030a) (w 0x5f417180e50157 0x2f12351c97b0f4a 0x2d74198897500a6 0x22bc30b89690eba))) (q (q (w 0x6f40be82d305aa 0x1cca16ac6a3041e 0x25d43e386a38302 0x93c16b83310256) (w 0x1d760be8b5d01ca 0x21bc3c481891471 0x1d744b4c08f010a 0xb540728be30db6)) (q (w 0x1a8a3aec17d16ba 0x22bc3cd87c7192a 0x1d4a351c17d01ca 0x32fc1a587c709d6) (w 0xb6c0e786a3045e 0x22443ae8333064a 0xb5430a8617118e 0xbe405546a39192)))) (q (q (q (w 0xe3408180ab8f4a 0x85446480e505b6 0x25d6351817d05aa 0x75436d80ff0155) (w 0x85446480e512ea 0x2faa055c6a302fa 0xb6c5e782831726 0x2d740158025041e)) (q (w 0x2ac16a817d115e 0x1d6c22f89088d47 0x2e8445d85e10a46 0x1a8c1c682db03ae) (w 0x231c05582d502fa 0x1b6a351c8c10c2a 0x2202484c1090216 0x1a8e0be89090d46))) (q (q (w 0x26724bac2b91741 0x25a41274a058312 0x1a8c0be80e5042a 0x1e243b58a3892d3) (w 0x214198879b10de 0x22bc0298241011e 0xb5c351821501ca 0x5f64b481cf02fa)) (q (w 0x5f60be89950d45 0x5f41178975197d 0x25a40e780ab05aa 0x2ae35182150eba) (w 0x1f120bec1811305 0x26c2c842d589d6 0x44c64e84a08137 0x1d76176884c8d47))))) (q (q (q (q (w 0x25a6448813d1091 0x292a4bac0450c55 0x25541a0499584ee 0x282613b8adb12ab) (w 0x2bba51cc2651685 0x216a475cbed11d6 0x293e1b083650b16 0x7b4311848b0be1)) (q (w 0x17c632287510676 0x5d2551c5671105 0xb94174833718be 0x2b2460c892101ea) (w 0x2a8a565c629133a 0x2a8e45980e501f2 0x314c18f83350c65 0x30f463f4adb82de))) (q (q (w 0x26e456d8733124a 0x2044dcc6290c86 0x2b2c19b82e900fe 0x1914354835b06ba) (w 0xb2418983589597 0x261a189c1e303d6 0x29c256dc2eb01d6 0x27e2573c2eb030a)) (q (w 0x5721ddc1290776 0x27ec38749f98282 0xa3c67e8bea8e1f 0x2d2e16b82d30506) (w 0x269c2db87790861 0x2dbc2ae81770cc2 0x2dc448a82510156 0x24bc047807501ca)))) (q (q (q (w 0xee42c04661810a 0xb4c141828f17d6 0x9844cf87668773 0x2d2c33083b9048e) (w 0xb5c1698283051e 0x9843b3428f842a 0xa0c45382470773 0x160621687fa8507)) (q (w 0x226a330c32b049d 0x198403d48a7931a 0xb4e1698ba905ae 0x205a16bc37f1af9) (w 0xb4c66648178156 0x2b0425d810e85a7 0x267e4d7888e931b 0xa3c16982151721))) (q (q (w 0xd6a147c07b05a6 0x63444c42d39926 0x1de4218889e9697 0x5ec04e892e8863) (w 0x2d7647487608ef3 0xd25c6cd3d1255 0x12e4185403589c6 0x6f413485f3187e)) (q (w 0xe9c69a430b836e 0x27cc52f807a9723 0xbfc2fa8c3e94bf 0xa1c2fa8cf49727) (w 0x25fc3534b9b85fe 0x2ce44f346a780b2 0x10841f6841e9673 0x25564aa8a2e87db)))))) (q (q (q (q (q (w 0x28be60b85cf18f5 0x24a6399892914ed 0x1272147c28f05bd 0x4242564ba188ae) (w 0x2efe0ea807a9753 0x273a5e2c21500f5 0xb6a4e7c091072a 0x14fc572428f851e)) (q (w 0x283617e8a0c95cb 0x74a34fc0050d3d 0x61456d41d384d6 0x1c3e5d2870e95b7) (w 0x2b524f7c9ef1401 0x14d43434a018342 0x1a9e02986a68d0f 0x351a56ac3631a61))) (q (q (w 0x12643514bd7832e 0x238e1b188e28d47 0x2a3e0bb865b151d 0x2452092c5ff0249) (w 0xc3534915837a 0x4fc0208afc8d4f 0x305e1bb84a297d7 0x24fc512830b168d)) (q (w 0x2d1e1288c4c8617 0x231219fc33f0bf9 0x17f63e48895144e 0x1344265812b1829) (w 0x2fe409e887a944f 0x21ee3bf8401110e 0x209260acd09107d 0x592614c79d01d6)))) (q (q (q (w 0x1340b34c4580d2 0x582026c15502a2 0x4f441c4151846a 0x4f43f0423590ca) (w 0x7ce0f98a5c8fc3 0x55252ec1cf00f5 0x21ec41f405380a6 0x24a43dc867113a)) (q (w 0x1ac2626c0050012 0x221c433889d16fe 0x31fe2718cea98f7 0x324e0bd81631931) (w 0x227c45188dd1625 0x1d763ae881c91bb 0x2c4e41882ed1191 0x225464ac2ed15dd))) (q (q (w 0x162c394840c9963 0x32d607481768e53 0x233a65bcd2f02e9 0x1d448d48cf8202) (w 0x338608080ce9993 0xd2619d83490f65 0x2192026c04d02c1 0x1fcc3434ce789c6)) (q (w 0xee613283b88fe7 0x93a674c37f0939 0x10b46594ceb9aa2 0x1a4a659c5b70b66) (w 0x257c25146938676 0x9bc4b3495f859e 0x1724290852d0bb2 0x33b60e28d6e8a5b))))) (q (q (q (q (w 0x212267ac0750821 0x9946364cfd885a 0x23cc2148c1c98db 0x15fc12e4d098a36) (w 0x15fe214842d183a 0xc74023821f1401 0xfac37d4a01863e 0x34c66a189f09a5f)) (q (w 0x34c4fc4d3589d6 0x350e376892293f3 0x18342ef4d47901a 0x14ac15a82911a0a) (w 0xad6148847915f2 0x1032306c2e318c1 0xdfc5ed4d05878a 0x2fd65fa8ce497b7))) (q (q (w 0x1ea672c6411b21 0xf7c1b64d49938e 0x3566175879c9aa3 0x1ec2653cca71049) (w 0x151a6becb4915fa 0x1c0c28d40218042 0x145b04d818cb6 0x2e7427284c696c3)) (q (w 0x162a263c979120a 0x15221f4c3e107d2 0x28922a4c1f103ca 0x15f249fc93f07ea) (w 0x30522bec37513a2 0x21125cec35d1272 0x20ba60ac8470a46 0xea42464b6d96da)))) (q (q (q (w 0x364e36a84109b23 0x2f0402383830d6d 0xfa41d1846508ba 0x1f6429186650822) (w 0x1c9c4a583c51a0a 0xfa649186f70ec6 0x34da332c1890f11 0x64448246b789c6)) (q (w 0x15745804191885e 0x341609e84d09603 0x227c44e88a71445 0x22c45e488789b2b) (w 0x21e629c85331112 0x1e343c2855f1859 0x1acc56483570312 0x19143a1872f0c52))) (q (q (w 0x248c4828bbc9793 0xb433082e0977b 0x1ec04881d51362 0x2f3a330c6170006) (w 0x14f416f82e10402 0x365e30a8528985b 0xc0ea8661138d 0x282a330c07b0122)) (q (w 0x23644704d99987a 0x145564d9b95de 0x247e001891e955b 0x30dc03d4d9d80f6) (w 0x3686353807a9b3f 0x2cb26d1cb3300f5 0x91a596c003011e 0x36960ea820f04c2))))))) (q (q (q (q (q (q (w 0x17a6d3c08d00f5 0x28d41e98063061e 0x16b40f64063810e 0x27fa043cc491206) (w 0x2cb403d49ff8372 0x23b40ec8c26946b 0x154c1008ab69b53 0x14642d482a48403)) (q (w 0x307a6d5c6450e06 0x7c43d587bf0b52 0x16d41508d4e8b53 0xa6c2924c1f8c46) (w 0x307c2ca859d0ad6 0x15a460e89530b52 0x1efc488860303e2 0x13b42f187b50f56))) (q (q (w 0x19143a887430e5e 0x1f220f8c7610e76 0x1ef43e481f11422 0x19146d5880683e3) (w 0x1f242f187bd03e2 0x20a440f832083e3 0xa6c0d080b10586 0x29f453b873304ae)) (q (w 0xa6e19d8c4918c2 0x2b02292c25b0f0d 0x262a2b5cba5127e 0x15522cec9e11796) (w 0xe4c54a87310b7a 0x2c0c0158a028aab 0xdd2015c73103ba 0x11e414541dd87da)))) (q (q (q (w 0xe4c3ab81dc8517 0x16a621189e883bb 0x6840d28bc10fe1 0x1cc41c98d568eaf) (w 0x227453688668f7f 0x17c639f85f0900f 0x16344ef8af10b9a 0x1d8c3938595067a)) (q (w 0xcec0ab86290c86 0x17c657885f08e7f 0x2bbc53b81690595 0x1a5c35982e504e2) (w 0x13da0b4c33b0c52 0x272421c8341027a 0x17c437f86c104ee 0xcec314864315e2))) (q (q (w 0xd060b481ed07ce 0x1cfc2e686510b65 0x269c19e858d13be 0x18a432187630e4e) (w 0xf9c19d81570916 0x2a4219ec59503da 0xba41f3833d074e 0x269c49c87fb0b66)) (q (w 0x122c31486b30ec6 0x16540f6833b02ae 0x194666f866a867b 0x172c205849d10e6) (w 0x1bfe37686d50b12 0x18dc20780170941 0x131405b83cd08ce 0x22fc37f85d91446))))) (q (q (q (q (w 0x1ff436083a50ac2 0x1bb436a88b510c2 0x1ce43b187271246 0x55c24585a7148a) (w 0x8242ca81ed0676 0x2de37286cf109a 0xda455885230add 0x1d8c39385af016e)) (q (w 0x16542f88af103da 0x1ff412a81af109a 0x247205bc8b504b2 0x272429480b70682) (w 0x1cfc2f885c904ee 0x22d443087fd067a 0x55c24586290c86 0x23142ca81ed0676))) (q (q (w 0x2de4268169109a 0x5dc0b980791879 0x5a604786fc80f3 0xd060d081a50b19) (w 0xda62d585ad1015 0x15be211825b0ff5 0x26b2372cb2518bd 0x1bfe3b1899d0e4e)) (q (w 0x122c1d384250fe5 0x243c48282a7044a 0x31845fe8ac911fe 0xbe40c9885f0ff2) (w 0x10a436041938f4e 0x34944bc890509be 0x134239fc923128e 0x1bdc09b87330166)))) (q (q (q (w 0x1d46a947a79246 0x202e11e8b4e8fe7 0x20ca48ec0751339 0x94417182ed16e2) (w 0xcec40c8c4918c2 0x3940bb49ad9096 0xa0403f87fe93d3 0x2a8c1648871053a)) (q (w 0x3d4078807518e6 0x217c3fc873302ea 0xa7631486971242 0x217c05a813b1a01) (w 0x81453e47ff8622 0x2a4618382bc9407 0xb72551c07502e9 0x3cc1c04b03860a))) (q (q (w 0xaa44b3438188c2 0x108402e89b0964b 0x18b402e898897fb 0xa8c630405d873e) (w 0x307e5788a8302ae 0x3182620c5731881 0x35044824c5f85da 0x212c50d8d009a9f)) (q (w 0x19143548abf1a03 0xe9c3434d539a82 0xddc2018d389aaf 0x25e2201c3bd0846) (w 0x94c21d81af12a6 0x23414c878b1a73 0x78c123824d15ca 0x22c442f87f9038a)))))) (q (q (q (q (q (w 0x20642e18c6d1a82 0x353c2118d5304a2 0x1b0458e8d009b57 0x7c3c58485086a) (w 0x2474551808d0afa 0xe8c20c841f07e2 0x1fe46d5854b06ee 0x350445988b110be)) (q (w 0x248c32087610e2a 0x157451288bd0b86 0x353c21188190b8a 0x224a2becd5304a2) (w 0x267407284ad08ee 0x206404280890d92 0x163c46148939a82 0x224c12588b3840a))) (q (q (w 0x100c1bf84071106 0x22f43b1872706ee 0x20642e18593144a 0x21c42118d5304a2) (w 0x220e6a7857d19b6 0x18e411286830afd 0x12400e88d30c56 0x1b240548175133a)) (q (w 0x104457280890532 0x31cc1238055049a 0x152c2a381c503c6 0x21c466d842f1106) (w 0x171445e855d0afa 0x1fe46368a250b86 0x1c546a088b110be 0x252c32287510ec2)))) (q (q (q (w 0x108c49186410ec6 0x20646a982511a9e 0x2bbc1e2813e803b 0xbb407a88c3143e) (w 0x1246a0885f0ff2 0x26b40eb87ae8afb 0x27a42be8833024a 0x10440548175133a)) (q (w 0x21404488710d92 0x1aa46a08819011a 0x19043b1894b0c8a 0x1d400e88cb1246) (w 0x2c7c3248d388afb 0x4922bfc6450d52 0x22f2441c1d503ae 0x3d42a587ff053a))) (q (q (w 0x212c112868503de 0x24d45778359059a 0x714441883305da 0x1c5431e857d049a) (w 0x20642d382510ec2 0x1e2c32286a9163e 0x354c00e88cb0afe 0x217c4588d411a9e)) (q (w 0x10c33f429d8ff2 0x18743ff858f02ea 0x24d416680f501e2 0x1a140f781e30c0a) (w 0x2bbc1ac884b044a 0x217c3fc82ed1186 0x1d8431e88e91162 0x248c32087630e4e))))) (q (q (q (q (w 0x19143548d41163e 0x3fc3d789ac8afb 0x21c436481250326 0x154126808d0112) (w 0x100c2be88331106 0x232c2bf878b053a 0x217c3fc85a7003a 0x353c6a088191162)) (q (w 0x22ca00ecd5304a2 0x23420e824b077a 0x10fc2d688710f16 0x94400e88c7085a) (w 0x1d8c39388191aa6 0x107a00ecd4f0846 0x28ca0c9c24d1682 0x171214ecabf0de2))) (q (q (w 0x10542a841938326 0x2a3a201ca250ae6 0xcec68f457d80ea 0x1b261758c608c3b) (w 0x1ccc63083151249 0x7600e88a08de3 0xe6a3c5c60118c1 0x2cac4be81d7167e)) (q (w 0x2dc414383b88f5f 0x2fac0b947f997ce 0x2066120807a8fff 0x72401c5211005) (w 0x178c0ab46138c26 0x212e30a801c9067 0x2d7a42fc26f17cd 0x62462447df8fbe)))) (q (q (q (w 0x99c603487184b6 0x137c270896c9127 0x22c613b89de9143 0x22ce3c6807d10e5) (w 0x3be3d280ef1061 0x257a45ec71b0ae1 0x16c59948c388be 0x231e3e583930dfa)) (q (w 0x108400184d91361 0x1bf21cac3950122 0x8564f6824f042a 0x232e1bb890d1189) (w 0x2cca469c0cb095a 0x234c37e805b1196 0x185400e8215038a 0x5d210ac8c7117e))) (q (q (w 0x232e12780751a7a 0xe7a469c0751669 0x2cd44d88989042a 0x248c320817500ea) (w 0x30c00480050256 0x228a10ac5430296 0x8540c1c7c90306 0x362c41a42158282)) (q (w 0x22fc3e58967110a 0x3240a08183042a 0x18d2061c12b0186 0xb9422f80b9068a) (w 0xb3c251835b05d2 0x196c31e86eb0d52 0x3e438589610cbe 0x108441a81c506ee)))))))) (q (q (q (q (q (q (q (w 0x60c44a87c9049e 0x23c02d86a7110a 0x1bf4463814d028a 0x4ac3fe88b50ce2) (w 0x85655082510622 0x26c40a481831b15 0x2c6c12541498256 0x2cca1a2c333123a)) (q (w 0x15245ea8591077a 0x2314486852306ee 0x1c9c5f186fd007e 0x1d8c17182a10e2e) (w 0x75445f8ac91832 0x93c4bf8251038a 0x7418888b50496 0xcc20eac3450c2a))) (q (q (w 0x24437e80c3051a 0x7561a281d5011e 0x28c41bb88c31109 0x93c59a89b1038a) (w 0x2406680c5123a 0x185400e81d5106a 0x185c44a833104de 0x1a5c31444a3868a)) (q (w 0x128c67581c5059e 0xcc413781d5106a 0x35746424345868a 0xd1400184a38122) (w 0x52441a43458c2e 0x30c550824103aa 0xe54442802f0006 0x90410a8b35068a)))) (q (q (q (w 0xd140618aa103aa 0x32140b4824e805f 0xbe1a280c3005e 0xd1c29186750b19) (w 0x4ec39382a10b2a 0x1d8c60c8895118a 0x22d430b8bc91196 0x185400e81e10622)) (q (w 0x2343c6818904a2 0x99446488bf13c6 0x91c0ff8b6f048e 0xef42b784188293) (w 0x1d8c1bb87271446 0x23144648523121a 0x9040fc88bf169e 0x740a481c503a2))) (q (q (w 0x278c046878d0c2a 0x10dc52f4149836e 0x17ac10e818918ee 0x2eec464878d0bd2) (w 0xa241dc808d0baa 0x343c59a81df04de 0x21845f18331106a 0x52445b87fd116a)) (q (w 0x742918543000a 0x18a435980c30c2a 0x191439787610e76 0x9443cd4169918a) (w 0x5fc0c487c91832 0x22dc03a808d0f1a 0x18a44908617112a 0x348c1cf417f8666))))) (q (q (q (q (w 0x2cd44d889891776 0x150c0b4817f0456 0x185c00480050292 0x60c07c802e82d3) (w 0x2eec1c9834b110a 0x185c0a4822b1362 0xc945f3883502fe 0x5a445f80090292)) (q (w 0x3e4368802e83ab 0xe340668a31110a 0x7545f18331106a 0x240028169117e) (w 0xa24186402f8186 0x5fc1154169851a 0x5a419882b11776 0xbe0618149005e))) (q (q (w 0x228a061c4a30df9 0x5a60018b2d02e2 0x154420f85bd171d 0x248c376849c82ff) (w 0xddc1c9888508be 0x23c619816902fe 0x225400e85290186 0x52401786170c2a)) (q (w 0x23145bd8894805f 0x1f6430d875a8187 0xf143b187270b16 0x1ad458887de8293) (w 0x82c33f867d0706 0x1d8438a83c50136 0x11c51988a282d3 0x524232845d02d2)))) (q (q (q (w 0x1c9c2c585970b32 0x248c3b1809b0dee 0x185c2918895078a 0x22fc30a801d118a) (w 0x21cc18888b510c2 0x21437e4149805e 0x10bc45141698112 0x185c43980750186)) (q (w 0x7565b0801c82ff 0x22141c5854307d2 0x22d443087d90936 0x104400f80e50ffa) (w 0x21cc1e287631296 0xf9c273896c83c3 0x18ac31c86c703c2 0x5d41d1801f0276))) (q (q (w 0x26744a586410822 0x218406187631246 0x22541e287fd116a 0x1b440548873118a) (w 0x185c0bf878d02d2 0xbf45f940c380ea 0x1ea414682d90602 0x22dc07c80ed106a)) (q (w 0x60c3bd416981ca 0x158406986c10f92 0x115c24488c9019e 0x15742ec85d50b8e) (w 0x10542a68547058e 0x22d4430807506ee 0x23c04886fd0ffa 0x5fe07587a901ca)))))) (q (q (q (q (q (w 0x1654464844511e1 0x8fc45b817f0832 0x20d407587a9065e 0x1d8439d871513da) (w 0x164c1de89230c82 0x1d8c393858d07ca 0x22fc00e85230136 0x1bf40b488850e62)) (q (w 0x90c107808f0122 0x81446286150a52 0xbc19580c3005e 0x2343c68a050186) (w 0x2cf2061c0750186 0xd2c06c815d00e2 0x5ec3b581bd0282 0x249c4dd8c1880e3))) (q (q (w 0x1d4454f41699092 0x5fe3228a77142a 0x10ac2db8355121d 0x60e322872f0ad2) (w 0xbd417b8aa51855 0x7863608af106ae 0x1da20fcc2270b3d 0x23020ffc189030a)) (q (w 0x178c3ad4215976e 0xc7a132c45f0483 0x1342146c13d0676 0xe02150c13b078e) (w 0xb9450042c7826e 0x344a16cc1eb04ee 0x28f2180c42f11f2 0x2b4c66c430d810a)))) (q (q (q (w 0xa1c00e434587ae 0xe062fa801c850f 0x17e21c5c5df0039 0x172429443958b92) (w 0xfa62ee801c87cb 0xa52215c5db0039 0x172424042958b92 0x11be237801c886f)) (q (w 0x11ea23ac4750039 0x172423f447b8b92 0x12062e4848288ff 0x186223cc4790039) (w 0x172414944838b92 0x126e2f9801c8527 0x2b72148c2910039 0x17245b9449d8b92))) (q (q (w 0x14a62e48bd28947 0x33722b4c5c90bf5 0x172414b456f8b92 0x167e2e48a9c852f) (w 0x270a2dbc5c918d1 0x172446845c78b92 0x17762e48a488bb7 0x2d9a22cc4590039)) (q (w 0x172448a45df8b92 0x17d62e48d2a8be7 0x722fcc5c91a41 0xc2c00e45fb9726) (w 0x18562e487908617 0x7230ccb9b0039 0xad400e467d95f2 0xa2e145801c856b))))) (q (q (q (q (w 0x2ab2353c5c910f1 0x172412246c78b92 0x17262e48bbc848b 0xd6a00ec7f90039) (w 0x18cc19b831b043e 0x1acc17482e50586 0x249c424431b8c86 0x1e465fc8d948ef7)) (q (w 0x18123d4c4eb14d9 0x97c00546059746 0x108c28e47f984c6 0x22de358882090f3) (w 0x230e3b18523185d 0x1632463c86b10da 0x1d8c39386b117ee 0x234610285931197))) (q (q (w 0x277c19d85cd0c45 0x1d44393858d182a 0x234430b86450ec6 0x81446382050b26) (w 0x138c44e45cd8b26 0x234630b888f054a 0x227450d84b712ad 0x223c2c988d1118a)) (q (w 0x21fa468c5cd0c2e 0x185c44788d10eca 0x22e42c98205118e 0xdcc23f487f8b9a) (w 0x8b42d289b509b6 0x120c468c0590012 0x151247cc22d0436 0x1d442c985458bc6)))) (q (q (q (w 0x21fc42389158c8a 0x20465a49278b9a 0x236c31c87a312ae 0x9ec276882f0a0e) (w 0x277c0f6826f04ee 0x130c4da83df113a 0xfc3f8885b1152 0x1b54320822d0436)) (q (w 0x21fc47c88471246 0x164c10288c71172 0x173449388c50ee2 0x127213dc87f0906) (w 0xf940eb8d5b0952 0x141e11682170012 0x31022e6c0d902c9 0x20d23d1c98b047a))) (q (q (w 0x363a43fc84d1162 0x154a458c75d0676 0x22c43a5480b9016 0x202c2ae887f0bc6) (w 0x168c46885070f46 0x1dc410285930906 0x8b410b827b07ca 0x2e7c2dc85528a0f)) (q (w 0x20e4358883c8e97 0x141e5e285068ee3 0x1d5415285fd0bbd 0x164c49186f71352) (w 0x6a42e687a30c2e 0x15dc57285b916ca 0x9ec1f282191016 0x16944da83fd0b46))))))) (q (q (q (q (q (q (w 0x141c10d832f0652 0x1ac444a427b845a 0x177e3b888468a0f 0x2b942c1828716e9) (w 0x86c29f864b003a 0x8b42d1884b042e 0x17f62ae86088b07 0x17f23aac8b7105d)) (q (w 0x24e42ef45fd8e86 0x17f45a782510bbf 0x184c10285930d52 0x9ec11685a31096) (w 0xbb43aa45fd8c8a 0xb8c2c182050b26 0x20923aac27b0bfa 0xb8c2c1875505da))) (q (q (w 0x160e13d86130bfa 0x160c43985071189 0x9ec30982050b26 0x160e29586188a0f) (w 0x28ac2ef45fd8bf6 0x310461f825105c6 0x85c6368ae50702 0x168c28389b507ea)) (q (w 0x9ec4258613045a 0x177a3aac593040a 0x1acc12885b915c2 0x1d540ef8629173e) (w 0x86c00182050b26 0x31b457285fd0702 0x26d41fa884b042e 0x184c11685a30a0e)))) (q (q (q (w 0x2bb43b1421784f6 0x9ee1bb888f1266 0x1f121facb490f85 0xfd42a385231942) (w 0x18a43b189210e2e 0x141e4b5862687eb 0x2b942e6807107e9 0xddc1fe85a518da)) (q (w 0xcbc0d4808d00ea 0xe7c24c827b0652 0x2d3c2ae836f14a2 0x212c10c841d047e) (w 0x1114187821b0c2e 0x14fc1b983f10a5e 0x16e610b822d136a 0x59406989cb121d))) (q (q (w 0x16e4061892f07ea 0xe7c24c8cf704f6 0xddc1fe836f0b4a 0x1d429f83730a5e) (w 0x29440d48243011a 0xca44258617065e 0x2d3c2ae821b0656 0x8641f8841d047e)) (q (w 0x85c4da8445061e 0x259c6be427b845a 0x2d240bb87b901ca 0x178c275862087eb) (w 0x25ac37581130f72 0x212c1fa865d0cbe 0x3944b38c9c87eb 0x197c37584a08b73))))) (q (q (q (q (w 0xfd449985b902ee 0x30c57285cd00e2 0x150c3df87a317a2 0xca419583e504f6) (w 0x6a419786171096 0xddc03a808d047e 0x1074528821b0432 0xfc41fe830f0a5e)) (q (w 0x16944da8373088a 0x85c11685930a7e 0x1f1448687c280e3 0x211c48688448353) (w 0x8b403885a2842f 0x2f40aa816280e3 0x8662af8b76817b 0x8b62da8b910b65))) (q (q (w 0x119c5608d510dc1 0x1d44d9427b8cd6 0xfd621c8be08657 0x212441f8cd31071) (w 0x169613b892487fb 0x16d63d2883105d6 0x291a0bcc08102f1 0x63e41387b1031e)) (q (w 0x20c22e6c36f19ad 0x2fec48945df99a6 0x34bc3114621905a 0x286a370c5e30d4a) (w 0x35923aac827031a 0x18ac09d8175008a 0x24144bc83a31142 0x19046a380f301ee)))) (q (q (q (w 0x20923b8c9230dee 0x48c04f47558eaa 0x1d5630b87548f73 0x1d6c57985210ca1) (w 0x18ec36286c1090e 0x20841ad83370cce 0x244433485af105a 0x207c3e788291062)) (q (w 0x191438186a9103a 0x25e41f389230dda 0xbdc17a83a7104e 0x20d22d7c8350c02) (w 0x1946322874315ee 0x1b0419b8a8b1591 0x17942f3878b0c02 0x1f3c4148c4e8bcb))) (q (q (w 0xd6a300c827103e 0x16bc300833713d6 0x179447f82f505ee 0xf9c328855d074e) (w 0x63447a89790846 0x20d432286a90e06 0x209c40f87cf1052 0xd5a2d7c755103a)) (q (w 0x8bc1a743579456 0x180630988248bcb 0x33cc328c33b18c1 0x106c4da46c5903a) (w 0x113460384091682 0x1caa204c08d049a 0x844619441b958e 0x6dc1078d0e8e57)))))) (q (q (q (q (q (w 0x1efe3318d7e8f17 0x1f161658c250591 0x256243fc18d1135 0xb8c57748b1820a) (w 0x234638f8676916f 0x33cc46dc4231209 0xc5c0ab48f9904e 0x288c2c785cb1416)) (q (w 0x1f440a184db077a 0x16542a1808b15e6 0x248c376864111f2 0x1dcc5228725105e) (w 0x10e44b6866f087e 0x20a448283e709da 0x1e4c5608001103e 0x185c40e83450976))) (q (q (w 0x63c41583750922 0x33cc413897909ba 0x8241e6458f8802 0x20b45b688c30b16) (w 0x130c30b881d0b1e 0x2914392882f0b2a 0x13b421c896d0d96 0x33cc482897907ce)) (q (w 0x207c41488270802 0x230c54b858a8b1f 0x1654417882d16da 0x2ae44b688310d96) (w 0x20a41b883a1101e 0xf944178821103e 0xe146cc896c8743 0x321c5b6854706fa)))) (q (q (q (w 0x2074537855d0ae6 0xe842c788310c2e 0x207c3e788291042 0x1c5448283e711f2) (w 0x190452287250ec2 0x1e4c56080011246 0x25e4276882b0976 0x33cc4138a1b104a)) (q (w 0x163e31080008743 0x172e12882e31591 0x12542c78a25187e 0x12ec56088f906ea) (w 0xe8421688311056 0x163e4138cf3120a 0x163c3108c591001 0x10b421788310ee6))) (q (q (w 0x209c67989050742 0x20ac25d8ac10002 0x116c245875a8743 0x163e1d38d8688b7) (w 0x2342310c45f15e5 0x207c414895317b2 0x286c41346cb906a 0xe861d085ae91f3)) (q (w 0x20c43b98267127d 0x249e410842d085e 0x24ce0a181470fa1 0x99c0cb8bd7193e) (w 0x334c21788310ee6 0x2414211897909ba 0x3dc58e493999e6 0x10ec25081750d82))))) (q (q (q (q (w 0x1dcc1bb807509da 0xf444728419083a 0x1f3c41489391042 0x20041ef818f103e) (w 0xdbc25f8755103a 0x1bac4bc83a106e6 0x108c49186410ec2 0x209c6798001120a)) (q (w 0x25b44ba8d64897f 0x4f41d1801f01e6 0x1a8c6a38b8d09be 0x1bac4b884bf104a) (w 0x25e43b08a45120a 0x207c3e788290002 0xe841ef882719e6 0x20ba25fc755103a))) (q (q (w 0xc8c26885d10136 0x1a7409e8043008a 0x33cc5c68a4512e2 0x1cfc4a28972808b) (w 0x39c02286390c56 0x2e3464b84df01d2 0x1f3c4148979120a 0x20744138cf3103e)) (q (w 0x12fc25b87930eaa 0x108c68a8926808b 0x1fc31c8d088647 0x444e780e71042) (w 0x4ac499817502e6 0x63c40f87cf1052 0x12dc3c988010742 0x33cc0228825097e)))) (q (q (q (w 0x19043228703104e 0x8c050473f9246 0x99c134821b0492 0x1dcc418806b0112) (w 0x273c410819119a6 0x1e4c1b9836f0006 0x8e67989050846 0x31b413381df17b9)) (q (w 0x20841e888e48143 0x33cc050883119a6 0xf4456c84188143 0x2843b9842f1042) (w 0x108c191873f0046 0x11441284fb120a 0x63c67984bf096e 0x1d5440083a1104e))) (q (q (w 0x124423d40238b5e 0x2861558292808b 0x33cc41085df104d 0x12f449f8374831f) (w 0x92663788a28323 0x248a191c2ed06b1 0x13ac26643a19b1a 0xc8c4a4851a8833)) (q (w 0x12fe2ca88c2897b 0x99c48081950f05 0x14f42df8ba50846 0x185c44588990a7e) (w 0x65462444cd80f6 0x2e9412882670f06 0x1ec26688431132 0x14fe176851e899b))))))))) (q (q (q (q (q (q (q (q (w 0x30722d7c10b0d8d 0x14c42ca8c1f0e6a 0x96444c88570fd6 0x2afc45584cd115e) (w 0x22bc4218899010e 0x1aa43978b4b099a 0x6fc0dd8c050c8a 0x184465d45318382)) (q (w 0x18a434b82c905c6 0x7040df81bb0a82 0x14ec29e8553038a 0x250441582771056) (w 0x210c29e853b00f6 0x184c44541bb8a62 0x22bc44c8d3109c6 0x6ec421833b099a))) (q (q (w 0x10fc6c441bb9156 0x138c30b888a837f 0x22620ddc1bb1132 0x6ee5a581bb12f2) (w 0x12020e0c18d12b1 0x43a240c84b0c2e 0x368a087c0c70cc2 0x4f437944cd87ae)) (q (w 0x129c087453191c2 0x1ec48e8712821f 0x31c072810f0206 0x31d40818958821f) (w 0x43e063810f031a 0x146028805b02bd 0x16e08784cd1511 0x19aa087c5dd1799)))) (q (q (q (w 0x115c07284810742 0x16c25580c706ee 0x12060cb8d1680b7 0x9401684d70841) (w 0x133602d80c7022a 0xb400183db0841 0xdcc02d8115004a 0x9606384cd08fa)) (q (w 0x1460bd80511931 0x184a012c4a70049 0x304a02dc47d08fe 0x45621f89f30e12) (w 0x6ec25484b11231 0xe2e295838a88fb 0x11fe0328cd502c5 0x23c21bac1bb06e9))) (q (q (w 0x6ec4fd44a78376 0x13360dd89168953 0x3229dc1bb1231 0x6ec005400d8376) (w 0x1e0dd80068017 0x2b020e5c1bb0395 0x6ec569453d8376 0x12ee0dd84ba8a83)) (q (w 0x159a2efc1bb16a1 0x6ec3b345678376 0x1bce0dd875e8d8f 0x2c12384c1bb13a1) (w 0x6ec4f347138376 0x1d560dd8bce8e7f 0x2fca0a7c1bb029d 0x6ec297475f8376))))) (q (q (q (q (w 0x1d9e0dd8d688a5f 0x34ea3c1c1bb14d1 0x6ec5dc47938376 0x1e6e0dd879a8fd7) (w 0x8a21d8c1bb0761 0x6ec1dd42298376 0x112e0dd844a8777 0x2782400c1bb1671)) (q (w 0x6ec141482b8376 0x210e0dd898c8507 0x80a1dcc1bb0771 0x6ec01542038376) (w 0x16760dd859c8057 0xd1200ec1bb0039 0x6ec3fc43458376 0x9ee0dd827a8ff3))) (q (q (w 0x5720c8c1bb0321 0x97c69341bb81be 0x30642458c1a90af 0x122e0ab8d3118c2) (w 0xf9c08c8d910235 0x226625289909117 0x22ae1b183651651 0x256c2e183f1094d)) (q (w 0x8145be8410915f 0xd7c491809b0daa 0x2182478c36506c2 0x25c2c98a8d14f2) (w 0x10442058a4f0846 0x248c52286d50e4a 0x99c3bb836106be 0x213c03d88f104a2)))) (q (q (q (w 0x23c6585853c812f 0x3e437484e310a9 0x214c1b1836106be 0x26fc30446e98c2e) (w 0x157443082ed1156 0x1ba44288a950d32 0x1a6642583e5012e 0x634385831506b1)) (q (w 0x642374c8df10aa 0x125456b818d0b76 0xbb44308c3f10aa 0x248434b86e905c6) (w 0x3e432c86ef0d66 0x125634c88370932 0x345403a8a7b10a5 0x215422283ed031a))) (q (q (w 0xe4c1b18361094e 0x23a430488608b77 0x94c32f856b0d0e 0x246c3bb827104a2) (w 0x1d40468ae715b6 0x150c2d383670fae 0x16ec3cb82eb00f6 0x1a6441b849510a2)) (q (w 0x2d143da4367812e 0x28b40cd812b0262 0x124c24b8423089a 0x14ec1f6841f0bbe) (w 0xe4c42a83670de6 0xd84075853110a6 0x16ec3cb818506c6 0x1a6441b849510a2)))))) (q (q (q (q (q (w 0x50c0b04097812e 0xb6455f43678a82 0x216a16cc33b15de 0xd846824097812e) (w 0x12dc62b449586c6 0x1d8438a854d058a 0xbb417588610f2e 0x25c42c836506be)) (q (w 0x102c2d4858a858b 0x1c544a587270a8e 0xd841af87610ec6 0x216c04b885906ca) (w 0xb140ca835c8817 0x94431486b30dd6 0x215422687770b82 0x1c542a3855d0b7e))) (q (q (w 0x162c2c9835f0ec2 0x216c1b287630e4e 0x213c1b0809710b2 0xd9412040978816) (w 0x1bdc24a419586c6 0x1c9c51142419246 0xd8442d82c58ec6 0x25e04b885d06ca)) (q (w 0x20da205c4dd0a31 0x184c429884b0482 0xd944968a448483 0x256a24ac24106c6) (w 0x2d1c0bb44978952 0x1466359892106ba 0x65643081950481 0xf944c582c510b9)))) (q (q (q (w 0x9041b2836110b6 0x25c40f880503ae 0xb8c3fb4195832a 0x81413782db048e) (w 0x26c3548495038a 0xd7c42d8645121a 0x207c402836506c2 0x65442c8837012e)) (q (w 0x186c52740978482 0x1d6c4b887250996 0xd8c1b28361148a 0x90404b861710a6) (w 0x6562528b88812f 0x90603f813b02e9 0x4be04b80e7025d 0x1d7a162c7830b85))) (q (q (w 0x23641ac42fd85fa 0x96c408435f82e6 0xd8e473817486c3 0x1f321b2c0ab1091) (w 0x11c406b449580ea 0x132e56a849e81af 0x1dfc44f8871107d 0x16a62f18c7e8a63)) (q (w 0xddc1c9872d0001 0x16fe0848d328b77 0xef426d84770c59 0x142a185230136) (w 0x232464a88488b83 0x3942b345df9062 0x1a1e07c8d468cb3 0x136a2b2c5650c05))))) (q (q (q (q (w 0x9843ac46998bb6 0x69465787ec8dd3 0xbe46bf46f3833e 0x90462988a085f3) (w 0x24144bc86410852 0x2a123bbc0971246 0x2acc6104797812e 0xe145d4866a8f6b)) (q (w 0x208c2b8438586ee 0xe14317862b0e3a 0x1d3c3da81c50a9a 0x5ca1c2c0970152) (w 0x27d23a7c2cb12c6 0x63444f44138826 0x1fde25b8cde8faf 0x1f1a402c77b18c1))) (q (q (w 0x34a2408c8491412 0x9cc10f81eb1342 0x29f440281690c82 0x1fd4491873314ee) (w 0x1dec3e38849115a 0x184c0b4c0971376 0x50c0a5812b0152 0x25c03c8944900b)) (q (w 0x242c2038904903f 0x1e940768407933a 0x208e44f818d1102 0x21243bd89db14ed) (w 0x227c2fc80828ef7 0xeec168830512f6 0x184c0cb815109f6 0x14004838d017e)))) (q (q (q (w 0x1442142c805050a 0x22ec49186d50862 0x75c4e343bb90de 0x313403e80090776) (w 0x9bc3bd82850f12 0xa1603d888110de 0xc041298257189d 0x1f419d8a8f0a0a)) (q (w 0xec0bd889f01f2 0x22b43fa80050f12 0x25c418886f1092 0x65c4aa87c68077) (w 0x26ec4aa419782f6 0x4a401c83670f8e 0xe3405f826f032e 0x3e40cbc0050012))) (q (q (w 0x241c680bf0076 0x2844188849000a 0xa4c15482990372 0xee44082850c26) (w 0x184c42480ef0b69 0x1042077c03b1102 0x2eb43cb82d11af2 0x17a446485970b0e)) (q (w 0x2a431286a50c4e 0x241c688ad0fea 0x2124104833b000a 0x2e641ec42579182) (w 0x277c12b84dd09b6 0x191449187510daa 0x334004826f100a 0x220443786131092))))))) (q (q (q (q (q (q (w 0xee03d80ef0076 0x177403d8d751799 0xafc34f854307ca 0x14004838d0c26) (w 0x95e589856e81df 0x12dc44f8abd0f49 0x184c418833b04ae 0x3bc42486450d52)) (q (w 0x102c26d403b8076 0x227c2a383d1074e 0x167c13d83770a7a 0x130c45680a9095a) (w 0x1c5c32287030932 0x17542ec84890ec6 0x230469988bb0a46 0xec522873904de))) (q (q (w 0x241c680cd100a 0x3be04b8613000a 0xb3c60681c90c6d 0x9ee04b80f911be) (w 0x2a40b4c9db02d1 0x150453f42858c26 0x356c5e68579138e 0x242ee894103ae)) (q (w 0x6143d242d187ca 0x2eb4171830518c2 0xb4452287390b3e 0xcec03d82850c26) (w 0x241c6826f1092 0x334402803b000a 0x2bf462389768603 0x1d4046866513fe)))) (q (q (q (w 0x1e921ddc1bd01f2 0x94413682f1032e 0xeec4e3824b038a 0x6e40de82a90436) (w 0x20c4050829301f2 0x9bc309807b0602 0x220401d88490012 0x105c4e3403b81de)) (q (w 0x257a050cd5b03ae 0x185c1bb89c7038a 0x9dc077c0f90842 0x185c4b388491062) (w 0x1403a84d70c5a 0x33422b86130012 0x65e06384771102 0x18b44b380ef1061))) (q (q (w 0x115c004800509ae 0x31c23b8881019a 0x184c13b896481df 0x112c20f42f181de) (w 0x24340ba83770cca 0x248c0e283190c82 0xd9445d89c70b82 0xbc441889670156)) (q (w 0x2426988c101de 0x201406684730c26 0x2322055c197018e 0x3b43d28b030a52) (w 0x22ec291875b133a 0x184c4b386651182 0x11dc44080cd08ae 0x2ac0468197018e))))) (q (q (q (q (w 0x65c332899c818f 0x20c407c80ab011a 0x1ec23b8881018e 0x31e34e8a448157) (w 0xb3c00c87d71339 0x18cc61e87610c7a 0x22b43fa82e905ca 0x23aa066c0971092)) (q (w 0x81c13b80cd0fae 0xc7c18e88491182 0x184c13b80e5018e 0x23aa063c8490676) (w 0xa4a066c0eb030a 0x3be309803b055e 0x1e94066c2eb0199 0x184c06380cf01a6))) (q (q (w 0x2ac15f80ef1092 0x234c69440c7900a 0x248c5258641040a 0x220407c895481df) (w 0xafc1f280ef0fee 0x1e943e3884904ee 0x31c4dd89db1022 0x31e03d8613000a)) (q (w 0x23412588d70841 0xe14486878906ee 0x24a45c18139038a 0x318412881eb05c6) (w 0xcec45687f51832 0x212432286a90a46 0x1c9c38b88c11176 0x20c414282d10ec6)))) (q (q (q (w 0x2014055807b018e 0x2ae30b87d70c26 0x185c01d82af0ad1 0x208c437403b8c26) (w 0x21bc0c68406818f 0x220407c80ab113e 0x259c581808281df 0x3bc41880ff00f6)) (q (w 0x2ac002889f018e 0x31d457740c78076 0x33c5f280d305c6 0x2a4004890902d2) (w 0x31c23b803b100a 0x212430986450d52 0x3ac2da40ef8c2e 0x5a20c2c8310f4a))) (q (q (w 0x3bc0c28ce101a6 0x185c42488050152 0x31c23b803b0c26 0x31e06d8b448077) (w 0x21244b482770e9d 0x196c381815881b7 0x6340b4c70b01df 0x3bc0b941859062)) (q (w 0x90403b844081df 0x228435a8c530db2 0x18c20cbc09709be 0x25c31b424b812e) (w 0xa4e04b8638850b 0xdb2168c0970a25 0x25c35f42f1812e 0xd9604b896c8603)))))) (q (q (q (q (q (w 0x18aa1b6c0970d81 0x25c3174385812e 0x102e04b86fa8777 0x2baa218c0971645) (w 0x25c58e4473812e 0x135e04b867e89a7 0x254a096c0970259 0x25c60e4513812e)) (q (w 0x15a604b8c528a53 0x13ba2b7c0971879 0x25c09f44ef812e 0x2d604b80b4827f) (w 0x2b3a2cfc0971901 0x25c24645b5812e 0xc8604b8320891b 0x2b2a2e0c0971371))) (q (q (w 0x25c21345dd812e 0x18ae04b8972884f 0x34221fac09707e9 0x25c19e462f812e) (w 0x18c604b86e4867b 0x15fa03cc09700f1 0x25c3ff457f812e 0x18e604b8ca48c6f)) (q (w 0x782332c0971141 0x25c37041e1812e 0x1a9604b87708cff 0x1ea04bc0971115) (w 0x35c436d46b59662 0x1afe2b38a3108f2 0x1be2360c08f0db5 0x185451846d99426)))) (q (q (q (w 0x1542de841c8dc3 0x1ec0eb808f1282 0x1b961eb861307ca 0xc24c8d710c59) (w 0xbe43cf46f987ae 0x14f425888f31146 0x248c31489470d66 0x111423683450ed6)) (q (w 0x23f420e84230e12 0x1b9437c866b13fa 0xbe630b8d7107ae 0xd2403d8b1b175d) (w 0x9b402a46e59932 0x75c6138a630422 0x17d413646f992fe 0x85c0988a7c8beb))) (q (q (w 0x17d402a81c50352 0x6a61bb82050422 0x17c4f18bb51865 0xf5c59986f90352) (w 0xbe403d861307ca 0x17e3728d710692 0x6a61eb80030c59 0x6a4236849309b5)) (q (w 0x12720d4c37507ae 0x6a40eb8bcd1086 0x1ec4728c8b11aa 0x1b946b883e500be) (w 0x184c1eb80090006 0x75c44c405f85f2 0x23541a280250bb6 0xf5c001808f1666))))) (q (q (q (q (w 0x185c03d805f0c26 0x17e4cb807a804b 0x27d400180591669 0x6a6012808f07ae) (w 0xbe664c83491831 0x9441eb88d50a82 0x1b960128b2d011e 0xc372889909b5)) (q (w 0xf5c0d489f51666 0x240c3df46e5811e 0x136c04e84dd02f6 0x235423689ab068a) (w 0x7dc027841d0846 0x77c0dc81f50946 0x2d045a786290d66 0x2cd41088b3300aa))) (q (q (w 0x6a430986e50006 0x23c1eb89f5165a 0x96c646404f804a 0x18a43598c1906b2) (w 0x1acc10b85df0676 0x13c225892f0c52 0x7d40dc8b4f0946 0x1540e281df1682)) (q (w 0x184c59a82110dca 0x107459983770006 0x23c1eb89f5165a 0x51c17c404f804a) (w 0x6a65d78251029a 0x26ac22a805b09b5 0xf5c047841d0012 0x2d3a02dc1a9009e)))) (q (q (q (w 0xd120efc0551682 0x16f440580730922 0xf940128b3303be 0x18b420e87090c26) (w 0x23f400188d5009e 0x9604783d70352 0x9601282610e55 0x107422584a91861)) (q (w 0x16c04783d70352 0x32544624025804a 0x1ea027c82f108e 0xe141b24025804a) (w 0x16e16589bd04f2 0x1ea039c8e500f5 0x8ac03d41a98112 0x162c11184d683eb))) (q (q (w 0x1a42111c3c51782 0x62c5bb422b83ae 0xe8c1f38ad48317 0x181c2e782ca85f3) (w 0x23459d434585da 0x11b603d83d783ae 0x2b241a382f70c65 0x19143548b1f1832)) (q (w 0x2260448b3a8947 0xb5c1bf8ae30b3d 0xc74023831e8b3f 0x29dc1618732863f) (w 0x1a462b3866a8c0f 0x9dc06d8a3701ca 0x123206dc9691092 0x23cc1d4801309c2)))))))) (q (q (q (q (q (q (w 0x251c08d81190a36 0x1d3c02086950caa 0x3ac0c38a710596 0x4c09d80968753) (w 0x5cc48d851b11e6 0x195432089470236 0x2542009c0eb030e 0xa0409d84e10b9e)) (q (w 0x193c344838505e2 0x2b424780d10c9a 0x46c08c83ab002a 0x2d200ac29f030e) (w 0x6427083a700b6 0x246c28d88f30276 0x195c32d870d02e6 0xb3414f80150ca6))) (q (q (w 0x1d2434a89d30c12 0x61c07583a90026 0x561c286328027 0x248a02dc1c51219) (w 0x20c204bc37f1b26 0x1c0c33440ad9ad6 0x15cc2f98b4e81a3 0x46e59286a08233)) (q (w 0x5ce4e4893d0645 0x109420683e31205 0x14320c3c9230daa 0x1ea140c1750102) (w 0xe0c208429f92fa 0x2f1c20743a98102 0x65c14043ab9996 0x3f20cbc73302ea)))) (q (q (q (w 0x24ac47080810776 0x10b40cb40fd8482 0x1bdc32084250852 0xe642ad41979246) (w 0x97c497428183b6 0xf8e08088b084bf 0x1ea0f8c1f10f8d 0x9dc2eb4085810a)) (q (w 0x103e23e8566881b 0x1ea23ec25f00f5 0x10541ff448d848e 0xfdc04e4417882e) (w 0x6a404f40a5814a 0x63441f41a980d6 0x24bc01981a8891f 0x31d40bd84a71932))) (q (q (w 0x24bc0198c748353 0x93c0fd82288067 0x93e03d8229849a 0x1c131c26300f5) (w 0x31d40bd812901be 0x1a270c92f1932 0x8bc27082b103f6 0xcc0bd8029014a)) (q (w 0x24bc63a84a7020a 0x31d408284ac8053 0x2da41aa8d848563 0x1b4421184e18abe) (w 0x12c43c187d7096e 0x14360d4892f18ea 0x1484394818d17f1 0x1d401385850aae))))) (q (q (q (q (w 0x17941a780a5036e 0x57c61c80df0b2a 0xcc211817b02aa 0xfdc25b83b51932) (w 0x1e0c3eb844b186a 0x21fc001892f0962 0x140d484a90a1a 0x9e63a84a70052)) (q (w 0x184c2f188030eb5 0x115c286887f004e 0x12dc36880290562 0x24bc63a84b10f06) (w 0xa642580278352 0xa443f86151535 0x14013861709c2 0x12dc36881050846))) (q (q (w 0x31d425887830fae 0x289a013c1a9125e 0x30e41e289230dee 0x21fc1cc84ad08ae) (w 0x108c30b8c3b09c2 0x1f5c25b86d1020a 0x12c42258c350f06 0xfdc0bd8027125e)) (q (w 0x31d464c81a9094e 0x33cc206875c8053 0x156415881db08ae 0x180c43f855d0732) (w 0x1d0c50885e309c2 0xa405e86130c8a 0x1e0c1fb87d7004e 0x12dc25884a70da2)))) (q (q (q (w 0x31d464c892f0952 0x5ec00181a90846 0x58c1998832804f 0x5ec03081471872) (w 0x136a014c92f1932 0x1b42019c4770286 0xb143eb8029096e 0x37c2f2834f046e)) (q (w 0x51c24084f902c6 0x184c01981c100c2 0x326463a802702f6 0xc3403d4029925e) (w 0x296042809e8067 0xa4082c4fb094d 0x1ea014cc9918ea 0x1fec3eb41558ff2))) (q (q (w 0x274211878304a2 0x30e41ba8039013e 0x18402b83d509f2 0x24bc64c8c7502f6) (w 0x58415581508073 0x34c23b8ce1020a 0x9c0bd80390382 0x70201ccc9918ea)) (q (w 0xa401c81470286 0x1d4a014c0271932 0xd4c2d240398676 0x6c421b409d9956) (w 0x4161b983f307ee 0x32e08280cb086d 0x30ec21187df1871 0x4161bb8c350052)))))) (q (q (q (q (q (w 0x1c9c61c834103c1 0x16ac354872f0ea2 0x60c29c85ef0bda 0x243c1ab86450ec6) (w 0x12dc36882ed11fe 0x1520b0c33b18ea 0x1ec08d81d70ff2 0x24bc01384790382)) (q (w 0x138443f816119e6 0x31d425b86d10fae 0x108c0bd84ad0196 0x12c449787831932) (w 0x32e63a84a707be 0x14c1ab82510ef1 0x1340af82ed0666 0x41c080811f19e6))) (q (q (w 0xa40bd80cb0242 0x41461a848f1932 0xfdc25484b70da2 0xe2a026cc75094e) (w 0x111c25340cb8936 0x1360268c75125e 0x416102881b00f5 0xae414587230fad)) (q (w 0x99c12f80bd001a 0x30e429583bd006e 0x239404f80a30762 0x18c0e0807b011a) (w 0x21fc014802702f6 0x12c41ba806b0da2 0x3264026892f096a 0x27bc3eb40bd98ea)))) (q (q (q (w 0x15142c984b51222 0x123c63a804d0bc6 0x21fc32287510da2 0x6a631d836c823f) (w 0x2de20d8c10103a9 0x1f8461c41b786aa 0xe7422b89230dee 0x30d40148c3b091e)) (q (w 0x29a0edc027017a 0x18406f811d02aa 0x14c090809e814f 0x1840ed80a702be) (w 0x9c0bd892f0382 0xa422c8c99009a 0x2f463a811f0362 0x29c25b8c74814f))) (q (q (w 0x1b4417188fe814f 0x1f5c133870e817b 0x30d43508cf302c2 0x2f408ec07b092e) (w 0x116425b86d10bc6 0x123c1ef83ef092e 0x12c4080802906ea 0x121c35d40bd814e)) (q (w 0x1c9426784d10b16 0x164c4918a450dee 0x30e41ee83c507fe 0x4ac05480090a86) (w 0x33ca08fcc351876 0x47c03d89671956 0x3243e58333091e 0x1ac0af81670256))))) (q (q (q (w 0x126425a8375017a 0x404026802902f6 0x24bc06980a70962 0xe1c03d40bd9932) (w 0x59c02987b88193 0x24bc64c817b1926 0x484093811c80a7 0x12c41ba83df125e)) (q (w 0x14c05284b50e26 0x123c053804d02f6 0x2f40e080610052 0x14e4978c99004e) (w 0x9c05e80850381 0x35cc2d140a5925e 0x18422c805107fe 0xffa080c92f1932))) (q (q (w 0x24bc64c806100a2 0x144389811c80a3 0x49c1178101122a 0x27c05181210246) (w 0xf7c02980a503ba 0x7041ba86d100c2 0x12dc64c892f091e 0x5ec05e84b1096a)) (w 0x150c0268029004e 0x212c014cc75014e 0x9b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,20106601917395090568547027024315908121),(10,247603725516224686323537100806),(14,8892371076209278574706),(16,59485062437019639940397353020015870024),(17,12214755382),(18,14698537099),(19,14429511713),(20,14429929505),(21,69823804979453883109982376),(23,9150517408498885935224),(25,7453250304037310570635),(26,481938492550144017),(28,66528171753531),(29,131956093378672),(34,119861130453107),(38,14429339681),(39,11807033202148496982048),(42,96768768655499),(45,752164366870962246),(46,569518312424582741827056156806),(47,113812004274315),(49,936862535705043083),(51,72845898136035275971076235),(56,1941675),(57,113813212446865),(60,117578587760863920963895313),(61,174),(65,9150666050926625734753),(66,9731956875),(67,508960090381312032),(68,1085463728604979335),(69,1040445877024596103),(75,463918595677175822),(76,136904768463029),(77,58830449360938),(78,4243016879569996300310),(80,571996610096520293058740609162),(85,1080984320984899696),(86,8855274924974552252467),(90,34456525915544701768908806),(91,1116994970223255607),(97,1116995523670302840),(99,4462657536921223530864991035064458),(100,132502560841867),(101,9187514493733734596722),(102,63225878470681),(104,1855545175393820704),(107,64987621918987124745617555),(109,326709458124557071363288025790395789533216),(119,436899193781698582),(126,47521746761534239977301491585189609490),(130,132505043869739),(135,614090803558139171936910303347),(136,117659959230615),(137,1540294300586926150),(138,34156102444244242884984849),(140,9187564043223495475315),(141,1040432131384664214),(146,1035928528602734689),(150,1841990941238583302),(151,1841990940970115082),(159,222846737750257574251306500102),(164,9150620991290315456632),(167,8043591158639566749851),(168,66497783078335928956305556),(169,3383607),(170,98967925956747),(171,63779258589244),(172,193520556793888),(173,1040455770481967273),(180,3579078225698190786586),(181,14020070494803673833564),(184,9150621008333282263137),(185,36574249064727902658232346),(186,157232310468622),(187,157232310435854),(188,1288072925882269703),(190,393245),(191,4243165518150721036314),(193,544997682620997665),(194,72542264296177071446220826),(195,436892599731879950),(197,517972787999858726),(199,131955221250102),(200,8892371092703899353264),(201,72845455409661261185933454),(202,8043735295270669844679),(203,19109680920556404512522981911174578202),(204,62870636558501530330816648),(206,80273610948643),(211,91819019944070),(212,247613398103517349159771635746),(213,98416089710726),(214,124804368777350),(215,14905419600110310195234),(217,95117554827398),(218,99515601338502),(219,111225640025577860217905185),(221,56826191963904516446953612),(223,1657386792527863825),(224,80273610948641),(225,194621209362531),(229,1121528812595175628),(230,1324114368224616454),(233,8892371075658583056529),(234,8486470661086043594866),(238,69823399137573463825432678),(239,72845123255674645127725195),(243,103375628089504463476916294),(244,1765467132310904838),(246,7248511035),(248,1117024659453141020),(249,100617193595030),(250,12684992654),(252,277331515939561726011110653986),(255,10201727009),(256,9150666051479267647654),(257,8523382166934332252302),(261,1342104577746755594),(262,556754126814246795083136765732381461413922),(266,1117024664419123305),(267,8486340006663701348390),(268,108203325485551235583762470),(269,102266125508746),(273,7342497225312352008643820904333318),(276,833264898855452814),(277,9187564043223428407471),(278,61146921975065661993044060364001869858),(282,981897980947316763),(284,8744693534779314937998),(285,72845344589573134576918664),(288,1288079526508888075),(290,950359589014364275),(292,136354072559709),(293,1787947744971800582),(295,101716906524814),(299,1117024661197971568),(305,11879653521),(306,544998783407841367),(308,1121528812594897041),(317,51509958133631061579194132508990128138),(318,11289668611578937106450),(319,2454448890835900699883448677187600),(320,1040455773166428295),(321,72844680538322124993282214),(322,1823976541990764550),(323,100617462112370),(326,172629432950834),(327,1121499123901980838),(328,100617327632498),(329,1841990940500246534),(330,819754100241612915),(331,616566683599636299254683041907),(333,6715096760428146147345),(334,29319808766374983864942618),(335,127558852591799),(336,1558295504352829451),(338,66528171884636),(346,968387731620257906),(354,1085497266796888209),(355,104584702257691367991533587),(360,123623216985037856403734538),(361,11806997156854105505824),(362,85769021268059),(363,103367400792108542871592982),(364,792376530062711697818893344800),(376,1805998431794724936),(380,2028471242300673572443619741220870),(381,614054529363309102598229131288),(382,6826119560573819879577),(384,1824012830304206920),(389,75264524642085775422398578),(391,114363102224523),(393,792375319070627035314632597536),(397,71952335094390630085134960507564015639),(399,1414163272303001611),(400,17780452833154253255857309269333590034),(401,1441218405239021600),(403,12987016787981905428497),(405,113812741693455),(414,2434168959229534236064487764787234),(415,1711431637256331309),(416,199018853261347),(418,113650464570099624745295894),(420,12483526717),(427,4026990640),(431,270246766115504150),(432,7583760401),(433,252227969559511054),(434,1747451636638908488),(435,66196068168295132548989075),(436,36574286196934320937377824),(438,1837523629186318408),(442,14228750536),(444,517972787127312463),(448,136905640812658),(450,1751918947952836614),(451,1085463728873414795),(452,1040455772629557383),(454,98416425255046),(456,1121523315976626377),(458,136355885252723),(462,8486470663288824971398),(464,47834259308566),(468,1504258905692782599),(469,827016489835519112375316299790),(470,15532626928410053623816),(471,8560329705974331482318),(473,576949579437753854169768378502),(475,132505044328590),(476,1085466478256726191),(477,1769933346462318598),(486,12175256455500821782538),(487,12175328519691929477130),(491,8892371088853662294161),(497,968358042658750560),(498,1859699),(500,15235178610),(502,113813212414094),(506,279804675603033005058632851490),(509,2312442301262406305528384630046738),(510,1080977172749303840),(513,75264524642109966758838415),(515,436896997912608790),(516,72845418403579824480551057),(517,247617025508246573941046968348),(519,1040449725315358862),(520,1504245711217672206),(521,69823509831548704830636170),(523,71334740857013389673750668),(524,12765664862997775097882),(525,1085497268072366281),(531,15053052125886106181711),(533,16443531378),(536,1824007879146037254),(548,1121528814205788361),(549,116562259992721),(553,117112015798416),(554,8855432564711244300430),(556,121510666289266),(557,517967839459205205),(563,12470404365078758055954),(564,5903665253400881897533),(565,12470512453668838203410),(566,1085494517682331793),(567,118211795902578),(569,36574323090422466678685730),(570,117112149532786),(573,981902380739747955),(574,11879686177),(575,507612241893141447603477659787),(576,66496713050082214595928203),(577,14631256179),(581,297140067983796383705364447264),(582,11812552870),(583,12482723873),(586,80273610948623),(589,136905641074802),(590,6863013045421294633075),(591,188022327492630),(592,188022327394326),(593,14315218391732326776864),(595,14430077081),(596,1810641),(605,16711778457),(606,4464548965583128289312),(607,517976086736068650),(611,8043708243432174264352),(613,465522895184270647144995823111639943692294),(614,9150666051479267770566),(615,1558296054712582170),(616,1558295504352788506),(617,1842004685469474822),(619,2140020494574620327942),(631,15052993577442286829597),(633,111829881547431942942285874),(639,14832844956),(640,1585329197751205905),(641,63778184716348),(642,3579060206902842753046),(643,229255422902332),(644,6510051384),(645,65892213071112278167306266),(647,199018785882147),(648,12322888959833724805134),(649,1824012831176761416),(650,43432856993809),(652,15975668589030485000214),(653,193520556802080),(654,1585320401323032608),(655,544997683828817952),(658,79172421369905),(659,224308023345251),(660,1837523630058872904),(661,1884387),(662,111834013960417611940257874),(663,1085484072322023622),(664,131953878761568),(669,116562125701262),(670,16711868620),(671,544997683828809760),(672,121510733349021),(676,1612345298024603689),(682,72846304045475188767637681),(690,1693419988130259017),(691,1040449725315334286),(692,1751930493898776586),(693,1121528813870309552),(694,13282160193960348811304),(695,1751932692922064902),(696,891425031574052344718489354278),(701,1121523314097250473),(702,644047735284301846),(703,299611716231585561064742584337),(704,508965588275159088),(705,9187514496480701751410),(711,13208332681419567013961),(717,1657386792259428429),(718,9187564043223227007144),(719,465525387689586840804952077866808587239439),(722,517946396499173398),(724,4464630041924447510619),(727,7932937721842857205875),(730,36574175457913735997775906),(731,6863017558368448749683),(732,69823509827029160740732951),(733,1040445326732214327),(735,8523382168583600005267),(736,16616546745664767841152858178443100166),(739,981902925864427635),(740,8043744249684909359126),(741,12416589856),(742,16644677784),(749,7785363769252576936051),(750,30226060341671993282936864),(751,96723216235197071279128608),(760,2434171436923296868801944423374882),(762,594267440659900176538755268723),(764,571992983282041853086264336499),(765,9187564043223428407410),(766,9187564036076602826866),(768,100063209275446),(770,113647919167146770964578360),(771,2213875032562933694490),(774,12415631392),(777,1794162),(778,119860928594035),(780,9187496482082192269426),(782,1441278886632972320),(784,846849518568709254457546358856),(788,432),(789,23575307942155871548686342),(790,8486466158039661658246),(791,15054128486197920129056),(792,53171148218447224378777976373453725702),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,389297983337219435691907692155416264982534),(796,30226724577590380878692386),(797,15089887040847405711394),(798,3449143),(799,4169450593402606714912),(800,3514655),(801,3547451),(802,413),(804,1441218403963764753),(805,1085468127255666827),(808,3959881760),(812,1040449725315268631),(813,3383583),(816,13893034119),(817,136351656443961),(818,14315123814493904920648),(819,14499591230488700059682),(821,14362820694),(822,11437499272096421175334),(823,3187015),(824,1040445325121503367),(825,10884029392041627942946),(826,30225285546889652440727562),(827,113652309244507547402813512),(829,3186987),(830,8523364149785433104498),(831,63140784256101981538360194239906152476),(832,3350827),(834,277328793864097631546246447120),(835,63228026216503),(836,3186995),(839,3350835),(840,8523328109441327415382),(841,486439341250707488),(843,3547447),(844,4462672391598191393412995985096819),(845,3383611),(846,3416379),(847,8486488680436113793171),(848,1040432681274695830),(849,12618554831199376433222),(850,284756435760206054655430770720),(851,1666451723256750181),(856,486447589735653418),(857,3547457),(858,102815814008966),(859,6510305360),(860,3285329),(862,3318109),(863,594281042256097556076757401712),(864,72543186917134474973069424),(865,1035908187906162790),(866,102266795655222),(867,98968060395688),(868,32989040082969),(869,62478746290117686690466504409036161078),(872,16643981345),(873,409871001766641678),(874,3514703),(876,8043600157041654235196),(877,1080944184179867760),(879,3187027),(880,69823509831548701609443443),(881,109412029908202684592807978),(883,3383639),(884,9187564032779745616045),(885,3449175),(886,3514711),(888,265743168031686678),(889,1612415116274950179),(890,1562812298723778615),(891,3514715),(894,1116972981198831736),(895,62871780058454819286024214),(896,80273610948714),(898,1657386792460754961),(900,132505379938511),(901,1288077325875019802),(903,16175046832),(905,14832722120),(906,3449191),(907,3481959),(908,118209714585657),(914,3416427),(915,3481963),(917,932341891634405515),(918,5839044663),(920,1040455773166624934),(921,2147696662),(922,13577312604388663763017),(923,968382784086392978),(924,3416435),(925,3449203),(926,842259452384034912),(927,810744701695393960),(928,3357699279667998572614),(930,4464634536726974890016),(931,3948067152569081397327),(933,72846525428928117323718822),(934,1657386792460812368),(935,2066283061724913549334),(937,66528171753532),(938,842273747646120104),(939,199017712181283),(940,9187564032779745624237),(941,63779392733266),(942,1116994974383554617),(943,98967590625448),(944,420),(945,424),(946,517970588104056911),(947,1121498023584948377),(951,175925820325917),(955,247617327665864945761863860247),(961,132505379938449),(965,8486344547104082747565),(968,896341132478276368660024877152),(969,8154253602084701175944),(971,2028456387322359838346022978994186),(973,6973711529761297465501),(977,9187564043226314039467),(979,50032745381907),(980,481935193209544730),(982,58829979639837),(983,574474001590606476478321647761),(986,6863017558367844589683),(987,104580127140965141401460814),(992,810742502202245148),(994,93702598165047054264844328),(997,1040449725315375251),(998,80273879416966),(1000,819735405792378934),(1002,837749804301860922),(1003,16107044897),(1004,481935743771099215),(1006,927821796849270862),(1008,12765628834200420999227),(1010,981864992377716826),(1012,936862535705018507),(1013,810744151738220686),(1015,132505983885488),(1017,981898527481847823),(1019,8855477611153751400601),(1020,810745251450986635),(1024,6863013053119621095596),(1027,927794305971216410),(1028,104576326629737570555781146),(1030,1540294300586926102),(1031,1121523315976560841),(1033,856720401243530424248489656346),(1034,12322934001327489499150),(1035,131953946189936),(1036,11879637135),(1037,1085481321395208337),(1039,47521929330456865675567448686057406481),(1045,98967590600871),(1049,544998784414605372),(1053,55617339620464475131740192),(1061,1532018),(1067,8707705472140105195665),(1071,1040432681274695731),(1080,7583784977),(1084,1585381974309830688),(1085,65894058065304360327970848),(1086,53331682918429),(1087,15435874337),(1089,824254950284402785),(1097,1085495067438080145),(1107,126451555524704),(1111,72846303995931744575815833),(1113,1117005966950203407),(1115,175934276067360),(1118,960749673774033640112840310822),(1121,517973337956999210),(1123,8486430078658799058986),(1125,69521277926230652866912298),(1126,62126433763345),(1127,64986551913254707258335368),(1128,122115380277620310331408456),(1133,14026547232),(1134,113648177709826068980858976),(1135,1396163716999209010),(1136,1288079525166710806),(1137,2332724718724998253256490438705158),(1140,3449209),(1142,127008760782983),(1143,102261024579611),(1144,1121528813870309583),(1145,193520556703776),(1146,23623114832),(1147,1693419988130340967),(1148,100061665476640),(1149,3088695),(1151,8121122872),(1152,53332421509152),(1153,53332488618016),(1154,6510215200),(1155,1693419988063158328),(1157,5839044630),(1158,517972787932479526),(1159,8121024568),(1160,66528239034471),(1161,56630687948822),(1165,1288082823433101326),(1166,9596829718),(1167,932347389729431687),(1168,3547423),(1169,428),(1170,30790016974870),(1172,6789226010846232313882),(1173,1288079525166710798),(1175,1179681),(1176,226505905537056),(1178,1396182408629731366),(1179,8486488679886492393677),(1181,1657439569421631536),(1183,1121528813870227632),(1184,1044962122311065775),(1185,62126366654481),(1187,3514721),(1189,3481935),(1190,707150362641645626),(1191,3383643),(1196,80273610948704),(1197,1040449725382910154),(1198,113808983597131),(1203,1040432131183337622),(1204,1080983769819512859),(1205,3416445),(1207,824241204979908742),(1208,3416411),(1211,837766299459616934),(1212,6510313504),(1215,1040432130981970062),(1216,8892375593004522102960),(1217,3221487645),(1218,10469851197),(1219,252227969559478286),(1221,1121528813870399654),(1223,121510666264714),(1225,119857237196827),(1226,517946396431958042),(1228,96218408640561),(1229,1035930179346415643),(1230,2147663886),(1231,111833681617250121631350834),(1233,16174882992),(1234,1080977723311128718),(1235,3481969),(1236,14631010397),(1239,13651113095330943262770),(1240,981898531508961418),(1242,15906472108),(1243,571983612963129055019895357466),(1248,136346555850807),(1250,11878727712),(1251,837765749099577482),(1252,11585073225236054728730),(1253,136351656902713),(1254,265738769112760346),(1255,8080642292017880490119),(1258,968374537145409671),(1259,1441218404903419936),(1260,10469769277),(1262,12987016787981905813536),(1263,3959832618),(1265,96218677321870),(1266,13355960682153647882282),(1272,1711429987989159996),(1273,1657386792460615728),(1275,118211594215559),(1276,56826413324833400894414988),(1279,131953543487632),(1281,94012271190042),(1283,13826056343),(1286,100617461899411),(1287,2028466291749516073564784185065478),(1288,8121114680),(1290,50583642456090),(1291,2914918868503589240846),(1292,53332421525578),(1293,6510305312),(1294,2066283061724913516558),(1296,7505387856700126030729720984199195),(1297,1630365194696540234),(1298,1121528813870252208),(1300,837768498281513018),(1303,7708172338655016640902271632629811),(1304,1040449725517127830),(1305,1558298803491651610),(1306,1035941726299537547),(1308,1085494515534741673),(1309,13577312604388730871887),(1311,1085494518957400233),(1312,1585320400450560032),(1313,1121528813870252205),(1314,416),(1318,6510018589),(1321,9150670557827942441133),(1322,8486466158589753508040),(1323,109413756493959),(1324,8523377664984039940300),(1325,13208413754460270772294),(1326,12282306727),(1328,175933739171872),(1330,8560329705974331457736),(1331,1040455772629491847),(1333,9187577558973266985127),(1337,1085497266327126161),(1338,7302553858654636807934968194465862),(1339,32989308665882),(1340,1121528814205984976),(1341,3357676757270472687630),(1342,32989308600346),(1344,74962256293718157952106630),(1345,1842027227269890082),(1347,75264524642039040540368928),(1350,66524144861216),(1351,270242368068960270),(1352,75264635128894884081246356),(1353,1121528813870358736),(1354,1044962122311327951),(1356,986402681496641678),(1360,792729753094414482),(1363,75264524642109967228846280),(1364,9187564043226314358990),(1365,190221619183645),(1367,1504253408134668358),(1368,1630361895557636173),(1370,1121528813870399686),(1371,9150666051479267508390),(1373,436899195593818144),(1375,175925820260384),(1377,1711431637659377756),(1378,1085494518957662409),(1380,3758489632),(1382,132506990280785),(1384,132506654998729),(1387,16175128777),(1391,1558298803491651643),(1396,1044962122311319758),(1399,175925820325920),(1400,15089945614031377539106),(1401,103375185313601849316196424),(1402,1121528813870080169),(1405,13208413748962376736809),(1406,1288077325875019790),(1407,842269899086766219),(1408,1612416773058781282),(1409,1121496924475826326),(1411,56826413423925238221193362),(1412,132506722107595),(1414,16644751565),(1415,544759813907237043329574289551),(1417,1117024661197946937),(1418,6509953053),(1419,539769060099315557196938428422),(1420,65894168840374084862853258),(1421,11878760480),(1423,175929981050912),(1424,1711543786435682336),(1427,819754099772031030),(1431,1085463729074946190),(1434,8486322025257252274310),(1435,896312544523829383),(1437,1085463728604979342),(1441,1040428282691272873),(1446,136903626850328),(1447,132506721845420),(1449,8523413693231168536710),(1450,101716571013289),(1451,127008760971335),(1452,12212194965348715659298),(1453,954879131560116373),(1454,377),(1455,12322906976431257542726),(1457,3506273),(1458,1040455770549117063),(1460,66528037625912),(1461,56826413423925238221193367),(1462,1035927977571672118),(1463,127558852501670),(1464,1040432681274704047),(1467,13208386729564038815782),(1471,16107020384),(1472,11878752288),(1474,16108036281),(1475,1121523315976298665),(1477,936862535503962257),(1478,50031738748942),(1482,136905372336297),(1483,8855364996965891448886),(1484,14362976408),(1486,1441254145540948016),(1488,188030649032774),(1491,8523413690482456576143),(1493,569518312424582741825109966982),(1496,1121523862846480534),(1497,124806852157619),(1503,12282290311),(1505,132506722107533),(1506,12550758539),(1507,8855419053355559501905),(1509,124806650757288),(1510,74962256293718160435437736),(1514,30225396254380090508771338),(1516,1116992770998689846),(1517,886401642377635721902182555727),(1519,6899906541816393212043),(1522,968375087236792467),(1523,1040432681274720431),(1524,8080516174183870578843),(1526,11437499272096421175318),(1527,1121521114201645228),(1528,98967590600810),(1530,119859250954267),(1532,981897975645864011),(1533,117659959230487),(1534,981898531509198990),(1535,98967590600800),(1536,963872585039691799),(1537,810742502202146832),(1540,1396163716999208998),(1541,13355951674954057736271),(1543,968367938397724810),(1544,539805937133561809179447034001),(1545,12987016787981838319633),(1546,1035930176594927674),(1547,1540340479806816278),(1548,4026925088),(1551,1012669108237898796818969673760),(1552,6863017558368784269427),(1553,1693419988130078793),(1556,981884784526180375),(1558,8597025012095827361942),(1562,13825064993),(1563,932345739992227975),(1564,868385),(1565,14630469665),(1567,1121530463808970936),(1569,62129588420650),(1570,66497856833785376934101137),(1572,3959816224),(1573,14362001441),(1574,113259563843727),(1576,792729753094307879),(1578,792729752825872427),(1581,8117526762517664342156),(1582,7490215859675513274510),(1583,66524480462880),(1584,4026990624),(1585,517972787932512298),(1586,72845455256526777952116878),(1587,103916131229862),(1589,1116992773615460380),(1590,1121528812326477993),(1591,1117012562409168989),(1592,6973711533059362496566),(1593,3288653839),(1594,1245217),(1595,1441182120080048145),(1596,119857237147681),(1597,1080983771161559082),(1598,113260167282749),(1601,1121528813870096557),(1604,842269349196734606),(1605,824254950418817166),(1607,828762946549137542),(1608,981863890114289680),(1610,1441218405171912736),(1611,50031738748950),(1612,1277985),(1613,25233924197),(1614,981902378725490711),(1617,436899196801646618),(1619,981886985562406939),(1620,123616354679162591376637986),(1621,517946946456313882),(1622,206716307046455),(1624,96723216136065094663987232),(1625,111230030769504917283151920),(1627,436893146467745806),(1628,1117005969499996217),(1630,66196326490279354777616518),(1631,1080962878159519856),(1632,11807033199947459985440),(1633,594245071879327059109264850984),(1634,132506721951920),(1635,119853881761885),(1636,1288108115019358233),(1637,100954160811876113608917006),(1638,842273747645841542),(1639,837765747488931879),(1640,981883686357368922),(1641,62128917176352),(1647,9150666051479267893455),(1649,1040455773166362759),(1650,129660504260980009196535822),(1651,981897974974750798),(1652,1540287703248683087),(1653,7637758287067730985106),(1654,11409670183),(1655,1040455771018895529),(1656,7600900817820719300686),(1657,12214255649),(1658,1504280895925338182),(1659,64986515114354248252702858),(1660,8043428996612623147089),(1661,13208765039629923311714),(1662,8855274878243026100282),(1663,34155733482323577669820430),(1665,11812552846),(1667,235851083202582),(1669,16174686381),(1670,11812520078),(1671,8486322025807343861928),(1672,891425033308082321392344514600),(1676,127005942538416),(1677,127005942538289),(1678,127005874397233),(1679,1441278886632980512),(1681,968375087236817043),(1682,12986944727088460570656),(1684,1288061931168702478),(1686,117657945956491),(1688,62129588371516),(1689,8523382168583599734931),(1690,508965587872350237),(1691,6510313552),(1695,1745010702),(1697,343),(1698,1950106471165780006),(1699,63228026216470),(1700,102265722617994),(1701,123313975794438577060413468),(1702,1292580925569687590),(1706,5050924178590775604089392517693582),(1707,277330306866190676790396420130),(1708,981868287690743863),(1709,1040455772025577647),(1711,517964540790104090),(1712,16174686377),(1713,1932107468168159302),(1714,12765664862997775466522),(1715,1116958686003912803),(1718,127005875323022),(1719,11409866894),(1720,13892706443),(1721,16174686353),(1723,127558852821175),(1725,1035927981263011974),(1728,157786428899360),(1729,369),(1733,47832447057946),(1738,13356523699727839789130),(1739,1859771),(1741,409860005442093078),(1742,113811937222791),(1743,113811735838855),(1744,963884131992952971),(1746,8892172917275381571719),(1747,13892722831),(1748,9150666051479267565703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14606f834b02b9 0x30d403a83c50da5 0x12a4031847f06ee 0x30ec27e87371872) (w 0x3845838617020e 0x514109816302ba 0x1a41a689f90382 0xa4013817b037a)) (q (w 0x14e4978c9918ea 0x2c1c08381f30f25 0x5ec014805102c6 0x9ac11d409f806e) (w 0x1f5c4198c38814b 0x12dc25386d1014a 0x2c01b804d02f6 0xccc4978c7500a6))) (q (q (w 0x24497809f1932 0x32640a280510016 0x14c0bd802918ea 0x1e4a026c029178a) (w 0x3401b88cf03f6 0x504069805102be 0x9c0bd804d0382 0x24bc64c8c750052)) (q (w 0x1ac253402780a6 0x31d464c892f004e 0x145c1128626804f 0xc042d885b3035e) (w 0xa62f6859b08e6 0x10e469b861b0b61 0xbbc17386030052 0x243c4b5872f0e86)))) (q (q (q (w 0x2c62014ca450c8a 0xe001808b072e 0xde12586cd079d 0x23ca026c0f9192d) (w 0x14e29484a10746 0x1a5c03a8ccf059d 0x15b2045c629133a 0x243204fc3010e3e)) (q (w 0x26a052c0190036 0xb3a023c0470092 0x9dc16740a781f2 0x1eec58a8886817b) (w 0x406685875881c3 0x1ea083c20f00f5 0x15ec03d411d9b4a 0x486489888c823f))) (q (q (w 0x2252091c33b0d91 0x75c03d4127901a 0x6c66d4807a82c3 0x21ca077c13d01dd) (w 0x76e44a88c506f2 0x283c14985270b1d 0x1bac1a2849e83c3 0x358a0f9c8e90c7a)) (q (w 0x5d20fdcb630d4a 0x2f9c03d420f808e 0x1041f384ca8427 0x25e437683a30036) (w 0x248c4858733133a 0x1f8c44485c9110e 0x1f6c17c422f9a8e 0x101c4bc890510d2))))) (q (q (q (q (w 0x1ccc4ce80410036 0x8de49186ed093e 0x12820e8c1d100f5 0x244c3768867046e) (w 0x101c44d423b9246 0x1ea11dc23b10d6 0x19bc332424b98da 0x1bb408983a30c42)) (q (w 0x44e4918979120a 0x97e21182511449 0xd92135c4dd12f1 0x10a40f3828b8dbe) (w 0x1bac4a58aaf09da 0x1d843b18979120a 0x320c2498c5a83cf 0x1ea034c06904d2))) (q (q (w 0x343c03d42ab965e 0x5d402480968563 0x10a467488e300fe 0x2484375894b155e) (w 0x1d8c4bc890501ee 0xdfc48986290ec2 0xb9e14286788573 0x23bc44341cd839a)) (q (w 0x1bac0f9812685df 0x182447d866c824f 0x15cc44942f98aba 0x2f607c80bc8603) (w 0x20f201dc03b0db5 0xae4410430d9436 0x3e441480f90f9e 0x986130878a868b)))) (q (q (q (w 0x21ac1a7ccd31175 0x8ee1a2823a86a7 0x1c6a1a2c4391209 0x21c441e438b870a) (w 0x1aa416c43978efa 0xb66522869d0c8a 0xe6641783791049 0x209a1d1cd5b00f5)) (q (w 0x1ce435386870226 0x1dca089c001148a 0x1c5a943b1822a 0xf7e3858812800f) (w 0x122a114c2290d41 0x227c44e83ef8676 0x223a1f9c7e7112e 0x157c01443f787de))) (q (q (w 0x231421687468053 0x21cc44a88c9117e 0x10de1828b70881b 0x8de07c82370e59) (w 0x207441783ef1061 0xcf2223c8290f9e 0x19cc3e244738be2 0x11fe6a68afc88f3)) (q (w 0x8a2249cc9b1169 0x133a08dc1d70236 0x22ca114c903080a 0x46a24bc0751676) (w 0x1ccc0ba80e500ea 0x207224fc9230c82 0x8a2254c8410eee 0x248c320817509c6)))))) (q (q (q (q (q (w 0x12d664a88268453 0x12a441f44cb9146 0x133e0ac82ee8953 0x127c11484cb0951) (w 0x25c43ab84cf0e66 0x248c4a38a450e4a 0x12a603d86290d66 0x101651984050d6d)) (q (w 0xcec1ab81e90599 0x10143f386630776 0x3e469f817900fe 0x18a434b813d19e6) (w 0x19045228971058e 0x9c62589230dda 0x91c19d8a0282f3 0x150c133817903ae))) (q (q (w 0x123c03d813d125e 0x346c41241e98952 0x1acc284832305c6 0x22543148c490676) (w 0x7a44438c3b107a 0x2a3c4cc86fc83d3 0x125c072810b0212 0x2722166c1d7136e)) (q (w 0x26da1abc8350676 0x313424e43bb81ca 0xb8c42f44a98236 0x197434e8d9b051a) (w 0x78c23c44cb91c2 0x138619d8172899f 0x2dc412385f905f9 0x91e13381d703a6)))) (q (q (q (w 0x4f419d83bb0995 0xeee03a865885fb 0x1ea265c49f00f5 0x325441042fd85fa) (w 0x284227cc83910e6 0x2e3227dc84d0eba 0x1ea1ddcc970776 0x32e463044fd8236)) (q (w 0x7a441c833b05fa 0x23c5fe897e8a1b 0x15414881aa811f 0xd74072825112ce) (w 0x145e0eb86b30a32 0x1c34293c159107d 0x247c00e82e30a2e 0x1516241850d00f6))) (q (q (w 0x247c6ad808f0359 0xe4c33e807b011f 0x151617e85448aaf 0x157438489810a5d) (w 0x182425884a704a2 0x1acc474879506ba 0x293438687070026 0x20fc3e9884102b2)) (q (w 0x4e426881d0eba 0x28c44b88adf07c5 0x29ec49584570cba 0x17341e983bd00ea) (w 0xe4c52c895b083e 0x28c40728d9a82b3 0x1c24253846f1396 0xe4c0098159088a))))) (q (q (q (q (w 0x4e2a2850d0906 0x237c65681ef0c69 0x1a5c474834706ba 0x12f409b85ef0d66) (w 0x5a43a2870d0e0e 0x19ac41f852709c6 0x1d7442687d31082 0x4de2a28483103a)) (q (w 0x366a0acca1b1145 0x56447c82ed01f2 0x4c09b85450cd6 0xe4c33e808e8027) (w 0x3cc2358af2811f 0xd9440f866f0dbe 0x146c21a843b09da 0x22243f1888711e6))) (q (q (w 0x1aa432d808f0cd6 0x145c1ac86ef0e1a 0x7448f877d05c6 0x20f419d854307ae) (w 0x7a403d88650906 0x71417c408f8026 0x194209bc731152a 0x2254047882505da)) (q (w 0x24ba009c013107a 0x7a40098c3508da 0x5661de8b8a811f 0x2341338c650811) (w 0x11340bd807b02d3 0x7a461a808f1932 0x5a2009c013125e 0x334c443408f889a)))) (q (q (q (w 0xbf40b4c8651122 0x24020f4c01307fa 0x20fc42482f9885a 0x15a431943d39072) (w 0x248c37b822887af 0x13844104229827a 0xf4c09e822910e6 0x17021f1c01303d2)) (q (w 0x2e34546807f04b2 0x5cc3a7833701ea 0x225c451889f04ee 0x219c41386630fce) (w 0x4c1e9813d07c6 0x5a6009816903d2 0x18a4359861d1079 0xf4e64a882482e7))) (q (q (w 0x30821f1c43f1261 0xb8c0eb8b7113fe 0x21243ba836100f6 0x1ec1f2810e8813) (w 0x1872235c013086b 0x2e32237c6290d66 0x212458980db00ea 0x11ac0b480131062)) (q (w 0x1d7428f883e81b7 0x44c1dd84a7909a 0x11ac0b484010a86 0x14fc41240db81b6) (w 0x36c44a8891110e 0xe8206dc46b0026 0x14b422d80e50f2e 0x9c625810f0a42))))))) (q (q (q (q (q (q (w 0x63444b87e700f6 0x33cc07c809c8227 0x134415083bf0226 0x1bb437b8739058e) (w 0x248c5228d5f1242 0x30ec177845f0c52 0x312c0098c35091e 0x44e06d8027031a)) (q (w 0x1ec087852104c9 0x5a636880271896 0x1bb40468c170841 0x134434a807b077a) (w 0x198c07c86f517da 0xbbc22f816919e6 0x4c2478c3b125e 0x36c013818d1896))) (q (q (w 0x1d420740db8226 0x1acc2ef4113971a 0x4c4b484cb0c52 0x1f1407a82e682d3) (w 0x9643d383fb124a 0x2a3419183c504aa 0x213440e875d108e 0x90434b86b31082)) (q (w 0x1c943ab86291242 0x70c60542a1948a 0xf143d382930e22 0xa845c68081009e) (w 0x248435982410eae 0x70e52287250c52 0x1acc41e83d31129 0x13e2150c1e90c52)))) (q (q (q (w 0x18a435982a10386 0x36c2a1816903d2 0x70e17e884882d3 0x27cc07284230dfd) (w 0xd443508bd50b2a 0x4ec17182f505ee 0x210448f849f0a2e 0x347c322872f108e)) (q (w 0x213403d86290d66 0x4c06d81690386 0x4320b9c17305fa 0x159c20784130012) (w 0x2122001c08d0006 0x147c41341e9894e 0x5cc00981e88543 0x39404886be858f))) (q (q (w 0xe4c00180ef134a 0x19aa077c07b113e 0x4c44f80ef030a 0x4f40b9816901b6) (w 0x3e434840db858e 0x2e3464b807501ca 0x44c4e540ef906a 0xc1b0877e8227)) (q (w 0xe4c089851f00f6 0xdb465483208007 0x328c26f843901e6 0x20bc4bc8905192e) (w 0xbd417b88290f9e 0x44e09e82ed0cc6 0x19ac089804d0541 0x5a406d80ef0006))))) (q (q (q (q (w 0x1b02001c2c702e6 0x2342b3404d8122 0x1ec0728c9d0efa 0x209417686f106c2) (w 0xc41e88951122 0xe009816902e6 0x37c2404013891e 0x271c4bf87f900b2)) (q (w 0x33940eb8075049a 0xf143f084dd00f6 0x31d44978c39100e 0x4f40138c4b186a) (w 0x6ea048c9230dee 0x1640308d2d18ce 0x271c4bf811b0ff2 0x24202cc1d7049a))) (q (q (w 0xc64c8013031a 0x123a009c0031876 0xc0098c3502f2 0x4e0018c3b0a86) (w 0x24bc03d808d00b1 0x16664c802702f6 0x271a048c0130006 0x1ec03a862b007e)) (q (w 0x9d460481c50032 0x34fc31489250d2e 0x123c17787e70cc6 0x33cc07c8189031a) (w 0x100404880271896 0x12a2001c0030026 0x13c428e401383ae 0x18ec3174091884a)))) (q (q (q (w 0x9cc17d80db85e6 0xd2427a875281bf 0x22dc5b840ef8f66 0x15a403c411384ce) (w 0x5a621789048237 0x1ea0b9c2930a51 0x96423c410f821e 0x17020bcc337066a)) (q (w 0x95412c807f0102 0x7ca0c2c5dd133a 0x91c03d41bb81f2 0x2134077883e83e7) (w 0x306468e8c6081df 0x10b448142478692 0x93641c883f1092 0x31ac098875306ad))) (q (q (w 0xd243148c610c86 0x3be12384dd01de 0x91e1f285751aed 0x228c13ac0f9080d) (w 0x146c25a42c7906a 0x1aa438184f9058e 0x91c33584fb0c8a 0x227a123c3e5158a)) (q (w 0x146c44e88a302d6 0x91c32287030ea2 0x137400180ef0a82 0x123c01c86d081df) (w 0x20fa01cc4dd01de 0x144c46840ef92f2 0x20fc420854301de 0x213432287430bc6)))))) (q (q (q (q (q (w 0x20fc5b189471482 0x176a077c5a71072 0x39400942478956 0x1acc490811302ee) (w 0x136c1de84110dae 0x4ac1bb8497048e 0x1ec1668d5b03ae 0x4e1f288730676)) (q (w 0x29ca089cc5d12fd 0x15c04983d904ce 0x91c26d874b0226 0x127c6ad88830256) (w 0x44a02bc3e50502 0x219c26d83bd19ea 0x15c0958377048e 0x1ec24f8d5b03ae))) (q (q (w 0xc01c83e50026 0x18ba009c9230daa 0x101c09c816f05a2 0x1ff443988a30996) (w 0x19043228703116a 0x295c1cd40399246 0x241c03d82e31ab6 0x19ac532855d0072)) (q (w 0xf9432287430026 0xebc568401381de 0xf940098ac50aea 0x81c0b486848027) (w 0x2bbc4ef81eb05ca 0x20d445182770bba 0x169c45a87fd109a 0x1914354804f09f2)))) (q (q (q (w 0x1f3c13f40398026 0x2bbc58f833f1052 0x1aa40b485e3192a 0x12d462486450ea2) (w 0x13e4027803909f6 0x4c32286a90b4e 0x232201cc4350027 0x18e202bc835016e)) (q (w 0x2904546832304b2 0x20fc424881d049a 0x1aa442087d31072 0x133a077c6450e06) (w 0xc8c3368337066a 0x20c458980ad151a 0x191435487f5115a 0x28ea056c7610c7a))) (q (q (w 0x2b2089c5350a6e 0x5e2123c54319a6 0x2084284835d04ee 0x91c43487db1972) (w 0x1d8431e86450d52 0xc8a123c543015a 0x198c546827702f2 0x91c3f38897104e)) (q (w 0x18f402b80ef015a 0xe432287610d52 0x5ca009c5430026 0x7ca01cc8a90fe2) (w 0x3e42d240ad804e 0x312c67980ef8cc6 0x43a0b9c027091e 0x24bc0c68173015a))))) (q (q (q (q (w 0x4e1f2801318ea 0x1bf2056c46f1099 0xb3c53380e51a66 0x1cc42bb81c50056) (w 0xae41a8025152a 0x170419b82070639 0x237c09c801905d2 0x19ac05e870b15fa)) (q (w 0x190431e86430056 0x248c3b0862904ee 0x213446280ad106a 0xf9400188b50ffa) (w 0xbdc1d3809e8057 0x178c50884ed0c06 0x20fc4bc890507ce 0x1d0c2d385431082))) (q (q (w 0x16fc0d3409f8c8a 0x2b61c480250e62 0xddc0958ba109b5 0x946ad849f0142) (w 0x137403d89230dda 0x19ac32287030a36 0xc1f28013015a 0x13dc1b586768143)) (q (w 0xc8435e871d0262 0xbdc1f581af0cce 0x2c7c3a9833f0c46 0x2a419d85e315de) (w 0x22743f3889712b2 0x150c1c4809f0142 0xc01283e50986 0x1d0c31486b30b4e)))) (q (q (q (w 0x4c01586450ea2 0x8942f38d56813f 0x2a3419188ff121e 0x20fc40e875d120a) (w 0x4da050c5430fa6 0x1b2a056c02305da 0x146c0dd85e31846 0x1d842d38543120a)) (q (w 0x19ac32287430e06 0x209a09bc3e5015a 0x2b4335813701de 0x18a4359809f0142) (w 0x4c1f285a70056 0x27e1f2810f0057 0x80c24283f5157d 0x19143a184930d52))) (q (q (w 0xbd43b98da7120a 0x1f3c41882a107c6 0x28632287610376 0x209c331827711bd) (w 0x27c0f480570142 0x337c33587610c7a 0x4c1f280030056 0x75c3da8c8e8057)) (q (w 0x1640b9405780f6 0x4e015818d0026 0xa015c08f00f5 0x1dba001c0130c26) (w 0x1aa409883390c0e 0x3d40bb40138c8a 0x7600e807a811f 0x221a04fc0e51339)))))))) (q (q (q (q (q (q (q (w 0x232c46340a1900e 0x3be62a807a815b 0x18ca087cc5100f5 0x4de09e856f1112) (w 0xfc1de87a70c55 0x1d420089b10842 0x5e60fc862282e7 0x2254637813d02fd)) (q (w 0x25ac517828c82ff 0x1aa4355869b129e 0x178c48841bb8676 0x75e4268849108a) (w 0x240c2cb857f0881 0x144c31784a3054a 0x1a3434786890d72 0xafc27d41e98d16))) (q (q (w 0x175405c81e904fa 0x1d0c39d8b1f0aca 0x1d842d386b3128e 0x178c491875b0c8a) (w 0x211460a81d70c52 0x21043e9884d108e 0xcfc06f85d48173 0x163206fc7fd116a)) (q (w 0xbea0ebc2070b32 0x22d406f80db0bd6 0x3b402940df8ffa 0x2f9417d863b0cd6) (w 0x1754312826f04e6 0xafc17187fd116a 0x15bc074807883d3 0xbec31986850642)))) (q (q (q (w 0x1bf405481e90bd6 0x1cec3fe88b5186e 0xafc0f582510ec2 0xafc06f8873004a) (w 0x31840f587610e76 0x1a1206fcc490676 0xb9409c86330236 0x1ec06f883506ae)) (q (w 0x190c39281eb03ae 0x190437689470ea2 0x2914624817f18c2 0x248c32285230c52) (w 0x22d43fe88bf118a 0xc05c833b0b4e 0xbd417b817881bf 0x25e4630875109e2))) (q (q (w 0x1fc419d86451892 0x220c52989768237 0x944311859300f6 0xcec3228c490ea2) (w 0x1f3c2b281a882f3 0xbdc19f882d1052 0x13c427682ed05ea 0x318408d87430ea2)) (q (w 0x178c19d864512f2 0x169c06f85e302f2 0x14a206fc0030172 0x307c2ca811b8e6a) (w 0x231446489f102f3 0x1cbc45a87fd117e 0x23020bfc6450ea2 0x159466141e986d2))))) (q (q (q (q (w 0x89c0f488331176 0x25e431184f109da 0x7ac0bf85e3163e 0x1d4419d8c4915de) (w 0x37c32286a90e86 0x6a205cc0030172 0xcfc0f58ab1090e 0x31843a98b1f0aca)) (q (w 0x1aa43a187510e4a 0x291419d8c490eb6 0x228c44d85e30c8a 0x227441f87e7112e) (w 0x2e600180b9114e 0x18c4142807702e9 0x1a1403c80e901ce 0x7ac17981af0c66))) (q (q (w 0x2c4139832080f3 0x3ba06fc73314ee 0x121c33f40e784a2 0x4f409883150ea6) (w 0x42e085812481d3 0x1fc12c82550b81 0xb8c494417f8bba 0x7a605c86128353)) (q (w 0x49431780110525 0x6a60d48c6083e7 0x31241288d9f0249 0xcec0d441f985de) (w 0x4ec0e480b48407 0x1d743858c0911be 0xc422883d103a 0x286c41f40b58172)))) (q (q (q (w 0x7cc17740b9907a 0x1f8c09a81390e06 0x4ee09e86451112 0x225409d81f90469) (w 0x2e419d81a9027a 0x4f4658413b8006 0x3f441241f3994e 0x2c402180170c56)) (q (w 0x29f40ba86070346 0x7cc14d873314ee 0xcec57789cb022e 0x248c32084990172) (w 0x4ec32286a9009e 0x213458f80b4809f 0x3f647c8824816b 0x19ac05a81f30e16))) (q (q (w 0x1aa4320863d009e 0x4ec32289230ec2 0x12401b404f83d2 0xde288841107c2) (w 0x2d629c85370c45 0x244a08bcd8102e9 0x9c625809702da 0x4ec2628ce88277)) (q (w 0x9c62589230dda 0x6344338c3b0142 0x7a61e2813a8347 0x24bc19d810514f9) (w 0x6da082c87f0346 0x68e47b8b690c36 0xcec0d18d311871 0x1cbc3a18105113e)))))) (q (q (q (q (q (w 0x20fc001887f0c8a 0x13c0c682ef0da2 0x3dc0f08510820b 0x7a448983c702da) (w 0x1c5449186d50de6 0x9c62584610ec2 0x60c0d185b4836f 0x60e32287430e5e)) (q (w 0x1d6c2ea856501d1 0x1d443a185e3114e 0x225c3b0873b0c8a 0x1b44309818d10fe) (w 0x110c2c4858e81d3 0xa4c36786dd079e 0x144404b83e10096 0x341c0b680f701e6))) (q (q (w 0x9c625837f0306 0x1c5449186d50312 0x225c3f3887f0ec2 0x5b619d8a7d031a) (w 0x188c03d881b16fd 0x24bc32287510bc6 0x30d419d8a7d040a 0x20fc36880e902da)) (q (w 0x13c00184c3031a 0x13e0828613020a 0x1d9467481b70275 0x248c37680271896) (w 0x4166b98a2481d3 0x141a09dc33b1079 0x59c35589a90692 0x184417182b3173a)))) (q (q (q (w 0x16720b3c3810132 0x290c0cd81670496 0x28941288bc31526 0x59e2b98a790b26) (w 0x5b61c083070c21 0xc2461f842b154d 0x59c25b816d0b3a 0x13c2b98a4315a2)) (q (w 0x20e401a884682cf 0x94455f8775107a 0xdd4386893f0d66 0x114c43d8ad711ea) (w 0x13c24181670846 0x59c082804e82cf 0xc2c3d7807a820b 0x126c25786110b96))) (q (q (w 0x59c082878308a2 0x41602785730906 0x65a0b3c3e51aed 0x25a443787f5115a) (w 0x5c0bf416d978e 0x227c4138185171a 0x1f9c44b8867110e 0x360c0894017907e)) (q (w 0x62621681c28307 0x339c19d81bb1a3d 0x6265e381891072 0x68e41f82fd110d) (w 0x4ea0dbc25906b9 0x19143548d1f1202 0xa3209dc1a30312 0x10b4321883904ee))))) (q (q (q (q (w 0x2e5c5e3816d0c52 0x20c419d8caa82db 0x20f20c4c9691092 0x32ac01141a39202) (w 0xb9409b41bb827a 0x318412c825501ea 0x209465585dd030a 0x60c19d81bb0fc6)) (q (w 0xcec0dd41378346 0x6240d1813710ca 0x41409d801702da 0x4de67e8838802f) (w 0x8a44378ce7010d 0x6da09dcbc7026e 0x204047416d85d2 0x4ee09d8900811f))) (q (q (w 0x1f8c02785ff07ed 0x4ec41e88911112 0x20fa09dc105002e 0x41400b813b07e6) (w 0x348a00bc04f0bfe 0x9a439f410585fe 0x60e03d813b98da 0x300a09dc2670275)) (q (w 0x17f409d8c6d0dd2 0x6de211842f0277 0x4ee3be87830275 0x2fd2084c10903a9) (w 0x38c65b812b02a2 0x4ec04a807d0336 0x13c2fe84b7036e 0x1164257810900f6)))) (q (q (q (w 0x13c00b848310ca 0xdfc0f340e39436 0x219424180e30cd6 0x5c50d888d1112) (w 0x42609b890481c7 0x4de50d8bc71209 0x80c41f40e381c6 0x482071c0e305de)) (q (w 0x12dc3ce4121993a 0x484335413b8246 0x20f443288250276 0x38c00b804f1436) (w 0x15a418d8aee802f 0x325c5c686a900fe 0xbbc41386450c52 0x1f9c44b8867110e))) (q (q (w 0x5e0718017107e 0x13c071c57302cd 0x136a09dc6130243 0x4ec084415189ba) (w 0xb8c08c413b802e 0x4ea0dbcaef04a2 0x4ee32286a90c3a 0x2d3c0ddc55d0315)) (q (w 0xe1c02a8211038a 0x16bc13387d5108e 0x1a7c0b4877500f6 0xae43354055908a) (w 0x21043e9884500aa 0x45e4cd811680ab 0xe1c13380710589 0x2d6a0e1c7850d86))))))) (q (q (q (q (q (q (w 0x136c0b1815f056e 0x51e1ea814700ca 0x45e08b84f50f85 0xdd404a819b028d) (w 0x51e36184af0386 0x51c0e1807d022d 0xe203ec04f095e 0x15742a5818b003e)) (q (w 0x10a4033800b1762 0xf5448289790846 0x12744b781c5039e 0x5d40728139026a) (w 0x248c32085af133a 0x66200fc7610e2a 0x36a01cc78304ce 0x312457781d703d6))) (q (q (w 0x1e043b687690a46 0x192c01e80390f0e 0x1c9400f8075092a 0x1aa43818a4502d2) (w 0x12dc135807d0c8a 0xdd434f80550b5e 0x5c09d84b3095e 0x18ba00fc07b009e)) (q (w 0x71434c4039914a 0x25c01b890d077a 0x25e426e803906fe 0x3cc07b812b09a6) (w 0x130c4ce817501ca 0x1b5432086450e06 0x1d8438a86f31246 0x101c0b781a8806f)))) (q (q (q (w 0x7c33580370676 0x7e09d801700aa 0x330a01bc3030b6d 0x174c1bd81ef0546) (w 0x312457784ed03ae 0x2304291890d0316 0x1d8439d86450d52 0x115c0e2897919a6)) (q (w 0x2674072839d093a 0xe62d7869f030e 0x7ac12e856f0d05 0x312457781d70352) (w 0x1fd446085230676 0x5a466986450d52 0x291439280390102 0x4ec00f810906a6))) (q (q (w 0xae201cc07b002e 0x1bcc1a78cd3115a 0xe433587610e2a 0x1e200fc13b003e) (w 0x3124577852303ae 0x21a425b886d0f32 0x20e432286a90fb6 0x21ac2d389230c82)) (q (w 0xe60278a450e4a 0x3943908d1105bd 0x248c320899d05a2 0x22f201ec7610e2a) (w 0xf40528c730ade 0x6a417185490272 0xcec6248aef0a46 0x191435487db10da))))) (q (q (q (q (w 0x19ac2d387610e2a 0x21ac02785ff0072 0x183416e40399072 0x115c2ec826f062a) (w 0x26740ba80e5073a 0x1d8439d89230c82 0x6a409a862a80ab 0x154052833b10e2)) (q (w 0x1f7401f886d0a46 0x1f6c41c886b0b5e 0x5c03d869f10de 0x10e41d640678072) (w 0x14a4018837d0ac2 0x3124438808704b2 0x3b42b784d30c8e 0x21ac4ce817501ee))) (q (q (w 0x1d843ed883910d2 0xc643789230c82 0x18ac02980a50419 0x95409c813502de) (w 0x312443880870352 0x1f6c43480310676 0x20e443586450e06 0x18a432189230dda)) (q (w 0x19c335803910de 0x5a00fc13b003e 0x7e00f80318c26 0x1d342d98af1084d) (w 0x188c2ae85e90bd6 0x22741f28b7f1282 0x25ac43388970fce 0x347c35789a70d56)))) (q (q (q (w 0x48444f883f0676 0x312201cc07b003e 0x1e45a64053836e 0x169c44b87e7107e) (w 0x2bbc44e88a703ae 0x20fc32286a91892 0x3552033c9230c82 0x94417182050bc2)) (q (w 0x312457784bf0c46 0x15403a8b7f0676 0x1ec2d7889d114e 0x1d443548067113e) (w 0x2914392883f0c8a 0x13c00f80391136 0x2434639803c80ab 0x6a444e88a70272))) (q (q (w 0x169c44d87e70bfe 0x312457782e303d6 0x20fc32286a90676 0x226c433866b06fe) (w 0x116c2b0840a807b 0x36544f885470782 0x6a4098889d114e 0xdfc01e889f0676)) (q (w 0x1c5439280550cd6 0x19143a88761148a 0x5c26180391136 0x219c44b883f009e) (w 0x7e00b8613003e 0x5a43ba8d730ad5 0xf9455440399072 0x14a01cc04f0072)))))) (q (q (q (q (q (w 0x13c01ec6450d52 0x8ec42240398072 0x19d410f8c1880a7 0x62c1e481c717aa) (w 0x157414c88c30b16 0x9a42e28a290b26 0x21041338c6d058a 0x211c60a807b0f06)) (q (w 0x20e440e81690eea 0x1a1202ac4af108a 0x75c0f5806785ca 0x1e1c6248aef0a46) (w 0x1aa43c287810eda 0x22a416c40798c8a 0x7ac10f806680fb 0x312457789df016a))) (q (q (w 0x164c03e83410676 0x9dc03c8267058a 0x1d4435485a70046 0x1540b4807b0c8a) (w 0x12dc3cc4067895e 0x19c4108079819a 0x8ec416405580aa 0x714073406784ea)) (q (w 0x2f462489df00ea 0x19c410827715fa 0x1c9402a866b00a6 0x1d8452286410c7a) (w 0x7c02780391246 0x177406888ac8073 0x134c0ba40538c8a 0x248c320808f02fe)))) (q (q (q (w 0x19e00f802280ab 0x52066c03907f9 0xba4172821f026a 0x2bbc4ef8cab063e) (w 0x1fd445680530676 0x18a432186450d52 0x9dc4918641011e 0x69462187f0802b)) (q (w 0x334c00a40538342 0xe40338015819a 0x33403c8838819b 0x63a033c04f00ce) (w 0x7c033866b046e 0x5401140678072 0x1e660f811a802b 0x21c624816d02f1))) (q (q (w 0x1f6c43782d9019b 0x5443588691072 0x191439786a90046 0x36e133830a802b) (w 0x732073c0670061 0x1e7a079c1e5033e 0x3de25b8c291436 0xb3a084c2930c5d)) (q (w 0x9dc5f6813501e6 0x106020801901e7 0x16ec4ce832b1209 0x150c25781dc822f) (w 0x4ee3098ca68243 0x124438488af0981 0x5420a3c9a31462 0xef42ec89f108ae))))) (q (q (q (q (w 0x12fc5118319062e 0x546095882d16da 0x57e2108b371669 0x27c423384f10515) (w 0x75c18b848904f6 0x148c25f899f0bb2 0x1cec31e875104ee 0x4e452287250ec2)) (q (w 0x4f444487e3026a 0x191439785950e6a 0x58e50d888c826b 0x3dc57d824912f1) (w 0x15a429c82a70c66 0x148c11082090baa 0x1c546558277132a 0x1ccc07587610e76))) (q (q (w 0x1134046819281d7 0xc9c1d284ee811b 0xa4c09f821716ee 0x271c13c81c50c56) (w 0x210426180250116 0x1c5432287030fa6 0x1d460a80470ec2 0x2114423899d014a)) (q (w 0x184c18640478802 0x5d4024881481ef 0x304c424404980fe 0x26ba03fc83d0eea) (w 0x4fe43588730bc6 0x5620bcc9011049 0x2a020acc07b0846 0x76403d417f835a)))) (q (q (q (w 0x62e121807a830f 0x1ea0c7c23f00f5 0x84403d4193847a 0x6964f1807a8333) (w 0x1ea0d6cb4300f5 0x2d5403d41b79542 0x71e4ea807a8387 0x1ea0e6c3b300f5)) (q (w 0x322c03d41cf97d2 0x766644807a83ab 0x1ea0eecbcd00f5 0x2e1c03d41e18c96) (w 0x79e671807a83cb 0x1ea0f4ccf700f5 0x1e6c03d41ef8fd6 0x7e64b3807a83e7))) (q (q (w 0x1ea101ca3900f5 0x200403d42098ce2 0x846141807a841b 0x1ea10bc9cf00f5) (w 0x33ac03d422795fe 0x8d61dc807a8453 0x1ea0adc15b00f5 0x52403d423796ca)) (q (w 0x30e061807a8293 0x1ea017c02f00f5 0x16e403d423b9106 0x8fe533807a847b) (w 0x1ea121c26100f5 0x1e8c03d42478e56 0x93642b807a8493 0x1ea12cc51900f5))))))))) (q (q (q (q (q (q (q (q (w 0x77c03d425d8bea 0x8ae115807a83bf 0x1ea130c30100f5 0x22403d408b8116) (w 0x99e21b807a8113 0x1ea023c04700f5 0x13403d408d811a 0xde01b807a809b)) (q (w 0x1ea0afc15f00f5 0x9c625407b81b6 0x1e5e5800681b7 0x9a629c85330ba9) (w 0x20fa046cd730119 0x67c23c40398072 0x19b419b833503c6 0x18a434b8c611592))) (q (q (w 0x9dc3b0873b04d2 0x19e033883e83c7 0x138c5434275891e 0x3e4023870a84ff) (w 0x18a44908849107e 0x85c29e40478002 0x1dd46d38d7a842f 0x20fc25f8705040a)) (q (w 0xafc42288471092 0xa0610b86450e5e 0x1b6c0ce80cd0e01 0x1cbc35489590d86) (w 0x1e43cf40cd8c8a 0x48c62481ed0f42 0x1aa403e816d0b2a 0x9dc13486450e5e)))) (q (q (q (w 0x12dc02987610e76 0x9dc13480cd0156 0x1d8439d82170502 0x11c03cc025009e) (w 0x81c4f24047857e 0x18b42e080f3077a 0x2f403a81390032 0x248407c8afd0e16)) (q (w 0x291439286290d2e 0x9dc13482bf0002 0x75a00cc7610e76 0x4e407985c10a46) (w 0x248407c8afd0e16 0x291439286290d2e 0x1d8439d827704d2 0x1aa4029816d0157))) (q (q (w 0x2aa066c07d0c8a 0x1fd462489df0626 0x1914354807d019a 0x2ae13b86290d2e) (w 0x9dc05580fb0115 0x9403c8001008e 0x121c6a54047857e 0x7b402a85d90782)) (q (w 0x227c43388a71b2a 0x5400987e716fe 0x130c5228725057e 0x1d8439d827704d2) (w 0x11c13a807d04ea 0x68c0ac8a228027 0x211c424883f00fe 0x1c943228703182a))))) (q (q (q (q (w 0x3aa00ac013148a 0x58c02982bf026a 0x1561468886808f 0x400c80110199) (w 0x14c0b68055008e 0x1aa415f807d0312 0x4c31486430c8a 0x4c00b801504ee)) (q (w 0x9ec09c809c8027 0x1a5c07c80bd033e 0x5613b80db0c52 0x1754522872503ae) (w 0x1cec29185d908c6 0x123c06d82770ec2 0x4e0098c3910fe 0x1e1200bc34317a9))) (q (q (w 0x1b8c3ed40199286 0x1c2a023c1a10fc6 0x2f407c8afd0082 0x48466487948083) (w 0x4c1f280670fee 0x15641f86291242 0x1e946d385010ed1 0xe443fb81210e32)) (q (w 0x407c811680cf 0x20fc13a880f00aa 0x4c02783e5057e 0x95418f83d680ab) (w 0x219c19e833b030a 0x190c07387e7113e 0x1cec13b82690c52 0xba417282ed0ec2)))) (q (q (q (w 0x19c020800080f3 0x1c0c1f282bf00f2 0x18a434b89210c8a 0x150c0f182eb00fa) (w 0xe00980550006 0x30e43eb8833016d 0x4e001848f0676 0x17ac19e835511bd)) (q (w 0x18a434b80db02ae 0xcec3b0873b04d2 0x1f5c13b89df0342 0x123c61c80130bfe) (w 0xd1431c40038006 0x13c2ff848b12f2 0xc42087d3107e 0x1914354816d108e))) (q (q (w 0xfb429e40139092 0x123c00940418726 0x15630989688027 0x14c2f885ad1209) (w 0x1d4405a8c490bfe 0x181a033c33b0c8a 0xcec630800300aa 0x318417280670026)) (q (w 0x4c001804f0676 0x17fc009800307e6 0x9c446f4055809e 0x227c5bf847305ca) (w 0x1a5c0c687e7112e 0x15406d8c390c52 0x4c001804f0bfe 0x4e1c783748007)))))) (q (q (q (q (q (w 0x2b2202ac6a914c1 0x83a033c90504be 0x1de314892100ee 0xa142b482791249) (w 0x18cc39085710392 0xd0c1a38a83035e 0x1c5432286a906b2 0x94c4c140798ec2)) (q (w 0x118c052863704f6 0x427980f915fa 0xafc2ea85d9096e 0x1cec31486971242) (w 0xe2a03ec0770ec2 0xb040bb8571014a 0x1e5403e82790586 0x31dc03b807905d6))) (q (q (w 0xafc01c808d0eea 0x248432286a90b4e 0x17fc3b087150c52 0x21043e98003009e) (w 0xe64228c15108e 0x164c30f88790b85 0x2e5415882051186 0x1aa41ac8ac904a2)) (q (w 0xac203fc6450e06 0x277c1288205172a 0xe413b82bf1892 0x123c01cc003009e) (w 0x176423180148117 0x21fc29181d70baa 0x1cec01c8c3901b6 0x9dc52287250ec2)))) (q (q (q (w 0x20fc07b80158116 0xfc425b8a548073 0x12ec1b784450b86 0x22c3098d588117) (w 0x94400a80030062 0xcec303813d1892 0xe432286a915de 0x24dc0e54031809e)) (q (w 0x1ac4da40398e12 0x170c03a82390146 0x1d1c1e28423012e 0x35cc61a86131876) (w 0x3264497887f0056 0xafc61c80db02f6 0x5601880150006 0xa015c07b125d))) (q (q (w 0xc6027801500ce 0x30643ba843b0c71 0x9446b9890512f2 0xc417182e90232) (w 0xc3e98841107e 0xc01e8015009e 0x24ba01ec04f002a 0xf40138aa904c2)) (q (w 0xc027801507ca 0x342c6b08a28807b 0x126c1c084b70322 0xbac61f879515ae) (w 0x13c41f803105c6 0xc601e8003002a 0x2e0449f40678ca2 0x30fc56b849b06ea))))) (q (q (q (q (w 0x13c018806705c6 0xac01e80150006 0xc00a82bf007a 0x138c0434003809e) (w 0x20744188827104a 0xe5c44840158006 0xae03a8da7171a 0xcec0a8854901bd)) (q (w 0x20a43e780150d8a 0x1d445b6882f1062 0xc40e882d0c8a 0x1c943b0873b0e2a) (w 0x28846b24015948a 0x1d8439d89230dee 0xc622f8a450e4a 0x340c20e82511275))) (q (q (w 0x8141de87751b4e 0x165425f8a230e0a 0x2124422883f182a 0x1c94322872f108e) (w 0x236c298403d948a 0x14f41e88073083a 0x331c0434067809e 0x19c241406b9182)) (q (w 0x11dc1358b0e80cf 0x394095896f0056 0x35c44ce81750a62 0x198403380751b4e) (w 0x5401e86291242 0x86c0de829680cf 0x2bbc12882e31a06 0x9432286a91892)))) (q (q (q (w 0x13c00a803d0906 0x1ee2928c4880e7 0xcec04380b50235 0xb4400c807b0b2a) (w 0x19143a8872f00a6 0x18a449081750272 0x6401d88908033 0x369c6b88b8d0a62)) (q (w 0x19c335807300ea 0x5600a803d0cc2 0x13c00cc5ff088d 0x1dd201dc003002a) (w 0xf61288155022a 0x20f2029c2470419 0x211c424883f007a 0x223c382877c807b))) (q (q (w 0x1abc4d38abb00cf 0x161c3494073957e 0x25a4271829d139a 0x1ce03988c11122) (w 0xdb41af812f0f3d 0xb8c18283e709ce 0x20ec31f8693087a 0x2dfc177877f0676)) (q (w 0x227c3f38897110e 0x9440aa803d00e6 0xad43e6803f00a6 0x14ac33086130c32) (w 0xf601d804f002a 0x1d441f7833b0169 0x2914392850f0c8a 0xfc50d8890807f))))))) (q (q (q (q (q (q (w 0xef405c83f300d6 0x17fc309803d0c5a 0x13c00a803b0cc2 0x256467f800e8077) (w 0x369c03a804d0fca 0xac05c400f9ae2 0x5600a803b0c26 0x112a015c0030045)) (q (w 0xc3c696825d0972 0x35b46a48d0d0332 0x5841f2873109fa 0x15c17186508077) (w 0xec6d38d710812 0x13c00a802b0cc2 0xc02780190077 0x1b1c1f481e48033))) (q (q (w 0x34b41828213050e 0x13f46b68d490332 0x640b086130aae 0xf6027803b002a) (w 0xb8c07282590c51 0x3c148821303f2 0x184c33080b9007a 0x5400c81610076)) (q (w 0x283423e882a801f 0x81465e8d031ade 0xef40188c631876 0x369c18285230c5a) (w 0x9c4978c7510fe 0x26c200ac0db0cc2 0x11f41238d0300ba 0x54309861903de)))) (q (q (q (w 0x14ac4978da703aa 0x123c0138c39009e 0xc0078cf30cc2 0xc02c8cf28033) (w 0x3e00780190063 0x2d6200ccbab1361 0xc742cb83cd04e6 0xee0eb88c30b22)) (q (w 0x2e5401d82050561 0xa6c0f58251027a 0x190c3928abf0676 0x291403b86a90d8a) (w 0x20745b686450c52 0x20b441788290f9e 0xa6a01dc04f0006 0x2343b9803b0276))) (q (q (w 0x20bc40e800f0802 0x9fc300403b8006 0xac01d881d001e 0xc4138003009e) (w 0xf6482883e8077 0x24143de81310351 0x66c01e80c70692 0x107c211844d0976)) (q (w 0x18b41cf84d509b2 0x1f341db81cb0a7a 0x3c0278483004a 0x2a6201ec03b1b3a) (w 0x3c241803d088a 0x69c04f849c807b 0xec24180251b3a 0x1504063403f80ea))))) (q (q (q (q (w 0x2672026c3710286 0x34a43c740579802 0x248c4ce864101da 0x66c335804d00ae) (w 0x940e584bb0a7a 0x404082800c804b 0x941b984450072 0xf403a8da7007e)) (q (w 0x3c0278483006e 0x342c02940258076 0x2e00781e10016 0xe600c82b50f99) (w 0x3201ec4750195 0xf438481010496 0xf630985fd0522 0xf43ea8b8d0fc9))) (q (q (w 0x17f4005803900ea 0x9402786610c26 0x262a012c03b001e 0x584007804f07ca) (w 0x290a01cc03b004a 0x2fbc14f824f082a 0x13c2b9822b1316 0x940b08039003a)) (q (w 0x30e200ec00f0076 0x13c01b848f002a 0x38c001801d19e6 0x74679800f009e) (w 0xf40e040158006 0x184c2fe800b0062 0x33cc00a804f0cc2 0x2e001800f003a)))) (q (q (q (w 0x112c20f80630025 0x4e584841c801f 0x164c1de844914a9 0x209a00ac8c318c6) (w 0x76005800301ce 0x7600e800b003d 0x71416f80e51225 0x31d41828c39121a)) (q (w 0x36c43f8c3506fe 0x74679804f0016 0x2efc16f401f8006 0x55407740258206) (w 0xb6c137828713be 0x55c2f08a6b010a 0x9424781c10676 0x33cc61c8c75060a))) (q (q (w 0xb72018c01d0006 0x7c01880ff0522 0x746798c75060a 0x72018c04f0006) (w 0x2ecc0034037925e 0x945a9847d04c6 0x2c0b082670426 0xdc3eb8031004e)) (q (w 0x746798c75060a 0x222003c04f0006 0xaa005c1250476 0x7c027857302ce) (w 0x160c0c1401f800e 0x1672012cd730c26 0x942fd806903a6 0x31d425d84b9089e)))))) (q (q (q (q (q (w 0x33cc497801f1932 0xc027801d02f6 0x5a43c34003800e 0xc44001400790da) (w 0x7e25f88be803b 0x231410a89c1120d 0x963228743105e 0x230a00fc01f1191)) (q (w 0xa015c89b16fe 0x187c0df40318c2e 0x14943c38c19064e 0xde322872f0e06) (w 0xa015c02b1139 0xd2c00140398512 0xf619680028077 0xa01fc14d0005))) (q (q (w 0x514001404d8296 0x14e1978002809f 0xa02bc1410005 0x7413e40598662) (w 0x18e00e820a80bb 0xa034c84b0005 0x41c001406b8652 0x1ee5e2800280e7)) (q (w 0xa042c3250005 0x744a64087869a 0x17e02f80028113 0xa045c01d09ad) (w 0x2dac00140978e6e 0x27e5b78002813b 0x19d2051c7550005 0x365c00140ab803a)))) (q (q (q (w 0x2de5ef8002816b 0x2c5a05cc1cf0005 0x76400140bd803a 0x32e39e8002818f) (w 0xa066ccf10005 0x7cc00140df95ea 0x39e638800281c7 0xa075c8170005)) (q (w 0x84400140ef851e 0x3de113800281e7 0xa07dcc2d0005 0x47400140ff946a) (w 0x41e0a480028207 0xa061c0c30005 0x1ad4001402f805e 0x45e1218002822b))) (q (q (w 0xa08cc24d0005 0x74111411b999a 0x1460288002823b 0x167a001cb070005) (w 0x7400b4121803a 0x7600e807c802f 0x1dca03ec1a503dd 0x3062091c831119a)) (q (w 0x1762097c21f0442 0x3c405880b316da 0x2ce097808a8163 0x2bf41678075021d) (w 0x3c634b892101f2 0x43e1818a5d01dd 0x22fa097c66318c1 0xbb41b141319ace))))) (q (q (q (q (w 0x1f45938075026b 0x27da09ccd6104a2 0x142e38d0d0c2a 0x20cc19188308277) (w 0x86449a882c827b 0x50e648816a8283 0x71410c85a91119 0xf8c0a18da71a1a)) (q (w 0x12fc41641458ea2 0x95c0a28251151a 0x1c5c3228025003e 0x81401580310ec6) (w 0x26c46d3892e803f 0x7c06d86a306ee 0x1ec01889230dda 0x2b42ca8256803f))) (q (q (w 0x81400f80ad804a 0x33b40a0401f8062 0x1640a1826f1b4e 0x4f412b833307c6) (w 0x1d4431486970d66 0x41c3b187170c8a 0x178c47b4141804a 0x1d0c0a087d710fe)) (q (w 0x23720a0c645020e 0x19143a181410bc6 0x34409f4141820e 0x95c199805904de) (w 0x18a43598645027a 0x9408387610e76 0x943c88141031a 0x1d8c393801f0282)))) (q (q (q (w 0x44c434401f8062 0x44e5cb817881a3 0x1a209ec20518f5 0x33ec4d8401f803e) (w 0x5d40b180750a46 0x1d8c38b86291242 0x14c00f413f81fe 0x9409f82568283)) (q (w 0xbc00f812b0062 0x30ea012c0690282 0x1a467980db0d0e 0x2082012c031004a) (w 0x4fe41688250dc6 0x22c10f822106b5 0x5d407a80430162 0x1cec08980ad0e66))) (q (q (w 0x18a43b086b31242 0x9400f812b0062 0x1014435404380d2 0x16541a08029111a) (w 0x248c37b80f91a7e 0xa606d87630e4e 0x22ec44880e910dd 0x30e420684930052)) (q (w 0x36c09586450e86 0xc4012804319e6 0x178c034401f803e 0x228c322874311ba) (w 0x3e4091401f803e 0x21f405e4025933a 0x1df405780f5087e 0x1d46d38175133a)))))))) (q (q (q (q (q (q (w 0x81402583bd02be 0x223c29184bf1446 0x24844128891111a 0x286c3b187270c52) (w 0x472014c0690062 0x19ec03140438f4e 0x13b439a821f06ca 0x12425f85950b02)) (q (w 0x2234447809113ba 0x248443288891122 0x191439787030c52 0x82025c9230daa) (w 0xa9c2f480ab0ac6 0xa409b40218442 0x5d2014c18d0062 0x5c03a89f10992))) (q (q (w 0x8141de83cb02be 0x225c44f802b1b2a 0x24844438069113a 0x1d8c39386450ea2) (w 0x18a4359889f02da 0x24601488270062 0x229c63d80170915 0x90404787a7023a)) (q (w 0x5b4048886717f2 0x1d8c35989210e4e 0x7c2ff889d0c52 0x1f9c44b889f104e) (w 0x7e0188029110e 0xddc1d0845f00d1 0x36c07f8da71362 0x24448988668123)))) (q (q (q (w 0x7c06d80f9125e 0xa4413889b110e 0x14a4481401f8062 0x19242bf8a830aca) (w 0x1df454683230bc6 0x22543f18889111a 0x19143a186290d66 0x2d3c2ae89068053)) (q (w 0xbb454682510123 0x2ae08b86450e86 0x814480895d0135 0x30c0178131118a) (w 0x7c04680290156 0x286c41240298062 0x1a40188029015b 0x24343f9899c8053))) (q (q (w 0x356400e82c10586 0x223c3be852300fe 0x3fc04687e3111a 0x7c01480311436) (w 0xa60348031015a 0x2a34128809100d1 0x209c08b88a30cc6 0x10c2048c6450e86)) (q (w 0x1ccc4ce871f0036 0xb0416185710a9a 0x1e4175879f003a 0x17fc03488a700ee) (w 0x1acc38b8c770122 0x22743bf86290ec6 0x226c44b87e7110e 0x169c0188029104e))))) (q (q (q (q (w 0x234497801f011a 0x2bec541401b803e 0x223c19185230c5e 0x22543f18889111a) (w 0x18a4359882510ca 0x1d8c38b86450e06 0x904232811c803b 0x231409887d9011e)) (q (w 0x24840558c6f10e6 0x743b187270c52 0x88434080628053 0x4fc120862f0a06) (w 0x20a4417882117b2 0x18a4490801d0052 0x1d8c39386450e06 0x1a400d8031003e))) (q (q (w 0x22c3718068803b 0x2a340478241044a 0x1d8c3d389210e4e 0x228c0978bf90c52) (w 0x226c4438867113a 0x6c018801d104e 0x29d40968720803b 0xdfc29185050242)) (q (w 0x223c64e8afd011e 0x209443287e3111a 0x1a9c3b187170dda 0x41ef87610e76) (w 0x248c37b86291242 0x1fc25b8d588053 0x2094446888f0052 0x286c03485ff0b4e)))) (q (q (q (w 0x23c5fc80428053 0x219c44e88a70482 0x1c9c0148827110e 0x1a431487631242) (w 0x6c00f8031003a 0x1bb416b8068803b 0x30ec61a892301f2 0x7406d8cf310fe)) (q (w 0x16a00dc0310036 0x19840b8401d86ee 0x13a42cb82a4803f 0x119402e868b05e2) (w 0x1d6c2ea856508ba 0x1acc15f85e3163e 0x1cec32287430c52 0x221c44b889b0ec2))) (q (q (w 0x36a014c8a7113a 0x228c453802904ca 0x6c018801f110e 0x3ac6698864803f) (w 0x42c30a84ac8053 0x1760fd886280b7 0x1b8c02487a70165 0xddc02d805d078a)) (q (w 0x2484291804714b6 0x1c5c49186d50c52 0x3ac06887630e4e 0x4400286450e5e) (w 0x10a002c3530106 0x21cc09883c50092 0x1b543148921000a 0x3ac3b187271246)))))) (w 0x1601480830022 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,6936795525814429106322),(2,41210936217155580590246470281862062112),(3,927820695189856288),(5,8892366572057344811105),(6,98967590600851),(7,8523350638984000815243),(9,1085495067505451150),(10,41377109999037089874105318168368832554),(11,450393500727705610),(12,69521278372141444151459974),(13,1884342),(14,896308142786044007),(15,136354878578803),(16,267898092629374837183850003720091809959822681834872842),(17,12214755382),(18,72542264440286759883112462),(19,1761313),(21,1080990362124419114),(23,136353334771832),(24,219),(25,7453250304037310570635),(26,481938492550144017),(27,648580475862655008),(28,12148170899),(29,12685058205),(30,1466523),(31,14698111115),(32,1121523315238363278),(34,119861130453107),(37,594280740135318594018156953632),(38,14698111123),(39,10537361547),(40,6678442016945235763340),(41,1400987),(42,226511274049568),(43,10537361555),(44,103366039781530),(46,4340945721237950147032497766285344),(47,13892976779),(51,13577785502141418053722),(52,114),(53,1548459),(56,1941675),(57,1417387),(59,481939038346027019),(61,1400971),(62,98967590617230),(66,1548467),(67,12684992669),(68,86322065752154),(70,132505044172945),(71,1288072927828508679),(75,118210788769938),(76,136904768463029),(77,58830449360938),(78,6936795525814429106327),(79,15571148966),(80,981897974907633690),(81,100617327837352),(82,517972787932028935),(83,1396163716932059174),(90,227),(91,824258249020907659),(92,120408335794331),(97,16644169848),(99,11611021454),(100,132502560841867),(101,86322065752160),(102,927827845304074318),(107,64987621918987124745617555),(109,704545),(111,136905372786857),(112,119857237147696),(113,103915661361309),(115,851280396406726710),(117,16107626608),(119,136901547188390),(120,130872713992857323024302112),(121,1085468127524110502),(123,11812348043),(125,1049439330035351702),(126,119858981683232),(128,1121528812595183789),(129,132503433486471),(130,1121514516997644435),(131,136354878275704),(132,7139655797812610929642796597985286),(135,16711606441),(136,117659959230615),(137,72543592885135473153327136),(138,11476811910),(140,129753983197329),(141,100617327558790),(142,896300930824261719802469498886),(143,136904701427881),(146,1035928528602734689),(147,127248593081348227099713558),(154,4464359790207643631630),(156,4888511379062545255364359400718362),(157,981902928079020147),(158,1080983771162173536),(163,74962293187200262151209110),(167,8043591158639566749851),(169,3383607),(173,127008761004201),(176,15503646887),(177,1035947767908540448),(180,53331615809553),(181,14020070494803673833564),(185,4422077860617513831339848894636038),(186,157232310468622),(190,393245),(191,9150666051473898553478),(195,15503515783),(197,11476983951),(199,11879669903),(201,11879669927),(202,8043735295270669844679),(203,19109680920556404512522981911174578202),(211,91819019944070),(213,98416089710726),(214,127005405561001),(215,14905419600110310195234),(216,1117024664487215239),(217,95117554827398),(218,99515601338502),(219,96768433021074),(221,1049401942277414950),(223,1657386792527863825),(224,80273610948641),(225,12416532649),(227,118209782366343),(230,70428415458710186940809350),(232,15503532199),(237,9150566958536456036439),(238,9150666051479267631272),(239,8892226959921221304459),(242,136904701657257),(243,127008761372807),(244,7932924208294927843466),(247,98967590600846),(248,1117024659453141020),(250,12684992654),(252,127005875388566),(253,34760307099634528155877408),(255,10201727009),(256,9150666051479267647654),(257,132506654687401),(260,127007485935751),(265,127005942538418),(276,932343540566245522),(278,61146921975065661993044060364001869858),(279,8043744249685379121174),(282,132503232209073),(283,127008761053319),(286,8523377664432269901847),(287,127008761307271),(288,1288079526508888075),(290,950359589014364275),(292,1121528813870399659),(299,1117024661197971568),(305,11879653521),(329,1841990940500246534),(330,819754100241612915),(338,66528171884636),(341,132502762373262),(348,284757342565278251667870203936),(361,11806997156854105505824),(362,85769021268059),(380,508960090314367008),(432,7583760401),(435,66196068168295132548989075),(438,1837523629186318408),(442,14228750536),(444,517972787127312463),(450,1751918947952836614),(454,98416425255046),(456,1121523315976626377),(458,136355885252723),(460,8043600134497303650358),(464,47834259308566),(465,127008761233591),(468,1504258905692782599),(469,827016489835519112375316299790),(472,3691755108752020650921813969600544),(495,7018421890460007251477009539530778),(498,1859699),(506,279804675603033005058632851490),(513,75264524642109966758838415),(523,71334740857013389673750668),(524,12765664862997775097882),(525,1085497268072366281),(536,1824007879146037254),(554,8855432564711244300430),(564,5903665253400881897533),(566,1085494517682331793),(573,981902380739747955),(575,3209985700643714891790),(582,11812552870),(586,80273610948623),(592,188022327394326),(605,16711778457),(607,517976086736068650),(611,8043708243432174264352),(614,9150666051479267770566),(633,111829881547431942942285874),(639,14832844956),(645,65892213071112278167306266),(650,43432856993809),(653,193520556802080),(669,116562125701262),(670,16711868620),(671,544997683828809760),(676,1612345298024603689),(682,72846304045475188767637681),(693,1121528813870309552),(702,644047735284301846),(718,9187564043223227007144),(770,113647919167146770964578360),(788,432),(800,3514655),(802,413),(816,13893034119),(817,136351656443961),(818,14315123814493904920648),(843,3547447),(849,12618554831199376433222),(851,1666451723256750181),(856,486447589735653418),(857,3547457),(867,98968060395688),(872,16643981345),(873,409871001766641678),(874,3514703),(876,8043600157041654235196),(880,69823509831548701609443443),(881,109412029908202684592807978),(883,3383639),(886,3514711),(891,3514715),(896,80273610948714),(898,1657386792460754961),(901,1288077325875019802),(903,16175046832),(905,14832722120),(907,3481959),(915,3481963),(920,1040455773166624934),(921,2147696662),(925,3449203),(928,3357699279667998572614),(939,199017712181283),(943,98967590625448),(944,420),(945,424),(946,517970588104056911),(947,1121498023584948377),(979,50032745381907),(980,481935193209544730),(982,58829979639837),(987,104580127140965141401460814),(992,810742502202245148),(997,1040449725315375251),(998,80273879416966),(1000,819735405792378934),(1003,16107044897),(1004,481935743771099215),(1010,981864992377716826),(1012,936862535705018507),(1015,132505983885488),(1019,8855477611153751400601),(1027,927794305971216410),(1028,104576326629737570555781146),(1031,1121523315976560841),(1036,11879637135),(1045,98967590600871),(1049,544998784414605372),(1087,15435874337),(1107,126451555524704),(1140,3449209),(1142,127008760782983),(1144,1121528813870309583),(1145,193520556703776),(1152,53332421509152),(1153,53332488618016),(1154,6510215200),(1155,1693419988063158328),(1158,517972787932479526),(1165,1288082823433101326),(1166,9596829718),(1168,3547423),(1169,428),(1175,1179681),(1187,3514721),(1196,80273610948704),(1212,6510313504),(1218,10469851197),(1219,252227969559478286),(1223,121510666264714),(1225,119857237196827),(1230,2147663886),(1236,14631010397),(1240,981898531508961418),(1250,11878727712),(1259,1441218404903419936),(1260,10469769277),(1262,12987016787981905813536),(1279,131953543487632),(1283,13826056343),(1288,8121114680),(1290,50583642456090),(1291,2914918868503589240846),(1292,53332421525578),(1293,6510305312),(1294,2066283061724913516558),(1297,1630365194696540234),(1304,1040449725517127830),(1311,1085494518957400233),(1312,1585320400450560032),(1313,1121528813870252205),(1330,8560329705974331457736),(1345,1842027227269890082),(1350,66524144861216),(1352,75264635128894884081246356),(1363,75264524642109967228846280),(1365,190221619183645),(1370,1121528813870399686),(1371,9150666051479267508390),(1377,1711431637659377756),(1380,3758489632),(1382,132506990280785),(1396,1044962122311319758),(1408,1612416773058781282),(1409,1121496924475826326),(1414,16644751565),(1421,11878760480),(1424,1711543786435682336),(1447,132506721845420),(1449,8523413693231168536710),(1451,127008760971335),(1454,377),(1455,12322906976431257542726),(1474,16108036281),(1484,14362976408),(1491,8523413690482456576143),(1507,8855419053355559501905),(1517,886401642377635721902182555727),(1528,98967590600810),(1532,981897975645864011),(1533,117659959230487),(1534,981898531509198990),(1535,98967590600800),(1543,968367938397724810),(1544,539805937133561809179447034001),(1548,4026925088),(1556,981884784526180375),(1562,13825064993),(1564,868385),(1565,14630469665),(1567,1121530463808970936),(1570,66497856833785376934101137),(1574,113259563843727),(1583,66524480462880),(1584,4026990624),(1594,1245217),(1596,119857237147681),(1598,113260167282749),(1607,828762946549137542),(1612,1277985),(1614,981902378725490711),(1625,111230030769504917283151920),(1628,1117005969499996217),(1631,1080962878159519856),(1632,11807033199947459985440),(1634,132506721951920),(1635,119853881761885),(1637,100954160811876113608917006),(1640,981883686357368922),(1641,62128917176352),(1647,9150666051479267893455),(1655,1040455771018895529),(1657,12214255649),(1660,8043428996612623147089),(1665,11812552846),(1669,16174686381),(1670,11812520078),(1676,127005942538416),(1682,12986944727088460570656),(1688,62129588371516),(1690,508965587872350237),(1695,1745010702),(1697,343),(1698,1950106471165780006),(1711,517964540790104090),(1712,16174686377),(1714,12765664862997775466522),(1718,127005875323022),(1719,11409866894),(1720,13892706443),(1721,16174686353),(1723,127558852821175),(1733,47832447057946),(1744,963884131992952971),(1747,13892722831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x144368cc713b9 0x1607586450e06 0x21fc61a8bdb0da1 0x3ac00280db1872) (w 0x1df2002c7630e2e 0x172014c86502d2 0x11743ec40438fb6 0xa4c1c2836d0cca)) (q (w 0x34941208a410f4e 0xa402183c50eae 0x18a449086a7000e 0x1d8c39386450e06) (w 0x28a003c7610e76 0x40c0e3813b1ac2 0x2c00880070053 0x15c0da4007824a))) (q (q (w 0x8140834011809e 0x225443988c50dc6 0x10e3b18727117e 0x10c005892f000d) (w 0x7c00d8031000a 0x2041c186d2800b 0x36c3d38241023a 0x229c5fc88670eca)) (q (w 0x1444d8887113a 0x18a43b189210e4e 0x160348031003e 0x814210801d1add) (w 0x288c25f8da7077a 0x2234447852300ce 0x158c5418c18800f 0x11742a5836d07ea)))) (q (q (q (w 0xddc0778a19038a 0x107420f82ff077a 0x108c219843903de 0x240c5908da7018e) (w 0x22e44548cc7006e 0x18a4359810f0fe2 0x1c9c00387170ea2 0x3ac322872f0ec6)) (q (w 0x4cc3d581728017 0x26743998377014a 0x71407280b7121a 0x3bc16e8c8f022a) (w 0x7bc05182ff020a 0x43c04a8da7018e 0x10e4010401d8cc2 0x34c456183cb0786))) (q (q (w 0x138c5118901097e 0x1c9c38b86450ea2 0x1e0200fc5230ec6 0x7400f8537037e) (w 0x191439784010932 0x1640e680988043 0x64051807b1b42 0x43c6d380c703de)) (q (w 0x4ac02c40378cc2 0x9bc50a82050666 0x117c27184bf1a62 0x84353801f09e6) (w 0x1c3b0873b0802 0x191439787630e4e 0x2b2200fc00b01d6 0xd1c2f483f5045a))))) (q (q (q (q (w 0x16546988ac31642 0x1fb445284e31202 0x1c9c003800b003e 0x1d8c359872f0ea2) (w 0x3ac2ff86290c8a 0x2e6d380c6800f 0x7e0138037125d 0x861b984450201)) (q (w 0x35c429e84450fd1 0x1d7c17f80ee8087 0x11e08780730316 0x1400f8cc712f1) (w 0x107a024c0310036 0x1f92009c0131602 0x334202dc6610086 0x16c082853d0042))) (q (q (w 0x148c009405b821e 0x1c50d805a8027 0x17621188f280b7 0x3940768b030f39) (w 0x1d46b8899d0236 0x198443a805d0026 0x1d8c38b86450e06 0x20640dd8cc480bb)) (q (w 0x4ac1708059038a 0x24844ce817501ca 0x46c031c0750c52 0x5400982051ae2) (w 0x198402e89010846 0x16c3b18717000e 0x1400f804902c6 0x5a003c0310036)))) (q (q (q (w 0x96c1b08c190a92 0xda009c7630e2e 0x4c0154015803a 0x229c03b889701d6) (w 0x2562009c89b113a 0x2ffa00bc6610086 0x5c082853d0042 0x342c5ff4017821e)) (q (w 0x256408a805f016e 0x640238062803b 0x2aac3de801d0012 0x21dc279845f04de) (w 0x543bf8013002e 0x248c3b086f70e76 0x1c44d8887113a 0xc40878661003e))) (q (q (w 0x12a003c01b000a 0x4e00380311436 0x168403687ef07fd 0x41429e800d089e) (w 0x35cc07b83dd0fca 0x43c43281690efa 0x47200aca1b0052 0x5e1e285230752)) (q (w 0x1f8c44682b910e9 0x1d8439d86a710ca 0xc400980151436 0x16003801b000a) (w 0xdfc22f83c50e81 0x30e443f8c3b186a 0x90400b401381b6 0x1d8c32086d50e4e)))))) (q (q (q (q (q (w 0x2fe443389230f4e 0x1444d8887113a 0x1a401880070026 0x1e2728d5e800b) (w 0xe415e80d70729 0x303c06a82e30666 0x33041ae8c190ebe 0x1ec03982511ac2)) (q (w 0x20c2009c6450d52 0x5641a882f1066 0x5e0fe81f70919 0x357c6b283c505a9) (w 0x1bb435180008033 0x62c2ad401b9246 0x337c00d837717fa 0x1a4002803107ca))) (q (q (w 0x140d88114803b 0x23c084401f87ca 0x22b4448886f0482 0x251c320853f0fea) (w 0x2252010c0311246 0x84464887305f2 0x74018813d0226 0x5aa00ec01f0152)) (q (w 0x34c3eb883308d2 0x30e463a8c990da2 0x1d4400f801d02f6 0x340a00ec0690c8a) (w 0x306417682510186 0xec415401f98c2 0x6040f84021810e 0x5455b801f0042)))) (q (q (q (w 0x2d4034833302b6 0x56002801d00b2 0x224200fc12903fd 0x24144bc8a1b19f2) (w 0xae1bb801a8053 0x27fc0078371099a 0x5fc14a805f1ae2 0xde1f2800519be)) (q (w 0x1dfc44f866306c1 0xe4006800b0052 0x824018815b006e 0xf9400e8015000a) (w 0x32e466986628053 0x9bc01182570592 0x2adc0e286290d2e 0xa400a83e5000a))) (q (q (w 0x35bc1318c4c8047 0x6e40e881ad052a 0x5400280290046 0x7140534023803a) (w 0xf943148697156e 0x36c00a826f000a 0x7a014c02319e6 0xa5413180bf018a)) (q (w 0x6e40d681c3002e 0x14011817b0052 0x56034801d002a 0xe4c398818b17f9) (w 0x34342a78bfc802f 0x740c58ba6803b 0x760398b4f0b86 0x16f420e8b0d07b5))))) (q (q (q (q (w 0x740c78193013e 0x1ec0188071002e 0x7e002801507ca 0x3f2011c3991041) (w 0x1d0c302402998be 0x45403986450026 0x178c1f2800503ce 0x240201bc01505da)) (q (w 0x209c009c013159a 0x140f38115104a 0x4c44a404387ca 0xc402180371146) (w 0x79c08a801500e2 0x1ec2009c3e5000a 0x20bc41088250f5a 0x22543d687c8806f))) (q (q (w 0x241a021c8c510e6 0x401182ed16ba 0x4532855d03b6 0xc4038841b0026) (w 0x7c1f28015000a 0xc41bc8c3a8027 0x30e4497808d186a 0x54009801f81b6)) (q (w 0xa619980288027 0xa40618b1b1a05 0x15f46b740298666 0x38c01080f904a2) (w 0xa2023c33301ce 0xa600980590062 0x155402f838d028d 0x3112024c00503ce)))) (q (q (q (w 0x2fc15580930e1e 0xa5436382350012 0x2872025c0050406 0x77c03a809701ca) (w 0x16e17689c51a06 0x209441380350ee5 0x32402d882f1042 0x1e3401a88a280b7)) (q (w 0x16c462889510e6 0x6f401c81b50192 0x79c042826f0096 0x1400980310092) (w 0xd600a83e50052 0x94416481c50919 0xbb43148a8d0d2e 0x12401a80370086))) (q (q (w 0xa4018826f07ca 0x11fa01ac0150026 0x7ec413404385da 0x1f3c41488250093) (w 0x1d40e280010086 0x1b1c11a82ab091a 0x10e01780050406 0xb3c0a986a913ad)) (q (w 0x124000404b81f2 0x12641288290f9e 0x17c0e282510096 0x10c01c81b50452) (w 0x14104800104de 0x1546814043805e 0x2874165807502a6 0x76c01180f905da))))))) (q (q (q (q (q (q (w 0xc401a80010086 0x4c00a802904de 0x4e0348015003e 0x1c413401580a6) (w 0x1ccc07c823d0f62 0x49c32f40078002 0x4024870b01f2 0x1f446c58000803f)) (q (w 0x13c1f2820919be 0xa92014c12b00ae 0x20bc412859509d6 0xa40f88d8b1062) (w 0x140178cdf0002 0xf9400a80130256 0x13c0bf40298062 0x7c201ac00500ae))) (q (q (w 0x340c128803502fa 0x5d4000807503ce 0x4c095800507be 0x190401883e5002a) (w 0xa601489230dee 0x4e201ac0930f99 0xfc05c81b50366 0x14104812b009a)) (q (w 0x6dc3e5801e8087 0xbc02180050256 0x12600980150052 0x10c0248555003d) (w 0xa4009812b005e 0x7e1f28005002a 0x15c01b82ed1421 0x4c68181b70186)))) (q (q (q (w 0xbe018801f002a 0x225443987a90f91 0x10e01b8a8d118a 0x1d406181350045) (w 0x61c0f38d6f0002 0x10c02b804f006a 0xc401782511ae6 0x1401483e5003e)) (q (w 0x7e00a80130256 0x82464c818d0195 0x7c00a8013000a 0x33440487008053) (w 0x4ac02b804f0112 0x13401f8494805f 0x106407c8c791a7e 0x36c095802f03e2))) (q (q (w 0xf940d889230dee 0x33cc00980050052 0x15c0db4029803e 0xa44978c991ae6) (w 0x1a400a8013003e 0x8046778d188027 0x4c05a816103ba 0x241c4424015800a)) (q (w 0x1ab437388e90942 0x74128835d0d52 0x11b40188071125e 0x7a40728b5305c6) (w 0x3ec1bb802d0426 0x154c1d180a30aba 0x1cc03d83e5147e 0x14009801502c2))))) (q (q (q (q (w 0x3941718986803b 0x35cc0fc8213125e 0x1234079807504a2 0x540b0801d1ada) (w 0x4e03480050026 0x26c200acd430d45 0xc400b807b0056 0x11ea00ec3e5000a)) (q (w 0xe415e80cf0bee 0x2fec3b380d5003f 0x7403a899d01ca 0x1d7c0358031002e) (w 0x1cc00283e503ca 0x30415e40178026 0x7601c84ad0c16 0x37406a8b9906e9))) (q (q (w 0x15442bc801d003e 0x1cc1f281e50ebe 0x14009806b0062 0x2ba425280ce803b) (w 0x742a786110576 0xf940f2875f0072 0x7603980050026 0x141f2860b0aa1)) (q (w 0x2ec15e8a070026 0x1d7c0358039003a 0x1cc00283e503ca 0x8a00ec0170026) (w 0x154200fc6291a8a 0x11c40ca8029970a 0xa2015c391019e 0x7c000802b140e)))) (q (q (q (w 0x71400e82e30566 0x7943af80310072 0x4c039800507ca 0x332c3cc401d802e) (w 0x1b54089891b1852 0x248c09e899d0c82 0x2d4c1bb8075096e 0x5c00e855b1a1a)) (q (w 0x4c1f281150062 0xc400d4017800a 0xf940c9855b06ee 0x5c0c780130082) (w 0xba4165401d800a 0x1f642e881af02de 0xeac0cb84e30862 0x1ac45af8599011e))) (q (q (w 0x21bc44883c50136 0x32cc3fa88ad1182 0x1b5434b872f0226 0x18a4322813d0c82) (w 0xc412882051246 0x156c2ae8377003a 0xa6400b81930aa6 0x4c1f281e50ebe)) (q (w 0x16ca00bc073000a 0x117c44788910b2a 0x1cbc01180f90742 0x9442ae83770c8a) (w 0x154c2ad80310002 0x61c11f81e7046e 0x2a4200ec3e5000a 0xec1b38c110bee)))))) (q (q (q (q (q (w 0x326463a892f01b2 0xe40028013101e 0x63409e401f82f6 0x45400b801f0062) (w 0xf940f2875f003a 0x14c03980050026 0x1b843fb810c802f 0x7d46b881b2803b)) (q (w 0x334469a87c08053 0x11c0148cbf17e2 0x40ad80030666 0xc400b80b5003a) (w 0x8bc0004029800a 0x3c1b984bb17f6 0x6d402f8d7104da 0x56c00e8029037a))) (q (q (w 0x5c0028013016a 0x914518400f8062 0x340438059013a 0x1dca014c393023e) (w 0x20c441788270e0a 0x18a432280f10e5e 0x20bc1d888268057 0x267407c8c9d1062)) (q (w 0x5944c7845500ea 0x2c01582510462 0x56c023805904de 0x16405f800107ca) (w 0xf940ad800d008e 0x1400980290002 0x3c0048031002e 0x25e44ec86d88053)))) (q (q (q (w 0xb600984b71352 0xaa012c3330049 0x1d4012805904de 0xddc00a402b9a06) (w 0x12e45fd40159362 0x156c20b899d06ea 0x8cc00a80751032 0x203c004802b0462)) (q (w 0x3401680010016 0x13fc00b83e502b6 0xc401480050026 0x25e436c4009801e) (w 0x5600984b71352 0x14ec03a8da70049 0x44425c801b06ee 0x540008045019e))) (q (q (w 0x164199803b056e 0x4c00780090072 0x38a004c031002e 0xe00183331636) (w 0x5941fc81190335 0x12dc29e806f02ba 0x8a007c0870026 0x18a434b8015814e)) (q (w 0x3c0008b53038a 0x21c02c826f017e 0xf940ad8003001a 0x240188017000a) (w 0x364c980a08007 0x251c00189a90a36 0xe01880091246 0x9b2007c26f0029))))) (q (q (q (q (w 0x153c389848d0066 0x434032809702ca 0x1640d584b70a7a 0x1400986110af2) (w 0x2d4c0e280148037 0x18a434b801b0002 0xe415682af0552 0x1401d805904de)) (q (w 0x2d40de81b90062 0xe00480170006 0xc4d489790019 0x2472001c0310012) (w 0x1f443e6800101f2 0x1402b804f003a 0x26001803107ca 0x1a006c7cb0039))) (q (q (w 0xc4004800d007a 0xc095800507ca 0xf145ab8a16800f 0x3340d38701092a) (w 0x1402b804f0112 0x1db411640098256 0x261417285150b2a 0xb4c60c8ac918fa)) (q (w 0x1d468180c704a2 0x248c320821d02ea 0x191439786290d66 0x56c004814f006e) (w 0x142ff854307ca 0xc01880070256 0x2f1a004c013002e 0x26a405089031436)))) (q (q (q (w 0xc400480110256 0x23b2001c003000e 0x1e0c38d6f016a 0x24bc0058da700f9) (w 0x2e00780588013 0x18a434b81c50042 0x245a98c9901b6 0x9c1f2815b0062)) (q (w 0x1400b80070006 0x1edc00c8c78801b 0x2449186f7005e 0x9c006812b0062) (w 0x5c003800301b6 0x1840284009800a 0x32640e08c75125e 0x2a006c17b003e))) (q (q (w 0x71401880db0076 0xf94013800d16a6 0x18a434b8c99000a 0x5c00380030012) (w 0x4464c400b800a 0x1c00180090016 0xe0348005002e 0xed4201856b154d)) (q (w 0x16745218d0b0556 0x1a41f2824901be 0xaa461f4007800a 0x142c0704009855e) (w 0x201a000c8f10002 0x38449789a9098e 0x16409580110002 0x2d3c1288d730012)))))))) (q (w 0x61c00381bd0132 0x2ad404f824906ee 0x1a42b983e50062 0x600280130006) (w 0x1a41f2860f1aed 0x14009816101de 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h112 h117 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456284 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4017 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1011 82),Z1958,Z3086⟩,⟨⟨(R u15 Z318 15),Z4120,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1260,(R Z2115 u97 97),Z3525⟩,⟨Z542,Z1428,(R (R Z2379 u112 112) u126 126),Z3756⟩,⟨(R u32 (R u15 Z780 15) 32),Z1764,Z2696,Z3910⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4038,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z402,(R Z4138 u112 112),Z402,Z402⟩,(R u18 Z1299 18),(R (R Z2195 u44 44) u59 59),Z3594⟩,⟨(R u108 Z600 108),(R (R Z1471 u31 31) u61 61),Z2488,Z3800⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2795,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1161,Z2034,Z3337⟩,⟨⟨(R u65 Z441 65),(R Z4158 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,(R (R u108 Z2275 108) u112 112),Z3641⟩,⟨Z650,(R u62 Z1510 62),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u82 Z914 82),Z1855,(R (R Z2907 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨Z275,Z4099,Z275,Z275⟩,Z1212,Z2077,Z3464⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),Z2331,Z3703⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2653,Z3883⟩,⟨Z970,(R u34 Z1906 34),Z2965,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4023 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z1971,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,Z1267,(R u34 Z2125 34),Z3553⟩,⟨Z554,Z1440,(R u63 (R u15 Z2392 15) 63),Z3762⟩,⟨(R u32 (R u15 Z785 15) 32),Z1769,Z2719,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2016,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z406,(R Z4143 u117 117),Z406,Z406⟩,(R u82 Z1316 82),(R u108 Z2205 108),Z3614⟩,⟨Z612,(R u125 Z1482 125),Z2513,Z3808⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),Z2871,Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1178 u119 119),Z2043,Z3382⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u31 31) u59 59),Z2285,Z3654⟩,⟨Z654,(R u62 (R u32 Z1516 32) 62),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z937,Z1868,Z2912,Z3959⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,Z1224,Z2088,Z3489⟩,⟨(R u15 Z517 15),(R u32 Z1399 32),(R u62 Z2337 62),Z3718⟩,⟨(R u15 Z725 15),(R u34 Z1719 34),Z2664,Z3895⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u62 Z2971 62),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4027 u23 23),Z88,Z88⟩,Z1052,(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z345,Z4129,Z345,Z345⟩,Z1277,(R u108 (R u98 Z2145 98) 108),Z3572⟩,⟨(R Z561 u79 79),Z1447,(R u63 Z2399 63),Z3774⟩,⟨Z795,Z1780,(R (R Z2726 u55 55) u61 61),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4046,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u82 Z1114 82),Z2021,Z3321⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),(R u108 Z2253 108),Z3618⟩,⟨(R u15 Z621 15),(R Z1494 u95 95),Z2541,Z3829⟩,⟨(R u82 Z901 82),(R u108 (R u98 Z1827 98) 108),(R (R Z2880 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,Z2056,Z3424⟩,⟨(R Z484 u2 2),Z1369,(R Z2302 u61 61),Z3680⟩,⟨(R Z667 u79 79),(R u32 Z1617 32),(R (R Z2641 u119 119) u123 123),Z3873⟩,⟨Z950,Z1880,Z2932,Z3984⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4111,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,Z2094,Z3496⟩,⟨(R u15 Z524 15),Z1404,(R u62 Z2343 62),Z3733⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1736 98),Z2673,(R Z3900 u23 23)⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z2989,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4031 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1072 u117 117),(R (R Z2005 u111 111) u119 119),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨Z380,(R Z4134 u112 112),Z380,Z380⟩,Z1288,Z2170,Z3582⟩,⟨(R Z588 u44 44),Z1464,(R (R Z2456 u44 44) u64 64),Z3792⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1792,(R u62 Z2762 62),Z3928⟩⟩,⟨⟨⟨Z185,Z4053,Z185,Z185⟩,(R u82 Z1121 82),Z2028,Z3327⟩,⟨⟨(R u1 Z426 1),(R Z4153 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1332 82),(R u108 Z2265 108),Z3633⟩,⟨(R u15 Z632 15),(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1839 98) 108),Z2898,Z3950⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4091,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1200 32),Z2065,Z3445⟩,⟨Z491,(R Z1388 u95 95),(R u125 Z2322 125),Z3691⟩,⟨Z703,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3879⟩,⟨Z962,(R (R Z1901 u97 97) u117 117),(R (R Z2938 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4116,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1251,Z2106,Z3505⟩,⟨(R u15 Z531 15),(R u32 Z1413 32),Z2362,Z3741⟩,⟨(R (R u15 Z750 15) u31 31),Z1751,Z2681,Z3906⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R Z3012 u126 126),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4018 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,Z1959,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z323 u23 23),Z4121,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1262,(R Z2116 u97 97),Z3545⟩,⟨Z546,Z1429,(R u63 Z2385 63),Z3758⟩,⟨(R u15 Z781 15),Z1765,Z2697,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),Z2011,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z403,(R Z4139 u112 112),Z403,Z403⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3595⟩,⟨(R u108 Z606 108),(R (R Z1473 u31 31) u61 61),Z2499,Z3801⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R (R Z2801 u117 117) u126 126),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1167,Z2037,Z3339⟩,⟨⟨(R u65 Z443 65),(R Z4159 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1344,Z2276,Z3642⟩,⟨Z651,(R u62 (R u32 Z1513 32) 62),Z2594,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,(R (R Z2909 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨Z277,Z4103,Z277,Z277⟩,Z1214,Z2080,Z3465⟩,⟨(R Z509 u66 66),Z1394,(R u62 Z2332 62),Z3704⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2654,Z3884⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R u62 Z2966 62),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4024 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1044 u23 23),(R Z1979 u55 55),(R u108 Z3111 108)⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,Z1271,(R u34 Z2134 34),Z3559⟩,⟨Z558,(R Z1441 u96 96),(R u63 Z2394 63),Z3763⟩,⟨(R u15 Z786 15),Z1770,(R (R Z2721 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2017,Z3317⟩,⟨⟨(R u1 Z411 1),(R Z4144 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1319 82),Z2211,Z3615⟩,⟨Z618,(R u125 Z1491 125),(R (R Z2537 u97 97) u117 117),Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),Z2872,Z3941⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3385⟩,⟨⟨(R u65 Z450 65),Z4165,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2297 u61 61),Z3661⟩,⟨Z663,Z1532,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R Z938 u23 23),Z1872,Z2920,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z288,Z4108,Z288,Z288⟩,Z1227,Z2089,Z3491⟩,⟨(R u15 Z518 15),(R u32 Z1400 32),(R u62 Z2339 62),Z3719⟩,⟨(R u15 Z726 15),(R u34 Z1720 34),Z2665,Z3896⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R u62 Z2972 62),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4028 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1057,Z1985,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R Z348 u79 79),Z4130,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1283,(R u108 (R u98 Z2154 98) 108),Z3575⟩,⟨(R Z563 u79 79),Z1452,(R u63 (R u15 Z2401 15) 63),Z3784⟩,⟨(R u32 Z796 32),Z1789,Z2753,Z3923⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R u82 Z1115 82),Z2025,Z3323⟩,⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),(R u108 Z2257 108),Z3619⟩,⟨(R u15 Z622 15),Z1500,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4083,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1196 32),(R Z2059 u112 112),Z3432⟩,⟨Z486,Z1370,(R u125 Z2308 125),Z3684⟩,⟨(R Z668 u79 79),(R u32 Z1618 32),(R (R Z2642 u119 119) u123 123),Z3874⟩,⟨Z952,Z1882,(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4112,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1242,Z2097,Z3498⟩,⟨(R u15 Z525 15),(R u32 Z1406 32),Z2344,Z3735⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1739 98),Z2678,Z3901⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2994,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4032 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1074 u117 117),(R Z2007 u119 119),(R u62 Z3194 62)⟩,⟨⟨Z383,(R Z4135 u112 112),Z383,Z383⟩,(R u18 Z1290 18),Z2185,Z3589⟩,⟨(R Z590 u44 44),(R Z1468 u31 31),(R (R Z2458 u44 44) u64 64),Z3793⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R Z1794 u97 97),(R u62 Z2767 62),Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4054,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1126,Z2029,Z3328⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1334 82),(R u108 Z2269 108),Z3635⟩,⟨(R u15 Z633 15),(R u62 (R u32 Z1504 32) 62),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u82 Z909 82),(R u108 (R u98 Z1840 98) 108),Z2901,Z3951⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4093 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1202 32),Z2067,Z3460⟩,⟨Z492,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3692⟩,⟨Z705,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨Z963,(R (R Z1903 u97 97) u117 117),(R u125 Z2943 125),Z3993⟩⟩,⟨⟨⟨Z307,Z4117,Z307,Z307⟩,Z1254,(R Z2111 u97 97),Z3517⟩,⟨Z532,Z1418,Z2364,Z3745⟩,⟨Z777,Z1752,Z2682,Z3907⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R Z3016 u126 126),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4020 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,Z1962,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,Z1264,Z2117,Z3546⟩,⟨Z547,Z1430,(R u63 Z2388 63),Z3759⟩,⟨(R u32 (R u15 Z783 15) 32),Z1766,Z2699,Z3912⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2013,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z404,Z4141,Z404,Z404⟩,(R u18 Z1305 18),(R u108 Z2198 108),Z3596⟩,⟨(R u108 Z607 108),(R u125 Z1480 125),Z2511,Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2804 u117 117) u126 126),Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z2040,Z3341⟩,⟨⟨(R u65 Z446 65),(R Z4160 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1349,Z2281,Z3644⟩,⟨Z652,(R u32 Z1514 32),Z2597,Z3860⟩,⟨Z917,Z1866,(R (R Z2910 u119 119) u128 128),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z282,Z4104,Z282,Z282⟩,Z1215,Z2083,Z3467⟩,⟨Z512,(R u32 Z1395 32),Z2333,Z3706⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2655,Z3885⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2968,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4025 u23 23) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u23 23),(R Z1982 u55 55),(R u108 Z3113 108)⟩,⟨⟨Z336,Z4127,Z336,Z336⟩,Z1273,(R u34 Z2135 34),Z3560⟩,⟨(R Z559 u79 79),(R Z1442 u96 96),(R u63 Z2396 63),Z3764⟩,⟨(R u32 (R u15 Z787 15) 32),Z1777,(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1109 82),Z2019,Z3318⟩,⟨⟨(R u1 Z414 1),Z4145,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3616⟩,⟨(R u15 Z619 15),(R u125 Z1492 125),(R Z2538 u97 97),Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1824 u44 44),Z2875,Z3942⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4063,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1180 u95 95) u119 119),Z2047,Z3412⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3665⟩,⟨Z664,Z1534,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R Z940 u23 23),Z1874,Z2921,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z289,(R Z4109 u117 117),Z289,Z289⟩,(R Z1234 u96 96),Z2091,Z3493⟩,⟨(R u15 Z519 15),(R u32 Z1401 32),(R u62 Z2341 62),Z3722⟩,⟨(R u15 Z729 15),(R u34 (R Z1729 u2 2) 34),Z2670,Z3898⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),(R u62 Z2977 62),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4029 u23 23) u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z1991,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,Z1285,(R u108 (R u98 Z2157 98) 108),Z3578⟩,⟨(R Z564 u79 79),Z1453,(R u63 (R u15 Z2402 15) 63),Z3787⟩,⟨(R u32 Z797 32),Z1790,(R u62 Z2755 62),Z3924⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u82 Z1119 82),Z2026,Z3324⟩,⟨⟨(R u1 Z423 1),Z4149,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1329 82),(R u108 Z2258 108),Z3620⟩,⟨(R u15 Z630 15),(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨(R u82 Z903 82),(R u108 (R u98 Z1836 98) 108),(R (R Z2883 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4085 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1197 32),(R Z2063 u112 112),Z3437⟩,⟨Z488,Z1375,(R u125 Z2310 125),Z3686⟩,⟨(R Z670 u79 79),(R u32 Z1623 32),(R Z2643 u119 119),Z3875⟩,⟨Z960,Z1887,(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,Z1247,Z2100,Z3500⟩,⟨(R u15 Z529 15),(R u32 Z1407 32),(R u62 Z2345 62),Z3737⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3902⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2995,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R (R Z2008 u111 111) u119 119),(R u62 Z3195 62)⟩,⟨⟨Z400,(R (R Z4136 u112 112) u117 117),Z400,Z400⟩,(R u18 Z1293 18),(R (R Z2191 u44 44) u59 59),Z3591⟩,⟨Z593,(R (R Z1469 u31 31) u61 61),(R Z2459 u64 64),Z3794⟩,⟨Z830,(R Z1795 u97 97),(R u62 Z2768 62),Z3930⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4055,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1156,Z2030,Z3333⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1337,(R (R u108 Z2270 108) u112 112),Z3637⟩,⟨(R u15 Z634 15),(R u62 Z1507 62),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨(R u82 Z910 82),Z1852,Z2904,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1205 u23 23),Z2070,Z3462⟩,⟨Z495,(R (R Z1390 u95 95) u123 123),Z2329,Z3696⟩,⟨Z718,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2647,Z3881⟩,⟨Z964,(R (R Z1904 u97 97) u117 117),(R u125 Z2956 125),Z3994⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4118,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1256,(R Z2112 u97 97),Z3521⟩,⟨Z536,Z1423,(R (R Z2376 u112 112) u126 126),Z3747⟩,⟨(R u15 Z778 15),Z1754,Z2690,Z3908⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R Z3017 u126 126),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z1965,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z330,(R Z4124 u112 112),Z330,Z330⟩,Z1265,(R u34 Z2122 34),Z3547⟩,⟨Z548,Z1436,(R u63 Z2390 63),Z3760⟩,⟨(R u15 Z784 15),Z1768,Z2710,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4041 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z2014,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u18 Z1306 18),(R u108 Z2200 108),Z3613⟩,⟨(R u108 Z611 108),Z1481,Z2512,Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2859,Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4060 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),Z2041,Z3351⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,Z2283,Z3651⟩,⟨Z653,(R u62 (R u32 Z1515 32) 62),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z926,Z1867,(R Z2911 u128 128),Z3957⟩⟩,⟨⟨⟨Z283,(R Z4105 u112 112),Z283,Z283⟩,Z1218,Z2086,Z3488⟩,⟨(R u15 Z513 15),Z1398,(R u62 Z2335 62),Z3716⟩,⟨Z723,(R u34 Z1714 34),Z2656,Z3886⟩,⟨(R u18 Z973 18),(R u34 Z1916 34),Z2969,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4026 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,(R Z1983 u55 55),(R u108 Z3117 108)⟩,⟨⟨Z342,(R Z4128 u117 117),Z342,Z342⟩,Z1274,(R u34 Z2137 34),Z3561⟩,⟨(R Z560 u79 79),(R Z1446 u96 96),(R u63 (R u15 Z2398 15) 63),Z3773⟩,⟨(R u32 Z793 32),Z1778,(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),Z2020,Z3319⟩,⟨⟨(R u1 Z417 1),Z4146,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R u108 Z2252 108),Z3617⟩,⟨(R u15 Z620 15),(R u125 Z1493 125),(R (R Z2539 u97 97) u117 117),Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2878,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4079,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),Z2053,Z3417⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3670⟩,⟨(R Z666 u79 79),(R (R Z1548 u96 96) u126 126),Z2630,Z3868⟩,⟨Z948,Z1877,Z2922,Z3983⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,Z1235,Z2093,Z3495⟩,⟨Z522,Z1403,Z2342,Z3724⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),Z2671,Z3899⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R u62 Z2978 62),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4030 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1071 u117 117),Z1997,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z362,(R Z4133 u112 112),Z362,Z362⟩,Z1286,(R u108 (R u98 Z2158 98) 108),Z3579⟩,⟨Z565,Z1455,Z2450,Z3789⟩,⟨Z814,Z1791,(R u62 Z2761 62),Z3926⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,(R u82 Z1120 82),Z2027,Z3325⟩,⟨⟨(R u1 Z424 1),Z4150,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1331 82),(R u108 Z2259 108),Z3632⟩,⟨(R u15 Z631 15),(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2884 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4088,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1199 32),Z2064,Z3439⟩,⟨Z489,Z1381,(R u125 Z2319 125),Z3688⟩,⟨Z702,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2644 u123 123),Z3877⟩,⟨Z961,Z1893,(R (R Z2935 u59 59) u61 61),Z3989⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4115 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1248,Z2103,Z3503⟩,⟨(R u15 Z530 15),(R u32 Z1412 32),Z2351,Z3739⟩,⟨(R (R u15 Z749 15) u31 31),Z1746,Z2680,Z3904⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z3007,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R u62 Z3197 62)⟩,⟨⟨Z401,(R Z4137 u112 112),Z401,Z401⟩,(R u18 Z1297 18),(R (R Z2193 u44 44) u59 59),Z3593⟩,⟨(R u108 Z595 108),(R (R Z1470 u31 31) u61 61),(R (R Z2460 u44 44) u64 64),Z3799⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),Z2776,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4056 u112 112),Z194,Z194⟩,Z1158,Z2031,Z3335⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R (R u108 Z2271 108) u112 112),Z3639⟩,⟨Z643,(R u62 Z1509 62),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R u82 Z912 82),Z1854,(R (R Z2906 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨Z244,Z4097,Z244,Z244⟩,Z1211,Z2076,Z3463⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),Z2330,Z3697⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2652,Z3882⟩,⟨Z967,Z1905,(R Z2962 u123 123),Z3995⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4119 u117 117),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1259,(R Z2114 u97 97),Z3524⟩,⟨Z541,Z1424,(R (R Z2378 u112 112) u126 126),Z3749⟩,⟨(R u15 Z779 15),Z1763,Z2691,(R Z3909 u112 112)⟩,⟨(R u82 Z1009 82),Z1955,Z3071,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
