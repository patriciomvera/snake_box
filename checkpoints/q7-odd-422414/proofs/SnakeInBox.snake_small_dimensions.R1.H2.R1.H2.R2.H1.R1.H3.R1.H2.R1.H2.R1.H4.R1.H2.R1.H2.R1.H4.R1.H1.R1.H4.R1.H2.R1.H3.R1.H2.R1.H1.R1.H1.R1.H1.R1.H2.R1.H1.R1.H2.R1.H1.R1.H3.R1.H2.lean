import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2543183 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 102266795671606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 133605361344659) (lf 1121530463204868280)) (node (node (lf 9731956871) (lf 15704342629) (lf 9731956871) (lf 9731956871)) (lf 31339772796967) (lf 51133398278219) (lf 3473719)) (node (lf 50031738724379) (lf 1482909) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 56628540153895) (lf 129207314768011) (lf 1925351) (lf 12482723864))) (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 4362477615) (lf 16443449557) (lf 3162371)) (node (lf 3422724115) (lf 1515577) (lf 53332555817037) (lf 3547567)) (node (lf 8043618171440365453450) (lf 696387) (lf 57731273252903) (lf 3457393)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 1657395038596497456) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 136352327729216) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 972895731106496662) (lf 3522833)) (node (lf 29139004497941) (lf 136901614297269) (lf 15101305037) (lf 3440975)) (node (lf 18143888220177) (lf 56630687883271) (lf 7047274537) (lf 3539321)) (node (lf 1400875) (lf 6510223437) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 6863008549520194945170) (lf 66526963769417) (lf 3326247)) (node (lf 14429905047) (lf 12550824091) (lf 53332287299617) (lf 3440987)) (node (lf 1466531) (lf 15638012103) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 6862972516324592599178) (lf 50033618231379) (lf 2039929) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 119858981978166) (lf 1204363) (lf 1204363)) (lf 11879702695) (lf 1089990970819895442) (lf 2007277)) (node (node (lf 783705509597364358) (lf 16643981413) (lf 783705509597364358) (lf 783705509597364358)) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3391803)) (node (lf 10537361555) (lf 35737953509409) (lf 1089999767986790562) (lf 3506535)) (node (lf 56628540137479) (lf 1679437) (lf 8657936489) (lf 14630469656))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 4362477585) (lf 48934106587207) (lf 3293443)) (node (lf 3422773267) (lf 35737953558569) (lf 53332555767837) (lf 3260741)) (node (lf 51129237069845) (lf 1745097) (lf 1612345848116068390) (lf 3359091)) (node (lf 3825606697) (lf 15906480269) (lf 63228563054643) (lf 123155772080156))) (node (node (node (lf 9597722763) (lf 827459) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 1777753) (lf 3490073)) (node (lf 30238247673875) (lf 136902151184565) (lf 14832738461) (lf 3162451)) (node (lf 53328528777233) (lf 127008023044231) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 32438747488267) (lf 663625) (lf 66528306159669) (lf 14362001443))) (node (node (node (lf 112710479093899) (lf 126458467762266) (lf 112710479093899) (lf 112710479093899)) (lf 3825639475) (lf 103972048137830297449857048) (lf 3309867)) (node (lf 48930482233367) (lf 12953542837) (lf 106390194929471084095471648) (lf 3244381)) (node (lf 1417379) (lf 14027399305) (lf 15772442827) (lf 119856431841296)) (node (lf 3288703019) (lf 63227757748243) (lf 66527500640313) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 7852433491) (lf 1056863)) (node (node (lf 114908697059469) (lf 136354877866086) (lf 114908697059469) (lf 114908697059469)) (lf 101717107859607) (lf 121510733439131) (lf 3522875)) (node (lf 120407060603019) (lf 1441222253865205792) (lf 958565) (lf 3391851)) (node (lf 96218610196615) (lf 7315529805) (lf 7315529777) (lf 15435874328))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (lf 97318524493969) (lf 12617996333166656897094) (lf 3449251)) (node (lf 10134659219) (lf 66524279136297) (lf 123709890977997) (lf 3293511)) (node (lf 990878240020267148) (lf 1876181) (lf 15638257831) (lf 3277173)) (node (lf 15637749927) (lf 6375956495) (lf 1666395090623021106) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 53332287348809) (lf 3490077)) (node (lf 47832447000599) (lf 1116998273120764072) (lf 794719) (lf 3424599)) (node (lf 53330676293657) (lf 1646665) (lf 1049465172316979368) (lf 3473791)) (node (lf 90067113590792198824411146) (lf 6510223437) (lf 16712114419) (lf 15033172003))) (node (node (node (lf 1140973579) (lf 15033213024) (lf 1140973579) (lf 1140973579)) (lf 12416622771) (lf 136904298930391) (lf 3457327)) (node (lf 48932092911641) (lf 1532085) (lf 15101296856) (lf 3440993)) (node (lf 1876137) (lf 1663051) (lf 1941613) (lf 128652524994576)) (node (lf 1417387) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 119858445107246)))) (node (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 3288719405) (lf 14564368595) (lf 8658034753)) (node (lf 936845489248256140) (lf 101167352135830) (lf 120960977551514) (lf 3440961)) (node (lf 14698111115) (lf 581699) (lf 2007269) (lf 3309933)) (node (lf 127005875364007) (lf 14832738507) (lf 8657707057) (lf 10940022812))) (node (node (node (lf 109962438189190) (lf 15369502784) (lf 109962438189190) (lf 109962438189190)) (lf 864788446912544936) (lf 119311441748119) (lf 3383707)) (node (lf 12013756563) (lf 66524816023593) (lf 14832853197) (lf 3244363)) (node (lf 1261718) (lf 6912811079) (lf 1044962122311188646) (lf 3375481)) (node (lf 12416524425) (lf 1504253957957566478) (lf 133605898215603) (lf 11678277678))) (node (node (node (lf 13624500363) (lf 15369683030) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 66526426882073) (lf 3260709)) (node (lf 14429642899) (lf 172627285393434) (lf 1843297) (lf 3178841)) (node (lf 417827) (lf 7047028745) (lf 59930564976683) (lf 85771570872336)) (node (lf 129205167038635) (lf 123709085524113) (lf 16443662517) (lf 15436374118))) (node (node (node (lf 3154239499) (lf 133055940280416) (lf 3154239499) (lf 3154239499)) (lf 16443187381) (lf 1008925627905638600) (lf 3309875)) (node (lf 32437539397651) (lf 1581237) (lf 1859683) (lf 3539297)) (node (lf 1026919682631073954) (lf 7181262859) (lf 13429720636300764741676) (lf 286744)) (node (lf 1417357) (lf 133605361361107) (lf 136904835801273) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 105565330604086) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 1089990970954121427) (lf 136904768684216)) (node (node (lf 11745239183) (lf 15705350250) (lf 11745239183) (lf 11745239183)) (lf 31339772796951) (lf 51133398212635) (lf 3506487)) (node (lf 50031738707987) (lf 1417373) (lf 133606435250403) (lf 3359079)) (node (lf 30239724199943) (lf 128657491853515) (lf 1925295) (lf 12885426200))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 3288719377) (lf 14564368533) (lf 3187075)) (node (lf 1812127763) (lf 35737953558581) (lf 53332555816989) (lf 3178821)) (node (lf 1286173) (lf 696393) (lf 56631493189671) (lf 3482023)) (node (lf 1384489) (lf 14027432077) (lf 1990771) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 118761685926038) (lf 3522835)) (node (lf 46731190542357) (lf 106115288719529) (lf 123709890863261) (lf 3457359)) (node (lf 35736342732825) (lf 98531217821732469624815622) (lf 66527500754985) (lf 3187075)) (node (lf 32438747504683) (lf 663629) (lf 133605831098546) (lf 12885426211))) (node (node (node (lf 42333143965709) (lf 123159932829786) (lf 42333143965709) (lf 42333143965709)) (lf 8929043885775664726162) (lf 53332287234073) (lf 3162411)) (node (lf 118209782145159) (lf 12550758555) (lf 106390194929471084095537232) (lf 3473755)) (node (lf 1859747) (lf 13490512009) (lf 15906726115) (lf 105562780467216)) (node (lf 8633859947400709554314) (lf 63227757764691) (lf 66528306077785) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 123157516910646) (lf 1335435) (lf 1335435)) (lf 11879702671) (lf 1744981) (lf 2007261)) (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3440955)) (node (lf 10537361547) (lf 70922862469153) (lf 827491) (lf 3539303)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 7315726417) (lf 15033171992))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 48934106587159) (lf 3326211)) (node (lf 5570256915) (lf 35737953558553) (lf 53332555702301) (lf 3293509)) (node (lf 10478164982626875818004) (lf 1876169) (lf 1612345298024710182) (lf 3391859)) (node (lf 7046897705) (lf 5436432455) (lf 1666395641519816786) (lf 10469810204))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 63225878437907) (lf 53332287348821) (lf 3244315)) (node (lf 47830433718291) (lf 136902151184553) (lf 8265136760400524181660) (lf 3342675)) (node (lf 53330676293661) (lf 126458200129735) (lf 136904835915977) (lf 3383707)) (node (lf 58827831894059) (lf 794705) (lf 64329148440629) (lf 14362632278))) (node (node (node (lf 918828891648401546) (lf 128657491050586) (lf 918828891648401546) (lf 918828891648401546)) (lf 3557187605) (lf 123709622509781) (lf 3359023)) (node (lf 31337759301641) (lf 12953542829) (lf 106390194929471083827036192) (lf 3342685)) (node (lf 1482915) (lf 15638143177) (lf 15772442795) (lf 123154966773776)) (node (lf 3020251149) (lf 63228026183699) (lf 13872528070710125199448) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 128655075131446) (lf 2617319431) (lf 2617319431)) (lf 792729753094504590) (lf 5704933397) (lf 25636634718)) (node (node (lf 792713258540826760) (lf 133056611369066) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617327796375) (lf 120410684874907) (lf 3350935)) (node (lf 12550627475) (lf 11806492703664302850080) (lf 1876195) (lf 3457387)) (node (lf 100616656707719) (lf 7315628109) (lf 8657903697) (lf 15704342552))) (node (node (node (lf 40133852274697) (lf 119859653066816) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783057) (lf 12617996333166656897046) (lf 3482023)) (node (lf 10403111059) (lf 66524279136281) (lf 15101305051) (lf 3342663)) (node (lf 10403111055) (lf 125358554317000) (lf 15504007367) (lf 3309941)) (node (lf 12416589993) (lf 6375923727) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 119861129461846) (lf 13624270987) (lf 13624270987)) (lf 100617462112403) (lf 66526963769431) (lf 3522845)) (node (lf 47832446984211) (lf 1531963) (lf 6376087639) (lf 3473751)) (node (lf 53330676293649) (lf 5973286983) (lf 1117020815994978472) (lf 3506559)) (node (lf 90068884478223274941366282) (lf 6510223433) (lf 136905641320661) (lf 15033720928))) (node (node (node (lf 25839664226311) (lf 15369764960) (lf 25839664226311) (lf 25839664226311)) (lf 1482931) (lf 136903762043081) (lf 3506479)) (node (lf 84628054252200188107210772) (lf 1532077) (lf 15101296848) (lf 3473761)) (node (lf 1482925) (lf 6107537483) (lf 7315742797) (lf 133050571571216)) (node (lf 1450157) (lf 120410953392339) (lf 136905641238745) (lf 123156980039726)))) (node (node (node (node (lf 4764917767) (lf 12482797626) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 14832804051) (lf 1056865)) (node (lf 936845489248256136) (lf 828762948696850582) (lf 120410617757850) (lf 3473729)) (node (lf 14698373275) (lf 614467) (lf 1892455) (lf 3285391)) (node (lf 127005875298439) (lf 15906480331) (lf 1657395038865129552) (lf 95667980976156))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (lf 797232803100295312) (lf 119311441649815) (lf 3375377)) (node (lf 14161240211) (lf 66524816023577) (lf 14832853149) (lf 3375437)) (node (lf 1261710) (lf 6912925767) (lf 1908841) (lf 3424633)) (node (lf 15637881001) (lf 1504253957957533710) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 7453250302387237781643) (lf 126458199326806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213631667) (lf 66526963769429) (lf 3309861)) (node (lf 118209782145171) (lf 172627285327898) (lf 53332555800657) (lf 3211609)) (node (lf 811043) (lf 99135754527527676485877768) (lf 1630362445917470794) (lf 10939924496)) (node (lf 102816082649227) (lf 123159329734856) (lf 16712114389) (lf 15704342563))) (node (node (node (lf 3154239495) (lf 136354475212896) (lf 3154239495) (lf 3154239495)) (lf 1482901) (lf 1117012018962530504) (lf 3359031)) (node (lf 50029725442067) (lf 12953428125) (lf 63229100089443) (lf 3162467)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 15906726093) (lf 1335320)) (node (lf 1941677) (lf 133605361377491) (lf 136905574121688) (lf 128654538260526))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 981902380739747986) (lf 1121530463204868280)) (node (node (lf 11745222795) (lf 16241279077) (lf 11745222795) (lf 11745222795)) (lf 30239992635415) (lf 52232909905947) (lf 3522871)) (node (lf 50031738707979) (lf 864793395117523100) (lf 1053968771944571042) (lf 3424615)) (node (lf 56628540203047) (lf 119860459298954) (lf 1892527) (lf 548888))) (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 4362477613) (lf 16443482325) (lf 3195139)) (node (lf 3422740499) (lf 31339772813337) (lf 51133398294557) (lf 3195205)) (node (lf 51129505521691) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3506545)) (node (lf 3288670247) (lf 15906611405) (lf 64329148555347) (lf 117658213859356))) (node (node (node (lf 5033385995) (lf 14630469699) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 118761685827734) (lf 3375385)) (node (lf 116560313360530) (lf 136902151184567) (lf 15101304989) (lf 3490127)) (node (lf 53328528777241) (lf 127008023060679) (lf 8121032777) (lf 3219847)) (node (lf 58827026571307) (lf 5436448785) (lf 2007157) (lf 12886237248))) (node (node (node (lf 86321394720907) (lf 14630559834) (lf 86321394720907) (lf 86321394720907)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3195179)) (node (lf 963870385950048390) (lf 102816351084699) (lf 106389051217826615441096736) (lf 3490139)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 15906726091) (lf 9664225296)) (node (lf 8633913990596238000266) (lf 63228026216531) (lf 66528306077753) (lf 16644333688)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 5973385299) (lf 1941725)) (node (node (lf 82209907429036952849072140) (lf 128658296356966) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3473723)) (node (lf 12550643867) (lf 1441222253865271344) (lf 860261) (lf 3309929)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 7315726385) (lf 827416))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 97318524526737) (lf 48934106488855) (lf 3350935)) (node (lf 5570453523) (lf 66524816023607) (lf 12839352759550854397980) (lf 3342661)) (node (lf 10478164982626875817996) (lf 1745101) (lf 15638257891) (lf 3424627)) (node (lf 11879653543) (lf 5436432399) (lf 1666395641519816754) (lf 15369207836))) (node (node (node (lf 13624254603) (lf 15704342595) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3375389)) (node (lf 30238247673863) (lf 864792845495992488) (lf 6510338139) (lf 3359063)) (node (lf 35736342700049) (lf 117661167575174) (lf 136904835915945) (lf 3408255)) (node (lf 58827026554891) (lf 6510223377) (lf 13724904574675183108148) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852171315) (lf 136903762043093) (lf 3408175)) (node (lf 48932092846103) (lf 12953542813) (lf 123709890961617) (lf 3318163)) (node (lf 1417385) (lf 14564270217) (lf 15772246187) (lf 15369109520)) (node (lf 7315234859) (lf 102157552558725185994768402) (lf 13872528070710125199416) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 6241853525) (lf 1056889)) (node (node (lf 936828446616682632) (lf 136355146301546) (lf 936828446616682632) (lf 936828446616682632)) (lf 828762948696850582) (lf 120960977617098) (lf 3375425)) (node (lf 14698111123) (lf 12953526449) (lf 1908965) (lf 3178861)) (node (lf 127005875314855) (lf 100344827939109294114947084) (lf 8657903665) (lf 16241279000))) (node (node (node (lf 92918464454791) (lf 123158187999296) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766673) (lf 12617996333166656798742) (lf 3514795)) (node (lf 12013723795) (lf 35737953542169) (lf 123709890977949) (lf 3375433)) (node (lf 10335993998) (lf 1630279) (lf 15504007335) (lf 3342709)) (node (lf 11879653513) (lf 1504253957957566534) (lf 134706483716275) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 123159664394326) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 53332287348761) (lf 3178789)) (node (lf 47832446984199) (lf 32439015923739) (lf 778331) (lf 3490135)) (node (lf 319523) (lf 5973352521) (lf 1925227) (lf 3539327)) (node (lf 90068884532266470469812234) (lf 6510223377) (lf 136905641320629) (lf 1876131))) (node (node (node (lf 1140973575) (lf 126458870415456) (lf 1140973575) (lf 1140973575)) (lf 16443154611) (lf 136904298930389) (lf 3522863)) (node (lf 84628054252200188107210760) (lf 1532061) (lf 15101264080) (lf 3490145)) (node (lf 1876141) (lf 7181393995) (lf 7315742765) (lf 136349106503696)) (node (lf 11879686285) (lf 133605092925651) (lf 136905641238713) (lf 11677769774)))) (node (node (node (node (lf 4765048839) (lf 117660227125306) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 16443416787) (lf 1056833)) (node (lf 936845489248239752) (lf 101167352037526) (lf 1810525) (lf 3506497)) (node (lf 120409073868947) (lf 680003) (lf 57731273482311) (lf 3375473)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 1657384043480219696) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 128655746220096) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 118211661586583) (lf 3457297)) (node (lf 14161436819) (lf 66524279021593) (lf 15101305045) (lf 3359055)) (node (lf 1228942) (lf 5839052807) (lf 8121032807) (lf 3449251)) (node (lf 15637749897) (lf 1504253957554880526) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 15944059559947) (lf 128657222615126) (lf 15944059559947) (lf 15944059559947)) (lf 133602945163411) (lf 53332287332377) (lf 3326245)) (node (lf 12282159239) (lf 1414162721943142426) (lf 53332555800609) (lf 3359067)) (node (lf 1368227) (lf 14027399367) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 129205167055019) (lf 114912656949392) (lf 16712114357) (lf 15704809578))) (node (node (node (lf 9731956875) (lf 15435874405) (lf 9731956875) (lf 9731956875)) (lf 2007221) (lf 1117015867454554312) (lf 3408183)) (node (lf 32437539397643) (lf 1581229) (lf 106993846205060452603936802) (lf 3228003)) (node (lf 30239724216359) (lf 129207314784459) (lf 15906726061) (lf 11677319192)) (node (lf 1433647) (lf 120410953375891) (lf 136905574121656) (lf 133052584837166))))) (node (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 16443613405)) (node (node (lf 11745222791) (lf 16242221170) (lf 11745222791) (lf 11745222791)) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3359035)) (node (lf 10404224881745549475850) (lf 1581121) (lf 1089997568963535010) (lf 3457383)) (node (lf 56628003266567) (lf 128656552321162) (lf 15705358510) (lf 14362001432))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 4362477609) (lf 1761367) (lf 3227907)) (node (lf 5570224147) (lf 66524279136309) (lf 51133398229021) (lf 3227973)) (node (lf 15944730714125) (lf 1679561) (lf 1612345848116297766) (lf 3539313)) (node (lf 7046766631) (lf 14832738445) (lf 64329148424243) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 15033172035) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 118211594469526) (lf 3424537)) (node (lf 1237015) (lf 136901614297257) (lf 14832803997) (lf 3539279)) (node (lf 35736342732817) (lf 118210990497927) (lf 8121032745) (lf 3416479)) (node (lf 58827831877675) (lf 6510223433) (lf 66528306159701) (lf 548899))) (node (node (node (lf 95117487743115) (lf 15369715802) (lf 95117487743115) (lf 95117487743115)) (lf 1482805) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 31338296188951) (lf 102816283967642) (lf 106390194929471084095537184) (lf 3539291)) (node (lf 1384611) (lf 15638077641) (lf 130307900334283) (lf 117657408552976)) (node (lf 1417261) (lf 50033618214931) (lf 66528305946681) (lf 100067235512366)))) (node (node (node (node (lf 89070240874630) (lf 15369420854) (lf 89070240874630) (lf 89070240874630)) (lf 11745452175) (lf 6241820755) (lf 16376496348)) (node (node (lf 82209907429036952849072136) (lf 133056342933606) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107957911) (lf 121510733439179) (lf 3506491)) (node (lf 14698127515) (lf 1441222253865271328) (lf 893029) (lf 3359083)) (node (lf 100617059377319) (lf 6241787981) (lf 8657936465) (lf 1875992))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783081) (lf 47834326425623) (lf 3416479)) (node (lf 82814444134824463330082835) (lf 31339772715033) (lf 123709890978005) (lf 3211591)) (node (lf 14832345229) (lf 1876173) (lf 15638257863) (lf 3178869)) (node (lf 12416524455) (lf 5436399631) (lf 1666395641519685682) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 16241279043) (lf 10403045515) (lf 10403045515)) (lf 92487031319405306755432466) (lf 48934106603545) (lf 3391773)) (node (lf 47830433718279) (lf 1116994424628740264) (lf 6510338135) (lf 3408215)) (node (lf 53328528744465) (lf 126457260597382) (lf 136904835670185) (lf 3441023)) (node (lf 58827831861259) (lf 663569) (lf 13724918087123332661300) (lf 14631067738))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 123709622509769) (lf 3440943)) (node (lf 31337759285257) (lf 1581243) (lf 123709823844560) (lf 3375457)) (node (lf 1482921) (lf 15638012041) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 13872528070710125068344) (lf 117659421818926)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 26941189365777) (lf 7852499029) (lf 8658034785)) (node (node (lf 7674638247921714299016) (lf 136355683172466) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135846) (lf 120960977617050) (lf 3408193)) (node (lf 12550627467) (lf 12953518256) (lf 1941733) (lf 3244397)) (node (lf 100617059360903) (lf 14027432139) (lf 7047094321) (lf 16643981336))) (node (node (node (lf 110512261177481) (lf 12885729344) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 12617996332616565440534) (lf 3547567)) (node (lf 14161207443) (lf 66524816023605) (lf 14832853205) (lf 3162443)) (node (lf 10335993998) (lf 5839069255) (lf 15503777959) (lf 3252619)) (node (lf 15637815465) (lf 1504246260973486094) (lf 134706483585203) (lf 11677319203))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 48934106505241) (lf 3227941)) (node (lf 12282159251) (lf 172627285393450) (lf 778327) (lf 3539287)) (node (lf 352291) (lf 7047094345) (lf 59930565173323) (lf 9663873040)) (node (lf 102816082665643) (lf 123709085556881) (lf 16443662549) (lf 15435874339))) (node (node (node (lf 3154255887) (lf 128657893703776) (lf 3154255887) (lf 3154255887)) (lf 1515701) (lf 136904298930377) (lf 3162419)) (node (lf 1269787) (lf 12953493661) (lf 123709823844560) (lf 3514795)) (node (lf 1876149) (lf 6107521035) (lf 7315497005) (lf 10469212184)) (node (lf 15906250925) (lf 118211795902611) (lf 136905641107641) (lf 15369355310)))) (node (node (node (node (lf 10134560903) (lf 119859250413626) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 14832836821) (lf 8657838145)) (node (lf 1204243) (lf 100617260679318) (lf 53332555817045) (lf 3522881)) (node (lf 120409073868939) (lf 811075) (lf 57731273482279) (lf 3441009)) (node (lf 8486285992611741450374) (lf 14832771277) (lf 1657395038864932912) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 133053792796736) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 118761685926086) (lf 3490065)) (node (lf 15944596496403) (lf 106115288719541) (lf 123709890928797) (lf 3408207)) (node (lf 10335993998) (lf 6912794631) (lf 7047274569) (lf 3473785)) (node (lf 8560118009301034123400) (lf 1712209) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 24740957888523) (lf 133055269191766) (lf 24740957888523) (lf 24740957888523)) (lf 133603213598867) (lf 66526426865689) (lf 3211559)) (node (lf 14429642887) (lf 12550824107) (lf 53332555735073) (lf 3391835)) (node (lf 1400995) (lf 14564270279) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 129205167022219) (lf 1728595) (lf 9150688575524852891828) (lf 16241279011))) (node (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 1499191) (lf 1794139) (lf 3424567)) (node (lf 50029725442059) (lf 1581213) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 56628003282983) (lf 120410282221707) (lf 1067481769849749676) (lf 12214255640)) (node (lf 25841409253391) (lf 133605092909203) (lf 136905573990584) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca44cc3fb087d 0x15e244dc76b0446 0x8a43f5489d8a1e 0x8843b1489f8446) (w 0xed244fc89f0eba 0x1492450c3cb09a2 0x149a451c319063e 0xcca452c15502b6)) (q (w 0xcd421f48a786ca 0x22ae44f85a09153 0x19ba456c74b0e05 0x21ea457c7050e7a) (w 0x1e42458c8750a7a 0x1d2c34a48b388ca 0x1a7e31b869e916b 0x22ce44888b310e9))) (q (q (w 0x1a6445bc73d0e75 0x1cec39e871e9173 0x22f611483129177 0x1fe245fc74b0cd5) (w 0x1cf437848c18a7a 0x231627588c38e76 0x184a463c53d0bd5 0x1ce2464c6390e92)) (q (w 0x1d2c3a448cb8e96 0x233e30986ef119b 0x22b439c48d189d6 0x234e29e88c70a4a) (w 0x1c1a343c74b0d0d 0x235e29588d58c66 0x1ce246cc1af0531 0x236e30988cd919a)))) (q (q (q (w 0x22d433548dd918e 0x232e465867a91bf 0xa62470c4650f0d 0xe5c45348e38542) (w 0x239e3a5871c91cb 0x184c2d088e98e92 0x1a9c39b871691d7 0x18fa476c3250af2)) (q (w 0x614100463f8dee 0x23c615d879091df 0x1e2a479c8bf0e39 0x88418948f588b2) (w 0x23e63a9861291ef 0x80a455c53d1155 0x17a42d048fb8396 0x1c7418984eb0bd3))) (q (q (w 0x3a47ec6950dde 0x19da47fc16104be 0x59412686550e86 0x19de070813e849b) (w 0x1112480c2ad050d 0x1c0a481c35d06ca 0x241e2cd890591ce 0x982484c5370889)) (q (w 0x1a1c34a490b84e2 0x20cc2598834921b 0x13cc20c88e4921f 0x244624c849709e2) (w 0x2062489c5d10b7d 0x3a48ac2ff05ea 0x21400749178f96 0x246e37b86f49233))))) (q (q (q (q (w 0x1c8c361491d8d3a 0x248616a828c923f 0x19cc362c6f70d89 0x2496318867e9247) (w 0x1bbc493c74b0db9 0x18d631a868e9253 0x1b92495c7470d11 0x187c41046358c6a)) (q (w 0x1f3c007492d9032 0x24be3e2800e8f9f 0x3a498c7d3001d 0x42408587c18f82) (w 0x1d3e3a786129267 0x130449ac4bd0665 0x135426b8852926f 0x24ee25989109273))) (q (q (w 0x81449ec6330ce1 0x5dc182493f8d36 0x135c42a494182ea 0xa84145494389a2) (w 0xccc3ea800e928b 0x45408c800e928f 0x135c3e588531293 0x1d2c33d494b89aa)) (q (w 0x253645c85ee8cf7 0xa2c4a7c67b0d29 0x145c28c860e92a3 0x13cc24a88e512a7) (w 0x1cf436849558966 0x255e3a586cc8da3 0x177c4acc3a10c1d 0x18dc393495b8666)))) (q (q (q (w 0x1ef4007495d8b42 0x257e39187508f7b 0x814338c6130ce2 0x258e31b867492c3) (w 0x1b443604965840a 0x201c156886092cf 0x12e419949699062 0x201c229881692d7)) (q (w 0x255c377496d9016 0x20d4156887a92df 0x8ac0bc49719016 0x21643e5817892e7) (w 0x25d635183248f97 0x18b60b2862d0cb9 0x17fa32ec0850275 0x8bc4b949778ba2))) (q (q (w 0x25e628c85bc92e7 0x144173497b8a26 0x25fe48e831092fb 0xa7a4c0c11b027d) (w 0x1f3a4c1c15d02c2 0x261608d81170226 0x45c4c3c085027d 0x45c089800e9313)) (q (w 0x13c05c800e9317 0x38409e81390532 0x263e495867c931b 0x264e146899185b2) (w 0x24624cac5d10b79 0x246609c813b01b2 0x4e24cbc93f0621 0x266e06b8999822a)))))) (q (q (q (q (q (w 0x1bbc4cec74b0d79 0x26863a386de933f 0x1c1429449a38d9e 0x269e2e885fa934b) (w 0x26a630a861d1081 0x21ea4d2c6311349 0x21024d5c6150c36 0x21ea4d6c8350c2e)) (q (w 0x26b64d6861f0c32 0x1f4c43982fd02f1 0x5740b082968fa7 0x8241398296935f) (w 0x1b02104c9af12e6 0xf9443449738e7a 0x1d224d8c88f135f 0x1d263098311116a))) (q (q (w 0x26ce41983e5107d 0x16824dac53d0a51 0x1ee40074905920a 0x26e64c1800e936f) (w 0x16ea4ddc4fb10ed 0x110a4dec5130a32 0x5740cf43f787ee 0x26fe37b8752833f)) (q (w 0x270628a85190bf9 0x1ffa4e1c6330e41 0x1c3a4e2c7ef08a6 0x87c18949c78e96) (w 0x87c49f83129393 0x1cf439649cb8c22 0x1ca24e6c68b0e5b 0xe641c349cf8e96)))) (q (q (q (w 0x21a24e8c4970936 0x19f24e9c809030a 0x1ce42f849d58e8e 0x37c06c800e93af) (w 0x276e0a8878693b3 0x277617381f103c5 0x18824efc4d510c5 0x432a89e18e86)) (q (w 0x7140e689e382ca 0x279e2e385ee93cb 0x1caa4f4c4650bdd 0x72c103472b8e8e) (w 0x27b615d878a93d7 0x27be44a82ad1079 0xc424f8c2ab0f0d 0x24f9c20311be))) (q (q (w 0x4ea310c6230c42 0x4544984623821e 0xa2c46585f093eb 0x1a243a3866c9197) (w 0x27e615d878693ef 0x1e5a4fdc9f1061d 0xb6a4fec2ab055a 0x72c3ff490d921a)) (q (w 0xab43f549ff905a 0x134443c4a018fce 0x2816268880a9407 0xb724efc4d113bd) (w 0x18dc3484a07848e 0x1a4615989e88c6f 0x141a4f4c1850a55 0x2082283c1630a26))))) (q (q (q (q (w 0x282611e824705ce 0x275a505c8f30409 0x88c2d049d78a7a 0x14f42f84a0d87aa) (w 0x28462e285ac941f 0x1a6a473c8e70d79 0x171430746338c66 0x18ce31987209427)) (q (w 0x16c2390c2b30f0d 0x14409d4a15848e 0xaac3c54a1780aa 0x25ae25b896a9433) (w 0x252424d4a1b892a 0x287e05b8138943b 0x284a510c94f0511 0x125a511c5ab0ae2))) (q (q (w 0x1c8c3894a25823a 0x28a612382d8944f 0x24c2388c7470e21 0x27e41874a2b89a2) (w 0x28be31b82d6945b 0xa1a518c11b05cd 0x134443a4a33830a 0x1b263a186c8946b)) (q (w 0x1d0c35b4a378d46 0xb9c0af89dc8d6f 0x22f630888bc93bb 0x24ba51cc611141d) (w 0x125424c80bb0232 0x28f626b88309477 0x21024abc9570e39 0xd7c1a74a3f8566)))) (q (q (q (w 0x290e22384431483 0x20cc07089490271 0x23942794a4589aa 0x2926249813e948f) (w 0x292e01480250279 0x2912526c3fb0935 0x29165258a3d0f8a 0x67a525c73d0e09)) (q (w 0x12c419948d991b2 0x29462588494949f 0x294e014802d088d 0x287252ac41f0665) (w 0x1f1426a883314a6 0xb42224a1d947a 0x296626a883294af 0x296e50e8a3d07e6))) (q (q (w 0x135441984b31475 0x297e4c8828694bb 0x3dc08d8819048e 0xccc15984b10932) (w 0x11c423787831082 0x2914401817b1072 0x20cc1fd883f14b6 0x111451e8a1d09aa)) (q (w 0x28f452e8029005a 0x29162688834943b 0x243c2774a1d943a 0xd7426884d5106a) (w 0xb429b834f06be 0x29761cc849694b7 0x28f41fe80d9088d 0x29860078a5914b6))))))) (q (q (q (q (q (q (w 0x2982531c115027d 0x123c4884a618f8a 0x20d4419846f087e 0x296c41c84d109aa) (w 0x28f450e8a6100ae 0xfcc235843e94cb 0x1354419837f0666 0x299452d8a3d1072)) (q (w 0x287453084d1106a 0x945248a5294b7 0x296c26a88330052 0xcca50eca3d143a) (w 0x10842784a498842 0x296e02b838694a7 0x2986235846f0665 0x124c41a88310886))) (q (q (w 0x20e41c284d109ae 0xa744014a6580ae 0x20d2533c2a10566 0xe5c1cc84d109e6) (w 0xcca532c13f14ca 0x275436f4a6988ee 0x27560b682d08dbf 0x111420c848f148d)) (q (w 0x134441a8839088e 0x135c41884d51066 0x110c52e8a6094d7 0x9c4a4800f07fa) (w 0x14c3e2883914d6 0x20cc268883514ca 0x299626b883109aa 0x29ae41c8a6109e1)))) (q (q (q (w 0x141a536c1cb1031 0x20f4537c56f0b02 0x17ba538c1c10396 0x19ac31c87391426) (w 0x1fac44f8a710406 0x46c0438a671032 0x287430884991476 0xe841eb806f14ca)) (q (w 0x11241fd813d09e6 0x111423888410f06 0x28f4532849514d6 0x29842224a3b948a) (w 0x28ee51d8a5894cf 0x20d441984b114cd 0x28ec41c84d109aa 0x13644874a3b947a))) (q (q (w 0x29ae139830494cf 0x1252533ca6709e5 0x12bc5274a7194ca 0x1d064b2874094e7) (w 0x110c53ac0bb0271 0x299e26a8a6694ef 0xc140f981f10425 0x28742c3860f04fa)) (q (w 0x15bc0f881e094f3 0xccc1d08a790b06 0x29c41fd83f30a0e 0x46c08780270692) (w 0x1f1441c81191292 0x28ec533835d14ca 0x135c41884d51066 0x299426a88330932))))) (q (q (q (q (w 0xccc2578a5894cb 0x299c1ae8a65073e 0x28ee5228a3b1072 0x299641d84fb1079) (w 0x2912533c98f0511 0x15c4ec4a718966 0x1f141fd8495092e 0x276253cca711476)) (q (w 0x29f651d8a7b8f8a 0x125253fca71092d 0x29c453e8a7f00ae 0x17740d982cc94fb) (w 0x15c4420860f0c06 0x18442d0859f0a7a 0x288c2ad4a7f842a 0x18e438787291447))) (q (q (w 0x161c1098a7f0e3a 0x20ec27d83bf143a 0x28741b38539107a 0xccc28480e109de) (w 0xdfc02c80530702 0x20e408c849906e2 0x20fc5388a450f8a 0x10e421e83df14f2)) (q (w 0x276453e83f31476 0x17ea21eca3b0f8a 0x180a387c53b0b8a 0xb32394c2a10a76) (w 0x6ec2a847c584e2 0x180a50ec5fb0bfe 0x10f452c4a3b836e 0x1d0451c443d947a)))) (q (q (q (w 0x257433a4741830a 0x257646c829e8ceb 0x28e606b81390172 0xc5a3bdc77b001d) (w 0x13543e74a3d842a 0x219a52cc0d9148b 0x1a2416d4a7189aa 0x72c101866d0c5e)) (q (w 0x21a42c0886b0c5f 0x135403b82230e82 0x170c4ad4a798566 0x1414307827d04c2) (w 0x29e43f885850b06 0x1e2440f876910de 0xccc1d084d51012 0x281c1238a6694f3))) (q (q (w 0x29f613b831694cf 0x29fe0b781730476 0x29e2540c71f0b41 0x29c400580f71316) (w 0x2a1638e859e9507 0x1914046812701e5 0x80c33586390c76 0xbbc53c881f0396)) (q (w 0x1d04434858110d6 0x1fc40a082b30446 0x1e243d3876910de 0x31409884d51012) (w 0x4ec48c806f14fe 0x13b41eb8a830746 0x36407080c7077e 0xccc23884490016)))))) (q (q (q (q (q (w 0x11bc52c846b14e2 0x8dc01c8094824f 0x1a8a31dc07d0132 0x1916192800113c2) (w 0x30c05f80330062 0xce0a080f301ea 0x49c351c93709e5 0x299a093ca7108de)) (q (w 0x21b440f82b30396 0x1e24437886b0fe2 0x3dc4c584d51012 0x16ec2fd807d0276) (w 0x14cc297842507ba 0xd3c19985810b0a 0x13c421f835d073e 0x384063812709ea))) (q (q (w 0x49e52c8a710016 0x14123a0c27304c1 0x278a48cc5850b06 0x60c4c5c23f048a) (w 0xa2c14481a70aea 0x1c7433f85a10b3e 0x19ac33786390c62 0x69e30881cb0406)) (q (w 0x14f40c289050a4d 0x69c435858110d2 0x24643f880770446 0x207c3a085bd09f2) (w 0x1f3443288450c22 0xacc30584d51012 0x69e26a87891012 0x1da2318c4d510dd)))) (q (q (q (w 0x18c417784d5034e 0xccc1ec8367134e 0xefc20d839f0812 0x49c21c84f509e2) (w 0x2964005803b14e2 0x49e06380e101b2 0x110c0d3c41b09e1 0x19ae53083330c73)) (q (w 0x2ec0b3c167001d 0xc5c2238277059e 0x2242c2820b069e 0x240c538866b07ae) (w 0x29c449b466b809e 0x13d423784f30cff 0x49c09e81390cd6 0x14dc108819e8cd7))) (q (q (w 0x2e41618447053e 0x26e44c1898d0176 0x241609e8139009e 0x11c422180bb1489) (w 0x4e402789050cd6 0x256a093c127027a 0x13cc278836508e2 0x2524248816b0faa)) (q (w 0x13c2335c3f307f6 0x4e421c89058966 0x4ea335c1270cd6 0x4641ee898380fa) (w 0x10fc06c835d128e 0x12c4257844309ea 0x4ec02989d8931b 0x1f544a4849b0272))))) (q (q (q (q (w 0x19ac258898d14c2 0x11ac4a347d5824e 0xe5c02b811506ca 0x125424b84f309e2) (w 0x49e093866b0faa 0x256a335c95314c1 0x13cc335832f14fe 0x106409c83fb0922)) (q (w 0x2022335c46f08e2 0x13543c447d589aa 0x256e27c85bc928f 0xc17f82ef0241) (w 0x204223866b0272 0x9c2228005010e 0x49e09380df027a 0x13c2335c25b053d))) (q (q (w 0x11ec4c6c4f5073e 0x183a4f0c327065a 0x296619984210afe 0x4f2533c2a1052d) (w 0x24e253cc13b0166 0x135c42c4a83824e 0x2a262598496950f 0x2a0c08a8139016e)) (q (w 0x13cc47284f09517 0x2a3e26b8916951b 0xc5a548c25b05cd 0x160442d4a9383e6) (w 0x13c254bc85d152b 0x12cc54cc4f306ca 0x183a54eca831537 0x17444f04a9f8842)))) (q (q (q (w 0xe844aa860f080e 0x245c04083dd065a 0x13c4488811909ae 0x2a2c54184b309e6) (w 0x2a7654e8127150e 0x183a550c4d70fdd 0x12542038aa38ba2 0xcb41d0839713c2)) (q (w 0x49c54184f31516 0xe1c2b2860e9517 0xccc20c8421092a 0x13cc27883651516) (w 0x2a0c54e813b0232 0x13d2093c127150e 0x12cc0934a8786ce 0x4043d241279506))) (q (q (w 0x144c2824a8390a6 0x5c401b83328a0b 0x2a2e2688876806f 0x39254ec4d10fe5) (w 0xd7c1a64aa5816e 0x2aa64bf84e6954f 0x1c92555c3d509d5 0xfec22147258dee)) (q (w 0x12e41be8498955b 0x2ac621285ba955f 0x2ace2a784730bf5 0x2ad62fd81bb0bfd) (w 0x2ade223835f0885 0x253e144894f0625 0x170a52eca5d0935 0x94c14c4ab984b6)))))))) (q (q (q (q (q (q (q (w 0x2aee1eb84f284a7 0x233630988cd0bdd 0x1d3255ec8cf09cd 0x184c2438abf9342) (w 0x122436f82889583 0x191236fc3e5048e 0x110a561c37306ee 0x296c24a4ac588e2)) (q (w 0x16dc2ef4a5b892e 0x25341874ac784ea 0xb542d8494d8c32 0x267c2714ac98ac2) (w 0xe2565c3cb0772 0x13aa566c02106c6 0x19124b7c43512de 0x29a2567c3e707c2))) (q (q (w 0x1c8c3714a6988ea 0xdd42b084870e26 0x119446285f08e27 0xfcc1c248c58a7a) (w 0x1c9437a4ad18666 0x2b4e12d85bc8e4b 0x2b56275899f0769 0x166a56bc0d10ef9)) (q (w 0x77c5484ad98796 0x2b761e384ea95b7 0x4d256fc46509cd 0x1404292413580fa) (w 0x26fc36a4ae18dfe 0x1d3430949bf8c26 0x128c17a879a8e9b 0x2b96232877c95c7)))) (q (q (q (w 0x1df2356c6ad0649 0x2ba63f58ae782a2 0x1c1a575c4590ef9 0x1494383c61312be) (w 0xefc277495f8a7a 0x241e483852495db 0x1b52577c5630b75 0x175c57746d58dee)) (q (w 0x108421284f095df 0x2bce1df83b495e3 0x184c16e86370ea9 0x231c45d859a95eb) (w 0x1a1245dc7f90a7a 0xa243aa86858d42 0x14c09d4af78c26 0x3441598af695f3))) (q (q (w 0x25263dc894895f7 0x2bf621f802b0885 0x22ea57fc1511579 0xa8418b48bb8796) (w 0x1d463a886129603 0x1a141464b038e46 0x2bf41a7843e960b 0xa72584c449160f)) (q (w 0x180a585c02d0056 0x15ec1994b0d858e 0x2bbe3fb8aef161f 0x2872588c3cb0b3d) (w 0x11c42774b1388e2 0xa64014819e962b 0x107450e4b17852e 0x1fdc2bd83330832))))) (q (q (q (q (w 0x255c2184b1995de 0x186c1e5833b0b36 0xccc1fa87ef138a 0x2c643ff853d0af6) (w 0x2bbc1ef85710fee 0x2c663f984cd0ff2 0x1fc43fb83f9161d 0x13ba587caef1632)) (q (w 0x13ca58cc3a50742 0x2c761d28b1b8742 0x1df2474c8e90c25 0x2c745874b1f8576) (w 0x69e20c81a6963b 0x2bbc3fb8b1d0666 0x14f42924aef961e 0x2c761618296961f))) (q (q (w 0x16f2590c0b70531 0x2bba591c5d504aa 0x1a9c1924aef8b02 0x1a243a3874c8d4f) (w 0xc5a592c2db0d13 0x233c2714b27836e 0x1744307849d1653 0x2c1c22484cd15de)) (q (w 0x1ee44ec4b2b8796 0x136454e86128f73 0x138c37a86f70ea6 0x2a7458383cb0892) (w 0x1fc41be8495093a 0x1fdc19984d91656 0x1fcc2388b068ea7 0x24dc55147538ea6)))) (q (q (q (w 0x27663fb861b0fe6 0x2942595c49d09e1 0x1bb45704a5186fa 0x456786290a7e) (w 0x10d41bb83e7002a 0x1b3445083bb0862 0x1bdc3a587090d7a 0x133c27186f50dde)) (q (w 0x15421f3c3cb0676 0x31c09e41b18362 0x1b361df84f28d7b 0x11243f883e70fe5) (w 0x287424e896b0982 0x1edc3f685d11546 0x1fe42aa85a30fea 0x1fbc3fb83330712))) (q (q (w 0xf9e57789d90ea6 0xc9237ac47d087d 0x236c2f846ab8d56 0x1cf40f78a808ea7) (w 0x22ec38a873b0af2 0x1bec2e287430bd6 0x1fb427c85010b76 0x15542d187f50f6e)) (q (w 0xf2c3fc853d0c2a 0x1cee24e860e8af3 0x17143a586ef09c6 0x185429288d30e06) (w 0xf2c26687f90a7a 0xf9c23e8b068e07 0x112446d85ea8e97 0x183c2e28b0709aa)))))) (q (q (q (q (q (w 0x1fdc577874b126e 0xf9c3ff853d0c2a 0xdf450d474b8ff2 0xcec2bc87029177) (w 0xe243fc8aef138a 0x22ec3f787f10ffe 0x27843f945798fee 0x22ec3f8874b0af2)) (q (w 0xf9e1f387f70666 0xc922bcc1ef11d9 0x107c5514703946e 0x174c57787f7143a) (w 0x1b9637b86e48e97 0x126a3a5c74b07cd 0x22d436e48bb823e 0x22d62eb83e68dbb))) (q (q (w 0x1fe2469c95f0ff1 0x107c30748ed91ba 0x286e57788b507ce 0x1fe43f7833b12bd) (w 0x257e2dd84f90ffe 0x257a51bc3cb09c5 0x286c45a874b160e 0x2a842358b06916b)) (q (w 0x22d61f388b5153a 0x4e24afcb1f0fd5 0x1a2416c4a1b8172 0x1c164b987048d13) (w 0x175c4b9c4bd0c1d 0x2a7630b87f31503 0x22d2467c8cf09d1 0xf9c3a587ff153a)))) (q (q (q (w 0x2c0c36143e795de 0x184c55f84888d87 0x13d245ac1010e97 0x1f9a54ec4f3083e) (w 0x24dc3074abf95ae 0x2b8619d88d295af 0x2282581c33b0769 0x16041f34b2d8676)) (q (w 0x29d20d3c1a707cf 0x2cbe2028a75816e 0x4f2598c0f70271 0x1112599c139009e) (w 0x26fc2184b3581be 0x1fdc2d98ad6966f 0x2a3259cc3e715de 0xe7c27a4b3b8732))) (q (q (w 0x2cfe044813e967b 0x69e1f381a7165d 0x2ce45778b3b0add 0xf9c0d383f50666) (w 0xb940904b2f8fee 0x2cf421c8b330272 0xfd419984c307fe 0x263419942e58fee)) (q (w 0x69c3fb83f51677 0x23b43ff4b3d87ce 0x2cf45a0c44908e2 0x2ce417285bd0b8a) (w 0xf9c0d387f109aa 0x16dc56b42e5965e 0xcd41dd4b2f8fee 0x2d0e1558312967b))))) (q (q (q (q (w 0x16f42e28b4109e1 0x13540d382e5165e 0x2ce41f38aef0fe2 0x26342248b36834f) (w 0x1fbc55083330676 0x1fdc0d383fb07f2 0x69e3fc83e707be 0x2764172c6150ffd)) (q (w 0x69e57781a707cf 0x14124ecc2c50bfd 0x584132450582c6 0x6760ae819c84cb) (w 0x14222efc5190bbd 0x584131450982c6 0x7860af81e084c7 0x78a0f2c15f03c9))) (q (q (w 0x5740d041e382be 0x9860b082608343 0x15422bfc5170afd 0x14542a945518a2a) (w 0x242e0b0890a8aa7 0x2462597c307113d 0x1464563491982c6 0x74e0ab81d2958f)) (q (w 0x1732463c615118d 0xc641a145cd8a22 0xdee18d837a8687 0x15220eac15703a9) (w 0x14442e745498a1a 0x93e0ac824e8b9f 0xfc20c5c1550315 0xc741f643f1863a)))) (q (q (q (w 0xfbe18e83ee87db 0x6320e8c15703a1 0x56c27f418d82aa 0x13f60ad84fc89ff) (w 0x1a42280c15b0a01 0x5843a046918c2e 0x2aae30d8aaa8e83 0x2b2a126c1590499)) (q (w 0x55c4f24acb8c36 0x25be267896e93cb 0x2aa2561c31b1585 0x134456a4aa98c3e) (w 0x2b3e18e8ace95ab 0x23f2462c6171189 0x18a400048fd8c32 0x18ae31580008c53))) (q (q (w 0x2312c6250001 0x190c05740018c4e 0x189e32a8164815f 0x592321c65702c9) (w 0x196c0b246558cb2 0x195e352832482cb 0xd6a192c6a90649 0x1aec1ca435b8d6a)) (q (w 0x184e3aa8612872b 0x191a327c7470c9d 0x1c8c31e46478e7a 0x192637b86488c7b) (w 0x1902328c6f70ca1 0x1a8432946418d42 0x2be35080ae8ca7 0x198a32cc7430df5))))))) (q (q (q (q (q (q (w 0x1d14332465b8e86 0x18963a286248cc7 0x1bf232bc7450cad 0x1cdc00046658e6e) (w 0x190e39b86428003 0x1952350c7370d4d 0x1c6c19246558e36 0x1a9637686b0864b)) (q (w 0x1aaa314c6ed0c51 0x1a4c33046a78dda 0x18ae349862a8cc3 0x3a0aec15d001d) (w 0x58c007416b82d6 0x57e0af800e82c7 0x3a0b0c161001d 0x1f64007416982d2))) (q (q (w 0x1aa63f0800e8d27 0x3a355c799001d 0x1f7400746b18fca 0x3e3ad800e8d6b) (w 0x5e2003c00702f1 0x340bc400b8016 0x5e618f84fe801b 0x140227ec31f09f9)) (q (w 0x142c0bc44ff863e 0x13f628584fc82f3 0x142227fc50b09fd 0x144c48c45018a26) (w 0x1aee20e8ac68a13 0x822376c3a10afd 0x13445654209862a 0x1bee30a88aa8def)))) (q (q (q (w 0x1f9a36fc4d30dbd 0xf5c37d429b8536 0x16040d346fd877e 0x1c6e1ba8b02834f) (w 0x1afa391c41909e1 0xa3c48547379342 0x1d0e05e85bc8e7b 0x161a3a2c025053d)) (q (w 0x1c0b04747834e 0x1d0c20247558016 0x127427947438b76 0x1e6646489d68eb7) (w 0x1d323ecc4d50fe1 0xdd456047dd9342 0x4e401180e48fc3 0x2dc4ae47e58276))) (q (q (w 0x2ec4ee48ab800a 0x232434a49198012 0xc44319859e93af 0x19e631486789583) (w 0x46c563c37f0931 0x2c0e1d083e69597 0x170a558c41b1561 0x4ea20ec5bd083a)) (q (w 0x2ce60378b3781ee 0x247c37283b90916 0x2d061ba875111f2 0x7425a2c2fd14b1) (w 0x15c44b94b478206 0x13e43a88a270ab6 0x296c3f88a5306ea 0x1fdc19984bd0ff6))))) (q (q (q (q (w 0x2bc42dd4a53834e 0x294e3fb833314a6 0x25d43348b470c41 0xcdc0f683930d4e) (w 0x121c246803f067a 0xee41da855b0ac2 0x23e448f8a270dca 0x1edc3f687f50ea2)) (q (w 0x1c8c5294af186ea 0x1c8e3fb8333097a 0x25cc529c1fb0afd 0xfd452d87f092e7) (w 0x12f43918aa109aa 0x1c8e3fb8333034e 0x2a9c013802b0279 0x2d2619b8644968f))) (q (q (w 0x42c09d80490261 0x37406b81629697 0x2d3e4c68722969b 0x10125a8c9d70625) (w 0xcb423d4b53816e 0x13e42e14b558e46 0x2c413d80c496af 0xee213dc1390262)) (q (w 0x130c55d46c38d86 0x2d6e02881e296b3 0x9325a7cb55169d 0x22e42f841a98352) (w 0x1c4db4b558626 0x16fa5aec00b001a 0x2d8611e8b5f87be 0x2a8a5b1c337159d)))) (q (q (q (w 0x13045a78b1b9636 0x3842224b4f8e46 0x2d9e15988cc96cb 0x2245b4c0050241) (w 0x2dae09e81391666 0x11fc17782ff01c2 0x2dbe037813c96db 0x1a544ce80e10772)) (q (w 0x1fac44f814d0622 0x1df45b387e716da 0x17141ba898d0892 0xf5c1d0875d15ae) (w 0x69c3fd87f7077e 0x2d9e3918b4f0ffe 0x2d5a5b6c4c109e5 0x13ca5abc23d07be))) (q (q (w 0x2d9e39184c116ce 0x2d9c55183a11629 0x2d3e39184c1169e 0x122a4adc23d12b5) (w 0x35c14c4b678fba 0x8f44714b7184ba 0x9a42a3824c91c7 0x23342f58283014a)) (q (w 0x1b5446487390866 0xb6c16c81c711f2 0x24ac5758ad70b8a 0x1fdc08d87e90e9a) (w 0x69c3fd85a30fea 0x1fbc07b8b4f0fe2 0x125424c83df07f6 0x1fc425883970742)))))) (q (q (q (q (q (w 0x71e3ff8723169e 0x13ca126c5c51299 0x1c8c5a787f10962 0x43c3cd41c7838e) (w 0xe5c24a494d8286 0x12c458d81c695d7 0x71e3918b4f0fe2 0x37c58dc349088d)) (q (w 0x12541bf8115136e 0x12c455083fb14ba 0x1d1c39181c70fb2 0x175c0d38972838f) (w 0xf9a0d3c7f70666 0x13cc0e381a7074a 0x69e0e381a71606 0x1b020e3c7f71269))) (q (q (w 0xeea1f3c5ab0e5a 0x121a391c075067e 0x16043fd47478e6e 0xb241658b5c926b) (w 0x275c1874b038fee 0x2dce10a8b00969f 0x10ca5bac1c709e1 0x23042cd4b7781a2)) (q (w 0x183c5a285710b02 0xccc21088c90e3a 0xf424648c18fee 0x2b0c3108b458772) (w 0x151406580cf0c4e 0x166c2198225044e 0x1b1436a85c9061a 0x233434a871d1342)))) (q (q (q (w 0x1fd4464874d11f2 0xefc1f287b70fda 0x183c2b887eb0576 0x102c27983bf1182) (w 0x1df42108449038e 0x1fdc199846b0fde 0x2dd43ff81a70ffa 0x2de619b8ac29183)) (q (w 0x17142d54b7b867a 0x1c66353871896fb 0x10c42ad8a270da5 0xf941ba833b09f6) (w 0x2e062c087f896ff 0x12625c1c0810279 0x8540474b858236 0x3ae15080eb062e))) (q (q (w 0x7a401f801913c5 0xed42a3824b0486 0x167c16c82db0772 0x1c7431b86c50b36) (w 0x1fa4464861311f2 0x1fd430782ef0ae2 0x2d3a5c3c7b70fda 0x2e1a4a6c2bb129a)) (q (w 0xdc44a687eb0d9a 0x1df424b80f7092a 0x1fc45ba84190842 0x71c3fb83331182) (w 0x23060d387fd0ffe 0x2a824a6c0dd0279 0xccc46084f108d6 0x2b0a0e3c1c70fee))))) (q (q (q (q (w 0x1af2460c3370196 0xee421986bd80de 0x1b8c370891f0da2 0xc5c10a85a08dc3) (w 0x8ea2f2c2a10bca 0x17c20f9c31703e6 0x17ac38e87390bca 0x31c09c423b8e72)) (q (w 0x11d45ba45e581ee 0x71e3fb8333038e 0x176c550ca530c1d 0xc4c31985a096eb) (w 0x2e264c681c6970f 0x177a455c0bd1155 0x9c22345df84fa 0x177e2ef860e9717))) (q (q (w 0x175c39d8aef14a5 0x1ff459487f70666 0xfc5674aef8796 0x158445083b9067a) (w 0x1edc3fa837515e2 0x1b143a687110796 0x2bc60bc893511f2 0x151424f86a70dfe)) (q (w 0x22dc48d85eb09c6 0x1fd43f7874f11f2 0x146c1e587ff0fda 0x195c3578342971b) (w 0x22841dc85450032 0x23e445b86c50bd6 0x1fd424f83cb0e9e 0x23b428d83890fda)))) (q (q (q (w 0x1fc41ba84270ffe 0xd0c19183ee971f 0x2ac31586b30d96 0x121c2458019007a) (w 0x1bbc4ce89271142 0xdd45c784e30dee 0x2bbc1e587b70fda 0x1ffc476851b0fe2)) (q (w 0x23b45c68935084e 0x1fc457783890ffe 0x26403783b88647 0x1fac10a8b2f06ea) (w 0xe8417f859f0ff6 0x1e6c2b883a90af6 0x1c7427184a30e76 0x23e446486c51236))) (q (q (w 0xf7c21f473b8796 0x121c5c7c335171b 0xc8c2e2873a9723 0x2d72191c7f115de) (w 0x52c554473b8fee 0xfbe38183ee95df 0xa8411e82991401 0x284c46685af05fe)) (q (w 0x1b4421980c70e5a 0x18aa381c7ef0e9e 0x12340218b5d8146 0x18aa5c9c3750abe) (w 0x16c40528ac3168a 0x1c0c2b88b9309fa 0x1a9c356879b0dfe 0x1274250849f0946))))))))) (q (q (q (q (q (q (q (q (w 0x138c19d8337067a 0x1b1448d84310866 0x1b4439689a10e22 0xf2c3a7874d11f2) (w 0xf943db87ed0fea 0x2c7c46640a58fde 0x138a381c2ff0fd6 0x246c21884870756)) (q (w 0x1d3447c86d11342 0x2943f943ab8e9e 0x641a140a58ffe 0xf2c1dc88a1163f) (w 0x1fa40f482da968b 0x1fd42e48ae302ca 0x12042d541e98f6e 0xdd424184fd03d2))) (q (q (w 0x1a9c35786ff168a 0x14f42a385450cae 0x1fb43fa859b0b3e 0x18dc1e5849f0942) (w 0x1b143a7872d0c26 0x7a6464871d11f2 0x7a42b88a130e05 0x1e6c24e84270ffe)) (q (w 0x29605287f30946 0x2940f4c3cb1651 0xf941d540a58fe6 0x1fcc05283228757) (w 0xc3c3f540a58fe2 0x1e6c3ff82ff12be 0x1374309869f0946 0x6431586b28647)))) (q (q (q (w 0xee45a283eb007a 0xf2c243848b1142 0x131c26483328d67 0x228428e859a8e07) (w 0x1b1438e855b168a 0x1d3447c88c90e22 0x1fcc57280a492bf 0x107c54f40a58ffe)) (q (w 0x1232594c5df153f 0x1abc58f4b939592 0x136c32b83b9076a 0x54418744db88c2) (w 0x1ffc57281e8972b 0xf9424084da972f 0x172415b85ab119a 0x1a9c37f816509fa))) (q (q (w 0x14f42a38545044a 0x1b141e5859b0b3e 0x270c3a7872d11f2 0x136e24f84a10ea2) (w 0x2e6623f84d90149 0x2e5a5c8cb911141 0xbfc3f543238646 0x177c2b884db1737)) (q (w 0x12745cc83290b46 0x1ffc5cb84a30f36 0x136e3fa87ed0f6e 0x16842e481a502c9) (w 0x14f427d88c70a4e 0xf2c4af8b450aea 0x270c3a788b71496 0xf45ae41a58ea2))))) (q (q (q (q (w 0x6941f28433091a 0xdd445083b90032 0x1ab4357832309b6 0x128424f86570d4e) (w 0x1b945cc8351172e 0xf2c47c86c50daa 0x1ffc3db87ed0fea 0x10fc05b8408834b)) (q (w 0x2b943ff4323888a 0xee458f83b489b7 0x10d400a83bc92bf 0xdd449a4b1f867a) (w 0xf2c21387f912be 0x1fb43fa86570d5e 0x17c413785cc926b 0x24d429e88c7168b))) (q (q (w 0x2941a883250e62 0x1d3c47c88b70d8a 0x13643ff87ed0fea 0x2e5c24f84a108fe) (w 0x16ea052c4db034a 0x17aa49ac5d707ea 0x12044504b45968a 0x2bc43fc4b5d8862)) (q (w 0x1fb43fa86a70dfe 0x1b145ae83370676 0x12843a788f90da2 0x2e5c05287ef093e) (w 0x16f2052c4db034a 0xe341da41a58bb2 0x5431544db871e 0x17661dd83b50082)))) (q (q (q (w 0xcdc218843507d2 0x12b437486eb0d42 0x2bc608781368dd7 0x29c1f885d90d95) (w 0xcdc5aec431086a 0x1bc5784b97878e 0x8dc39d4af1818e 0x1d7417e831705f2)) (q (w 0x2e660a581490fd6 0xc262cf83091735 0x1e6c3758b9d8726 0x1fb43fa82a11732) (w 0x1df25cfc3cb0f6e 0x1fd43758ba1828a 0x10ca375c7b70fda 0xee42ad8af10b4a))) (q (q (w 0x12ac1c9838d0f36 0x1fc45cf88cd0dd6 0x1d34388874f0da2 0x13ac3a889c30d8a) (w 0x1bae1e588f91236 0x12b635086e90959 0x1ba65cc879b173a 0x2e663f687f50542)) (q (w 0x1fb43fa8ba10959 0x2e7e1ef85ba973b 0x156c57884f90866 0xe4c1c6879b0772) (w 0x23342e28b9d0956 0x1bac3fe8b971732 0x1fb43fc85810ff6 0x1c443a786d10f6e)))))) (q (q (q (q (q (w 0x1d444e186c50e9a 0xf2c47c891b09d6 0x1fc43ff87ef138a 0x16945ae46eb814a) (w 0xcec46388d30862 0x1edc3f686eb0a36 0x27143f780a50ffe 0x1d3c45b86d10796)) (q (w 0x12622d2c8f90d8a 0xa74500819b1292 0xdc417f82a11402 0x23340638af10772) (w 0x105c3cd843311da 0x1b142d284a9081e 0xf2c3a788f90da2 0x1fc43ff87ef138a))) (q (q (w 0xfb22d2c49d014a 0x1bae2d685ab015a 0x2a469c6ff09f9 0x1041bd48ed85ee) (w 0x1ba21bdc3bb076a 0x23342f582a10a8a 0x1d3c45b87ed0fea 0x246c27587511386)) (q (w 0x1a944af46e991f2 0x1fac11281650a7a 0x1e6c25682ff071a 0x167c2a385451742) (w 0x172450985710b36 0x1edc3f687f50dd2 0x1d444e186c5093a 0x23e448d83cb09d6)))) (q (q (q (w 0x1e6c2b883088d4b 0x102c25489e70bbe 0x168c1e584eb0d4a 0x1694213849d0ffe) (w 0x23e448d874f116e 0xc2605287511386 0xed419a87b9088d 0x125c1b880570796)) (q (w 0xc243fe83fb092a 0x169424e88f90d8a 0x2c6a052c0a50fe2 0xd7c23e430981c6) (w 0x16fc22384210b4b 0xe4c2bc46a581b6 0x14f4374c59b0b42 0x257e19a84448f73))) (q (q (w 0xe4e1c9838d0ab5 0x7a43ff8ae50149 0x27161a2843e814b 0x2924f3cba10f35) (w 0x4e2052c7ff15ca 0xe0424c4a018236 0x2bc630585be95cb 0x98a58dc3490889)) (q (w 0x2e5e1738b5d84e6 0xa225ccc3470665 0x1a541894b9d847a 0x126405d84069747) (w 0x12c41be8a51174b 0x2e414c4ba7865a 0x2b8657087f89753 0x24625d5c33b0861))))) (q (q (q (q (w 0xcec21a4919817a 0x2ebe1128164975b 0x2ec6194835d0645 0x2ece19483450645) (w 0x16ba5dacbb109e9 0x117c3be4bb787be 0x1fd40818ac30476 0xbbc3f44bb98f6e)) (q (w 0x122424387231772 0x23e446489a10d8a 0x1fc424e853d0e9a 0xe8419685de9773) (w 0x2eee54c84f3038e 0x11345dec33d1585 0x4e40638433086e 0x122424380f701f6))) (q (q (w 0x1d3c3a686d11342 0x1ffc3db87f507ca 0x11bc5da444d86a2 0x1e6c3f8844d0fde) (w 0x127449b84c50966 0x2943f987f71776 0xe1c24c444d8ffa 0xdcc38a889c870f)) (q (w 0xcec27f83b50cb2 0x11342d187ff15c2 0x2e345dc4bbb8ff2 0x16840f78bbb0fde) (w 0x1fe429e86fb0b36 0x2d043ae87fb0b02 0x13d41df83d906ba 0x1fc424e83510ffe)))) (q (q (q (w 0x11340d38a990966 0x270c48f80a50fe6 0x19840c546fb8ea2 0x1c0415e82b3019e) (w 0x13fc2f88529086a 0x1fe4570853d0676 0x168c3ff85550b02 0x22dc52586d1089a)) (q (w 0x3fc56742bd8e9e 0x2d0458f848b0786 0xaf43fd83750fc2 0x112423787ef0efa) (w 0x1b444d0891f0df6 0x1fd43a7874d0ea2 0x1e6c24e83510f6e 0x2a6425987f1098a))) (q (q (w 0x2943f9844d034e 0xaf612d8296814b 0x2cd2226c0df1635 0xe0456889b7068e) (w 0x26de1e588ce8df7 0x1adc4ba4ad1893a 0xcec1c68ae186f6 0x10541e58b2d08a2)) (q (w 0x2d061a38444966b 0x126455783fd0df5 0x16ba37dc7f7092e 0x1ae42e280010496) (w 0xeec1bd8a1d0082 0xf7c19a83471142 0x2bf425587e9088a 0x443cd811b01be))))))) (q (q (q (q (q (q (w 0x1fbc37d8949021e 0x13a42758449166a 0x1cb448f891b0796 0x1fe43a7875111f2) (w 0x1fb43fa87f70b02 0x15543f887fd0f6e 0xbfc3cd46b9814a 0x1ae457387eb1742)) (q (w 0xf2c5d084e88d73 0x1e6c37dc8f91236 0x1ae459ac49d0976 0x13a235cc7f10fe6) (w 0x1bc09d4ba18796 0xf7c1b88a229773 0xee2511c4970932 0x2eee24c83711772))) (q (q (w 0x9c41324bbf8fe2 0x66c5e0c29f053a 0x28a43f34bc381ba 0x252408a87e91786) (w 0x247c5df80f70236 0x1ff43a687511256 0xcec3f74bbf8fe2 0x5ec016852b088a)) (q (w 0x91c3f380dd053e 0x11243f482d9047a 0x13ac07b811b1292 0x24ac388891b1446) (w 0x1d3447c8a4b0e5a 0x2efc3fc84fb0e9e 0x1fc43fd87fd0796 0x2eec08789e69293)))) (q (q (q (w 0x25243a8891f0796 0x1ae635c87f10fe6 0xa844a4c4490bfd 0x1fcc59a86b89777) (w 0x1bc59e46b98fe2 0xcca59ac13f088a 0x782236c47308da 0x38c58d4b3d80aa)) (q (w 0x107c1cf88a69637 0x2e965d28494914f 0x6725dfc2770e75 0x14e401481af0522) (w 0xb042fe419d888a 0x103c35642918bba 0xd140ce8602978b 0x15ec171856e978f))) (q (q (w 0x2e925e4c37d155e 0x196c0e84bcb86e2 0x24143f84bcd8c4e 0x1cb42d54bcf8d72) (w 0x291c5d24bd18e9e 0x29a42588475148f 0x2f3c23887f10fee 0xa7a35cc6b9014a)) (q (w 0x17fa5e7c0db04b2 0x15345864bd38582 0x1df45ca87ea97ab 0x196c0e982da97af) (w 0x228438a83770906 0x1ba42cd8339113a 0xa8411286030a76 0x1fb43fa830f0622))))) (q (q (q (q (w 0x2b9c1e5849f0942 0x2b8c3f482ff0fd6 0x1fcc2aa84a30f36 0x232438e8695014a) (w 0x1d3449588f90d8a 0x74e2c087f90d72 0xdcc35683cb0bb1 0x10dc228844b0146)) (q (w 0xcec1d58489090e 0x1edc3f687f507ca 0x23e437286d50d8a 0x2ba21d5c7fd0d72) (w 0x1c62241c6031606 0xe2444e845d08c6 0x166c19981ef0efa 0x1fdc29d854f0b42))) (q (q (w 0x29438e87ed0fea 0x120c46483cb03d2 0x1bbc1e584e90e76 0x2942ee85db1192) (w 0x15441b083228907 0x1bec181879a8cb7 0x1fcc0e985550906 0x2874194865a8907)) (q (w 0x1fbc24185fb156a 0x16043fc81d30756 0x11fc05287f70fe6 0xcb40e341d38d72) (w 0xb0455f43ab8652 0x1cea241c5dd0bfe 0x15ec2be81c70a9e 0x8f4142829a838f)))) (q (q (q (w 0x31c2e285f50b5e 0xdc42b7429b82f6 0x1cec24381f10cb7 0xa6c3078ab5093a) (w 0x14a41f28483038e 0xb1c55f41c78a76 0x4041b8848c8537 0x7c43cd87e90ade)) (q (w 0x1cec2be830305e6 0xf9424186030536 0x292c3968437038e 0x23e43a786d50dca) (w 0x16043fc85070676 0x74c3fe86b907ca 0x2ed45c441c7814a 0x71c3f786b908fe))) (q (q (w 0xc0c39d41c783a6 0x128c3cd81d38602 0xf941a986b28537 0x228414d87e103d2) (w 0x1edc3f6851b0a9a 0x1b143f98375014a 0x71c3fd88f90dca 0x18aa241c7fd0d72)) (q (w 0x1fa45c981cf07d6 0x128424f8ae30d5a 0x15843db87ed0fea 0x73c5c687e0839f) (w 0xcec19f83390fde 0x1fe427d8525066a 0x292c39687110906 0x23e43a7874d0dca)))))) (q (q (q (q (q (w 0x71c3fd83750ffa 0x73e29d87f30d72 0xcd414d81af0a71 0x2f5a14dc6031142) (w 0x16b412387e7058a 0x17ec30185c50542 0x1fe427d8ae30fd2 0x1a54362872d0536)) (q (w 0x1ff446488f90e9e 0x71c3fd83750a02 0x73c05287f30d72 0xf945c887ee839f) (w 0x23e43f086c50dca 0x71c3fd83750ffa 0x73e0e787f30d72 0xcd419d83230fdd))) (q (q (w 0x120e49b84f08537 0x2942a581cf0fee 0xf9459587e08d67 0x1fec35c81cf0ffa) (w 0x2bcc58a46e9838e 0x2ecc0ce8937066a 0x23e436286e90fde 0xdd4280847f0fee)) (q (w 0x180c35c81c70ff6 0x67605281cf0d66 0xed4292858b0ab5 0x1d343628a4b0e22) (w 0x13ec14d88f90e9e 0x73c1d5819d0ff2 0x11fc0e387fb06ea 0x12320cec7fd0d72)))) (q (q (q (w 0x1e6a0e3c4330bca 0x128c0a881cf9736 0x1df41e581e909d6 0x112435c88c90dde) (w 0xac553429b833a 0xa6e14d87f28757 0x73a359c3e51755 0xf2c2758151028a)) (q (w 0x1df446486ef0fe6 0x26fc35941cf8892 0x11c43f78b810dd3 0x1ae40ce84490536) (w 0x71a37dc0a50ffa 0xdd447c86d50dca 0x1fbc1f286fb0ff6 0x674224829b08e2))) (q (q (w 0x67605287fd0d72 0x170a0e3c5d517a5 0x25ac551429b8802 0x26744938b908d73) (w 0xbf40a587ea8df7 0x9dc0e9873b0f36 0xe941cd849483a7 0x1cee25c8aa28e33)) (q (w 0x1ede193832d08f1 0x1fd61fd871908d9 0x26fe2ea82570b7d 0x1cee23687f50e75) (w 0x232437781d309d1 0x17fc55a87f30796 0x2940ce81cf0ba2 0x2a8c0fd8bbe83a7))))) (q (q (q (q (w 0x2ad42ff81d3093a 0x2940ce81cf0ba2 0x17ec1b08b64839f 0x174454385fa83a7) (w 0x2940ce81a708ee 0x6dc2a840a5839e 0x73e2e285fc833b 0x1fd619485db1439)) (q (w 0x16ac2d8826d0b9d 0x2afe22a8b76950f 0x17ea571cb750665 0x2ba63038ae786ce) (w 0x2bce199857b0bbd 0x132a461c8c309cd 0x89c3164b038652 0x6042934b2b844a))) (q (q (w 0x36c22141818a86 0xffc221454387fe 0x2dd602b813a96cb 0x1cca5bbc54b0bf5) (w 0x1c942754b818d4e 0xd5c2924b898b36 0x2e4620c8408971b 0x294a5c9c5c50b5d)) (q (w 0x62a5cdc60f0742 0xb1c2fe418b8a82 0xadc3164bab8a9a 0x17c42cb8312976b) (w 0x246c45b869509d6 0x165e47c874f1192 0x10ca392c7250b41 0xf942184bbf87ca)))) (q (q (q (w 0x2f5e29e85a097a7 0xb6a5ecc0d70271 0x12c45d246358c6a 0x1a8a5edca6908e2) (w 0x24dc57946a388ee 0x2f7611e829695e7 0x17fa5efc4b309e5 0x10941994be18bba)) (q (w 0x183c45385fa97c7 0x2f9e30d87f297cb 0x1c6a351c6a309e9 0x12323a3c3750e8e) (w 0x1fdc35146e18dc2 0x2fa60528be705ca 0x1b5c0e0863705b5 0x1fe428386b30ade))) (q (q (w 0x1b825f5c7fd0b02 0x4045f587fb06ea 0xbbc17f87e90f36 0xe841cb87ef07ca) (w 0x1ffc3f58a6908e2 0x69c3fe86150c3a 0x2943fb844906ca 0x174457346e1877e)) (q (w 0x1fc437084f08f37 0x1fa60528be717d2 0x17ea3fdc6850515 0x1fa449b83670c16) (w 0x2f9c5f486e10fee 0x29417287f1014a 0x1b7e06886de8dc3 0x2e923f4c61b0149)))))))) (q (q (q (q (q (q (q (w 0x29a42388475072e 0xd940d382e515cf 0x1fa43f984b317d2 0x29637080a50fee) (w 0x180a172c4af09e1 0x1fa43f94be78596 0x29448286e08fd3 0x9f42fe46e18fd2)) (q (w 0xa7406b826484fb 0x40424447e9852e 0x2fae4b885ec97d3 0x2fb640b84650efd) (w 0x1dfa5f7c1090f79 0x11643bf4bf1829a 0xaec40b4bf3902e 0x7760ee82e697eb))) (q (q (w 0x1dfa5fbc1450efd 0x42c5f74bf98286 0x2fee0ef82e697df 0xcca5fec4651579) (w 0x2bba5ffc4c3097e 0xad41874aef8946 0x300608d849a856b 0x1ef2601c27305cd)) (q (w 0x1c407800d0016 0x301e07b82da980b 0x302621084190b75 0x10642024c0b8a06) (w 0x293e20f8a4e981b 0x303e24c80bb0929 0x2d4a608c10d0275 0x2a6423d4b538832)))) (q (q (q (w 0x139c49484869827 0x305e210847a982b 0x306608b81130f79 0x2d124cfc99f0771) (w 0x203c6024b459702 0x2640da8acc9703 0x14f45aa41b5812a 0x17542de4acd8442)) (q (w 0x9c222425784ae 0x240724b55827a 0x4c40fc806a980b 0x30764b584969837) (w 0x125a60fc5710b3d 0x258c1014c21883e 0x19d633a82049847 0xd7c52e8c210665))) (q (q (w 0x298a610c4470886 0x24341884a6381b2 0x253e155894e921b 0x1112612c9510625) (w 0x37c4984c279722 0x30ae05a81609853 0x170c2dd827504c1 0xaac4a8830e985b)) (q (w 0x46451549518c22 0x298c09e813b01be 0x2662531c94313be 0x21c515899981b2) (w 0x250c4ef8a63010a 0x30c61fe8a42985f 0x170a619c2150425 0x9d42e14c3587f6))))) (q (q (q (q (w 0x170a61bc3fb0b76 0x30de1fd8c3704c2 0x253a61cc1db172d 0x454515494f8c22) (w 0x309261dc9df0232 0x3643e74c3d8556 0x5443c44c3f81be 0x310e0e588769883)) (q (w 0x2542622c0df0279 0x51c18849518286 0x286650c880a988f 0x22f2624c1430f15) (w 0x4644fa48bd829a 0x310e621882093eb 0x91c625c29f1409 0x1a5434382d9047a))) (q (q (w 0x87c1fd8c471406 0x94013876b088e 0x4cc41087a90102 0x3dc08d810f1876) (w 0x250c61787f30c22 0x280c504894e989b 0x1dac526821f029a 0x28ac03e805300a2)) (q (w 0x37c06c8a050f16 0x313409c80c701c2 0x1fcc4ef894314c6 0xba41314c4d985e) (w 0x160443a4c4f85ce 0x22fc102818518a3 0x307a629cc2f0fe6 0x1604283856f079e)))) (q (q (q (w 0x2934629871d0c22 0x27dc16b4c1f9286 0x2a2c0e5820318a7 0x282461787f3183e) (w 0x28264a18a4d1406 0x1f4545cc2f1135 0x36453180df1456 0x208450489430272)) (q (w 0x1f43b58a4d189e 0x364515805300a2 0x4e40708a0501be 0x20d4531806f1286) (w 0x2a2a504c9df189a 0x298c5048c3b0102 0x281c11e8c4a9457 0x80c336892b05ba))) (q (q (w 0x30bc3f981cb1456 0x46c41080f700de 0x111c1fd8a03004a 0x28240998c3b004e) (w 0x281e4a189df14c6 0xa7c14e82bf04c9 0x226c0c282049457 0x30bc3f98581146a)) (q (w 0x91c16c868d127a 0x281c43b8a2b140a 0x9c22383fb1406 0x4cc4108081004a) (w 0x3dc08d81151876 0x250c531806f1412 0x4ce626883513be 0x4ca4a1c0d90271)))))) (q (q (q (q (q (w 0x3643bd413389a2 0x46409d49df8f0e 0x6bc13282989407 0x28165e0819f02de) (w 0x5fe0c3817f13c5 0x1d82503c2e10b79 0x91c2d74a098446 0x28d64e0888a9457)) (q (w 0x802531c72b0b5d 0x91c1434a8b92c6 0x2d0e1108b42983f 0x278a617c8df0401) (w 0x111261dc31f0a16 0xa1a625c36b06c2 0x812626c6950cf6 0x9c5204c4f80ee))) (q (q (w 0x2f02520c4470886 0x81a62aca05004a 0x11244af4c5398a6 0x45405b813e92bf) (w 0x31662e885ba98af 0x316e08784bb0931 0x317606e80d7122d 0x1262602c0031809)) (q (w 0x317e45d84070836 0x2f72630cc5d027d 0x18dc10082d702f6 0x3746154c6392c6) (w 0x101a632c29d052e 0x61443a4c678836 0xccc1fc8c1c98d3 0x49e093813298d7)))) (q (q (q (w 0x31b606b8a1b0531 0x636312865f0319 0x278a312c10b0275 0x4aa02ec05d00c2) (w 0x16b232fc0fb017e 0x17445694c6f89f6 0x15bc16f826098e3 0x15ec307839904e6)) (q (w 0x123c16f856e98e7 0xb8424c42df8c1e 0x242c16f85650c1a 0x11b41b587430bfa) (w 0x16ec05e8c730666 0xb7e60485d10b7a 0x28d413082ef0599 0x178416f817702e2))) (q (q (w 0x17442de85bb017a 0x1454179875485bf 0x2ad42fd890b04e2 0x16ec05e82df0bfe) (w 0xeea16fc5d10b7a 0xf3c2d04c738676 0x19c6338820698eb 0x2e2630d83cb1711)) (q (w 0x202a4b0c18512c1 0xf3c3b54c6998d2 0xdf4258849898ef 0x29651980a498f3) (w 0xee2519c10d0271 0x186c56c4c7b8796 0x28be517861295b3 0x19a60e886290cd1))))) (q (q (q (q (w 0x221c00580070d51 0x8bc115800698fb 0x8bc115875498ff 0x2c00387c09903) (w 0x21c09e4c83904a 0x84c2c281a0990b 0x321e39b83b88343 0x1022641c00d1905)) (q (w 0x24ba644c4910836 0x76c0038c8b801a 0x322a646c83903ae 0x322e41c80070016) (w 0x323e0428087125d 0x32460898117125d 0x324e41d833b1061 0x183a64ac41b0809))) (q (q (w 0x2e414f4c9783f6 0x6cc0d782129933 0x45c08989309937 0xc245204c9d9042) (w 0x44c412800c993f 0x1e040a2879e9943 0x329628485bc9947 0x329e3da84650eed)) (q (w 0x32a643784650f11 0x32ae22185f70b75 0x1e7a656c5851485 0xee2657c8210946) (w 0xdd41da4cb1933a 0x32d61ba83b89967 0x79265bc1091285 0x32e609d8c9b00aa)))) (q (q (q (w 0x68265dc3ff1485 0x44c4a14cbd9936 0x20c042800e9287 0x8341734cbf810e) (w 0x37c043813e9983 0x331607089b89987 0x1a663c197053d 0xb9a664c2c90596)) (q (w 0x2f41734ccb9856 0x333e1cd8a60999b 0x38403e80811371 0x334e070813c99a3) (w 0x4fa66ac0e10271 0x30ac59f4cd79856 0x336613182e6967f 0x1b266dc4fb1021))) (q (q (w 0x3376049809b0746 0x14c5264cdf8102 0x338e2c0881099c3 0x33961bb8373159d) (w 0x339e0048a1f13a1 0xc32674c2cb062d 0xf641994c4d989a 0xdac0d84ceb87ae)) (q (w 0x12620d8c5fd0bfe 0x13d2088c3810222 0x259c1da4ced877e 0xdd43614cef8862) (w 0x1cb42d846c389aa 0x2bfe30f8afe99e3 0x1492679c3750915 0x141a747058e0a))))))) (q (q (q (q (q (q (w 0x154a67ac4090646 0x6ee2fc81bb06d6 0x1a1c101803d05b5 0x15722a9c1cb117e) (w 0x248c1024cf78396 0x33ee162829699f3 0x54430f82ab16a1 0x13ec46b875099fb)) (q (w 0x2d9e0808b6691af 0x33fe41684590f01 0x1ac2680c08307b9 0x180a681c77b08b2) (w 0x65c0174d05858a 0x3192017c08701ba 0x114c47a4d0782ba 0x1e5c22a887a91eb))) (q (q (w 0x238442a48f591ea 0x3426161831691c3 0x11644204d0b845e 0x35c64c8bd89a1b) (w 0x13c41b38be29933 0xf725f1c4f5131a 0x2182687c329065a 0xa5a470c8f511c2)) (q (w 0xd845834d1184ea 0x11543c94d13887e 0x115443c4d1590ee 0x84414e4d178f2a) (w 0x45c08989b89a33 0x1ad268dc0e10cee 0x220c664800b001a 0x180a68ec2cb0592)))) (q (q (q (w 0x4fa68fc43f06c2 0x330606b82591982 0x2e02026c04d00d9 0x2442690c235046e) (w 0x298427a4d23896a 0x293e2378a4e9a4b 0x2d4a0fbc1f70dd9 0x2ec64446ed8872)) (q (w 0x31760708c5c96a7 0x2efa3aac00d0ea9 0x38c6634bbf89a6 0x1c6e26a871a9913) (w 0x1aca5d8c3651761 0x13445c446b389aa 0x318633b8c609713 0x2e8261dc15b1875))) (q (q (w 0x187c5ca4cc78c36 0x347e2398d1e972b 0x1fd21f7c31d07dd 0x145e147f58662) (w 0x1ba626a86e89787 0x2f8a334c1570cd1 0x27040d84be38a2a 0x327e0118c9e8363)) (q (w 0x2372673c11519cd 0xc31d48dd8c2a 0x1c4e26a87128c77 0x7a258fc4d7163d) (w 0x5540bf41e98c36 0x33be26b8cee82ff 0x2f6a573c8a715cd 0x39c0754bdb88ea))))) (q (q (q (q (w 0x3ae30a823a81cf 0x2f4a11dc4cf157d 0x134463d44cf89a6 0x2f4e2688cc6957f) (w 0x30e2577c4cd15dd 0x18745a14c398012 0x7a626881e89687 0x1d1a3f0c4d50fc1)) (q (w 0x135c5bf474789ae 0x2b3630e8acc96ff 0x1ee263dc4d71191 0x2eb440847b98c2a) (w 0x20946414bad8b0a 0x2e2e0118b8a9907 0x32e2663c1971781 0x127424b4d278b06))) (q (q (w 0x34ae2c187e69a53 0x2da2696c4fb0a4d 0x34be09f8b698006 0x94a294c33b0a51) (w 0x1c0427f425381ae 0x34ce1cb83849a63 0x67a69ac0b904c9 0x1112132c265000a)) (q (w 0x8c14e4d37869e 0x34ee0848bd89a73 0xa7a69ec1990361 0x34d269fc0d704ba) (w 0x9d609f829904ea 0xa7269ac2c5062d 0x5143d04d3d9a7a 0x350e06b815e9a83)))) (q (q (q (w 0x322abc557161d 0x214312425384a6 0x31ac4b58ac69a8b 0x106c1ee84ee98d7) (w 0x2526a3c329065a 0x1f46a4c9830096 0x35360d687e89a97 0x353e632819702b9)) (q (w 0x225a6a8c0830279 0x1a4a6a9c88f0a7a 0x8ac63f800b001a 0x343584c7f845e) (w 0x355644580070016 0x280a5d4c0d71751 0x2efc42a4d57810a 0xdd42464d5990c6))) (q (q (w 0x357608c87429ab7 0x17c26afc3750ac1 0xdbc01c48c39186 0x35861f285aa86df) (w 0x14e26b1c4c314c1 0x340b14d658a76 0x359e28980070016 0x572128c2510ea9)) (q (w 0xf3c3b94d69801a 0x35b62c285049ad7 0x2c3a5f9cbf3100d 0x14f42f64d6f89f6) (w 0x2fc060805c9ae3 0x16ea02ec12d0256 0xfec57e4d7387f6 0x22ee1c088ba9aeb)))))) (q (q (q (q (q (w 0xa626bbc0b305cd 0x35e612d82bd0052 0xa40c982510531 0x35f659586ac9af7) (w 0x110c223835f14a9 0x35fe22c8bbe94ab 0x180a69cc0251a71 0x126a6c0c36706ca)) (q (w 0x36c14c4d8386e2 0x34a61ef8d289b0b 0xacc22c80d11195 0x361e16585fc9197) (w 0x359a6c4c2470511 0x17f46c38d8b8592 0xb041638d669b0f 0x363e23884f49b1b))) (q (q (w 0x30926c8c2cd0bfd 0x12cc0994c258c22 0x109c06f89de9b27 0x24fe49f830c93bf) (w 0x1e3c005800d0ef5 0x16fa6cac78f000e 0x1c35a4d979232 0x3666441800d0016)) (q (w 0x237e10188df0619 0x366e006800702bd 0x1dc1ba899f09c9 0x22be457852689cb) (w 0x73a4cfc96311f5 0x17442fe41cf8a76 0x1d8425184e49b3b 0x20a43cf8821103e)))) (q (q (q (w 0xdd443144e58266 0x20040e588129b3f 0x368e30b88ce9b43 0x20843c0861717f9) (w 0x128c3e74bfd8266 0x24c26d2c6ab1262 0x369e005800d000e 0x1dac3d481410f15)) (q (w 0x5240a287569b53 0x36b630b88d09b57 0x3a65accb51025 0x21cc6d34daf8016) (w 0x36c649286c09b4f 0x2c00680070d25 0xacc3c84db390fe 0x31f60068c7c9b6b))) (q (q (w 0x36de10189230771 0x2242545ca8b0c25 0x13926dcc817030a 0x1d840a484d9079a) (w 0x267c30941498f3e 0x30861fd8c2089cb 0x36ee1b0836b1131 0x36f61ae83651131)) (q (w 0x256a617cc2f0619 0x17b448085270b8a 0x17b645b89251496 0xc42480c0230271) (w 0x914146495b8442 0x2f9a6e0c0a31b7f 0xf945154be78a9a 0x25262e289489457))))) (q (q (q (q (w 0x370e28c85150bf5 0xee419d83751119 0x6144464dc58776 0x371e10288fb1026) (w 0x8e26e4c61d0619 0xab45a842398366 0x2f242c18b3c96a3 0x96c2df4b3d8ade)) (q (w 0xaac5108b429793 0x14242b581e29443 0x27560b989d49b97 0x1bc231ac6350915) (w 0x1a7c5ca46f18c8e 0x116c23086a6972b 0x270c2cd8dad0ae6 0x118456e4dcd8ea2))) (q (q (w 0x27e64fc831295bb 0x18b26e7c0831821 0x1e1a6e8c2b1054e 0x6142934dd399fa) (w 0x276c42a4dd58a7a 0x1c1e38385269baf 0x1e1a6ecc0830275 0x289c2ae46918d22)) (q (w 0x376e08589828abb 0x12fe27884bf19d5 0x3dc09f4ddd89ea 0x8a463a4ddf818e) (w 0x378e0a687869bc3 0x50c3c34de58ece 0x170c20e84049bcf 0x26464c88d889bd3)))) (q (q (q (w 0x84a6f5c9391191 0x17fa6f6c06f02f6 0x2bda6f7c5d50592 0x286a6f8c6890bca) (w 0x37ce1398261016a 0x37d618083030f95 0x173a6fbc4a317d1 0x161442d45cf8822)) (q (w 0x7ec5354df989f6 0x2ede2e28bb694d7 0x23226fdc5d11949 0x283c4304dfd8266) (w 0x16146fd844910b6 0x1a6445b8dfd09e2 0x1e1c155830f0d2a 0x207411e824710be))) (q (q (w 0xb626fec831100e 0x207414480c71662 0x1a5433d8687100e 0x37f43c382ab061e) (w 0x25ca6fec831100e 0x2d6419985d70b06 0x1e1c0a888551532 0x37f46f1876710b2)) (q (w 0x26426ffc8310c3a 0xaac6a88b37018e 0x37fc42f82470f0e 0x37f46f187670106) (w 0x20c430e8807103a 0x304e60984f09323 0x4ec24b80231549 0x2a9607b8a830272)))))))))) (q (q (q (q (w 0x29ae6fd8a6b1545 0x37f26fdc61d1061 0x1e944188dfb1bce 0x91c34449919322) (w 0x2cc60281209bfb 0x12cc6a8813b1bff 0x26da700c0831322 0x4cc42a8e038296)) (q (w 0x5444db4e059062 0x131409988550f0e 0x381e4c8849d1062 0x1e944c8849d1c09) (w 0x8a43a44e059c0e 0x38043b381471272 0x381c3d28e050966 0x28a24c8c9911062))) (q (q (w 0x2642700c6950d0e 0x1f2a4c8c8310c3a 0x2644117822b05f2 0x216c1e588c49c0b) (w 0x218415981330b0a 0x1e944038787028a 0x381e42a899105fe 0x349a704c6151ae1)) (q (w 0xbf43e589e11a02 0x29f418b8a9909e6 0x340670289911c0e 0x1a243a1824710bd) (w 0x185409388070a12 0x12f443089910c16 0x131440e84b31506 0x233a680cd011c0e)))) (q (w 0x33a43e54d278946 0x1f2a702c2f905fa 0x153c3024e0785fa 0xbf430587cb0596) (w 0x216449b847705f2 0xc0b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(23,891813343278465159),(25,3122240455364105195389349438561857214248787978),(27,954875282531164297),(38,918845935957803149),(46,3166841946425577551089311086220187494791651334),(82,767588415002580724163533004850),(87,130869245464505973024653331),(115,673497714993779046120530518030),(117,15200986377992186560592),(136,1058466873409249419),(147,1581151),(153,1835103),(154,84672462856331),(164,4746623645332425949806445384384559),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,194621209362531),(191,2089335797133173826439968242941962),(192,13208413748962376736809),(197,88859922021831174867181574),(198,2068969203979630533421375311396870),(206,128108541313201),(207,1035923583082487942),(208,55012618834602977764950150),(210,133605830860978),(211,1094498417932353582),(212,2312442300053332916468614301057042),(216,1121530463070388391),(218,936858133631975564),(221,15638143161),(227,1121529912375042229),(231,136901546647657),(232,10994520702001000833034),(233,9187577545778120958135),(234,10994736881380184383498),(238,1058448728716075162),(240,837765199746654346),(241,1053937981860438154),(242,1053944578930204810),(244,6510313560),(249,869295894830579856),(251,130307833077937),(260,1026926830194925743),(284,864792845160399020),(285,12618009843415447429145),(294,9039449580055466278944),(295,11289920815357093109778),(296,8412557571359201657000),(297,8412544060559849750675),(299,1121529913046163637),(304,837769598330101906),(305,1089971177462849682),(306,599232499111751435999570624679),(314,74055635513298410416554126),(317,990908476791406732),(318,136904768422069),(328,136904768413877),(333,1094498968963268755),(346,11806492703664101392409),(350,1094477526137757862),(367,1121529913650462902),(370,123709756735701),(388,1040449725516931207),(401,8929206035155875692742),(402,14794739153262386675778),(417,12027736550504451858438),(429,124523196739434889154707464),(439,128104380047494),(445,827043686533885362014318592070),(451,8634067138824306376842),(457,1630361895557636173),(458,124523344331401877609070604),(469,119311374540951),(499,1508769654561849426),(502,12470404365078758055954),(503,282280555275775397087943393298),(504,12470512453668838203410),(507,972895731307430035),(526,133605831123122),(542,12885680192),(550,127008090284167),(566,1121521666105204940),(577,125359426830536),(598,247616118703174372530829410332),(607,8412728726288996737169),(615,12618090910408166268998),(621,1504253958830006342),(626,38689574254270711222099982),(638,194620672491619),(639,194621209395299),(640,16242262243),(642,15705358563),(643,16242229475),(644,1859759),(660,1612345848116207654),(673,1094493471136735379),(676,13282196222757367775272),(680,128108541313192),(681,15237492522483032907787),(683,108203325458526339015991366),(686,1914089222441812010),(700,269902968788159846498022473777),(703,130307833036972),(715,316949223642192429954210660384),(722,1117015867454554311),(742,1675403390463148084),(743,1675405039931908148),(748,8296332500252484392701897606357010),(751,1117025764334338260),(754,221207),(756,111225898316013242266624048),(758,69955552220664109067963232467118645286),(770,9187491980133912813654),(777,28992077918),(784,14351864145614343323654),(785,14698127502),(786,10537255051),(787,14315123789751604543522),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,3947868970543292301326),(792,136354072559711),(793,3023169),(794,28413151371721600143802394),(795,3547451),(796,1013428677844312214),(797,7674746360701251584139),(798,3481873),(799,3514641),(800,3547409),(801,14647165183078376472610),(802,2028448957264014187361744988487686),(803,3449113),(804,3514649),(807,3416349),(808,3514653),(809,3547421),(810,14794739135668052885538),(811,14499591248083033849922),(812,3187043),(813,1062978719843696715),(814,11745312907),(815,85837127803393394184757267),(816,3350823),(817,3219755),(818,3252579),(820,163425616307353245215308726278),(821,1094477526070509718),(824,4722789847075960176654),(826,38689463510749826800467982),(827,118209782169742),(828,11326598117525976858630),(829,3383607),(831,1013431426824601695),(834,3547447),(835,3383611),(836,576512433309761562),(840,113646922795238023206977591),(841,1035908187906162790),(847,3547457),(848,14647165200672710262850),(849,136904500322512),(850,5030639288272559713689123910205587),(851,14942313105852063088706),(852,1089951383434608754),(853,702641815480746012),(854,15052993570294320398402),(856,1116972981198831736),(857,12618090917005437370455),(858,1053922586415644778),(859,3187019),(860,9187573053174482428104),(861,136355885244595),(862,188431),(865,576519582283071502),(866,3514703),(868,3187027),(870,15101296721),(872,3449175),(874,3514711),(878,2842945),(879,2332704912893443004169322554933273),(880,11677712430),(882,3514715),(884,4722884453457749278807),(885,916177787583101432530488442964),(886,119861331779735),(888,2892057),(890,74961665925842512922607814),(891,436899747296002062),(893,1022603762376520149584294142026),(894,911191878703055571515830378599),(897,125359158263965),(898,1508763056686776390),(899,4722834913862318014502),(903,136903694131305),(904,3416427),(905,3948044635120968810538),(908,130306826453197),(909,12322906983029065572432),(912,963836846482595895),(913,12322888963682014994439),(914,1589841044185940016),(916,136903694032953),(917,3416435),(918,3449203),(923,2842959),(925,9187573048775831920855),(926,837771247530205330),(928,102266796662930),(929,9003105606939157643476),(930,824256598411174023),(931,32342566118351713927315536),(932,576512433712398368),(933,4722789871818260496410),(934,27918336094),(935,28186771550),(936,28455207006),(937,4722911475605470642232),(938,1026919683100868776),(941,15101198429),(957,80273610948632),(972,4722911475055714828344),(973,1121529912375255241),(987,123159866687693),(988,61146942240142593863819813062277922882),(990,819735405792378934),(992,837749804301860922),(994,864792845495984296),(997,963869287847886934),(999,981864992377716826),(1001,1008912431484043360),(1002,119858982019126),(1004,119858445148206),(1006,23287824478),(1008,576519582350270546),(1010,117659959246994),(1012,8929061902373466046630),(1018,136904634466517),(1021,1950089428668301334),(1100,1094495120471548102),(1101,1008901983707070513),(1102,1639370194860736556),(1103,105564794388529),(1104,183624952004678),(1105,196819561537603),(1106,196819561537571),(1107,125359158403281),(1108,118761685925959),(1109,1035943925054292115),(1110,3383655),(1111,1364647868610920486),(1112,1117019166458323040),(1113,1117019166458298457),(1114,38689094629935189986861085),(1115,3449209),(1116,3088705),(1117,1058466323049701515),(1118,11806344084876599435281),(1119,3383599),(1120,16617195862012337758505627821839409158),(1121,2596448042192571278011380361789472),(1122,299612622926008835875686055961),(1123,1693419988130259032),(1124,27717009502),(1125,38690090808156164995727385),(1126,4722911482202540408888),(1127,4722803383716721328160),(1128,4722803383716452892704),(1129,222108463186019),(1130,3481959),(1131,38689869460746878073749542),(1132,69519986937908557633470598),(1133,25301090398),(1134,544999333499224152),(1135,38688024556625686398582798),(1136,136354475982937),(1137,100615380738099),(1138,1026940026280878283),(1139,3023183),(1140,24764219486),(1141,576517933216956464),(1142,8412584586908913606795),(1143,11142297321521979711530),(1144,1035894441594331193),(1145,3023151),(1146,136354474958935),(1147,11806492703664302841888),(1148,28723642462),(1149,11142315338119512449038),(1150,1020099165956288421698866642976),(1151,1094477525801844870),(1152,10335936647),(1153,118211527385238),(1154,15101288664),(1155,38689611192819047526432838),(1156,1040450275608158358),(1157,837771247731761298),(1158,38688024570136484945068058),(1159,995401077208334400),(1160,1026944424864342170),(1161,136905506832562),(1162,10536615994),(1163,963850593868234838),(1164,1053958323832209555),(1165,3514721),(1166,2892097),(1167,3481935),(1168,93693927983656080322551830),(1169,2744623),(1170,3449143),(1171,3383643),(1172,2892123),(1173,3416379),(1174,1008911882130563130),(1175,864771402066083904),(1176,1008886590141939808),(1177,837755852756664378),(1178,133605831139541),(1179,125359426871496),(1180,14631485535),(1181,125359426855066),(1182,3481903),(1183,38688024556625686398550030),(1184,125906967806108),(1185,14429937811),(1186,1396217593001721878),(1187,14630510616),(1188,136901546647641),(1189,117658147143775),(1190,12282085511),(1191,235228254538158044434768535574),(1192,28714386540295897313648662),(1193,1876188),(1194,1013430327245963474),(1195,3023191),(1196,134155184251085),(1197,1441222253865197600),(1198,8486326530506415587462),(1199,118207567044679),(1200,38689426680315922522431502),(1201,3547439),(1202,1950085030084919310),(1203,2810191),(1204,9150548936445525671993),(1205,125359158419656),(1206,9150593984536427307062),(1207,316941969755201819257287737366),(1208,9150593972441799458873),(1209,1099006967040090316),(1210,14315123807345938333762),(1211,136905506881720),(1212,133606032556210),(1213,16309330098),(1214,842270997189091467),(1215,1589841041568432160),(1216,120409073827982),(1217,10335953035),(1218,102814740168794),(1219,96217603424395),(1220,102816082477195),(1221,16616688732438838669006218255830958086),(1222,15101264077),(1223,2580791),(1224,7896071256942939856982),(1225,2176963526167573512214),(1226,136905506963634),(1227,38688024520596339019743246),(1228,14698602643),(1229,14698340499),(1230,3383631),(1231,15975362285431414972430),(1232,3416411),(1233,2842967),(1234,1896072624640409638),(1235,136905507012824),(1236,16644571265),(1237,16644833409),(1238,136354475802753),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,8929206021953145167936),(1242,1612355193964904486),(1243,576514084926357536),(1244,824241204979908742),(1245,8634085096041432768608),(1246,16309330130),(1247,1121529911972421813),(1248,16711983288),(1249,3481969),(1250,1040450275608510665),(1251,3383659),(1252,96718788228417968880746513),(1253,235228254575038016285747322894),(1254,3039547),(1255,3383667),(1256,1053962723422060682),(1257,8486484158686758821927),(1258,136352328261805),(1259,21542994014),(1260,1121530462130938039),(1261,963823652343128097),(1262,8633918497494601515146),(1263,118207634554904),(1264,136354543091917),(1265,2028404384168011861222355525255174),(1266,2170465435547780508135207559380998),(1267,783712103579369505),(1268,13208332681418425950255),(1269,11142315338119445266446),(1270,1008872843427455033),(1271,9150639008432972570679),(1272,963817603619823671),(1273,38688024520596339288178702),(1274,1008926723457204320),(1275,2580783),(1276,792346307396904224304205791264),(1277,96721961352141917330530336),(1278,136343804387383),(1279,9150422825756194070571),(1280,14698373270),(1281,14698004619),(1282,599232499111764944048062873734),(1283,1099011914909311131),(1284,837748699420827695),(1285,1661854653933207566),(1286,13577380156183648002065),(1287,13872528070709252653112),(1288,1666466560019808306),(1289,15839494261),(1290,13651108582383788974135),(1291,1400971),(1292,1008906378532102201),(1293,12013715603),(1294,9187577553475574890696),(1295,14161232019),(1296,19647073935791654179119126),(1297,916185044975410292786373419106),(1298,990912328639144083),(1299,3481963),(1300,1414193508872806426),(1301,111829918476942290041921591),(1302,96721961352161160193384480),(1303,576512433309761578),(1304,120409074057386),(1305,12550643862),(1306,15369437304),(1307,12987084341976450695256),(1308,1035928531287302278),(1309,1121515066820534441),(1310,12953518129),(1311,9150449786876590481433),(1312,1035946125889290383),(1313,1035946125889290374),(1314,981864992377716831),(1315,599231896087867832412541731028),(1316,1103507267595632840),(1317,3449191),(1318,1094495120404332698),(1319,8412728729038447386839),(1320,1058469622188753101),(1321,15906717900),(1322,8412710711340798935190),(1323,972895728220422279),(1324,70730573153664647000817836),(1325,1053963273782313164),(1326,120410617782426),(1327,2176968032516785356826),(1328,1026944424662982860),(1329,1878064824006098994),(1330,8634112159971199967296),(1331,100617260679225),(1332,1121521666642092236),(1333,75264598379527972589002908),(1334,7084387452663326171179),(1335,1090000867967975594),(1336,15369715807),(1337,1026944424931451080),(1338,1728659),(1339,118761685434515),(1340,1204366),(1341,968379483135492160),(1342,12953493680),(1343,106115020210320),(1344,133606502310101),(1345,8043744272225300602907),(1346,1855553422469234736),(1347,112443752355270242096283730),(1348,123709756686490),(1349,4722789847626051567654),(1350,1026944424864284875),(1351,963850593868234847),(1352,1094477526070542490),(1353,12953518253),(1354,129206978396246),(1355,117654858547286),(1356,15101296841),(1357,15101288649),(1358,15101239504),(1359,15839469781),(1360,134156123865292),(1361,136905507045596),(1362,66498816105009052157173787),(1363,119311374540934),(1364,29319919527920163474505760),(1365,12986944728738331623441),(1366,1094495120471548054),(1367,129207314784410),(1368,133605831188693),(1369,1121530462063894697),(1370,136905573990569),(1371,118211594494102),(1372,1094498968359362743),(1373,123709823754385),(1374,4722803383716721393696),(1375,183624952004622),(1376,4722852915614228807712),(1377,247615514018863101733507317766),(1378,1121520016703504534),(1379,990912328303329419),(1380,7505387856700126030729720984199195),(1381,990912328303599755),(1382,36573806468974221797482528),(1383,2028466291749516060052333485178886),(1384,995365892903387168),(1385,1099011914909311159),(1386,38689205292379185883955232),(1387,1099008066753142984),(1388,202317388120161),(1389,8966176068551893532811),(1390,106390195037559124553965600),(1391,871548477747684348347361263641),(1392,454634856505791657618867499522093308493890),(1393,9187532516379252588744),(1394,1058466873409224843),(1395,75264561522086766345658577),(1396,9187546023329575608521),(1397,990912328639324365),(1398,123709823844433),(1399,3579078226248617820189),(1400,133605495554226),(1401,74962330098709956113629384),(1402,4722789853673566847002),(1403,4722789852024635015190),(1404,13624361099),(1405,38690090763120168722120729),(1406,118761685926023),(1407,3579091739248066830361),(1408,12953452601),(1409,8265136760399987286172),(1410,1950088878576943126),(1411,1035946675981140168),(1412,1035946125889699929),(1413,109413756493959),(1414,1121523865061089449),(1415,1612355193965133894),(1416,1657395038865072176),(1417,75264635318071910108684488),(1418,1121520017039089872),(1419,8486331036855090659496),(1420,130307229155533),(1421,1040450275608289415),(1422,869295345343209638),(1423,12619077197077225750535),(1424,950360688727310483),(1425,1121529913046130869),(1426,576512433309696026),(1427,128106058154153),(1428,1117025764334338265),(1429,15089887047994768236578),(1430,1504258906900848714),(1431,95667175825457),(1432,1228827),(1433,1228939),(1434,100953275899619970961358928),(1435,1163291),(1436,221199),(1437,1026944424595849416),(1438,584378731273516571565011337371),(1439,6604718089395242090630),(1440,972895730502123655),(1441,11806208971389616259097),(1442,511805949951477851509452113648690531991618),(1443,14564376775),(1444,16617114724943864916875950536806973446),(1445,120956816359563),(1446,124806851911818),(1447,576512433712463904),(1448,38690090763108074094198816),(1449,133055739748507),(1450,118761685434503),(1451,133597307232307),(1452,123708816728209),(1453,1053937981860438159),(1454,133053122240658),(1455,134156727500883),(1456,134156726722611),(1457,2028466291749516060051783729364998),(1458,1094493471136465043),(1459,38689094629935189449990173),(1460,981886983818403975),(1461,8043618181336037245072),(1462,15101198541),(1463,1228815),(1464,133603012305043),(1465,12952477745),(1466,13624262795),(1467,1121530463137759433),(1468,2028466291749552949036331521163270),(1469,247615514129584100224161562642),(1470,1666466560019808338),(1471,34760602292582301121052759),(1472,819754099772031030),(1473,10067517575),(1474,120960977551547),(1475,38689463510759173253365792),(1476,486445940870938656),(1477,118211594018951),(1478,13208332681419164295238),(1479,118761684885575),(1480,1089990971155439762),(1481,1666466560019677234),(1482,1950111969327906841),(1483,8929066404872709161106),(1484,8412683688093364576391),(1485,134156123865297),(1486,1396214294534086678),(1487,134156727894099),(1488,12987084341976450695200),(1489,15200693613226860347424),(1490,8929215044004330766538),(1491,8929282601297611768013),(1492,101167351947411),(1493,1121530463137489065),(1494,846805999452776386206116528150),(1495,122105197422654854925713442),(1496,1089990971021205705),(1497,8929264583050610270409),(1498,1012671525831125987456742391842),(1499,1666466566462398514),(1500,1261583),(1501,136905572950073),(1502,2028466291749552949036883760136210),(1503,12618090910408166268950),(1504,8929061901822569136274),(1505,1089998115900416135),(1506,123314123368387317909225538),(1507,616564265785070719723181252782),(1508,1099011913835569335),(1509,8929215044004330766411),(1510,2028384577127457100133599765872650),(1511,968376736504135827),(1512,4722888963654916227154),(1513,193520556802080),(1514,1121523315305275561),(1515,13577380165529899761712),(1516,12282183827),(1517,75264561522086766345658570),(1518,101167352037427),(1519,15101288656),(1520,136903694680245),(1521,134705812611288),(1522,9187577556774378307793),(1523,1121523315305357481),(1524,104575551798932480008347677),(1525,62478746394127924395127306217507848288),(1526,1116992769656299574),(1527,819741454247182390),(1528,819690869933482001),(1529,1117010367546597430),(1530,9150404751430072582169),(1531,819708462119526429),(1532,819690869933482013),(1533,1058448728715903115),(1534,8264979081079198007328),(1535,1026944424931295389),(1536,120410617757883),(1537,102816485294234),(1538,117659959222411),(1539,172633727918122),(1540,133605831155925),(1541,1094503917571219669),(1542,981904030141407378),(1543,120960977551507),(1544,12550643854),(1545,1117016417411711188),(1546,2596388618048186549767876863672352),(1547,1117027412326662344),(1548,842273196279382070),(1549,66498447057536491931697290),(1550,1026941125658214554),(1551,11437499272096421175334),(1552,8966144560948835467414),(1553,1950085030084952078),(1554,235228254575074050580727201814),(1555,73148055835491134084399250),(1556,8265109701964690702432),(1557,98416425255046),(1558,8966135548799832473746),(1559,38688024556625686398582822),(1560,8486488680432355401862),(1561,788223404419432497),(1562,1094498968963571890),(1563,73450582456316567458594962),(1564,8929066404873044705419),(1565,29922832695026112912244742),(1566,316932297130984129881297854486),(1567,981902926401323098),(1568,981838051121045537),(1569,8634085135073625366571),(1570,14429569159),(1571,11806492703663765823505),(1572,1008859097451470877),(1573,128107534688406),(1574,38688024556629534890655782),(1575,1360113478899384337),(1576,129207649484896),(1577,2176941006520437751822),(1578,599232499111764944048062873743),(1579,120410684416142),(1580,136905506963666),(1581,14698496157),(1582,100615448510550),(1583,599229175598864247485581377675),(1584,824243403734728790),(1585,130873009199293903900368938),(1586,101167352037514),(1587,1089992620221554834),(1588,8486511180284925698087),(1589,8966144560947828834443),(1590,12349530259),(1591,13651113095330943262770),(1592,1121529913046163639),(1593,12322888963682485272590),(1594,1657395038596235281),(1595,123154966773841),(1596,1058469622188712090),(1597,27717009495),(1598,8929251051358054056050),(1599,69521647212432485109850214),(1600,68915892971992665942253714),(1601,837768498281513018),(1602,11745280135),(1603,1562800753113382926),(1604,968374537145409671),(1605,864790096045736000),(1606,58035339234529919429312576),(1607,864787345521631296),(1608,864793943195304000),(1609,1035945574924869696),(1610,995415378779332754),(1611,16376365229),(1612,12282282131),(1613,833262149740863630),(1614,1008891537675518010),(1615,968389380887666823),(1616,6641602578040726118458),(1617,837755299107913761),(1618,134156727500975),(1619,1116978476005138460),(1620,1117012560865607769),(1621,75264598406562216347639958),(1622,968389380350853254),(1623,8264979100320718872634),(1624,1860038328519835662),(1625,12322906978081263190086),(1626,827014675118119710667733123086),(1627,14429692051),(1628,70729023469513376548593806),(1629,8966153565944704819334),(1630,55919534564749182701256838),(1631,96217066496016),(1632,6899906538517656977555),(1633,118209245298823),(1634,968374534997622918),(1635,73146875099735434166681735),(1636,9187505475537685807239),(1637,6899847980176555196550),(1638,950362337122140307),(1639,8744783635362990448843),(1640,968374534997680271),(1641,14429905038),(1642,14429905050),(1643,806229005225246854),(1644,73146911988722732079726738),(1645,8486321992267675230262),(1646,53199082445646305766228104),(1647,53199082445646305497776263),(1648,8966104026349072146571),(1649,129204830912566),(1650,247615514129579596624601300998),(1651,15705268371),(1652,136902151110825),(1653,1026944424327389329),(1654,15101263953),(1655,3247018815225808371782),(1656,1896078671618916402),(1657,12765628835850359627802),(1658,599232500292505206097327055048),(1659,13355929156955920621615),(1660,1508732266602610702),(1661,1121502422369714342),(1662,3579091724402445123609),(1663,1116994968142667834),(1664,9150548933146991517782),(1665,9150242661980829327447),(1666,1121523865061171383),(1667,828762946549137542),(1668,106115154444457),(1669,106115154436265),(1670,9150449800622499168281),(1671,14295900304),(1672,1103483076057931942),(1673,1049465171511795922),(1674,1053965465221275735),(1675,1089994262777110615),(1676,828762948495392911),(1677,968376736503939206),(1678,9187532497135450030186),(1679,1121514518809747640),(1680,7121262966551994310710),(1681,1026944424796725402),(1682,1026944424528707788),(1683,38689205319406831364472861),(1684,120406858768467),(1685,129204830519342),(1686,13208386729564038815782),(1687,8043618171440029876359),(1688,224308023345251),(1689,119860794843274),(1690,136902151168176),(1691,8486475169636828758150),(1692,101167351849095),(1693,12282208403),(1694,9187577528183787217046),(1695,133602945056915),(1696,7084252339176946802713),(1697,824252750187544710),(1698,11745337483),(1699,1013428677710078096),(1700,936828446616674440),(1701,114358941212808),(1702,73146875104243433854083241),(1703,828762948495360138),(1704,11745280145),(1705,1117025763930816617),(1706,1116991675178483832),(1707,14698274955),(1708,846818694760842776950768074774),(1709,12765628835850292445210),(1710,73753441132043380257415307),(1711,1630361895557619754),(1712,13651113095330339184727),(1713,8412728729038313152669),(1714,1040455772025438313),(1715,124806650757288),(1716,68915413320611904489603206),(1717,133050571571281),(1718,15705333935),(1719,13208413755560050876486),(1720,13872528070710125191224),(1721,1099011914909573335),(1722,1094495120471548039),(1723,842270998262898835),(1724,1094477526137757831),(1725,68915671629080378624761991),(1726,2028448957264014187378789700739106),(1727,103367622207080622914215958),(1728,136903225057464),(1729,120410617364555),(1730,968375087236792467),(1731,9187577554575019221164),(1732,11437499272096421175318),(1733,9187500971938058436776),(1734,1121521114201645228),(1735,136904298914000),(1736,75264635255001721230229672),(1737,14832853087),(1738,98967590600728),(1739,73753441168057331587858579),(1740,1053941280395296874),(1741,8412526040113959207050),(1742,136905507012792),(1743,1008926170479853643),(1744,8633913996085943459883),(1745,4464548966684787605536),(1746,67707889381477186628796509),(1747,1008905284121591904),(1748,1008892088102420513),(1749,79171347030045),(1750,4464548966684519170080),(1751,564555065922452710034360025104),(1752,2744631),(1753,1035926881885814886),(1754,1035894441594265655),(1755,28412708573288342992797710),(1756,9150620988537844391975),(1757,1094502817254269129),(1758,1094495120404390089),(1759,11437247068317056942099),(1760,11437247068317056983059),(1761,16711983320),(1762,827014676889007141744320053262),(1763,747786514375139103323181146126),(1764,175926222979120),(1765,124806113878154),(1766,551278704514289382110653613324821529640992),(1767,102816082534545),(1768,123617129618052973334986786),(1769,64681110441118608835141680),(1770,13208413748962376736815),(1771,1008923970047057953),(1772,11745312913),(1773,10537279627),(1774,1026944424595398801),(1775,9529679895),(1776,1657395038596374545),(1777,963817603619627025),(1778,963849490866380833),(1779,963817603619627037),(1780,8966135553199758000274),(1781,227063782621312),(1782,792729753093464079),(1783,1121529912375124149),(1784,4722789853673969606706),(1785,12483739827),(1786,117659019747414),(1787,104575662488404121520398365),(1788,7895994656711577985110),(1789,117660630130774),(1790,4722884448507799199770),(1791,65894353213230434428870807),(1792,1445718706264399898),(1793,4722803383716721205277),(1794,1121513967912878166),(1795,963876435210338390),(1796,1693419988130259000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543183,get4 s2543183 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543183 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf4702822f0f95 0x26464c88d0105f2 0x1a141228dc10d11 0xecc2954d018c26) (w 0xac40be82868767 0x38162588a689b83 0x7240c1817d1315 0x11842714e0b8386)) (q (w 0x383e390828a9c1b 0x8c708cce701c9 0x28be0e58a2e9c27 0x262c3158d310301) (w 0x31c4a24d31848a 0x1bc10a813d062e 0x301a4a2c2070402 0x1bc33e813b1256))) (q (q (w 0x25160e58207128a 0x29a2603ca6909e9 0x385627984f50986 0xc3270bc58110b9) (w 0x8f45174e198442 0x13e416f899510ba 0x17442fe853b0a4e 0x201c3a78a4b030a)) (q (w 0x387611082009c37 0x387e281885d0396 0x173e2d685cf0b61 0x18b432c873509fa) (w 0x140c16f4e218c4e 0x4cc1108dd29c47 0x1fbc403883110aa 0x1bc6ef4dd39322)))) (q (q (q (w 0xb6c1038e0f1bbf 0x26d2712c1851c1f 0x14f42934e278036 0xa2c6e8870109fe) (w 0x7240e18d311c4e 0x1f2442b88431c4a 0x72c7074e25830a 0xa9c71389e29c1f)) (q (w 0xa1c14681c90386 0x215c42182d71b82 0x3892714c1850f92 0x292c7078e29048e) (w 0x340449589630d0a 0x6143a686130e9e 0x381e17c8e069a03 0x8f42de85c50d21))) (q (q (w 0x2174281874f116e 0x1d3449589631c1e 0x340442d86130d0a 0x1c8414346918c2e) (w 0x185c30986850d22 0x5e42ba8cf68d23 0x3f4314898b0dfe 0x1f2442b88430f4a)) (q (w 0x217417f82450b46 0x210c705858105b6 0x60c42d87c910ae 0x28bc70b4e0f82fa) (w 0x216c3488e0f1c2f 0x1d34388892b1a02 0x1c8460f46918c2e 0x13f42e485ac9c4b))))) (q (q (q (q (w 0x1e92714c6ff02ca 0x18a407c8e2b85fe 0x70c71281831c52 0x28bc16b8dc10392) (w 0x1a4442f82471452 0x184c495872b0d0a 0x215c4218d010e9a 0x1fbc403881d0f92)) (q (w 0x185c6e981331322 0x812348c85510c2 0xb2c7034dc1842a 0x2a0a70dce1b1c4b) (w 0xdc455f4e2985fe 0x29bc30684989c5b 0x21740e08e291c5a 0xb5c14680f71bbe))) (q (q (w 0x217c1238a29145e 0x1b1449586851c36 0x61447c874d0c26 0x361a6efc61b100e) (w 0xbf47038e1b8a9a 0x2ac45714e298ba2 0x982558c329065a 0x16ec05e8e2d85f2)) (q (w 0x2652717c5d11c52 0x377c42d8e2f1c52 0x1fbc09988551ba6 0x38a6348881d1322) (w 0x38a442f82471c2d 0x201c40e8ddf10b6 0x186c4c887ef0266 0x1a4642a8dd30d22)))) (q (q (q (w 0xa2a6e9c0bd04c1 0x19ec4568d311c4e 0x30bc34a81c90386 0x215c4218221061a) (w 0x34c60c286190f92 0x249416d85e50515 0x377e336866f1256 0x385e0e58221185d)) (q (w 0x34c60c286191a62 0x34c2713c2211899 0x61430c8e27048e 0x160470b885c9a63) (w 0x25a4698885b0c32 0x26443f788611062 0x158270bc81d100e 0x18a437f81790762))) (q (q (w 0x1a544e385531192 0x914123830d11be 0x160442e822102f3 0x210c70b81831c16) (w 0x216c30c87c910ae 0x218441889691a62 0x207440389910fde 0x154e6988a968763)) (q (w 0xb5c34386951c31 0x18641d885530396 0x1fbc430883112d2 0xec640e88071322) (w 0x49c4038d011529 0x377c4a2455390ba 0x1c4470748df8396 0x91c42f874d1256)))))) (q (q (q (q (q (w 0x154c46f8127030a 0x1c844308615100e 0x26443f78807103a 0x2a0a2a9c3b110c2) (w 0xbfc46fcaa50966 0x201c0938df0928b 0x201c4a28a5e92d3 0x218430a8968928b)) (q (w 0x21841d885530e42 0x1e921d8c807103a 0x27c44034553898a 0x388c42e47219062) (w 0x60c42d817912d3 0x1f244218c2f030a 0xecc42d4179900e 0x5e4705893f1c3e))) (q (q (w 0x210c11e899509f2 0x22fc40387c910ae 0xc3434a88c9115a 0x72c4b4885a82f3) (w 0x5e462682d7030a 0xc3434a8687100e 0x88440e87210c3a 0x26443f788310762)) (q (w 0x172c24283ec82f3 0x1b2c27e85ad0b62 0x18a43158e210dfe 0x28c0e581c90386) (w 0x23246c48a2905ae 0x5f433d8687139e 0x313434a81850306 0x210c30e8247061a)))) (q (q (q (w 0x8842f087c910ae 0x217c4f888070fde 0x201c40e883102f2 0x9820bcc3b11322) (w 0x26543a185bb0802 0xbe4703854d0a0a 0x11dc23a8ad70af6 0x38944bb8d9d14d2)) (q (w 0xec434888590ba2 0x61471043b382f2 0x23945d2893887db 0x181434484f108ea) (w 0x1a8c12382ff11be 0x121642f880710b2 0x2b9c1dc848110a5 0x1dc0a0805d0b5e))) (q (q (w 0x171448f86510e5a 0x1a34347868b0ece 0x153451482370bfa 0x237c27882cb19d2) (w 0xbfc3028e070f4a 0x91c3e488571086 0x1e1c42c86a3077e 0x1214308885f100e)) (q (w 0x16042808538890b 0x5f4242885a89fb 0x91c4a281850306 0xfb2242c85f100e) (w 0x23410288fb00c2 0x24f4396814100ee 0x1a3434587670c7a 0x237c7038a29046e))))) (q (q (q (q (w 0xc5c17f82150f4a 0x121415082a5055e 0x91c35183bf0f0e 0x17840bc83b310be) (w 0x1f2442c88570762 0x26443f78807103a 0xb1c3e540618d22 0x1b6c23341798582)) (q (w 0x72c16b43b18cae 0xfb627d85b08767 0x119e30f8695061d 0x119a242c8c911f9) (w 0x672233c61f1192 0x6764bb8d9d06d6 0x17742a8836b0bfd 0xf445e245cb8522))) (q (q (w 0x112431688d1157a 0x16b45e886030486 0x14ec29f854103ce 0x6c429387cb0b8a) (w 0x210c3f4817b031e 0x217c03087c910ae 0x1d3c525874d0e56 0x6920d8c81d10b6)) (q (w 0x8843a441e784aa 0x88430f87488c0b 0x194639a85ce8c7b 0x158232bc53d11d5) (w 0x19ee27d874d0e22 0x160c347c63d0fdd 0xadc6e68bae8d23 0xf2c29e87490572)))) (q (q (q (w 0x1fbc2c2885b08ce 0x187c3e488571086 0x1a4442e863d10c2 0x1ae215cc13310aa) (w 0x14ec1b58b890ae2 0x25dc6ce87430892 0x63c3f485d11562 0x21646fa8301058e)) (q (w 0x17740d8430180c2 0xa8442f85ff1bf2 0x1274224830f14d6 0x232446788d10d2a) (w 0xf2c2c2885d0c3e 0x1a4415c85090602 0x1a3c42a88310266 0x276c418813310aa))) (q (q (w 0xa5a0d8c83110aa 0x149215cc27304ee 0x331c48b43018672 0x18408a811918ba) (w 0x18f630c89f888cf 0x1d0a347c6191459 0x1a462e888591562 0x252a365c18f0fd1)) (q (w 0x29a425f46db81ba 0x13c237fcb591c2a 0x13d2390c3d714d2 0xb923e4c4f31c0a) (w 0x1f241eb8ceb14d2 0x1c8427942e58ece 0x1f2611482e48e43 0x1a8c39083d9126d))))))) (q (q (q (q (q (q (w 0x20c430e874891bf 0x1a54347883091d7 0x20c443086191bd6 0x23f611087ee8d1f) (w 0x16341dc8ded0a4d 0x292c0e0855b0b22 0x1d3c33d86c50e22 0xdd46fc88f90e9a)) (q (w 0x216c42e861d10be 0x14242c285830d22 0x1a3c47e821510a6 0x28b233dc83111d6) (w 0x218430c88c90d2a 0x1dc172468f9062 0x1f2447542e590b2 0x20c442c867b0d1e))) (q (q (w 0x1b342d0467b8362 0x1a6c29e89c30d1f 0x160431ec63d10b6 0x1a4649c84b30c22) (w 0x18f630885850c79 0x1a1c16d80f71221 0x72c42c83110d2a 0x1a4442e863d0fde)) (q (w 0x19ec49c84b30c22 0x18f60d8881d1062 0x217c2338df91445 0x367464b817888cf) (w 0x119c42e41798ba2 0xdc41db44678b06 0x1fd42778ba5077e 0x2e9c42d8a690a42)))) (q (q (q (w 0x23ec102885d0b02 0x5e423387ef05ca 0x273c4e1868f0a76 0x1a6c45f899d138e) (w 0x18f443083110d2a 0x207442c89390966 0x18440d8883100c2 0x1b6c48841798cf6)) (q (w 0x1fbc49c8d510966 0x5e411482210ece 0x20c403088590cf6 0x1c846f241798362) (w 0x378c41842e590b2 0x31745c18916876f 0x1d9c3d28b4b1a76 0x11ec0a681430846))) (q (q (w 0x2a6427882e50f0e 0x5e441881b100c2 0x1e1c0a1855285cb 0x5e441881b105ca) (w 0x5e41618e0682f3 0x8dc70341b180c2 0x6c60bc81b1062e 0x5640548679049d)) (q (w 0xb962248aa8849f 0xb7a233c33b13d1 0x153c30145538b72 0x11543c1463d8666) (w 0x107c1b584788cf3 0x1dfa33dc5ff0bfa 0x1e0a347c9fd17ea 0x366a348c9fd147e))))) (q (q (q (q (w 0x17443a146db8016 0x23ae4de88868f93 0x2c4247ec88718f9 0x1dc3b1493f8442) (w 0x2f4a4a5c205128b 0x23da392c3cb0e4a 0x1ab248ecbd3123a 0x21324b4c4ab0952)) (q (w 0x264618e88450fc2 0x122c24380ab0c41 0x276e03d8079075a 0x27c60c28cf918e5) (w 0x17aa4fcc1950fd1 0xc3a4fec5110a1a 0x1dc2511c969176a 0xe2c2454a2d86ea))) (q (q (w 0x12843a688cf1342 0x29ae178800a947f 0x2a56003800d1b5d 0x22522edc5db0bfd) (w 0xc1a749ff93fe 0x18641108b50952f 0x2ac630e8604954b 0x2b9e000864b020d)) (q (w 0x2bda36ec6dd090d 0x1ec2588c23d018e 0x66c0b14baf86ea 0xf1c7064bb58a0a) (w 0x14a60c28528978b 0x4c25fac33b0a55 0xab46aa4c2f914e 0x343554c4d9702)))) (q (q (q (w 0x16c263ec00b000e 0x1d2267cc24707ca 0x18a2680c61f0296 0x2b3a314c103020a) (w 0x1fd431e4d318782 0x17562ea85fc8c7b 0x17f26cdc3e30c89 0x128c3d045b58b6a)) (q (w 0x37360c28d2c9b5f 0x320a6e0cdc1062d 0x114c4664ddf846e 0x209c6b8882c9bc7) (w 0xbf417c8d669bcb 0xa842e28de29bd7 0x37b62a68dea9bc7 0x37c617e82f91aa9))) (q (q (w 0x314a6fac7551bd1 0x359c6fa4c538396 0x1c3e74df5801a 0x23426fcc00d0016) (w 0x219c6fc4e058796 0x3836232882c9bf3 0x383e6ca84651aa9 0x1d6254ac76d1529)) (q (w 0x36ae6d58777029e 0x385e6ca814518f9 0x33a2706ce0d0f01 0x11543c84e1f846e) (w 0x389e03b87689c4b 0x1da471382230409 0x36540a287ac9c53 0xae43f44e179c2e)))))) (q (q (q (q (q (w 0x38be51a87548573 0x11e2718c7551329 0x36744bb8c090a9e 0x11e46f58c089c67) (w 0xdae6ce897706d6 0xe3c45b84171689 0x1d3c29e88dd07a6 0x19aa1c7cdad157a)) (q (w 0xb45214e358046 0x170a71bc29d088e 0x16d267dccfb0a6a 0x14bc44c45b58a5a) (w 0x14dc2234d059a0a 0xa4c21d85388a6f 0x16d46b98d050be6 0x38122dac3fb19f6))) (q (q (w 0xbec4764cfb91c2 0x2f040cd89b891db 0x2f040168a049a0b 0x5bc4fc4a059156) (w 0x1bbc1e68cb093f3 0x2c0038d689c73 0x16ec2da86ec9ad3 0x14c4296836b053a)) (q (w 0x17446ce89770a9a 0x14cc49a847c86d7 0xd7e221844706be 0x17444bb86ed0b75) (w 0x110c2d284468b6b 0x24d6657881e8b4b 0xf2c2758c7b0ddd 0xac21d8aa698f7)))) (q (q (q (w 0x88c4748c748877 0x283629e8a0c91d3 0x99658b82650fd1 0x2c5e3b08a2f0ee1) (w 0x217263ec7ad18f9 0x115440e4e3b9a2a 0x7f42c34e3d8f02 0x1ddc22a87a49c7f)) (q (w 0x78650b81e09c83 0x319250bc07d1405 0x2dd2721cd070336 0x3745c14b7580fa) (w 0x391e6688cd29c8b 0x3082724cbfd1059 0x392e1fd8119137a 0x222726c5b90a71))) (q (q (w 0x67c64c4e4f809e 0x13c090419f800a 0xe2728c139027a 0xe6049809906d2) (w 0xda634987990d61 0x38409c8e4f0279 0x395662a813c9ca7 0x1dd272bc0e1033e)) (q (w 0x1dc3b94e5980ee 0xdbe0de836e9cb7 0x31fa72ec1fd113d 0x135c6394c7f90fe) (w 0x32ce26a8cb298e7 0x37da6f0c61d1bc1 0x187447b44cd899a 0x2b762688adc91ef))))) (q (q (q (q (w 0x28325e2c6171789 0x10646a34a0d8c2a 0x2f360ab8bcc9a8f 0x365a660c1131981) (w 0x5647054d9784be 0x134e2698dc49bef 0x24724c5c1591315 0x5b465c491d8c3e)) (q (w 0x276e26a89da9973 0x1725a2c9fd1689 0x140c2dd405d8282 0x2b7630b8adc9b8b) (w 0x33ca268c4d11789 0x175c4b94bc589aa 0x1c9630d872492e7 0x2d4249fc61d127d))) (q (q (w 0x15ec59e4b518c32 0x33ce1e68c72967b 0x350a62fc05318bd 0xcb41c34d4381ba) (w 0xe1e4e884070836 0xc6442784cf1085 0x397e0058e429c17 0x309e5c58027184d)) (q (w 0xc5c17f82371b55 0xbf44708e051c2e 0x398626c82ff05f2 0x2c00383d5001d) (w 0xf5617e8953001a 0x36aa731c4d919f5 0xbfc70b4e6585fe 0xb0c15f8e6305fa)))) (q (q (q (w 0x94c72f4e619cc2 0x1fa40d6826504a7 0x270418b82f905fa 0x7f41778e61058a) (w 0x2c5e5558b1684cb 0x2c5a72fc5630a09 0xb0c18b81ad17ba 0x232424e86ef07aa)) (q (w 0xbbc17c8abd11a2 0x2c5e11b8d0887ab 0x13644708e6507a9 0x94c6f185bc87ab) (w 0x7a424e89530eaa 0x35542298d671c7e 0xf5417e8b170362 0x94e17c826505de))) (q (q (w 0x13644708e651c09 0x254c005869287ab 0x7a4075849d0a7a 0x35540cf83cb1192) (w 0xf5472282fd162e 0x7f4129858111c2 0x672129c2f909b2 0x94c162831706d6)) (q (w 0x1332129c4d904ca 0x283443742658fba 0x290a1b5c8690ed2 0x1ec21eaca411a5e) (w 0x2f7651786890202 0x395c62a82c318d9 0x3262ac0e1027a 0xbf458b85a50662)))))))) (q (q (q (q (q (q (q (w 0x2f0c6828e4f0176 0x13c17c82ef18aa 0x16960708139027a 0x13c6368d391371) (w 0x34160708139027a 0x2e2c1fd82ff0241 0x4e409e804f1372 0xd7c0cf4d0981c2)) (q (w 0x16941778d0907fe 0xb1468282c301c2 0x7f426c82531a0a 0x16960048c5e84a7) (w 0x31ca697c07711f5 0x1dc2d08de391ce 0x395e22c87569c9f 0x31d2730c4b30e85))) (q (q (w 0x314443b4de39bc6 0x399e48f8c7298a3 0x39a60e582230ee1 0x24c2636cc6d1c85) (w 0x2a7423d4e6b9bb6 0x27841ee8a9d89ea 0x39be1c28a6e9cdb 0xda2738ccff1039)) (q (w 0x34e409e4e739a06 0x35346d34d3981ba 0xc5a73ac31704a6 0x353617782f91a9a) (w 0x10d45df833b10d1 0x39e61df8c729cef 0x15c430686cd0b3d 0x39ee59484f08d9b)))) (q (q (q (w 0x127473d4e7d8966 0x39f46fc83e517d2 0x1d3438e89a10d9a 0x320c47e8c7d1192) (w 0x85473a8d4d1c0e 0xc5c17782fd05fe 0x55c32246cd85f2 0x33c59284a7008e)) (q (w 0x382c5f4848d0196 0x11641f28d7f0202 0x1d344d0874f0da2 0x342c083689a9b) (w 0x254c2bf80070016 0x35346fc84b31cfa 0x233428685450b8e 0x31f44f084590ea6))) (q (q (w 0x369c47e8d951906 0xbf417f8df11c0e 0x1b3415082c305de 0x35a21b4c2f904a6) (w 0xbbc17e87e9035a 0xda416289c1062e 0x11643cc436985f2 0x35361e78c728d9b)) (q (w 0x35fe43b8a2f1041 0x14f403b83cf1bc5 0x20744168761104e 0xc40318ace9bc7) (w 0x2684047808d090e 0x1b1c35f803b0c82 0x207c1ba83b918da 0xd4454c849d0966))))) (q (q (q (q (w 0x20743c08e6d0282 0x1dc41487bf1046 0x1d843cf83cf0ec2 0x38fc10a82ff162e) (w 0x8f412982ef1afe 0xb0c18b81ad163a 0x28bc5ee886a80c7 0x2b5c2db8954811b)) (q (w 0x13c454c81f71a1e 0x18c04684b309e6 0x35fc17f8b1702e2 0xc5c0d68b1d047a) (w 0x94c16182ef06d2 0x182c4888df880c7 0x16f407b81010a32 0x28bc0e5823d164a))) (q (q (w 0x320c6d38d9918fa 0xbbc17e82ff1bd6 0xda417c825300c6 0x31dc727876a80c7) (w 0x23642a8c511162 0x16de3d7810110d1 0x11240ff8e7909e9 0x16dc19d84350a56)) (q (w 0x292c48f8c631506 0x1d4430986890da2 0x182c3a184f90e9e 0x39b41948a990966) (w 0x8f4063808d1bc6 0x8540d68b1d053a 0xb0c58b831705fe 0x1604177855504a6)))) (q (q (q (w 0x254a046c36900c6 0x190628c83311cc2 0x18243058a8d0add 0x1b6c3aa841d0b7a) (w 0xbf46f58da70c82 0xda41298063011a 0x9640b0406385f2 0x20742298820811b)) (q (w 0x216c22c879086d3 0x20b44618820883b 0x1fe03f82128c83 0x1b8240ec3fb092d) (w 0x2d845f448c38b06 0x2a0e343892705b2 0xfec5288a61160d 0x1b2e0b786ca963b))) (q (q (w 0x12524fcc2c313f1 0x298431c4b6187f6 0x13921ebc3d719d6 0x393414f44e58446) (w 0x271419946398376 0x2f765e18e52938b 0x38409c80f71649 0x1b2a628cd990396)) (q (w 0x31540314c638586 0x23a262ac2ef0dc2 0x34140314d7f8a7a 0x67c6844de38dc2) (w 0x1b840318de30586 0x1c1a0cfcc5505de 0x35540bd84fb0a7a 0x31fc3f488fd1b32)))))) (q (q (q (q (q (w 0xbf463182f9062e 0x67c2c182ef033e 0xcc46ae8d4e8e0f 0x82c104813b0a32) (w 0x160c5b88505062e 0x36ca104c19f0e0e 0x36543e58d550d9a 0xa8415f82c305fa)) (q (w 0x114c6d342098412 0x20b2105c7cb1aaa 0x128c43742bf86d2 0x23241e580ea86d3) (w 0x1f4c6d98d550a7a 0x67c17c82fd1a16 0xcd40bd89b48d9b 0x32040df87548e0f))) (q (q (w 0xd3c17e8dbb06c6 0x26f4221828f0526 0xfec61a8d751132 0x2f121b1c54303ce) (w 0x4042518bd31252 0x342c70787d29253 0x67c36682f905fa 0x23f40bd8d2c8d9b)) (q (w 0x102262ac7e91b32 0x13c406d84b3097a 0xcd42248445087e 0x13ec1508b0f0ea6) (w 0x14f46cc88fd18aa 0x341262ac74f1496 0x31fe3cc8c638542 0x31f4640c1011789)))) (q (q (q (w 0xd8c24e84c51bf2 0x315463f844909e2 0x320c6aa88f90dca 0xbf46858db31b32) (w 0x160c28282ef05f2 0x67e366819f0412 0x391c17e8c511941 0xbe40708bdd0272)) (q (w 0x27e42c086e100c6 0x3262104c2ef033e 0x34241ff83638a6e 0x1b84031820901c2) (w 0x67c2c2819f05de 0x67e12c8d8480c7 0xffc2a1825d0d49 0x14de1e58c728413))) (q (q (w 0x1dea352c2bb1599 0x1d8a366c92f0576 0x44c5ec4acd829e 0x35c660829497bb) (w 0x54c65f429584b2 0x5443bd4c51991e 0x4ec08b8c9118ab 0x1e025eecbdd18a2)) (q (w 0x19aa63fc81902a2 0x39ca46cc25b11b2 0x20c6d546cd8d9a 0x26e2650cd3b027a) (w 0x2f45e04cc19666 0x11943c14d5d853e 0x29ae1798a6a9b0b 0x323617382f11919))))) (q (q (q (q (w 0x38126ddc1170cb9 0x1e826f1c78308ca 0x1e0c6f1814505ea 0x18143704e0780c6) (w 0xbd43bb46059c0e 0x381c302814b02a2 0xb9c0e089f28c0b 0x44c08686aa93e7)) (q (w 0x38463d81789c0f 0x382e15d879498f7 0x18c07088e118f5 0x1d8a63dc60509b2) (w 0x1b84242883b1afe 0x4fc03e83cb113e 0x1d5a242cc7b00c6 0x31ee0a981511306))) (q (q (w 0x260c6bfcacd0f05 0x1216031848518f6 0x12140318bd9125d 0x383e55886e098f7) (w 0x2f643bd4e4d98f6 0x121463d8e4d02a2 0x114c2218178890b 0x5143c14c7b8892)) (q (w 0x393e08587a11c9b 0xf942664de39bc6 0x34143d0883f02f2 0x20cc40c810916e2) (w 0x23e43a986e50542 0x2cc05d8c7b022a 0x20ec29e8de3125e 0x18c2428ab11bc7)))) (q (q (q (w 0x1dea730c6050dc2 0x31744dc4e738166 0x42c3bb4e75822a 0x398473cc1510296) (w 0x121403186051bc6 0x8841e586569cf7 0x1a4c08487ae9cfb 0x1b8473d814b1cfa)) (q (w 0x18142428de31cc2 0x19dc67d448580c6 0x181624284d9010a 0x1d2267dc4a317a5) (w 0xadc20b86ad1656 0x228c452879911ba 0x27f43a78a4b0a7a 0xc3a15bc8c90e72))) (q (q (w 0x26d40bd829d0542 0x1c7434f88ad114b 0x9944194de38e4e 0x2292132c8190f42) (w 0x23243a786951496 0xf7c19a82651166 0x5e40708c7b088a 0x464702844908a6)) (q (w 0x136403181170216 0xf441e982b684cb 0x181215bcdad157a 0xfd42df426584ca) (w 0x114c5e7883087a3 0x964646818f1c0a 0x67c6834605925e 0x11943c3830f0542))))))) (q (q (q (q (q (q (w 0x1a5430282b708a6 0x288a0cfc0631192 0x2af434a822507a6 0x22cc46487491b5a) (w 0xbcc36d87af0346 0x96417382f105ea 0x21f441d887f0d26 0x18c0cf87d71096)) (q (w 0x1c1c6ae419f89b2 0x36c2a18c7b088a 0x11242298179044b 0x1d3c525892f1c0a) (w 0x5e4112877a8c0b 0xadc224845308ca 0x8963a78a4b0c0a 0x67c11288b31c09))) (q (q (w 0x99424284d900c6 0x5840af82e6833f 0x59c0b582d0844b 0x39cc4dc46059a0e) (w 0x24bc34982b708ca 0x1c1e6d78832856f 0x18c1328113056d 0x31ec7024a23833e)) (q (w 0x67c15b80bb0166 0x67e03182651446 0x2f6432e8c55125d 0x9960cf848500c6) (w 0xade0a581510eed 0x20ca511ce791c9d 0x1b325e7c83d1ab6 0x2cc65046cd80c6)))) (q (q (q (w 0x67c1328a230d9a 0xf52366c063090a 0x181473a80bb1a76 0x2f74366817918ba) (w 0x12140cf82651446 0x2ac4420419f80c6 0x9960cf87ff00c6 0xa8414a43d59b76)) (q (w 0x21044648695061e 0x67c1ea86b100c6 0x9a46be426584ca 0x28fc34483d3081a) (w 0x349c266830f157a 0x1a542518d010202 0x9a647c86e51192 0x67c03187491081))) (q (q (w 0x8a46ed877487a7 0x21bc13487b507a6 0x210444488510fc6 0x67c132882d00c6) (w 0x2cb433b817887a7 0x127424c837100a6 0x1bbc36283d317a6 0x224403188c911f2)) (q (w 0xa6a1e9c19f04ca 0x112459a429b84ba 0x23e436283cb1c0a 0xf4c3588e6301b6) (w 0x42c3da43d3833e 0x21443f1886f04d2 0xf5408c882d1112 0x67c031884107a6))))) (q (q (q (q (w 0x9a408487b487ab 0x20b444488510fc6 0x1ac4031884110de 0x67c13283d307aa) (w 0x67c1ea86b1022a 0x45c358426587a6 0x376c35843d38226 0x54c3da87751a76)) (q (w 0x67c42082650296 0x275c4e4419f80c6 0xca420c8d3684cb 0x56c2d843d58812) (w 0xf941f6448582b2 0x20fc46b883c87db 0xf5452146cd9076 0x1d5c10f88fa87ab))) (q (q (w 0x5844ee47ff8f26 0x288e05e8b2093af 0x28fe21381191ce9 0x2c8605c80bb0b85) (w 0x54e0a981510ead 0x366a5eec4fb1abd 0x135c0bc43e987d2 0x31ee64b830498ab)) (q (w 0x46c646c12718a9 0x34060028bc09943 0x340469bc2e1053d 0x11c46ba8445005a) (w 0x24e40998ca101c6 0x38c2388b549943 0x4e2650c1331942 0x3232650cca101ba)))) (q (q (q (w 0x2552646c0dd1402 0x4cc1fd8d7508d6 0xfcc5cc4d01991a 0x4cc5308afd088a) (w 0x2f0408d86769ab7 0x38c0028197010e 0x340464685871afb 0x14e40dd829c9a03)) (q (w 0x2c6c1a483fb0a02 0x38c680819b0612 0x26f46ad4d01991a 0x366e09983fb14a2) (w 0x5ec14e82a10619 0x1c9c34f8963040a 0x1db429e80771bc2 0x184444587f710fe))) (q (q (w 0x49c21e8b2f1942 0x38c6808d9b1afa 0x3952393ce45191a 0x1c9c6ad8c790236) (w 0x366c00281331afa 0x160464680e31a02 0x1fde49c87279a02 0x2bf422283f51731)) (q (w 0x4f21fac13314c2 0x21a25ccc7f701c6 0x32142c34c7989aa 0x309a646c7f701c6) (w 0x15ec56b4c27800a 0xa7c35d8d01864e 0x4cc5cc80251716 0x1fdc07183f51942)))))) (q (q (q (q (q (w 0x2e663938a71191a 0x1c9c5cc8c270279 0x1da25ccc7f701c6 0x18e47214c8d89aa) (w 0xd240cd80e30006 0x4cc58d846b0812 0x2e6418480050e4e 0x135c62e46398fee)) (q (w 0x1fde2c38d570e4f 0x161c5478119130d 0x18e4282829b0fee 0x46456d8c548fef) (w 0x2572393c1270e4e 0x2e6631c825d0b06 0x2e6454781190271 0x1c9e31c87f70e4e))) (q (q (w 0xfec31c80e11485 0x175c1e847278e4e 0x14f415d8b8687a3 0x1c9c07089388fef) (w 0x1fde30887f69733 0x170a589c5d31625 0x330262ac25d07fe 0x2e6449c8a4307fe)) (q (w 0x2772393c7270c72 0x328608e8b9984b2 0x126c24c84af080d 0x294c2ef44af8266) (w 0x4cc2598a5b07e6 0x33062388dc294a7 0x2ca21bfc37f0929 0x2e926adc4b303f6)))) (q (q (q (w 0x4e26bec32d0736 0x2a3a6cdc0e1147e 0x280e31c899b1406 0x4645018053095d) (w 0x18e4257c99b151e 0x280e31c8d9b0e4e 0x2ec14f82110ced 0x290c1ea80bd1156)) (q (w 0x1c9c501893901c2 0x13cc09942118c72 0x280e08c8ac68e4f 0x366a563c0db1861) (w 0x364c49c4c318c72 0x2be424c4d9b8e4e 0x18e44cd8a8f0232 0xff45124a8f9272))) (q (q (w 0xdfe1bf8a5a944b 0x25f257ccc311b35 0x25f668d825b022e 0x13d46d7c46f126d) (w 0x366c57c8a710266 0x13c5224af98e4e 0x366e09c813d0176 0x1252727c4d50f4d)) (q (w 0x2ca272aca5b0702 0x39862388a610742 0x32645224e6389e2 0x4f4729804f0332) (w 0x4cc2358ceb0272 0x8440708af90c72 0x18e46cd421194e2 0x84607082110886))))) (q (q (q (q (w 0x12bc49c4af99862 0x2072257caf90c72 0x12bc31c8a8f147e 0x24e2257c1330966) (w 0x296a108c4af0422 0x2c6452944af95d6 0x28a22efc1330bbe 0x8a45c34639939a)) (q (w 0x27364e685b0903b 0x2e0a529c1470ead 0xfec5284a8f81be 0x11ac4a98af314c2) (w 0x1d640a6877695d7 0x135626a886a95f3 0x4ca5c1c6111321 0x1c9c6c9867f8cfe))) (q (q (w 0x30c60a1878e8e4f 0x366e07c80fd0c41 0xfe619683f914b5 0x394e0a1814d0eb1) (w 0x1dda5b2c0d916c9 0x301409f4a5394a6 0xc9c06f83f49ce7 0x11bc27a43f58656)) (q (w 0x39d639381331272 0x1b2572c11915c9 0x7d604a809b03ea 0x39d43938a9b0265) (w 0x39d60a6800e8e4f 0x1dc4f94e798ef6 0x2ad43e285bc9cf7 0x37843b847c58bfe)))) (q (q (q (w 0x39fe6f087609cfb 0x182740cde10ebd 0x117c32244d789ae 0x393c02e80330152) (w 0x15cc3ec84c50306 0x14342a3859f0b0a 0x191c4e1815518f2 0x1fdc4a78b870c9e)) (q (w 0x1a5c34c869b184a 0x251c01d88bd029a 0x32340638229148a 0xf641fa890316ca) (w 0xab433f83511762 0xefc3088127087a 0x8443ea84d51272 0x2e0c393813309da))) (q (q (w 0x2ec2019c631093a 0x13b4019867f0f36 0xce49c87270266 0x323456b814d0499) (w 0x11ac5308ceb0742 0x49c21e84f10892 0x4cc53889390e4e 0x18c410887d50566)) (q (w 0x2912126c9470066 0xfd649c80d901be 0x4cc126847109e1 0x2a62126c0331272) (w 0xce099824d0066 0x177a126c0df16a9 0x12bc1fd83f31cc2 0x1c9c09984b312a6))))))))) (q (q (q (q (q (q (q (q (w 0x14bc222445f8066 0x11c46c984f0895f 0x117e019813308be 0x4e226ac21109ae) (w 0x117c108813b1c26 0xce26a80330236 0x2c1a22fc1171305 0x376c64644d58836)) (q (w 0x254461e8e4f029a 0x88430880c707ea 0x1f640c28127087a 0x31e410887d50b06) (w 0x272a1fac0330b02 0xf5c0378c8d029a 0xaac5388727027a 0x6144a38127087a))) (q (q (w 0x1f5449c85830fb2 0x4cc2c08c790422 0x49e4a383f50066 0xf5e0998e630e4d) (w 0x254c3938dbd1639 0x4cc01981270966 0x244408d84d687eb 0x8442c083f5087b)) (q (w 0xcc09384b312a6 0x254c1eb40338266 0xcc09981270966 0x36244c78a288067) (w 0x844019843c87af 0x4cc09384b312a6 0x49e7298a528067 0x4ce3c081430f3d)))) (q (q (q (w 0x200a108c0331191 0xe641c143f58d22 0x135e3ee8bc4887b 0x1112297c1470eed) (w 0x1f822efc0270046 0x177c1a7461187be 0x18c60708677088a 0x1e0c41a84650ea5)) (q (w 0x191e01983f51082 0x2f14327c0330fb9 0x1e240a187a68cff 0x1c9e62088328d2f) (w 0x1e6e41e81510f25 0x2af23eac0771b6d 0x121a3ecc0330c36 0x72c1d9856116ae))) (q (q (w 0x271c493868706ea 0x38e427446878066 0x1f7601983cd00ee 0x54c3c5814d0ed5) (w 0x1fde0a8893082a7 0x19c601981850ce1 0x135e01984d710ed 0x271245ecca91579)) (q (w 0xcd46594939937a 0x253e5aa834e928f 0x9824a8c3d909e9 0x1354675498f87fe) (w 0x1b840c28e2907b2 0x21a443384f50b06 0x161437044d58066 0x271e05a873c938b))))) (q (q (q (q (w 0x253e070894f0889 0x28724e5c1f103c1 0xb244c74a1d9b86 0x27642ff85bb0b7a) (w 0xb2c51d8ce8948b 0x1bee01986fa9477 0x294e583841b1675 0x982538c033119d)) (q (w 0x2e7c3f04b3b80c6 0x2d5e69d8e4696ab 0x2e0e224849d03d1 0x36ca5cfc22f19d1) (w 0x309617b8e1f05f6 0x1ec261ec44903d1 0x310601987e117d2 0x2d9422180e11859))) (q (q (w 0x1d344d08c4098f3 0x14f46f04c418066 0x20cc4348769191b 0x2324620871d10de) (w 0x311c3b44d938066 0x310434f88330f4e 0x311e72e80330c26 0x311c37085851b25)) (q (w 0x33ac1ae843f07be 0xcc169894109ea 0x250449b84bd093a 0x311e4d482d3098a) (w 0x3840908a970889 0x2b7c3c946318c62 0x1f8448d8877112a 0x218a54bc03311f2)))) (q (q (q (w 0x2a5a45ec033117a 0x32a457f4a97893a 0x2b7e41988630f12 0x1e6c43b4aff8066) (w 0x2bfc54b87e11b27 0x1ea254bc9ad093a 0x246c5d088771902 0xcc3a688f91342)) (q (w 0x2b7e0198adf135a 0x40419a88a10f51 0x1b141ef8bc5087e 0x1d3447c8c411342) (w 0x364c57fc03306ea 0x1e9c0a588629743 0x2b7c5d08e139066 0x2b7e623849d135a))) (q (q (w 0x246c43b8d9317a5 0xcc24e88f90fc2 0x131c49c83df135a 0x1c9c45e4ba18992) (w 0x12745d0872790c6 0x2b7e56f8c47135a 0x31e41ef8c47152d 0x2a5e1698adf0a0a)) (q (w 0x170a56fc07d0129 0x2e862218c2d016a 0x23da623c3cb1b45 0x22a44da4e398d1e) (w 0x200c5f4818507be 0xcc41d88410f42 0x1d344d08e391153 0x1d3c52586130d3e)))))) (q (q (q (q (q (w 0x22943d04e398066 0x12245f485b70f6a 0x1114221833507be 0x1a7c5258e3901c2) (w 0x1d34309874f1342 0x160424e85830dc2 0x22964d48033152e 0x184c34f89ed061d)) (q (w 0x131441a887b135a 0x383a452c8a50066 0x229441980330b06 0xc9c58148a5952e) (w 0x146413085bc93db 0x253c38181770a26 0x13644d68ad0929f 0x177c0cf4ad18066))) (q (q (w 0x2292581c03319a6 0x38c5a048a595a2 0xcc45a87a895a3 0x22d44a08936916b) (w 0xb4c24e8b0707be 0x2fa457c88a89683 0x23e43a786e51496 0x33ac2c180e10dc2)) (q (w 0xf7c481832b0652 0xcc27a835d087e 0x12742c08b4113da 0x26d2454c8a5152e) (w 0x25840c28657075e 0x391c370880b0442 0x1d3c5258b650b06 0x22c46f0876b0066)))) (q (q (q (w 0x160443a88c90e3a 0x22a4262887b106a 0x1da2454c033152e 0x13d43d38ceb028e) (w 0x20cc43184bd098a 0x22944d488a910ce 0x2b642bc85a09153 0xf2c0f4853d08b6)) (q (w 0x1eac3d187af09a2 0x1c743728be90f6a 0xcc46488f90dde 0x20cc0a587a689a3) (w 0x106c265838909a2 0x16044f68b0707be 0x22944d48555093a 0x15e645484d9152e))) (q (q (w 0x253e2c08b65129d 0x277c22283470ef5 0x13640a881531bb6 0x22a42bc894f16ca) (w 0x15e61698a97114a 0x20ec420853d0c8d 0x26a458184d90af2 0x15e654b88a90b02)) (q (w 0x14142de828f0f89 0x25dc49b854b1896 0x191e2e885fb1b86 0xb32257c0e1095d) (w 0x25dc25782cd84ee 0x12be2e88ab50bf6 0x1414318890b0b79 0x25dc2e88b65095e))))) (q (q (q (q (w 0x191c16989ed0c63 0xffc39e48a58af2 0x312c2828d130b7a 0xb4c45287030a96) (w 0x17442fd8dc312ee 0x384166473d8af2 0x370c49b82cd9896 0x25dc2e88ab50bf6)) (q (w 0x22944f68a1c914b 0x2e1a452c5810ba2 0x22a641a861d18ee 0x253e0a98d7f1069) (w 0x1cf445282cd0e05 0x17ec55a8dc312ee 0x2cea2bcc5790ba2 0x222c30a85bd07fe))) (q (q (w 0x24dc0bb8513137a 0x2bfc43b473d8066 0x14cc63c48a59356 0x36ac4674a97887e) (w 0xcc4d588a50796 0x218c6d588bc914b 0x16f40b1863b114a 0xe7c1d382f904c2)) (q (w 0x113454b841b0996 0x26ac03182d3093a 0x16f2452c03316ca 0x2d9445285051c5a) (w 0xcc4d5806305a6 0x22962bc82d30e7a 0x1392389c1cb0e25 0x310443587691c4e)))) (q (q (q (w 0x185444a44e58066 0x233e30a886e917b 0x1b8427288bd0e26 0xf7c2de8ca509f2) (w 0xd74070843f04c2 0x2d9427a8e5119d6 0xcac19482f905a6 0x263c2dd44e58066)) (q (w 0x1c4e2c28505194a 0x16ec4c7c9390a09 0x27b254bc329064e 0x15e424e88a509ca) (w 0x1396305857905fe 0xcca452c98f1741 0x12f4260873d0a32 0x1d6411186568e7b))) (q (q (w 0x12245f485b70f6a 0x263e01988f90dca 0x135429e8185115d 0x1356437880910d2) (w 0x2fa411189650dcd 0x1ed46dc87751cb2 0x13e426a898f0c2a 0x10fc1ef860b0b7a)) (q (w 0x1d041df8ceb06ba 0x16042c186e109ea 0xcac25e849d16ca 0xb4c2bc84e50e7a) (w 0x185444844d58066 0x26ac26888b4915f 0xdac4798e2889a3 0x394431d8c3e86d7))))))) (q (q (q (q (q (q (w 0x2024434818506d6 0xe7c1d384d110c6 0xffc20d84cb0712 0x27b42c08b0707be) (w 0x1b842aa849d09aa 0xb4c2bc84e50b06 0xdae2bc82ff0066 0x134630a83cf0ee9)) (q (w 0xb4c1b585431a11 0x37ac522436b8af2 0x15e41b585d1156a 0x27b423e436b85a6) (w 0x25046d784d5883e 0x220a272c2d306d6 0x36ba2bcc9bd0c22 0x88457746119282))) (q (q (w 0x202a31dc83d0f62 0x31c070823d15ee 0xf7c2e28a550b7e 0x21cc24e87e1119a) (w 0xaec479c03310ee 0x21d24a0c87b0f16 0xaec4a085810f32 0x112443d88350f16)) (q (w 0x132426289a906d6 0xdaa4a0c03309ca 0x131439389411706 0x139624e89a909ca) (w 0x202a393c68f0625 0x21ec03188f30566 0x11bc39e48f38066 0xdac27284d50e7b)))) (q (q (q (w 0x23cc3c5494185a6 0x1cf44d589410992 0x13941b5844905a6 0x2d1427c830091e7) (w 0x104439c8a4b0b76 0x2374464874f0b8a 0x21d4458838907be 0x12742c084cb116a)) (q (w 0x21ec20f84490b46 0x23cc39e89ab108e 0xcc169836b09ca 0xdaa180c4e505fe) (w 0xbfc18084d909aa 0x7a4431430189ca 0x36bc224849d09ab 0xc06180836b10ce))) (q (q (w 0xb6411e8d6d1329 0x1b9c0e586370dc2 0x367c0808bc50c6a 0xcc23888770f52) (w 0x1a1e34386ee89cb 0x1cf6019861b146d 0x121a31dc6870c75 0x16ec1ef8be9175e)) (q (w 0x18ec37085850a0a 0x112439e86ef124e 0xdac18085d109ca 0x2a0a31dc033093a) (w 0x1a1c3d888b58202 0x1a1e39e80330dde 0xb1428285b51a79 0x174417c87130b0a))))) (q (q (q (q (w 0x232670d85048e27 0x18ec34387130dc1 0x1124169849d09ca 0xcc1b583010ba2) (w 0x11c4224849d09aa 0x1b9a26ac30106d6 0xbfc2438839172a 0x1e3c1ef82a106ea)) (q (w 0x219c4de89c11106 0x127426a870310e6 0xdac180847308e2 0x14fc1ad44d58066) (w 0x3bc35683c90672 0x1874188830f1656 0x193409580c10186 0x4040a18a830d2a))) (q (q (w 0x1e2c3d48875106a 0x112443888470fa2 0x30e01985d108e2 0x2aa2077c0331169) (w 0x1e841adc22102a2 0x160c37080ef0eee 0x1124061873d0dde 0xc5a061c0330ba2)) (q (w 0xbf46d382cb033a 0x112406182f903d2 0x88446140c388e2 0x51422488331552) (w 0x30c43187890f4e 0x160420f84cb0712 0xc04238849d09aa 0x4aa077c03306d6)))) (q (q (q (w 0xdec060833f1b36 0x1c5438b86b70c86 0x2b6439281ef113a 0x194c4ce89c30a76) (w 0x1be437786f31b3a 0xf2c5e981a30596 0x3bc17e82f91bf2 0x1e243d38869028a)) (q (w 0x211443287cd10c6 0x160426583890186 0xc04238841f093a 0xcc26a855506d6) (w 0x1b841ad88388187 0x21cc3c7858305fe 0x11cc26a80c30e06 0xdac224830108e2))) (q (q (w 0x1d5a061c033093a 0x50c0a3877b08be 0x45c4c18e5281df 0xc0607787770d56) (w 0x37c09e8081024d 0x23621adc9430602 0x2e1a1b5c66b14ae 0xf3c3ea437b879e)) (q (w 0x397441e876306ea 0x1b7447b445f8066 0x1dc658869489ab 0x3844be89b889cb) (w 0x1dbc0c2875e8a7f 0x1d8c1ba87dc8c77 0x23fc4ee464d907a 0x66c071866a8d0f)))))) (q (q (q (q (q (w 0x1b7663f88208d6f 0x1dea3e6c7e110ed 0x286445447d59bb6 0x88439247dd906a) (w 0x13a44bf864c9153 0x76c0af464d8066 0x127463f8bfc916b 0x30c461c821105a)) (q (w 0x106c20f8b0691e7 0x17b615685ec9283 0x2f221b5c47d06d5 0x364223ec41b084a) (w 0x106c21289bf156a 0x20b430c87e0884b 0x207c24e88190c8e 0x12f445283df1052))) (q (q (w 0x25964128daf0982 0xee24bfc6150fc1 0x1d84370807719da 0x25fc416498f8066) (w 0x25944a8898f0e26 0xdd424386e3123e 0x1274452882907be 0x24dc25e84c1103e)) (q (w 0x259601988251b5e 0x17b434c81330625 0x209c0c2853d0442 0xab42c186e10b02) (w 0x2064400882d0c32 0xb342fd497f8066 0x1744166c9771566 0x20946d7893712fe)))) (q (q (q (w 0x25fe0618965098a 0x185429e8a0b18e9 0x1d8403b882d1412 0xcc2c186e10186) (w 0x2acc17e8d8a931f 0x263c2e882df12ee 0x1b842c08827030a 0x25944bf858312a2)) (q (w 0x200441289371b5e 0x2d524b2c0330186 0x2e524bfc8290a0a 0x139c3c086f90556) (w 0x1e7c0a5849d0892 0x27124c7c0331042 0x263c4bb82a1123a 0x200424e879f0296))) (q (q (w 0xcc49688191042 0x1c0c2368b76937b 0x17444bf89bd0992 0x209424e892d1186) (w 0x230e0618965103e 0x208472481450f01 0x2594061849d0f3e 0xf7c61e88a4937b)) (q (w 0x20b430b88290fc2 0x12744de84c9098e 0x30c40f89651042 0x17ec2968a44898f) (w 0xbf46ef8098914b 0x1bdc0a483a700de 0x2294224846d114e 0x127438986e112fe))))) (q (q (q (q (w 0x207c4148375104a 0x30c30d85d105f2 0x2ddc4bf40998066 0x264264870308da) (w 0x230c26385d10c36 0x208440f8825093a 0x23ca04cc0c312ca 0xbfc4de414992ca)) (q (w 0x263c50e41498292 0x24b440c85d113da 0x359c13b8976898f 0x1c0c181846d1566) (w 0x200441284c70992 0x131e71182df0ba2 0x190c07f80c10255 0x62438a87170c42))) (q (q (w 0x2e2429381ef113a 0xb2c6ce853b0e4a 0x194c456865f0346 0x1be43778deb028a) (w 0x11b427187810712 0x27b43cf8a1d0892 0x207c3df8825093a 0x13e42e8881b1046)) (q (w 0x20841e5861b104e 0x388c26382ff0066 0x2642aa814905be 0x266061880112ca) (w 0x222c41c86190af1 0xcc3a740c190ce 0x1dc411e8e7a8293 0x45c4c182211442)))) (q (q (q (w 0x20f43c986b501de 0x389c4f941898f62 0x8845108983047a 0x30fc3c4898501de) (w 0x6243f087a71066 0x31c2c286e1089a 0x26a40198345088a 0x1134180872681df)) (q (w 0xf7c1ff80ee8313 0x30449b8daf1272 0x26425e84c1093a 0x1b9c34f818881df) (w 0x24e41ef83ff090e 0x200c1ba8daf0442 0x3bc404880f1026 0x26424e85850dc2))) (q (q (w 0xcc4d484bd0982 0x1a140638b9c81df 0xf7c3098a550b86 0x626019849d0fc2) (w 0x2072180c60b0b75 0x1dc429e8ced0286 0x131e3d8888d0f26 0x14f40a3822906f5)) (q (w 0x1f843d388690ed2 0x62444a44c7898e 0x62441e457990de 0x25442bc84c71066) (w 0x1304348830107be 0x36bc49b85051352 0x2d420c4c49d0182 0x3bc0c443018066)))))))) (q (q (q (q (q (q (w 0x270c4a88e808313 0x2044401853d0ea2 0x24dc6d78189102e 0x3bc4d4849d0182) (w 0xcc55240c18066 0x62601989c501df 0x3dc5788b110271 0xf7c3a689a1178a)) (q (w 0x131e019849d0fc2 0x131c3d8814b10ed 0x6264d682ad0312 0xcc3da8e0310f5) (w 0x24742c287f08af3 0x6243d388630296 0x26b424e8579055a 0x20d46c281e88313))) (q (q (w 0x30424e81891082 0x200c0a58c468313 0x62440b879d1016 0x62601980c1093a) (w 0x1f8455e83df1611 0x1a4426345798066 0x1ec40a5883c898f 0xf7c58487988c87)) (q (w 0x21ec43a89710f9a 0x1e4a32fc033135a 0x223415683cb118a 0x197c2bc8895107a) (w 0xc3a2bcc033135a 0xab45e986f90d3e 0x15e4437883310c6 0x190c32f4579935a)))) (q (q (q (w 0x384c4d6849d098e 0x3040c489ed0af2 0x380c4014189893a 0x12740c4879d1016) (w 0x30601980c1135a 0x14f418985ed0d31 0x222c1108c4d030a 0x5dc0b8817510fe)) (q (w 0x198c3574189926e 0x60c1bb834303aa 0xee41dd820303da 0xf3c03b859f040a) (w 0x17b20eac0330ede 0x396410243438a7a 0x270c0ea81850686 0x1a6434d88bf133a))) (q (q (w 0x1a4459783130d2a 0x1b844d4842712a2 0x756019846f06a2 0x61447b83430d31) (w 0x7544378869055a 0x26a42aa80c30312 0x3042c085830dc2 0x1dc33a41898066)) (q (w 0x1d8c72e81d5879e 0x61429e89510687 0x20ec42089371b5e 0x1b844d481891072) (w 0xcc06085810b06 0x1a3c1bd875e8313 0x36bc29e822112a2 0x203c4088803126e))))) (q (q (q (q (w 0x1b844d48189102e 0xcc06085810b06 0xdee61887ac8313 0x33ac40181850685) (w 0x21046d7853d09ea 0x6241ad88391076 0x16044d484bd0dc2 0xcc04c80c10b06)) (q (w 0x1a640c285ec8313 0x247447b88751162 0x1a4448e44c7855a 0x26b424e84c710f6) (w 0x15e629e88a8898f 0x131c40b880b1022 0x160424e85830dc2 0x131e01981890182))) (q (q (w 0x131c15b8c490f51 0x199438b42b78312 0x149c56c84ff113a 0x1bcc10c88ad1386) (w 0x14f45e987250dde 0x132c3708389030a 0x168c24e89410b06 0x210441d89ed0aaa)) (q (w 0x20d47268033106a 0x160415b87a11006 0x26417a81890182 0x62601989b68183) (w 0x30215bc2110ddd 0x1d2a060c09905de 0x11c432344c78066 0x191e0d9819c8c87)))) (q (q (q (w 0x287432fc6ed0271 0x161428285bb140e 0x190c4f685d10132 0x197c3e246638182) (w 0x109232fc5bb140e 0x2040b34425883e 0x8e40dc809700fa 0x25e2968d671b3a)) (q (w 0xf2c554864d1065 0xcc72e861b1b56 0x54c27289c88473 0x1dac63b8d9f0c3a) (w 0x112411c8877106a 0x25c6ce85fb0542 0x161c37085d10a5a 0x12746cb865f0066))) (q (q (w 0x174417982f10cc6 0x109426583a7073e 0x25e06086430132 0x24da11ccd671c61) (w 0x144c2e88471059a 0xb36060809705be 0x109641a81530fb9 0x39742128dab0e49)) (q (w 0x14ec0de809d084b 0x6f61d3839f093a 0x61430e8153132d 0x3974405883510ea) (w 0x1d8c329805c89cb 0x1f0c41787a10f06 0x36ac39e8aa90df2 0x59c037801109ca)))))) (q (q (q (q (q (w 0x1bb407b8117027a 0x11240d185bf05ce 0x109428689431cba 0x1a1405244258066) (w 0x2aa437c88031076 0x1bc2728dab0e7a 0x109411e82e10276 0xcc22486e11cba)) (q (w 0x367415081b9013a 0x1274323856b037a 0xe9c1cf85830dc2 0xbcc6b38ab50996) (w 0x16044f6894105e2 0x25c16f8099059a 0xbbc01980c10ba2 0x25e04c82f50132))) (q (q (w 0x209c29e89511cfd 0x270c47b86e10b0a 0x121c37386e30d3e 0x20641ba8a9707be) (w 0x2660198829105a 0x24e437083df09a9 0x3792052c0330b0a 0x2642e280a511b6)) (q (w 0xdd409987810576 0x20a441688190c32 0x12f430889370066 0x266412849d0982) (w 0x107c19a83df0de9 0x249c37d88a1090e 0x12745e986ef133a 0x2064410814b06ea)))) (q (q (q (w 0x1e7c04c89ed0066 0x2660618829103e 0x231448e89c5104d 0xf2c3c08c7f0576) (w 0xcc4108819105a 0x30c24e8099098a 0x2963058ad28133 0xcc1ba8c87090d)) (q (w 0x1adc2a1853e8183 0x29428985051b5e 0x14fa0dec099012e 0xb3604b80990d6e) (w 0x26416685050149 0x25c0de8209012e 0x4cc19a8de28133 0x3844a884451cfe))) (q (q (w 0x1604413853d0c32 0x20644128611126e 0x30c04b8099105a 0x52c2bc8826837b) (w 0x1b840de88210b02 0x20b404c849d0b06 0xcc061879f1032 0xaec29e8640837b)) (q (w 0x2b44224878118fe 0x20842c0819f104e 0x12740de84c50e06 0x18644128099012e) (w 0xcc061882d1032 0x150c568853e837b 0x29428989371b5e 0xdaa052c097037a))))) (q (q (q (w 0x27b42c0858301c2 0x6f404c847d014a 0x2660de82f5012e 0xcc416861500c5) (w 0xbbc06180970132 0x1a7c4ad40998132 0x12bc22484e70df2 0x26424e85850dc2)) (q (w 0x20843cf814b125a 0x29601980c31032 0xf7c60a84490c61 0x52c05285050b76) (w 0x174424e879f13da 0x207c41483751032 0x264321892d1042 0x2652052c0330186))) (q (q (w 0x152c6258505051e 0x1c0c23689770bf6 0x174404b80a50992 0x29606188250132) (w 0x174430881d3126d 0x88417241bd904a 0x27b42c0814b143a 0x12743cf81bd1042)) (w 0x1b8406188190ba2 0x26404b80a50b06 0xa58066 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(23,891813343278465159),(25,95),(27,954875282531164297),(28,6494010598407284031622),(38,918845935957803149),(46,386577386038278509654456906192164514570246),(48,117660227911766),(49,1116998822741934174),(63,6494042137350181625995),(70,842273747645841542),(75,1094496220117393590),(76,1117026313083502807),(82,73450397984372231138394268),(87,130869245464505973024653331),(96,3948017612972844777486),(97,1094496220117393467),(115,673497714993779046120530518030),(117,15200986377992186560592),(119,544971292731105312),(136,1058466873409249419),(147,85771571175457),(153,837755296960430113),(154,84672462856331),(164,3440768),(169,123154966519841),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,117660630597718),(191,2089335797133173826439968242941962),(192,13208413748962376736809),(196,70375254491168),(197,88859922021831174867181574),(198,2068969203979630533421375311396870),(206,1121529913314574513),(207,74961887142613322904117342),(208,55012618834602977764950150),(210,133605830860978),(211,1094498417932353582),(212,2312442300053332916468614301057042),(216,117660227608662),(218,936858133631975564),(221,15638143161),(227,1121529912375042229),(231,136901546647657),(232,10994520702001000833034),(234,4722834883622325239825),(238,1058448728716075162),(240,102266259734699),(241,1053937981860438154),(242,1053944578930204810),(243,133605830877365),(244,6510313560),(249,869295894830579856),(250,62871669594184056575180936),(251,130307833077937),(261,74961665921321318558793817),(264,3383424),(274,842257802512646278),(284,9187573048773214306472),(285,12618009843415447429145),(294,14497276039),(295,282270278373146871828672757766),(296,8412557571359201657000),(297,7121267441558950232111),(299,1121529913046163637),(304,837769598330101906),(305,1089971177462849682),(306,38689094508318756245340177),(308,174241189181094296528754438424840278114333),(314,74055635513298410416554126),(317,990908476791406732),(318,136904768422069),(328,136904768413877),(330,842274297670394003),(333,1094498968963309715),(346,11806492703664101392409),(347,2891904),(348,1089973376754573478),(350,1094477526137757862),(351,9150593984536695742522),(367,1121529913650462902),(384,544971292731113504),(388,1040449725516931207),(401,8929206035155875692742),(402,14794739153262386675778),(417,58033752580313359940182054),(429,968376734691368993),(431,74962366974181505328890006),(433,8523364151434700570771),(436,9150566911255912357917),(439,15637487750),(445,125904550895649),(447,1053963273782313099),(451,73148646149317537614151818),(455,21270102386402158305289705548858015776),(457,1630361895557636173),(458,124523344331401877609070604),(469,119311374540951),(472,2434136767347830231678982132613144),(473,1414189110826254383),(475,963875879145185297),(488,133605092925618),(489,1116995522328051832),(490,73148498570861897797746822),(491,4243016880121228509206),(499,1508769654561849426),(500,19109680895795185690677187267669344262),(502,111829881547431942942285874),(503,282280555275775397087943393298),(504,12470512453668838203410),(506,1116998272918487097),(507,972895731307430035),(508,1094503367077224661),(526,1035945570160394329),(541,14564253847),(542,128657693294795),(550,127008090284167),(559,70729244645748489603899434),(563,13208332681419566800943),(566,1121521666105204940),(577,125359426830536),(578,203417369329699),(598,247616118703174372530829410332),(607,8412728726288996737169),(611,576511335945879578),(614,12765583798204147130397),(615,12618090910408166268998),(616,136349106577489),(617,100953940049925980071526414),(619,70730425165314363635752986),(621,1504253958830006342),(638,1089998668676251814),(639,194621209395299),(640,16242262243),(642,15705358563),(643,16242229475),(644,1859759),(660,13208337187767973240879),(663,702597278212489233),(667,1504258906900848654),(676,13282196222757367775272),(680,128108541313192),(681,9187573052623585460403),(683,108203325458526339015991366),(686,1914089222441812010),(703,130307833036972),(715,316949223642192429954210660384),(722,73148092724462484783751307),(730,9187573047676252913815),(731,8486484144393913065499),(741,9187514477789004079272),(742,1675403390463148084),(743,112443752355270242096021554),(746,1121529913448792245),(748,8296332500252484392701897606357010),(749,136903694917816),(751,118761685377159),(754,221207),(756,111225898316013242266624048),(758,8539496120686536751460355525763110),(770,9150449852303505703046),(777,28992077918),(784,14351864145614343323654),(785,14698127502),(786,10537255051),(787,14315123789751604543522),(788,122407096840672632358789126),(789,15089733908562725388294),(790,15089887040847405711394),(791,3947868970543292301326),(793,3023169),(794,28413151371721600143802394),(795,3547451),(796,1670898687632924698),(797,8486322008206566809616),(798,75264118800224048507191465),(799,3514641),(802,2028448957264014187361744988487686),(803,1121529913314517161),(804,3514649),(807,2842752),(808,123324084731801904668377138),(809,3547421),(810,14794739135668052885538),(811,4722911475055714762800),(812,3187043),(813,1062978719843696715),(814,11745312907),(816,3350823),(820,163425616307353245215308726278),(821,1094477526070509718),(824,4722830383870988599310),(827,118209782169742),(828,864744460742484032),(829,9187577550176570228920),(831,576519582350270490),(834,3547447),(835,73450877460084016599351430),(836,576512433309761562),(839,136351656190009),(841,1035908187906162790),(843,981870486714064929),(847,3547457),(848,14647165200672710262850),(849,136904500322512),(850,36573806468974221193379865),(851,14942313105852063088706),(852,1089951383434608754),(853,702641815480746012),(854,15052993570294320398402),(856,1116972981198831736),(857,12618090917005437370455),(858,1053922586415644778),(860,9187573053174482428104),(861,136355885244595),(862,188431),(865,576519582283071502),(866,3514703),(868,3187027),(869,8929061902373466005673),(870,4908922549542408554641803662852134),(872,3449175),(874,3514711),(877,1026919682631098536),(878,1008911882129981473),(879,2332704912893443004169322554933273),(880,11677712430),(882,3514715),(884,4722884453457749278807),(885,916177787583101432530488442964),(886,119861331779735),(888,2892057),(894,911191878703055571515830378599),(895,1121521666641600657),(897,125359158263965),(898,1508763056686776390),(899,8043645193034236928064),(903,136903694131305),(904,3416427),(908,130306826453197),(909,12322906983029065572432),(912,1121521666642116753),(913,12322888963682014994439),(915,96723215973956399202172960),(916,136903694032953),(917,3416435),(918,3449203),(923,2842959),(925,9187573048775831920855),(928,102266796662930),(929,9003105606939157643476),(930,824256598411174023),(931,32342566118351713927315536),(932,576512433712398368),(934,27918336094),(936,28455207006),(937,4722911475605470642232),(938,1026919683100868776),(941,15101198429),(957,80273610948632),(972,4722911475055714828344),(973,1053947873035296801),(987,123159866687693),(988,61146942240142593863819813062277922882),(990,819735405792378934),(992,837749804301860922),(996,9187573047676253159636),(997,963869287847886934),(999,981864992377716826),(1001,1008912431484043360),(1002,707145415577878552),(1004,53332488683552),(1008,576519582350270546),(1010,117659959246994),(1012,8929061902373466046630),(1018,136904634466517),(1019,67705232969259177191153689),(1021,1950089428668301334),(1023,747786511201772201488668622862),(1100,1094495120471548102),(1101,1008901983707070513),(1103,105564794388529),(1104,183624952004678),(1105,196819561537603),(1107,125359158403281),(1109,1035943925054292115),(1111,136354877939814),(1112,1117019166458323040),(1113,1117019166458298457),(1114,842269349062525062),(1115,3449209),(1116,3088705),(1117,1058466323049701515),(1118,136355146375274),(1119,3383599),(1120,16617195862012337758505627821839409158),(1122,299612622926008835875686055961),(1123,1693419988130259032),(1124,75264635336085756714516649),(1125,38690090808156164995727385),(1126,4722911482202540408888),(1127,136354072633434),(1128,4722803383716452892704),(1129,222108463186019),(1130,3481959),(1131,38689869460746878073749542),(1132,73450729886136376067539078),(1134,544999333499224152),(1135,136904500322449),(1136,136354475982937),(1137,100615380738099),(1138,1026940026280878283),(1139,3023183),(1140,576517933216686097),(1141,15369650290),(1142,1026926829188128907),(1143,11142297321521979711530),(1144,1035894441594331193),(1146,136354474958935),(1147,1441187618644942880),(1148,28723642462),(1149,11142315338119512449038),(1150,1089970077414260850),(1151,1094477525801844870),(1152,10335936647),(1153,118211527385238),(1154,15101288664),(1155,38689611192819047526432838),(1156,1040450275608158358),(1157,837771247731761298),(1158,38688024570136484945068058),(1159,995401077208334400),(1160,1026944424864342170),(1161,136905506832562),(1162,10536615994),(1163,963850593868234838),(1164,1053958323832209555),(1165,3514721),(1166,3579082717203257483296),(1167,3481935),(1168,93693927983656080322551830),(1169,2744623),(1170,3449143),(1172,3948040130969437732893),(1173,3416379),(1175,864771402066083904),(1176,1008886590141939808),(1177,837755852756664378),(1178,8265123232005697019962),(1179,125359426871496),(1181,125359426855066),(1182,3481903),(1183,1657384043010334767),(1185,14429937811),(1186,864770297587687439),(1187,1504311684130103376),(1188,136901546647641),(1189,91280983579182341093187622),(1190,12282085511),(1191,123158188392481),(1192,123709555286161),(1193,1876188),(1194,1013430327245963474),(1195,3023191),(1196,134155184251085),(1197,1441222253865197600),(1198,8486326530506415587462),(1199,118207567044679),(1200,38689426680315922522431502),(1201,3547439),(1203,2810191),(1204,123314123386407213708361757),(1205,125359158419656),(1206,9150593984536427307062),(1207,316941969755201819257287737366),(1208,9150593972441799458873),(1209,1094503367412719820),(1210,14315123807345938333762),(1211,136905506881720),(1212,133606032556210),(1213,16309330098),(1214,8966085996559346000006),(1216,120409073827982),(1217,10335953035),(1218,102814740168794),(1219,96217603424395),(1220,102816082477195),(1221,2028404386284037923462673126735878),(1222,15101264077),(1224,1053962168162811971),(1225,2176963526167573512214),(1226,136905506963634),(1228,14698602643),(1229,14698340499),(1230,3383631),(1231,15975362285431414972430),(1232,3416411),(1233,2842967),(1234,1896072624640409638),(1235,136905507012824),(1236,16644571265),(1237,16644833409),(1239,8486484121853924925523),(1240,8929260079443331440723),(1241,8929206021953145167936),(1242,1612355193964904486),(1244,824241204979908742),(1245,8634085096041432768608),(1248,16711983288),(1249,3481969),(1251,102266997989527),(1253,12483674283),(1254,1418697111117643826),(1255,3383667),(1256,1053962723422060682),(1257,8486484158686758821927),(1258,136352328261805),(1259,70729060313450381449445510),(1260,1121530462130938039),(1261,7890714018136336801451453955981327),(1262,8633918497494601515146),(1263,118207634554904),(1264,136354543091917),(1265,2028404384168011861222355525255174),(1266,2170465435547780508135207559380998),(1267,783712103579369505),(1268,13208332681418425950255),(1269,11142315338119445266446),(1270,1008927827197239452),(1271,9150639008432972570679),(1272,255044061059643067450268180494),(1274,1008926723457204320),(1275,2580783),(1276,8929264569304701395113),(1277,96721961352141917330530336),(1278,1693423836756484184),(1279,9150639005139001606187),(1280,14698373270),(1281,120960977576075),(1282,599232500034174211926862971030),(1284,837748699420827695),(1286,13577348630436500594705),(1287,13872528070709252653112),(1288,1666466560019808306),(1289,15839494261),(1290,13651108582383788974135),(1291,14698029195),(1292,1008906378532102201),(1293,12013715603),(1294,1121530463070650568),(1295,14161232019),(1297,116010826260627),(1298,990912328974688403),(1299,3481963),(1300,1414193508872806426),(1301,111829918476942290041921591),(1302,1053921483749416976),(1303,4722848419710780194863),(1304,120409074057386),(1305,12550643862),(1306,15369437304),(1308,1035928531287302278),(1309,136903694753961),(1310,12953518129),(1311,986406528176316550),(1312,1035946125889290383),(1313,1035946125889290374),(1315,599231896087867832412541731028),(1316,1103507267595632840),(1317,3449191),(1318,1094495120404332698),(1319,8412728729038447386839),(1320,1058469622188753101),(1321,69521647356570215791648968),(1324,70730573153664647000817836),(1325,1053963273782313164),(1326,120410617782426),(1327,2176968032516785356826),(1328,1026944424662982860),(1329,1878064824006098994),(1330,8634112159971199967296),(1331,100617260679225),(1332,1121521666642092236),(1333,125356876300427),(1334,7084387452663326171179),(1335,1090000867967975594),(1336,576514084792041504),(1337,1026944424931451080),(1338,1728659),(1339,118761685434515),(1340,1204366),(1341,968379483135492160),(1342,12953493680),(1343,106115020210320),(1344,133606502310101),(1346,1855553422469234736),(1347,112443752355270242096283730),(1348,123709756686490),(1349,4722789847626051567654),(1350,1026944424864284875),(1351,14429593735),(1352,1094477526070542490),(1353,12953518253),(1354,810742502202146832),(1356,15101296841),(1357,15101288649),(1358,1117016417009008840),(1359,15839469781),(1360,134156123865292),(1361,136905507045596),(1363,119311374540934),(1365,12986944728738331623441),(1366,1094495120471548054),(1367,129207314784410),(1368,51681408966688),(1369,1121530462063894697),(1370,136905573990569),(1371,118211594494102),(1372,1094498968359362743),(1373,123709823754385),(1374,4722803383716721393696),(1375,183624952004622),(1376,4722852915614228807712),(1377,247615514018863101733507317766),(1378,1121520016703504534),(1379,8486488680434569994374),(1380,7505387856700126030729720984199195),(1381,990912328303599755),(1382,7084198295981418356761),(1383,2028466291749516060052333485178886),(1385,1099011914909311159),(1386,38689205292379185883955232),(1387,1099008066753142984),(1388,202317388120161),(1389,8966176068551893532811),(1390,1585333595798052896),(1391,936828446482456712),(1392,454634856505791657618867499522093308493890),(1393,9187532516379252588744),(1394,129207382007947),(1395,163425615864559321056148537350),(1396,9187546023329575608521),(1397,614089292179476721312386965704),(1398,123709823844433),(1400,133605495554226),(1401,74962330098709956113629384),(1402,4722789853673566847002),(1403,4722789852024635015190),(1405,38690090763120168722120729),(1406,118761685926023),(1408,12953452601),(1410,1950088878576943126),(1411,1035946675981140168),(1413,109413756493959),(1414,1121523865061089449),(1415,1612355193965133894),(1417,616567590294190183953049755848),(1418,1121520017039089872),(1419,106115154387089),(1420,130307229155533),(1421,1040450275608289415),(1422,601709891971126391396179304648),(1423,12619077197077225750535),(1424,133605830647955),(1425,1121529913046130869),(1426,576512433309696026),(1427,128106058154153),(1428,1117025764334338265),(1429,15089887047994768236578),(1430,1504258906900848714),(1431,95667175825457),(1432,1228827),(1433,1228939),(1434,100953275899619970961358928),(1435,1163291),(1436,221199),(1438,71032730817081812624703643),(1439,6604718089395242090630),(1441,11806208971389616259097),(1443,14564376775),(1444,16617114724943864916875950536806973446),(1445,120956816359563),(1446,124806851911818),(1447,576512433712463904),(1449,133055739748507),(1451,118209782194321),(1452,123708816728209),(1453,1053937981860438159),(1454,133053122240658),(1455,134156727500883),(1456,1094495670428688586),(1457,2028466291749516060051783729364998),(1458,133605160050835),(1459,38689094629935189449990173),(1460,981886983818403975),(1461,8043618181336037245072),(1462,15101198541),(1463,1228815),(1464,133603012305043),(1465,12952477745),(1466,13624287371),(1467,1121530463137759433),(1468,2028466291749552949036331521163270),(1469,247615514129584100224161562642),(1470,1666466560019808338),(1471,34760602292582301121052759),(1472,819754099772031030),(1474,120960977551547),(1475,38689463510759173253365792),(1477,118211594018951),(1478,13208332681419164295238),(1479,118761684885575),(1480,1089990971155439762),(1481,1666466560019677234),(1483,8929066404872709161106),(1484,70729060353993773749002378),(1485,134156123865297),(1487,136902151102633),(1489,15200693613226860347424),(1490,8929215044004330766538),(1491,8929282601297611768013),(1492,101167351947411),(1493,1121530463137489065),(1494,846805999452776386206116528150),(1496,1089990971021205705),(1497,8929264583050610270409),(1498,8634098644228005576842),(1499,1666466566462398514),(1500,1261583),(1501,136905572950073),(1502,2028466291749552949036883760136210),(1503,12618090910408166268950),(1504,8929061901822569136274),(1505,1089998115900416135),(1506,1558304301117038618),(1507,616564265785070719723181252782),(1508,1099011913835569335),(1509,8929215044004330766411),(1510,247605539200129040543652315146),(1511,856725237389575764985283870746),(1512,4722888963654916227154),(1513,193520556802080),(1514,1121523315305275561),(1515,13577380165529899761712),(1516,12282183827),(1517,75264561522086766345658570),(1518,13355960682153648021546),(1519,15101288656),(1520,136903694680245),(1521,134705812611288),(1522,9187577556774378307793),(1523,1121523315305357481),(1524,104575551798932480008347677),(1525,62478746394127924395127306217507848288),(1526,1116992769656299574),(1527,819741454247182390),(1528,819690869933482001),(1529,1117010367546597430),(1530,1612345298024849446),(1531,819708462119526429),(1532,819690869933482013),(1533,1058448728715903115),(1535,1026944424931295389),(1536,120410617757883),(1537,102816485294234),(1538,117659959222411),(1539,1121521666642018508),(1540,133605831155925),(1541,1094503917571219669),(1542,981904030141407378),(1543,120960977551507),(1544,12550643854),(1545,1117016417411711188),(1547,1117027412326662344),(1548,842273196279382070),(1549,66498447057536491931697290),(1550,1026941125658214554),(1551,11437499272096421175334),(1552,8966144560948835467414),(1553,1950085030084952078),(1554,9187514482735061278822),(1555,8929206034601757237383),(1556,8265109701964690702432),(1557,98416425255046),(1558,8966135548799832473746),(1559,68916778546300497022845068),(1561,788223404419432497),(1562,1094498968963571890),(1563,73450582456316567458594962),(1564,8929066404873044705419),(1565,29922832695026112912244742),(1569,8634085135073625366571),(1570,14429569159),(1573,128107534688406),(1574,74960116241692341310070841),(1575,1360113478899384337),(1576,7084337934513203847201),(1577,3947868971642804027406),(1578,1094498968694874259),(1579,120410684416142),(1580,136905506963666),(1581,14698496157),(1582,100615448510550),(1583,599229175598796675348692066443),(1584,824243403734728790),(1585,14429904953),(1586,101167352037514),(1587,1089992620221554834),(1588,8486511180284925698087),(1589,8966144560947828834443),(1590,127005942538378),(1591,13651113095330943262770),(1592,1121529913046163639),(1593,1504258906229702670),(1594,1657395038596235281),(1595,123154966773841),(1597,9003002005453882687644),(1598,810742502202245148),(1600,12765628834750780629021),(1601,837768498281513018),(1602,11745280135),(1604,968374537145409671),(1605,864790096045736000),(1606,1657391190238568465),(1607,864787345521631296),(1608,864793943195304000),(1609,1035945574924869696),(1610,995415378779332754),(1611,16376365229),(1612,12282282131),(1613,833262149740863630),(1614,1008891537675518010),(1615,968389380887666823),(1616,70730240963633838814290058),(1617,837755299107913761),(1618,134156727500975),(1619,1116978476005138460),(1620,1117012560865607769),(1621,75264598406562216347639958),(1622,968389380350853254),(1623,8264979100320718872634),(1625,1504261105521393734),(1626,827014675118119710667733123086),(1627,14429692051),(1628,8633913997743332073614),(1629,8966153565944704819334),(1630,55919534564749182701256838),(1631,96217066496016),(1632,136904567431383),(1633,118209245298823),(1634,968374534997622918),(1635,73146875099735434166681735),(1636,9187505475537685807239),(1637,6899847980176555196550),(1638,950362337122140307),(1639,8744783635362990448843),(1640,968374534997680271),(1641,14429905038),(1642,14429905050),(1643,806229005225246854),(1644,73146911988722732079726738),(1645,8486321992267675230262),(1646,53199082445646305766228104),(1647,53199082445646305497776263),(1648,8966104026349072146571),(1649,129204830912566),(1650,247615514129579596624601300998),(1651,15705268371),(1652,136902151110825),(1653,1026944424327389329),(1655,3247018815225808371782),(1656,1896078671618916402),(1657,12322888965331752198158),(1658,599232500292505206097327055048),(1659,13355929156955920621615),(1660,111829881506892948957519927),(1661,1585320401255530525),(1662,3579091724402445123609),(1663,1116994968142667834),(1664,1099007516997329101),(1665,9150242661980829327447),(1666,14429913271),(1667,828762946549137542),(1669,106115154436265),(1670,9150449800622499168281),(1671,14295900304),(1672,1103483076057931942),(1673,1049465171511795922),(1674,1053965465221275735),(1675,1089994262777110615),(1676,828762948495392911),(1677,968376736503939206),(1678,9187532497135450030186),(1679,1121514518809747640),(1680,7121262966551994310710),(1681,1026944424796725402),(1682,1026944424528707788),(1683,38689205319406831364472861),(1684,120406858768467),(1685,129204830519342),(1686,13208386729564038815782),(1687,11142315338119512449041),(1688,16617317566374386972368886743372480518),(1689,119860794843274),(1690,136902151168176),(1691,842273746773565590),(1692,12349530247),(1693,12282208403),(1694,9187577528183787217046),(1695,133602945056915),(1696,7084252339176946802713),(1697,100616790794378),(1698,11745337483),(1699,123709354041488),(1700,936828446616674440),(1701,114358941212808),(1702,1504258906229186574),(1703,828762948495360138),(1704,11745280145),(1705,1117025763930816617),(1706,1116991675178483832),(1707,14698274955),(1708,846818694760842776950768074774),(1709,9150675055379518005421),(1710,8929174493463661822102),(1711,1630361895557619754),(1712,13651113095330339184727),(1713,8412728729038313152669),(1714,1040455772025438313),(1715,124806650757288),(1716,1026919682631073959),(1717,133050571571281),(1718,15705333935),(1719,13208413755560050876486),(1720,13872528070710125191224),(1721,1099011914909573335),(1722,1094495120471548039),(1723,842270998262898835),(1724,1094477526137757831),(1725,68915671629080378624761991),(1726,8929291605748087439565),(1728,136903225057464),(1729,120410617364555),(1730,864757655418904640),(1731,9187577554575019221164),(1732,11437499272096421175318),(1734,1121521114201645228),(1735,136904298914000),(1737,1053965470992777249),(1738,98967590600728),(1739,9003105611335123452051),(1740,1053941280395296874),(1742,136905507012792),(1743,1008926170479853643),(1744,8633913996085943459883),(1745,4464548966684787605536),(1746,67707889381477186628796509),(1747,1008905284121591904),(1748,1008892088102420513),(1749,85771571437601),(1750,4464548966684519170080),(1751,1026944424931434711),(1752,2744631),(1753,1035926881885814886),(1754,1035894441594265655),(1755,28412708573288342992797710),(1756,9150620988537844391975),(1757,12550791307),(1758,1094495120404390089),(1759,11437247068317056942099),(1760,11142702716406875865102),(1761,16711983320),(1762,1099011915513651410),(1763,747786514375139103323181146126),(1764,175926222979120),(1765,124806113878154),(1766,108203104088588605979025455),(1767,102816082534545),(1768,123617129618052973334986786),(1769,950361788171845811),(1770,13208413748962376736815),(1771,1008923970047057953),(1772,11745312913),(1773,10537279627),(1774,1026944424595398801),(1776,202317119365137),(1779,963817603619627037),(1780,8966135553199758000274),(1781,15235293352),(1782,1121524415823896769),(1783,1121529912375124149),(1784,136352395231352),(1785,12483739827),(1786,73450656238788712510881960),(1787,247607957310063223079140941863),(1788,981883686357368922),(1789,117660630130774),(1790,4722884448507799199770),(1791,65894353213230434428870807),(1792,1445718706264399898),(1794,576514084926324768),(1795,842258351731556380),(1796,1693419988130259000),(1797,1089937637928083513),(1798,1116994968679555130),(1800,8634062632474423517318),(1802,1121521666642018461),(1803,6641602578040792817697),(1804,1441222253865271343),(1806,1360122824748253222),(1807,136902151053457),(1808,503637843795665278203456558679590902759458),(1809,1121529913650503862),(1810,1035883995898519639),(1813,117660696887324),(1815,6789212565475876470904),(1817,75264598406567164418392233),(1818,8965959893569615552647),(1819,8486470663287348846742),(1821,1053965472469172313),(1822,963872581348958266),(1823,15705358383),(1824,963856088674541596),(1825,1040432681274458250),(1826,12282110087),(1827,118209782104209),(1829,1094495120403906699),(1832,981886983818363026),(1834,990912328639283339),(1835,648584872768233488),(1837,1089950282311655439),(1838,105562780344367),(1839,15906685155),(1840,73148424815413553627062481),(1842,106112536551457),(1843,1914086472320417806),(1844,8633724777281293246507),(1845,8264848490437457002592),(1846,1117016417008943248),(1847,73148720008353628869181578),(1848,1117010367815032890),(1849,963870386151342219),(1850,44131105699797613446176793),(1851,846820508149126330986011484182),(1852,5387097863744825860129),(1854,13577857559734986276929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543183 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b455981c71905 0x174426483030e06 0x25c06180a5104a 0x1bb414c40a58132) (w 0x2f241798d8d12ee 0x6f62e88c7104b6 0x16d40e3c5830a09 0x94c3708d3d0b0a)) (q (w 0x27646d788210c36 0x6f441280a5058a 0x30c04b80990ba2 0x358c5d940978066) (w 0xcc218409997fe 0x30e01984ea814b 0x12220dec0330915 0xcc24341d38066))) (q (q (w 0x94e01984e88413 0x10d2166c03309c5 0xcc21b42e58066 0xdae01984328607) (w 0xee21d3c0330919 0xcc1dd43b98066 0xed601983b48777 0x2af21dec0330779)) (q (w 0xcc555441f8066 0x10c601988c4884b 0x2bea219c03315ed 0xcc46644358066) (w 0x11f60198612886f 0x23e2243c0330e99 0xcc3a844898066 0x123601985d88917)))) (q (q (q (w 0x1c8a257c03315e9 0xcc26d44c98066 0x136e0198b3489ab 0x1b82271c03315c1) (w 0xcc46844e58066 0x13a60198b6689cf 0x235a275c03317d1 0xcc5e8453f8066)) (q (w 0x15e60198cfc8a87 0x1d222dac0331759 0xcc46e45d98066 0x184e0198cb48c23) (w 0x1a22318c0331b6d 0xcc31a46418066 0x190e0198dac8c6b 0x28ba326c0331b45))) (q (q (w 0xcc693465f8066 0x19960198a8a8cc7 0x27c233ac03312c1 0xcc59246898066) (w 0x1a660198ab08d23 0xe3a34dc0331bf9 0xcc3cc438f8066 0x1ade01988e88d5f)) (q (w 0x1d4a370c0331ced 0xcc03146e38066 0x67e019819e80c7 0x1b32132c03304c9) (w 0xcc5e746cd8066 0x1bce0198e048ddb 0x195a2cbc0330b2d 0xcc13446578066))))) (q (q (q (q (w 0xce0198b4e84d3 0xf140388075159d 0xcec1ba871b077a 0x93e07f824e80eb) (w 0x18d21e2c6d505c9 0xcbc52346358202 0xdd4269885c8deb 0x21a4639885289a7)) (q (w 0x1bee0118c268def 0x262389c4b31761 0xcd41dd4099896a 0x1c5e2c284e48e2b) (w 0x1c8e1ba81cb0c61 0x1c961608d110bfd 0x15345ea8aa70a71 0xfde06d83f68e7b))) (q (q (w 0x1d2644b84650f29 0x94e1e084a104a5 0x1e523a5cc4b0aa1 0x22ac521474d82a2) (w 0x1f4354474f800a 0xadc16647518102 0x20fa15bc61708a6 0x1e523a6c74d05fe)) (q (w 0x1d363a687b3028a 0x4e408487510279 0x4be097809c8ea7 0x13c23ccc4c509e5) (w 0x40412747c5898a 0xdac19e8ce5037a 0x1b54372826d05ca 0x34421a8489086e)))) (q (q (q (w 0x217c43688150566 0x12cc44b806306a2 0x112424e89371b5e 0x221c27a84f30d46) (w 0x21e43ef884f110a 0xbfc3d987950e9a 0x129c2bb8394849f 0xc941f8805f06ee)) (q (w 0x2b436486210caa 0xdac3978731067a 0x151413685cd05ca 0x1b8c21b86d50a8e) (w 0x34421a84890422 0x18c42f88150566 0x112423a846b112e 0x33ac20584bd09e2))) (q (q (w 0x2214443824f077e 0x1d3443c87df109e 0xbfc3d981410ee6 0x237c44b405f8f2a) (w 0x1d3443c88870c2a 0x1ecc0a0877300be 0x2fea02fc79505fe 0xe8453740ad822e)) (q (w 0xe5634f847c849f 0xa410981c10d21 0x2cc41580f70d52 0x20c6a88dcf1bb2) (w 0x50c3d9814d0ee6 0x20fc18582150f2a 0x8843fe402980be 0xa602f883f0052)))))) (q (q (q (q (q (w 0x18742b882111509 0x13c41df8a691652 0x2d6444384c509e6 0x5343b9874d10f2) (w 0x20fc3ca81430f66 0x2b7a014c02900be 0x13b41b6802900ca 0x50c3d98ddd17fe)) (q (w 0x20fc3ca814d0ee6 0x221c3a6887900be 0x19408581308617 0x13cc67584230052) (w 0x1dcc3d98ddd0616 0x20fc3ca814d0286 0x221c3a6887900be 0x17e0c1898a8053))) (q (q (w 0x1102032c1cb095d 0xe54186430b8e2a 0xe5630c8032861b 0x25721f8caed0769) (w 0x39143b145478e8a 0x1c566a6883a8aef 0x35da397cbbf1065 0x34343c1474584b2)) (q (w 0x1f3605b89d08e9b 0xf3c1dc47dd823a 0xee240ec763128a 0x33c322489d91ce) (w 0x2efc25280ff01f6 0x26843688209074e 0x3ee1f286bf0d82 0x3fe63989670d65)))) (q (q (q (w 0x20f2322c5811075 0x5ec61946b38b02 0x22a61f284c6914b 0x17fa456c3e5074d) (w 0x28aa2eec5dd04ee 0xe641c246398c72 0x230e10284e48733 0x9b419f817f0cd1)) (q (w 0x10c28781ed0152 0x149445185271592 0x357c2ad85ab0b62 0x1c443958a4b074e) (w 0x13ec35f86c11342 0x187441a40a986ea 0x187441f417f8c36 0x26a423b817e83db))) (q (q (w 0x231611e82dc9147 0x233630e88390665 0x162629285890ab5 0x20ca468c61d1031) (w 0x18743c148d78c3a 0x1f241f281ec91b7 0x200a46ecdfb11ae 0xfd2473c78301a2)) (q (w 0x2e459f43f58d1e 0x23a65ae80050012 0x11d42388d6d0f91 0x11fc2aa817f1352) (w 0x33bc30e8c9291e7 0x26a42388dfb0892 0x20ea47cc37502fe 0x23e430e858f16fe))))) (q (q (q (q (w 0x7b41f284490b0a 0x26a42388dfb11e6 0x187441d48f382fe 0x249e67584f291f3) (w 0x268407d8107074d 0x33bc32586bf066e 0x7341e780010772 0x117c4a287630396)) (q (w 0x112441b87c3105e 0x13941ba85550712 0x33c06583e511e6 0x236c2388dfb124e) (w 0x228c466832f0982 0x18740bf89a908ea 0x1874493881c8003 0x11d446684c1065e))) (q (q (w 0x247c47984e51146 0x1124000836b0da6 0x26a42388dfb07ca 0x1a8a000c37502fe) (w 0xcbc2608aa30742 0x26a44518475119a 0x40f680fb82fe 0x130423886f48003)) (q (w 0x228c4d48475119a 0x600088d702fe 0x2083c52d0a09 0x160c272400181f6) (w 0x192e2c088f881f7 0x1d8c4a283cf01fe 0x11242c1892709ca 0x20cc0f6832f1bf6)))) (q (q (q (w 0x13042bd8aa3174e 0x26a423a88cd08e2 0x5fc000883d1146 0x5fc48280018c3a) (w 0x20f44a280fa81ff 0x80a37accb30776 0x139444f81c1128a 0x162240ec58314de)) (q (w 0x207441e837509f6 0x1b044b187111496 0x181c37a86c70d7e 0xcd41b083cf0bf6) (w 0x7b419188f90ec6 0x12f404b8bb312a2 0x20e40bf8001126e 0x13c44d480ff1066))) (q (q (w 0x4fa2c4c17f0002 0x9c0168bc31a6e 0xd741a6834b01ba 0x17d417982b88697) (w 0x14e43928c8b0c1e 0x1604280800117aa 0x252c49183b88573 0x664272889f128a)) (q (w 0x20f41ba82b902f6 0xae63b183cf0b02 0xf9438d84fb07cd 0x207449186f487cf) (w 0x2a22fac763079e 0x20f438d83e70e1e 0x447c8c930bea 0xf943b183cf1352))))))) (q (q (q (q (q (q (w 0x20cc2c48dfb03da 0xd2c15c40a981fe 0x5fc4d4800109de 0x1c5a15cc0ff1066) (w 0xae424e80c1128a 0x1d8c1e78581107a 0x20cc6fd81ed07ca 0x40431c42b981fe)) (q (w 0xb9c07b86ec8697 0x70435f88d11342 0x251422f83b90e46 0x1614272889f11d2) (w 0x20f41ba8763079e 0xf9407f88330b02 0xae407f883303da 0x2a62c48dfb0152))) (q (q (w 0xf742a586090bf5 0x5fc58c89a909de 0x181c5bb42b98002 0x26a400082b9126e) (w 0x167215cc83902fe 0x227c4a585ab0a3e 0x258c395871d09ca 0x1b1c35f899d0b06)) (q (w 0x17141f386f5107a 0x15c41f28763079e 0x1c7444f859c87cf 0x1bd441e899d0b06) (w 0xd9c277849d0e8e 0x23341f385fb0a76 0xae43fa88f91926 0xf9405485711632)))) (q (q (q (w 0x5fc4d4800103da 0x16246fd80ff1066 0x1c12054c763079e 0x324c3e486f509f2) (w 0x3fc41987f511f2 0x269c29d8763079e 0x2b5a15cc9a90002 0x152c49b8ae31632)) (q (w 0x269c2e882b90b02 0x5fc4d480010152 0x120a054c5891072 0x20e405483e792a2) (w 0x822054c00102fe 0xcec1f283b50e6e 0x6143fd86c688bf 0x200c15084e5076a))) (q (q (w 0x347c2c18335018e 0x37ec1918a430cee 0x26a42d1840908be 0xf9c3b183cf1066) (w 0x24dc24e83710002 0x10f40bf84bd1072 0x15c02980090006 0x146c05480ff0732)) (q (w 0x7b404b82b88733 0xf9c07f851b0732 0x192c000817f1072 0x7b605480ff087a) (w 0x1b4409f80c70605 0x324c46e83f10d82 0x14c1b88bb11bf6 0xe142c0850700ae))))) (q (q (q (q (w 0xd9c4d380ff0706 0x343c0548397119a 0x7b4277883907ce 0x64d4800102fe) (w 0x2054c0770c61 0xa8468f40018c3a 0x5fe68985fa81ff 0x7b6004805919b1)) (q (w 0x188215cccf50805 0x2e409f4383807a 0x24002808912ba 0x8445d1438581ae) (w 0x209c33a88008733 0xf940e943f19b8e 0x10f61f283028807 0x117e000830f1069))) (q (q (w 0x120e6d581531069 0x52228fc14d04c9 0x1c722c4c5ad0e5a 0x2e1a2cec5a10422) (w 0x8a42cf45ab8442 0xe644e185e88beb 0x1b5418145e98916 0x18e611083988c13)) (q (w 0x121a269c4d30771 0x42ec464b94c6 0x1bd648f848a8d83 0xeae14e83ab0c05) (w 0x20c20d8c2ef0361 0xc32382c1b11bce 0x317453482210d1e 0x28cc5ac8ddd0fde)))) (q (q (q (w 0x442c8dcf1306 0x1e940d8883102f2 0x6c40bc810d0e0a 0x20c46eb87050f4a) (w 0x343c13d41b18362 0x1e1c0a08e2a861b 0x1d9c1db81b10ece 0x24461741b18362)) (q (w 0x9f613b827c876f 0x122a2eac2c90ba9 0xbbc0004705944e 0x1c9608d893a8e1f) (w 0x18e239bc0bd04c5 0x1fee15087478c3a 0x354240ec3cb0185 0x2a641994859818e))) (q (q (w 0x1821fccabb07f2 0x6c44fd406185de 0x434a8831100e 0x184000821100c2) (w 0x201e159843680c3 0x106c24880bb0809 0x228e03b86748837 0xe9a466c9b30dd9)) (q (w 0x204c468c3e506ea 0x39a450448d79012 0x20ea46dc205040e 0x114435648dd961e) (w 0x36bc59448e98896 0x1854507881091e7 0x1bd438d48f9902e 0xf241e186ac920b)))))) (q (q (q (q (q (w 0xf2608086908787 0x1b02491c2290bb1 0x12220a3c307028e 0x24b619d86c1878a) (w 0x29249cc0871889 0x61c2954941959e 0x2a4c000494b89fe 0x25862378aea92bb)) (q (w 0x20622b0c7050ac1 0x2b2382c82d055a 0x2c1423e496596ba 0x12ba4c7c18512ff) (w 0x156c42644af848e 0x1e524cbc31b063e 0x3443ca49a98556 0x18cc49f49ad902a))) (q (q (w 0x26a64d483988c67 0x26c04e804900d9 0x227644e859e9367 0x2408e891913a1) (w 0x18ce319895a823b 0x10c24dbce0d1039 0x1cb42d644318796 0x162627d8588937b)) (q (w 0xdaa4ddc9bb10e9 0x524368841f1a52 0x10f619d843c937f 0x20c2026c39d0099) (w 0x1cbe41f839d8e5e 0x232127c397049d 0x31bc43549c581ba 0x424449c990da)))) (q (q (q (w 0x29aa1e2c3c513b3 0xc2c3873d8e7a 0xa4c4e2850101c2 0x271408b865d04b6) (w 0x145423c860093e3 0x27c419585190662 0x378223cc0e1051e 0x21a43b78bbf12ae)) (q (w 0x2722300c83b111e 0x161a4abc5af07ca 0x45c1d584fd0cba 0x17fc4e78b928757) (w 0x18046f084490e3a 0x20ec447876f1362 0x84c0db8a6a8c03 0x27044e2829303b6))) (q (q (w 0x17cc5f149c9851e 0x271407084790756 0x11e612d828f0526 0x11e42ff84491259) (w 0xeac29d86010002 0x260c177829301c2 0x31c14789c5022e 0xc39e823d04b6)) (q (w 0x271407089c10a02 0x11e612d828f0526 0x1bc03b89c90fdd 0xf3c38e899d0772) (w 0x214c3b383751bc2 0x14ec23c885d1062 0x96c4c182ef0756 0x45c0708293051e))))) (q (q (q (q (w 0x73c2d743ab938a 0x1b3c4e1872b0b42 0x1fe419d83030da6 0x227c3ae83cf0b02) (w 0x1fc44c183e50002 0x73e08b87fd0fde 0x15c42cf83bf0d45 0x270409d805314de)) (q (w 0x1a6410881530e3a 0x40ef81170442 0x73e08b81cf1306 0x1cb439789490b5d) (w 0xf944ec81490daa 0x73c41f88311066 0xeac2c182ef0002 0xa3c063825b047a))) (q (q (w 0x4ea0e7c9c501c2 0x38408b81cf18be 0x73e4e2825904b6 0x176a12cc24f07b5) (w 0xf2c63b43ab88ea 0x16be4f387f288f3 0x176e0d686470fd1 0x1b6a300c3cf0775)) (q (w 0xc5a367c1af04ee 0x34417246d38466 0x7ca39ec4550e5f 0x35523aec317035a) (w 0x1fbe17e87e98c2a 0x1fe658b87f185f2 0x38d24a4c1cf0539 0x7c43a249c5804a)))) (q (q (q (w 0x1b3c6b389789393 0x6bc12d8a9103e2 0x372c55c46cf84ee 0x243a280b71392) (w 0xa64367829e8e8b 0x14d446c46cf84b6 0xa7c3678b210a12 0x1d1612d80050e8a)) (q (w 0x20c441f83ed1065 0x20fa4bcc83d1076 0x441e883b0b12 0x272622988c68b13) (w 0x16455086bb05cd 0x12cc24b84991596 0x252414b49cf823e 0x279e0048ca09293))) (q (q (w 0x46c04380dd027d 0x64c163894893e3 0x10847308a4693e7 0x1e4a4fdc4f117be) (w 0x45c7034a07828a 0x1fe63fc80009417 0x2b1a4b9c32d12e5 0x18744ad4a0f800a)) (q (w 0x207630d881c92b7 0x340230bc617033d 0xe946be4a21865e 0x25f6001897c874b) (w 0x2e623eec0090fb9 0xdf459e4a2b8012 0x28de1948b12945f 0x7b251cc0051471)))))))) (q (q (q (q (q (q (q (w 0x187c31941ed80ae 0x195e30a86568c67 0x25921f4c31d07d1 0x187c2cb49658012) (w 0x16ae30e85aa8b2f 0x9a22f6c6190bd9 0x418842698296 0x10ec5864619860e)) (q (w 0x654163829d0a72 0x178430b443b8a9a 0x1abe30a86ae8c2f 0x28da366c0010d99) (w 0xb042e54a378662 0x47e08f85a48b97 0x25822d2c61b0de5 0x36c3a746f388e2))) (q (q (w 0x25862768e608e9f 0x1412134c61f04d1 0x2d7c1b54a458a9a 0x6441094a478b8a) (w 0x31c1b54191810e 0xbcc1788d6694ab 0x4541a4816294af 0xfec7258c21088e)) (q (w 0x23cc667849894c7 0x4043d448f38966 0x2a164d580629507 0x18543ba4a8b8966) (w 0x1d7435d82969527 0x25541618d0b0c1e 0xf7468787e90742 0x13c417c8a990ff2)))) (q (q (q (w 0x2a140318bdf05fa 0x129435346bb9516 0x134c37b475d894e 0x139468587ee89a7) (w 0x1fe4549807705f2 0x1d6c5e246f780c6 0x23ec1df866d1342 0x3534434475b8e46)) (q (w 0x1ed2545c8530ed2 0x18544164a978c2a 0x8140c3805c954b 0x1b1c24e89630ca6) (w 0x39b43cb8c731532 0x4045498d0510c2 0x22bc0d182ff152e 0x2a9439188bd0b02))) (q (q (w 0x85454287f909a2 0x139437b82c3062e 0x1aec46782ef1a16 0x22243f1885100c6) (w 0xbe43f780630c2a 0xb142ed405d80c6 0x27e2031c16f00ba 0x174162854d1b3a)) (q (w 0x38bc6b48296830f 0x17416285e1146a 0x18e0c380628587 0xb0a162cd3500b9) (w 0x17403185cb05fa 0x180a02ec2c505de 0x61c16140638a62 0x17417c82ef05fa))))) (q (q (q (q (w 0x1dac44d8c4e80bb 0xb0e37a8d4c830f 0x26c2162ce670915 0x1346325872b12ae) (w 0x14c63c082bb1059 0x1d521f7c40d07dd 0x10364ca8aa303f6 0x2faa2edc2290bd1)) (q (w 0x1aee4d5887b1162 0x1e0a37bc7051001 0x20d441d88410862 0x7ee0fd8aa28e0b) (w 0x1d561dc8abf18ed 0x292218c2b30861 0x319c24d47ef8676 0x45449747f98932))) (q (q (w 0x53c27348618232 0x26c6068879092af 0x5e60bc805d00c1 0x1fbc1b589b11021) (w 0x27e61ef836a9363 0x170a542cb2305bd 0x125c61580b302c6 0xfec57e83810886)) (q (w 0xc6c2714aa796c2 0x244a1c6c3b5071a 0x176205cc0bb0172 0x34c4f14aa9965e) (w 0x2362555c2b101aa 0x2a6452448d99af2 0x12fa524c4c50f8a 0x12fe5ac8d2514c2)))) (q (q (q (w 0x174558cbf311f1 0x88c3444ab38542 0x35c4420468980ee 0x84439c83991076) (w 0x2f5c4204abd8002 0x217a563c0011076 0x16043094ac98646 0x1d8c1e78ac69597)) (q (w 0x122c48f83bc958f 0x2b7e1ba83b895a3 0x24da570c33b1add 0x1eb449b4aeb9072) (w 0xdc4d94aed898a 0x152c49b4037846e 0x2ad62e88ab49367 0x2332577ce0b107d))) (q (q (w 0x1a42327c0010c9e 0x24ac51448cd8396 0x2bde357883a95eb 0x2be63c482ab1065) (w 0x8e257dcae10d25 0x37843b94aff956a 0x289c2ad4b03907e 0x20cc41e83750916)) (q (w 0xf3c2fa4b058002 0x2c26110859e8beb 0x21ac4298ae110d1 0x169443d4b0d90de) (w 0x2efc4d184ea9623 0x50c3cb49a387ca 0x28413581a89627 0x4ac187831103d6)))))) (q (q (q (q (q (w 0x286329869f025a 0x32ea095ca4d012d 0x344496412d800a 0x72403c86708353) (w 0x9ae0698dbe83d7 0xe2e1c583910ab5 0x2ad46e182770471 0x52c3c1427792ee)) (q (w 0x1ea21c8c7770f16 0x31c418246538286 0x209a58bc1e703f6 0x204a58cc82909f6) (w 0x114c2734b2399b6 0x2cd60e588ee964b 0x308259dcbff09e5 0x2b4259ec83914f6))) (q (q (w 0x2cf42c080011926 0x2184200849b06e2 0x1bc040807d125e 0x20c400082c295a3) (w 0x1d8c0378645167f 0x338459e464595a2 0x19141fd8b8b10c2 0x1bc72e86748c8b)) (q (w 0x13942c0883b0002 0x1032568c081010e 0xa8457b8841058e 0x151c63282550b72) (w 0x2e2c2248ad11006 0xc41c8097088a 0x9401385810046 0x1d8c59f80870c8a)))) (q (q (q (w 0x160441d806f0102 0x9de0fd82768c8b 0x3744371842d0515 0x235429384ff0e02) (w 0x2b4623e86850916 0x1a4257bc3f50dc5 0x19ea59ec6411bee 0x25de2e8897714d2)) (q (w 0x188a1e6c3cd12ad 0x24ba480c10f1202 0xaec35749579c8a 0x22146b08856967f) (w 0x215e288850b10ca 0x1dc2268c4d1090d 0x1e2a432c76f07da 0x1b541b546a58d4a))) (q (q (w 0x6ee0dd8e429683 0x51a5a2c005198d 0x10943b14b4f8452 0x2dc3674425906a) (w 0x96c55c8de90176 0x120e4c184829573 0x190a5a8ca170d55 0x1aaa2f4c2210bd2)) (q (w 0x361a5aac0d701ba 0x288464b85051bda 0x11d42e884c10f92 0x3643584b5d94d2) (w 0x46c61b4b5f81be 0x298e6108a63022a 0xfec24b860b1ae5 0x2bc63a08af096cf))))) (q (q (q (q (w 0x2b7a5bbc10b0269 0x11e25bfc3cf00ee 0x1d025c1c3bf162a 0x31642de8b8787fe) (w 0x1dc3b84b898ba2 0x36408c81629727 0xfec5318a5d01be 0x389443a4a5d8a26)) (q (w 0x197404387c094c7 0x1740724b958276 0x21ea5ccca79027a 0x232e405878b1196) (w 0x17d42ac8bb90771 0x122c48f89c3079e 0x2e866ec8774973b 0x37c230ec61d173a))) (q (q (w 0x36c42694b9d845e 0xa841e78ce70512 0x21c35880c716be 0x197409c831700de) (w 0x3dc5ce85850276 0x205c4ff882d05aa 0x27fc07b8ba100ba 0x3dc30e8894973b)) (q (w 0x18765ce884113fe 0x217a4ffc6fb0d51 0xefc4b087730d12 0x33a43518a3b046e) (w 0x1ff42c0888f110e 0xbe447e805d102a 0x8dc72d4b9d85fa 0xb2c51e8ce90c5e)))) (q (q (q (w 0xbf43d988fd0202 0x2e7444982ff05f2 0x225c3fe882b10da 0x186c43c82ef0c2a) (w 0x26b602e89ac973b 0x11f44b18b3d0409 0xa8459e828a9743 0x2e8410a8ba3862e)) (q (w 0x27fa5d0c47d0d0a 0x4f442f81090216 0x2e8406389ad0272 0x17440a8885109e) (w 0x5924d6c82b1cb6 0x5f42198629054a 0x8140e182d50306 0x59623e89630406))) (q (q (w 0xa84219805f0515 0x85410d8217062e 0x1bc063879502ca 0x3dc0828b370272) (w 0x1f7c23e8685135a 0x17440a8885109e 0x20ac5ce877310da 0x2daa02fc7fd05de)) (q (w 0x40472d8ba1018e 0x2214427805f0f66 0x21b4415805d102a 0x17e3fe82ef173a) (w 0x60c0be826713c5 0x81447e81c90386 0x85411b82350406 0x2054442884f0fbe))))))) (q (q (q (q (q (q (w 0x3344c5416580ba 0x213c47e81a30f2a 0xbf402e8815110a 0x1a4432081c90386) (w 0x1bc04f816514fa 0x4e409e804f0242 0x40423e8963018e 0x85e436882b0f66)) (q (w 0x86e23e86851745 0x262c14582af0f29 0x1a443208b3d0386 0x17440a847d0d0a) (w 0x1ec03c884f110a 0x221442782171742 0x1ecc080805d102a 0x1d4a10bc86d1056))) (q (q (w 0xbdc47e4267818e 0x2214427821b046e 0x99c17d805d102a 0x6e409784f284cf) (w 0x29f418b82cf076e 0x4e40b286ff0162 0x2cdc03787511bba 0x85c13380f70206)) (q (w 0x174443847d12c6 0x1ff402f886d1056 0xfba02fcb9d05de 0x198c266841f078e) (w 0x94c37288850946 0x2e82058c4891236 0x133405883ad014e 0x40425184e90cc6)))) (q (q (q (w 0x213c01482ff0f66 0x1b9402e8815110a 0x41469840a78912 0x12243628ba10772) (w 0x128416640b199ca 0x2c403c83af159e 0x1cf411d8337067a 0x1f7c3ca8d1701a2)) (q (w 0x17440a8885109e 0x29c244891b0daa 0x21b45ce805f10f2 0x17e3fe82ef1056) (w 0xbf447e82c917c1 0x1e5423288971476 0x186c01484e70892 0x86a058c3cb014f))) (q (q (w 0x34411b88970c2a 0x217c47e83dd14d2 0x3dc4b082f9074a 0xbf448884f10c1e) (w 0x12cc4fd8bdf1532 0x20544438885109e 0x43c691410580ba 0x1e54082882a825f)) (q (w 0xbbc02f80b110f2 0x1a643fe405f8ffa 0x23e31f808e8163 0x17c41f80290161) (w 0xcec22982e480bf 0x4162c1805e8163 0x1c7410a807f1605 0x20fc6a982110bb2))))) (q (q (q (q (w 0x1740e782930002 0x76c2c28c3905ce 0x1fe014811700be 0x1fc35480b31995) (w 0x83c059813a82cb 0x1fc354805f02ca 0x596155803280ff 0x1c3c0b282ef107d)) (q (w 0x17c0178795102a 0xa403f801f0056 0x1aa405987cc803f 0xbe159828a8057) (w 0x1cba03fc58500bd 0x243441f416588b2 0x23f210bc2150002 0x99e117822b05f2))) (q (q (w 0x23f210bc21700be 0x417c82fd19d2 0xed210bc2170d22 0x52c33142938902) (w 0x1fd44a3832285ab 0x225c23f805f0b0a 0x1e5468b846510be 0x247c26c81051126)) (q (w 0x186c27384490916 0x70410942f78052 0x20ac3548217005a 0xa402f8b850232) (w 0x1bc607849901ee 0xcd445083bb06e2 0x29c424e848b123e 0xbdc43680290c36)))) (q (q (q (w 0xe4c28e8ad8805b 0x2ba10bc57309aa 0x188407c80bf048a 0x37c40a802b0076) (w 0xec44ba84ad01c2 0x213c3ef8353067e 0x217c4368415110a 0x7e00f882b018e)) (q (w 0x126406f81190055 0xf7c00f88a106e2 0x217c0168445087e 0x1274273844908fa) (w 0x161444782170bc2 0x224c02f82f710da 0x247c513802914e2 0x186c108871d0916))) (q (q (w 0x109c5e58b2c803f 0x161444787f5003e 0x1124245891f00be 0xa4538849d09ce) (w 0x7e17b886d0c36 0xa430d874909cd 0x7e082801f0057 0x854301853b0b41)) (q (w 0x29c41f83990542 0x112400f82150056 0x84438e802909ce 0x23f200fc3cb0c36) (w 0xae3018be10a9e 0xb60cb81990c2d 0x26a2053ca991cd9 0x2be01483070002)))))) (q (q (q (q (q (w 0x8540578267107d 0x1abc44b40bf80be 0x23f42788ce90892 0x223c44382fd126e) (w 0xc5c1508a7d00fe 0x217a07cc01f10f2 0x2fc07c41a98352 0x225c6a98af6817f)) (q (w 0x1fc00f887908ea 0x2ba07cc4490002 0x3e467587730452 0x21e4443893709e2) (w 0x2fc41f827f003e 0x21e44438936815f 0x7c43c84f3003e 0x1c6c56440af815e))) (q (q (w 0x2fe03f888f10da 0x1b1419488931536 0xd741b283bf0912 0x3e600f8879015e) (w 0x13d469284490351 0xc9c3ca807f111e 0x3e4443801f10f2 0x185444b40f9815e)) (q (w 0x7c43c88870d46 0x2f14080882a8353 0x2fc35f89a10e1e 0x131425987b310da) (w 0xd941ae8a99093a 0xca407c81a9077e 0x7c43c8893015e 0x2cfc3ca40af820a)))) (q (q (q (w 0x21e44438a69112e 0x20fc03f888f003e 0x1124057881500ba 0xf2405082d881f3) (w 0xa4442882b0202 0x423e8637107e 0x1ecc057881500ba 0x20fc01485d88143)) (q (w 0x2bc40a805d0002 0x33ac23a87f4820b 0x221c08282290ee6 0x20fc03f801f10f2) (w 0x416057881500ba 0x225c3ca82bb0065 0x441f8029020a 0x416057881500ba))) (q (q (w 0xca0d4c2bb0729 0x17441f80010052 0x2bba014c0af102a 0x85e057881500ba) (w 0x21b4122c37117b5 0x217c19d871b076a 0x1fc447888708e2 0x21e402f85831126)) (q (w 0xd8405f407f803e 0x13bc30189370966 0xeac2c1889300fe 0xa41508217112e) (w 0x7c43c805f110e 0x424486c5020a 0x17e057881500ba 0xa8410b802b112d))))) (q (q (q (q (w 0x21b405082f30052 0x127449b84c50966 0x7c43c888709de 0x13044934029820a) (w 0x221c6b580f9065a 0xa402f801f10f2 0x1746488cd4803f 0xae25984988053)) (q (w 0x17e02e85850fd5 0x276421b86d5148d 0x4070883108b2 0x2861e78ade80ff) (w 0x31c150828f00fd 0x1fe02e88410f06 0x20f403280f71305 0x17c2c088190002))) (q (q (w 0x2ac0c640af80ba 0xb941b58207003a 0x276423e86d512c6 0x251441e81cb00ca) (w 0x1f0c000827f0b02 0x68c02f851b105e 0x2bc02e88311032 0x1e0c22c803b018e)) (q (w 0x8f402e80e11062 0x1fc15e8c65052e 0x760ca805d1082 0x74163854d1b39) (w 0xee22c83c4803b 0x20e4535843b0e99 0x2514050407f80ba 0x273c4c188330ec6)))) (q (q (q (w 0x2860018c91107a 0x28441a84831039 0x20e4535843b122a 0xb4c4ec86c50dde) (w 0x84403f80031922 0x1404418800100be 0x4043d0407f80ba 0x251472e88fa8143)) (q (w 0x20cc080864e8157 0x2ac6ed87a1142e 0x11f44b1807f1032 0x20f402f80011062) (w 0x1634332407f80ba 0x2be24588d51a5a 0x17b438f86fd09e5 0x1e5c29e877f030a))) (q (q (w 0x270c37e40bf8f06 0x18542f8873f09e6 0x139405f8c630a7a 0x1e3c53084490b06) (w 0x2fe04b84710f2e 0x1d5c0c2822303a9 0x160c55d877f034e 0x2c7404b80bf00ba)) (q (w 0x18543c78a6108de 0x1e4423887970a7a 0x2fc3c78af2817f 0x1604238846b08de) (w 0xbd42978310817f 0x1dc1dc86c70d3e 0x1d5a07cc221079e 0x1e3c1ba80f9124e))))))))) (q (q (q (q (q (q (q (q (w 0x23ca07cc7830c2a 0x273c08d89df1842 0x11ac49b80f90f12 0xbbc3be87930f2e) (w 0x11bc3c780bf0b0a 0xfec60e40f988e2 0x416237847111e6 0x1e043c988cd0e2d)) (q (w 0x41407b80bf01f2 0x11c43cb86150f1e 0xf3c1118722820b 0x1e4c2c2877d00ee) (w 0x1e2407c8781017e 0x298455d8757020a 0x3e6237878f126e 0x16ec2de82ef170d))) (q (q (w 0x1714308410580ba 0x11c43cb8449020a 0x2fc07c85050f22 0x1d5c5ac8c7a820b) (w 0x17146f08ad303ce 0x1b8c308871d07ea 0x24dc08287830422 0x1e3c530846f0892)) (q (w 0x14f430a80bf0a0a 0x3e43c884710f2e 0x24dc4b084f2817f 0x2fe05f878f08de) (w 0x277a07cc6f51965 0x4166a88dd9022e 0x424486c509b5 0x36ec4ef80bf079e)))) (q (q (q (w 0x3e20c6c1050eae 0x160c19a8793079e 0x63408d8789088a 0x4143ab8dbb13be) (w 0x228a082c001017e 0x1dfc3c182210002 0x63605f844d0f22 0x63468282a10c71)) (q (w 0xd6c082877d0002 0x44c3bd8783021a 0x69e33a8790831b 0x63409f80050111) (w 0x22e08289df0116 0x4fc04585df0ef5 0x22e4ef80bf031a 0x1d5c54789430ef5))) (q (q (w 0x69c3bf408b8116 0x69e2c08792831b 0x80c1dc85f50ab2 0x8444b186c50e3a) (w 0xf3c0c6847d0912 0x4ec09c806f01c2 0x4143be82210002 0x45c4c187570f06)) (q (w 0x26cc4d3408b8116 0x36f4539410584ee 0x2fc04b84f0831b 0x3dc08c869b003e) (w 0x1e04000877f0276 0x4420eaccd30116 0x24f43bb87ff0132 0x1e3c526848b028e))))) (q (q (q (q (w 0x19d43c887570f06 0x1c8c0d340998002 0x19d43c880990f12 0x2cbc1e78cd50efe) (w 0x21402787570efa 0x754037805300fa 0x22c3c087830002 0x13c4ef8138809f)) (q (w 0x1dec05d84428117 0x13c4ef813c8133 0x4442ef80988223 0x2fc02789df0116) (w 0x22e1148756809f 0x26600083f50065 0x88c32b41118f06 0x6360c6809683ab))) (q (q (w 0x85e05f878f09e2 0xf72133c0bf09e1 0x24da14bc39f0e26 0x85c133829712a2) (w 0x2fc27a80bf0f1e 0x37bc17e8afe842f 0x42c084815e84cf 0x138467283b485ef)) (q (w 0xcec496830308a2 0xbee24486d50d8a 0xc4626e842b03a5 0x2b0c03d833d0775) (w 0x138422584dd0412 0x28c188436188a2 0xcec3f783610606 0x31cc03d82fa8147)))) (q (q (q (w 0x1b9405184e10856 0x28e24486c50daa 0x3392149c2930599 0x276c1de83751296) (w 0xf0426f89750cb2 0x246c46a8293078e 0xf944ec848b0dca 0xbea188c33b07c2)) (q (w 0x4f43bd80c70022 0x35146ec80830212 0xe4430f878d0ef2 0xbee0a9878b060e) (w 0x1df44ec86c50621 0x1e343c2877905f6 0xc463c583070c3e 0x2a3c6ed8cb70ef5))) (q (q (w 0xc441cac78706cb 0xc460a983070722 0xbec09e89df0f0d 0xe440a98d450106) (w 0x28c1ca42fb860e 0x1de418882fb0efa 0xc1c1c8861f0f1a 0xe42051c1530f16)) (q (w 0xbee0a9830706ca 0xb32188cc0516ed 0x2afa166c4a10782 0x16143be439580f2) (w 0x33941668acf072a 0x1de419b833d0852 0x6f2166c61f0f1a 0xed41de84df007a)))))) (q (q (q (q (q (w 0x2c7c4a0437786ee 0xed41e383c109c2 0xe541ba81a6872b 0x1b5437282cd06ee) (w 0x84424486ef0d8a 0x1e2c30f878d0ef2 0xbec3c380a30f22 0x391469d87d48147)) (q (w 0x1b941b0836a859b 0x122404f86c50daa 0x1e1c06380810ef6 0x1de41b281390276) (w 0x187c6ec877d0f1a 0x29543c342fb9bb6 0x1b5426e8365027a 0x20430f8489098e))) (q (q (w 0x3dc08581090ef6 0xc1c1c880a305f6 0x7a051c1530f16 0xb143c8410985be) (w 0x1e1c27089d10b02 0x1f343bd42c5816e 0x1604496879085f7 0x1dec3c382c505f6)) (q (w 0x188c037861f018e 0x54c16683111202 0xe443c5810f0272 0xd940518789060e) (w 0xb1618381530722 0x1e0a166cc35003d 0x1dea17dc2c505fe 0x36ac50b8a8f1332)))) (q (q (q (w 0x1672188c78b05f6 0x24c1df82150c36 0xd8629d836f012a 0x9643c9861b01f1) (w 0xcd41a281b5077e 0x69a0dac78b09fa 0xa3434186e5178a 0x1e2c25181b502f6)) (q (w 0x1743bf801f048e 0x1df430d898e834f 0x6d602e877f0b06 0x2f144d0861b090d) (w 0x91c25181b50f26 0x69c3c8805d0efe 0x4f4063805501ee 0x7c1b081170f02))) (q (q (w 0x2a3c03e813b0096 0x37543cb41a78f16 0x13e428489130efa 0x292c1ef8c2d0e82) (w 0x1e443bf8149098e 0x4ec08b80f700ba 0x19fc3c941b58ef6 0x186c0d381b50b02)) (q (w 0x3dc3c587890946 0x2a3c3bd807d0276 0x1b14224830a834f 0x2ec1e5848903d2) (w 0x36409e813900de 0x186c3bb84a3034e 0x1e243c582c50f06 0x186c40541a78622))))) (q (q (q (q (w 0x96630d878a836b 0x1dac44d8d9f0151 0x2a6272847910ee 0x1daa185c61b10c5) (w 0x1fcc43a880b0d12 0x6146da431188f2 0x14f446543459b72 0x26ac43d8c6910ea)) (q (w 0x1e2422c886e86c3 0xdbe172830307ca 0x2d1a1bbc61b1885 0xe465f384fd08e2) (w 0x460f80e70519 0x19cc31f8925048e 0x22346e381850cde 0x367403b801f0722))) (q (q (w 0x8dc0d681b70ee2 0xc5c4ae82f91b32 0xefc02e8813147a 0x21dc45e88830d46) (w 0x3472073c0010c36 0x20a43c980e705fa 0x39e45e800105de 0x4ec60280230111)) (q (w 0x2a920d6c05d0272 0x3021c8c0e70396 0x1dc00f806107ca 0xd743b089a70646) (w 0x13b440f8ceb06ce 0x127425984bd126e 0x2efa060c3bf104a 0x2e9440f8adf12ce)))) (q (q (q (w 0x1e0455180d1003e 0x239403b83a100c2 0x343c1ee844908e2 0x1c8454c84f10ec2) (w 0xe4435183bf0182 0x402e8da1104a 0x417780e70396 0x39e00c82048183)) (q (w 0x406082ef06ed 0x17430a88168183 0x286c48543778002 0xda1c8c05d138e) (w 0x467584f30982 0x1741778df2872b 0x841a6439f8002 0x2dcc60f4021837e))) (q (q (w 0x1a2c49e892511de 0x412382d70d1a 0x1af414541bf830a 0x1a2c49e8925040e) (w 0x170c00f434d8d1a 0xf0630d8820875b 0x157a1e2c61b0f51 0xeb21e3c3b90b1e)) (q (w 0xf261ef84f90b52 0x41e4ca81071b39 0x80a1f0c61b1b4d 0xb5c346893d147a) (w 0xb2c083801f048e 0x1740da83c107c2 0xbf4177839f0182 0x13f21f7c00105f2))))))) (q (q (q (q (q (q (w 0x80c0bd82150042 0x27ec4044021840e 0x1e74000805d0202 0x17416d82d7048e) (w 0x18c220fc01f0002 0x282440f83cf048a 0x34455d8bbf0ec2 0x107c400878114d2)) (q (w 0x19b4337892b0da2 0x7c30580610042 0x17f4224847108ee 0x5c41658be7020e) (w 0xbbc1cf80c100ba 0x861f7800105fe 0x80c19a85990775 0x5ec49e891f09fa))) (q (q (w 0x91c16b8c530d1a 0x2e046cc8995003e 0x1740108c831bd6 0xbf4177839f0182) (w 0x314a010c00105f2 0x36646d98247030a 0x161a122cc831702 0x2c9a010c1fd0042)) (q (w 0x265400f82450596 0xbbc1cf805d0a0a 0x8400082f905fa 0x2aec2fc81f2848b) (w 0x152c49b8ae3131a 0x8428a82450a9a 0x8600081fd07de 0x3dc080893b119d)))) (q (q (q (w 0x88c54942459356 0x5c412288bd0c5e 0x2a5c17c82fd0fd2 0x41778aa505fe) (w 0x10641ca43ef8042 0x233c259849509e2 0xfbc1e3837106ea 0xb6c346891f144e)) (q (w 0x1fa454b8171048a 0x844d588bd154a 0xbbc17f82fd05f2 0x2a4a010c0c10002) (w 0x29644d58abb00ee 0x254c54c82fd09e2 0xf1e4d580210002 0x12cc46783750c69))) (q (q (w 0x30455283c7093a 0x26ac17f8a97117a 0x4821e3c70f0002 0x41c177860b13f6) (w 0x4f4602800105fe 0x17f42388a790276 0xe7c02e81b71476 0xb2c0b8802100de)) (q (w 0xb2c18b83c70002 0x1a8a083c3c70002 0x27041d581f319d6 0x1a2c4928d890542) (w 0x265400f824705ba 0xbbc6418b811ace 0x4f407b80c705f2 0x402e81070276))))) (q (q (q (q (w 0x1bc1cf80c103fa 0x2060c3c70042 0x306060810785fa 0x411a823707c1) (w 0x7cc67483e083e7 0xf821cfc00105fa 0xfbe0008ce905fa 0x8430d80770ed5)) (q (w 0x30400082f9073e 0x186c43a4021878e 0x174446482388183 0xe7e00f897b132a) (w 0x15421e3c7f10001 0x37bc54284770a06 0x107e000816f0baa 0x183c35184ed15fd))) (q (q (w 0x107c289856305fa 0x402e82df0ba2 0xbbc0f0824e85bf 0x8416f81fd14d2) (w 0x39ba0f0c6a30002 0x28ec4c6800b0db6 0x29fc01082df03c2 0x78600081fd11be)) (q (w 0x15ec534860d09e1 0x417e802103c2 0x297c15089c083c3 0x320c0c282470202) (w 0x219c43f8aed05de 0x5c40ba880f12a6 0x7c0f081770656 0x402e858105be)))) (q (q (q (w 0x12cc30741e18042 0x2f6a20fc5190a2e 0x237c2788d0f11ca 0x107c16f84b317be) (w 0x20f0c02103c2 0x18543cb42df85f2 0x10ee1ef8b408853 0x8221fc1e1078d)) (q (w 0xa841eb44818b02 0xddc0008317048a 0x120e17f800087af 0x149c3398593011d) (w 0x1cc01884ff040a 0x262c3138a930cb2 0x21444448215046e 0xa2c15082b3062e))) (q (q (w 0x155400089251496 0x5640c281a30042 0x7241bb8247047e 0x1cc54940318386) (w 0x85411b898b040a 0xacc18b88511112 0xddc0d180010542 0x39a039c1c30392)) (q (w 0x13fc293852b0b2a 0x22244c586270cb2 0x614010855510a2 0xddc123823f02b2) (w 0x235430a81c30392 0x19bc039828b0d02 0xddc0c281a30062 0x1a0446a84668063)))))) (q (q (q (q (q (w 0x1842e0828b09f2 0xf442eb84190542 0x8dc1ca83e7062e 0x5c40b6800100ba) (w 0x12044578185087e 0x23ba039c1e106ee 0xd3449e82a1147a 0x50401882db0d1a)) (q (w 0x91c00f80731526 0x22bc0c28993047a 0x2a9412283770902 0x120c54b800105de) (w 0xc60f0843f02e2 0x290409683fb1ca1 0xa8449e8dc080e7 0x91c5148a5f0d1a))) (q (q (w 0x4f40378073003e 0xc406380d100c2 0x1741778aa5048a 0x22bc0c281710002) (w 0x120c54b83770902 0x78421481e1087e 0x1ce16483e08063 0xfba047c913003d)) (q (w 0x1ca073c03102e6 0xc5c039c0010596 0x39e000803101ce 0xf820acc0971545) (w 0x11b45f08603036e 0x145c2be857b00e6 0x26f20f0c0310042 0x324152868b1876)))) (q (q (q (w 0xb640e181c9019a 0x91c0df899314be 0xbbc1e283c10202 0xc40da818505fe) (w 0x17f42e2800100ba 0xf8412c81a3036e 0xbf4018807305be 0x39c0f08159003e)) (q (w 0x8400085810182 0x2aba060c0310616 0x11b431e40e7945e 0x1ae428341b59382) (w 0x6d4193857b01ce 0xbe403983e11382 0x1604018800105fa 0xc42060c0c10042))) (q (q (w 0xc5c17c81f30c36 0x30402e806103fa 0xc408380730002 0xc44d580210b02) (w 0x11c45df80608043 0x11b45f040318892 0x30601080fa80e7 0x11c46fc834b00c1)) (q (w 0x183c4c685c513f6 0x36040fb83dd126e 0x27040ce86a3003e 0xf1c63e83e10b0a) (w 0x1741178233062a 0xbfc17e802109ca 0x41e060800105f2 0x13cc2fb895914d1))))) (q (q (q (q (w 0x32920cec95309e2 0x28a416c801f047a 0x4045e286e70c6e 0x127430584b31bf2) (w 0x3046cc82ff18fa 0xbf417c802109ca 0x67418b41b78002 0x6760008107036e)) (q (w 0x40ce810719d1 0x40838316833b 0x30d421c8e50836f 0x182c2788a991cda) (w 0xbbc02e890b194a 0x139406085850a0a 0x29d400082ff0042 0xbf40db8973072a))) (q (q (w 0xf1c0b880c105fe 0x29a0dbc001033a 0xe5430589c7025a 0x25cc2dd85c3185a) (w 0xbbc17f82fd00ba 0x13942c2850502e2 0xc5c06080010042 0x40ce83c7036e)) (q (w 0x290465c40a7820e 0xf5c06380d100c2 0xc5c54b84290b0a 0x30417782ff00ba) (w 0x13940ce83c702e2 0x7c08380010042 0x13ec4e641b7814e 0x161412288af1452)))) (q (q (q (w 0x842728a97117a 0x5c4060800105fe 0x7c123819d078e 0x29e0db83df014e) (w 0xbe405383ef1356 0xdda053c1070002 0x29c5c0822f19d2 0xbf401084e500ba)) (q (w 0x320a053c00105f2 0x139417c82fd173e 0x417780a70042 0x417780a7154a) (w 0x1a22010c92d0003 0x423e40a7879e 0x2254361886e8183 0x2e3407c41078002))) (q (q (w 0x19a4333833f0d42 0x292c1ba856103a2 0xf4a0cec0010292 0x2f451841b7810e) (w 0xf3c08341bf93a2 0x6dc037820f037e 0x21404386b10b06 0x7a083c0830eea)) (q (w 0xb14473412d825a 0xb143c141b781a2 0x7460008e18837f 0x16720f0c0010911) (w 0x2dec1dc41f38002 0x4063843283ef 0x91c0ff897e848b 0x18ea0ffc001095e)))))))) (q (q (q (q (q (q (q (w 0x31c0ff425980ee 0x1bc09d813d01ee 0xb2e1fd801e8593 0x7a12ac255003d) (w 0x16ec00f42df8b7a 0xc462df801e8617 0x7a18ac5c1003d 0x23fc00f433f8a06)) (q (w 0xd362d185008697 0x7a1bbc5b9003d 0x418943958b66 0x98e2d182628627) (w 0x30a1e0c5a30811 0x174400f40c38002 0xf1e00085ee878b 0x17aa1e8c0010be1))) (q (q (w 0x168c20343d78002 0xfbe200801e87c3 0x167a1fdc3ff003d 0x42cd43ff8002) (w 0x96e12d801e8803 0x7a203c5d3003d 0x97400f425f84be 0xc3e000830e84bb)) (q (w 0x141a204c0010b41 0x44b744298b46 0x11f656d801e887f 0x10ca240c00115a9) (w 0x2a8c00f44338002 0x1226335801e8907 0x241a21ac0010869 0x2a0400f44a18002)))) (q (q (q (w 0x12be4b9801e895b 0x842191c5a30645 0x421b42118002 0x5260008148886f) (w 0x122a243c001090d 0x43f0448b8002 0x13365b8801e898f 0x2f0a26ec899003d)) (q (w 0x1cec00f44df8b46 0x13a62d18ba489c3 0x7a276c5a31761 0x168c5d344ef8e86) (w 0x140e00086e88a03 0x2ca2283c5a315e5 0x302400f45158b46 0x1476605801e8a2f))) (q (q (w 0x7a15ac0010569 0x168c5e0452b986e 0x153e638801e8a5f 0x7a273c00109cd) (w 0x168c61c425784ae 0x157e655801e8aa3 0x1b0a2bec5a316a5 0x429f458f8002)) (q (w 0x150e00085428a7f 0x7a2c9c00118e9 0x329400f4595932a 0x166e00085d88b33) (w 0x7a2cecd75003d 0x4538459f98d6 0x16a6569801e8b43 0x9d215ec2bd003d))))) (q (q (q (q (w 0x69400f42758b46 0x16ce6ce801e834b 0x7a2dcc0010c81 0x308400f45bb9b7a) (w 0x16fe6cb801e8b7b 0x197a2e0c5a314dd 0x79c00f45c38002 0x17466f4801e83cf)) (q (w 0x198a2e9ce23003d 0x433245d58002 0x176600089908baf 0x19d22efc00113f9) (w 0x434845eb8002 0x17be000869a8bdb 0x1ada1c7c001071d 0x371400f45f18002))) (q (q (w 0x17e62d18a048bef 0x7a308cb1d003d 0x437146159c66 0xd7e1af801e8c37) (w 0x1b2a30fce4b003d 0x168c08f462f8b46 0x9960008264823f 0x7a318c5a30d99)) (q (w 0x40cf4635946e 0x18e662a801e833f 0xe9214dc29b003d 0x168c37d43a58b46) (w 0x18fe2d18d5c8c7b 0x25821eac5a307a9 0x168c6ad46418b46 0x19664be801e8caf)))) (q (q (q (w 0x7a32fcb21003d 0x43384097812e 0x199600087268cc7 0xd0a333cb61003d) (w 0x2d9400f43438002 0x154e2a9801e8cd3 0x7a335c687003d 0x412946478c8e)) (q (w 0x19b600088a884a7 0x7a27ec5a309f9 0x168c1c3466f9522 0x19c66fa801e870f) (w 0xfc21ccc0010731 0x168c15c43f18002 0x19ce3e4801e8573 0x7a33acc59003d))) (q (q (w 0x428f467f934e 0x7b62d181ec8a3f 0x26da1fcc3f9003d 0x444e46818002) (w 0x158600085608d0f 0x2412344c5a312c9 0x44df468b8002 0x1a4600086c08d1b)) (q (w 0x162234dc5a312f1 0x1b3c00f45898b46 0x93e2d1824e8d43 0x2e42354c5a3172d) (w 0x168c4fd46b78b46 0x1afe3a2801e8d73 0xb0a325c0010c95 0x271400f42c38002)))))) (q (q (q (q (q (w 0x1b0e4bd801e8d83 0x7a363c5a30ff1 0x2e400f41fb83f6 0x193e2d1864e8173) (w 0x7a0c4c0010311 0x2bfc00f42398472 0x1b36553801e8d97 0x7a095c12b003d)) (q (w 0x4554440d881a 0x1b8e00089228d9f 0x176a019c0010065 0x456045db8002) (w 0x17d600085f48dcf 0x201a032c00100c9 0x2ad400f46e98002 0x1bf646c801e8df7))) (q (q (w 0x7a0f5c00103d5 0x25dc00f470f9712 0x86e000821a8e27 0x2cf238dc0011199) (w 0x2bc400f471f8002 0x135e00084d68e4f 0x17a2322c645003d 0x426845e98002)) (q (w 0x168c42b44d18b46 0x1cee2d18b448e5f 0x7a13bc277003d 0x4584473f955a) (w 0x1d160008ba08e87 0x7a39bc5a30e6d 0x41e64749962e 0x1d3652e801e879b)))) (q (q (q (w 0x7a3a8cab9003d 0x2d7400f475396ce 0x1df669f801e8ee7 0xb523c3c00115a1) (w 0x459242d58002 0x7600e801e8f2b 0x2ba03fc5a300fd 0x407c40af8002)) (q (w 0x416082801e81f3 0xa5a0c6c18d003d 0x99c00f42978b46 0x168e00086f484cf) (w 0x7a000c0010525 0x227c461401f82b2 0xa4e0a88acc82b3 0x346237ac8b11bc1))) (q (q (w 0x21c042893101ae 0x1f2606b813c8f67 0x20d43e6c2290731 0x1ecc0a982a10ed6) (w 0x17441a87c90106 0x1f266a383c08f67 0x20ca1b4c36910f5 0x121a3eac83b17ba)) (q (w 0xf7c1d387df9342 0x26141ba80f7075a 0x5840b185830d6a 0x1f8608981171272) (w 0x306415581430065 0x32441ea80e113be 0xbbc3f0811b1416 0x161449c8113022e))))) (q (q (q (q (w 0x89649c82250fc3 0x32b23f4c2ab0065 0x36409f820f199a 0x19743f08939044a) (w 0x8b400542258fc2 0xaac3c0400b8462 0x330c4c3815c845b 0x1f861e581f28463)) (q (w 0x157624584fb0ab9 0x1fc6431845310dd 0x209a3f9c2110d29 0x20823fcc8290a7e) (w 0x2cac32847fd9c7a 0x5be0b785ca8ca3 0x20a44138dcd1001 0x1ffe24e87d88b97))) (q (q (w 0x322c6d381510145 0x200c1238588900f 0x205654789308b13 0x200a415ca8f1cd5) (w 0x20fe41d883d1b9a 0x2082240c3cb0901 0x91c032484f8b4a 0x217e2e2843690af)) (q (w 0x404336486d8622 0x202c22487fe90f3 0x202c5fb880f1b5e 0x1ffe3ce880f1b5e) (w 0x2fdc442c4490b49 0x18f409e48878f3a 0x13ca449c0df111f 0x1ffe40787ff0c82)))) (q (q (q (w 0x1ffc40581451109 0x13a23ffc77f0f3a 0xdf6196837d0972 0x22b412580471691) (w 0x129c25285b905b6 0xbbc40088790202 0x1b9440287bb101a 0x184060863703c2)) (q (w 0x11c5fc8802808f 0x133c00d86e3008f 0x78436a8bbf0f3a 0x1ffc03084491012) (w 0x129e34c84e48497 0x31c125875f1aa2 0x133c5df801b008e 0x18422481e10daa))) (q (q (w 0x11e3ce87ff1012 0x1eec40688c10efd 0x129445680610036 0xbbc40088790202) (w 0x2efc26780471006 0x20240f086d50dca 0x1ffc030879d0892 0x125420c84e8808f)) (q (w 0x205c0d4877e8497 0x203c24989108353 0x202c02384b30496 0x2552249c7ff110e) (w 0x202c023849308ea 0x50c0d444a5910e 0x39b20d4c77f0f3a 0x1ef409e8a990102))))))) (q (q (q (q (w 0x125c02b84a5022a 0x11c259824b0926 0x31c3ff88871016 0x2e0401a80928927) (w 0xffc17c8081042a 0x2f7c4aa83bf1a1e 0x125c72a81150f7a 0x1b54401836b07be)) (q (w 0x8440f081a90e3a 0x14540268571074a 0x92c03084490cae 0x221c40580470966) (w 0x81a026c4930ffe 0x5ec27281cd00f2 0xdac27e83e90b0a 0x258c19a833d066e))) (q (q (w 0x30434888110daa 0x204c01085f303c2 0xe241d2837d0c1e 0x12cc249804d14d2) (w 0x2034443880b008e 0x184224880f0f76 0x21c27240478ffe 0x6a6598866c809b)) (q (w 0x73619983a304f5 0x108c60283b71835 0x4e40e6832d08d6 0x12d454c84f30276) (w 0x2440354337821e 0x4c409b81f90092 0x3dc5bc88ac80d7 0x6c06380cb00d6)))) (q (q (q (w 0x1b5437280a506d6 0x108c03081e107ca 0x2034196840b08d6 0x20243bf84490f76) (w 0x11c279880f066e 0x1ae36881488037 0x37c0308091977e 0x14ec27e40a5818e)) (q (w 0x140c0f988110197 0x1394111863d00c2 0x4f40438025004e 0x6c493875f077e) (w 0x20245f780a509e6 0x1124023880f066e 0x2a64279801b039a 0x11c2628047101e))) (w 0x1b3423583da8037 0xb2c1cb8a5b0666 0x52c6670b76 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,871610736541923761314897461318),(3,1026919682631073927),(5,8412526042863006523531),(6,1026919682631073939),(7,657604719695413264),(13,1013429225384730678),(14,8523220013704488566848),(15,1121526064218824818),(16,56630755123222),(20,968376736503873600),(21,123709756620954),(22,824254950284402785),(23,11437526291493953937430),(24,846826250805483333048840445974),(25,4362534944),(27,524949448326762068645235622033),(28,6494010598407284031622),(29,7084094707692833284118),(35,977381185167450166),(38,9597673518),(39,123709488103448),(46,1581239),(47,127005874454574),(48,14362787926),(49,1121523315305283751),(50,481917599077490714),(53,343),(57,9187505487633588879541),(58,55497439296893703018447289698463531025),(63,70730683807088795433459776),(69,79169199677464),(70,842273747645841542),(71,136903291977842),(72,517963990832963606),(75,121510666362994),(76,1116998272918495264),(80,7084252335878412132379),(81,1008856348672401432),(82,8412706209940530405490),(83,463918594066341905),(84,70730425570681214542282794),(85,91280983579205981667024943),(86,129205167079563),(87,34760639186070445586989094),(88,12618117938603604238358),(92,136899600736370),(95,123709622509592),(96,432),(97,1585320401054597152),(101,1040440376714748009),(115,1058470171944525996),(117,15200986377992186560592),(119,544971292731105312),(124,58829979648070),(125,1925166),(127,1121514518809747513),(130,9187519005580706119794),(131,1116995523670302840),(132,1121525514999611506),(136,1116998272918224920),(142,1053962721878720659),(143,8080637777418975797363),(147,85771571175457),(149,995413728706117746),(150,1035946121862733938),(151,125359426855069),(153,837755296960430113),(154,84672462856331),(163,35737349365777),(164,420),(169,123154966519841),(172,11142698207316199915534),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,12618117929805699014681),(179,92918531571846),(180,95117554827398),(181,99515601338502),(183,136904634196149),(188,14362820694),(191,9187577553474769576146),(192,13208413748962376736809),(195,91282164305955031011942438),(196,6510313504),(197,88859922021831174867181574),(198,8412728729038178885746),(200,792729753094529159),(206,9774940824157369249809952844001855288899333668874),(207,1117019163707097185),(208,55012618834602977764950150),(210,124256962101362),(211,8265109704713401802776),(212,675603172198932567),(214,963876434807570576),(216,14362001441),(218,9187514494832843620521),(219,67706930267846502879862807),(221,8597223189171867369610),(222,1558296054712582170),(223,123158187483160),(227,15436898479),(230,68916889240304328551669914),(231,1121499123834839191),(232,175926222979119),(233,1558296054712647706),(234,544992185129754641),(238,1058448728716075162),(240,428),(241,1053937981860438154),(242,1053944578930204810),(243,124257096343666),(244,6510313560),(245,463903200903553035),(246,7490220367124035100787),(249,6979977264),(250,62871669594184056575180936),(251,55497297290311987246705499096362401806),(253,136903963025522),(255,34758794277445106273533967),(260,1558296054712647754),(261,74961665921321318558793817),(264,413),(267,15101255704),(269,3914940838624181572004660757348374),(274,14429937839),(278,837705268711596087),(280,7932888173449453944978),(284,9187505468389987778674),(285,12618009843415447429145),(290,83016886444082),(293,8117553800061971415155),(294,14497276039),(295,1058460825155879027),(296,8412557571359201657000),(297,1585320401255899168),(298,100617462112370),(299,1121520564580032626),(300,8486322008206566809615),(301,102816619585650),(302,100617327632498),(303,102816350888050),(304,837769598330101906),(305,819754100241612915),(306,292764765259038737),(307,1121521666037915762),(308,247617327665806404465943920669),(309,11437373171306787553299),(314,74053569468954403721560179),(315,136903963377778),(317,990908476791406732),(318,16712007861),(328,136904768413877),(329,864770299802165273),(330,842274297670394003),(331,8302030246898474025075),(333,1017933924591100018),(346,1441187618443493401),(347,544988887400505424),(348,69521278381151396816289907),(350,842274297670320242),(351,9150593984536695742522),(353,56630687440910),(354,123149664657432),(356,517946396431998991),(357,120410953375858),(358,1017933926738837618),(362,436899197003243549),(367,134155586650226),(370,1540279456911376406),(379,94018781536390),(381,123155838672920),(384,544971292731113504),(385,1540278906820018198),(388,1040449725516931207),(389,134155586912370),(390,8117508731076321869964),(391,175926222979104),(392,134154512908402),(393,1441187618644951072),(394,1099002567986659442),(401,8043753311868605218931),(402,14794739153262386675778),(411,8412728727938801254557),(415,129208120270962),(417,7084198299829709168678),(418,74961887138067387179720743),(421,842271545871089778),(422,15705333875),(429,968376734691368993),(431,74961924220793590769696882),(432,74961887327287293757808687),(433,8523364151434700570771),(434,118208037265432),(436,9150593986731289845789),(437,1540279456911474710),(439,103372308143959300899389462),(443,124808731189362),(445,125904550895649),(447,1053963273782313099),(449,117570471080877648846643206),(450,1035928531287302288),(451,70730241085215083955568755),(453,1630361895557537869),(454,6774587281134563412350251209130054),(455,299615947693400735936191938592),(456,106115355844787),(457,1630361895557636173),(458,134705409843314),(460,35737886392352),(462,846816881224440323224990384150),(463,75264266216530858271408242),(467,1558295504352788506),(469,136904298897592),(470,124258908258418),(472,2434136767347830231678982132613144),(473,1414189110826254383),(474,183623811153990),(476,183623811153934),(477,183623811121166),(478,183623408467982),(480,981901281160478835),(481,1837523629186359362),(482,16712114290),(483,1693419988130136120),(484,97863179329587),(486,53332219731985),(488,1693419987324829752),(489,1116995522328051832),(490,69521278376613707965841523),(491,1693419988130267224),(496,963886882650996851),(499,125359426830481),(500,2332724718724998253256490438705158),(502,111829881547431942942285874),(503,120410684416114),(504,747786514375157185341655736334),(506,136352328237113),(507,972895731307700371),(508,70730573176184295411294322),(509,118211661160562),(511,202317387923504),(512,202317388120144),(513,12765664863547799822362),(515,136905641074802),(516,202317119488048),(518,75264045004242751826755698),(525,121510397894811),(526,1035945570160394329),(527,15369773275),(530,106393737132202688451706912),(532,15436898419),(536,4464575989929335848985),(537,30790016974870),(538,544983387359035417),(539,66528238829624),(541,1932160244524965910),(542,12618090917005437362198),(543,29319698144468883111936022),(550,127008090284167),(559,11806925119050203201568),(563,13208332681419566800943),(566,1121521666105204940),(572,15033565265),(574,8670811988389457387634),(576,436897547333189664),(577,136905037152370),(578,203417369329699),(579,416),(580,842273746773524594),(581,424),(582,1012735900393173226457181380626),(592,3984965150913935835206),(595,11677474848),(598,129757473316978),(599,128657961689202),(607,1026944424528289937),(611,58830046847058),(612,1504258905759424519),(614,101167351881842),(616,70730646931578211273465906),(617,100953940049995807582715918),(618,183624683593798),(619,8634085085595334041626),(621,12323397936965328486480),(622,986407080079966322),(623,1040433780785995891),(624,9187505489833484804210),(625,55497419007053436558229601451265015874),(626,1425454),(627,53332220182560),(628,8117553798412569755763),(629,12765561280206010277917),(630,981902930294153331),(631,9003029041347177382002),(638,1044962120431878259),(639,194621209395299),(640,8670983144970533838963),(641,517970588104065111),(642,15705358563),(643,74962071812766076648358003),(644,1859759),(650,1117022464725688435),(651,124259378307186),(654,1058472920589443186),(655,292764765258981393),(660,13208337187767973240879),(661,68312389450507019835555954),(663,6863013045421294633075),(664,1116994966531817529),(667,1504258906900848654),(671,517972787932479526),(673,63779392733266),(675,8486326530506415587471),(676,13282196222757367775272),(679,1121520564580049010),(680,6899902034917157068915),(681,9187537010630480781426),(683,108203325458526339015991366),(686,517973337956999210),(687,75263971167721363864731762),(688,58830449360938),(699,864791742829297680),(700,436884901674221593),(702,121510196109427),(703,130307833036972),(708,579425458704555253046377447483),(711,58829979648014),(713,202317119225873),(714,136904365719666),(715,4464548963384440586272),(716,134152365400178),(717,4362469408),(718,986407080079450226),(719,8412701695891448356978),(720,53332488618016),(721,335),(722,6510280736),(724,1099002566443196530),(725,3837283091039662759968),(727,1008901984511967265),(729,136904768422002),(730,103369872980071943854538774),(731,8486484144393913065499),(732,3959832602),(734,8412701704137785655410),(735,9003065053099081228402),(736,1062978718233084019),(737,58827831918639),(741,7261682063565781206096727329161263),(742,1675403390463148084),(743,112443752355270242096021554),(744,8338910223695174844530),(745,1121525515335155826),(746,436899197002973213),(747,26391433527334),(748,128657490935875),(749,4464512930189374914577),(750,16711876789),(751,206716307021912),(754,221207),(756,4464548958986394001440),(757,463901001410535438),(758,3959767066),(759,63225878470682),(760,6979706897),(762,202317387800593),(763,1099007517198532722),(764,569516196250901509626647462003),(768,183623139598350),(770,9150449852303505703046),(772,1932092074401251350),(776,581901340111485298318801174642),(777,100953939833753197487767566),(778,75263971208255959467368562),(779,1035928528602734689),(780,175926222913568),(781,66527433523256),(782,9150639005135377096731),(783,986406525961592946),(784,14351864145614343323654),(785,14698127502),(786,10537255051),(787,14315123789751604543522),(788,122407096840672632358789126),(789,15089733908562725388294),(790,15089887040847405711394),(791,6863017558368448749683),(792,70730646814484068185931814),(793,486442090432421920),(794,9187514500331140194418),(795,3547451),(796,1017931725567844466),(797,8486322008206566809616),(798,981902925864427635),(799,7785363769252576936051),(800,8412728726839155630195),(801,544988887132012576),(802,8670834484396086411328),(803,1121522762932101234),(804,3514649),(805,63779392602162),(806,544988887400448032),(807,70730204092626300297543706),(808,61479228978961233119234380177795850274),(809,8264843959344669401113),(810,14794739135668052885538),(812,968376736503914610),(813,1062978719843696715),(814,11745312907),(815,124255217016946),(816,3350823),(817,463901001343385614),(818,11807033199941621514272),(819,990912328974811250),(820,118761685409906),(821,70729060313450380912541810),(822,517964540790104090),(823,842273747041992818),(824,68916815462319288170643570),(825,9187496482084272898162),(826,136904365981810),(827,118209782169742),(828,864744460742484032),(829,9187577550176570228920),(831,136904768684146),(832,12987624822860203638816),(834,3547447),(835,486432745187573774),(836,1058448728984215667),(837,481941791085092944),(838,66194370657973198062354454),(839,136351656190009),(841,1035908187906162790),(843,981870486714064929),(844,4362461216),(845,7505070978810781986962331767668786),(847,3547457),(848,842273745968218226),(849,136904500322512),(850,554633711406355378818611798048),(851,14942313105852063088706),(852,6899902032168378056819),(853,702641815480746012),(854,15052993570294320398402),(855,66527366414392),(856,1116972981198831736),(857,127006478778432),(858,1053922586415644778),(859,981904029939548275),(860,9039931540542544633971),(861,931005871429933259521228963936),(862,188431),(863,102816619323506),(864,842273745229897842),(865,15369388146),(866,3514703),(867,8080637785666051260531),(868,3187027),(869,9187505488181733982322),(870,8670960626972531286130),(871,95667175825440),(872,3449175),(873,106115221545105),(874,3514711),(877,1026919682631098536),(878,1008911882129981473),(879,2332704912893443004169322554933273),(880,103371644061172647422779414),(881,4362338321),(882,3514715),(883,486432744583594016),(884,544999332492271641),(885,916177787583101432530488442964),(886,104580717454782197068726298),(888,2892057),(889,8670983145520625295575),(890,111230326025557510051078161),(891,9150449853955188408377),(893,136903694557298),(894,69520134538887693346193522),(895,1121521666641600657),(897,125359158263965),(898,74961887327292789168209952),(899,8043645193034236928064),(903,9187496480433126162546),(904,3416427),(905,75264044981721456765763698),(906,100953792304834403987759118),(907,1892398),(908,130306826453197),(909,58827831894042),(911,30225580726326076767526938),(912,1121521666642116753),(913,32342123342433154566053902),(914,125359426855099),(915,8154406738768166010994),(916,136903694032953),(917,3416435),(918,3449203),(919,1666451723256750181),(923,950359589014364275),(925,6863013050369096867955),(926,12618009843414642122777),(927,986407080079573106),(928,102266796662930),(929,1657384041869484079),(930,3914752661462082455042698206429198),(931,35737886384160),(932,75263971190229466262765682),(933,1049465171444301974),(934,69823841890960828628648050),(935,1035946124077547667),(936,8338910223695779127410),(937,1017933926738641010),(938,1504325430508339214),(941,557105359801668975219615940622),(942,122407429003680743806222365),(953,616563056637854147962161602674),(957,80273610948632),(958,100616455217266),(963,1349350270884799217797039792347705817379946530),(970,544988887064903712),(972,15101198493),(973,1053947873035296801),(985,1008906933590188128),(987,123159866687693),(988,61146942240142593863819813062277922882),(990,819735405792378934),(992,837749804301860922),(994,15101264029),(996,8302016733896340799603),(997,963869287847886934),(998,35737886261265),(999,981864992377716826),(1001,1008912431484043360),(1002,896338109720888330699430953002),(1004,53332488683552),(1006,1053962721878532243),(1007,347),(1008,6980116528),(1010,117659959246994),(1012,35737819152409),(1015,1540287703315832914),(1016,9150593986729276547159),(1017,321),(1018,136904634466517),(1019,67705232969259177191153689),(1020,70730646787462470421659686),(1021,101709188030496),(1022,1008923976758140986),(1027,67706930258886040453079073),(1034,8265109699215844524128),(1038,193520556769312),(1045,8265109705263225643104),(1055,7261682063566002567025611843829807),(1063,1008908577018429472),(1067,4243233054552609906714),(1068,11745239063),(1071,134698295296056),(1072,986393881913376832),(1074,7505070978808051422927532427984912),(1078,7748434218219788238904),(1084,4243165518152532975645),(1090,14563418144),(1095,981902926334189683),(1097,119861196939379),(1101,1008901983707070513),(1104,183624952004678),(1106,788223402808057895),(1107,125359158403281),(1109,1035943925054292115),(1110,12765664862997775466522),(1112,1117019166458323040),(1113,1117019166458298457),(1114,842269349062525062),(1115,3449209),(1116,3088705),(1117,1058466323049701515),(1119,3383599),(1122,1414228693244788762),(1123,1693419988130259032),(1128,12765664871794137030682),(1129,222108463186019),(1130,3481959),(1131,856725237389530740534217719834),(1133,91282533294879697443012622),(1134,108207347222540873015803968),(1135,136904500322449),(1136,136354475982937),(1137,100615380738099),(1139,864791189852258327),(1140,123314123386405015691821122),(1141,15369650290),(1142,1026926829188128907),(1143,11142297321521979711530),(1144,1035894441594331193),(1146,136354474958935),(1147,1441187618644942880),(1148,113648177664763678119362614),(1149,11142315338119512449038),(1152,14698127495),(1153,118211527385238),(1156,1040450275608158358),(1159,995401077208334400),(1160,1026944424864342170),(1163,963850593868234838),(1164,1053958323832209555),(1165,3514721),(1166,3579082717203257483296),(1167,3481935),(1168,93693927983656080322551830),(1170,3449143),(1171,1026944424864284817),(1172,3948040130969437732893),(1173,3416379),(1175,864771402066083904),(1176,1008886590141939808),(1177,837755852756664378),(1178,8265123232005697019962),(1179,125359426871496),(1180,14429839495),(1182,3481903),(1183,1657384043010334767),(1185,14429937811),(1186,864770297587687439),(1188,1121499123901980838),(1190,12282085511),(1191,123158188392481),(1192,123709555286161),(1193,1876188),(1195,7084373963310357364800),(1197,175926222905376),(1199,118207567044679),(1201,3547439),(1204,123314123386407213708361757),(1205,125359158419656),(1206,9150593984536427307062),(1208,9150593972441799458873),(1210,14315123807345938333762),(1216,120409073827982),(1217,10335953035),(1218,102814740168794),(1219,96217603424395),(1220,102816082477195),(1221,2028404386284037923462673126735878),(1227,199027308986435),(1228,14698602643),(1229,14698340499),(1230,3383631),(1231,15975362285431414972430),(1232,3416411),(1233,284754017687192385712879280150),(1234,1896072624640409638),(1239,8486484121853924925523),(1240,12618608874393092939858),(1242,1612355193964904486),(1244,824241204979908742),(1245,8634112177563386011744),(1248,16711983288),(1249,3481969),(1252,13872496542763082063959),(1253,12483674283),(1256,1053962723422060682),(1257,8486484158686758821927),(1258,136352328261805),(1259,70729060313450381449445510),(1260,3506368),(1262,8633918497494601515146),(1263,118207634554904),(1264,136354543091917),(1266,2170465435547780508135207559380998),(1267,8634062617631083839635),(1268,13208332681418425950255),(1269,11142315338119445266446),(1270,1008927827197239452),(1271,9150639008432972570679),(1272,986391135013691527),(1273,1121499123834757255),(1274,1008926723457204320),(1275,2580783),(1276,1540347076943732758),(1280,14698373270),(1281,120960977576075),(1283,1053900593430798365),(1284,837748699420827695),(1285,102814740168732),(1286,13577348630436500594705),(1287,1035948325248360595),(1288,1666466560019808306),(1289,15839494261),(1290,13651108582383788974135),(1291,14698029195),(1292,1008906378532102201),(1294,1121530463070650568),(1295,14161232019),(1296,134156191015117),(1297,116010826260627),(1298,990912328974688403),(1299,3481963),(1300,1414193508872806426),(1301,8633918500243380584595),(1302,1053921483749416976),(1303,8670987648569556959387),(1304,120409074057386),(1305,12550643862),(1306,15369437304),(1308,126456119541907),(1309,136903694753961),(1310,12953518129),(1311,986406528176316550),(1312,1035946125889290383),(1313,1035946125889290374),(1314,1121524965713928361),(1316,1103507268132503709),(1317,3449191),(1319,8412728729038447386839),(1320,1058469622188753101),(1321,69521647356570215791648968),(1323,15235244200),(1325,1053963273782313164),(1328,1026944424662982860),(1329,1035951066443358295),(1330,8634112159971199967296),(1331,100617260679225),(1332,1121521666642092236),(1333,125356876300427),(1334,7084387452663326171179),(1337,1026944424931451080),(1339,118761685434515),(1341,968379483135492160),(1342,12953493680),(1345,8264843959346414444571),(1347,112443752355270242096283730),(1348,123709756686490),(1349,100953792421997818657062926),(1350,1026944424864284875),(1351,14429593735),(1354,810742502202146832),(1356,15101296841),(1358,1117016417009008840),(1359,15839469781),(1360,134156123865292),(1365,164713282704414588596787910232872816140298),(1367,129207314784410),(1368,113648177664781276613640246),(1369,113648177664781277352894518),(1371,118211594494102),(1373,123709823754385),(1374,74961887183135819113562144),(1377,247615514018863101733507317766),(1378,1121520016703504534),(1379,111230326025539921086251056),(1381,100953829153288755230457870),(1387,1099008066753142984),(1388,202317388120161),(1390,1585333595798052896),(1391,1504261105521393678),(1392,13208413755560050876503),(1393,9187532516379252588744),(1394,129207382007947),(1395,163425615864559321056148537350),(1396,9187546023329575608521),(1397,1013431425616576576),(1402,1878064270491967514),(1404,981890277923299383),(1405,7261672134656253607546756510081111),(1406,118761685926023),(1408,12953452601),(1410,8634058116775201751104),(1411,1035946675981140168),(1413,109413756493959),(1414,886440030163260558108099764314),(1415,1612355193965133894),(1416,1117015860943978528),(1417,1116958682647896093),(1418,1121520017039089872),(1420,8634112156672665083962),(1421,1040450275608289415),(1423,12619077197077225750535),(1425,8634112154473641828406),(1429,15089887047994768236578),(1430,1504258906900848714),(1433,1228939),(1434,91277847448039477437923375),(1436,221199),(1437,1026944424058880157),(1440,1932092624492707862),(1441,11806208971389616259097),(1445,120956816359563),(1446,124806851911818),(1447,4362313745),(1448,8080376546100734115868),(1450,824244503850336284),(1451,118209782194321),(1452,123708816728209),(1453,1053937981860438159),(1455,1117010915222438008),(1457,2028466291749516060051783729364998),(1460,981886983818403975),(1462,15101198541),(1463,1228815),(1466,13624287371),(1467,86321730297995),(1470,1666466560019808338),(1471,1504261105521123345),(1472,819754099772031030),(1473,1121517267923894353),(1474,120960977551547),(1477,118211594018951),(1479,118761684885575),(1481,1053921484755820559),(1482,837765748294303802),(1484,117660697346182),(1485,134156123865297),(1487,136902151102633),(1492,101167351947411),(1493,1121530463137489065),(1498,8634098644228005576842),(1499,1666466566462398514),(1500,1261583),(1501,136905572950073),(1502,2028466291749552949036883760136210),(1503,12618090910408166268950),(1506,1558304301117038618),(1507,616564265785070719723181252782),(1510,247605539200129040543652315146),(1513,193520556802080),(1516,12282183827),(1518,13355960682153648021546),(1519,15101288656),(1522,9187577556774378307793),(1523,1121523315305357481),(1526,1116992769656299574),(1527,819741454247182390),(1528,819690869933482001),(1529,1117010367546597430),(1530,1612345298024849446),(1535,1026944424931295389),(1536,120410617757883),(1537,102816485294234),(1538,117659959222411),(1539,1121521666642018508),(1542,981904030141407378),(1544,12550643854),(1545,1117016417411711188),(1547,1117027412326662344),(1548,842273196279382070),(1551,11437499272096421175334),(1553,1950085030084952078),(1554,9187514482735061278822),(1556,8265109701964690702432),(1557,98416425255046),(1565,29922832695026112912244742),(1574,74960116241692341310070841),(1576,7084337934513203847201),(1579,120410684416142),(1581,14698496157),(1582,100615448510550),(1584,824243403734728790),(1588,8486511180284925698087),(1590,127005942538378),(1593,1504258906229702670),(1597,9003002005453882687644),(1598,810742502202245148),(1600,12765628834750780629021),(1601,837768498281513018),(1602,11745280135),(1604,968374537145409671),(1605,864790096045736000),(1606,1657391190238568465),(1607,864787345521631296),(1608,864793943195304000),(1609,1035945574924869696),(1610,995415378779332754),(1612,12282282131),(1613,833262149740863630),(1614,1008891537675518010),(1615,968389380887666823),(1617,837755299107913761),(1619,1116978476005138460),(1620,1117012560865607769),(1623,8264979100320718872634),(1625,1504261105521393734),(1627,14429692051),(1628,8633913997743332073614),(1630,55919534564749182701256838),(1631,96217066496016),(1632,136904567431383),(1633,118209245298823),(1634,968374534997622918),(1636,9187505475537685807239),(1640,968374534997680271),(1642,14429905050),(1643,806229005225246854),(1646,53199082445646305766228104),(1647,53199082445646305497776263),(1649,129204830912566),(1650,247615514129579596624601300998),(1651,15705268371),(1652,136902151110825),(1653,1026944424327389329),(1656,1896078671618916402),(1657,12322888965331752198158),(1659,13355929156955920621615),(1660,111829881506892948957519927),(1661,1585320401255530525),(1663,1116994968142667834),(1665,9150242661980829327447),(1667,828762946549137542),(1671,14295900304),(1673,1049465171511795922),(1674,1053965465221275735),(1677,968376736503939206),(1680,7121262966551994310710),(1682,1026944424528707788),(1685,129204830519342),(1687,11142315338119512449041),(1689,119860794843274),(1691,842273746773565590),(1692,12349530247),(1693,12282208403),(1694,9187577528183787217046),(1696,7084252339176946802713),(1697,100616790794378),(1698,11745337483),(1699,123709354041488),(1700,936828446616674440),(1701,114358941212808),(1702,1504258906229186574),(1703,828762948495360138),(1704,11745280145),(1706,1116991675178483832),(1707,14698274955),(1708,846818694760842776950768074774),(1713,8412728729038313152669),(1714,1040455772025438313),(1715,124806650757288),(1716,1026919682631073959),(1725,68915671629080378624761991),(1728,136903225057464),(1729,120410617364555),(1730,864757655418904640),(1731,9187577554575019221164),(1732,11437499272096421175318),(1734,1121521114201645228),(1735,136904298914000),(1737,1053965470992777249),(1738,98967590600728),(1740,1053941280395296874),(1743,1008926170479853643),(1746,67707889381477186628796509),(1747,1008905284121591904),(1748,1008892088102420513),(1749,85771571437601),(1751,1026944424931434711),(1753,1035926881885814886),(1761,16711983320),(1764,175926222979120),(1768,123617129618052973334986786),(1769,950361788171845811),(1772,11745312913),(1773,10537279627),(1774,1026944424595398801),(1776,202317119365137),(1781,15235293352),(1784,136352395231352),(1788,981883686357368922),(1791,65894353213230434428870807),(1792,1445718706264399898),(1796,1693419988130259000),(1798,1116994968679555130),(1800,8634062632474423517318),(1802,1121521666642018461),(1803,6641602578040792817697),(1806,1360122824748253222),(1807,136902151053457),(1808,503637843795665278203456558679590902759458),(1819,8486470663287348846742),(1821,1053965472469172313),(1822,963872581348958266),(1823,15705358383),(1824,963856088674541596),(1825,1040432681274458250),(1826,12282110087),(1827,118209782104209),(1832,981886983818363026),(1835,648584872768233488),(1838,105562780344367),(1839,15906685155),(1842,106112536551457),(1846,1117016417008943248),(1848,1117010367815032890),(1849,963870386151342219),(1850,44131105699797613446176793),(1852,5387097863744825860129),(1854,13577857559734986276929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543183 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc3ce81451015 0x1e72098c80f0e06 0x514401813785fe 0xbe45c041f982a2) (w 0x1d7c17e8ceb006e 0x1e740a181411006 0xca40fc880b098a 0x203c3bf8131064e)) (q (w 0x7e635788108263 0x12841c884f90629 0x348419d853d062e 0x15c42fb82f91022) (w 0x12b4257806105de 0x11c53084210832 0x2aec4938817077e 0x202c46f84f307ce))) (q (q (w 0x1e740a181451006 0xc9e3bf8131101e 0x106425785f703f1 0x112400d881707ea) (w 0x1f1437f89271492 0x200c0a8880b16b2 0x1dfc098880f05fe 0x2fc44014131864e)) (q (w 0x7e6098875f05fe 0x7e43ce81410efd 0x1a1a098c1310ebe 0x8f418841f986ea) (w 0xcf61ef830a864f 0xfd418788b911f1 0x12bc17f851d1006 0x1bfc5f9813119d6)))) (q (q (q (w 0x203c6ee801b097e 0xefc0ea437d8f32 0x1d7c2c187e709e6 0x756408881706fa) (w 0x1fbc0378ce50779 0x33c36286d5027a 0xcec01081e1018e 0x2ffc6b1835100c2)) (q (w 0x1dfc40787bb101a 0x20440ea88090892 0xf3c30940cf8b02 0x202406781e10d8a) (w 0x203c19b837d0ebe 0x18436a85b4819f 0x31c5f780df03c2 0x1dc3f3813d0276))) (q (q (w 0x1d7c22480cf00de 0x2b2c40840cf86fa 0x33e06787c483ab 0xb920eac2c303a9) (w 0x4f4063836b16c6 0x1b540ea806f00e2 0x1eec40681e10d8a 0x9ec0308bef0022)) (q (w 0x11d445383890746 0x1d7c224847114d2 0x33c70a83bf06fa 0x1f14407812f1012) (w 0x208449a85a08023 0x33e30e82d680e3 0x17ba0eac0770bd5 0x2c4c3da433781ee))))) (q (q (q (q (w 0x5440df437d9082 0x20b459a88908713 0x149c46a848a8723 0x1e541b487b4874b) (w 0x380418743b78b42 0x1ec441e88290202 0xaac3c843db90d6 0x108e4b8845e8843)) (q (w 0x218a050c0a11065 0x40443744759506 0x5443c844938f6a 0x114c35744a190ea) (w 0x244123881e894b 0x3c404844cf8866 0xe740a88d588a3b 0x8240818bbc8b6b))) (q (q (w 0x1b54372830303a6 0xf940f088710fa2 0x115422b844f10c6 0x127425d81b105f6) (w 0x1ac2da4103898a 0xbfc25d82fb0206 0x16046c94103898a 0xf9428184c710ea)) (q (w 0x40c07481e910c6 0x12ec0d882fb0dba 0xbd426282ff093a 0x376c547892e8207) (w 0x20d414981d3996e 0xa4e08184c5037e 0x30a217dc24516ed 0x32dc40a45b581b2)))) (q (q (q (w 0x544155824705f6 0xbec5ab813085f7 0xa4c0a982f50dba 0x131408182ff037e) (w 0x54e0a886528207 0x6fc0a98d411069 0x131c359883a82a7 0x6c424e83e50a06)) (q (w 0x1d8c4a8844914c2 0x1e0c575890f0282 0x130426c88390f42 0x2b0a149c10302a6) (w 0x14342e382090ef2 0x1b9406980d501a2 0x784048861b086e 0x178454e835107ca))) (q (q (w 0x1a3c1be84f50892 0x6c41bd8153180e 0x3dc33642fb84fe 0x1f45aa81a88b77) (w 0x7d66a481f48353 0x50c3bd85bb17b1 0x39140fa807d0352 0x33ac0d882fb0262)) (q (w 0x54c1bd83e706da 0x1a5c1f38a61024e 0xa4c093837b126e 0x54c25e84b30982) (w 0x2420d4c103093a 0x29840d8866d0bca 0x130424e83e70892 0x1b7c07889a283eb)))))) (q (q (q (q (q (w 0x17ba078c10101a2 0x1eb41778c830202 0x4c4081817702e2 0x7d40d482fd00ba) (w 0xacc06884ce83eb 0x298443781b105de 0x1e241f388df0892 0x17409881f510ce)) (q (w 0x7d626084b30352 0x1da43d381410f11 0xbbc07887608527 0x50402e81310362) (w 0xbee14b8d2481e3 0x12740a0876d01e2 0x12cc14984c10352 0x130417d40f18206))) (q (q (w 0xbee07881030f5a 0x91c068851d0865 0xbec0d882ef0f3e 0x6a402e813101e2) (w 0x40c25981f50526 0xbbc43c878081e3 0x3c410b87770362 0x40c24e81f50526)) (q (w 0x10ca078c4b30352 0x39040f441f58542 0x26643554293828a 0x27b450b8293151e) (w 0x51408180f1093a 0x1d1407481e88527 0x3dc03780830b5e 0x3643cf8139027a)))) (q (q (q (w 0x5143d187ab1286 0x24c0dc831681d3 0xbe470b82370127 0x1aac03e813b0096) (w 0x1740988a8f01d2 0x2c02074c14505fa 0x385c6c482fb846e 0x2efc36b82f90d0a)) (q (w 0xbbc72080d10f3e 0x25ac3d380e90362 0x12740a287ad0526 0x3c417e805d0262) (w 0xc5a074c1a90206 0x369a0fac23703ea 0x91c0fa829385f2 0x6c417780d11042))) (q (q (w 0x6a417e805d0262 0x24c20fac0f101d2 0x12f65478a171332 0x135c267c5811485) (w 0x24c409c80f70176 0x12f44318a8f0b6a 0x16bc0ff874489af 0x211c438805d0262)) (q (w 0x147665e831683ff 0x327406381ff0466 0x4ec09e80f700aa 0x7d454784d700fa) (w 0x3c402e849d01d2 0xada074c1a90206 0x33a401b8797077e 0x12e417c8e17046e))))) (q (q (q (q (w 0x1e0443c8789096e 0x1ddc0d381b105de 0x127417e80e90f16 0x3a60d4810301e2) (w 0x3a40facdab1b51 0x14e2078c10301e2 0x52c3d74103869a 0x20ea0a5c8751076)) (q (w 0x564300852109fa 0x7cc4b186c50a76 0x1fac72e80c103c2 0x1bc2448763079e) (w 0x323c01280270046 0x35940f941ff8102 0x46c4e889dd06ee 0xf3c01280270006))) (q (q (w 0x17ac41d86450ec6 0x20472e806f1006 0x20ca25ccc8f0fd6 0x191441e84b90b1e) (w 0x2043b183cf00de 0x12e406581f28973 0x1bc40185eb1076 0x1fac72e8025004e)) (q (w 0x2043b183cf191e 0x15c42e040cb83fe 0x20ec38e807f07fe 0x19bc41882c30422) (w 0x1fe1e78c910052 0xffc1dc85590d65 0x258c38e86c50406 0x3974060821103c2)))) (q (q (q (w 0x1f43b183cf0fd6 0x1bc64780cb125e 0x7fc2f5883a83ff 0x1d8c72e807f1006) (w 0x24bc03e805300a2 0x1bc64787eb0196 0x197c05a85bc80ff 0x46c065c52b059a)) (q (w 0x202a0ffc753101e 0xd2428286110902 0x4c42238335068e 0xdc40ff82cb101e) (w 0x37c2ce84490cce 0xb3408a87bc859b 0xb2c333849700ae 0xb362e2832680af))) (q (q (w 0x202c24e81310311 0xc9e4078057149e 0x4ac05981190f79 0x1cfc29985050ad2) (w 0x15c193859d09ba 0x4c42d2405783fe 0x6e00d880b0892 0x4ae1f184170a85)) (q (w 0x2140438c511261 0x9f429d87e083ff 0x202a13eca7d042a 0x522193c1310b4a) (w 0x45c2a843478e5a 0x128c57a879c87c7 0x105e243866d195e 0x12064108e3d109d))))))) (q (q (q (q (q (q (w 0xaac1f2823b1069 0xab4187423b95f2 0x135e30481e08973 0x1f0226ec7f31b91) (w 0x1e3a295c1150232 0x14e6645853382a2 0xcc15082bb1469 0x16a44a9878f0352)) (q (w 0x5c464585190a26 0x13ba2c7c17502ee 0x167619885190a26 0x5dc4a984c50609) (w 0x31322c7c58f02ea 0x5c40bb82a11382 0x3c401945a982ea 0x17946c445af92a6))) (q (q (w 0x16a42d745c78bde 0x5d42ce858f1916 0x6822cec17102ee 0x20c6ec8a8f05ee) (w 0x137410a822109ca 0x5dc0b88c8b0b52 0x6862ce858f02ea 0x1db43c7814d0f99)) (q (w 0x5d464585a90342 0x6862c7817702e2 0x5c464585a90065 0xdec2c7817502ee) (w 0x5c40ba8c8b0342 0x28020d0c41f02ee 0x8f41308433018e 0x5dc36188eb07de)))) (q (q (q (w 0x12ec18242f7901e 0x1b0c6e988ea860b 0x114c2cb437b82ee 0xc144a9441f855a) (w 0x1cea182c17502ee 0x5c440344bb81c6 0x163e0d0817502ee 0x16822cec49d17a5)) (q (w 0x127443383cb0b1e 0x6844398953060a 0x5dc0b88538860b 0x14e60d0887302ea) (w 0x14e425382250609 0x5d40bb81711916 0x14e624e8952860b 0x5dc2248dc30415))) (q (q (w 0xc140d0817502e2 0x14e40d088730fb2 0x5dc0b88c8b0a66 0x6860d0887302ea) (w 0x1bbc24e80f117a5 0xbbc1bd89530422 0x1f2a182c1a100ba 0xb3c1458cc101a2)) (q (w 0x5d40b881770542 0x1741828873101e 0x17aa299c78f0342 0x14f44da81f3075e) (w 0x292c0c28a35147a 0x174272880f0292 0x30434285330342 0x174272880f030a))))) (q (q (q (q (w 0x91c2e143af8342 0x203c412837b0a67 0x139417781a100ba 0xebc43f85811106) (w 0xb3c369437b8342 0x14e62c2837a875f 0x13d4224821101d5 0xcac3b683dd079e)) (q (w 0x330444581a1065e 0x14f41d7830510e6 0x222c0d0837b00ba 0x36cc18288731982) (w 0x5dc0b881750a72 0x112442c82e481d7 0xdec6a68a9509ea 0xefc19d81490da2))) (q (q (w 0x1f2c29c8db318e6 0x247c0b8817702ea 0x3ac18288730916 0xa8417b84ee85cb) (w 0xcc428c85130da6 0x3ac0d0837b00ba 0x13cc20d88ea85ef 0xcac17b83dd0276)) (q (w 0x3ac1828873065e 0x8217bc2e500de 0x4f427a80c70892 0x21cc197832b07ba) (w 0x36cc07587cb060a 0x5dc0b881750a72 0x219a172c2e500de 0x17bc21e88250236)))) (q (q (q (w 0x37646a880f7018e 0x52436887cb101e 0x14e46d9805d01d6 0xbdc0bb817102ea) (w 0x3ae0d0837b05ca 0x5c641a87951081 0x13ec0a4824719e1 0x5d635a86930f82)) (q (w 0x21020bbc3c51439 0x23b201dc7830076 0xf0404b41a181d6 0xbde07584be85cb) (w 0x175c06082591845 0xc16075833284b3 0x2442195c0eb126d 0x3ac4b5432f81d6))) (q (q (w 0xcce0758a608663 0x2a321bdc0eb14d1 0x3ac00643af81d6 0x1e0758006801b) (w 0x11b220dc0eb15ad 0x3ac571446d81d6 0x138607584e0897f 0x2f92277c0eb0a0d)) (q (w 0x3ac351450781d6 0x14660758cea8a27 0x94229cc0eb1991 0x3ac2cf425181d6) (w 0x167e0758d7a8b1f 0x38522d4c0eb0b79 0x3ac36d45af81d6 0x179607586108b7b)))))) (q (q (q (q (q (w 0x36ba2f9c0eb0c81 0x3ac53945f781d6 0x18460758d628c13 0x19c230ec0eb17fd) (w 0x3ac1f3464181d6 0x1916075892687cf 0x29aa329c0eb14a5 0x3ac692465781d6)) (q (w 0xfe607583f88cbf 0x35a2338c0eb0e49 0x3ac35c468781d6 0x8e607582388d23) (w 0x1032351c0eb0d95 0x3ac37f440d81d6 0x1b0e07587128d73 0x1dca365c0eb1675))) (q (q (w 0x3ac39046db81d6 0x99e07582668dbf 0x237a082c0eb0209 0x3ac0c646ff81d6) (w 0x1ce0758072831b 0x732005c0eb0015 0x3ac05241cd81d6 0x4be075812e814b)) (q (w 0x293a065c0eb0195 0x34401740eb81d6 0x1c0e07b871a805f 0x1d544988ce71b3d) (w 0x1bc04280870106 0x1c4e43b81e10d8a 0x29f418b8cb90fa5 0x36243a081a48e43)))) (q (q (q (w 0x142409e80c70166 0x369c410805d1016 0x524117822b124a 0x8ae17787130e42) (w 0x8ae11587130275 0xbf418b822f0525 0x8ae11582a10e27 0x8f41b583df011d)) (q (w 0x3440f084330daa 0x7de0fb83ba8e43 0x1c96224849d04ed 0x5cc160859f1291) (w 0x13940e585608b3f 0x1cee40d831f0636 0x285239fc0d10f09 0xd1e1a3831d063e))) (q (q (w 0x210c18e831909ad 0xc7c18c89e88ea7 0x195415484dc8eab 0x21242f08a870e62) (w 0x90411083210f8e 0xc7c0a4872d0b62 0xab426e4321863a 0x15840e2832110a2)) (q (w 0x1e8c0a18b42838b 0x8140378c110f0a 0x1d54385869f12c6 0x8842c0884b030a) (w 0x211a190c7ed105e 0x176232ac3bf17be 0x12bc3228671093a 0x228403b88470eca))))) (q (q (q (q (w 0xc64245891f077a 0xc8442681c50636 0x20bc110831f0636 0xe9a0e2c2ef0fda) (w 0x247c37283bd1672 0xc64422848b03c2 0xed2190c31d0636 0x1c2436288a10caa)) (q (w 0x32c19f884b0eaa 0x9fc18d83190642 0x71439d884d0fda 0x7160e2881b068e) (w 0xc7418c873f09ad 0x265a0e2c1c51086 0x14941da858b0b06 0x122c525891f144e))) (q (q (w 0xc7c18d83190292 0x7142c2884b038a 0xc7625b84be838b 0xc6c18c85a30779) (w 0x31c07087528633 0x201418c806f027a 0x27cc2de41c5838a 0x17145dd43198b3e)) (q (w 0xc6e32584330122 0x24ba18fc5191629 0x1c6a190ce451bb6 0x12de23f83478142) (w 0x1a190cd3b0641 0x193c41844bf93e6 0x168e040813e8b17 0x195608d85d981be)))) (q (q (q (w 0x160403981b5000d 0x6d623287d880e7 0x185630a8a450b65 0xc3a384cabb0665) (w 0xfd43a3470b8286 0x13c2183c3070e77 0x167c25f45f38be6 0x8f42e282de897f)) (q (w 0xe9c1c186d88b3f 0x7145618469077a 0x56c5fa87d68707 0x298c42d446982aa) (w 0x1cfe22a80c28db3 0xc0a003c2f1000d 0x16e23a9c53f050a 0x694168475591c6))) (q (q (w 0x61401741a58b2a 0x1db65b6865e8ecb 0x18aa3b9c1c513c9 0x7143dc462b838a) (w 0xc960e283248ef3 0x25d2353c1c50d4d 0x714356477f838a 0x18860e286208d5b)) (q (w 0x138a246c1c50919 0x7144c544e3838a 0x1e3e0e289688f0b 0x2b9a314c1c50c51) (w 0x7141c747a3838a 0x9a60e28268871f 0x23a21d8c1c50761 0x7141e147ad838a)))))))) (q (q (q (q (q (q (q (w 0x1d760e2875c8787 0x86a3dcc1c51555 0x71438f421b838a 0x1d160e287448e3f) (w 0x10ca0cec1c50339 0x34820e2c437059a 0x1743a042cd80ba 0xb961728c94886f)) (q (w 0x1bca190c05d0641 0x1743a440eb81d6 0x181602e86048de7 0x125a01bc16d006d) (w 0x257c4da416d8596 0xddc18447498d5e 0x1dc10147c78a0a 0xa8401947cb843e))) (q (q (w 0x123426a87ac8f9b 0x1c32216c0d3085a 0x6ac2b985490d4e 0x2d020d5c40907fe) (w 0x1ba421981e10b4e 0xa221ffc2b301a2 0xa2615683c70b4e 0xf821e3c0d70259)) (q (w 0x171419e43e19a8e 0xb6219ec8c70fde 0x20f2204c2d70086 0x53c3c8454994da) (w 0x2bc2ae414f8ede 0x169e15083988abb 0x1ab2386c6950c31 0x5ec10247d39656)))) (q (q (q (w 0x2a3c4cc8b508fc3 0x139407b821a8fcf 0x1f42cc80c70276 0x1eac35584371ca2) (w 0xd7c520421b8f3e 0x2406c83fb19ba 0xbbc18b81b90436 0x1ba470b85c5046e)) (q (w 0x2a3c17e87e705f2 0x13646d58ca70f6a 0xbfc02e8131028a 0x31c19b81388437) (w 0xbbc2e3879e87f7 0x1ed415980c10d0a 0x4c40a2821b05fe 0x1b4c272421b80ba))) (q (q (w 0x9f417e8c7c8b8f 0xbfc0a2821b1c3e 0x9c4188421b9cca 0x69c6d5427184f2) (w 0x69e10d82ff09b2 0x20aa10dc2170f15 0x260c4984279996e 0x2a3c1698943193a)) (q (w 0x8dc11a829284fb 0x8d40498038846b 0x2a3c03e813b0096 0xbfc3d481410ed6) (w 0xd7a049c1a70436 0x2e605d812d0172 0x2e442b84cf10ed 0x4e404180bb09ca))))) (q (q (q (q (w 0x24c2da8931027a 0x12f413e882108ea 0x1ea40a0876b151e 0x86c02e813105fe) (w 0x17dc3844093834e 0x4b604980b987ce 0x8d6235861104f5 0x1aba149c4ed0c39)) (q (w 0x1714374435f8566 0xe843da84bd8836 0x112423784710666 0x3c40c644cf8eda) (w 0x1db426784f101e3 0x86c049805d0262 0x3c427a44cf834e 0xe8425e40f189e2))) (q (q (w 0x11c419987750eda 0x504078844908de 0x24c02e8131099e 0x24e0d3821b025a) (w 0x17b40e181c90f09 0x3c6060863705b2 0x1ba2049c2ff0125 0x13c2096c4491426)) (q (w 0x31c14541a78e12 0x30216cc1850e92 0x11be43b8821133e 0x12f622286b7088d) (w 0x186c420814d0ee9 0x85c238853b07ea 0x204012894f09fa 0x11342248093027a)))) (q (q (q (w 0x4e2267c0df0692 0x133c0cd84df1a6e 0xd6c03f44cf81be 0x24c09e8139021a) (w 0x1c8a26fc0df000a 0x1d8c419883d079e 0x16d672e806f1032 0x1d843b4875b0ee1)) (q (w 0x139472e85b5029a 0x253c0378087042e 0x37c0498a8f027a 0x160407b84df89be) (w 0x37c1a484470596 0x111e06f8139099e 0x1104278857d0271 0x12c431e444181be))) (q (q (w 0x93c27944b18666 0x12c472e82030382 0xccc03780c112c6 0x327a258c093129e) (w 0x1bc06f83f10c7e 0x280404384e5004a 0x3044b180df1cba 0x110404384e50962)) (q (w 0x24c040894f004e 0x1e82012c63d088e 0x9e09387630282 0x9606f80250279) (w 0x21e4a282ab1b91 0x17ac31d814d1075 0x1a540988087040a 0x21e06089630422)))))) (q (q (q (q (q (w 0xddc26f81c10add 0x1bc5c580f70406 0x21c09e85470272 0xe8422380c112c6) (w 0x240c1ee83970cce 0x6342728e5d042e 0x24c4a7802501be 0x253c642876d151e)) (q (w 0x9604980df151e 0x21843558143009d 0x24c5448119021e 0x4c2043c999004a) (w 0x3dc51f852b0bde 0x63604382cb004a 0x5a40b381431b29 0x94355814382d6))) (q (q (w 0x285c09341699332 0x285c3b1416982d2 0x1e8449782170282 0x2664012809302d2) (w 0x2a640e686ca8283 0xfcc0c68141096a 0xe244974087810e 0x266401280931262)) (q (w 0x285c4a74141810e 0x2561b6809482d3 0x21c04981690281 0x50625b883c810f) (w 0x9e40b4c09302a5 0x54405187ce82d7 0x9404981d3196e 0x376c0b58169010e)))) (q (q (q (w 0x28e049894f02d2 0xccc2788293012d 0x636013821682d7 0x6320b5c09302d6) (w 0x53440c418d8126 0x1a411a42938ec2 0x39d449740698216 0x32dc27b80bf00d2)) (q (w 0x197c01280930986 0x5340274069831a 0x94049892f001e 0x130c0b54235996e) (w 0x42c3128049061a 0x21c0c68069046a 0x2e405140498146 0x2ec1e040498092))) (q (q (w 0x85410984e480d3 0x180451683bc810f 0x5ae31686ac8147 0x38409882ab09b9) (w 0x397410b807f0272 0x24c08b89830276 0x12411284e51286 0x250c73c892e831b)) (q (w 0x84e01280930092 0x250c49782f706b5 0x84c01280930092 0x1260b48025831a) (w 0x253c13c815103a5 0x24c0128049037e 0xbfc0e984a7004b 0x1a14452828a8093))))) (q (q (q (q (w 0x3041558579018e 0x1240418365027a 0x1ef40af82ff03a6 0x2a3c65b82791bb6) (w 0x15ec241404996ae 0x16944af83ba8127 0x1b1401288350796 0x26940a4416983c2)) (q (w 0x281c3d8418d8f0e 0x74c17f879a83a7 0x21ac25185a103a7 0x8d611280ca8427) (w 0xdc414685231141 0xf7c24c80c70b62 0x9e61bf8119130e 0x1ec419a84ab09c5))) (q (q (w 0x330c06f810f088a 0x110a186c47f1102 0x1ad41adc3fd01b2 0x20a41238279061a) (w 0x1cac0f086c5044a 0x12740608685090e 0x8d41e581d30b42 0x204c2c28509111a)) (q (w 0x118c22e844900ba 0x8d63c984d91c76 0x8d413cc1d30b49 0xc3617f87b0846b) (w 0x8d4109c3cb0426 0x136471d85a4846b 0xbe40f6436583a6 0x2f4c24e849902da)))) (q (q (q (w 0x844377844d0d6a 0x47413c84490236 0xd9411a81d300ba 0x16920f6c2350b0e) (w 0x91c60f828d01da 0x141444680cb030a 0x1e4c02e881303a6 0x1a140f6882906ca)) (q (w 0x3b611a84e50182 0x14ec0f982191c41 0xa8415782a50c06 0x5b406382471b12) (w 0x113435a811909b6 0x2f4c224849d06b6 0x3b428d881d0796 0x1bbc362872b0d0a))) (q (q (w 0x8440f084870182 0x204c0e988810fb6 0x13942f0879300ba 0x7b44148365046a) (w 0x1bbc67d40ed8426 0x72416d416d8422 0x18ac177882901fa 0x121c1ab878f1256)) (q (w 0x1f6c321861b0fb2 0x8d427281d31102 0x3b444a84650566 0x204c06480cd061a) (w 0x10ca064c79300ba 0x1a9c39985cd04da 0x30c37880f4819b 0x186c066835706b2))))))) (q (q (q (q (q (q (w 0x225406484650566 0x174409879301da 0x12ac254888103a6 0x225423286e9061a) (w 0x174409879301da 0x3b444a84650fb2 0x2252061c1d30f26 0x74c3c980ed036a)) (q (w 0x3cc0948a28819b 0x1a0c33e86491256 0xbbc41440fd9b12 0x32406180cd01fa) (w 0x22541598465061a 0x174409879301da 0x6429f40c383a6 0x1142b04017802e))) (q (q (w 0x75c27240198086 0x11619d86d88087 0x9dc33f854b0661 0x336150845e8193) (w 0xf22076c2470635 0x614233828d047a 0x4a65df886e81fb 0x6d640485031021)) (q (w 0x7260f0843b0389 0xdaa0ebc0211075 0x22dc49286d10512 0x84e155872083db) (w 0x1b8211ac0d10041 0x6d40a480d10da2 0x1b440f68128836b 0x2cb2094c6d1073a)))) (q (q (q (w 0x114c3f8889506ea 0x55c0aa820683db 0x9e64b68326840f 0x135a144c2bf109d) (w 0xf2c34542a587d2 0xabe4378891112a 0xf2c3f7833b0001 0x1c02000c86f1122)) (q (w 0x222215fc4ff0c56 0xaec38542db8bbe 0x1bdc2cb8820861b 0x2e3c6594357905a) (w 0xd960b2878286b3 0xca1bbcd850b49 0x143c56c437f8d1e 0x38341ab43978a1a))) (q (q (w 0x5560aa8e1c86af 0x12cc3488b9b17bd 0x5ec1508748877b 0x290c1ea863f1446) (w 0x11843bc43c18976 0x1de21e4c71d08b6 0x16945e98add08b6 0x20421f4c3970796)) (q (w 0xfc610886950972 0x2a721a9c3530d59 0x131417b85191532 0xb6016829c85ef) (w 0x1aba071c0e30c2d 0x127436643f38892 0xff640e8bd30892 0x1932016c0e30059))))) (q (q (q (q (w 0x38e10885a50792 0xf261658ab70bc9 0x10ee448843d10dd 0xe565108395145d) (w 0x2942220ca6511b9 0x3e46fc4395872a 0x89c18944479b32 0x11b413b42278552)) (q (w 0x10e414e43138126 0x103433a82c7031e 0x11cc5e3429d84ee 0x116e27080c88873) (w 0x19d222ec2c70c5d 0x13840bf41c7838e 0x2df2230c2cb078a 0x118e5838a1d07be))) (q (q (w 0xf7c55087190c1d 0x11ce2d685b10b8a 0x126627889510c11 0x1e02253c22b09c9) (w 0x11dc30444a987fe 0x13f224cc4990dbe 0x5ec29d84ab866a 0x12c610285930c02)) (q (w 0xf72261ca090ec2 0x21da267c4f31532 0x30c43b41d383a6 0x87410c87848187) (w 0x56e0ad82be843b 0xafe0c289210cc5 0x9042ae83410ee5 0xa343fc85410492)))) (q (q (q (w 0x209c41181850b96 0x292c49288291002 0x159c18a42498292 0x209c21e881e862b) (w 0x20b2035c06b09bf 0xd7e413878106be 0xeca270c49d0b41 0xfec14644e3848e)) (q (w 0x18a446943fb848e 0x2f421b44f799f2 0x4ea27fc5950cea 0x258c4f5806f0e06) (w 0x1774641450f8182 0x112441682fd1476 0x209c42783cb01c6 0x321435845239046))) (q (q (w 0xe5c1c6455d96be 0x112c1e58bd30676 0x934349438d88a2 0x1b642d284491332) (w 0x16945e9849d15ca 0xfec2c184e5030a 0x30448d86850a46 0x27d2126c55503c2)) (q (w 0x10cc0638139190a 0x31a427287130542 0x91c060868507f6 0x93602e824d1042) (w 0x1a4c3e0818507f5 0x2b9423c84e08897 0x114c2d244e1942e 0xfec63480fa8a47)))))) (q (q (q (q (q (w 0x2084060868500ba 0x4e405d8a428acf 0x1a14449844b01b2 0x3834427444b8182) (w 0xfec1a28d888afb 0x304342805d0afa 0x24d451d81a0868b 0x6864278bd30892)) (q (w 0x17bc0c282ff0b6d 0x31c1a281a107f6 0x160c272844b1666 0x30434281e11236) (w 0xf2c1db41a1849a 0xfea1dbc2ff068b 0x1a1402e881f13a6 0xbfc20b444b8182))) (q (q (w 0x105e225805d01ee 0x4e406380ed09bd 0xedc22583e5082e 0x78436a858309ca) (w 0x159c12681a102f2 0x4641c086c681db 0x160407641a18012 0x1a4c218877a81db)) (q (w 0x13946ab855d1272 0x30431b857d09c6 0xe1a126c0ed0186 0x161c6ab83b7866e) (w 0x3b4673824d0512 0x1ac421889de849b 0x29da144c3d50d26 0x1694224828901b2)))) (q (q (q (w 0xcdc32e42899272 0x15f427184e50512 0xa2606180c10c6e 0xa240bc8523055d) (w 0x1392126c0ed049a 0xf7c543428989c6 0x1baa20bc5e102fe 0x105c2e2854306b2)) (q (w 0x1dfc19286c90e62 0x10541c9846306a2 0x213c1e58bd30892 0x246c36288231632) (w 0x1c440a4872d03c2 0x5fa1acc427090e 0x1a4c1ef84fb1422 0x24e44cc8d5702ea))) (q (q (w 0xc8c19a844682eb 0x5d43fa82f905fa 0x16941e584491476 0x138c27281490e5a) (w 0x30431b8359048e 0x5d607680c3049a 0xc8e6ab8ce7076d 0x13541bc80170549)) (q (w 0x14dc5e98451085a 0x213c1e5833b165a 0x246c3628823104e 0x524525846903c2) (w 0x1bc63981aa854b 0x3dc18b813b042a 0x10b46c485ef0542 0xe5c5e9841508a2))))) (q (q (q (q (w 0x246c36285a50796 0x1c74060868503c2 0x5e423482a50422 0x30c12685e102ea) (w 0x5d607681491496 0x31a40e580af19ed 0x8ac43a89bb09ca 0x1c44061805d1042)) (q (w 0x2be0768175090e 0x13920bac4e30e2d 0x2e5450b806f0986 0x266429587c10276) (w 0x2b7c4998bb88357 0x11340d5881f00e2 0x3044b181e10d8a 0x112424082110e3a))) (q (q (w 0x1c6061884f0796 0x30431b81750185 0x1c605780ed00e2 0x1c4410822b0511) (w 0x3b406180c10c6e 0xff41c6817880e3 0x16941f488b2815f 0x1c740f0891b0aaa)) (q (w 0x2bc1b440ed8422 0x1c7436285550baa 0x246c5e983cb0422 0xbfc3da40af83c2) (w 0x3b45888891015e 0x5943c540af80e2 0x6ae0bc833b01db 0x31a416c82fb030d)))) (q (q (q (w 0xbe417e84e51b4e 0x6ac43a805d0b06 0x292c057887b10ea 0x52436a89630d0a) (w 0x199a057c1e10182 0xb2c4cc85690e4e 0x1d920c3c05d0196 0x33a20d5c6d70d0a)) (q (w 0x93627f8deb0c8e 0x56c06a80fd09ad 0xcec23381eb04d6 0x3043428555030a) (w 0x2ba07ec1491496 0x2be2c08071049a 0x14143a6859d14b5 0x1692144c0cb0596))) (q (q (w 0x78448d828911c2 0xbf41cf42d980ba 0xbe4673843705b2 0x329a16cc071015e) (w 0xbfc65486811252 0x78448d80c30b4a 0x14b417e8d8685f7 0x93627f83c5049a)) (q (w 0x2bc12682d905f5 0x1dc237407180e2 0xb66272889b0ed6 0x240401ac03519bd) (w 0xda66738a171262 0xda417f84750e35 0xb6417e8da7046e 0x1c4410822b09ca))))))))) (q (q (q (q (q (q (q (q (w 0x1c605780c305f2 0x2be2d287250b41 0x39c40b853900e5 0x204421487bd01c6) (w 0x155440685811332 0x338a039c2fd00ba 0x1c740398179071a 0x84427086c51236)) (q (w 0xf2c2aa832703c2 0x11fc02e80711016 0x20242ea813680e7 0x1c440583cb00e6) (w 0x38c40b407380ba 0x2044405880d015e 0xf2c039858100ba 0x155402e80711016))) (q (q (w 0x39e5f6832680e7 0x28ec5c041379016 0xbf400d813705f2 0xbea09bc07100ba) (w 0x205c3ca817900ae 0x17440583cb049a 0x1c60388073026e 0x19d2039c3df02fd)) (q (w 0x158209bc5951ba6 0x1cb42d883df1b06 0x3ac278422b8292 0x13b432940eb8966) (w 0x1abc22484f509e2 0x3ac26c821b0566 0x20b424985ee85b3 0x240c27742fb81d6)))) (q (q (q (w 0x2e43b680c71a1e 0xacc16c88271b12 0x86c060868505f6 0x92a16cc2ff09b2) (w 0x13c4348860f0aca 0x33fc4d8424b8966 0xf9402e818507f6 0x1a140f086d50896)) (q (w 0x11641ff42fb8182 0xbec3c8889106d3 0x5e42c184e50496 0x1324078424b85b2) (w 0x1b1444484930eea 0x3c60f086e906be 0x68c07886e91121 0x15ec2e2856f1ace))) (q (q (w 0xccc1df83af1442 0x272c22480bf08d6 0xbfc17e82f909ca 0x160c27884f3034e) (w 0x2fe1258187012e 0x2a7c20c83150929 0xe541308305182e 0x2a6419782fd022a)) (q (w 0x17425982f909e2 0x56c03d874481e3 0x124c0f5826b01a2 0x14344da882d0f2e) (w 0x13940c2852908ce 0x1a14525833b0b06 0x5e42aa80c10292 0x6f43ae8732822b))))) (q (q (q (q (w 0x4c2098ce50b9a 0x3d407989b1005e 0x1b5437286850a8a 0x30411f861b0c92) (w 0x10d415986e903c2 0x21a42db841d01a2 0x1f5c43e87911122 0xbfc08a88270f5e)) (q (w 0x17405f817901e2 0xcaa009c0710496 0xbe3b683bd09da 0x223205fc5f30ed9) (w 0xbc05f40f3978a 0x21e426387b0805f 0x39c427887c5093a 0x2c341f289b10892))) (q (q (w 0x1b541de802f02f2 0x1740a48a4b03c2 0x12cc0658c12805f 0x2fe257805d0a0a) (w 0x8bc03781c10a39 0x22546f88adf0bda 0xe84096886f0926 0x112419983bf06be)) (q (w 0x13c4279821b1272 0x1b1426c80970b0e 0x2fc17f805d03c2 0x2e4c46d40f5805e) (w 0x4b606089630a1e 0x1e4a0c3ce7106bd 0x13aa0d1c89502ca 0x1ddc3c4875700ea)))) (q (q (q (w 0x1d43ba41a78f1a 0x594181888910de 0xcec0d181a701a2 0x21a42db80f280eb) (w 0x112411a8d9481e7 0x1d44a883d9006e 0xd4454c849d01e6 0xbf42348187060a)) (q (w 0x3d40bc807593c2 0x12bc17c82ff017e 0x1b543728a4b005e 0x4c0f081490d8a) (w 0x1b6c133401380e2 0x133c280809281e7 0x24e24c84b301d6 0x2e4278829704cd))) (q (q (w 0x272a075cd8f08e2 0x3d6267824f0b06 0x13940d685bb0895 0x24c07a849d0b06) (w 0x1bfc28980eb02f2 0x24e075809301e6 0x2bd2079c24708e5 0x1ddc3c087890202)) (q (w 0x1742788449036a 0x1e0406884de81eb 0x15fc1b385068347 0xbfc07a84c10656) (w 0x13442e282fd090e 0x1b540bc81a3048e 0x144c075824d077a 0x4c049c09303c2)))))) (q (q (q (q (q (w 0x14f4294401380e2 0x68e413882d01eb 0x3d60a48a4b01e9 0x3d607a80a70ee9) (w 0x119c01080d502b5 0x8cc27241a783d6 0x1d8450481d4837b 0x86e0c283fb03ab)) (q (w 0x13c2119c5710cb5 0x8fe2388d8f052e 0x99e09d8b691731 0x20b20e2c9f90389) (w 0xa5e0bc8e710952 0x13920c7c18f09c9 0x7f40444197832e 0x78e0fe81e28113))) (q (q (w 0x13920edc1db09c9 0x8bc27241998332 0x21604284e4845f 0x1392041c08309c9) (w 0x834272420f841e 0xace28484e4841b 0x22aa16cc1fd1231 0x154427242fb83fa)) (q (w 0xc560fe89dc8607 0x1392199ccb909c9 0x326c272435f991e 0xe562cc84e486f3) (w 0x13921cbcc8909c9 0x353c272439f997e 0xede69e84e4875f 0x16fa1fecd5109c9)))) (q (q (q (w 0x7f42fc441383fa 0x10660fe8b5a882f 0x1392218c1fd1471 0x7f44eb44358cba) (w 0x111e4c484e4886f 0x19aa14ac29509c9 0x3764272444b83fa 0x11a60fe8546889b)) (q (w 0x1392235c1fd0e9d 0x7f41c241dd83ba 0x11be0fe8a2a870b 0x139208ec1fd0239) (w 0x27c427241918322 0x12060fe89e688eb 0x1bf224cc1fd0d9d 0x351427244a983fa))) (q (q (w 0x2a60fe80a88983 0x6b2083c10709c9 0x7f40ac41ad83fa 0x130e45a84e482b3) (w 0x1392118c23109c9 0x1ecc272400b8016 0x89611284e48993 0x13921f1c3e309c9)) (q (w 0x321427241ff83fe 0xb601684e489a3 0x13920fec1fd0871 0xa74272443988ba) (w 0xf061e084e4853b 0x13920e3c1c709c9 0x12ec27243238646 0x12ee6ab84e488bb))))) (q (q (q (q (w 0x6c226fcb9f09c9 0x53c43a41b1804a 0x7d617f81f489c3 0xfec13588e1034d) (w 0x5243428a4b0346 0x1c40d880250182 0x68e07d8555030a 0x1e440a282ff0f5d)) (q (w 0x68e03881a310ea 0x35403d82bf0e89 0x7ac233850b02b6 0x61413581491496) (w 0x1e4203dc0c10d0a 0x21d461287af028a 0x1bc3118daa828b 0x1a1410d415b98e6))) (q (q (w 0x1cf43c041a78182 0x1ea0f5c8210676 0x30434281eb07f6 0x1c40d881490da2) (w 0x3ec0a28555030a 0x1ea0a2c0710346 0x1b442aa81eb034e 0x1c40d880fb0292)) (q (w 0x1c40a284e1028a 0x5161f2831a80f7 0xb3a0d1c1eb104d 0x20c2e38a7d0666) (w 0x56a0d3c05d037a 0x53c0d881e10d8a 0x1ec25381a708f2 0xc8c126414f80e2)))) (q (q (q (w 0x53c0a486d10346 0x1ec03881b1004a 0x129c0d38e64829f 0x1aa0adc07b00e2) (w 0x4f407b80c70bde 0xf2c269806f0276 0x129c012815b049a 0x6c40a781e10d8a)) (q (w 0xa5a0a7c07b00e2 0x56e060863709c6 0x1ee03d8e3f029d 0x1c5c03d414f8b02) (w 0x240402987c080f7 0x2342029cc5b0c46 0x244063813901ee 0x56a0d1c1b1103e))) (q (q (w 0x1ec0a780c3004a 0x14c651415b80e2 0xa0442f40539042 0x82c6b385c305be) (w 0x59a0dec0251aaa 0xbf40de8237006a 0x143c0fa82ff142e 0x30c673826100a6)) (q (w 0xbe402e807100f6 0x24d201ac15b029e 0x20b41e582b705fe 0x7120b3c1b11042) (w 0x1c6c2e18493050a 0x8dc47083170542 0x52436882fd0c82 0x36ac05441bd8a1e))))))) (q (q (q (q (q (q (w 0x59c0e582ff037a 0x6c401282f9006a 0x1c403d814f0186 0x943f2403582b6) (w 0x138c67380528153 0x30431b80c3049a 0x1c403d814f006a 0x138c3fe81a280a7)) (q (w 0x18dc0618025049a 0xd424389a10182 0x14c038807b029e 0xd40988070806b) (w 0x940c3403580ba 0x3443a240538026 0x21f42db879100de 0x6c4029811504ce))) (q (q (w 0x9412580f105fe 0x160407d80350026 0x1604049803480a7 0xbfc03a405380a6) (w 0xbc17c84af017e 0x78437286d50d8a 0xd402981491496 0x4e00981b1004a)) (q (w 0xfe454c80a51cd9 0xd41de84b317be 0x1c638b8012805f 0x2dfc3b080b9052d) (w 0xd40f086c500e2 0x1d640f80531052 0x14644f080370c81 0x1d8401bc0b905fa)))) (q (q (q (w 0xbe42578b7f05fe 0xbc40f80750e2e 0x4c0f086c51052 0x1c7a017c03500a6) (w 0x4b422480f705b6 0x1c5c1fc84f1065e 0x84439c83bd0966 0xbc01a80530026)) (q (w 0xcd429d810280eb 0x1dc405182230b26 0x1e4c1ff806080f7 0x1ec1f380b90892) (w 0xb24271889510d6 0x1c741fd817b00e2 0x1a140f086c50422 0x4c02e80c10c6e))) (q (q (w 0x1d4017803500a6 0x1ec4080871e80e3 0x124a03dc88110d6 0x183c38f85c50dd2) (w 0x133c22483a105b6 0x25c10b876d09e2 0x1ea051c2110e72 0x4b405181ad0e06)) (q (w 0xbe425782ff006e 0xbc03a80710e2e 0x4e009803500a6 0x1d8440f8b7f0e2d) (w 0x78436283bd1052 0x4c37f8093049a 0x512017c03500a6 0x5d4435879301a2))))) (q (q (q (q (w 0x18431b802f048e 0x9341de823f0182 0x17402986ff0126 0xb32009c013006a) (w 0x2e4559831705f2 0x8442f887390ebe 0x205c408853d01f6 0xbe01a801300ba)) (q (w 0x12741de8c811011 0x443ce804709e2 0xcca01bc05d1026 0x8bc309831700de) (w 0x2fc5c083cf1012 0x1b140d382fd0ebe 0x784372803705f2 0xd4009805d1002))) (q (q (w 0xbe0178e3f005e 0x1d7c03080770585 0xd437f80fb01d6 0x4c02e802f1022) (w 0x184345880880a7 0x144c07583bd077e 0xbc4088035049a 0x4c02e80531026)) (q (w 0xda029c581005f 0x15c60940378fbe 0x1c6257805d0966 0x202440981010e35) (w 0x443ce871700e2 0x20040298037005e 0xde01a801300ba 0x17417c82fd1701)))) (q (q (q (w 0x174008804717ce 0x4c0178037049a 0x6c40714013806a 0x1043dc402f894a) (w 0x7bc59680b10a6e 0x1b5456c81b1054e 0x7cc017871d0d8a 0x8440f0853d01c6)) (q (w 0x20dc41d88350796 0xba01ac0130f86 0x208c41088270796 0x3ea017c035055a) (w 0x6c201bc27f060e 0x10cc13f8037036e 0xd40178247055a 0x1232017c5550026))) (q (q (w 0x10ec1b987ad01a6 0xdc462d886f0002 0x6c41be8b2d0676 0x1bbc36286d5006e) (w 0x224410883cb03c2 0x210443d87e31112 0x1aba000c013005e 0x20b441388211c1a)) (q (w 0xbe009827f0dee 0x258c0e182190401 0x61429e80c1031a 0xde1568032806b) (w 0x21d2020c1510589 0x14e3e88871006a 0x38a038c62302a5 0x20dc41d88350796)))))) (q (q (q (q (q (w 0x9fc18385550026 0xd441d407581f6 0x4c40c87c3106e 0x3ec03a81b10082) (w 0x208201ac5550002 0x1d40d8803500a6 0x607d80010aaa 0x4c420827f060d)) (q (w 0x4420887b0082 0xa1a000c01301f6 0x1ce47048c1f0b3e 0x13e406086850422) (w 0x292c29e81850a4e 0x20ec1fa80358292 0x324c1b2404184fe 0x1d6473806080a7))) (q (q (w 0x10600980411031 0x74203dc3f307cd 0x1a540208093855a 0xf9a020c0fb0422) (w 0x39c411a40a38892 0x2960d880250f02 0x15c454f82f701e9 0x1f143cc83bf0e86)) (q (w 0x88433281b106fa 0x2104000827f01f6 0x1c7434a88910026 0x344a000c0410422) (w 0x10630185ff176e 0x2fe1898461012d 0x10b4150804100c1 0x2f4c143828d0892)))) (q (q (q (w 0xf2c12381850b4a 0x1f0c41b883b106a 0x1bbc13f80131032 0x1b1406086850422) (w 0x30e0a4872d03c2 0x38e288850b0b59 0x1882061c6990185 0x3f441d40eb81aa)) (q (w 0x1a64078c0131032 0x9fc06180bf00c2 0x3882061c00101f6 0xa3207ac2d70386) (w 0x91c0c285370d7a 0x4c40c883b106a 0x78436280c10d0a 0x24fc1198b2c81fb))) (q (q (w 0x3ac31341039042 0x9ac0e180e3051a 0xaa41518103048e 0xfc0ab81c103a2) (w 0x10a40c285eb11de 0xa8c07a40eb8442 0x21f412381d10552 0x155407588270fae)) (q (w 0x3f40d880010bc2 0x258c108871d0d2a 0x1b1406086370d0a 0x3ec0a4872d03c2) (w 0x119a075c0c30362 0x12840d881491496 0x42427c81b101e2 0x30c075800104fe))))) (q (q (q (q (w 0x1a6440c40c381f6 0x11c402040eb8026 0x307c14682a100ea 0x1a1413f883b030a) (w 0x91c0a4872d0182 0x4c075869900eb 0x3c600080fb0186 0x75428c82a10755)) (q (w 0x209c40c851303a2 0x84434a80c30026 0x188207ac00101f6 0x17ac135828d002a) (w 0x70c7108627030a 0xa8c20482d702ae 0x6c411081d10552 0x1d400ac24701c6))) (q (q (w 0x155400980f101ea 0x84434a80c30bc2 0x1cb406086370d0a 0x1d600080fb0292) (w 0x5dc33f83670a25 0x1d41e28a2106f6 0x1252000c0010186 0x4c36e407587be)) (q (w 0x21041bb88348187 0x62c0800081e3 0x3d642085231069 0x49c1fe8dff0899) (w 0x361421240fd804a 0x40e00988350092 0x4c3d0816d1065 0x3540c1828c822b)))) (q (q (q (w 0x20641168746825b 0x5ec25541458026 0x56e1498780829f 0x1820b3c3290639) (w 0x20a413f82a506b2 0xbe01788210002 0x29942d0849d08e5 0x52439688350796)) (q (w 0x22541f4888c82db 0x84438e86ef10ee 0x52439680f282eb 0x5de1f8889081e7) (w 0x3cc24e81890845 0x9fc0ba817709f6 0x91c0b682110d2a 0x61e0098001005e))) (q (q (w 0x18402082a1061d 0x223440e8449071a 0x1c74377869510ee 0x1cb40f086c50422) (w 0x36220c6c47f0292 0x1842e7842b04de 0x1124353817f0e66 0x16843ec838b06aa)) (q (w 0xf7c20885c5093a 0x9fc2d885ad01e6 0x121c38880c10d0a 0x524396824701c6) (w 0x108401940f38bc2 0x3ce07984fb0347 0x117c2cd82a30ca1 0x63407987d11376)))))))) (q (q (q (q (q (q (w 0x4c0b681870bc2 0x38c108869504fe 0x40a4872d048e 0x112403940f3805e) (w 0x1a6c40e85b10b8a 0x20d40788a650b12 0x52439682110dde 0xec419c80f880e7)) (q (w 0xcc2f382ab10de 0x844377881d0796 0x16b42d8841101c6 0xe4c12381490e5a) (w 0x5dc27d84870e22 0x107c157416d84fe 0xca0b6c18902da 0x9fc0ba816d12e2))) (q (q (w 0x5d63f4879282db 0x173c22886a70e65 0xcc0bf82a300c2 0x20745e984490726) (w 0x16b41ef84110b8a 0x1bbc13f84fb0b62 0x38c24387110422 0x17840a4872d048e)) (q (w 0x3e424f835282ef 0xf2c5e98b2b04a6 0x169438688690546 0x1bbc0bb87d70066) (w 0x1cb412380e30422 0xca0bac1750292 0x1cc0b681751432 0x413f801301e6)))) (q (q (q (w 0x1c2017c02f048e 0x4ea038cce703fe 0x11e42694073866e 0x1b14039806f0106) (w 0x30c038802503c2 0xbe0008013005e 0x1c601780010779 0xfc1dc85910b35)) (q (w 0x16b420883eb033a 0x1cb40f086c50b62 0x15cc2ba8bdd0292 0x121c38883750ab6) (w 0xee420783c281e7 0x6401f8bc5074e 0x3cc1208bcd0c5a 0x2f741ba855b0aea))) (q (q (w 0x1c440f086e50d8a 0x209c41187bf090e 0x1c440f88291632 0x41088695044e) (w 0x5fa00cc0131032 0xce40b5403f88e2 0x210458781810b92 0x15cc1ef8411007e)) (q (w 0x1a6c2d885c50aea 0x20f45328589160a 0x292c13f87c31076 0x524396824701c6) (w 0x4c4f7803281c7 0xa841ed40f38002 0x4c23880410f8a 0x3443c940418002))))) (q (q (q (q (w 0x3cc0208061087a 0x1b5413f888d10d6 0x524396824703c2 0x106009800101c6) (w 0x1a5425c80cf0bdd 0x406086370422 0x2be401940cf848e 0x171401f806107da)) (q (w 0x13ec2d885ad07be 0x91c0a4872d04fe 0x38c02080cf0346 0x401780710032) (w 0xa143fc40198026 0x207c035833b07da 0xfe00088271052 0x134c54583cf10c9))) (q (q (w 0x1cc03780830083 0x1b141de803f048e 0x40a4872d03c2 0x640d88025005e) (w 0x33da017c0eb0033 0x299441f8b350b1a 0xfe13f883b107a 0x1a545a180010f25)) (q (w 0x64017803f0422 0x52452584870e22 0x4c00080c112c6 0x6401782470b86) (w 0x4c01f8818805f 0x52452580c112c6 0x6400084870e22 0x16c41368542807f)))) (q (q (q (w 0x34c70e842f0ee6 0x6144f4854101aa 0x2c642e588290492 0x258c13f8823104e) (w 0x5243968a4b0182 0x1ae01f80190002 0x84434a80930029 0x1cb406086370d0a)) (q (w 0x1ac01f80190292 0x1ac299802f0362 0x5600c802f0362 0x34c3d140198e2e) (w 0x2b7c1b58b1f007a 0x13cc27883bf0892 0x22b4104849d024a 0xef440f837507ca))) (q (q (w 0x6c43df88290186 0x78437286d50d8a 0xfe041894e805f 0x62035c15702a9) (w 0x170c41e4071828a 0x91c00080190026 0x1c600c869900e2 0x4c40c85331079)) (q (w 0x1c2039c0010032 0x74a017c001005e 0x30e00082470b86 0x1cb443584f70bdd) (w 0xef42e181b10292 0x1a14123812d0186 0xbc0d880010182 0x5428d807300d6)))))) (q (q (q (q (q (w 0x1c400c80c112c6 0x662d78132802b 0x208400983571031 0x16541398136805f) (w 0x1c600a827f00d7 0x9fc01780738566 0x209c03d8760805f 0x1bdc18087170452)) (q (w 0x9fc0098819105a 0x184109878080f7 0x1414082844908e2 0x5413f807b00e2) (w 0xbc00988190002 0x246c2ce8482805f 0x256c319869d0ae2 0xbe0a2802e80f7))) (q (q (w 0x141441380710149 0x29601780010e2e 0x30e00986dd005d 0x1dc1e785590771) (w 0x1372067c7cb0bea 0x206405282210dee 0x1d82071c27f0026 0x38c00c8519019e)) (q (w 0x78438e89630d8a 0x5425782110182 0x4c40c80011052 0x6606180a5005e) (w 0x20d44208d85071d 0xbe00988371076 0x15e2052c0371129 0xce43ba83b10452)))) (q (q (q (w 0x127c3da80f90092 0x62413483cb04a6 0x1f8c43d8b1110de 0x32c01b88891122) (w 0x29410886ef00c2 0x6413f8505005e 0x135a052c001002a 0x1274216837100ea)) (q (w 0x6241e5833b165a 0x1f8c43d8b1103da 0x29401b88891122 0x7843628015005e) (w 0x31c058402f8002 0x20d4420803f027a 0xde0d880131076 0x17140a589c90d75))) (q (q (w 0x8f42e882df0c46 0x141400a82ad0866 0x6c401282110e72 0x40f086d5006e) (w 0x4ec09e80b3018e 0xde009827f007e 0xdf443d8623055d 0x4c000803f006e)) (q (w 0xdaa01bc02f0362 0x1942e682830822 0x30ec6e8803d0e6a 0xac415382190682) (w 0x114c4da826b074a 0x14f44e48b350cc6 0x20d44208185006a 0x1ce43e188371076))))) (w 0x30434289630422 0x52452581e10daa 0x358396 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(3,102815881298055),(5,810745249437671470),(6,98967590600851),(7,657604719695413264),(8,123707273224246),(9,1581242),(10,12483190839),(11,517972787932028935),(12,12482723895),(13,119309226369078),(14,8523220013704488566848),(15,1121526064218824818),(16,56630755123222),(18,1761313),(19,864776900026048537),(20,968376736503873600),(21,123709756620954),(22,69521167556555817523879982),(23,9150621011632017825824),(24,846826250805483333048840445974),(25,4362534944),(26,337598327834184926738407210112103913807919),(27,9150621011632017825838),(28,6494010598407284031622),(29,9150449799521846689814),(31,1008911879244202017),(32,503673403058466311730403331116305863819278),(33,102815948431406),(34,8486511197876642308167),(35,977381185167450166),(36,123159732002961),(38,9597673518),(39,123709488103448),(41,846820508001899170410982277175),(43,986406528108871734),(46,1581239),(47,127005874454574),(48,14362787926),(49,1121523315305283751),(52,981901281160552563),(53,1121520564512931954),(56,136904365785143),(57,136901680357422),(61,9186992012395553349664),(63,864793942591397952),(65,9731956782),(66,9597706286),(67,765703205647949870),(68,648596970684858415),(69,79169199677464),(70,842273747645841542),(71,136903291977842),(72,517963990832963606),(73,1441218405574565935),(74,8006823787223089004684),(75,121510666362994),(76,1116998272918495264),(80,8043645193032022056987),(81,15100682329),(83,463918594066341905),(84,100065894088737),(85,91280983579205981667024943),(86,129205167079563),(87,1121458985888251936),(92,15101255825),(95,1121525515268317298),(96,432),(100,1121523315506872434),(102,11806925119056176218144),(115,1117015865104801846),(116,121505766596641),(118,103371422263384153625509943),(119,544971292731105312),(120,1117015865775620128),(122,9150593972435423854624),(124,58829979648070),(125,1925166),(126,65893320177533608425537569),(127,1121514518809747513),(129,871577495435743840308348583968),(130,1121523315909525618),(131,1116995521522630702),(132,1121525514999611506),(136,1116998272918224920),(138,8043618171436472467488),(142,1053962721878499375),(143,8080637777418975797363),(147,85771571175457),(148,69955653855569445169670854628402978838),(149,517967839459205205),(151,15101288605),(152,12214255649),(154,84672462856331),(160,70729244699791685132443695),(161,5387070839943407607837),(163,35737349365777),(164,420),(167,1044962114861064231),(169,123158188490785),(172,11142698190817015939086),(173,864793392700669985),(174,91819019944070),(175,94018043199622),(176,98416089710726),(177,124804368777350),(178,12618117929805699014681),(179,1121524964774289612),(180,8265109724504946901006),(183,136904634196149),(184,74961665822190993291083808),(188,14362820694),(197,88859922021831174867181574),(199,100616656707630),(200,792727004248072238),(203,100616522227758),(204,127005875298350),(207,1117019163707097185),(208,1058466323317743731),(210,8338793114161944789106),(212,121508920713249),(213,103669853607938883508887577),(214,963876433465311279),(216,704545),(218,69521278227975674916429849),(221,8597223189171867369610),(223,123158187483160),(227,1121522765146243118),(228,36574212297355938035589142),(230,8117522270465593417882),(231,1121499123834839191),(232,175926222979119),(233,128657893703713),(235,8486367013419199496214),(237,102815813951534),(238,1058448728715903022),(240,428),(241,1053936882281431087),(242,1053944578930204810),(243,124257096343666),(244,6510313560),(249,6979977264),(251,6774572423133787505701352387002382),(252,3984978655114539958286),(253,136903963025522),(254,75264192600716640523984943),(259,166029410197518),(262,94019452526638),(263,11476787246),(264,413),(270,247605841542286929390387412998),(274,14429937710),(277,66194370739048437453832234),(280,7932852137505340932142),(282,463919145969704985),(284,1121495274805854322),(285,6937138747480012372036498965848089),(290,83016886444082),(295,1058460825155879027),(296,842273747646120104),(298,100617462112370),(299,1121520564580032626),(300,8486322008206633984042),(301,102816619585650),(302,100617327632498),(303,102816350888050),(305,819754100241612915),(306,292764765259038737),(312,115461137539186),(314,74053569468954403721560179),(315,136903963377778),(316,1117015867252981814),(317,990908476791406732),(318,1008924526581522528),(324,7139987602620395108820321565417504),(328,136904768413877),(330,842274297670164526),(333,1017933924591100018),(334,616562451990463370417616601134),(345,1859630),(346,1441187618443493401),(348,69521278381151396816289907),(350,842274297670320242),(353,56630687440910),(357,120410953375858),(362,436899197003243549),(364,1053958323831988271),(367,134155586650226),(370,995415378645115026),(379,1117016416874373265),(381,1035943925054070831),(385,6899902023371278147630),(386,14228750536),(387,1116992767508471840),(388,1040449725516931207),(389,134155586912370),(390,1441218405574352921),(391,175926222979104),(392,134154512908402),(394,8633918497493259206703),(396,9187320822454533054599),(399,9187491979584224264337),(400,100615851221056),(402,1805998431794724936),(403,123157516845110),(405,15101305032),(408,14832853192),(414,931034281038656337069283672151),(415,129208120270962),(417,7084198299829709168678),(418,74961665939322517894914080),(419,65893541421341964526641199),(421,842271545871089778),(422,15705333875),(429,120411020517523),(431,864771402401054766),(432,74961887327287293757808687),(433,8523364151434700570771),(436,544998782669348889),(437,1540279456911474710),(439,103372308143959300899389462),(444,833259400894464046),(445,136904298930380),(447,136351656189984),(449,2121223767992764310939437550431490912765405526086788464646),(450,1035928529475338287),(451,70730241085215083955568755),(452,1008911876157349921),(456,6125901788082387373775800200724527),(457,1630361895557636173),(458,134152364900398),(459,968374537145081902),(460,35737886392352),(462,846816881224440323224990384150),(463,80273945772048),(467,1558295504352788506),(469,136904298897592),(470,124258908258418),(471,828762946549137454),(472,297135835857889432578000748568),(473,1414189110826254383),(474,183623811153990),(475,9187577528183787012142),(477,183623811121166),(478,128657961738355),(480,487322569157760360045658084251689139626030),(482,16712114290),(483,1035946124077326450),(484,71032878418063697518968946),(486,53332219731985),(488,1693419987324829752),(489,1116995522328051832),(490,69521278376613707965841523),(491,1693419988130267224),(496,8301998719497831317619),(497,842273195205484590),(499,15101264017),(503,120410684416114),(506,136352328237113),(507,972895731307700371),(510,10067517486),(512,202317388120144),(513,12765664863547799822362),(515,136905641074802),(518,9187496483181502464114),(521,9003065053097269018671),(523,569516196250901509625036562479),(524,1053936882281472047),(525,134156258123976),(526,1035945570160394329),(527,4464548962834684764192),(536,126456119320623),(537,30790016974870),(538,10335903790),(539,70729060223373990318620719),(540,9187316318854703898670),(541,846825948758500339643409162262),(542,12618090917005437362198),(543,29319698144468883111936022),(544,886435798775146764197513707584),(547,102814404665390),(549,70729060223369592003510319),(550,10335952942),(557,1121523315506864242),(558,7932937721840172687406),(561,916150893189927583728305856610),(564,8486326530504804917295),(565,1035946124077326383),(566,136903762043084),(567,8633918500242038349871),(570,986391135013363758),(572,15033565265),(574,8670811988389457387634),(576,8634062617631083618351),(577,136905037152370),(578,203417369329699),(579,416),(580,842273746773524594),(581,424),(588,79169199661088),(596,69520134538887691735285807),(598,129757473316978),(599,128657961689202),(600,7464753769372479644643126172327950),(603,58034195207588389969158191),(605,14697979950),(606,8043748798918967836787),(607,1121499123834781831),(608,10537230382),(609,842267148361449518),(611,58830046847058),(612,1008906931710722094),(614,101167351881842),(615,123709823746192),(616,10067435566),(617,100953940049995807582715918),(618,183624683593798),(619,47834259308566),(621,12323397936965328486480),(622,4362534960),(623,136902151053358),(627,53332220182560),(628,8117553798412569755763),(638,1044962120431878259),(641,517970588104065111),(642,15705358563),(649,16711950544),(650,1117022464725688435),(651,124259378307186),(652,123709286916241),(655,292764765258981393),(663,6863013045421294633075),(664,1116994966531817529),(667,1504258906900848654),(671,517972787932479526),(673,63779392733266),(676,8633941019883402027051),(679,1121520564580049010),(681,9187537010630480781426),(683,108203325458526339015991366),(687,75263971167721363864731762),(688,58830449360938),(699,864791742829297680),(709,70730204191747825176412186),(711,986398279892820082),(714,136904365719666),(717,4362469408),(720,53332488618016),(721,84672462856327),(722,6510280736),(723,101709188038688),(724,986406526230118514),(725,3837283091039662759968),(727,136904298856605),(729,136904768422002),(731,8486484144393913065499),(732,3959832602),(734,98967590625448),(736,1062978718233084019),(737,58827831918639),(744,8338910223695174844530),(745,1121525515335155826),(747,26391433527334),(748,118207835938951),(749,4464512930189374914577),(756,4464548958986394001440),(757,463901001410535438),(760,6979706897),(768,183623139598350),(770,1116993322700849286),(772,123709890977992),(778,75264266356161138820194418),(780,175926222913568),(782,123709890822301),(783,986406525961592946),(792,70730646814484068185931814),(794,9187514500331140194418),(795,3547451),(796,1017931725567844466),(799,7785363769252576936051),(802,123709823811729),(805,63779392602162),(807,70730204092626300297543706),(810,986406528444670087),(811,12550733963),(812,968376736503914610),(816,3350823),(820,118761685409906),(822,517964540790104090),(823,842273747041992818),(824,15101288635),(825,9187496482084272898162),(826,136904365981810),(827,118209782169742),(828,864744460742484032),(829,9187577550176570228920),(834,3547447),(835,98967590600871),(836,1058448728984215667),(837,481941791085092944),(838,66194370657973198062354454),(841,1035908187906162790),(843,981870486714064929),(844,4362461216),(847,3547457),(848,842273745968218226),(849,1121515066552057970),(850,554633711406355378818611798048),(852,6899902032168378056819),(854,1837523629186318408),(855,66527366414392),(857,127006478778432),(858,1053922586415644778),(860,136904298438801),(863,102816619323506),(864,842273745229897842),(865,9187473961886441472114),(866,3514703),(867,8080637785666051260531),(872,3449175),(874,3514711),(876,1035951073959657561),(880,103371644061172647422779414),(881,4362338321),(882,3514715),(883,486432744583594016),(886,104580717454782197068726298),(889,9187496483181703692402),(890,111230326025557510051078161),(893,136903694557298),(895,16711950481),(898,74961887327292789168209952),(899,8043645193034236928064),(901,1441187618644795417),(902,226503757791264),(903,9187496480433126162546),(904,3416427),(906,100953792304834403987759118),(907,1892398),(913,32342123342433154566053902),(916,136903694032953),(918,3449203),(919,1666451723256750181),(923,950359589014364275),(925,9150449851748313325600),(927,12986944724889504055321),(928,102266796662930),(929,1657384041869484079),(931,35737886384160),(933,1049465171444301974),(936,8338910223695779127410),(937,6936868843000473018281953585455155),(938,824241199140773914),(953,264949393471234821048244518918),(957,80273610948632),(958,100616455217266),(970,544988887064903712),(982,15052993577442018517068),(987,123159866687693),(995,70730536237639808068935794),(996,8302016733896340799603),(998,12415672352),(999,981864992377716826),(1001,247613398103517356307134160930),(1002,896338109720888330699430953002),(1006,1053962721878532243),(1008,1360178899908419598),(1012,35737819152409),(1015,1540287703315832914),(1018,136904634466517),(1019,67705232969259177191153689),(1020,70730646787462470421659686),(1021,101709188030496),(1038,193520556769312),(1072,986393881913376832),(1078,7748434218219788238904),(1090,14563418144),(1095,981902926334189683),(1112,1117019166458323040),(1117,1058466323049701515),(1119,3383599),(1122,1414228693244788762),(1130,3481959),(1131,856725237389530740534217719834),(1136,136354475982937),(1139,864791189852258327),(1144,1035894441594331193),(1146,136354474958935),(1147,1441187618644942880),(1149,11142315338119512449038),(1156,1040450275608158358),(1159,995401077208334400),(1163,963850593868234838),(1165,3514721),(1166,3579082717203257483296),(1167,3481935),(1175,864771402066083904),(1176,1008886590141939808),(1182,3481903),(1185,14429937811),(1186,864770297587687439),(1188,1121499123901980838),(1190,12282085511),(1191,123158188392481),(1195,7084373963310357364800),(1197,175926222905376),(1201,3547439),(1216,120409073827982),(1217,10335953035),(1218,102814740168794),(1229,14698340499),(1230,3383631),(1239,8486484121853924925523),(1244,824241204979908742),(1245,8634112177563386011744),(1249,3481969),(1256,1053962723422060682),(1258,136352328261805),(1260,3506368),(1264,136354543091917),(1269,11142315338119445266446),(1275,2580783),(1276,1540347076943732758),(1281,120960977576075),(1285,102814740168732),(1286,13577348630436500594705),(1287,1035948325248360595),(1291,14698029195),(1294,1121530463070650568),(1295,14161232019),(1296,134156191015117),(1297,116010826260627),(1298,990912328974688403),(1299,3481963),(1304,120409074057386),(1305,12550643862),(1311,986406528176316550),(1312,1035946125889290383),(1313,1035946125889290374),(1317,3449191),(1323,15235244200),(1330,8634112159971199967296),(1331,100617260679225),(1341,968379483135492160),(1347,112443752355270242096283730),(1348,123709756686490),(1351,14429593735),(1356,15101296841),(1359,15839469781),(1360,134156123865292),(1367,129207314784410),(1368,113648177664781276613640246),(1374,74961887183135819113562144),(1378,1121520016703504534),(1379,111230326025539921086251056),(1392,13208413755560050876503),(1394,129207382007947),(1396,9187546023329575608521),(1404,981890277923299383),(1405,7261672134656253607546756510081111),(1406,118761685926023),(1413,109413756493959),(1416,1117015860943978528),(1418,1121520017039089872),(1421,1040450275608289415),(1425,8634112154473641828406),(1429,15089887047994768236578),(1430,1504258906900848714),(1441,11806208971389616259097),(1445,120956816359563),(1446,124806851911818),(1447,4362313745),(1451,118209782194321),(1463,1228815),(1466,13624287371),(1471,1504261105521123345),(1473,1121517267923894353),(1474,120960977551547),(1492,101167351947411),(1493,1121530463137489065),(1498,8634098644228005576842),(1506,1558304301117038618),(1513,193520556802080),(1516,12282183827),(1518,13355960682153648021546),(1519,15101288656),(1536,120410617757883),(1537,102816485294234),(1538,117659959222411),(1542,981904030141407378),(1547,1117027412326662344),(1548,842273196279382070),(1557,98416425255046),(1579,120410684416142),(1582,100615448510550),(1584,824243403734728790),(1590,127005942538378),(1597,9003002005453882687644),(1605,864790096045736000),(1606,1657391190238568465),(1608,864793943195304000),(1609,1035945574924869696),(1610,995415378779332754),(1612,12282282131),(1614,1008891537675518010),(1634,968374534997622918),(1640,968374534997680271),(1642,14429905050),(1643,806229005225246854),(1651,15705268371),(1657,12322888965331752198158),(1659,13355929156955920621615),(1661,1585320401255530525),(1665,9150242661980829327447),(1667,828762946549137542),(1671,14295900304),(1674,1053965465221275735),(1677,968376736503939206),(1685,129204830519342),(1687,11142315338119512449041),(1689,119860794843274),(1692,12349530247),(1693,12282208403),(1697,100616790794378),(1701,114358941212808),(1702,1504258906229186574),(1708,846818694760842776950768074774),(1728,136903225057464),(1730,864757655418904640),(1734,1121521114201645228),(1738,98967590600728),(1746,67707889381477186628796509),(1764,175926222979120),(1773,10537279627),(1776,202317119365137),(1796,1693419988130259000),(1800,8634062632474423517318),(1806,1360122824748253222),(1807,136902151053457),(1819,8486470663287348846742),(1821,1053965472469172313),(1823,15705358383),(1825,1040432681274458250),(1826,12282110087),(1827,118209782104209),(1835,648584872768233488),(1838,105562780344367),(1839,15906685155),(1846,1117016417008943248),(1848,1117010367815032890),(1849,963870386151342219),(1854,13577857559734986276929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2543183 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd411080930721 0x258c1088695002a 0xdc0d880130182 0x401781d30032) (w 0xa2408a402f8e2e 0x246c00a827f0206 0x210441a800113b2 0x3d403040358026)) (q (w 0xd6009827f006a 0x84401a82210e19 0x88c6974035805e 0x33dc2c683d6806f) (w 0xa0427c85c50bae 0x1ce443683ad0622 0x72c24387110422 0x1e410e403d847a))) (q (q (w 0x35414289eb0bae 0x170c01e83df06d6 0x6c441b883508a6 0x78436a80c112c6) (w 0x1a5404981d30396 0xa041d940658422 0x1944208e1d03a2 0x258c31b802f0396)) (q (w 0x6410880c10d2a 0xd40e980150026 0xf2c057402f8002 0x196039802e806b) (w 0x5401780351069 0x1d603286990026 0xdd422480c91065 0x175a03cc83503d2)))) (q (q (q (w 0x1e41108dc90502 0x15c4241849d0766 0x1a5431b871119ee 0x84406084870ac2) (w 0x19403a81d30396 0xbc03884f90a0a 0x6400a80010026 0x19a43a082de805f)) (q (w 0x1714224845900c2 0x1e0c1fa8e090d5e 0x210438b85051076 0x84439c801504fe) (w 0x1cc032c0130002 0x1d4009809880eb 0x243a03ac07304fe 0x1d8c17b8645096e))) (q (q (w 0x64009883d006e 0x54257807509b2 0x258c39d802f0002 0x1d413f80130182) (w 0x33dc24c883c80f3 0xcac20d86450ae2 0x13e4282810508ee 0x4c2578071078a)) (q (w 0x1c4401780150032 0x403a8079090e 0x14645ef80fc80eb 0x131454c407985ee) (w 0x24e01281271cda 0x1cc03284af00f2 0x1d40008015005e 0x27e401e406584fe))))) (q (q (q (q (w 0x239c3c1843308b2 0x6413f884107ea 0x4c4ec86d5107a 0x403280750362) (w 0x1464055403d802a 0x54257803d0a26 0x258c41e802f0032 0x403280130182)) (q (w 0x9fc1fa81d08033 0x6400982110d2a 0x15c420d403d80ca 0xefc082874308ee) (w 0x1c41e285130a0a 0x1c7400c8015007a 0x4032802f0422 0x1dc40a687928003))) (q (q (w 0x660008d2a802b 0x67a017c32d02cd 0x210441a8a0d0aee 0x152201ec0131076) (w 0x238435240658026 0x376c3d4407190ea 0x20d2039c94f1262 0x1e600980758d32)) (q (w 0x2666068c9504ed 0x29612e83ef011d 0x200a055c4550739 0x2c600080130d32) (w 0x2ce102814f0775 0x7f2061c581017d 0x218437640cb8a96 0x290c26d83df01ee)))) (q (q (q (w 0x1b94362845d01c2 0x4401805f03c2 0x5c0c540cf8026 0x14dc31885250cc2) (w 0x33c0bc8c930f5a 0x3ec41e8a650726 0x1b1452587110892 0x52424385a50b42)) (q (w 0xf2c02f883b03c2 0x400988371006 0x33e00080e6802f 0x140cb80dd0a5d) (w 0x33c38b819f01c7 0xe641ef80fe819f 0xad43988b2b150e 0xd441d886ad064a))) (q (q (w 0x1784591839308c6 0x204c00d880d0f76 0x84434a8415084e 0x121c38881490e5a) (w 0xc9c2d087170002 0x5c1e58019019e 0xdc427440e78002 0x1a2c596880901d7)) (q (w 0x1c5c00d88110fea 0x7842d086c5093a 0x6440980e702f2 0x6606780010796) (w 0x90c59584d50d59 0xe643fc83510a16 0xcd41a785430c96 0x180c22285c50542)))))) (q (q (q (q (q (w 0x112420a84850bf6 0x139c2d086c50e5a 0x290c1ef81e10292 0x28fc11840e781c2) (w 0x39a079c0e1141e 0x2ec33b808308f2 0x18fc0bd80f307aa 0x10e400b8a430e96)) (q (w 0x38422e80fb019e 0x1e2200bc7170032 0x1b643458b2d01d6 0x1b1438b87f51c76) (w 0x11241e5817903c2 0x16945e9873f093a 0x5e410886ef0796 0x5e06780fb002e))) (q (q (w 0x14bc0cc80f307a9 0x132400cc45d01c2 0xf42067c0011016 0x22c447a878b0576) (w 0x20d438b80e790f6 0x5e410887390026 0x180a075c017019e 0x842248013019a)) (q (w 0x5ec29d852f018e 0xcec4dd853f0a4a 0x292c108869510ea 0x21dc000880b0292) (w 0x3ac26480fb0e2e 0x5c40580cf02f2 0x1ca40f940178002 0x6c066c2210e8e)))) (q (q (q (w 0x5c1e585e9102e 0x33e00080131006 0x105a075c8850889 0x1114221863f1212) (w 0x33c07085a50892 0x19e42d240cf802e 0x33c079c1790026 0x5c03a80170d32)) (q (w 0xa8438240178026 0x200c02f8841005a 0x2ba016c0010026 0xb403ac3cb002e) (w 0x5e433c84e6805b 0xb600983cb005a 0x176c3ce80490ebd 0x20241e5832705aa))) (q (q (w 0x205c000801700ae 0x1c3a024c001005a 0x12438b80bf0a0a 0x7941bc4049802e) (w 0x954067c9d505a2 0x13407d8397075e 0x4c1e3819f0006 0x141414e40fd8e2e)) (q (w 0x3fe04b80fb02de 0x5c024807501f9 0x3ec3e383968093 0xb2c71b8a430abe) (w 0x1e54057881680eb 0x5e400b80010796 0x1f341d740af8092 0x67c001800501fb))))) (q (q (q (q (w 0xb638b80af005a 0xb1c20684910271 0x1032081c3c5076e 0x40c14786150cf6) (w 0x141416f80bd0132 0x3ec1e2816f038e 0x124057802d017b 0xc1a016c717002e)) (q (w 0x4009880300f6 0x84438e803c8093 0xa8458580ea807b 0xf401680e10e8e) (w 0xb400b8049033e 0xf405f8e3e807b 0x1a64079802d002e 0xc2451f403d805a))) (q (q (w 0x20cc024c2cb0b52 0xdc3b18321096e 0x361440e86f912c6 0x21040708581107a) (w 0x400988191006 0xf401680170d32 0x1260708048815f 0xc8472e89450e45)) (q (w 0x12441980bf896e 0x200c1e58581107a 0x12600080131032 0xf4024807b015d) (w 0x5e2024c017005a 0x4c1e5804902e2 0x24bc430813480f7 0xa7c07b88c4815f)))) (q (q (q (w 0x1d8c057819b0b46 0x1be44b18637006e 0x2940648449103a 0x16040328581107a) (w 0x206401e802d002e 0x1ec00980011006 0x200c05f881880cb 0x1acc052c0010026)) (q (w 0x4c1e5803d005a 0x19c247805a815f 0xa3c11c808f03e2 0x152c55086c30522) (w 0x3242c78bab0f6e 0xdc3b1807d078a 0x1e0c39f86f912c6 0x37406b892f10c2))) (q (q (w 0x20cc2c08065107a 0x200c1e5807b015e 0x5c00080131032 0x1240bc803d005a) (w 0x1e2a016c02d0d32 0x5e45ab87a9061a 0x1ce437a80e70ed6 0x30410889c30d3e)) (q (w 0x4405887b0916 0x2f401ec013106a 0xb4000880b002e 0x3fc07080748093) (w 0xb4405803d0092 0x1e200bc0170002 0x1c5c00b802d805a 0xdfc4014017805a))))))) (q (q (q (q (q (q (w 0x20f2016c0130002 0x2354570804981f6 0x4c41d88410916 0x1b8c3ba405b82f2) (w 0x5c07d83bc80cb 0x20ec1e0884080cf 0x8a43ac40758026 0x13c03a83990e16)) (q (w 0xf545118d3b0542 0x11740708a4307fa 0x235401680170026 0x19c060869f0916) (w 0x209c646876080eb 0x2b8473e4079905a 0x23544e1853d01f6 0x2dbc161407b8916))) (q (q (w 0xff403d8775015f 0x8a4478839880f7 0xff403d88910ede 0x10ec20e86e080f7) (w 0x31c05ec36f0676 0x1d40bc805b00f6 0x1d603381e10daa 0x2a64279832d0399)) (q (w 0x1ee25a810f099e 0x166c11483e70ebd 0x400988030036 0x32621e87ce817f) (w 0x12c01c816f0015 0x35c07081790192 0x113404180c701ba 0x10e40f086d507fa)))) (q (q (q (w 0x182c58a403980ea 0x111415c85fb06ba 0x3841fb8ac50e96 0x3ae21c84710032) (w 0x378422487290731 0x207c3b085030452 0x84438e80131032 0xf3c345804881e7)) (q (w 0x12600988330ec6 0x32400780c7015d 0xc3a057cd3b0982 0x1da43ac81010eaa) (w 0xa8413a85fc81ff 0x37841cc806f0a76 0x1a5407f82290586 0x3ce07982110e3a))) (q (q (w 0x10f43d38b4f0ed1 0x38c05780f3018e 0xe407581790092 0x1d40f086d5017e) (w 0x3fa01cc067002e 0x38469d83fd0dc6 0x20ec00088110032 0x30434f88270026)) (q (w 0x166c1b987d28033 0xe9c15a844f08ae 0x31c07b879106d6 0x4c41d83fd089a) (w 0x30434f887d0fae 0x1260f086e50daa 0x12403ac6e30edd 0x20ec00c8179135e))))) (q (q (q (q (w 0x19c01c88690026 0xe625986f28033 0x12631a8097063d 0x33a033c4af0ce5) (w 0x29041e4861f04e2 0x15c16580e11c6e 0x218202bc0010026 0x2be1fe844d01ba)) (q (w 0x235420085570769 0x20f424589c3123e 0x2bc3b183cf01f6 0x20ec4208c930a7a) (w 0x1812057c0570026 0xff422680dd0232 0xcf46f08e56817f 0x1ce436a80650a7a))) (q (q (w 0x122c10881e11386 0x2bc0bc80658a0a 0x3ec282829b017e 0x5c00c8057005a) (w 0xa6c05780bf00ea 0x5c01680fb0a0a 0x4bc01c40578032 0x15c159806b0566)) (q (w 0x24ba01cc019002e 0x34ec260835f129a 0xeb411e85b880af 0x15c05086ed07be) (w 0x1b9428280131032 0x374268406b83c2 0x34ec260860500eb 0x39c429883d08143)))) (q (q (q (w 0x1e429e83fd01c2 0x26a03cc82d104e 0x1464182800b06da 0x20c25781e707ce) (w 0x26e11e85d08017 0x484005c9e10015 0xff422680d701c2 0x2fe00b80a101f6)) (q (w 0x2af40a382bb0f69 0x3fc02785c50452 0x4c04b80e118f6 0x1ac03c80c10d3e) (w 0x122c4e182110e72 0x3ec28281e7002e 0x13e01680190072 0x19411e85b70b71))) (q (q (w 0x141402781790ba2 0x84439c806b00f2 0x6407d848b1386 0x692027c02d0072) (w 0x1df412e8065835e 0x4c05f804f099a 0x6407d80a10a0a 0x1652016c02d0072)) (q (w 0x440085b9047a 0x20243ce85050202 0x440080111a56 0xb401c8019002e) (w 0x15c26080fc8023 0xb92027c0131a76 0x12bc37980670c72 0x13c07d8505038e)))))) (q (q (q (q (q (w 0x4401c8019002e 0x1a2c0bc4011805a 0x1ad466287cf0d26 0x13042d783bf00ea) (w 0x2c400840199a76 0x5642908600805b 0x266c50b89568073 0x285c7228604809f)) (q (w 0xe42f840579336 0xea01cc763128a 0x324c03e813d018e 0x10c4723892f02f2) (w 0x14f42f887631c8a 0xee009883b1082 0x1e6008802d0d32 0x4f406380a30041))) (q (q (w 0x4c41d892f00fa 0x10c472381791c8a 0x144c1d585188043 0x5c01087470542) (w 0x8603c802d0022 0xb600980391075 0x122c49e891f0932 0x1c5c008c0110042)) (q (w 0x12c201cc0b10043 0x50203cc763128a 0xc8402b88330b02 0x1d8c01b86b28147) (w 0xe4245893d0146 0x4c40c80110042 0xd1a051c0210d32 0xdc3b186b9009e)))) (q (q (q (w 0x4c40c8581107a 0x122c49e80170022 0x1a6401c80210146 0xf3c05240118042) (w 0x4c3b18833107a 0x39140cf803c802f 0x44009894e8043 0x40988021006f)) (q (w 0x112437040218022 0x1b540d883e7077a 0xff407d80c703c2 0x181400580210022) (w 0xff406b80fb0a0a 0x4c47228021004a 0x4c2005c0010022 0xe600880010076))) (q (q (w 0x13cc2b883bf0e85 0x270c1f381a90a2a 0xe400880130916 0x191201dc00b0042) (w 0xc2c2b785170c0e 0x25423d403d87ce 0xf42b184ad0a32 0x2dd402b83e7181a)) (q (w 0x1f44c180550096 0xec2188e450c0a 0x40088131004a 0x2c71f80210016) (w 0x94049805a8017 0x2bc035403b8022 0x49c00880010262 0x4c407d803b0142))))) (q (q (q (q (w 0x2c01080110002 0x2c04980108077 0x2e010803b0072 0x8669d8ddb0c09) (w 0x3914010801302a5 0xe600080110262 0x2a8201dc5810015 0x3a44f08a99182e)) (q (w 0xe401d802507ce 0x654343403d8022 0x2f6405d89d504e2 0x352c3028c6d1932) (w 0x12bc28c847b06da 0xec01e8e4507ce 0x2c01280130072 0xe600080110262))) (q (q (w 0x2840934037806e 0x4c03c403b80be 0x160403d8016807b 0x440098783004e) (w 0xdc01d8093002f 0x44098800b0072 0x544039400b8002 0x54c0918d3b0642)) (q (w 0xde4a78e45037e 0xe600081310026 0xee008800b0dfe 0x9ec0858d391a0d) (w 0x36041ee861d0746 0x12e2d78d0f1a76 0x409880fb0031 0x372401640198072)))) (q (q (q (w 0x12c15080131cba 0xec01c80010262 0x1a54245891f127a 0x6400580110422) (w 0x4401c803b00f6 0x4c0ad40198016 0x247c26e803c805b 0x844245871d127a)) (q (w 0xa8400987171cba 0x2c01c803b0096 0x6400880010262 0x13e0b0808e807b) (w 0xb7202ac4c51695 0x1bc11e88fb13ee 0x4e409e829f01ee 0x15402780dd0336))) (q (q (w 0x397400b80150396 0x6401e85810e2e 0x101402582c1018a 0x34ec2d7807b1a1e) (w 0xe40168013004a 0xec00081310016 0x9c3c140018022 0xec000800b824e)) (q (w 0x82000c0110026 0x376c3fb40119c8a 0x4e4a781bf1c8a 0xdbc370833b0839) (w 0x1d5c6798790802b 0x1e2421e8790802f 0x78436a86e08033 0x126c17d86c68043)))))))) (q (q (q (q (q (q (q (w 0xb604c8674804f 0x274201cc2d30001 0x300c17383030e6e 0xba4000403b8002) (w 0x13e1788000807b 0x202ac1d90001 0xd2c000405783be 0x17e08d800080b7)) (q (w 0x2035c1170001 0x434000407385c2 0x1ee089800080f3 0x204ac2f50001) (w 0x96c00040a185ce 0x10e02180008147 0x2052c1db0001 0x97c00040af85de))) (q (q (w 0x2ee17980008163 0x205fc2e30001 0x11f400040c5930a 0x38e2448000819f) (w 0x2074c2d90001 0x306400040eb85d6 0x3f64c0800081e7 0x207fc54f0001)) (q (w 0xc54000410184ae 0xe601c8c9c8207 0x2085cc910001 0x944000410d9286) (w 0x44e45d8000821f 0x208acd1b0001 0x104c0004117857a 0x46e08f80008233)))) (q (q (q (w 0x208fc4370001 0xa540004121888e 0x4961e980008247 0x2096ca0b0001) (w 0x112c000412f85da 0x4d633780008267 0x209bca330001 0x77400040ad815a)) (q (w 0x5163ee80008283 0x20a3cb850001 0x195c000414b88de 0x53e3388000829b) (w 0x208ec11d0001 0x289400041558d12 0x566600800082af 0x20adca570001))) (q (q (w 0x2524000416788ea 0x5b60e7800082d7 0x20b8c6a10001 0x1afc00041758d52) (w 0x5e6360800082ef 0x20bfc4810001 0x1d4400041818952 0x62632c8000830f)) (q (w 0x2014c0290001 0x28c40004107820e 0x63626180008317 0x20ccc2250001) (w 0x1fc000419d87c6 0x236046800080ff 0x20d1c3190001 0x195400041a7897e))))) (q (q (q (q (w 0x1e00380008353 0x1d7a000c27d0001 0x1a0d7c8030dc6 0x63c0b541b78176) (w 0x2f74404418f858e 0x1fd403441bd9022 0xb040b540698886 0x63c021820d0b7a)) (q (w 0x10c0d1818c8387 0x68e05d800c8087 0x2c420e2c19911c1 0x9e407a81c5083e) (w 0x7160cc8061015e 0x1840a486d101d9 0xcec43d880b0332 0x66403081c510ea))) (q (q (w 0x7162518bc481db 0x2bc0e3c09502a5 0x39a076c0ed0397 0x20d40cc88550e72) (w 0x59c0cf821100ba 0x13409f40e781da 0x73e0cf81cd81ba 0x217442981c50f49)) (q (w 0x3ec0f086e5068a 0x6640e780f700f2 0x14942f18542839f 0x13ec46a83e50a06) (w 0x141443b848b030e 0x215443a833b10c6 0x39c0e7887b01f6 0x54a073c0ed0332)))) (q (q (q (w 0x42c06b80138026 0xfc03a813d0276 0xfe076805d01ce 0x6344e8820f18ad) (w 0x3ec02f803b033a 0x66470880fc81af 0xfbc0c6818a81cf 0x39c04289d100b6)) (q (w 0x21607d805f01ae 0x18426b80450d19 0x274407e83df018e 0x3ec0428003009a) (w 0x1d4a022c05f0332 0x70411589d107be 0x17c01d89bb033a 0x18419d88771016))) (q (q (w 0x6640f086d510ea 0x1a8c22487ee8077 0x40433a80bb07be 0xfc0f086d50076) (w 0x3ec282887500c2 0x6d201dc0450332 0x20c00b404588aa 0x784362813f00de)) (q (w 0x664030803b008a 0x5c0638018802f 0xec02281e10daa 0x1a4a00bc19900c2) (w 0x16c2ca40838192 0x2dc1d6405b8242 0x5c02d80e50162 0x3ec2828199007e)))))) (q (q (q (q (q (w 0xb40228018802f 0x14026813f018e 0x14140f080170daa 0x664030803f01f6) (w 0x369420140178076 0x1ac03c80f7018a 0x33ec3c4405b80f6 0x84437780790eee)) (q (w 0x18401d8017008a 0x3ec282802d0332 0x1ec01d8199007e 0x14140164017802e) (w 0x4ac1c1402d81f6 0x35406880d306aa 0x3e426386c50dca 0x21dc0f089bb09ae))) (q (q (w 0x202c07d83e50a06 0xcec43187d110e2 0x2c41ca404590ea 0x5c02283c5005a) (w 0x17840cc80610076 0x3f200bc1cb007e 0xb605281c31a86 0x62c0b681210119)) (q (w 0x232016c167005a 0x68c02180a1036e 0xee0c7814d02de 0xeba022c03f002e) (w 0xcc2c540858246 0x3dc02e819901f6 0xacc0c340c98542 0x11403580850192)))) (q (q (q (w 0xfc00b802d0332 0x5e00b805d006e 0x204a01fc7d51079 0x324c2204045837a) (w 0xf642038a1c8193 0x2bec35a40d18a32 0xe7c161869281a7 0x4ec673806f009a)) (q (w 0x18407d805f0976 0x13407240d58332 0x35e0cc81390276 0x2dc54c860b0621) (w 0x4e406b8e6d0162 0x592058c44d0332 0xc3c08888411926 0x1a7c39c83f51562))) (q (q (w 0x78406082110daa 0x39e057819900c2 0x1dec68182350d25 0x26e04d824481db) (w 0x2c2029c0531081 0x1b540548145002a 0x134615814103c2 0x4e409d80c7020e)) (q (w 0x6640308017086a 0xfd404d401581ce 0x31c05e8505015e 0x1b5409880ed09a2) (w 0x1ac03d80fb03c2 0x18400a805f01ce 0x35343b140158332 0x1fa4045409b9076))))) (q (q (q (q (w 0x3ac006408b8c32 0x2c601e84df01ae 0x4fc06387e90031 0x634022803f009a) (w 0x1b5403081750382 0x3542458a2703c2 0x5405880fb0332 0x1fa40e0803e817b)) (q (w 0x2d400c80a1035e 0x78436a813f018e 0x11200cc48b144e 0x1a7c05081c10116) (w 0xfe2458a270182 0x26c01f823d0081 0x2c405e801900de 0x1cb40f086c5089a))) (q (q (w 0x5407d80d50292 0x5c033819900c2 0x3ec28280d50332 0xfe05f8019802a) (w 0x36543bd82150321 0x1a7c02787e90c32 0x1ac05d803f0182 0x78437288d700f6)) (q (w 0x17c05780f70b16 0x664030801901f6 0x5c00c805f00ce 0x3ec28280150332) (w 0x13d41df84d28033 0x1b1403080210892 0x1bc1d680c703c2 0x4ec05480b5016e)))) (q (q (q (w 0x6400b81990272 0x8607d850501aa 0x1274063803109e1 0x1a5c093866d07fa) (w 0x3dc0cc80610b16 0x84057806700f2 0x78436a8019002e 0x3ec00a850501aa)) (q (w 0x65c0ae40158332 0x660648840802f 0x48c00c81270f99 0x350c0c6813702e2) (w 0x734226805d014a 0x5407d848b11aa 0x23200cc0a10332 0x540e68019086a))) (q (q (w 0x8606e829e8033 0x1ac09280d3122d 0x122c46a807500f6 0x1812018c19901f6) (w 0x5c01880a30042 0x5400c806b00f6 0x8600a803b0033 0x31c06e808318b9)) (q (w 0xe6402680868063 0xff414f8127011a 0xa840f086d50062 0x162c0428043002e) (w 0x3dc03c806b00f6 0x3ec28281870042 0x1740cc8019005a 0x182424b4015802a))))))) (q (q (q (q (q (q (w 0x5638b8014802f 0x66245893d0405 0x14ec45f899d0165 0x88447b85ab0d2a) (w 0xe0402b85c08043 0xb1c0ca816a805b 0xee05d81a68063 0xb6572860d0059)) (q (w 0x5aa01fc07110f5 0x8422482a100c6 0xd8a020c3cb103a 0x13f2021c0db01d2) (w 0x5aa022c19b0692 0x1be415089630fc2 0x8611080410042 0x1e0a020c6990029))) (q (q (w 0x5d2026c84106d2 0x11b41ad805782be 0x18e02f80610352 0x4ec09c80230111) (w 0x4ec03e811e80cf 0xf2c16a4071802a 0x1c4062810b025a 0x60868001151e)) (q (w 0x1a6441a870717a5 0x540f0891b00e3 0x1604000806080eb 0xe1c0d4811e8003) (w 0x20e00a805f02fe 0x3314042c3490979 0x2ea472140878086 0x247403782a118c2)))) (q (q (q (w 0x1e941e584a30042 0x21c418885310aa 0xc40a68c5d0106 0x60008581002a) (w 0x17c557802d00c5 0x1bc34c816880c7 0x15a043c0d9027e 0x540aa80870bb2)) (q (w 0x42c5a1877a8117 0x26e03d806b01e6 0x16943c58b431069 0x11c052c0c10d3e) (w 0x26c06f80690892 0x22c023c0c10d3e 0x540308e3f00c6 0x452031c0950002))) (q (q (w 0x1a62358cd10076 0x22e2d284490199 0x1a441888550796 0x5404a800100c6) (w 0x47c50183048003 0x5408e802f0662 0x541a680cb00ea 0x40a017c0610b02)) (q (w 0x18e001800504c6 0x16040278015005e 0x42c16a812c805f 0x12f201cc039018a) (w 0x1ec01c834901be 0x254017403980be 0x423c80610072 0x5340338014805f))))) (q (q (q (q (w 0x1dc01040398062 0x11e441888550ece 0x1140dd8b1a8043 0x5340108043198a) (w 0x542c0802f0062 0x21c0ba40218002 0xbc02f8046805f 0x18412c81c1012a)) (q (w 0x22c42a402f9cba 0x223c66240439062 0x38466a806b00be 0x8401783850086) (w 0x600a800108f2 0x47c010c07d1ce5 0x474038402f802a 0x78448d8015005e))) (q (q (w 0xbe00a8063012a 0x34543bb81c50f15 0x1d1c0528b4315f2 0x3dc02f864f11ae) (w 0x109c00a8095005e 0x30434f81e10dca 0x6424c8944805f 0x10e72e81750382)) (q (w 0x11600a808919ad 0x10c0048103000a 0x12643274043802a 0xbc02180f700be) (w 0x5b42d1402f802a 0x540a58103023e 0x390c15088f6808f 0x11c07b807b0c9e)))) (q (q (q (w 0x5342c080150106 0x169c72140478062 0x3dc02f807b0c9e 0x5340238e5d0072) (w 0x30434f802f0062 0x400a8581009e 0xf2c22a843e805f 0x20d4649878311ce)) (q (w 0x1a7c4ad8039884e 0xbc00080150182 0x18e2b680a0808f 0x540168027011a) (w 0x9e00a8e3f00ea 0x784372803b00b5 0x254013402d80be 0xbc023802d0076))) (q (q (w 0x78a000c001084e 0x40c0ba826302e6 0xb6040813a804f 0x4740c5856d02b1) (w 0x46c02b8c2b016e 0x4ec0118025002a 0x7040ba402f8272 0x1bc03f82210032)) (q (w 0x2ac41a403b8276 0x38ea023c1b1004a 0x356400c85810ee6 0x11c0a8822110ea) (w 0x5f40c181850482 0x6fc11d828b0866 0x1cb4397803b013e 0x3040a486d50d0a)))))) (q (q (q (q (q (w 0x4c40d8802503c2 0x4ec0378139018e 0x400cc015005e 0xee03c8152805f) (w 0x401d8037005d 0x418380f08003 0x3bc085402f802a 0x20c2023c12501e6)) (q (w 0xbc000802901ea 0x168c24c40018082 0x1406e813f00fe 0x601780150002) (w 0x402f807900e9 0x401d80188003 0x2f64009807e8033 0x401d80190276))) (q (q (w 0x4e0aa80568003 0x2400cc0b50205 0x87c2cd402f81ca 0x1ec02f80848077) (w 0x1440ba404181be 0x15e086801280a3 0x9a000c0af0001 0x3314009402780a2)) (q (w 0x4259815715ca 0x4e4615806280a3 0x6840098a1f02b2 0x350c09c405b80a2) (w 0x16c031c08d0142 0x15a028c0510342 0x4a40a4405799aa 0x1bfc1f384490036)))) (q (q (q (w 0x409c80c700c2 0x14602880570037 0x160402dce5d04b1 0x11405081c1002a) (w 0x18a022c15500a2 0x251438a40519306 0x1b142cd88310ec6 0x542c08e5d03c2)) (q (w 0x116022805100ae 0x11400080b90085 0x394013813e8087 0x10e00a80450086) (w 0x5400480190271 0xa200cc0450086 0x19dc0868cd10932 0x24bc53380328087))) (q (q (w 0xce00c808d02ba 0xc600a80311c7d 0x1d8c41e8b7f1065 0x1b141f08a890932) (w 0x44c1801503c2 0x11400c80430066 0x6600c8bd9002a 0x19a019c04d1005)) (q (w 0x5400c802d0006 0x1e241b4886e8007 0x1cbc0fb80199012 0x1b144b1872d040e) (w 0x102c0f080c10292 0xefc1ec8519002e 0x27840dc806d013a 0x5411b8e1f062e))))) (q (q (q (q (w 0x27c097815500de 0x3ac01e800d016e 0x8c009810d00c2 0x17400081390276) (w 0x54009810d035a 0x4e409d802300ba 0x5406c8026801b 0x3409c813b00ba)) (q (w 0x17400a800d005e 0x3609c813b0046 0x144012814f0035 0x4e409d80230002) (w 0x1fa009c00d0006 0xa8402540178126 0x403f812703a2 0x3014060869f0012))) (q (q (w 0x4e40118089004a 0xc09d8013002a 0x240008017001a 0x4c09c80230112) (w 0x3400180150276 0x2637f80008007 0x1ac00a8605008d 0x62006c00300f6)) (q (w 0x17c1f384490122 0x391454780610006 0x4040813d018e 0x36004800d0027) (w 0x1ac09681430215 0x34009801780f6 0x3a006c0030012 0x1ac00a810b0076)))) (q (q (q (w 0x133a009c00300f6 0x17041bd83dd15d2 0x42898d33049e 0x66001806b00be) (w 0x70402a81a700b5 0x4c2c080150032 0x3400180790016 0x20ec05387628033)) (q (w 0x10441d401b9006 0xcc4a285eb00c2 0x2c72e83991006 0x4c00a83f500f2) (w 0x1c7424c8ac68027 0x542c08e5d0422 0x3400180790016 0x11c457e40198032))) (q (q (w 0x1f2404d84990b16 0x2c000807b01ee 0x30434f80790012 0x5400c800300be) (w 0x3c533851e8003 0x69c085815d0ef6 0x1ac01880bb021e 0x5400c800300f6)) (q (w 0x2c00980010012 0x60018079001a 0x5740078a6704c9 0x1ac00a810b02c2) (w 0xc03c800b00f6 0x64c039829e8013 0x2ec00480dd000e 0x2bc001800d0002))))))))) (q (q (q (q (q (q (w 0x42437d815a8003 0x26510837a8007 0x1e0c41d81ab00a5 0x19ec0ad840c801b) (w 0x116a007c3c50c2a 0x7407140138002 0x660278c8b032a 0xb2c2d4811314f5)) (q (w 0x9401a401d80be 0x160438240238002 0x942d24027804a 0x1e0c41a884108ca) (w 0xe2011c8350046 0x71c01180610b02 0x20d422a84e6805b 0x14099402f8f06))) (q (q (w 0x253c03c80210152 0x86000801502a6 0xb401083cb005d 0x8e41a802300c2) (w 0x12472e89450bd5 0x20ec0008015003a 0x34427a401d8b02 0x239c00d81d70892)) (q (w 0x542c0801d00c2 0x6e01188030002 0x51c1e781f91065 0xe6c72e8763128a) (w 0xcac20d86450ae2 0x12bc082847706f6 0x471f883d078a 0x8c00d801d802a)))) (q (q (q (w 0x1fc085813a8037 0x14f41a1810d151e 0x542c0883b030a 0x1842c0800c805b) (w 0x21044018015005a 0xb2c544400d8036 0x1b145bf402d80be 0x1d8c016883303c2)) (q (w 0x20f400080150172 0x239c22c81c8805b 0x1e0c000802d00c2 0x21041fa80231006) (w 0x4f2006c00d0036 0x384014801b82f2 0x602011c001001a 0x3fc2c08d8d169a))) (q (q (w 0x28c05680150176 0x350c0b8402d8002 0x4051805f0316 0xc6016800c805f) (w 0x363404c81f10315 0x13c007808f0232 0x28c00a80ff078a 0x8c00680310002)) (q (w 0xa6415080268047 0x400680a301c2 0x54c38240278046 0x5c414c80790542) (w 0x9c0c3833f169a 0x3405180ad005e 0x692013c0230002 0xa640028193176a))))) (q (q (q (q (w 0x624070802901c6 0x54c07a40058146 0x20c41e687630022 0x21042328027000a) (w 0x343c188350046 0xb400e40058002 0x391c0bd83428023 0x54070846b01c6)) (q (w 0x42c0883b0a7a 0x4f2008c0111082 0x440c38b4d08d2 0x54056802f0b02) (w 0x38fa008c0010146 0x400a80bb0032 0x1600680050022 0x62a006c0010185))) (q (q (w 0x132c02f849b0aa6 0x1edc54f8483012a 0xc2b48e5f0ad6 0x400685d30212) (w 0x140128306801b 0x660068011802a 0x16041b0838906fd 0x14006801900c2)) (q (w 0x6cc04e400d802a 0x15345c185b30372 0x8e41d483a10dce 0x25c2b881fb1542) (w 0xf140278013003e 0x540008221004a 0x5471f8005001a 0x1fec0074013801a)))) (q (q (q (w 0x40028015009e 0x3e00680130042 0x843a340118022 0x3400783f50022) (w 0xa006c005002a 0x3400083c50012 0x84434a81d08007 0x261fa8005002a)) (q (w 0x191424c40038006 0x12bc08284770656 0x1400080151c7e 0x2a001c003001a) (w 0xc00686ff012a 0x1f3408b40038012 0x7c420c813a8013 0xbc0c580cf0017))) (q (q (w 0xc051801500be 0x64c003400d8002 0x11ac4dc800781c6 0x28c056801501c2) (w 0x3e2c080010176 0xfc5a68007033d 0xb42c0800f030e 0x1400a80ad0176)) (q (w 0x3400080030146 0x1ec5da8064800f 0x38408180e30532 0xc05180150312) (w 0x6540ad400f8002 0x14143a382a1022e 0x54003800f030e 0x340008003000a)))))) (q (q (q (w 0x2629a8008800f 0x1e0018037000d 0xb430280dd0035 0x40bb80a3015a) (w 0x62c02c802a801b 0x4051805f005e 0x4400481868023 0x14006800f1c7e)) (q (w 0x1c00a80010006 0x58c5a6801a800f 0x16040178431030e 0x40518015015a) (w 0x5400581348013 0x391409340018002 0x240008079002e 0x140018007004a))) (w 0x15e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h76 h79 h80 h94 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2543183 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4034,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2109,(R Z3121 u123 123)⟩,⟨⟨(R u79 Z331 79),Z4143,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1343,Z2281,Z3577⟩,⟨Z628,(R u126 (R u94 Z1545 94) 126),Z2513,Z3774⟩,⟨Z926,Z1898,(R u127 (R u119 Z2843 119) 127),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1191 56),(R u98 Z2157 98),Z3317⟩,⟨(R u1 Z414 1),Z1394,Z2331,Z3620⟩,⟨Z669,(R u34 Z1716 34),Z2604,Z3829⟩,⟨Z967,(R u98 Z1943 98),(R u56 (R Z2884 u55 55) 56),Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4077,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,(R Z2218 u111 111),Z3399⟩,⟨Z471,Z1424,(R u126 Z2369 126),Z3683⟩,⟨Z788,Z1766,(R u56 Z2654 56),Z3864⟩,⟨Z1023,(R u39 Z2013 39),(R Z2963 u125 125),Z3986⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,Z1282,Z2240,Z3506⟩,⟨(R u79 Z557 79),(R u94 Z1479 94),Z2453,Z3737⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z1070,Z2065,Z3071,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4040,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u119 Z1162 119),(R Z2115 u97 97),(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨(R Z349 u103 103),Z4149,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3591⟩,⟨(R u79 Z645 79),Z1623,(R Z2539 u97 97),Z3791⟩,⟨Z937,Z1905,(R u56 Z2870 56),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1202 56),Z2172,Z3325⟩,⟨(R u1 Z423 1),Z1399,Z2342,Z3637⟩,⟨Z678,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z2932,Z3952⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4087,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,Z2223,Z3437⟩,⟨Z515,Z1433,(R u126 Z2375 126),Z3697⟩,⟨Z792,Z1792,Z2671,Z3880⟩,⟨Z1037,(R u56 (R u39 Z2017 39) 56),Z2969,Z3995⟩⟩,⟨⟨⟨Z282,Z4127,Z282,Z282⟩,(R u18 Z1290 18),Z2249,Z3524⟩,⟨Z572,(R u94 Z1527 94),Z2459,Z3745⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),(R u119 Z2738 119),Z3908⟩,⟨(R u18 Z1077 18),Z2080,Z3091,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u119 Z1174 119),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,Z1375,Z2309,Z3596⟩,⟨Z653,(R (R Z1630 u30 30) u31 31),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z949,(R u34 Z1917 34),(R u56 Z2875 56),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z146,Z4068,Z146,Z146⟩,Z1214,(R Z2191 u59 59),Z3333⟩,⟨(R u65 Z434 65),Z1403,Z2357,Z3649⟩,⟨(R Z719 u80 80),(R u98 Z1742 98),(R u119 Z2627 119),Z3847⟩,⟨(R u82 Z1000 82),(R u39 Z1973 39),(R (R Z2938 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,Z2228,Z3456⟩,⟨Z522,(R Z1446 u76 76),(R u63 (R u39 Z2390 39) 63),Z3719⟩,⟨Z796,Z1799,(R Z2696 u120 120),Z3884⟩,⟨Z1044,(R u56 Z2025 56),(R u126 Z2992 126),Z3999⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4133,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1316 82),Z2255,Z3540⟩,⟨Z584,(R u126 (R u94 Z1533 94) 126),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3760⟩,⟨(R u82 Z909 82),Z1852,Z2753,Z3913⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2089,(R Z3096 u59 59),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u56 Z1186 56),(R u98 Z2145 98),(R u63 Z3271 63)⟩,⟨(R Z403 u80 80),(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨Z961,(R u98 Z1936 98),(R u56 Z2879 56),Z3942⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4072,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1230 u120 120),Z2200,Z3341⟩,⟨(R u65 Z449 65),Z1412,(R u126 Z2363 126),Z3665⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u39 Z1752 39),(R Z2644 u123 123),Z3858⟩,⟨(R u82 Z1010 82),(R (R u39 Z1982 39) u55 55),Z2958,Z3982⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4117,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2233,Z3493⟩,⟨(R u79 Z551 79),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2435,Z3725⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z2710,Z3896⟩,⟨Z1058,Z2055,(R u126 Z2998 126),Z4006⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4138,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1329 82),(R Z2271 u76 76),Z3560⟩,⟨Z624,(R u126 (R u94 Z1539 94) 126),Z2488,Z3764⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1868 39),(R Z2778 u62 62),(R Z3920 u76 76)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2096,Z3117,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4035,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1344,Z2285,Z3578⟩,⟨Z637,(R u126 (R u94 Z1546 94) 126),Z2525,Z3784⟩,⟨Z934,(R (R Z1899 u97 97) u103 103),(R u127 (R u119 Z2847 119) 127),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1192 56),(R u98 Z2158 98),Z3318⟩,⟨(R u1 Z417 1),Z1395,Z2333,Z3632⟩,⟨Z671,(R u34 Z1720 34),Z2610,Z3830⟩,⟨Z970,(R u98 Z1944 98),Z2912,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,(R (R Z2219 u111 111) u123 123),Z3410⟩,⟨Z472,Z1425,Z2370,Z3684⟩,⟨Z789,Z1770,Z2656,Z3866⟩,⟨Z1025,(R u56 (R u39 Z2014 39) 56),(R (R Z2964 u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨Z262,Z4124,Z262,Z262⟩,Z1285,Z2241,Z3517⟩,⟨Z558,(R u94 Z1481 94),Z2456,Z3738⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R u119 Z2727 119),Z3903⟩,⟨Z1072,Z2067,Z3085,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4041,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u119 Z1165 119),Z2117,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3593⟩,⟨(R u79 Z646 79),Z1626,(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨Z938,(R u34 Z1906 34),(R u56 Z2871 56),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,Z2174,Z3327⟩,⟨(R u1 Z424 1),Z1400,Z2344,Z3639⟩,⟨(R Z694 u30 30),(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u18 Z985 18),(R u39 Z1959 39),(R (R Z2933 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1254,Z2224,Z3445⟩,⟨Z516,Z1438,Z2377,Z3706⟩,⟨Z793,(R (R Z1793 u97 97) u103 103),Z2681,Z3881⟩,⟨Z1038,(R u56 (R u39 Z2019 39) 56),Z2975,Z3996⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4128,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1296 18),Z2250,Z3536⟩,⟨Z573,(R u94 Z1528 94),Z2460,Z3749⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R u119 Z2739 119),Z3909⟩,⟨(R u18 Z1082 18),Z2083,(R Z3092 u59 59),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1176 u95 95),(R u34 Z2126 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z400 u80 80),Z4159,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1381,Z2320,Z3613⟩,⟨(R u79 Z656 79),(R Z1631 u31 31),(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨Z951,(R u34 Z1922 34),(R u56 Z2876 56),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,Z1216,(R Z2193 u59 59),Z3335⟩,⟨(R u65 Z443 65),Z1404,(R u126 Z2358 126),Z3651⟩,⟨(R u79 Z761 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u119 Z2632 119),Z3848⟩,⟨(R u82 Z1007 82),(R u39 Z1976 39),Z2946,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4114,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1264,Z2229,Z3458⟩,⟨Z528,Z1447,(R u63 Z2394 63),Z3721⟩,⟨Z797,(R u34 Z1801 34),(R Z2699 u120 120),Z3885⟩,⟨Z1046,(R u56 Z2028 56),Z2994,Z4000⟩⟩,⟨⟨⟨Z306,Z4134,Z306,Z306⟩,(R u94 (R u82 Z1319 82) 94),Z2257,Z3542⟩,⟨Z588,(R u126 (R u94 Z1535 94) 126),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3761⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),(R u56 Z2756 56),Z3915⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2091,Z3111,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u98 Z2148 98),(R u63 (R u56 Z3272 56) 63)⟩,⟨(R Z404 u80 80),(R Z1391 u123 123),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1666 1) 34),Z2594,Z3823⟩,⟨Z963,(R u98 Z1937 98),(R u56 (R Z2880 u55 55) 56),Z3943⟩⟩,⟨⟨⟨Z194,Z4073,Z194,Z194⟩,(R Z1231 u120 120),Z2205,Z3392⟩,⟨(R u65 Z450 65),Z1413,(R u126 Z2365 126),Z3671⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u39 Z1763 39),Z2647,Z3860⟩,⟨(R u82 Z1011 82),(R (R u39 Z1983 39) u55 55),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z244,Z4118,Z244,Z244⟩,Z1274,Z2235,Z3495⟩,⟨Z554,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2446,Z3726⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,(R (R Z2721 u55 55) u61 61),Z3899⟩,⟨Z1063,(R (R Z2058 u103 103) u120 120),(R u126 Z3003 126),Z4007⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4139,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u94 (R u82 Z1331 82) 94),(R Z2273 u76 76),Z3572⟩,⟨Z625,(R u94 Z1540 94),Z2499,Z3765⟩,⟨Z917,Z1877,(R u126 Z2787 126),(R Z3921 u76 76)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2102,(R (R Z3118 u123 123) u128 128),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z340 79),Z4147,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1355,Z2289,Z3579⟩,⟨Z638,(R u94 Z1547 94),(R Z2537 u97 97),Z3787⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),(R u127 (R u119 Z2850 119) 127),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1197 56),(R u98 Z2160 98),Z3319⟩,⟨(R u1 Z420 1),Z1397,Z2336,Z3633⟩,⟨Z675,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z2920,Z3950⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4083,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,(R (R Z2221 u111 111) u123 123),Z3432⟩,⟨(R (R Z509 u66 66) u76 76),Z1427,(R u126 Z2371 126),Z3686⟩,⟨Z790,Z1780,(R u56 Z2664 56),Z3868⟩,⟨Z1027,(R u39 Z2015 39),Z2965,Z3988⟩⟩,⟨⟨⟨Z275,Z4125,Z275,Z275⟩,Z1286,Z2242,Z3519⟩,⟨(R Z562 u76 76),Z1490,Z2457,Z3739⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R u119 Z2729 119),Z3904⟩,⟨Z1074,Z2076,Z3086,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,(R u34 Z2119 34),(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z377,Z4153,Z377,Z377⟩,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3594⟩,⟨(R u79 Z647 79),(R (R Z1628 u30 30) u31 31),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z941,(R u34 Z1910 34),(R u56 Z2872 56),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1211,Z2179,Z3328⟩,⟨(R u1 Z426 1),Z1401,(R Z2354 u62 62),Z3641⟩,⟨(R Z695 u30 30),(R u98 Z1739 98),(R u119 Z2621 119),Z3837⟩,⟨(R u82 Z997 82),(R u39 Z1962 39),(R (R Z2934 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4093,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,Z2226,Z3451⟩,⟨Z520,(R Z1441 u76 76),(R u63 Z2385 63),Z3716⟩,⟨Z794,(R (R Z1794 u97 97) u103 103),Z2682,Z3882⟩,⟨Z1039,(R u39 Z2020 39),(R Z2990 u62 62),Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1297 18),Z2252,Z3538⟩,⟨Z575,(R u94 Z1529 94),Z2472,Z3756⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),(R u119 Z2742 119),Z3911⟩,⟨(R u18 Z1083 18),Z2086,(R Z3093 u59 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u34 Z2128 34),(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R Z401 u80 80),Z4160,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3614⟩,⟨(R u79 Z657 79),(R u94 Z1643 94),(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨Z952,Z1929,(R u56 Z2877 56),(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z173,Z4070,Z173,Z173⟩,Z1222,(R Z2195 u59 59),Z3337⟩,⟨(R u65 Z446 65),Z1406,Z2359,Z3652⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1746,(R u119 Z2633 119),Z3849⟩,⟨(R u82 Z1008 82),(R (R u39 Z1979 39) u55 55),Z2947,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4115,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2230,Z3488⟩,⟨Z532,Z1464,(R u63 (R u39 Z2396 39) 63),Z3722⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),Z2700,Z3886⟩,⟨Z1048,(R u56 Z2031 56),Z2995,Z4004⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4135,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1323 82),Z2261,Z3543⟩,⟨Z590,(R u126 (R u94 Z1536 94) 126),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3762⟩,⟨(R u82 Z912 82),(R u39 Z1866 39),(R u56 Z2757 56),Z3916⟩,⟨(R u82 Z1114 82),Z2093,Z3112,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4054,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1189 56),(R u98 Z2151 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨(R Z405 u80 80),(R (R Z1392 u95 95) u123 123),Z2329,Z3618⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2597,Z3826⟩,⟨Z964,(R u98 Z1938 98),(R u56 (R Z2882 u55 55) 56),Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4074,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,Z2211,Z3395⟩,⟨(R u65 Z452 65),Z1414,(R u126 Z2367 126),Z3680⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z1764 39),(R u56 Z2652 56),Z3861⟩,⟨(R u82 Z1012 82),(R (R u39 Z1984 39) u55 55),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z249,Z4119,Z249,Z249⟩,Z1277,Z2236,Z3496⟩,⟨(R u79 Z555 79),(R (R Z1473 u31 31) u61 61),Z2448,Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨Z1064,(R (R Z2060 u103 103) u120 120),(R u126 Z3004 126),Z4008⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4141,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u94 (R u82 Z1332 82) 94),(R Z2275 u76 76),Z3574⟩,⟨Z626,(R u126 (R u94 Z1541 94) 126),Z2511,Z3769⟩,⟨Z922,Z1886,(R u126 Z2788 126),(R Z3922 u76 76)⟩,⟨Z1129,Z2103,(R (R Z3119 u123 123) u128 128),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),(R u126 Z3220 126)⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3589⟩,⟨(R Z639 u15 15),Z1606,(R Z2538 u97 97),Z3789⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R (R u119 (R Z2855 u103 103) 119) u120 120),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1200 56),Z2170,Z3321⟩,⟨(R u1 Z421 1),Z1398,Z2338,Z3635⟩,⟨Z676,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),Z2922,Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4085,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3434⟩,⟨Z512,Z1429,(R u126 Z2374 126),Z3688⟩,⟨Z791,Z1781,(R u56 Z2665 56),Z3875⟩,⟨Z1032,(R u39 Z2016 39),Z2968,Z3989⟩⟩,⟨⟨⟨Z276,Z4126,Z276,Z276⟩,Z1288,Z2247,Z3521⟩,⟨Z571,(R (R Z1499 u95 95) u125 125),Z2458,Z3741⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),Z2732,Z3907⟩,⟨Z1076,Z2077,Z3087,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4043,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u119 Z1171 119),(R u34 Z2122 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z378,Z4155,Z378,Z378⟩,Z1370,Z2307,Z3595⟩,⟨(R u79 Z648 79),(R (R Z1629 u30 30) u31 31),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨Z948,(R u34 Z1916 34),(R u56 Z2873 56),(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,Z1213,Z2185,Z3331⟩,⟨Z429,Z1402,Z2356,Z3644⟩,⟨(R u94 Z717 94),(R u98 Z1740 98),(R u119 Z2626 119),Z3842⟩,⟨(R u82 Z998 82),(R u39 Z1965 39),(R (R Z2935 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4097,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1260,Z2227,Z3452⟩,⟨Z521,(R Z1444 u76 76),(R u63 Z2388 63),Z3718⟩,⟨Z795,(R (R Z1795 u97 97) u103 103),Z2693,Z3883⟩,⟨Z1043,(R u56 (R u39 Z2021 39) 56),(R Z2991 u62 62),Z3998⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,(R u18 Z1303 18),Z2254,Z3539⟩,⟨Z579,(R u126 (R u94 Z1530 94) 126),(R (R Z2482 u111 111) u128 128),Z3758⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R Z2751 u125 125),Z3912⟩,⟨(R u18 Z1089 18),Z2088,(R Z3094 u59 59),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1185,(R u34 Z2134 34),(R u63 Z3270 63)⟩,⟨⟨Z402,Z4165,Z402,Z402⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u79 Z658 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z960,(R u98 Z1932 98),(R u56 Z2878 56),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,Z1225,(R Z2196 u59 59),Z3339⟩,⟨(R u65 Z447 65),Z1407,(R u126 Z2361 126),Z3661⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u39 Z1751 39),(R u119 Z2639 119),Z3854⟩,⟨(R u82 Z1009 82),(R (R u39 Z1981 39) u55 55),Z2948,Z3981⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,Z2232,Z3491⟩,⟨(R u79 Z550 79),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3724⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2706,(R Z3895 u76 76)⟩,⟨Z1051,Z2052,(R u126 Z2997 126),Z4005⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4136,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u94 (R u82 Z1325 82) 94),Z2266,Z3553⟩,⟨Z618,(R u94 Z1538 94),(R (R Z2487 u80 80) u128 128),Z3763⟩,⟨(R u82 Z914 82),(R u39 Z1867 39),(R u56 Z2769 56),(R Z3918 u76 76)⟩,⟨(R u82 Z1115 82),Z2094,Z3113,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4055,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u98 Z2154 98),(R u63 Z3274 63)⟩,⟨Z406,(R (R Z1393 u95 95) u123 123),Z2330,Z3619⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2598,Z3828⟩,⟨Z966,(R u98 Z1942 98),(R u56 (R Z2883 u55 55) 56),Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4076,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨Z460,Z1421,Z2368,Z3682⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z1765 39),(R u56 Z2653 56),Z3862⟩,⟨Z1021,Z2011,(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z255,Z4121,Z255,Z255⟩,Z1280,Z2239,Z3500⟩,⟨(R u79 Z556 79),(R u94 Z1478 94),Z2450,Z3735⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z1069,Z2064,Z3015,Z4011⟩⟩,⟨⟨⟨Z329,Z4142,Z329,Z329⟩,Z1341,Z2276,Z3575⟩,⟨Z627,(R u126 (R u94 Z1542 94) 126),Z2512,Z3773⟩,⟨Z924,Z1887,(R Z2802 u120 120),(R Z3923 u76 76)⟩,⟨Z1141,Z2106,(R (R Z3120 u123 123) u128 128),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
