import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2260842 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101716906541208) (lf 138554908639444) (lf 983098)) (node (lf 12013723795) (lf 14832771277) (lf 3326251) (lf 12013723795)) (node (lf 1843357) (lf 12617996333166656798742) (lf 3424627) (lf 1843357)) (node (lf 26941189349415) (lf 893029) (lf 10469810204) (lf 26941189349415))) (node (node (lf 1122313) (lf 16980091061) (lf 139104664527037) (lf 15704342614)) (node (lf 30238650327047) (lf 53331750412305) (lf 3473723) (lf 30238650327047)) (node (lf 1417385) (lf 123159866572952) (lf 3359103) (lf 1417385)) (node (lf 11879702701) (lf 16175145161) (lf 131951999451166) (lf 11879702701))) (node (node (lf 17043571204107) (lf 1745101) (lf 3187075) (lf 131957099724906)) (node (lf 32437539397651) (lf 132505178546321) (lf 3539279) (lf 32437539397651)) (node (lf 1384489) (lf 12839492372788570325020) (lf 113259361976336) (lf 1384489)) (node (lf 32439284424723) (lf 68727060930605) (lf 983075) (lf 32439284424723))) (node (node (lf 113811198697607) (lf 14564335817) (lf 3490073) (lf 113811198697607)) (node (lf 1288046537603203086) (lf 7852499029) (lf 3162467) (lf 1288046537603203086)) (node (lf 58827831894059) (lf 6376054863) (lf 10201251864) (lf 58827831894059)) (node (lf 9002857885867424759956) (lf 132506990739664) (lf 704566) (lf 9002857885867424759956)))) (node (node (node (lf 1204363) (lf 1414163272303001626) (lf 13872528070710125199448) (lf 15033172035)) (node (lf 14161436819) (lf 12322848423588720623630) (lf 3457327) (lf 14161436819)) (node (lf 1843345) (lf 53332287348761) (lf 3252619) (lf 1843345)) (node (lf 1360113478899384334) (lf 1941733) (lf 10469965852) (lf 1360113478899384334))) (node (node (lf 900803498022609030) (lf 139100905971869) (lf 139104597278908) (lf 15033213024)) (node (lf 87421443301523) (lf 62128917192721) (lf 3350935) (lf 87421443301523)) (node (lf 1876141) (lf 14161633435) (lf 3473791) (lf 1876141)) (node (lf 16174686383) (lf 59930565173323) (lf 442403) (lf 16174686383))) (node (node (lf 43433863553039) (lf 47834058006599) (lf 3326211) (lf 138554572243056)) (node (lf 10537361547) (lf 8855446076609772716176) (lf 3359063) (lf 10537361547)) (node (lf 11879653543) (lf 15101304989) (lf 15369109520) (lf 11879653543)) (node (lf 12013813906) (lf 132507057873069) (lf 11677491246) (lf 12013813906))) (node (node (lf 7600842263877932630150) (lf 1663051) (lf 3473695) (lf 7600842263877932630150)) (node (lf 10551960965571011592206) (lf 14832836821) (lf 3211625) (lf 10551960965571011592206)) (node (lf 783720904639398026) (lf 53332555800657) (lf 131951596797976) (lf 783720904639398026)) (node (lf 1396146124410372118) (lf 7852548179) (lf 15704342582) (lf 1396146124410372118)))) (node (node (node (lf 2617368583) (lf 33539064504349) (lf 2072701) (lf 13825253454)) (node (lf 117108257235091) (lf 114363102478534) (lf 3408183) (lf 117108257235091)) (node (lf 417827) (lf 66526963769417) (lf 3449251) (lf 417827)) (node (lf 96768768688294) (lf 15637995687) (lf 10603642910) (lf 96768768688294))) (node (node (lf 80396297311661228071944203) (lf 12617973936) (lf 25636634718) (lf 15033368672)) (node (lf 86871620378758) (lf 132505178595529) (lf 3227973) (lf 86871620378758)) (node (lf 30239724216359) (lf 120960373571738) (lf 85771570872336) (lf 30239724216359)) (node (lf 16174686377) (lf 130307900137643) (lf 704547) (lf 16174686377))) (node (node (lf 43432789794823) (lf 113263121064070) (lf 3482023) (lf 43432789794823)) (node (lf 1286173) (lf 12470386349580669698066) (lf 3244381) (lf 1286173)) (node (lf 12416589993) (lf 14832738461) (lf 138548129792016) (lf 12416589993)) (node (lf 4094107701) (lf 139104396091565) (lf 11677769774) (lf 4094107701))) (node (node (lf 10035389090457605750792) (lf 129206509478091) (lf 3195173) (lf 10035389090457605750792)) (node (lf 10671562897) (lf 52232775721043) (lf 3506539) (lf 10671562897)) (node (lf 4094042157) (lf 12987084341976450662480) (lf 10469269532) (lf 4094042157)) (node (lf 31339772715033) (lf 203417436438578) (lf 548922) (lf 31339772715033)))) (node (node (node (lf 11208351879) (lf 68723570860061) (lf 14020102025498824900668) (lf 138552290541646)) (node (lf 47830836387863) (lf 1712209) (lf 3309881) (lf 47830836387863)) (node (lf 1466531) (lf 123709622395033) (lf 3375485) (lf 1466531)) (node (lf 1450033) (lf 1908841) (lf 123155906297886) (lf 1450033))) (node (node (lf 11476885643) (lf 811075) (lf 8658034801) (lf 16108003440)) (node (lf 1269787) (lf 132505178595473) (lf 3359055) (lf 1269787)) (node (lf 11745435815) (lf 53332555767837) (lf 95667175669776) (lf 11745435815)) (node (lf 1466419) (lf 129207784521898) (lf 15704342563) (lf 1466419))) (node (node (lf 113810124955787) (lf 7047159881) (lf 3391755) (lf 113810124955787)) (node (lf 51131384569877) (lf 6241820755) (lf 3440993) (lf 51131384569877)) (node (lf 1400875) (lf 9298167940976408625308) (lf 95667712540696) (lf 1400875)) (node (lf 12685058227) (lf 13577380161132188794928) (lf 138550143057966) (lf 12685058227))) (node (node (lf 5570224147) (lf 1053955576194228362) (lf 3211559) (lf 5570224147)) (node (lf 1843359) (lf 52232641470487) (lf 3457393) (lf 1843359)) (node (lf 12685025453) (lf 13060772240729089523746) (lf 10469531676) (lf 12685025453)) (node (lf 11511025036863824265240) (lf 8121131093) (lf 827450) (lf 11511025036863824265240))))) (node (node (node (node (lf 1138823) (lf 33539064487963) (lf 138554908639412) (lf 16912449594)) (node (lf 14161207443) (lf 15906513101) (lf 3359023) (lf 14161207443)) (node (lf 1253521) (lf 12617996332616565440534) (lf 3473779) (lf 1253521)) (node (lf 25841409253391) (lf 958565) (lf 15369207836) (lf 25841409253391))) (node (node (lf 22541666230281) (lf 12684992669) (lf 139104127525053) (lf 16107044950)) (node (lf 47830836371463) (lf 62127843434513) (lf 3506491) (lf 47830836371463)) (node (lf 1482921) (lf 1008925627771322520) (lf 3383707) (lf 1482921)) (node (lf 11879702697) (lf 16175145129) (lf 10604183582) (lf 11879702697))) (node (node (lf 17043571204103) (lf 1876173) (lf 3195139) (lf 15704457322)) (node (lf 32437539397643) (lf 132506252353681) (lf 3162451) (lf 32437539397643)) (node (lf 3825541159) (lf 15101305045) (lf 9664380944) (lf 3825541159)) (node (lf 3959873587) (lf 110016382146554406048989228) (lf 1335416) (lf 3959873587))) (node (node (lf 113811198828687) (lf 15638077641) (lf 3359007) (lf 113811198828687)) (node (lf 1288081172555055126) (lf 14564368595) (lf 3309923) (lf 1288081172555055126)) (node (lf 58827026554891) (lf 6376054815) (lf 123155503644696) (lf 58827026554891)) (node (lf 1396146674501828646) (lf 132506990739632) (lf 15033172022) (lf 1396146674501828646)))) (node (node (node (lf 1335435) (lf 1414163272302936090) (lf 13872528070710125199416) (lf 983107)) (node (lf 7748434236364146507923) (lf 12322848423588720590862) (lf 3506479) (lf 7748434236364146507923)) (node (lf 1008893188419813520) (lf 66526426882073) (lf 3375481) (lf 1008893188419813520)) (node (lf 1360112928808026126) (lf 2007269) (lf 138548935098396) (lf 1360112928808026126))) (node (node (lf 1812062219) (lf 139100905906333) (lf 139104060407996) (lf 15369764960)) (node (lf 87421443301511) (lf 123709085573325) (lf 3547567) (lf 87421443301511)) (node (lf 1876149) (lf 14765670602) (lf 3506559) (lf 1876149)) (node (lf 132503030849681) (lf 1630362445917470762) (lf 1335350) (lf 132503030849681))) (node (node (lf 25840603750411) (lf 12027628456416746422278) (lf 3350935) (lf 16912449656)) (node (lf 10671579283) (lf 1728595) (lf 3424599) (lf 10671579283)) (node (lf 12416524455) (lf 16980353237) (lf 128652524994576) (lf 12416524455)) (node (lf 1482805) (lf 139104127639757) (lf 113261375242286) (lf 1482805))) (node (node (lf 1187857) (lf 43435877294091) (lf 3490079) (lf 1187857)) (node (lf 10671579279) (lf 16443449557) (lf 3309929) (lf 10671579279)) (node (lf 1053936882281627786) (lf 106390194929471084095537232) (lf 10201530392) (lf 1053936882281627786)) (node (lf 1515577) (lf 7852417075) (lf 16107044918) (lf 1515577)))) (node (node (node (lf 4764852231) (lf 68723570860085) (lf 68727329366077) (lf 128656685744206)) (node (lf 1237015) (lf 114363102478478) (lf 3424567) (lf 1237015)) (node (lf 811043) (lf 53332287234073) (lf 3539321) (lf 811043)) (node (lf 96768768688270) (lf 1859783) (lf 10603675678) (lf 96768768688270))) (node (node (lf 10403045515) (lf 581699) (lf 8658067577) (lf 138553498501216)) (node (lf 1253401) (lf 114912858284177) (lf 3293509) (lf 1253401)) (node (lf 30239724199943) (lf 14094516378) (lf 86871082516496) (lf 30239724199943)) (node (lf 132503030800529) (lf 129758144512202) (lf 1335382) (lf 132503030800529))) (node (node (lf 43433863667727) (lf 1646665) (lf 3514795) (lf 43433863667727)) (node (lf 33537051025429) (lf 14295916691) (lf 3318163) (lf 33537051025429)) (node (lf 15637815465) (lf 16980353181) (lf 85772107743256) (lf 15637815465)) (node (lf 7852204085) (lf 8855504637150434525356) (lf 15369355310) (lf 7852204085))) (node (node (lf 14027202705) (lf 15772262603) (lf 3260709) (lf 14027202705)) (node (lf 1302681) (lf 48934106587159) (lf 3309933) (lf 1302681)) (node (lf 11879686315) (lf 12987084341976316444752) (lf 10940022812) (lf 11879686315)) (node (lf 66524279136297) (lf 203416228479026) (lf 13825065018) (lf 66524279136297)))) (node (node (node (lf 13355835527) (lf 68723570810909) (lf 14020102025498824769596) (lf 15033172054)) (node (lf 30238247673863) (lf 53331750412365) (lf 3359035) (lf 30238247673863)) (node (lf 1859747) (lf 123159866671304) (lf 3391869) (lf 1859747)) (node (lf 26941189365777) (lf 66528037642313) (lf 10604027934) (lf 26941189365777))) (node (node (lf 13624369291) (lf 11953940565911115726914) (lf 8658034785) (lf 983141)) (node (lf 17044376608787) (lf 132506252353741) (lf 3440975) (lf 17044376608787)) (node (lf 11342766215) (lf 68725987057741) (lf 9664118800) (lf 11342766215)) (node (lf 32439284441139) (lf 1941613) (lf 15704809578) (lf 32439284441139))) (node (node (lf 113811198697611) (lf 14027399367) (lf 3457297) (lf 113811198697611)) (node (lf 12684861595) (lf 7852433491) (lf 3490145) (lf 12684861595)) (node (lf 32438747504683) (lf 6510338135) (lf 10200989720) (lf 32438747504683)) (node (lf 16443154611) (lf 13577380161131920359472) (lf 475190) (lf 16443154611))) (node (node (lf 5570453523) (lf 6241787981) (lf 3309863) (lf 5570453523)) (node (lf 10537345169) (lf 12617996333166656897094) (lf 3482023) (lf 10537345169)) (node (lf 15906250925) (lf 128658163130530) (lf 113260167282716) (lf 15906250925)) (node (lf 11511308765289616048152) (lf 8121131061) (lf 1876026) (lf 11511308765289616048152))))) (node (node (node (node (lf 1204359) (lf 33539064422427) (lf 134705476960436) (lf 13825065027)) (node (lf 12013756563) (lf 15906611405) (lf 3408175) (lf 12013756563)) (node (lf 15100747921) (lf 1777753) (lf 3539315) (lf 15100747921)) (node (lf 1360113478899417126) (lf 1876195) (lf 128653330300956) (lf 1360113478899417126))) (node (node (lf 40133852274697) (lf 16980091053) (lf 139104597410012) (lf 983126)) (node (lf 47832447049751) (lf 53331750395921) (lf 3522875) (lf 47832447049751)) (node (lf 1876137) (lf 14832787659) (lf 3408255) (lf 1876137)) (node (lf 132503030849705) (lf 132506789159081) (lf 138549069316126) (lf 132503030849705))) (node (node (lf 25840603766799) (lf 125358554317000) (lf 3219847) (lf 138554169589866)) (node (lf 32437673615379) (lf 8265082710607389065360) (lf 3293523) (lf 32437673615379)) (node (lf 3825606697) (lf 15101305037) (lf 123154966773776) (lf 3825606697)) (node (lf 3691405331) (lf 139104396091627) (lf 16912769148) (lf 3691405331))) (node (node (lf 6420178585566483398790) (lf 15638143177) (lf 3408159) (lf 6420178585566483398790)) (node (lf 1288081172555055118) (lf 14832804051) (lf 3342691) (lf 1288081172555055118)) (node (lf 90068884478223274941366282) (lf 6375989279) (lf 15369175064) (lf 90068884478223274941366282)) (node (lf 1396146674501828630) (lf 132506990543024) (lf 827446) (lf 1396146674501828630)))) (node (node (node (lf 1335443) (lf 1414162721943142426) (lf 13872528070710125068344) (lf 13825130574)) (node (lf 29139004497941) (lf 114912858300615) (lf 3522863) (lf 29139004497941)) (node (lf 319523) (lf 66526963769429) (lf 3408249) (lf 319523)) (node (lf 97318524477583) (lf 1908935) (lf 10940039198) (lf 97318524477583))) (node (node (lf 5033385995) (lf 1548473) (lf 1139544861982818492) (lf 128657893703776)) (node (lf 86871620378770) (lf 132505178595533) (lf 3178821) (lf 86871620378770)) (node (lf 1026919682631073954) (lf 14765670554) (lf 3539327) (lf 1026919682631073954)) (node (lf 16174686381) (lf 1630362445917274154) (lf 1335354) (lf 16174686381))) (node (node (lf 43432789794827) (lf 13893181639) (lf 3416479) (lf 43432789794827)) (node (lf 10671579275) (lf 5839167571) (lf 3490135) (lf 10671579275)) (node (lf 11342766217) (lf 14832803997) (lf 131951059927056) (lf 11342766217)) (node (lf 3825639475) (lf 139104127639725) (lf 11677646894) (lf 3825639475))) (node (node (lf 26939175837705) (lf 58829040082955) (lf 3522847) (lf 26939175837705)) (node (lf 87421510402190) (lf 16443482325) (lf 3391851) (lf 87421510402190)) (node (lf 4094009387) (lf 12987084341976450695256) (lf 138548666662936) (lf 4094009387)) (node (lf 31339772813337) (lf 203417436569682) (lf 983094) (lf 31339772813337)))) (node (node (node (lf 4764917767) (lf 33539064438813) (lf 68726792364093) (lf 131955220676686)) (node (lf 30238247673875) (lf 114363102445710) (lf 3506487) (lf 30238247673875)) (node (lf 1368227) (lf 66526963769369) (lf 3187075) (lf 1368227)) (node (lf 96768768655502) (lf 1630375) (lf 113260301500446) (lf 96768768655502))) (node (node (lf 11476787339) (lf 614467) (lf 8658067569) (lf 15704342629)) (node (lf 10330573028832560988180) (lf 132506252353743) (lf 3342661) (lf 10330573028832560988180)) (node (lf 10846892702916925472774) (lf 1810525) (lf 9663963152) (lf 10846892702916925472774)) (node (lf 16174686353) (lf 129758144512170) (lf 15033172003) (lf 16174686353))) (node (node (lf 113810124972175) (lf 7047028807) (lf 3547567) (lf 113810124972175)) (node (lf 51129237069845) (lf 14228807826) (lf 3375457) (lf 51129237069845)) (node (lf 15637881001) (lf 139103322218709) (lf 86871619387416) (lf 15637881001)) (node (lf 7852236853) (lf 1974385) (lf 131953073193006) (lf 7852236853))) (node (node (lf 1204243) (lf 15772278987) (lf 3309861) (lf 1204243)) (node (lf 15100797081) (lf 52232775720983) (lf 3285391) (lf 15100797081)) (node (lf 12684992683) (lf 123709823844560) (lf 10469425180) (lf 12684992683)) (node (lf 66524279136281) (lf 2007157) (lf 704570) (lf 66524279136281)))) (node (node (node (lf 13355901063) (lf 68723570745373) (lf 14020102025498287898684) (lf 827478)) (node (lf 47832447000599) (lf 53331750412361) (lf 3391803) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 123159866671256) (lf 3416479) (lf 10773348927599370633250)) (node (lf 26941189333009) (lf 66528037642281) (lf 15369224222) (lf 26941189333009))) (node (node (lf 13624500363) (lf 1679561) (lf 8657969249) (lf 1876088)) (node (lf 17044376608779) (lf 132505178579089) (lf 3457359) (lf 17044376608779)) (node (lf 11745419399) (lf 53332555702301) (lf 9664151568) (lf 11745419399)) (node (lf 3691421747) (lf 68727060930667) (lf 16107044899) (lf 3691421747))) (node (node (lf 96217938911367) (lf 14564270279) (lf 3293463) (lf 96217938911367)) (node (lf 1302559) (lf 5704933397) (lf 3514795) (lf 1302559)) (node (lf 58827026571307) (lf 6510338127) (lf 10201022488) (lf 58827026571307)) (node (lf 16443187381) (lf 132507057856721) (lf 548918) (lf 16443187381))) (node (node (lf 10403094675) (lf 14832738507) (lf 3162411) (lf 10403094675)) (node (lf 1286297) (lf 12617996333166656897046) (lf 3359091) (lf 1286297)) (node (lf 15906349229) (lf 827491) (lf 10469687324) (lf 15906349229)) (node (lf 12416622745) (lf 112434676557187076642734132) (lf 15704342586) (lf 12416622745))))) (node (node (node (node (lf 1335431) (lf 1414163272303001642) (lf 66528306077785) (lf 704579)) (node (lf 14161240211) (lf 1695823) (lf 3440943) (lf 14161240211)) (node (lf 1843353) (lf 66526963769431) (lf 3342709) (lf 1843353)) (node (lf 1360113478899417102) (lf 1908965) (lf 131951865233436) (lf 1360113478899417102))) (node (node (lf 756688309946753158) (lf 16980091037) (lf 139104597409980) (lf 16912449622)) (node (lf 84023517438318590189256710) (lf 53331750363153) (lf 3277117) (lf 84023517438318590189256710)) (node (lf 1482925) (lf 14832722075) (lf 3441023) (lf 1482925)) (node (lf 11879702673) (lf 1925227) (lf 11678277678) (lf 11879702673))) (node (node (lf 43432789811215) (lf 1630279) (lf 3293443) (lf 16107110512)) (node (lf 32437673615371) (lf 8855378520966094717072) (lf 3342675) (lf 32437673615371)) (node (lf 7046897705) (lf 16980386013) (lf 9664503824) (lf 7046897705)) (node (lf 12081062050) (lf 132507057873101) (lf 11677384750) (lf 12081062050))) (node (node (lf 7600770206283894702214) (lf 8560262142083443769480) (lf 3440927) (lf 7600770206283894702214)) (node (lf 1288081172555022350) (lf 16443416787) (lf 3178857) (lf 1288081172555022350)) (node (lf 90068884532266470469812234) (lf 1843297) (lf 128653061865496) (lf 90068884532266470469812234)) (node (lf 1396146674501730326) (lf 132506722107568) (lf 1876022) (lf 1396146674501730326)))) (node (node (node (lf 89070240874630) (lf 1548349) (lf 13872528070709319761976) (lf 123159127523406)) (node (lf 86321931657363) (lf 113813078204559) (lf 3359031) (lf 86321931657363)) (node (lf 352291) (lf 53332287332377) (lf 3424633) (lf 352291)) (node (lf 792729753094504590) (lf 1908903) (lf 95668115193886) (lf 792729753094504590))) (node (node (lf 5033517067) (lf 1548465) (lf 1056863) (lf 131956428636256)) (node (lf 83573018345606) (lf 123709085573321) (lf 3195205) (lf 83573018345606)) (node (lf 1368103) (lf 14765605018) (lf 83572547584016) (lf 1368103)) (node (lf 132503030833297) (lf 1630361895557480490) (lf 13825064995) (lf 132503030833297))) (node (node (lf 25840603750407) (lf 13893165191) (lf 3449251) (lf 25840603750407)) (node (lf 711654513434574986) (lf 5839151123) (lf 3539287) (lf 711654513434574986)) (node (lf 15637749927) (lf 16980353229) (lf 9664659472) (lf 15637749927)) (node (lf 4094074931) (lf 139104396091597) (lf 123156980039726) (lf 4094074931))) (node (node (lf 10035389090457605750796) (lf 13893214411) (lf 3178789) (lf 10035389090457605750796)) (node (lf 1302685) (lf 9003002018649834406036) (lf 3457387) (lf 1302685)) (node (lf 3020251149) (lf 12987084341976450695248) (lf 86871887822876) (lf 3020251149)) (node (lf 66524279136309) (lf 203417436569650) (lf 16912449590) (lf 66524279136309)))) (node (node (node (lf 13355786375) (lf 68723570860077) (lf 14020102025498824900700) (lf 13825409102)) (node (lf 30238650343447) (lf 113813011087502) (lf 3522871) (lf 30238650343447)) (node (lf 1400995) (lf 123709622493337) (lf 3219847) (lf 1400995)) (node (lf 96218677297294) (lf 127558517047462) (lf 10603905054) (lf 96218677297294))) (node (node (lf 13624270987) (lf 680003) (lf 8658067553) (lf 16107044965)) (node (lf 10330573028832560988168) (lf 123709085573265) (lf 3162439) (lf 10330573028832560988168)) (node (lf 96218610196615) (lf 68725987057749) (lf 10939924496) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 129758144315562) (lf 15033720928) (lf 8855234388183685070992))) (node (node (lf 96217938911371) (lf 7047094345) (lf 3383707) (lf 96217938911371)) (node (lf 51131384569883) (lf 1744981) (lf 3408225) (lf 51131384569883)) (node (lf 8560118009301034123400) (lf 139103322218701) (lf 10939990040) (lf 8560118009301034123400)) (node (lf 12416622771) (lf 62129722695761) (lf 11677925422) (lf 12416622771))) (node (node (lf 1812127763) (lf 13893197963) (lf 3326245) (lf 1812127763)) (node (lf 1302673) (lf 48934106488855) (lf 3375473) (lf 1302673)) (node (lf 15906218155) (lf 1859683) (lf 10469457948) (lf 15906218155)) (node (lf 66524279021593) (lf 8389599349) (lf 15033172026) (lf 66524279021593)))) (node (node (node (lf 13356032135) (lf 11658900734476825231388) (lf 139104664527069) (lf 1876054)) (node (lf 30238650327059) (lf 62128917192783) (lf 3440955) (lf 30238650327059)) (node (lf 1384611) (lf 119311240331416) (lf 3441021) (lf 1384611)) (node (lf 62125695688721) (lf 13282160193960214593576) (lf 128653464518686) (lf 62125695688721))) (node (node (lf 1171471) (lf 1745097) (lf 3162371) (lf 16913309820)) (node (lf 32437673631771) (lf 132506252353737) (lf 3490127) (lf 32437673631771)) (node (lf 783718705347707014) (lf 68725987057693) (lf 9664225296) (lf 783718705347707014)) (node (lf 3959857203) (lf 68727060930637) (lf 16107462768) (lf 3959857203))) (node (node (lf 113810124955783) (lf 15638012103) (lf 3424537) (lf 113810124955783)) (node (lf 17044242358287) (lf 6241853525) (lf 3539297) (lf 17044242358287)) (node (lf 32438747488267) (lf 6510338079) (lf 113259898847256) (lf 32438747488267)) (node (lf 16443220149) (lf 132507057660081) (lf 13825065014) (lf 16443220149))) (node (node (lf 14161191059) (lf 15906480331) (lf 3309867) (lf 14161191059)) (node (lf 1286289) (lf 12617969311018801217558) (lf 3391859) (lf 1286289)) (node (lf 1433647) (lf 860261) (lf 123155772080156) (lf 1433647)) (node (lf 12416524441) (lf 139104664330421) (lf 16107044922) (lf 12416524441))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19362a2819f0b9d 0x193e14b825b0525 0x121a231c52308c5 0x144428746518a22) (w 0x103422a85128ca7 0x144426c451388da 0x10341b886558a1e 0x196623184d48caf)) (q (w 0x196e22b85210861 0x103232ec5230a15 0x1352287c44f0a1e 0x148c290465f8a46) (w 0x198e21884d50cc3 0x148c24d466586e2 0x168415485328937 0x1986330850a8ccf))) (q (q (w 0xcaa32ec65d091d 0x148c27b466984ea 0x115423645218a42 0x19b629584308cd7) (w 0x11b421884550a59 0x122427d846888db 0x19c612382968cdf 0x61a339c2a906e1)) (q (w 0xadc14a467582c2 0x19de33780e4856f 0xf8233cc09701cd 0x147426b467b878a) (w 0x16cc00744d78a36 0x19fe22b85188cfb 0x12f2340c4dd09b5 0x137425f468389f6)))) (q (q (q (w 0x124a342c48b097f 0x19641b74687889e 0x1a2628e849c8cb3 0x1714007468b88ca) (w 0x1a3e2db800e8d1b 0x12d22d6c5ad001d 0x1a4623b823b0896 0x912293c5270861)) (q (w 0xcba1abc35706aa 0x1222349c34f04de 0x164307448988a2 0x16400746958d1e) (w 0x1a541ad85b30c1a 0xd741b0861a8d2b 0x173a34ac69506bb 0x173234bc60f00c6))) (q (q (w 0x1a5c1ad860d00c6 0x1a6615582448d2f 0x1a6e2d283630c4d 0x1a762ca83630c19) (w 0x1a741b283610b2d 0x1a7e291848e8d3b 0x79c350c4530929 0xe2c21246a388d6)) (q (w 0x144426546a58712 0x1322354c4670d4f 0x1a1c23344c98a46 0x16ae2d5800e8d57) (w 0x12ea246c4550919 0x12ee14583010d4e 0x7a2356c34f0489 0xc1c2f646af8386))))) (q (q (q (q (w 0x11aa358c5e30bc2 0x18c076446b88a6 0x114c26d836e8d67 0x1ad61a1824489b7) (w 0x1ade30f85b30259 0x109a35cc4ad0475 0x4b235dc3890716 0x11da2e2c63f0b8a)) (q (w 0xfc2225c11d0896 0xcb223bc44d09fe 0xd6c2cc46bd8106 0xd6c2fa46bf86c6) (w 0x3b2361c5f70d83 0x6a4118405780ae 0x1b1e34484908d8b 0xcb2364c1c30411))) (q (q (w 0x148c25c46cb868e 0xafc1ab44b989aa 0x1b3e21985a48d9b 0x17aa368c6ab01c1) (w 0x1b362f385ef0d9a 0x18c2369c68308d1 0x168a36ac4370866 0x18c236bc5990876)) (q (w 0x17b236cc439087a 0x124a36dc5e30876 0xd8c2e646518ca2 0xdc03246dd8b1e) (w 0x187a032c2950522 0x165236fc59d06c6 0xcaa25dc5970976 0xd8c31246e184ee)))) (q (q (q (w 0xa2c30646e38b46 0x114426584bd0602 0x39c2338469089e 0x169c00744bb8976) (w 0x186c1af8596897b 0x19bc07344cb8d7e 0x137429545a78312 0x1afe23680e68a57)) (q (w 0x1b64317843b0c8d 0x98413283e68db3 0x13e622884f88dcb 0x1b9e2e683070bad) (w 0x99e15883a104cd 0x17da374c24f0529 0x49c10046eb8386 0x144428046ed8242))) (q (q (w 0x13f2377c49f0a03 0x9f413c45238a46 0x106a13ec32d0666 0x148c27b46f187ee) (w 0x19fe33f84fc8de7 0x103a37ac65506e5 0x126c28546f78a16 0xa6414a46f9840e)) (q (w 0x1bf610c85f48df7 0x17d237fc1c30be9 0x1c06241818b02c2 0x1c0e0c5865103c5) (w 0x1c0a382c6510315 0x10fa383c1c302c2 0x423787098a2a 0x5740b1870b823a)))))) (q (q (q (q (q (w 0x58e18a840c82bb 0x13fa386c3f70b45 0xbd40f2470f8a3a 0x11342858491081a) (w 0x10bc27e84ff08ae 0x79432e840c8e23 0x1c441f882f905e2 0x3cc2b042f1885e)) (q (w 0x189c1fb862485f3 0x115c27e83ee8cbb 0x1c460b0818a89fb 0x18c407981f50ac5) (w 0x1c561fb86268e27 0x2386c70d0b49 0x2ba21fc441087e 0x147a057c0030012))) (q (q (w 0x106c0fa83150a1e 0x189c217865d0c4a 0x15f4313833f0dfa 0x178430d856101de) (w 0x5aa20dc4cb01e6 0x11060ca81970342 0x3b2287c0af01d9 0x143a28fc0cb0d7a)) (q (w 0x7d4178450f819a 0x178c31881c307ee 0xfc232ec6330bee 0x70c10346bd87ee) (w 0x1c5e226849d0dfb 0x132c079865d0ac5 0x121220dc41b06b6 0x1c6624e865d8a3a)))) (q (q (q (w 0x7921acc2e506b1 0x45c0cb471b8386 0x175a220c441022a 0x91238ec60102c2) (w 0x70c106471f8562 0x115622a84a48e43 0x1832252c24f052d 0x7d40b1472384ea)) (q (w 0x1c96077857c82c7 0x1bd40b147278432 0xec1dc46f5862a 0x9d414b47298072) (w 0x129613a84a48e57 0x1cb601a80370771 0x1cbe0e183f705e1 0x1cc6307835b0c19))) (q (q (w 0xf6a399c35d04ea 0x1cd621782a9033e 0x65239bc3c50769 0x83c2144739803e) (w 0x1cf61e284248e77 0x1cfe2f1835b0c49 0xfca3a0c1c307e5 0x1bce0e183d90de6)) (q (w 0x150c2f08623033e 0x19343794743885e 0x1d0c1ad85e30c5e 0x1b0c1c982910532) (w 0xedc1bb83bb078a 0xb2c20d842f0772 0xfca379c7330666 0x121422684ff0dd6))))) (q (q (q (q (w 0x178c317864d030e 0x1cd420383ec8e87 0x135427b84ff06e6 0x120c2428457089a) (w 0x1894311819f030e 0xac43a1835b0a86 0x9141c982910532 0x1a4c2178377070a)) (q (w 0xd2c19a83330596 0x101e20d8733065e 0x101c1d983cd02d1 0x1a5400686f302b2) (w 0x17c03180550d2e 0x106c01f80eb00b2 0x5a2203c2870e66 0x147c287800f0e72))) (q (q (w 0xb241a580f100e6 0xf341e283cb048a 0xee41d981170712 0x1ce14b829304b6) (w 0xcac078c34b0d59 0xa5c1c980728797 0x1ce399841b080e 0x1cc203c35d0e61)) (q (w 0xd6c34740738996 0x101200ec01d0cfa 0x1b440f2469585d6 0x10a2356c1f5012e) (w 0x1bce19a86d187ea 0x1354285837302c6 0x13ec2774731862a 0x10ac0ef84248e67)))) (q (q (q (w 0x5dc0bd81928e6b 0x5d40bc81928e73 0x65a3a1c7390856 0x1d1e22087458072) (w 0x1d261fa82210851 0xbe23a5c51d09d9 0x93c33e474d83ea 0x132c28f832f019a)) (q (w 0x187c0788407052e 0xa5c149825b0836 0x93c007474f880e 0x147c19780cd0ea3) (w 0xd6c2db862b01e2 0xa5c149825b0e9e 0x1d3e20384cb0836 0x16dc265851f0ea1))) (q (q (w 0x1d463a7840704ee 0x128410381c30bc5 0x5841d684ef08a2 0xf4c1ef81930b9e) (w 0x83c1dd817d02d6 0x9a420d8429084a 0x16dc3a7827704de 0xa54039862d0c56)) (q (w 0x1d4e36184070ea2 0x178a3aac2e705a9 0x13bc22884a10e42 0x64c2e78161075a) (w 0xeec1e883df02d6 0x1d3c13b82690836 0x1cc31685b7080e 0xe8c1f147578d86))))))) (q (q (q (q (q (q (w 0x1d6e09687598362 0x1d6a3aec1c305e1 0x18ac3ab842b044a 0xffc3aa832d0172) (w 0x147c3a882950ea6 0x106c26584070b6e 0x3dc265475786b6 0xa5411f87570592)) (q (w 0xd6c203826f0ea2 0x49c20242c98e9e 0x101c3a7826f07a6 0x10123abc0730c56) (w 0xac43ab842b03be 0xa543a982c9048a 0x1d3c137841b0ea2 0xb261ad862b080e))) (q (q (w 0x178c31887130eb9 0xfd4361835b0996 0x5840c985ce8ea3 0x8bc112820702d6) (w 0x113424e862d041e 0x1b0c0e181e50922 0x9dc04985e30e26 0x16dc19380ed00e6)) (q (w 0x1d3c1ad84070996 0x19323a9c41b0592 0xeec1e983d90e72 0x18bc27b8753084e) (w 0xa6415882b308ae 0x9340f28295091e 0x1b0c3a887130386 0x3c41378073085e)))) (q (q (q (w 0x178c049841b0c56 0x1d3c164832701da 0xace1ad84070996 0x3a164c3df07a5) (w 0x1892054c0ab0152 0x2ae14a82990e62 0x186c20d842f003a 0x16cc05485610bc2)) (q (w 0x132c3a7840704ee 0x7624784570566 0x147c078824d0155 0x186c20d842f003a) (w 0x2a42b085e10c3e 0x1d3c20382770b66 0x123c22b82b30996 0x17340b086fc803b))) (q (q (w 0x8bc112816b0326 0x113424e801d041e 0x188420d871b0922 0x178404986c300e6) (w 0x1d3c20382770b66 0x7d4312401d8566 0x15842f0801d0157 0x101c13b85b30152)) (q (w 0x7615984cb0e9e 0x83c054c3bb0855 0x13b424e820b075a 0x4b4164873487bf) (w 0x64c00f8137052a 0x5842e687470e86 0x16cc30f862102b2 0x4de0b185e0803f))))) (q (q (q (q (w 0x189421780f30ac2 0xeb41dd842507ea 0x82c250845109de 0x1134286861b041e) (w 0x32c007801f07be 0x101c13782770b66 0x7407680b9064e 0xacc31086c30996)) (q (w 0x106c3a7826900e6 0x4dc390873e8a3f 0x114425080f30ac2 0xeec1fa83ad09de) (w 0x143428f842b0852 0x3c00f83df089a 0x3b405c80cb064e 0x18842d986c3003a))) (q (q (w 0x9bc13b82b30c36 0x10bc203874f04d2 0x7626580730836 0x1be200fc455040d) (w 0x5842f081630386 0xd7434b842f0d82 0x7403986210c36 0xf8209bc6250996)) (q (w 0x83c09b42b38742 0xe841bd8396826f 0x188c380812f049a 0x1bd428582a908ae) (w 0x1a5c01f842f02c6 0x16cc039862106ba 0x101c02a85430c36 0xcd431284cb003a)))) (q (q (q (w 0x178420d861f01e2 0x9c13383d2864f 0x91418e8123024e 0x10a414782d3080a) (w 0xc9c197832d0856 0x15430f8073026e 0x17c00780cb0d26 0x132c00e80590b66)) (q (w 0x4de05984070836 0xe84193c12f072d 0x1b0412283d30e0e 0x10a421282d302fa) (w 0x1a5c01f8073065a 0x32c349835d003a 0xf7e203841b0996 0xe84013814d072d))) (q (q (w 0x4cc0ae414d84ce 0x120c38081870262 0x67c1b984d508ae 0xc740a686230552) (w 0xf7c19a834b01e2 0x1a5c01f841b085e 0x181c30e862106ba 0x17c00780750b62)) (q (w 0x1542a180b300b2 0xfd4265801d080e 0x186c18a813707f6 0x16cc039861f06f6) (w 0x4de31285e103ea 0xa3c12680f1065d 0x32c30f841b026e 0x1642d9805f001e)))))) (q (q (q (q (q (w 0x4de265801d080e 0xbe20a6c65d09d9 0xf9a09bc4cb026e 0xbb421542f98332) (w 0xdce28a84c286bb 0xb2c1f981c30d85 0x18b41d782690666 0x16dc00780cb00e6)) (q (w 0x74203805900be 0x4dc1ad85e30996 0xe5a1d7c4ff09da 0x103c0788399049a) (w 0xfd410782f50852 0xbc410381e5025e 0x124c36181c30e0e 0x121c22b844f0a16))) (q (q (w 0xfc20d842f0906 0xdec31683610d2e 0x1c4c318862b00e6 0x178c00e84070b6e) (w 0xbd609b835b0996 0x103c17f8255073d 0x114c274850b099a 0x123c24a844508ae)) (q (w 0x27408e81e508e2 0x158c1fd83e90616 0x67c37580f305e2 0x62c0c381310336) (w 0xfc21783af05ea 0x18a42da83610d2e 0x1c4c31880550a8a 0x132c2f1801d080e)))) (q (q (q (w 0x67e24e813706b6 0x1cc31681610d85 0x132c00e83610d2e 0x158a00ec13706b6) (w 0x70c07981e5013a 0x67c22684910d86 0xd6c2f18713003a 0xdd200ec4cb026e)) (q (w 0x4de1a38073856a 0x67e02f80630979 0xf6212ac2750665 0x18c14942f5877a) (w 0xd86328818485ff 0xa421d7c2b507c9 0xabc34c43df84ea 0x101e15a8290855f))) (q (q (w 0x12b220dc557001d 0x10be11d80010e12 0x11160dd81c10e15 0x91208fc11f001d) (w 0x1a4408e444d857e 0x11461758424889f 0x7a2229c2e30655 0xd1c214436186c2)) (q (w 0x171c022853a88af 0xd8c04c80e288e3 0x10c4330840c8907 0xdb224ec3f70927) (w 0x1a2c10544ad8cc6 0x132e0be84248987 0xcb4195803b04f1 0x79435580e689db))))) (q (q (q (q (w 0xc6418b824489df 0xc661cc83e6862f 0x38a226c2bb0899 0xcc14944ff817e) (w 0x1a84266450d8076 0x7922abc1e50a3f 0x16de07185b38d56 0x194617e86a901cd)) (q (w 0x133232ec29d06e1 0xc04295c4310a56 0x198e29284308cc3 0x1492348c33f0959) (w 0x146e218851b0a3a 0x12d411d4417882e 0x149628c8418896b 0x1332247c65f091d))) (q (q (w 0x29433044cd89ba 0x198622a852c8cbf 0x125a34bc431041a 0x79429684978956) (w 0x2740fa84ab8862 0xa4c00d82908d33 0x15602a858e8d43 0xdd2360c0a501c5)) (q (w 0x163a361c2850506 0x148421846eb81f2 0x12c6258823a8a43 0x8ea37ac1070ab1) (w 0x198421844b38966 0x1bd618586f48cc3 0x8c2330c6610411 0xd0c33446f9841e)))) (q (q (q (w 0x1c0602380e48687 0x100209fc115027d 0xe2c20244018716 0xdee08d837a880b) (w 0x5aa0b4c11702d1 0x4640e4416b822e 0x100e1c584028393 0xf4a0e3c119038d)) (q (w 0x1640cf43d38712 0x1a561c58694833f 0xe7a0b2c10f02c9 0x43c0b3439f86fe) (w 0xff61c183fc82cf 0xb421c0c3810785 0x43409a42d1846e 0x8ce119824a826b))) (q (q (w 0x19e2125c11306f1 0x934133435f86be 0x58e21d816284cf 0x19ca164c3890591) (w 0x1d343124379887a 0x16602c850e8787 0x12ea087c10f02b9 0x111c000415d8d3a)) (q (w 0x11262248000888f 0xc2000c4430001 0x11bc08e403188b2 0x1166239811c8887) (w 0x8ea08ec4750239 0x14b4218423b895e 0x10c6294843088df 0x117a018c51d0061)))))))) (q (q (q (q (q (q (q (w 0x13ec22d445f8a22 0x118626e846088b7 0x12da239c51509c1 0x145423e44758a2a) (w 0x628b800088fb 0x12c211dc5170475 0x13d422c44af8a12 0x1176269845c88b3)) (q (w 0x111a258c4d30989 0x134c259444789a6 0x120625484808967 0x3a224c4a90891) (w 0x46c0074115822a 0x45e08b800e8237 0x3a08cc119001d 0x16fc00744a98b1a))) (q (q (w 0x12ee2b9800e896f 0x3a262c5c3001d 0x14dc00744d38b76 0x1e003812c801f) (w 0x4b2005c00b0259 0x8e4125400d801a 0xe141bd412d86fa 0xb2614182c88497)) (q (w 0x197a1bdc3630d81 0x1c08c44dd86c6 0x14841ec44e18016 0x13ee36980e489eb) (w 0xf4a284c0e50b1d 0x12f2287c42902fa 0x1446005800d000e 0x124a27dc4fb0511)))) (q (q (q (w 0xa8c27d451583ea 0x7ac37c44fb808e 0x13d61de84f48a2f 0x147605c82cb0659) (w 0x1486336846b01c5 0x16da294c5d30d69 0x27417e452d8386 0x15ce00c81148a6f)) (q (w 0x26433684cd05f9 0xc2c04c86508b1b 0xe0425984f28b6f 0x13ce02380e68703) (w 0x41c2ac84830dd5 0xcb405c846f0cd6 0x15642c686ea8907 0x1bd424182cb020e))) (q (q (w 0x12f2241c5290b9a 0xca6194850d0d42 0x16da241c4830bad 0x3e42ac858f008e) (w 0x14a6165850d820e 0x14561fb85150b8d 0x120e24180f90db9 0x16361e083bf089d)) (q (w 0x12f606680cb0979 0x10922ddc0990d7d 0x2e4197450f8a1e 0x170e0ef842a8b7f) (w 0x109421581df0809 0x14462e985108ca3 0x10241cfc147073d 0x1142339c4930cbf))))) (q (q (q (q (w 0x6bc288445185d2 0x114432841af8366 0xf6c0a2840a8cf3 0x96c1f046b5873a) (w 0x98c1f1425f84be 0x6d41f346c187ca 0xf8c0d782c48da7 0x194411f824107c2)) (q (w 0xfd40ef84090732 0x6be2eb842b084a 0xe8c20487490a21 0xcd40da83e70732) (w 0x149c32983d10a72 0x197c24e41df8532 0xcdc11d84e907ee 0xa6c15081df0bb2))) (q (q (w 0x175c2e485d1053a 0x149c32983d50dce 0x19b434086e706e2 0x149c329867283bf) (w 0xfdc32e823b09d2 0x17440d785d90676 0xd9c2eb82870b92 0x194c1ea86e7066a)) (q (w 0x77c33686810a4e 0xcdc0d785d88477 0x149c32981df0476 0x1b9c19a8367050e) (w 0x10241cf840c835f 0x8ee14f866483bf 0x6be37381af0baa 0xa6e25784d10681)))) (q (q (q (w 0xfbc1f6807b05a1 0xf1c13983b280f7 0x1b9c0d784ac84e7 0xa7626d866c835f) (w 0x19ea1a0c2690511 0xb521cfc26104ca 0x13ca1f6c32f010e 0x163c2ac85390132)) (q (w 0x173407c81070212 0x11bc33581af0b9e 0x15641858514835f 0xfc2257c5d9020e) (w 0xcba268c32d0596 0xb54004808704f2 0xd3412244db89da 0x135c20e434d86a2))) (q (q (w 0xd4619f821906de 0xcaa26bc3c70765 0x90424143ed87da 0xa641f244e9847e) (w 0x145604b80e289e7 0x109a140c2810489 0xb8c1f645c987a2 0xb8c33445d18cd2)) (q (w 0xfc0cf85088cbb 0x197e13783ec8a13 0x109a339c17702d1 0xb9c33446dd879a) (w 0xc2429b46eb85da 0x1bd6120865e8a6f 0xcba37cc2990539 0x541194707869a)))))) (q (q (q (q (q (w 0xc6a00ac2fd05f6 0x8ce1e2839f08a2 0x135a174c2e90cb9 0x21c194431b84e2) (w 0x9d4334832f0653 0xbec284867088a3 0xcbc16580b9010e 0xdb226bc2750cd2)) (q (w 0x88428846558caa 0xfac0f24511844a 0x19c605280e68cbb 0x1c262e786e70959) (w 0x135a38fc2ad0e3d 0x137c26a866b0992 0x114414c85cf06e2 0x6bc2e58709066a))) (q (q (w 0x135e169832c88a3 0xbea390c50b0811 0x1942295c2470a56 0x1142398c241079e) (w 0x11462e685cf0dce 0x142407280cb0b1d 0x1992284c03f0172 0x93c14a87398532)) (q (w 0xdec284858f097a 0x17342e785c708da 0xcd4165832d0172 0x12f60d785cb0e12) (w 0xbf429c80a500a9 0x19b426a84cd06f2 0x6bc2e585d50cb6 0x4fe0a4813e80ab)))) (q (q (q (w 0x9141d0839707ce 0x163c0cf805f05a6 0x174c284832d0ce2 0xa441378295007e) (w 0x171c02a846d0b8e 0x1c2419a85cf052a 0x92c2e681af0b96 0x173429584bd08a2)) (q (w 0x1b9c2e78739097a 0xa0c12240558b9e 0x67e020843e8293 0x9bc34983290655) (w 0x15425785d68507 0xd1432f43298b9a 0x163c04c80e6868b 0x16ec2c7445181f2))) (q (q (w 0xfc18b85590b9a 0xa0c241825d052a 0xabc194834706ea 0x6bc2e585d309d2) (w 0x15602a80f900aa 0x13c20d7c09709dd 0x11541054329897e 0x91417184ec88db)) (q (w 0x175a241c3cf078a 0x12f602a84af8876 0x19e2274c4330bad 0x120e1a385d30906) (w 0xe7c27685290b99 0x42429c8483047a 0xd1c2eb84390baa 0x12f42e784e90bb2))))) (q (q (q (q (w 0xf9a1cfc0550b96 0x144411784838746 0xa0c12282eb08ae 0xa0e2e98347056a) (w 0x115c3aa80cf0659 0x1941178277000a 0xa0c12e86e5080e 0xad407c81010212)) (q (w 0x173c2ec85d5068e 0x175c21d84330872 0x1762141c055073e 0xdd41a3805509d2) (w 0xa0c02a84af0b9e 0xcac3418340873f 0x143422882cb08d2 0x11c08385590532))) (q (q (w 0x17641a380f90b1e 0xb0c29c85cb0866 0x173c1cf84390baa 0x173402a85d70876) (w 0x176409b85d48683 0x10ec21984390b9e 0x15414183410bae 0x4de0bd842680ab)) (q (w 0xa0e221847d02cd 0x16321a0c1590325 0x17b21cfc39b073a 0x2c2d5445187ee) (w 0x4fa23ec5e7001a 0x11f209fc019031a 0xe3c0c8418d800e 0x11f602d8296871f)))) (q (q (q (w 0xcaa257c2750ba1 0x642043c32f010e 0x8fc19044bd82d6 0x179c0c6431d863a) (w 0xc8618a85ec831b 0x1012274c1390321 0x148c1f944f185ce 0x1436078832c8a13)) (q (w 0x462288c1c307dd 0xb9414041198102 0xa0612d8333065e 0x65e08b8115032d) (w 0x81a291c1c303c5 0x14ae0c385298e32 0x14e61dc86730765 0x15f20a6c14d0759))) (q (q (w 0xa04149455986a6 0x1bbc1f84281852e 0x163e24681848b1b 0x16ee11c837d0e15) (w 0x62a2e5c2190b0d 0xb9416a45298a52 0xc6216ac333065e 0x84c10342e58532)) (q (w 0x17c37443198376 0x12402985328b9f 0x165402285408ba7 0x14c35f45d58ba6) (w 0x176605282fc8baf 0x17cc2ca80bf0af5 0x168405f85868cbf 0x29427746718bfe))))))) (q (q (q (q (q (q (w 0x7e00f846e89df 0x1a23fc44708fd 0x16b2339c1a30342 0x16b62fd800b000e) (w 0x1c08b81150321 0xcc2b946938016 0x16b22b9c1930322 0x3434945ad801a)) (q (w 0x1c00584a88d27 0x12a62ce800d0b3a 0x642206c6550819 0x101232ac1510296) (w 0x18521aec40306ba 0x154a201c2a10552 0xf9a373c589062a 0xf141f1444d889a))) (q (q (w 0x1c6614283d28e13 0x10a239cc24b072d 0x10aa38cc4270e32 0x904162473f81e2) (w 0x65401a816a8e87 0x5440a581210caa 0xf142e1873c82a3 0xee01d80ce8b87)) (q (w 0x9123a4c3c5084d 0x8c227474d8582 0x10ec3254023804a 0x1572012c6d50c66) (w 0x178a227c6010616 0xc2c2b146d581f2 0xc24318474f860e 0x15823a7c74f0ad6)))) (q (q (q (w 0x15523a8c61b062a 0x9041634753862a 0x33408a42c7847e 0x1d4431241158196) (w 0x19fc20c474f8e9e 0xd601a81908cff 0x6ee0f781bb0955 0x175201ac0350329)) (q (w 0x6523a8c2b50586 0x167a0a9c153029e 0xcd4196475781f2 0x6c40d6818c8eb7) (w 0x1d7e1ff82448ebb 0x72164c17b0591 0x10d417a476181f2 0x138600684e085eb))) (q (q (w 0x1762378c4330de1 0xd9438045d986c6 0x44e08985ba8e03 0x13ea24ec4330939) (w 0x10e435a44fb86ca 0x16de1b185b68b77 0x2c21bfc37f073d 0x14da056c0ad000a)) (q (w 0x10dc1a840b186b6 0xd6e0ee823086a3 0xa021cfc5fb0b59 0xa842a8453784ea) (w 0xa842bd45ad8c32 0x5dc0b546b58a62 0x1d8e1d8803d02ef 0xbfe03182ff0326))))) (q (q (q (q (w 0x5de0c8803502ed 0x1d961c3838907c5 0x10aa2b9c0390ae5 0xf40b44767868e) (w 0x183a0b4c3b50766 0x65a151c5450546 0x68c339800b001a 0x3426246738342)) (q (w 0x1da631e80070016 0x7743b5c4f109d9 0x1dbe08385548edb 0x17261e8835d0b91) (w 0x6da279c4f30cad 0xfdc31f47718212 0xfdc346463f8c7a 0x1c005800d098a))) (q (q (w 0x3408d44c58c7e 0xe161c280070016 0x155231fc3f70c91 0xeda346c56f01fa) (w 0xaa432b477384d2 0x1d6e165875a8caf 0x146e219851b0de1 0xfba3bac1b1075d)) (q (w 0x3420d467f8cfe 0x159400385650016 0x132e26584288837 0x2e4165858d0419) (w 0x19d22c6c32f0656 0x119a0a6c161029a 0x1d9434947778a02 0x29404b85608ef3)))) (q (q (q (w 0x176c0b085e88ef7 0x1dfe21d829c8efb 0x2c00680070d1d 0x1e0621d86648d1f) (w 0xc00c816b0325 0x164c04c85f48007 0x2642f040198aba 0x3a3c1c77b0ab6)) (q (w 0x18ac347400f8016 0x61c34282888d1f 0x163e2c7846e8d0b 0x14523c2c2b907cd) (w 0x10d421845138a26 0x1e2605f85148f0f 0xe0c0a181d30239 0x100438f867a83a7))) (q (q (w 0x1e2e175831e8cf7 0x14b62f087830a59 0x12ca3c6c0450b2d 0xcdc25a478f866e) (w 0xcec3c747918676 0x7cc0f7844a8f1f 0x144638a85108f27 0x10561ec841506dd)) (q (w 0x1a823cac275010d 0x31c21f46a184ea 0x1e6616183e48f2f 0x148a236c46d08dd) (w 0x9d434e479b892e 0x82c01f83408f3b 0x4042be434181ca 0x1aba3d0c0bf0f3f)))))) (q (q (q (q (q (w 0x564097820b0d8e 0x642363c193032a 0x11541a047a3825e 0x12040b243418cd6) (w 0xcec12c83c1096a 0xf6c1ec820705be 0x1154332829d05ea 0x11bc15480c709f2)) (q (w 0x7430d86610f0e 0x59621a861d0c0e 0x1c6a12cc2410689 0x41c2b087830156) (w 0x1e84104849f0d0e 0x69c311854302ca 0x70c0bf81990352 0x2ae2fa85e10b2e))) (q (q (w 0x7a401f812f031d 0x5642b0878306be 0x11542be820701fa 0x11bc05f866b092e) (w 0x7430d84370cc2 0x3820b2c5e10386 0x41c3c186c7007e 0x1e8410484a308d6)) (q (w 0x165c0e180ab02ca 0x1052055c5f50bc2 0x19b415484f90d02 0x10d400e861b0f0e) (w 0x69c31185430202 0x8642be81990352 0x186c21b84aa82cb 0x8c408081eb003a)))) (q (q (q (w 0x15f407e878302ca 0x165c055820f0432 0x2ae2fa85e10386 0x596105868b01d1) (w 0x74312874f0f01 0x1d3c32b418f8c36 0xcfc14e42df8c36 0x10d400e861b0552)) (q (w 0x2ac07c872505eb 0x6a431181a70a86 0xbfe17f83e4868b 0xa6415086230c1a) (w 0x10dc19f829d05ea 0x7430d85430afa 0x2ac07c80f701de 0x28421f40ab868a))) (q (q (w 0xd061a0846e868b 0x12aa1edc6c101e1 0xb6c1fe42038406 0x1c3c05c84d085b7) (w 0x1ada1fec6630cc2 0x1bfc2f0441587a2 0x13461a3801c8903 0x178427cc1c30cc1)) (q (w 0x137c22a86c88caf 0xdb43cd84de8cc3 0xde4247871a8dff 0x15843c1874f03ea) (w 0x188c31285e101fa 0x740d385430352 0x1c8c1e9448f8c36 0xfb4134827f09f6))))) (q (q (q (q (w 0x188c214842b07fe 0x85422144fb817e 0x123c27d857c8e47 0x6840d186b70442) (w 0x123e0d481a70a86 0x123c27dc3350efd 0x150c00e861b0552 0x18940d48623034e)) (q (w 0x1e1e083852c891f 0x1e6e0fa81070ac1 0x9641f6879d07a5 0x1a7422b842b07fe) (w 0x4042be80bf0f0e 0x165c247879b0352 0x6840d186b70442 0x123c1a385e10c4a))) (q (q (w 0xf0c16f448f8b2e 0x10e421483f501e6 0x150c00e82210c4a 0xaa400e84fa8f0f) (w 0x13ee30d86230a86 0x6840d186b70f0e 0x18940d48623034e 0x1e960ee84568f0f)) (q (w 0x17d424780f90f0d 0x123e05586270bc2 0x5423c3c1dd0851 0xb7a0aac1550e12) (w 0xb7e0aa86230da2 0x1bb42a187870d6e 0x3f411880ff03d6 0x740558627044e)))) (q (q (q (w 0x1b4630d86250876 0x8c40f581fd0a59 0x10ec1a046ed8442 0x195a1a0c01d017e) (w 0x15f405f86250876 0x123c00e861b0da2 0x105232bc20f0bea 0x67c35c441582aa)) (q (w 0x27c050833d01ca 0x1dfc188830d08d6 0xaa43c0866d0a42 0x181c10081030a86) (w 0x742f085b10c3a 0x2fc312861b0876 0x15843a785128143 0x105431180a103fe))) (q (q (w 0x1784214842b07ea 0x2fc37686250876 0x7430d86d10afa 0x7ac2fa80ab0c4e) (w 0x67e24786570462 0x88420ac7870461 0xf9c14c818e8a27 0x109439e8177029e)) (q (w 0x13ca0c7c0ab0c4e 0x1d3c0c783f50842 0x10ec00e80f30786 0x89435b86250c36) (w 0x178405586270a26 0xf4c1d884e8831f 0xcb4278842504fe 0xec635b80b9065e))))))))) (q (q (q (q (q (q (q (q (w 0x150c3a7866106f1 0x186c00e80f701e6 0x89410785e10762 0x144c2fa818f0c46) (w 0x189c247819f0b2e 0xb7c100418f8156 0x3dc07983c30a86 0x165c289818f0462)) (q (w 0x7430d843b033e 0x189405586270bc2 0x2fc296418f891e 0x7d4113857d0bea) (w 0x2ac31381070ac2 0x67e2f08625031e 0x1e740f3816b0f45 0x19f423380870d0e))) (q (q (w 0xfc02d806101c2 0x83c0cf869d0d8e 0x15f43c185f5017e 0x15840fa8597044e) (w 0x2ac3138225020e 0x1784312818f091e 0x18943cd852c80c3 0x15f405f81070bc2)) (q (w 0x17d42cb818f0202 0x804334815081c3 0x1a7422b81dd09e2 0x184118810701c2) (w 0x63c24780ab0c4e 0x186a030c18f01f2 0x89c2be86250682 0x2ac31385f5041e)))) (q (q (q (w 0x1e242ac40e1891e 0x1d3c1b684df0cd6 0x7419a85e10ac2 0x546312861b0876) (w 0xcd41e886f907c9 0x5ac050862282d7 0x7f40ff857d0d6e 0x384118815101fa)) (q (w 0x123c05586270bea 0x186c21d801d00c2 0x4bc37f40a18c4a 0x17d438483e302ee) (w 0x194c207839909f6 0xf0c3a7836d09b2 0x2842cb80f701e6 0x178400e861b0876))) (q (q (w 0x123c31280ab0c4e 0x1841a38061066a 0x78a030c0ab0c4e 0x1a5a050c1f30262) (w 0x7a2055c0c50382 0x44a070c18b01be 0x85c07081330262 0x2ac34b8207018e)) (q (w 0x115424b848d0632 0xcd41fe40ab88de 0x4c429141518a36 0x4b427287930896) (w 0x18741d381510426 0x56c23784970b62 0x2ae2cb81c30156 0xfc02985370c19))))) (q (q (q (q (w 0x1e5a0a8c0b90c3e 0x4cc0988443018a 0x81c18c80e1042e 0x115424b848d0d2e) (w 0x3f42be40e188de 0x115436480bf02d7 0xd7c2b0859708de 0x19b423586c902a2)) (q (w 0x584310846f08aa 0x165c21b81c301c2 0x546303861d0b62 0x39402280ff0a85) (w 0x54410c82050afa 0x70c336846b01c2 0x181c00e861b086e 0x17342f085b10c3a))) (q (q (w 0x165c2fa862700c2 0xef41d7862282a3 0x27c1a2418f8776 0x1140848542813f) (w 0x19a40c78620833f 0x1bc420c82cb066a 0x126c280851907e2 0x14ac1038199093e)) (q (w 0x1e7a0c7c4330386 0x67c0c781c18432 0x10cc38a80e10d3a 0x189c2d8861d0c0e) (w 0x178431281c30b2e 0x2ac2808510831f 0x1c5431384330a4e 0xddc0e0867e8157)))) (q (q (q (w 0x1e741db83b90776 0x189c21987150156 0x58431086250386 0x17d40a8818f02b2) (w 0x2ae03085cd0bc2 0x1074103815b0701 0x1a24189830f054a 0xbd4256829d0a32)) (q (w 0x181c1d3865b0cc6 0xcfc21b801d0c3a 0x58400f41518c36 0x15f40a88560803f) (w 0x3dc07780f30a86 0x186c21b801f0c42 0x17d439381c3003a 0x189c03085cd0bc2))) (q (q (w 0x2ae05580f90156 0x4b41f782db07e5 0x110c22584730a0e 0x63e03c82d082a3) (w 0x1c3c1f783f307f2 0x2a20cfc4b10cc6 0x2a601683ad06a6 0x15f405f80f30b2d)) (q (w 0x165a0e0c231044e 0x2e404980df01da 0x6640e040df807e 0x7d406f85610312) (w 0x70c29181e903d6 0x4b41fd83ee8313 0x165a08ec4e3023a 0x111c06280c10e4a)))))) (q (q (q (q (q (w 0x56c0c48133023a 0x7c10380a102be 0x123424b81c30d92 0x198c23786890e1e) (w 0x17d42d8861d0c0e 0x2ac03085cd0bc2 0x186c312843b003a 0x13c02584468313)) (q (w 0x5c40ad81848097 0x1a5c06f818a809f 0x165a0e0c46f091a 0x57c04f81e38786) (w 0x2840f784430382 0x125c027852303d2 0x189421d846f091a 0x70c2d8861d0c0e))) (q (q (w 0x173400e861b0312 0x13e2fa85e100c2 0x27e06180a90af9 0x10fc25380c1043d) (w 0x58a050c44308b2 0x1394053844b03aa 0x67c223812d018e 0x61c0b8811d08ba)) (q (w 0x187430380df00ee 0x1234331870f0b62 0x1a5c293865308de 0x5aa053c43b0386) (w 0xfe416840a9842a 0x87c1f783f30182 0x12c427284a7025a 0x2a408e879308b2)))) (q (q (q (w 0x80c0dd81f50ac2 0x16c430e83a7014e 0x1a5c331870f0822 0xb42053c43b0386) (w 0x75424983f1061a 0x10fc0b884c70886 0x37c03b86750892 0x16c430e86070e36)) (q (w 0x125c24686630e1e 0x1de0e1843b08de 0x7bc2b080a90141 0x188404f807703ea) (w 0x18743038697014e 0x1d2c10784110b62 0x1de0e1843b0cc6 0xfc427283fb0895))) (q (q (w 0x4740cf8079025a 0x78a03cc6630e1e 0x111c03c84ab01d2 0x56c1028183023a) (w 0x70c03b816102be 0x1c3c02781330262 0x10ec336866308d6 0x16c430e86070c4a)) (q (w 0x1842e685e10bea 0x62430d801d0156 0x1de1e283e4809f 0x1ab203cc7830b2d) (w 0x4242b08543008a 0x165c3d08597020e 0xf9a04fc6250bc2 0x3e404f40a1856a))))) (q (q (q (q (w 0x1842fa84810b9a 0x19bc0c3404f809e 0x1cb401c828080c3 0xaf43a6409f8772) (w 0x2a60b08206814f 0xf9a055c1a502a9 0x91206fc3a10582 0xb9c2764155874a)) (q (w 0x5ae1d1878482b7 0x60e073866f0315 0x100c2a0829f0a99 0x62e33986928313) (w 0x67e3c1809d0aa9 0x12d20d2c05301cd 0x1b220ddc33d0672 0x11fc0b341c1841e))) (q (q (w 0x1c006800e82cf 0x78e0ed84e0801f 0x5aa0f7c71d0c85 0x1c140f4416b8366) (w 0x1c00684ba8367 0x3425b41ff8016 0x10ba101c00b000e 0x8942e44205859a)) (q (w 0x89411083848427 0x8941108768843f 0x49c1108718853f 0x17fc0b08640854b) (w 0x48c09381b6857b 0xb060b08528836f 0x1d62166c0bf0e01 0x18e410142d1878a)))) (q (q (q (w 0x157c18a86168407 0xb7e18a860085b7 0xa842a783150a5d 0xb6e1b6836f05b6) (w 0x192a007c549001d 0x157217ac56d062a 0xcfc2c442df85be 0x9d429c430f8c96)) (q (w 0x84e09382128627 0xc8a0b4c3c502d1 0x196c37b43198482 0x4de09b87188647) (w 0xf341ae82250db9 0xef420b4339844a 0x45e08b83b8867b 0x7fa1a0c677030d))) (q (q (w 0xd6419941ff8b06 0xcfc35a4345865e 0xcfc37343598b5a 0xaa42c3435f85ea) (w 0x4340e943818a62 0xce6093833883a7 0x13ba1d2c1270b91 0xe2c33d43af86c6)) (q (w 0xee6080801c8763 0x175a088c1110889 0x10d427a436586ca 0xf3611f87428787) (w 0x3c421487310ebd 0x3f42bf43f18256 0x153c185852e87f3 0xdd437582c687f7))))))) (q (q (q (q (q (q (w 0xd1c22b8695080a 0xff622785f4858f 0x17da01ac0350979 0x189a201c5f5060e) (w 0x18ba207c633060e 0x1b9c2bf441d8c9a 0x86405f82088843 0x10be0ac82068413)) (q (w 0x1adc3b483070d1d 0x188c183862e888b 0x100c30044598c8e 0x117609784408807) (w 0x5a201ec03d0325 0xf6a0c9c73702ea 0x1c7c14843db8846 0x81616782048523))) (q (q (w 0x134437087550a1d 0x2400e869d04b2 0x5f434a845688e7 0x5f61a38679024e) (w 0x19e40be84af07a5 0x5f600e8259068e 0xfb223fc0cb09ad 0xf8213fc24104fe)) (q (w 0x164a1c3c3870712 0x1dba240c5f506c6 0x74397848f83ea 0x178224dc3630b22) (w 0x120224fc59106c6 0x1a6c371804f0936 0x1a743ce85d08937 0x10a434481c0894f)))) (q (q (q (w 0xbc40f283f50922 0x67c2aa81c303ea 0x2e4027848106c6 0x1b8c18b849f065a) (w 0x1b7c00e82590936 0x4fc1cb41c18d3a 0x974372813f852a 0x704171831f04ca)) (q (w 0x129c125849b02fa 0x1a7412c86df062e 0x70600e8375003a 0xbbc1fa848f05e1) (w 0x70c1dc80cf00fa 0x127c027848106c6 0xad40be86e3055e 0x7436f849b0382))) (q (q (w 0x126c239832d0d3a 0x1a7400e81c1056a 0xabc155850f05ce 0x1b7c24d81c1056a) (w 0xfca03ec69d003a 0xddc0e186c90dde 0x127c24080cf0e52 0x10a410780db0172)) (q (w 0x1bac043832f0596 0xabc03e879d0cd2 0x126c34e81c10dbe 0x67c03c407d803a) (w 0x36e083856480f3 0x7403e83470935 0x234011401d8ec2 0x196a011c0b5016e))))) (q (q (q (q (w 0x10cc324407d803a 0x10d4323408d8872 0x1964380417d8866 0x192a0cfc01d0542) (w 0x6ac06f408d811a 0x6ae1e286c081bf 0x185a0e0c68b0419 0x1da212cc60f0876)) (q (w 0x1682155c68f0876 0x18b2178c5a30872 0x1540b081ef0876 0x5f40464317803a) (w 0x7435181a4811b 0x6961e2873e82fb 0x7420643638d76 0x38e00e80e28773))) (q (q (w 0xbea073c01d01cd 0x741b842fb803a 0xdb600e836c86e3 0x3a2072c01d01c9) (w 0x741bc40e9803a 0xdbe00e836e86f3 0xc021b5c01d06d5 0x741814301803a)) (q (w 0xbf600e82fc8607 0xa2a144c01d0511 0x7435f428b803a 0x11ce00e85a6881b) (w 0x1272240c01d0959 0x7427f448f803a 0x127600e84aa8937 0x124a24fc01d0d31)))) (q (q (q (w 0x742374493803a 0x129e00e852688df 0x19b2255c01d0cc5 0x7421844ad803a) (w 0x12be00e86968863 0xd42258c01d0a41 0x7402a4351803a 0x5600e801480ab)) (q (w 0xa7225dc01d0cc9 0x7428a429d803a 0x131e00e8684897b 0x146a20bc01d082d) (w 0x743c444d1803a 0x136600e878089af 0xf0a00fc01d003d 0x7407043c3803a))) (q (q (w 0x59600e816481c3 0x11b226fc01d0b1d 0x7416d446d803a 0x6be00e81ae85b7) (w 0xd02270c01d09f1 0x7419e4341803a 0x60e00e8182867b 0x1a42191c01d0645)) (q (w 0x7411d44e5803a 0x8ee2668300803b 0x1e63c180790b21 0xc0a274c55705f9) (w 0x1e342a144ef8d52 0x13d602380e689e7 0x39a27cc0bf01c9 0x13ee022806180c2)))))) (q (q (q (q (q (w 0xdaa25cc4b906dd 0x10ec18384ad0d02 0x141e05c80e889ff 0x3a6074866b08dd) (w 0x12ba288c0090ae5 0x9741ef451382c2 0x5c4225426184c2 0x142628484d48a2b)) (q (w 0x39228dc31f0d85 0x136a290c4c10cd6 0xd1c3524523868e 0xc9e12383268a4f) (w 0xa220adc15b0851 0x143413480b90a42 0x21407645218656 0x14a602280e4810b))) (q (q (w 0x11fe12280f108fd 0x14ae185809905f9 0x12c2181c4cd0605 0x11dc255452d814a) (w 0xae615c83e488ef 0x149200dc01b04a1 0x9461de843500fa 0xdba292c1590ee5)) (q (w 0xe8422645398552 0x6a1aac35706aa 0x120c0ca839704b6 0x1cf200dc3a30272) (w 0x7d424943578dd6 0x150e07c80788927 0x1b122a4c6cf0b45 0xf143b3455783fa)))) (q (q (q (w 0x1b6a2acc5ef0bd6 0x17b421985ef068e 0x9a40a685da8ac3 0x6a414884710b8e) (w 0x1b9412e85910332 0x1cc175824501f2 0x17a436d85e70212 0x10e42f583cf0776)) (q (w 0x10cc2f785610852 0x2fc1a044718bda 0x176c07c81610b22 0x6d42e3853b0092) (w 0x4042ba81990352 0x1db411843418bd2 0x10a423885df0682 0x10cc2f783cf0ac2))) (q (q (w 0x1b6c2f684390bd6 0x10cc2f786db0ece 0x10e421985590bda 0x14821a0c6db0bda) (w 0xb9c07c8591008e 0x9142ef853b0e7a 0xa6416182bb0d9a 0xf1403b81ab0eea)) (q (w 0x11c62f585ef0bce 0xaec366876b0849 0x63423883e50eea 0xd04110875d044a) (w 0x10e421985eb0bde 0x59215dc6db0bda 0x1e43a88161017e 0x6c07c85c70b22))))) (q (q (q (q (w 0x176c08085750496 0x11c410785e9020e 0x8843ae8225031a 0x10cc2f585ef0682) (w 0x6e36d85ed0872 0xdd417186e5063d 0x11c408384ed0036 0x8843ae8225031a)) (q (w 0x10e42f583cf0db6 0x10cc2f782bb0846 0x120a00dc3410bda 0x1d740c6801b056a) (w 0x17bc1a08221044a 0x1b6c21c84330bd6 0xb342ba401b8bda 0x42408085910a76))) (q (q (w 0x130c07242bb81f2 0x12b2072c231041e 0x864268423b8476 0xc84079855a859b) (w 0xa8425d80f90bc6 0xfdc20b42e38036 0xd060e185fe863f 0xee195803b0659)) (q (w 0x86e10d821d0885 0x166436c80bf0a59 0x3f407981ad0afe 0x7ac0fa85630462) (w 0x166210ec5e30c62 0x4bc0f480a501e6 0x125c02a85630322 0x70c237801f093e)))) (q (q (q (w 0x9410986d88657 0x127417986bc86eb 0x109c10e8633091e 0x70c318835d0c36) (w 0x1c3c2f181270bee 0xdd40bd81790956 0x1664052861a82f7 0x80407985e30e36)) (q (w 0x11bc24b823103d6 0x5ec1ba8121024e 0x186c19585e2843b 0x5ec31883750c5a) (w 0x17dc10e8175041e 0x5ee0e184ae82eb 0x135c10ec68b0411 0x147c38d42f38386))) (q (q (w 0x3c41ab43018602 0x27a195c2b10e3e 0x564263409f84ea 0xd76022847286af) (w 0x1a9c240875b05f9 0xa8c3174375894e 0x26407341898312 0xc5c21d85f68133)) (q (w 0xe4c14842a383de 0x906120831b04e2 0x26210ec21d0935 0x14c42a9857d008a) (w 0x10e43b440998ade 0x3e417842038406 0xa461a386d884e3 0xc5e3b484330b89)))))))) (q (q (q (q (q (q (q (w 0x13ca04cc4f90131 0x6218dc04507f6 0x153a00cc0e70132 0x185a04cc5450876) (w 0xd3c37a43fb8866 0x5560aa844c882f 0x1cc2211c30706d9 0x10f429c434f869e)) (q (w 0x9fe142827e884b 0xee2142c6bb0e7d 0x90c12043b98876 0x90e06e831a8483) (w 0x139218dc4350679 0x8dc102433d886e 0xc7e219831e840b 0xee200ec43d0039))) (q (q (w 0x7d41dc4435860e 0x193c0a482928773 0x174c08485988293 0x2fc261443780a6) (w 0x2fc300443d89f2 0x37433884390b12 0x153c21c854c8887 0x5360a6859288e3)) (q (w 0x11ce2a884330a9d 0x12be30084330c05 0x130e2c484390b0d 0x13962ff84390c01) (w 0xd6625d83590901 0x18c40fa80970939 0x13ce2f185990ac6 0x19e002800900cd)))) (q (q (q (w 0xf3c053825b0589 0xa22053c3e307ce 0x25c0be43298652 0x5423a84e682fb) (w 0x11d609786ae802b 0x722273c3f704a1 0xf4415940818102 0x14860d884828a3f)) (q (w 0x1a2438d85170d91 0x145e233868708ca 0x14b62a981f50ae9 0x132434f865d05f9) (w 0x14e618384ba8993 0x98617482610489 0xbf2174c2a10975 0x5342cf4559899a))) (q (q (w 0x158621d8642829b 0x13541b583d7063d 0x40c1c0436b80fa 0x74428a438187aa) (w 0x4721ebc41907b2 0xef41e0837f039a 0x1e443c7838107ae 0x160420481470736)) (q (w 0xcdc1fb85790ae2 0x146428584f70a5a 0x10e4253850100fa 0xe063c98574839b) (w 0x1e442dd83d70782 0x14640e6831106d2 0x160403e84f70a16 0xfdc21c85790ae2))))) (q (q (q (q (w 0x15dc10b8380839b 0x162210bc5710b02 0x63c0f24381891e 0x112c0e785750d7a) (w 0x4b412883c302e2 0x129c24b850100f6 0x142c205839d08de 0x1ae4271837300fa)) (q (w 0xc441b487910f1e 0xcec0e68381060e 0x15e42b88581066e 0x15fc2c483f70872) (w 0xdfc0e7811c80f7 0xfdc21c840b073a 0x12d425982170782 0x134418f8501077e))) (q (q (w 0x15e42b88581094e 0x142c1fb831b0872 0x10e4186831100fa 0x47603d857f0b12) (w 0x47403e836b0e41 0xfdc21c857f00f6 0x15f203dc1070b12 0x14b424785530616)) (q (w 0x5f203dc58900f6 0xb7405a411d83ea 0x25c27d40238046 0x12f40fa85b2825b) (w 0x27c189418f812e 0xcd425c8288839b 0x73e199832d04d2 0x13e210bc1f503cd)))) (q (q (q (w 0x692104c2090d16 0x53c01a41a58356 0xe4414a40358242 0x124a090c3e7032a) (w 0x86c378414f860a 0xb2c196843f066a 0x2e405e80bb0026 0x7dc07180e70a56)) (q (w 0x123c28c866b099a 0x1f423784ad0476 0x16a42ee85e50aea 0x382009c305029e) (w 0x2f60e180bb82c2 0x11da070c43b0ad5 0x53e0e1817b0a3a 0x5ee1e9823d0a35))) (q (q (w 0x7de29d80470bbd 0x86e2a780470c2d 0x9462d184d90b31 0x158a070c0e10ac5) (w 0x2742f542dd893e 0x10ec1b8430d8ad2 0xb7616e86308623 0x15415184fb0131)) (q (w 0x114084854a8637 0x1c6c35580e6863f 0x18b42f4831f012e 0x158431687570ac2) (w 0x159a18fc5e903ea 0x17f40f7831f020e 0xc7e2b0862d02fe 0x1862151c17f0545)))))) (q (q (q (q (q (w 0x6f4087433b87f6 0x7940988133038a 0x39c233868703ce 0x17ac21c85ec821f) (w 0x1140fa810e837b 0x4242ae853d03de 0x17e42f882a3020e 0x43e18f816102fe)) (q (w 0x7be2b684330ad5 0x15721b4c025020e 0x25c151836b820e 0xc7c0b0801b021e) (w 0x58407c8592821f 0x43e151810f063e 0x382151c5610c59 0x29404e86d701e6))) (q (q (w 0xdce027831f8db6 0xfc0e480810109 0x30c060870a8103 0x1a24054820d042a) (w 0x4cc0408187090a 0x18ec30581b90262 0x3bc2c486010b82 0xa8c0bf831b0dae)) (q (w 0x6e436d83610396 0x34c1064081821e 0x118434480b50152 0x1d3c0f284950922) (w 0x3cc389857f01c2 0x17dc18d86d701de 0x6e40bf80810876 0xaac36d81b50332)))) (q (q (q (w 0x6c40d6810f0546 0xa542ea408186e6 0xe2c0f14085807e 0x34c22b808081a7) (w 0x17b2069c1b1035a 0x25c0e4c5ef0866 0xda42a4847309f6 0x20406981e381f2)) (q (w 0x2060cc810f036a 0x5fc0e38109036d 0x20604086d90102 0x71a069c1db038d) (w 0x206040823103ae 0xda402281af0391 0x42407c854908e6 0x2040ec81c6836f))) (q (q (w 0x75e08380188103 0x18020ecc0f90a91 0x5920edc5f70876 0x152402280bf012e) (w 0xda407c8589042b 0x83c08784330202 0x9425784730392 0x3e410a858a8637)) (q (w 0x8560e4810106d2 0x12ba1b0c0450879 0x43c239831b042a 0x94084820f004a) (w 0xc6e0e184ae842b 0x7ac0db83698392 0x85610a80250462 0x78a1b9c1c30e05))))) (q (q (q (q (w 0x9410a8199036a 0x8561a381e3821e 0x21413480610299 0x1e2c03c825d080e) (w 0x66411783bb0852 0x1cc05080f907c2 0x43c08382b50212 0xbe4030408583c6)) (q (w 0x157c2ea8595012e 0x177c083810901f2 0x13c185815c80c3 0xeac1bb8397048e) (w 0x4bc1f1874b0776 0x39c0c1819908ca 0x41c2af809709f6 0x185c2ea85950bbe))) (q (q (w 0x18416185410532 0x43c042861301f2 0x9b40184061842a 0x2dc011811100da) (w 0xc2c2db85f30cbe 0x16bc3088605009e 0x11940fa81af0af6 0x25c073846708be)) (q (w 0x67409985950bbe 0x25c27d81830336 0x4242af85410baa 0x3e42ca81070202) (w 0x43c30b85df0c26 0x1c1c680648047 0x10a426582210746 0x1cc07c82650f16)))) (q (q (q (w 0x8c08382b50212 0x5fc10a86a500c2 0xffc214400783c6 0xf3c15582450442) (w 0xaaa011c6a507a2 0x10ac1f2873502f2 0xf9c125813e8063 0x8c030c3a1049a)) (q (w 0x78c018c5210062 0xaaa032c00704b2 0x16fa036c7590e6a 0x7ac1cb80e5051a) (w 0x70c0d983af025e 0xf7402780a503b6 0x92c109806d0592 0x11403286db021e))) (q (q (w 0x9640f186d70132 0x8c0364065800e 0x8840da841480db 0x145c071407383c6) (w 0x1ce0398064810b 0xf44039816b0555 0x78c03281b50572 0x47a032c00704b2)) (q (w 0x11fc02c87390276 0x76c02cc301048e 0xe8c027874f013a 0x3cc07086db03ea) (w 0xab40f186a500ca 0x1c12c85210562 0x16602c862480e7 0xbf41f482690b19))))))) (q (q (q (q (q (q (w 0x1ccc26683ab075a 0x83c10384a10946 0x70c02c81eb0462 0x18943a7809d03b6) (w 0xa8c1d187590776 0x3cc07086a50db6 0xab415880730362 0x1c12c810f0a42)) (q (w 0x8a02cc06503c6 0xa7c018842b0562 0x164003825903c6 0x8c158803080cb) (w 0x78c0ba82ab0e6a 0x10ec02c800704b2 0x884155403180ca 0x4fc1f34059844a))) (q (q (w 0x3c438f83a1049a 0x16435d80658696 0x78c018824b04b2 0x4940324073800e) (w 0x96401880730496 0x8c2003c1e3000e 0x1b0414240318296 0x1b5c07b809880cb)) (q (w 0xeb2039c0530092 0xc9c14540998652 0x120c14c80730582 0x81c25086830746) (w 0x1b6c10781db0386 0xc439c40e38362 0x25c28383308063 0x19ac07086d705ce)))) (q (q (q (w 0x130408180f70852 0x29c14583cd0696 0x49436d8287048e 0xa6404c82690362) (w 0x1cc1d184830062 0x1d641dd824b01c6 0xa8c003810f0362 0x3c4011403183c6)) (q (w 0x8e02c86bb050a 0x8c40ed81eb06e5 0x16436d8739025e 0xc4087802304b6) (w 0x76a04cc2c903c6 0x13c097831f0d5e 0x121c343824b072e 0x2640328199030e))) (q (q (w 0x8c12d80590db6 0x98c0f18031021e 0x8e0f180310046 0x3b40fe80190dad) (w 0x1fc041806903c2 0xccc16a80050012 0x107c1a9820d0172 0x9a40ed84db0386)) (q (w 0x1a243a5846b075a 0x6640c384850916 0xe841f386d30556 0x8f411f851f0566) (w 0xa1c040810f02fe 0x16436d82a3000e 0x1a601181e30062 0x78c078821300d9))))) (q (q (q (q (w 0x8c1c380690062 0xaac15983f08047 0x8c1dd8059035a 0x78c018800700e6) (w 0xfbc0e181da80d3 0xea421383f500db 0x1c3c0348299098e 0x43c0cc8187090a)) (q (w 0x8c1dd86db0546 0x1c018805900e6 0xd6c155406983c6 0x1a402c8213084e) (w 0xc403980230776 0x802011c00703c6 0x33a018c231020e 0xd1c197810101f2))) (q (q (w 0xa1c006800b04f2 0x115c1ff85228017 0xe241e883cf0016 0x8c003828703c6) (w 0x8c3b381e28017 0x41420d400b8016 0xd840b2800f012e 0x12a2006c053017e)) (q (w 0xe7c0c6800d01f2 0x89c112822103fe 0x78c087800b041e 0x10da005c023000e) (w 0x5c014400d86ce 0x120c0ab82bf0e72 0xb0200bc12f0746 0x167c2c980170386)))) (q (q (q (w 0x41c10781b10b22 0x3e4006822d0212 0x5e00380230016 0x3e408380790305) (w 0x7d401080b68053 0x18042ae83fd02ae 0x117c03c86fd0746 0x6423284670d12)) (q (w 0xa400d812f0362 0x3e4116800d002e 0x83c11381070212 0x78c0118007021e) (w 0xf3c0ad400d8016 0xe8c3ac8355089a 0x1c0d88125050e 0x8c005800d03c6))) (q (q (w 0x2e07c8590800f 0x80c0ee87710461 0x70427c400d8db2 0x6f427284430386) (w 0x42423840178986 0x128c23585290033 0x1b640878443041a 0x1c0de84e50386)) (q (w 0x40400386d904e2 0x80a003c0070db2 0x135a011c2250442 0xdf42cd83ef0eee) (w 0xd72014c1c30706 0x10e42b44053812e 0x1c1a385c280d3 0x7d418d81b680ff)))))) (q (w 0x1e62040c1ef0392 0x1fc0404099836a 0x152417984ae8103 0x7bc08080f90b12) (w 0x20403f864b0392 0xff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,8633868956249298886791),(3,15704530991),(5,15099936798),(6,74055561735323816536899713),(7,810742502202146832),(9,36058473758514446166656741042513190934),(10,109118173189531301818515528),(11,8855139787843773390862),(12,131956495884304),(13,1056822),(14,62128917250127),(15,4722848401019082522671),(17,1139542659805020289),(18,16913268865),(20,5829626023293866975257),(24,1013413282332410024),(26,1053970417721925801),(29,990907377346904210),(30,914327493124669579),(37,122406174417886809864421391),(39,86),(41,16624501118822302557085713),(42,1425454),(43,788217356300238987),(44,1139533863711998081),(48,1085496167017078985),(50,1139543212715114672),(51,927828394523099279),(52,1080947482110664728),(54,13651599491787884609591),(57,1008877240332967951),(59,1139543212648169648),(60,10604445719),(61,85770296500252),(62,3383424),(63,8892344052960166158383),(66,6493519656562427379734),(67,14765605011),(70,16913399937),(76,132506990682257),(79,1058471271925932171),(80,1085495068646301872),(84,11585037196439035723823),(85,1139543209292456105),(86,10604445847),(87,10201784459),(88,12618009843415447429145),(93,174245343221420068151800719575267477307423),(94,21270183498708504413061611276076335135),(105,2007219),(109,15369773080),(111,132504641462417),(112,123155503915032),(115,157232243326990),(116,576477796478664718),(120,139103523545288),(137,29922832695026112912244742),(138,91819892498566),(139,8670987639219748421766),(140,98416425255046),(141,124804368777350),(142,36572920876629999223037977),(144,8892267506061763010702),(150,16624501118824501580341265),(154,1324083581899038726),(155,9335151511563211866289),(164,8744783628215493673102),(167,8117143916960140419114),(168,61479310120980861581227729059322331170),(169,128104850071694),(170,72846193360505497414140073),(177,13872496542762679066649),(179,2150098843603310626698781677142022),(180,9335137998015013699756),(181,132505044066449),(187,1067481766359851174),(189,72544293987534710901145752),(190,23878351220449002249248793),(193,1734183115005848895502),(196,1080987069696835665),(197,8412526041763293757582),(198,98967590600758),(199,4464359791307088150553),(201,9335137998015013822638),(203,788210208669253766),(207,38689205310393031751581713),(210,9335137998015148032176),(213,1139543212648112304),(215,2066283061724846432270),(219,9298172393988030873647),(221,123314123386407213708361757),(222,16107184182),(227,1474739),(228,16912490550),(230,1058471271925932206),(231,63474287703456818200698894),(233,1819518574713471015),(235,708169710378464608135455957006),(236,138553565650974),(237,15033442362),(239,931039717589282765553613340744),(247,138548666703896),(251,927820691699654671),(255,810742502202245148),(257,1080962878159519873),(258,247614305056154502556540813318),(260,4611951758295274070030),(265,16980517037),(267,11437526291493953937430),(269,927820696128839695),(270,4611951758295274070038),(271,139103456174248),(281,1139543212648300761),(285,576509136654090262),(288,132506923425997),(289,5608458765685466849295),(293,1917155),(296,1008893183855820830),(298,129206710821018),(300,123159127793742),(303,132506990485703),(304,1058471271321952460),(307,1085486271345270920),(313,132506923581645),(318,1053957775351300234),(319,1941709),(320,1026934528051200142),(321,2150183023526277184971203076702218),(324,1504246261309063182),(325,1504246261309030414),(328,139104328851585),(333,307039356319737415769300418588),(334,70375254491216),(338,1139544862251368629),(341,1008905284121591937),(343,1026944424327389391),(345,132506990543049),(347,1013423728900579470),(349,1288153193788170294),(350,1080992560945946667),(355,76473413586250295993073808),(358,563016480049291293),(360,139104396075177),(362,13557252242),(365,106393072869272052497653852),(366,67705454285131176187715634),(367,83569393999930),(369,716125672367898641),(370,132502963167313),(372,576514084523597841),(376,131951999590430),(378,1134990677303369817),(381,1540279456911474758),(383,8892267506061763010719),(385,1932092074401251350),(390,1080947480969535511),(391,1134992876058189917),(392,1585333595798175824),(393,1058470171138965642),(395,1135006073687965825),(396,1008925627301560472),(398,15034163352),(400,53332287078425),(401,576527279736946744),(405,9335137998015148204239),(412,16980467885),(413,138552290582606),(414,68725987016733),(416,131948911976499),(417,1058469621786099919),(418,9298167931629888307354),(422,125359158263965),(423,16980517069),(424,4612172460518827057181),(427,51684530623402246461054990),(428,76169927396920721639481432),(431,9297861658260877844569),(433,1139543212648104124),(434,576504186167091222),(436,16912490547),(437,15099969560),(438,1585337444088905816),(439,1585337444088905808),(440,1585337444088873040),(442,5682173688787065561110),(444,1585329197751664657),(445,1288077325875011610),(450,124806650757288),(451,16175112400),(455,128104917229738),(463,98967590600762),(466,139104395690157),(471,3209985700644520189966),(472,9039990092836063838415),(476,36574286124867380446683161),(485,1139536064144818376),(489,1080994218401956012),(493,9335137994166387581104),(495,129206576603334),(502,14765686986),(504,1139543210299195573),(508,123155570753564),(512,16913440980),(513,15033114682),(514,16443408564),(518,70370824732686),(519,1135030259722166361),(523,16980238541),(526,8855446057364291846193),(528,1008892088639234076),(529,12987084355170791555159),(530,1585329197751697425),(535,1414224295265525810),(536,3473536),(538,4464634536726975143992),(543,14351864145614343323654),(544,1053938531213361290),(545,1080949681133183003),(546,1008905284121591897),(547,14942159955973048975366),(548,15089733908562725388294),(551,83568857112634),(552,8389566518),(553,120960843423946),(554,3547451),(555,139104597319868),(556,131956428636249),(557,3481873),(558,1053938529602715687),(560,3514649),(561,3383583),(565,3514655),(566,576493741612023834),(567,3539072),(568,131951060066320),(569,138548129832976),(570,1396207697665646614),(571,70376529477682),(574,932356186829086859),(575,9335079434175682699411),(576,70375254491224),(577,132505111232681),(580,3481903),(582,3547439),(583,68727597629496),(585,4722911482202137485337),(587,3547447),(589,1288061931101593622),(590,576491542320398358),(591,4722911466257004249113),(594,129206508961927),(595,3440768),(596,810742502202261534),(597,3408000),(598,3506304),(599,16912490554),(600,70370824765462),(601,14942313105852063088706),(603,1080944184179867760),(605,70375254458448),(607,3514703),(609,131951865372700),(610,1135006073687965813),(612,124825907809688310046449686),(614,3514711),(617,1053922586415644778),(619,10551803352778528759833),(620,66526963761232),(622,4722762847470307696671),(623,576487143736950822),(624,576493741612130330),(626,16107184186),(627,563016481458970684),(628,26599578134316626766872598),(630,1053963273178300620),(631,1292580927314640918),(632,16443400372),(633,8264852997334478094386),(634,1288072926217814033),(636,1288061931101593614),(638,227056936566834),(639,544988887400505424),(640,3449203),(644,194070379642930),(646,1139536064144801946),(647,9335151511563212128460),(648,96768768565387),(649,4722848400468722704410),(651,10589223764282984054806),(656,16174940329),(658,129758143275051),(659,16980418785),(667,1058471270650429582),(668,576527279267176528),(673,15100739607),(676,138549069357086),(683,1085470876437438617),(684,1932092624492707862),(725,80273610948662),(737,1139543212648267957),(738,1135006073687965820),(741,8855139785649448001595),(743,114363102126215),(746,927828394320977935),(748,12617969311018801094687),(799,1135039055613829232),(807,113813011112078),(808,139104060408020),(809,3449209),(810,101716571013289),(815,927828395126538267),(819,8855148803293056737310),(824,1080950782457413659),(826,11142315338119512449038),(828,139104060408025),(832,3514721),(833,3481935),(835,3449143),(836,3416379),(838,86863432089624),(841,8412526042313250930856),(848,129206576603271),(849,1292563883072208918),(850,16980418780),(851,3449175),(855,1396148323769171990),(856,15033114678),(857,932341340804694166),(861,16980418748),(866,132503769120943),(868,1414163272303042586),(869,139103322128538),(874,10671095862),(876,16107962497),(877,15033442358),(884,114363101986951),(889,139100838338653),(890,14765646029),(893,113812742193233),(899,1026931779137937562),(900,1139543212648366256),(902,138549069258782),(903,3416435),(904,11142315338119445266446),(907,1878034033922203690),(909,1396148323836420118),(913,960671695881713977011655163933),(917,129206509420686),(921,3481963),(923,1139543212648317098),(925,139104597278781),(926,1139544862318485724),(928,1666385743700254775),(930,788221204657979531),(931,1053938531213467790),(932,1139544862318485692),(935,15033630809),(937,5829855740962542395422),(938,16443400338),(940,16175169705),(945,15906463915),(946,16175112368),(947,139104060448956),(954,1085497267669557417),(956,8892141388229699272872),(957,83566574952471),(958,128646484713515),(967,122408351372412926619615298),(970,129207381909651),(978,1139534413400842421)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2260842,get4 s2260842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2260842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xecc1da826906ad 0x5fc00684568103 0x1fc0468023024e 0x3419c8202801b) (w 0xe140b4407f800e 0x692053c00702fe 0x29c09481ad044a 0x1fe006800700fe)) (q (w 0xc5c0d682010461 0x29e03f808d001a 0x7d432582090b11 0x70c07c81b70a92) (w 0xcec02480a70446 0xf942578473056a 0xc5c0d683c90132 0x1fc04681c903de))) (q (q (w 0x232006c007001a 0xa0a024c00d0eb2 0x17040cd802f0386 0x60c0f481ed0c76) (w 0xe9c0be811d00a6 0x39c2338687000e 0x7140b34053812e 0x55c0f581af0e36)) (q (w 0x1c4037802102de 0x8d404b8181005e 0x86099810d025e 0xb3c259826b088d) (w 0xebc1f9838303a6 0xda4086823507de 0x924010812d0336 0x4cc1cb8377009e)))) (q (q (q (w 0xa2c1238053025e 0x120c1d182990512 0xb5c0a083a708e6 0x49402483c702aa) (w 0x3404681b1000e 0x119c34384650e1e 0x39c234868308b6 0x7bc0e48549012e)) (q (w 0xcec15a85208043 0x11cc2a480450042 0x3e4046800d0212 0xb4409182c68043) (w 0x1c006802100d6 0x126034856a805f 0x84168802f0031 0x8bc00cc007001a))) (q (q (w 0x75c2218516805f 0x27407c82f1008a 0x6f402484e5009e 0x11c40178019044e) (w 0x1c006802105a2 0x145a006c1070212 0x1641b14019817e 0x9400386d905a2)) (q (w 0x14941444021801a 0x140c2468683030e 0xacc14c81990a0a 0xe841d8825900e6) (w 0x69421582ed0042 0x1643a483c50d76 0x1b64012800705a2 0x1b436d402f801a))))) (q (q (q (q (w 0xb4402c874907ea 0x3436c8007004a 0xddc040402f805e 0xa6412c8073005e) (w 0x841d082b30762 0x6943a4819905da 0xb4402c86bb0856 0x1b640038025078a)) (q (w 0x6a40324007801a 0x3600380550db2 0x1540d4876501e1 0x15a010c6d9000e) (w 0x13a4165827d015e 0x2740e18003022a 0x13c3a781db02ee 0xf9c15883530216))) (q (q (w 0x1b6c01080df0742 0x7ac0d48765034a 0xaac2ab80e10d8a 0x1c02a800d07a2) (w 0x1b140ee84290db2 0x15400683d10556 0x1b1405586d9000e 0xe00380550db2)) (q (w 0x6540ac803f002d 0x2ac0a5865505e2 0x40411880f90062 0x1e94001800700aa) (w 0x1d9a006c0030462 0x41c09b83ff02f6 0x6a40d081a30406 0xc0038055001a)))) (q (q (q (w 0x5b40a18150802f 0x83436481e903ca 0x1704344870f0d0e 0x126c0c7846508ce) (w 0xbc401480970886 0x40407c81c30986 0x1240e581bd0822 0x6840d18203020e)) (q (w 0x340d484e50006 0x5c1d3800700aa 0x3600c84d68007 0x5e00183db0521) (w 0xd1c00b81250555 0x5e0018221044a 0x1a9434982d10db1 0x1c02a8225002e))) (q (q (w 0xea00cc0030442 0x13c40a980f900ce 0xf1438487750132 0x1a9434982270e7a) (w 0xc1108225002e 0x5e00380550032 0x3e417880970019 0x139411384c30036)) (q (w 0x6408380170092 0x41c2a1400d8006 0xc117800c802f 0x661178002801b) (w 0x1c02a87790045 0x860018221044a 0xbc43bd80bf0109 0x4e40bb40238986)))))) (q (q (q (q (q (w 0x8c014c03507c6 0x154010810701f2 0x340018227000e 0xa436c40218032) (w 0x1c02a8019001a 0x6c010800300b2 0x1dec35180e68033 0x5dc2c98047025e)) (q (w 0xf8c07c81f50be6 0xd429e855d0142 0x76c3008109020e 0x176c1cf81a309ca) (w 0x894110800d0032 0xe00380550006 0x11c19d82b50241 0x2340d48025007e))) (q (q (w 0x3600380550006 0x119200cc4750321 0x11cc00680e70e2e 0x724012877b0212) (w 0x56400c401b8006 0x6a410784af0036 0x1a1c0038055011a 0x11cc00680e708ce)) (q (w 0x724012877b0212 0x1c6c25740198006 0x1a1c00c86c503d6 0x11cc00680e708ce) (w 0x724012877b0212 0x1c02a8003011a 0x7640018025020e 0x153a001c003004a)))) (q (q (q (w 0xc2564007834e 0x124c3798480801b 0x168a00cc003062a 0xc1b8401b8ea6) (w 0x8e001836c8043 0xdba012c0030811 0xc20640298006 0xc60018480805f)) (q (w 0x127a01ac0030939 0xc26e403b8006 0x14e001807c8093 0x11ba02bc00303bd) (w 0xc25340598006 0x19e00184aa80cb 0x12c2034c0030861 0xc25d406b8006))) (q (q (w 0x1be001829c80db 0x137a00fc003003d 0xc1b240718006 0x1f6001846c80e7) (w 0x138203fc00305b5 0xc19140818006 0x236001819e810b 0xdd204cc0030845)) (q (w 0xc07440a18006 0x2ae001823a814f 0x11da057c00306b1 0xc28940b78006) (w 0x37e0018492819f 0x73a070c00309e5 0xc17440e38006 0x39e001853881cb))))) (q (q (q (q (w 0x2ea009c0030025 0xc05e40bb8006 0x3a6001814e817b 0x192001c00305b9) (w 0x18c162410b8d0e 0x42e08581e8821f 0x2da088c1c30069 0x11540df80a903aa)) (q (w 0xfc37d40a980b2 0x33e0e180ce822b 0xb3208ec23d0631 0xf4c328411f867e) (w 0x1012090c50f05d6 0x143c1758121024e 0x742ef86f504c2 0xc1419a85e707aa))) (q (q (w 0x6a41c783e68243 0x1d8c1d6877d00aa 0x48e1dd85e904d2 0x1ccc091845307d9) (w 0x17ac119867900d2 0xa6419a83670242 0x1352090c3050042 0xc2090c12100a6)) (q (w 0x178a090c121060a 0x2a091c121002e 0x3423585db0936 0x48c09085e30aea) (w 0x15d4182833c8243 0x1b54091c1210bde 0x1144009855a824f 0x48c2f180170bda)))) (q (q (q (w 0x164402781210bde 0x48c2f18107024e 0xe9200bc1010027 0x6a40d241218456) (w 0x49e27580568247 0x15c27381d103f1 0x51c259849909d6 0x1144247802504ae)) (q (w 0xc142ee85e5066e 0x17b413d80170bc6 0x1e3c2288126825b 0x49e2f685dd0bca) (w 0xb8416c801500ad 0x1a9c13d804f0536 0xc4032806d0ca6 0x17742f283050822))) (q (q (w 0x5c2f1801301a2 0x194c093401587aa 0x542f7803100ca 0x5c2f1830507aa) (w 0x2cc18e40158bda 0x179c13085e9025a 0xc1403680310bbe 0x19432980170bc6)) (q (w 0x14ec07d831c80af 0x17ac009806d0552 0x2ce18280170bc6 0x5ac0c6822907e1) (w 0x94c15381210a76 0x15c05985ef002a 0x4c18285df00da 0x14ec15080170bc6))))))) (q (q (q (q (q (q (w 0x1b4009831d01f6 0x5600b85e3060a 0x3f400a80170239 0x54c0c540158026) (w 0x15e2808064802f 0x36a059c3030019 0x36a068c63d0616 0x18f42f380d101be)) (q (w 0x4ac0948125098a 0x3a068c5270c3e 0xe1c31c842501ee 0x135405f82990b3a) (w 0x4ac029808100de 0x3443158129024a 0x160c3528335041e 0xe241c58427044e))) (q (q (w 0x1592007c5fb0bce 0xcf406f858301fa 0x34431584c5088a 0x4a4092800f0b8a) (w 0x3e2f3863d0256 0x1542037c40f0c95 0x151c29a854b017a 0x14da040c53d0a7e)) (q (w 0xdc01e40bd801e 0xf60078244806f 0xaba068c00f01e1 0x3c1a640db801e) (w 0x3ee007828081e3 0x143208ec00f0795 0x3c3834121801e 0x49e007847e824b)))) (q (q (q (w 0x27a094c00f0655 0x3c0a4409f801e 0x4b600781a48257 0x48a09bc00f0399) (w 0x3c00b4123801e 0x13c0798002801f 0xe2fb85e30386 0x7c21f82110e45)) (q (w 0x33c0e180c30182 0x85a00bc1310266 0x7c409a40c1813a 0x5fc0e1871b03d2) (w 0x3f42b180650d0e 0x1514021800108f2 0xbc05f857f01fe 0x31c06286090b6a))) (q (q (w 0x178c02780a500d6 0xe00185990bee 0x15c11b82390e81 0xc2021c5dd0be2) (w 0x1240274139862a 0xc1c1884049848e 0x8618480208277 0xcd41a380990c5d)) (q (w 0x1ac0528622827f 0x32c2d080b90bd6 0x168405280a08283 0xfc07186148143) (w 0x3d4076862f0312 0x18bc19a808c81c7 0x82432486cb065a 0x38c2d08671008e))))) (q (q (q (q (w 0x153430a85ff0b0e 0x161a046c14101fa 0x40c04640e3843a 0x1400481190372) (w 0xec323408d8112 0x2342f585690372 0x3bc2c3408d8c46 0x192405d82190b42)) (q (w 0x18dc2de801f054a 0x2ee02186410bfe 0xd2431784590141 0x38c2d040a18c46) (w 0x29419685ff0142 0x28631185eb0b42 0x1acc05082a50c91 0x17ac0e380bb00aa))) (q (q (w 0x1400481190372 0x2240a0808d04aa 0x36c014862e800b 0x4fc20040298532) (w 0xf7a044c2ed0c8e 0x10ba014c24d0052 0x14141db821908aa 0xfcc2c3827f0c92)) (q (w 0xddc092803d01a2 0x17fc00483130052 0xc9416982cb066a 0x104c32440298282) (w 0x161c0168353075a 0x4c409980170226 0x19d438883f302e2 0x2a424487330e1e)))) (q (q (q (w 0x7c0348067016e 0xa432082bd019e 0xb2c19280fb007e 0x50431b85bd00ea) (w 0x10c02a85ff0386 0xd2422c8024805b 0xe5c2c3863f0732 0x4bc00b83bb084e)) (q (w 0x1c441d68647041e 0xaf40e18089003e 0x18dc2de85eb0bfe 0x190413480550d02) (w 0x14c285824b0c46 0x95403487330912 0x504199828f007e 0x172c32440898086))) (q (q (w 0x18ba046c12101e2 0x191c14c80db09fe 0x23411f824d052a 0x50419683350112) (w 0x226311800d0bfe 0xeec209842d0c91 0xcbc1fa8269075a 0x224165802d016e)) (q (w 0x1a410784d50e66 0x190415e801f00a6 0x1542ff81c30282 0xa41bb8508805b) (w 0x1e5412a83130596 0x70c0a08009005a 0xc9407d40298bfe 0x4bc1318396805b)))))) (q (q (q (q (q (w 0x1a1c12381e9052a 0xb2c05280650166 0x20c35985a10c46 0x17ac0a080bd0496) (w 0x1a6169826f007a 0xfc03483410bd5 0x50401f802d065e 0x16842f580a5005e)) (q (w 0x188c04181410d66 0xa601485ea805b 0x4bc085402d805a 0x1acc03180930882) (w 0x50401682550012 0xa62ff81c30052 0x17fa002c0d30009 0x23c2b480970222))) (q (q (w 0x50401680050116 0x191a031c0290b42 0x15a4031806983ea 0xb40a0808b011e) (w 0xa40564005800a 0x191a002c0fd000a 0x192426a832d027e 0x2941bd821d08c6)) (q (w 0x161c2ff81c30c46 0xa42d080050ce2 0x162f58141005a 0x144223847b0269) (w 0x1cc035802f018e 0x1a1c0f481430086 0x16f403a8065006a 0x17fc0e180050c2a)))) (q (q (q (w 0x17ac2d08623014a 0x1a42b4400581e6 0x188a014c5eb000a 0x17fc014871b061a) (w 0x17ac00280650d0e 0xa60218448800b 0x12a000c0430001 0x10c0dd402d8086)) (q (w 0x5e02180168097 0x11f41ca874501f5 0xdea021c27700b6 0x14ca02dc0a509de) (w 0x2416a40638102 0xd442cc406984ee 0xb2c08e83430b4a 0xeec095805707e6))) (q (q (w 0x167c04f83b706ee 0x10c02a80cf0386 0xa6432780390172 0xcc13b85910526) (w 0x3342c980c90ade 0x1cec03e403980d2 0x1d5402d877d0bb6 0x2408e80d10596)) (q (w 0x193c05c804300aa 0x13c01c8297048e 0x15e034803304ee 0x176c2f7821900f9) (w 0x16e02a877d0aea 0x16c03ac0a500d5 0x32405c804300ae 0xe6034804f0072))))) (q (q (q (q (w 0xa5c01c8393013d 0xce13b80690066 0x46c0198795022d 0x135201cc0870066) (w 0xfac2ac40438992 0x27406f8035001a 0x7d42af405783ea 0x9d401c405b8c2e)) (q (w 0x70c0c740398d42 0xb7c1dc855c80d3 0xfdc06f407d8c02 0x20e0fa81108103) (w 0x1ee2c5807b0b0d 0x1882043c0fd0b09 0x17a4079859f00ea 0x1d405f808680eb))) (q (q (w 0x1d62fe80f30b3e 0x1d42b383150c85 0xfc22e81e8810f 0x22602c802f092e) (w 0x6a4288803705a9 0x24043801d0c82 0x212004c0330c26 0x167a00ec06d05ca)) (q (w 0x2e406585fd00d2 0x1c6c2fe4037865a 0x7d405884cf092e 0x17a403a8567013a) (w 0x1a402e859e8117 0x4f405c85fd0e8e 0xb2c196803709a6 0x190c31080090116)))) (q (q (q (w 0x262f480750ace 0xcd401180430869 0x190c0fa80870012 0x1d42b38621013a) (w 0x7d400e40098bd2 0x190c04185e8806f 0x10e2fe80750ace 0x10c04b80ef0b3d)) (q (w 0x1d42b385e90b0a 0x30c0af820a8087 0xa400c85fd041e 0x95c02586450d12) (w 0x214018833d00ce 0x15431a85b909b2 0x190c18a81f50012 0x17a404a809b0086))) (q (q (w 0x190a004c0750ace 0xa603a85670272 0x2d406a80d90d91 0x125424884610d12) (w 0x2401485fd0e36 0x190c0fa83150086 0x262f480750ace 0xa60a281430309)) (q (w 0x29a021c3350061 0x11e4000804d018e 0x1c6c0f481f3026a 0x12e02c84970386) (w 0x153a026c0a50d5d 0x11ac2d1861709ea 0xa2a02ec00d01ce 0xbdc2d186170436)))))))) (q (q (q (q (q (q (w 0x17403680e7097e 0xc1c027405d801a 0x4a4068803880cf 0xcd414c803880d3) (w 0x1d604c813b0073 0x1cdc0b481730259 0x41402d40838326 0x11e409a80730baa)) (q (w 0x43400881430002 0x1a1c01580c5009a 0xd4032802f00d6 0x605280dd0386) (w 0x4142ae844f00ad 0x29401780470a7a 0x13c00085f30c02 0x3423582ba8003))) (q (q (w 0x600085df0bb6 0x1a008c0a5009d 0x4bc08681950096 0x144062805503d2) (w 0x1cc343803f008e 0x70c032802f00d6 0x7d4081855c800f 0x69c0ca812f03ce)) (q (w 0xfc02380550a7a 0x19401780730d0e 0x1e00880070c02 0xd432f80fd00b5) (w 0x17cc0e1801100d6 0x15d2003c0dd000e 0x40c29d402b81fe 0x13c03c80e70542)))) (q (q (q (w 0x177c00085e301ba 0x7da000c0070bda 0x4017849b0056 0x1c2ed800d08d6) (w 0xbc08a806c8003 0x1804060836a800f 0x22422081c3025e 0xfc05c80bd0006)) (q (w 0x194017806b0d0e 0x1a015c04f0066 0x70c20180358092 0xfc05c80bd0112) (w 0xd9c019802f00d6 0xae00880010056 0x70c05f83f901c1 0x90a023c0dd0bee))) (q (q (w 0x18a025c109020e 0x176415b82cb0d96 0x2f4023804b0092 0x133401f80450172) (w 0x374006802f00d6 0x154008804f0002 0x12640fd40458056 0x7c014802d03a2)) (q (w 0x1c6c06281610b82 0x100c18383090386 0x2401a8367009e 0x123401f80b9017a) (w 0x164017806b0d0e 0x154008800100ca 0x14ea008c0450056 0x95c10281030082))))) (q (q (q (q (w 0x24417783f5004a 0x93401e82fb05a6 0xa542d5826f048e 0x179401f86e90526) (w 0xa6401980150b52 0x13e407e8574802b 0x26419a827b002a 0x41c2f186b101ce)) (q (w 0x135406e80a300f2 0x11ac2ed80530a16 0x4027800d099a 0x1a00ac0110bda) (w 0x178c35880ab048e 0x5424d85750202 0x13c006846b0bb6 0x18b2000c0110002))) (q (q (w 0x1d42d140078012 0x260068681009e 0x1c3408f81630d19 0x1922008c5a50b46) (w 0x562a8806f06f2 0x1a41e2825f07bd 0x142c00840258252 0x22008c59300a6)) (q (w 0x2600085990002 0x1d3c03a83790a9d 0x17c2524029809e 0x13540148005096e) (w 0x2407b80f300a6 0xcf400a40058066 0x1ec00686810e9e 0xa601d804e802b)))) (q (q (q (w 0x158c2fb81c30c62 0x24002802b81e6 0x199c09d804e800b 0x400686810206) (w 0x2401485548013 0x42c981c30b46 0xde2004c0010b32 0xb62ff853d05be)) (q (w 0x32c07586e9032d 0xb2c0b0832d00aa 0x143c1fa80b701d2 0x1b40188299066a) (w 0xb40e184170e9e 0x2407b80f3000e 0xcc002800d0d02 0x3bc07b80f3002a))) (q (q (w 0x5c03840158012 0xc02a841d02c2 0x18a42fb85b50afe 0x2407b80ef002a) (w 0x1b2001c005000e 0x3cc07b81890e9e 0x2401580030012 0xc1c02185c28007)) (q (w 0x168c168804f0952 0x1600080030426 0x15542d1801b0101 0x2600080050b4a) (w 0x3f42b7811f0b45 0x164c00285a50012 0x9cc08740058002 0x1dc0d58709001e)))))) (q (q (q (q (q (w 0x20c09181a90442 0x8c01c806c8013 0x3e3a7800d0d02 0x3c057835f00fd) (w 0x3dc079800d0d02 0x65c09b400f81de 0x3ac395824f0726 0xcc12083450196)) (q (w 0x14077802504ea 0x70c27e40158006 0xfd403f807d09aa 0xddc2e18749066a) (w 0xb440048385043e 0xc07b80f30426 0x140078015000a 0x741178018800b))) (q (q (w 0x157430082df03ea 0x6a417f40098006 0x15dc16f833c801f 0x3942bd40158c06) (w 0x1fa00bc5310842 0x2bc00b82f5067e 0x88403083f0802f 0x94414c85210952)) (q (w 0x6600085a300ce 0x14cc150805d009d 0x6c01b401d8b2a 0x740da81030aaa) (w 0x84c2d180050032 0x7fa00cc0010006 0x83c06b826707e2 0x154067801f063a)))) (q (q (q (w 0x173c290800f004e 0x1d3c018806d0532 0x1407b8213000e 0x3cc07780090386) (w 0x14ba004c0030032 0x13c058855f0542 0x1b41a784ed0596 0x2403f83350e9e)) (q (w 0x1400684cd0d02 0xc00c80f701e6 0x4600080110013 0x13c06b80570aa5) (w 0x70c02a80cf003e 0x1b41878299001e 0x1c3a780150062 0x3cc00180050012))) (q (q (w 0x5a001c01101de 0x24001800d0d02 0x4407780f701e6 0xc01585988007) (w 0x70c01440038002 0x408385550b26 0x1600180010b46 0x49a003c3210061)) (q (w 0x14842d5802704ce 0xde414c85eb0b9e 0xc240108033082e 0x4c02984d5009e) (w 0x3dc29d80ef0bc6 0x42c880f30ab6 0xcfc00340098006 0x3bc2ba80090bde))))) (q (w 0x42c880f30ab6 0x177a003c0030bc6 0x3dc29d800705c6 0xc2f180010b22) (w 0xc07c80048007 0x180010016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h80 h93 h95 h96 h97 h109 h111 h115 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u51 := (R u115 Z2594 115)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u115 Z3049 115) 123) 127)
  have u107 := (R u127 (R u123 (R u115 Z3061 115) 123) 127)
  have u91 := (R u127 (R u123 (R u115 Z3062 115) 123) 127)
  have good : Claims4 f s2260842 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1444 u91 91) u124 124),(R (R Z3012 u121 121) u124 124),(R (R Z4063 u93 93) u124 124)⟩,⟨(R u65 Z446 65),(R u98 Z1942 98),Z3525,(R u65 Z446 65)⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z2195 u59 59),Z3837,(R u96 (R u80 Z819 80) 96)⟩,⟨Z1130,(R u34 (R u18 Z2560 18) 34),Z3953,Z1130⟩⟩,⟨⟨Z141,(R u96 Z1539 96),Z3221,(R Z4119 u107 107)⟩,⟨Z529,Z2020,Z3594,Z529⟩,⟨(R u82 Z906 82),(R (R Z2274 u107 107) u124 124),Z3880,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),(R u115 Z2679 115),Z3977,(R u96 Z1210 96)⟩⟩,⟨⟨Z302,(R u98 Z1739 98),Z3318,Z4158⟩,⟨Z624,Z2056,Z3688,Z624⟩,⟨Z970,(R Z2354 u45 45),Z3906,Z970⟩,⟨Z1247,Z2768,(R Z4013 u124 124),Z1247⟩⟩,⟨⟨Z345,(R u98 Z1836 98),Z3437,Z345⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z2134 34),Z3765,(R (R Z745 u16 16) u31 31)⟩,⟨Z1038,(R u63 Z2399 63),(R Z3929 u107 107),Z1038⟩,⟨Z1337,(R (R Z2906 u119 119) u128 128),(R (R Z4039 u91 91) u107 107),Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u31 31) u61 61),(R Z3092 u59 59),Z4085⟩,⟨(R u65 Z452 65),(R Z1982 u55 55),Z3540,(R u65 Z452 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z2230,Z3854,(R u96 (R u80 Z823 80) 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),(R Z3959 u124 124),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z189 u66 66),Z1545,(R (R Z3226 u125 125) u128 128),Z4133⟩,⟨Z539,Z2031,Z3613,Z539⟩,⟨(R u82 Z912 82),(R u109 Z2320 109),Z3884,(R u82 Z912 82)⟩,⟨(R u96 Z1217 96),Z2706,(R Z3983 u91 91),(R u96 Z1217 96)⟩⟩,⟨⟨Z310,Z1751,Z3327,Z4164⟩,⟨(R u109 Z653 109),Z2063,Z3716,(R u109 Z653 109)⟩,⟨(R u82 Z997 82),(R u109 Z2359 109),Z3911,(R u82 Z997 82)⟩,⟨(R (R (R Z1287 u91 91) u93 93) u121 121),Z2783,Z4020,(R (R (R Z1287 u91 91) u93 93) u121 121)⟩⟩,⟨⟨Z349,Z1852,Z3464,Z349⟩,⟨(R Z750 u31 31),(R u98 Z2154 98),Z3794,(R Z750 u31 31)⟩,⟨(R Z1070 u93 93),Z2446,Z3936,(R Z1070 u93 93)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u57 Z2920 57),(R Z4045 u91 91),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1506,Z3177,Z4106⟩,⟨Z489,(R (R Z2005 u111 111) u119 119),Z3574,Z489⟩,⟨(R u18 (R u1 Z838 1) 18),Z2240,Z3861,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u115 Z2630 115),(R Z3964 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z218,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4139 u124 124)⟩,⟨(R (R Z563 u91 91) u107 107),Z2043,Z3635,(R (R Z563 u91 91) u107 107)⟩,⟨Z922,(R (R u109 Z2327 109) u125 125),Z3896,Z922⟩,⟨(R u96 Z1226 96),Z2736,(R Z3995 u107 107),(R u96 Z1226 96)⟩⟩,⟨⟨Z318,(R (R Z1794 u97 97) u107 107),Z3335,Z318⟩,⟨Z671,(R Z2086 u45 45),Z3745,Z671⟩,⟨(R u82 Z1007 82),(R u109 Z2364 109),Z3917,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),Z2794,Z4026,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z378 u16 16),Z1881,Z3489,(R Z378 u16 16)⟩,⟨(R u80 Z808 80),Z2171,Z3808,(R u80 Z808 80)⟩,⟨(R u18 Z1087 18),(R Z2460 u16 16),Z3941,(R u18 Z1087 18)⟩,⟨Z1402,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4051 u93 93),Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1510,(R Z3199 u61 61),Z4113⟩,⟨Z519,Z2011,Z3586,Z519⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z3873,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z2647,Z3972,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3269 63),Z4146⟩,⟨Z618,Z2047,Z3680,Z618⟩,⟨(R u115 Z950 115),Z2342,Z3900,(R u115 Z950 115)⟩,⟨Z1235,(R (R Z2752 u119 119) u125 125),Z4007,Z1235⟩⟩,⟨⟨Z341,(R u34 Z1813 34),Z3363,Z341⟩,⟨Z690,(R u34 Z2122 34),Z3760,Z690⟩,⟨Z1023,Z2381,Z3922,Z1023⟩,⟨(R u82 Z1319 82),(R Z2883 u55 55),Z4033,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1901 u97 97),Z3500,(R u1 Z421 1)⟩,⟨(R u96 (R u80 Z813 80) 96),Z2183,Z3829,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u82 Z1113 82),(R Z2511 u51 51),Z3947,(R u82 Z1113 82)⟩,⟨(R Z1415 u32 32),(R u57 Z2968 57),(R Z4057 u93 93),(R Z1415 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1453,(R (R Z3013 u121 121) u124 124),(R Z4064 u93 93)⟩,⟨(R u65 Z447 65),(R u98 Z1943 98),Z3536,(R u65 Z447 65)⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z2196 u59 59),Z3839,(R u96 (R u80 Z820 80) 96)⟩,⟨Z1141,(R u34 (R u18 Z2561 18) 34),Z3954,Z1141⟩⟩,⟨⟨Z158,(R u96 Z1540 96),Z3223,(R Z4120 u107 107)⟩,⟨Z530,Z2021,Z3595,Z530⟩,⟨(R u82 Z907 82),(R Z2275 u124 124),Z3881,(R u82 Z907 82)⟩,⟨(R u96 Z1213 96),(R u115 Z2680 115),(R Z3979 u124 124),(R u96 Z1213 96)⟩⟩,⟨⟨Z305,(R u98 Z1740 98),Z3319,(R Z4160 u124 124)⟩,⟨Z626,Z2057,Z3697,Z626⟩,⟨(R u18 Z972 18),(R u109 Z2356 109),(R Z3907 u107 107),(R u18 Z972 18)⟩,⟨(R u57 Z1248 57),Z2776,(R Z4014 u124 124),(R u57 Z1248 57)⟩⟩,⟨⟨Z346,(R u98 Z1837 98),Z3460,Z346⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z2145 98),Z3773,(R (R Z747 u16 16) u31 31)⟩,⟨Z1039,(R u63 Z2401 63),Z3931,Z1039⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),(R Z4041 u91 91),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1471 u31 31) u61 61),(R Z3093 u59 59),(R Z4099 u124 124)⟩,⟨Z455,(R Z1983 u55 55),Z3542,Z455⟩,⟨(R u80 Z825 80),Z2233,Z3858,(R u80 Z825 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),Z3960,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1546,(R (R Z3227 u125 125) u128 128),Z4134⟩,⟨Z543,Z2039,Z3620,Z543⟩,⟨(R u82 Z914 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3885,(R u82 Z914 82)⟩,⟨Z1218,(R (R Z2722 u55 55) u61 61),(R Z3984 u91 91),Z1218⟩⟩,⟨⟨Z314,(R Z1769 u51 51),Z3328,(R Z4167 u124 124)⟩,⟨(R u109 Z657 109),Z2064,Z3719,(R u109 Z657 109)⟩,⟨(R u82 Z998 82),(R u109 Z2361 109),Z3913,(R u82 Z998 82)⟩,⟨Z1288,Z2787,Z4022,Z1288⟩⟩,⟨⟨Z353,Z1856,Z3465,Z353⟩,⟨(R u80 Z752 80),(R u98 Z2157 98),Z3799,(R u80 Z752 80)⟩,⟨(R Z1074 u93 93),Z2456,(R Z3938 u124 124),(R Z1074 u93 93)⟩,⟨Z1394,(R u57 Z2922 57),(R Z4046 u91 91),Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1507,Z3195,Z4109⟩,⟨Z512,(R (R Z2008 u111 111) u119 119),Z3575,Z512⟩,⟨(R u18 (R u1 Z840 1) 18),Z2241,Z3864,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u123 (R u115 Z2634 115) 123),(R Z3965 u93 93),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1663 1) 34),(R u63 Z3265 63),Z4140⟩,⟨Z565,Z2044,Z3639,Z565⟩,⟨Z934,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897,Z934⟩,⟨Z1227,(R (R Z2747 u119 119) u125 125),(R Z3996 u107 107),Z1227⟩⟩,⟨⟨Z320,Z1799,Z3337,Z320⟩,⟨Z677,(R u109 Z2097 109),Z3756,Z677⟩,⟨(R u82 Z1009 82),(R u109 Z2365 109),Z3918,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),Z2802,Z4027,(R u18 Z1303 18)⟩⟩,⟨⟨(R u80 Z399 80),(R u109 Z1886 109),Z3493,(R u80 Z399 80)⟩,⟨(R u96 (R u80 Z809 80) 96),Z2174,Z3816,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u82 Z1103 82),(R Z2461 u16 16),Z3942,(R u82 Z1103 82)⟩,⟨Z1403,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4053 u93 93),Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1519,(R Z3200 u61 61),(R Z4115 u107 107)⟩,⟨Z520,Z2013,Z3589,Z520⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2270 u107 107) u124 124),Z3874,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1185,Z2664,Z3973,Z1185⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3270 63),(R Z4149 u124 124)⟩,⟨Z619,Z2051,Z3683,Z619⟩,⟨(R u115 Z953 115),Z2343,(R Z3901 u91 91),(R u115 Z953 115)⟩,⟨Z1236,Z2753,Z4008,Z1236⟩⟩,⟨⟨Z342,(R u98 Z1826 98),Z3395,Z342⟩,⟨(R u80 Z700 80),(R u34 Z2125 34),Z3762,(R u80 Z700 80)⟩,⟨Z1025,(R u63 Z2388 63),(R Z3923 u91 91),Z1025⟩,⟨(R u82 Z1323 82),(R Z2884 u55 55),(R (R Z4034 u91 91) u93 93),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1916 34),Z3505,(R u1 Z426 1)⟩,⟨(R u80 Z814 80),(R Z2191 u59 59),Z3830,(R u80 Z814 80)⟩,⟨(R u82 Z1115 82),(R (R Z2539 u97 97) u121 121),Z3949,(R u82 Z1115 82)⟩,⟨(R Z1420 u32 32),(R u57 Z2969 57),(R Z4058 u93 93),(R Z1420 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1455,(R (R Z3015 u121 121) u124 124),Z4079⟩,⟨(R u65 Z449 65),(R u98 Z1948 98),Z3538,(R u65 Z449 65)⟩,⟨(R u80 Z821 80),Z2223,Z3841,(R u80 Z821 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),Z3956,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z159,(R u96 Z1541 96),(R (R Z3224 u125 125) u128 128),(R (R Z4122 u107 107) u124 124)⟩,⟨Z531,Z2026,Z3596,Z531⟩,⟨(R u82 Z909 82),(R u109 Z2307 109),Z3882,(R u82 Z909 82)⟩,⟨Z1215,Z2692,Z3980,Z1215⟩⟩,⟨⟨Z308,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3320,Z4161⟩,⟨Z630,Z2059,Z3704,Z630⟩,⟨(R u18 Z981 18),(R u109 Z2357 109),Z3909,(R u18 Z981 18)⟩,⟨(R u57 Z1251 57),Z2781,Z4016,(R u57 Z1251 57)⟩⟩,⟨⟨Z347,(R u98 Z1839 98),Z3462,Z347⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z2148 98),Z3774,(R (R Z748 u16 16) u31 31)⟩,⟨Z1046,(R u63 Z2402 63),Z3933,Z1046⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),(R Z4042 u91 91),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1473 u31 31) u61 61),(R Z3094 u59 59),(R Z4103 u107 107)⟩,⟨Z471,Z1985,Z3543,Z471⟩,⟨(R u18 (R u1 Z833 1) 18),Z2235,Z3859,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1161,(R u123 (R u115 Z2628 115) 123),Z3962,Z1161⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u80 Z1644 80) 96),(R Z3229 u128 128),Z4136⟩,⟨(R (R Z561 u91 91) u107 107),Z2040,Z3632,(R (R Z561 u91 91) u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3886,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1223 96),(R (R Z2724 u55 55) u61 61),(R Z3986 u93 93),(R u96 Z1223 96)⟩⟩,⟨⟨Z315,(R u115 Z1778 115),Z3331,Z315⟩,⟨(R u109 Z659 109),(R u57 Z2067 57),Z3722,(R u109 Z659 109)⟩,⟨(R u82 Z999 82),(R u109 Z2362 109),Z3914,(R u82 Z999 82)⟩,⟨(R u18 Z1290 18),Z2788,(R Z4023 u107 107),(R u18 Z1290 18)⟩⟩,⟨⟨Z365,Z1862,Z3467,Z365⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2160 98),Z3803,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R Z2458 u16 16),Z3939,(R u18 Z1081 18)⟩,⟨Z1397,(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4048 u91 91) u124 124),Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1508,Z3197,Z4110⟩,⟨Z515,(R (R Z2009 u111 111) u119 119),Z3578,Z515⟩,⟨(R u82 (R u65 Z859 65) 82),Z2242,Z3866,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 (R u115 Z2640 115) 123),Z3969,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3266 63),Z4143⟩,⟨(R Z588 u16 16),Z2045,Z3641,(R Z588 u16 16)⟩,⟨(R Z940 u51 51),Z2329,Z3898,(R Z940 u51 51)⟩,⟨(R u96 Z1228 96),(R (R Z2748 u119 119) u125 125),Z3999,(R u96 Z1228 96)⟩⟩,⟨⟨Z335,(R u34 Z1802 34),Z3339,Z335⟩,⟨Z678,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3758,Z678⟩,⟨(R u82 Z1011 82),Z2367,Z3919,(R u82 Z1011 82)⟩,⟨(R u18 Z1306 18),Z2859,Z4030,(R u18 Z1306 18)⟩⟩,⟨⟨Z406,(R u109 Z1892 109),Z3495,Z406⟩,⟨(R u80 Z810 80),Z2177,Z3823,(R u80 Z810 80)⟩,⟨(R u82 Z1107 82),(R (R Z2482 u111 111) u128 128),(R Z3944 u91 91),(R u82 Z1107 82)⟩,⟨Z1404,Z2965,(R (R Z4054 u93 93) u107 107),Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1520,(R Z3201 u61 61),(R Z4116 u107 107)⟩,⟨Z522,Z2016,Z3591,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2272 u107 107) u124 124),Z3875,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1188,Z2665,Z3974,Z1188⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1735 98),(R u63 Z3272 63),(R Z4150 u124 124)⟩,⟨Z620,Z2053,Z3684,Z620⟩,⟨(R u115 Z962 115),Z2344,(R Z3902 u93 93),(R u115 Z962 115)⟩,⟨(R u57 Z1239 57),Z2755,Z4009,(R u57 Z1239 57)⟩⟩,⟨⟨Z343,(R u98 Z1827 98),Z3428,Z343⟩,⟨Z724,(R u34 Z2126 34),Z3763,Z724⟩,⟨Z1027,(R u63 Z2390 63),(R Z3924 u93 93),Z1027⟩,⟨(R u82 Z1329 82),Z2897,(R Z4036 u91 91),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1936 98),Z3517,(R u65 Z437 65)⟩,⟨(R u96 (R u80 Z815 80) 96),(R Z2193 u59 59),Z3833,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2551 18) 34),(R Z3950 u107 107),(R u82 Z1120 82)⟩,⟨(R u96 Z1432 96),Z2991,(R Z4060 u93 93),(R u96 Z1432 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u31 31) u61 61),Z3085,(R Z4081 u107 107)⟩,⟨(R u65 Z450 65),Z1958,Z3539,(R u65 Z450 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z2229,Z3849,(R u96 (R u80 Z822 80) 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),Z3957,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1542 96),(R (R Z3225 u125 125) u128 128),(R Z4123 u107 107)⟩,⟨Z534,Z2029,Z3602,Z534⟩,⟨(R u82 Z910 82),(R u109 Z2311 109),Z3883,(R u82 Z910 82)⟩,⟨(R u96 Z1216 96),Z2700,Z3982,(R u96 Z1216 96)⟩⟩,⟨⟨Z309,Z1746,Z3325,(R Z4163 u124 124)⟩,⟨Z632,Z2060,Z3706,Z632⟩,⟨(R u18 Z985 18),(R u109 Z2358 109),Z3910,(R u18 Z985 18)⟩,⟨(R (R (R Z1283 u91 91) u93 93) u121 121),Z2782,(R Z4017 u91 91),(R (R (R Z1283 u91 91) u93 93) u121 121)⟩⟩,⟨⟨Z348,Z1850,Z3463,Z348⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z2151 98),Z3793,(R (R Z749 u16 16) u31 31)⟩,⟨Z1048,Z2435,Z3935,Z1048⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R Z4043 u91 91),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1500,(R Z3096 u59 59),Z4105⟩,⟨Z486,Z1997,Z3572,Z486⟩,⟨(R u18 (R u1 Z836 1) 18),Z2236,Z3860,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R u123 (R u115 Z2629 115) 123),Z3963,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u80 Z1646 80) 96),(R u63 Z3235 63),Z4137⟩,⟨(R (R Z562 u91 91) u107 107),Z2042,Z3633,(R (R Z562 u91 91) u107 107)⟩,⟨Z917,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3895,Z917⟩,⟨Z1224,(R (R Z2726 u55 55) u61 61),Z3993,Z1224⟩⟩,⟨⟨Z317,(R u115 Z1791 115),Z3333,Z317⟩,⟨(R Z665 u93 93),(R u57 Z2080 57),Z3724,(R Z665 u93 93)⟩,⟨(R u82 Z1000 82),(R u109 Z2363 109),(R Z3916 u124 124),(R u82 Z1000 82)⟩,⟨(R u18 Z1293 18),Z2793,Z4025,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z377 u16 16),(R u109 Z1880 109),Z3488,(R Z377 u16 16)⟩,⟨(R u96 (R u80 Z806 80) 96),Z2166,Z3806,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u18 Z1082 18),(R Z2459 u16 16),Z3940,(R u18 Z1082 18)⟩,⟨Z1398,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4049 u91 91),Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1509,(R Z3198 u61 61),(R Z4112 u124 124)⟩,⟨Z518,(R (R Z2010 u111 111) u119 119),Z3579,Z518⟩,⟨(R u82 (R u65 Z862 65) 82),Z2262,Z3868,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u115 Z2643 115) u119 119),(R Z3970 u107 107),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3267 63),Z4145⟩,⟨(R Z590 u16 16),Z2046,Z3642,(R Z590 u16 16)⟩,⟨Z949,Z2341,Z3899,Z949⟩,⟨Z1231,(R (R Z2750 u119 119) u125 125),Z4000,Z1231⟩⟩,⟨⟨Z340,(R u34 Z1811 34),Z3341,Z340⟩,⟨Z681,Z2117,Z3759,Z681⟩,⟨Z1021,Z2369,Z3921,Z1021⟩,⟨(R u82 Z1316 82),Z2871,(R Z4032 u124 124),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u109 Z1893 109),Z3496,(R u1 Z417 1)⟩,⟨(R u96 (R u80 Z811 80) 96),Z2179,Z3826,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u82 Z1109 82),Z2488,(R Z3945 u93 93),(R u82 Z1109 82)⟩,⟨Z1414,(R u57 Z2966 57),(R Z4056 u93 93),Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1526 u32 32),Z3220,(R Z4117 u107 107)⟩,⟨Z524,Z2019,Z3593,Z524⟩,⟨(R u82 Z901 82),(R (R Z2273 u107 107) u124 124),Z3876,(R u82 Z901 82)⟩,⟨Z1192,(R Z2670 u51 51),Z3976,Z1192⟩⟩,⟨⟨Z300,(R u98 Z1736 98),Z3317,Z4152⟩,⟨Z621,Z2054,Z3686,Z621⟩,⟨(R Z964 u91 91),Z2345,Z3904,(R Z964 u91 91)⟩,⟨(R u57 Z1242 57),Z2767,Z4010,(R u57 Z1242 57)⟩⟩,⟨⟨Z344,(R u98 Z1828 98),Z3434,Z344⟩,⟨Z735,(R u34 Z2128 34),Z3764,Z735⟩,⟨Z1037,(R u63 Z2392 63),Z3928,Z1037⟩,⟨(R u82 Z1332 82),Z2901,(R Z4038 u91 91),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1937 98),Z3524,(R u65 Z441 65)⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z2194 u59 59),Z3835,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1129,(R u34 (R u18 Z2557 18) 34),Z3952,Z1129⟩,⟨(R u96 Z1437 96),Z3010,(R Z4061 u93 93),(R u96 Z1437 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
