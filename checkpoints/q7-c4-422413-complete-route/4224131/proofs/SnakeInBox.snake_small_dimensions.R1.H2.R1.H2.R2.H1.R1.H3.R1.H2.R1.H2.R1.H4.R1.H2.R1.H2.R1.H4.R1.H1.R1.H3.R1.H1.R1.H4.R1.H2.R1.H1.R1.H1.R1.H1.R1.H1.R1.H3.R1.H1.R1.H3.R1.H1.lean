import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 155659) (lf 101167352135830) (lf 1071984270166999238) (lf 9664503824)) (node (lf 10035389090457605750792) (lf 106115557171377) (lf 7718330419) (lf 786467)) (node (lf 12550627475) (lf 183623811153934) (lf 3449251) (lf 14362083414)) (node (lf 4094009387) (lf 136903762043093) (lf 3539279) (lf 4094009387))) (node (node (lf 4764852231) (lf 66524816023577) (lf 1117024664621449416) (lf 10201333784)) (node (lf 12013756563) (lf 1876173) (lf 139104933028083) (lf 105564793733166)) (node (lf 88521223381137) (lf 114912656949392) (lf 3522847) (lf 15436914790)) (node (lf 1450033) (lf 14967005339) (lf 3539297) (lf 1450033))) (node (node (lf 1006739467) (lf 11584825526706189451290) (lf 68727060930605) (lf 10469810204)) (node (lf 100615582834835) (lf 5436416009) (lf 136904768684216) (lf 133053121708086)) (node (lf 827437) (lf 7852499029) (lf 3309875) (lf 136355683172466)) (node (lf 132504104607889) (lf 14832803997) (lf 3441009) (lf 132504104607889))) (node (node (lf 112160656171146) (lf 35738221912093) (lf 62129454063665) (lf 827422)) (node (lf 119307817394327) (lf 6241755211) (lf 139104664395965) (lf 12885688384)) (node (lf 1035923583015338118) (lf 999917878962176198) (lf 3522881) (lf 1035923583015338118)) (node (lf 7852171315) (lf 1876069) (lf 3244411) (lf 7852171315)))) (node (node (node (lf 1204359) (lf 35737953558581) (lf 1908841) (lf 133050571571216)) (node (lf 1204243) (lf 106115489988768) (lf 134706483585203) (lf 1876131)) (node (lf 33537051025429) (lf 6510223437) (lf 3383707) (lf 131955757547606)) (node (lf 4094009357) (lf 136903762043033) (lf 3424599) (lf 4094009357))) (node (node (lf 13355786375) (lf 136902151184567) (lf 15906463915) (lf 133051108442136)) (node (lf 1237015) (lf 5839069255) (lf 1135041812513980628) (lf 15369355310)) (node (lf 105563922071704) (lf 14430150867) (lf 3309861) (lf 16242221170)) (node (lf 35737416622121) (lf 122060556353690) (lf 3342691) (lf 35737416622121))) (node (node (lf 2885902347) (lf 102816351084699) (lf 16175177933) (lf 133051376877596)) (node (lf 118209782161559) (lf 14564270279) (lf 942139) (lf 12482797626)) (node (lf 30239724216359) (lf 14832804051) (lf 3473719) (lf 30239724216359)) (node (lf 1466419) (lf 139103053717661) (lf 3539313) (lf 1466419))) (node (node (lf 3154255887) (lf 106115557187741) (lf 1657386792527724592) (lf 16241279006)) (node (lf 7969822190145161576584) (lf 7315628109) (lf 139104597278908) (lf 131954281152576)) (node (lf 3288670217) (lf 999917328870719638) (lf 3227973) (lf 3288670217)) (node (lf 7852236853) (lf 958565) (lf 3383707) (lf 7852236853)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 108807751456828358694338600) (lf 10200793112)) (node (lf 5570224147) (lf 680003) (lf 134156727763122) (lf 16107462768)) (node (lf 121508719763613) (lf 7583965201) (lf 3244315) (lf 827488)) (node (lf 1360113478899417102) (lf 1117012018828214424) (lf 3244381) (lf 1360113478899417102))) (node (node (lf 11208417415) (lf 136352328261784) (lf 15235375275) (lf 10469269532)) (node (lf 47832447000599) (lf 127008023060679) (lf 1693419988130267224) (lf 105565330604086)) (node (lf 352291) (lf 14430134419) (lf 3326251) (lf 16913309820)) (node (lf 62125695688721) (lf 1810525) (lf 3506535) (lf 62125695688721))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 1974511) (lf 1335326)) (node (lf 963853893275631750) (lf 15638143177) (lf 8389566557) (lf 15369453626)) (node (lf 56628003266567) (lf 14564368533) (lf 3391803) (lf 56628003266567)) (node (lf 102816619585683) (lf 1585320401323098192) (lf 3252619) (lf 102816619585683))) (node (node (lf 25840603750407) (lf 105565801365660) (lf 1085498367919587504) (lf 12214255651)) (node (lf 32437673631771) (lf 15906480331) (lf 3162371) (lf 14362001475)) (node (lf 1400875) (lf 66526963769431) (lf 3211591) (lf 1400875)) (node (lf 1396146674501828630) (lf 2007269) (lf 9663963152) (lf 1396146674501828630)))) (node (node (node (lf 2617319431) (lf 66524279136281) (lf 136904835915977) (lf 102264782405656)) (node (lf 12013707411) (lf 1679561) (lf 66528306159701) (lf 16644333688)) (node (lf 157232243359766) (lf 62128917192721) (lf 3408159) (lf 16241279072)) (node (lf 1071953480082866342) (lf 14832787659) (lf 3440993) (lf 1071953480082866342))) (node (node (lf 84122371432583) (lf 4094124059) (lf 129757540335786) (lf 105563585773596)) (node (lf 30238650327047) (lf 117661167575174) (lf 136905641238745) (lf 12214640694)) (node (lf 1400995) (lf 1744981) (lf 3506479) (lf 138553901154406)) (node (lf 62126769446929) (lf 53332555702301) (lf 3244397) (lf 62126769446929))) (node (node (lf 11476885643) (lf 35738222026781) (lf 1958063) (lf 12885426206)) (node (lf 10330573028832560988180) (lf 1679563) (lf 8389369917) (lf 136351925076026)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 3408193) (lf 127005338427527)) (node (lf 837769598262853778) (lf 1859683) (lf 3506553) (lf 837769598262853778))) (node (node (lf 96216999387271) (lf 35738222010417) (lf 7852679251) (lf 12885426211)) (node (lf 10537361555) (lf 14832738445) (lf 3285391) (lf 16107044931)) (node (lf 11745452171) (lf 53332287332377) (lf 3359055) (lf 11745452171)) (node (lf 101717107957911) (lf 1612345848116297766) (lf 102264245534736) (lf 101717107957911))))) (node (node (node (node (lf 286739) (lf 101167352037526) (lf 1071984270166999206) (lf 15369109520)) (node (lf 6493974569610265067656) (lf 106115557105825) (lf 7718199347) (lf 1335392)) (node (lf 12550627467) (lf 183623811121166) (lf 3482023) (lf 14362124374)) (node (lf 7315234859) (lf 119311441764505) (lf 3162451) (lf 7315234859))) (node (node (lf 2617434119) (lf 94298575369917379513745432) (lf 16040960203) (lf 15369175064)) (node (lf 14161240211) (lf 1876181) (lf 139104664576213) (lf 11677491246)) (node (lf 106113677893785) (lf 1728595) (lf 3178789) (lf 16107044965)) (node (lf 35737416622125) (lf 14966939803) (lf 3162467) (lf 35737416622125))) (node (node (lf 1812062219) (lf 103916399648939) (lf 13429734148748914294828) (lf 15369207836)) (node (lf 118207768879251) (lf 7047159881) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 10773348927599370633250) (lf 6241820693) (lf 3326259) (lf 138554706460786)) (node (lf 105564995960976) (lf 16980353229) (lf 3457393) (lf 105564995960976))) (node (node (lf 1171471) (lf 68723839311917) (lf 1657386792527921232) (lf 1875998)) (node (lf 101715631349909) (lf 6241787981) (lf 139104127525053) (lf 12885729344)) (node (lf 1035927981061849222) (lf 8191327264458147414166) (lf 3547567) (lf 1035927981061849222)) (node (lf 4094107701) (lf 827491) (lf 3342715) (lf 4094107701)))) (node (node (node (lf 1335431) (lf 31339772813337) (lf 66528037642343) (lf 136349106503696)) (node (lf 1812111379) (lf 106115221553312) (lf 133605898215603) (lf 15435874339)) (node (lf 51131384569883) (lf 6510223433) (lf 3457297) (lf 133055269191766)) (node (lf 1433647) (lf 136903762026649) (lf 3473751) (lf 1433647))) (node (node (lf 10134610055) (lf 136901614297241) (lf 16040878283) (lf 136349643374616)) (node (lf 17044108140563) (lf 6912811079) (lf 1135043461982748884) (lf 131953073193006)) (node (lf 105563922071696) (lf 133605092925651) (lf 3326245) (lf 16643981413)) (node (lf 62125695688745) (lf 122060556288154) (lf 3359079) (lf 62125695688745))) (node (node (lf 5033385995) (lf 103366643826858) (lf 16980484301) (lf 136349911810076)) (node (lf 118209782145171) (lf 15638012103) (lf 207816020082746) (lf 117660227125306)) (node (lf 56628003282983) (lf 16443416787) (lf 3506487) (lf 56628003282983)) (node (lf 32439284424723) (lf 139103053652125) (lf 3277173) (lf 32439284424723))) (node (node (lf 25840603750411) (lf 139101174472891) (lf 1657386792259289136) (lf 16643981342)) (node (lf 1269787) (lf 6241755149) (lf 139104060407996) (lf 133053792796736)) (node (lf 7046832169) (lf 1777753) (lf 3260741) (lf 7046832169)) (node (lf 1499191) (lf 1876195) (lf 83572547584016) (lf 1499191)))) (node (node (node (lf 89070240874630) (lf 66524816023607) (lf 108807751488355205353373736) (lf 10200834072)) (node (lf 3422773267) (lf 811075) (lf 133605831098546) (lf 16241279011)) (node (lf 8117414155484147122316) (lf 62128917192781) (lf 3326235) (lf 1876064)) (node (lf 1360113478899384334) (lf 14967087315) (lf 3293533) (lf 1360113478899384334))) (node (node (lf 13355901063) (lf 1531963) (lf 130857723248842) (lf 10940022812)) (node (lf 30238650327059) (lf 118210990497927) (lf 1693419988130267192) (lf 12214362166)) (node (lf 417827) (lf 133605092909203) (lf 3359023) (lf 131956831289446)) (node (lf 35737416605713) (lf 68725987057749) (lf 3539303) (lf 35737416605713))) (node (node (lf 10403045515) (lf 102816283967642) (lf 16175194343) (lf 11677319198)) (node (lf 963870386017198226) (lf 14564270217) (lf 8389566525) (lf 126456320278586)) (node (lf 88858040197222780681601030) (lf 16443482325) (lf 3277117) (lf 88858040197222780681601030)) (node (lf 133603213631667) (lf 193520556802136) (lf 3375481) (lf 133603213631667))) (node (node (lf 2080497671) (lf 138551150198940) (lf 1085498367919390896) (lf 12215148598)) (node (lf 32437673615379) (lf 14832771277) (lf 3187075) (lf 786499)) (node (lf 10994520700901422022666) (lf 53332287348761) (lf 3162443) (lf 10994520700901422022666)) (node (lf 1396146674501730326) (lf 1892455) (lf 10939924496) (lf 1396146674501730326)))) (node (node (node (lf 4764803079) (lf 35737953542169) (lf 136905372803273) (lf 105563317338136)) (node (lf 10403111059) (lf 1745097) (lf 68727597867061) (lf 16912449571)) (node (lf 157232243359758) (lf 132505178579089) (lf 3440927) (lf 16643981408)) (node (lf 1071953480082866318) (lf 14832787611) (lf 3473761) (lf 1071953480082866318))) (node (node (lf 110510650499207) (lf 3959840811) (lf 130857051963562) (lf 10469531676)) (node (lf 47830836371463) (lf 126457260597382) (lf 136905574121688) (lf 15369420854)) (node (lf 1466531) (lf 6241820755) (lf 3522863) (lf 133057014022256)) (node (lf 106114751783057) (lf 68725987057693) (lf 3309933) (lf 106114751783057))) (node (node (lf 13624369291) (lf 68723839311931) (lf 16040911023) (lf 548894)) (node (lf 10330573028832560988168) (lf 1663115) (lf 68727329235005) (lf 138550948364346)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 3440961) (lf 127005875298439)) (node (lf 1089971177395601554) (lf 13060808269526108487714) (lf 3539321) (lf 1089971177395601554))) (node (node (lf 79174434898054) (lf 175926223011896) (lf 7852679219) (lf 12886237248)) (node (lf 102814874558603) (lf 15906480269) (lf 3293443) (lf 16241279043)) (node (lf 12550758539) (lf 66526963769417) (lf 3440975) (lf 12550758539)) (node (lf 100617327796375) (lf 1612345848116068390) (lf 105562780467216) (lf 100617327796375))))) (node (node (node (node (lf 9518817198302440800262) (lf 100617260679318) (lf 1071984270166769830) (lf 126453501706256)) (node (lf 7674566190327676371080) (lf 106115490054320) (lf 63228563054643) (lf 1876003)) (node (lf 837755303000948874) (lf 183623408467982) (lf 3514795) (lf 15369683030)) (node (lf 4094042157) (lf 136903762043081) (lf 3342675) (lf 4094042157))) (node (node (lf 10134560903) (lf 94300641405253634983526424) (lf 16040960171) (lf 126454038577176)) (node (lf 14161436819) (lf 125358554317000) (lf 139104933028053) (lf 117659421818926)) (node (lf 106113677861009) (lf 47834460741651) (lf 3195173) (lf 16108003440)) (node (lf 26941189365777) (lf 14161633435) (lf 3228003) (lf 26941189365777))) (node (node (lf 2885804043) (lf 103916399648923) (lf 13429788191944442740780) (lf 126454307012636)) (node (lf 100615582834823) (lf 5973286921) (lf 1024115) (lf 138550679928886)) (node (lf 1867938) (lf 7852433429) (lf 3359031) (lf 138555109113976)) (node (lf 131954281685166) (lf 14832738461) (lf 3482023) (lf 131954281685166))) (node (node (lf 25840603766799) (lf 68723839311901) (lf 1657386792527921200) (lf 15435874334)) (node (lf 119309428072601) (lf 7315529805) (lf 139104597410012) (lf 15369502784)) (node (lf 3825541159) (lf 999917878962176150) (lf 3178821) (lf 3825541159)) (node (lf 7852204085) (lf 860261) (lf 3391869) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 66524279136309) (lf 62129454243881) (lf 138548129792016)) (node (lf 3422724115) (lf 581699) (lf 134156727894226) (lf 15436374118)) (node (lf 10478164998020038606860) (lf 7584096337) (lf 3490073) (lf 136353804124246)) (node (lf 11142049619144025096206) (lf 136903761928345) (lf 3490135) (lf 11142049619144025096206))) (node (node (lf 11208351879) (lf 136902151184537) (lf 16040878251) (lf 138548666662936)) (node (lf 30238650343447) (lf 6912925767) (lf 2039929) (lf 136351119769646)) (node (lf 1335331) (lf 16309199059) (lf 3309863) (lf 16644874360)) (node (lf 35737416622097) (lf 120960373571738) (lf 3424615) (lf 35737416622097))) (node (node (lf 5033517067) (lf 103366643826842) (lf 139104396091597) (lf 138548935098396)) (node (lf 118209782145159) (lf 14564335817) (lf 2072701) (lf 12483035194)) (node (lf 30239724199943) (lf 14832836821) (lf 3522871) (lf 30239724199943)) (node (lf 63225878470707) (lf 1135028616360984732) (lf 3309941) (lf 63225878470707))) (node (node (lf 2080497675) (lf 139100906021021) (lf 132507057856689) (lf 16912449566)) (node (lf 17044376608787) (lf 14027432139) (lf 1958111) (lf 136352327729216)) (node (lf 3825541129) (lf 53332287348821) (lf 3293509) (lf 3825541129)) (node (lf 31339772698647) (lf 1908965) (lf 85771570872336) (lf 31339772698647)))) (node (node (node (lf 1105927) (lf 31339772715033) (lf 136905372803303) (lf 10939990040)) (node (lf 5570256915) (lf 696397) (lf 2007157) (lf 16241680498)) (node (lf 17044242358287) (lf 53331750395921) (lf 3391773) (lf 15435874400)) (node (lf 1360112928808026126) (lf 14967087307) (lf 3318163) (lf 1360112928808026126))) (node (node (lf 13356032135) (lf 4094124083) (lf 130857723248810) (lf 100066027552796)) (node (lf 47830836371475) (lf 127007083520135) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 811043) (lf 16309182611) (lf 3440943) (lf 133056342933606)) (node (lf 35737416572945) (lf 53332555767837) (lf 3211625) (lf 35737416572945))) (node (node (lf 11476787339) (lf 1548349) (lf 16175194287) (lf 12214255646)) (node (lf 963870385950048390) (lf 1663051) (lf 8389501021) (lf 131953878499386)) (node (lf 100617059360903) (lf 1761367) (lf 3350935) (lf 100617059360903)) (node (lf 133602945163411) (lf 193520556802128) (lf 3424633) (lf 133602945163411))) (node (node (lf 3154370575) (lf 138551351550108) (lf 1085498367650955440) (lf 12482723875)) (node (lf 32437673615371) (lf 15906513101) (lf 3227907) (lf 1876035)) (node (lf 102816082649227) (lf 66526426882073) (lf 3244363) (lf 102816082649227)) (node (lf 1396146124410372118) (lf 57731273252903) (lf 95667175669776) (lf 1396146124410372118)))) (node (node (node (lf 1543626759) (lf 66524816023605) (lf 1080992019110461640) (lf 10201096216)) (node (lf 12013723795) (lf 1876169) (lf 112434528969722038816768052) (lf 16912769148)) (node (lf 157232243326990) (lf 132505178546321) (lf 3473695) (lf 16912449632)) (node (lf 1071953480082833550) (lf 14832722075) (lf 3490145) (lf 1071953480082833550))) (node (node (lf 110511187435657) (lf 3959840795) (lf 1941613) (lf 117658213859356)) (node (lf 47832447049751) (lf 1646665) (lf 136905574121656) (lf 126456051843126)) (node (lf 1859747) (lf 7852433491) (lf 3162419) (lf 136355548954736)) (node (lf 132504104607919) (lf 12839492372788570325020) (lf 3285391) (lf 132504104607919))) (node (node (lf 13624500363) (lf 35738221977629) (lf 1974385) (lf 14362001438)) (node (lf 88520954929289) (lf 1679437) (lf 14020088509751603462204) (lf 12885450816)) (node (lf 819750800901554310) (lf 1540279456911376406) (lf 3473729) (lf 819750800901554310)) (node (lf 1089973376418857106) (lf 16309346531) (lf 3187075) (lf 1089973376418857106))) (node (node (lf 44533509398543) (lf 175926223011888) (lf 64329148424243) (lf 1335363)) (node (lf 10537361547) (lf 5436399631) (lf 3326211) (lf 16643981379)) (node (lf 837765199679471754) (lf 53332287234073) (lf 3457359) (lf 837765199679471754)) (node (lf 828762948696850582) (lf 1612345298024710182) (lf 9664225296) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 1071983720075411622) (lf 131951059927056)) (node (lf 7674638247921714299016) (lf 106115490054304) (lf 134706483716307) (lf 1335397)) (node (lf 1286173) (lf 1712209) (lf 3547567) (lf 126458199326806)) (node (lf 7315267629) (lf 119311441666201) (lf 3359063) (lf 7315267629))) (node (node (lf 11208302727) (lf 106115288719513) (lf 15906660555) (lf 131951596797976)) (node (lf 116558702747794) (lf 1630279) (lf 1117027414004498644) (lf 11677728814)) (node (lf 88521156264080) (lf 12470512450370236071954) (lf 3260709) (lf 16241279077)) (node (lf 62125695688749) (lf 122060556353738) (lf 3309923) (lf 62125695688749))) (node (node (lf 5033287691) (lf 103916399583387) (lf 16980517101) (lf 131951865233436)) (node (lf 118207768879239) (lf 14027399367) (lf 1024059) (lf 105565599039546)) (node (lf 1368103) (lf 14564368595) (lf 3424567) (lf 1368103)) (node (lf 131953275027600) (lf 16980353181) (lf 3506545) (lf 131953275027600))) (node (node (lf 2080514063) (lf 95509714816837451367415836) (lf 13577312604388730732592) (lf 16107044894)) (node (lf 6789122479188201341064) (lf 5436448781) (lf 139104597409980) (lf 126456722931776)) (node (lf 3825606697) (lf 999917878962077846) (lf 3195205) (lf 3825606697)) (node (lf 4094074901) (lf 893029) (lf 3416479) (lf 4094074901)))) (node (node (node (lf 1335435) (lf 35737953558569) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 1812127763) (lf 614467) (lf 134156727894194) (lf 16107044899)) (node (lf 121506840682651) (lf 6510223377) (lf 3522841) (lf 138552827412566)) (node (lf 1360113478899417126) (lf 977398781112287384) (lf 3539287) (lf 1360113478899417126))) (node (node (lf 13355835527) (lf 136352328261814) (lf 16040681643) (lf 10469228572)) (node (lf 47830836387863) (lf 98531217821732469624815622) (lf 66527500640313) (lf 102266795671606)) (node (lf 319523) (lf 16309215443) (lf 3162411) (lf 16912449637)) (node (lf 62126769446959) (lf 122059885199514) (lf 3457383) (lf 62126769446959))) (node (node (lf 10403029131) (lf 103366643761306) (lf 1135039063399366860) (lf 286750)) (node (lf 819738705199775878) (lf 15638077641) (lf 8389566573) (lf 12483076154)) (node (lf 56628540203047) (lf 16443449557) (lf 3211577) (lf 56628540203047)) (node (lf 92487031319405306755432466) (lf 1827031) (lf 3342709) (lf 92487031319405306755432466))) (node (node (lf 3154239499) (lf 139101174472861) (lf 1085498367919587536) (lf 11678277678)) (node (lf 17044376608779) (lf 14832738507) (lf 1949918) (lf 138551351017536)) (node (lf 7046897705) (lf 53332287348809) (lf 3342661) (lf 7046897705)) (node (lf 1396146674501828646) (lf 1941733) (lf 9663922192) (lf 1396146674501828646)))) (node (node (node (lf 1006706695) (lf 66524279136297) (lf 132506789404873) (lf 100065759117336)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 68727597867123) (lf 16643981347)) (node (lf 1288046537603203086) (lf 62128917192777) (lf 3359007) (lf 16107044960)) (node (lf 96218744414351) (lf 14967087259) (lf 3375457) (lf 96218744414351))) (node (node (lf 7305658333200028598407) (lf 4094124075) (lf 130857723052202) (lf 102265050841116)) (node (lf 47832446984211) (lf 127008023044231) (lf 1693419987324829752) (lf 12214599734)) (node (lf 1368227) (lf 1089988771796639890) (lf 3457327) (lf 136354877866086)) (node (lf 62126769446953) (lf 68725987057741) (lf 3309929) (lf 62126769446953))) (node (node (lf 13624270987) (lf 35738222026805) (lf 1958119) (lf 12482723870)) (node (lf 1253401) (lf 1486229663507824650) (lf 8389500989) (lf 133053390143546)) (node (lf 127005875364007) (lf 48934106488855) (lf 3375425) (lf 127005875364007)) (node (lf 133603213598867) (lf 193520556769360) (lf 3449251) (lf 133603213598867))) (node (node (lf 96216999387275) (lf 1581121) (lf 1990771) (lf 12483584058)) (node (lf 10404224881745549475850) (lf 15906611405) (lf 3260675) (lf 15435874371)) (node (lf 12550791339) (lf 66526963769429) (lf 3342667) (lf 12550791339)) (node (lf 101717107957927) (lf 1612345848116297798) (lf 100065222246416) (lf 101717107957927)))) (node (node (node (lf 2617368583) (lf 66524816023593) (lf 1117020816129425608) (lf 117657945423896)) (node (lf 14161207443) (lf 1745101) (lf 112434676543674628493180980) (lf 100067235512366)) (node (lf 1288046537603203086) (lf 131955422757064) (lf 3490079) (lf 15435874405)) (node (lf 1071952929991475342) (lf 14967005387) (lf 3514795) (lf 1071952929991475342))) (node (node (lf 1138699) (lf 3959775259) (lf 68727060930637) (lf 10469769244)) (node (lf 47832446984199) (lf 5436416071) (lf 136905573990584) (lf 131953610063926)) (node (lf 434217) (lf 6241853525) (lf 3277107) (lf 138554572243056)) (node (lf 132503030849681) (lf 16980353237) (lf 3375473) (lf 132503030849681))) (node (node (lf 112159850864778) (lf 68723839311925) (lf 62129722499121) (lf 786462)) (node (lf 101715631349911) (lf 5436448843) (lf 139104664527037) (lf 117660629778496)) (node (lf 1035927981531652258) (lf 1540278906820018198) (lf 3506497) (lf 1035927981531652258)) (node (lf 3825639475) (lf 1089997568963535010) (lf 3219847) (lf 3825639475))) (node (node (lf 10035389090457605750796) (lf 175926222979120) (lf 7718330451) (lf 14362632278)) (node (lf 12550643867) (lf 183623811153990) (lf 3350935) (lf 16912449603)) (node (lf 3288703019) (lf 66526963769369) (lf 3490127) (lf 3288703019)) (node (lf 101167352135846) (lf 128108608643271) (lf 9664462864) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a3a3c32f06c1 0x1a823a4c5ff0362 0x17ea350c1b10372 0x17d635085f5035e) (w 0xa92350c30d05fd 0x17a42d5474b859a 0xff43a6c5570b57 0x1d462f485168e9f)) (q (w 0x1d5608c87538aae 0x16b429ac5d70a69 0x1c54205871a8eaf 0x1d6e2f485568eb3) (w 0x1cf438b837f0c4d 0x158628385608ebb 0x1d7e2d685d70a35 0x147c13f85050abd))) (q (q (w 0x1d8e075824c8ec3 0x156c3b2c5d70ba9 0x17542eb85c08ecf 0x12d428385da8b83) (w 0xf7420047698a42 0x1db61c382a48ed7 0x16623b7c5e90a65 0xf5c2eac5d50bae)) (q (w 0x12c23b9c4b50ee3 0x1d442cb47758816 0x174a3bcc11d0eef 0x17a42cb477b8bd2) (w 0x16be28185ae8efb 0x15123adc75b0a65 0x81c100477b8ef6 0x1e062f485be8eff)))) (q (q (q (w 0xf5a3c1c5d50969 0x141c29047858b2e 0x15a42e885b88a43 0x67a222c297088a) (w 0x5c412745b982ee 0x46c0c880eb0f0f 0x14ce28485170a66 0x1e2606281550405)) (q (w 0x9fa3c5c1d30495 0x171428e478d835e 0x31c1b3478f8a6e 0xf5c257846a8f23) (w 0x155c2cb85bf04fe 0x4ec0eb80128f27 0x14f62ee853c8f2b 0x1e5e16382cd06cd))) (q (q (w 0x1d8a3ccc78f0235 0x2b408e476384aa 0x1e76223846e8f37 0x114c20a81570805) (w 0x1e8625084908f3f 0x4723d1c4470865 0x12ea3d2c27d0ea6 0x19fc009441b8836)) (q (w 0x1ea62cf859c8f4f 0x1eb61ea87ab8abe 0x15fa3d7c5c50af9 0x1ec629c857f8b3e) (w 0xf523d9c5010a8d 0x179c2a847b58eee 0x1ede3d6827c8aa3 0x4a3dcc69d0025))))) (q (q (q (q (w 0x1a0c009467b8cf6 0x19de33b80128f77 0x14ac14b84ff0add 0xe0e1c1876c8f7b) (w 0x14da3b6c7ab04f9 0x15740c985378a06 0x1a2634480128f7f 0x12d23e0c5e90a89)) (q (w 0x1f042ab47c38ece 0x152a3e3c1f30f8b 0x147c0f987c98a0a 0xfbc1f884e48f97) (w 0x16262eb85888f9b 0x1f461ae87cf8a36 0x174c2c3c5e90b0d 0x145e3c085168fa7))) (q (q (w 0x17223eac7b30a35 0x7d23ebc46b0a0e 0x4a3ecc51f0f92 0x141c29d46738ce6) (w 0x1f6e2c4857a8a0f 0xa923eec30306ba 0xdc436147df8786 0x165a3f0c6b70d6a)) (q (w 0x179c2f247e38b0e 0x1416282851e8bcb 0x1adc37082130e35 0x153c2ef85248a3f) (w 0x1a740a247e58286 0x1f9e135869d8e62 0x14fa08bc7d1022d 0x13e629381cf09f2)))) (q (q (q (w 0x19fe382867f0289 0x92a3f4c565052d 0x139a3f5c1390276 0x5143f6c3ef07e2) (w 0x1fbe34e87eb8fd6 0x13fe0a184ff0a55 0x512295c4a1097d 0x1fc609b84bf07e2)) (q (w 0x1fce1f583f1091d 0x92a3fac26b0499 0x165a3fbc24d00b2 0xcc41b247f98ede) (w 0x4dc09d82048ff7 0x1ffe0bb81988ffb 0x10d2400c4a1091d 0x1efc13e480387ba))) (q (q (w 0x17a62f48578900b 0x202618188078b2e 0x202e39c84150e7d 0x1472406c5ad07f5) (w 0x1404406480f8f5e 0x1a0c38981448a03 0x14d629a85468d07 0x1c142a3c7d10239)) (q (w 0x175c2bd480d8cc6 0x1f763ee865c9023 0x204e0ab845b0809 0x131c33481d30cad) (w 0x193240ac66d098a 0x191240bc25b04b2 0x1b5a40cc6d304b2 0xfea40dc64904b2)))))) (q (q (q (q (q (w 0x1d8408e481d8816 0x140c2be8302903f 0x1f763ee811d0a3a 0x1cac112c7e50449) (w 0x208633780128fcb 0x12323fec7fd0025 0x472411c3eb07e2 0x582412c1930f1e)) (q (w 0xb3c20f4161826e 0x1912413c47308e2 0x20a6369866501e2 0x20ae1f683f10979) (w 0x20b606081d10401 0x20be16682d108e9 0x9fa418c5030b85 0x155c13d4833835a))) (q (q (w 0x14d629a8194906b 0x148c41bc5dd09e1 0x12ca41cc143000a 0x126425a44b38812) (w 0x20ee1bf84b48933 0x20f60c8875b04f9 0x13c627984f10009 0x13ce284854503e1)) (q (w 0x14260f9877b096d 0x9342ab825504f5 0x844109862a8ef7 0x1e1e12a8786907f) (w 0x20ea420c2190969 0x53c1fe483b8432 0x4f41f583de9087 0x2116109827e87bf)))) (q (q (q (w 0x10d2423c40b096d 0x1e042bc4849888e 0x170c281855c8af3 0x125412a84e88a07) (w 0x1e0622384e48b87 0x1f7a425c2130cb1 0x21361d387df877e 0x213e0808331075d)) (q (w 0x7c2428c34f094d 0x93a3e2c27b0f8a 0x4041d448538736 0x215e1a5833690ab) (w 0x216612a843d09d5 0x7ba42dc41708dd 0x17742c1485d829e 0x15ce2ee85728b07))) (q (q (w 0x181a42fc26b09d1 0x6bc355c6ab035a 0x17d435548618316 0x218e10c86ec8d57) (w 0x16b2432c32f075d 0xd41b445d78bae 0xd3415248678062 0x107e20f846e90d3)) (q (w 0x81c10c82030d61 0x12a625484ba90d7 0x12ea436c3750969 0xb6c1d7486f883a) (w 0x21ce29b819090e3 0x81229dc7d70a75 0x185400947d782c2 0x21d63d981f08c2b))))) (q (q (q (q (w 0xa5c00288370ac9 0x20de27084aa8acb 0x94a43bc1d30409 0x1ef40a1487983a6) (w 0x21ee1a784e48f7b 0xf5a3b6c76d07a5 0x167c2e3487d8632 0x2206197836490ff)) (q (w 0x220e1e182d90755 0x12323c8c3830f21 0xcb41d4888586a6 0x22261b983d2910f) (w 0x222e1b482c906c9 0x223634f80650bed 0x11ec27cc4f90285 0xcbc39d488f83c2))) (q (q (w 0x115c40148918992 0x4643e7835a9007 0x22563bb83d29127 0x225e1d782ef0751) (w 0x124a44cc0af0231 0xb1c202489b83a6 0xf74246489d859e 0x7c43ea811c913f)) (q (w 0x228e132827a9143 0x9ea452c489094d 0x105423a47c38f86 0xf5a454c4ed114f) (w 0x22b61ae88ab8fc6 0x11d2457c123050d 0x12dc0d088b18812 0xf5a459c22104fe)))) (q (q (q (w 0x22de08d88b58eee 0x46245cc067061e 0x1dc425b48bb81e2 0x1f423b8c40b06fe) (w 0x22f644c80af06e6 0x167245fc44b0865 0x74c247459d90fe 0x230616d843a90ff)) (q (w 0x230e1eb880705fd 0x1f260f887c90b19 0x7c2462c255049d 0x19bc0a248c78faa) (w 0x1f3c08e466f8d52 0x22d408c46a986b6 0x232e18684629193 0x2f4466c7d10231))) (q (q (w 0x23460bd8878919f 0x22ba469c30b07ad 0x15bc14b48d584d2 0x46246bc3090adf) (w 0xf6421d48d981d6 0x15163be854491b7 0xd822c6c59f0b19 0x1584451477d8576)) (q (w 0x158c2a648dd8b42 0xd8401983648a9b 0x118c2ce83d091bf 0x1df646f877c91c3) (w 0xf4a471c30d08d1 0xc40b048e586d6 0x462473c1ff0402 0x102c1fb48e9817a))))))) (q (q (q (q (q (q (w 0x16642c4835a91d7 0x15a62b4829691db 0x23be20180350571 0x105425d48f18802) (w 0x23d625084e491e7 0x23de0b882d5086d 0xf4247cc7df11e9 0xa5a47dc35d0fc6)) (q (w 0xb641d3456d8ada 0x23fe255848c91fb 0x12c2222c1870889 0x201c1ea49018baa) (w 0x241603389038602 0x15f42e2851d0235 0x241e03383030afb 0xf5a484c45109dd))) (q (q (w 0xd341d3490b9012 0x243e08183ae921b 0x7c2488c0af1159 0x114420f4913817a) (w 0x245618388c2883f 0x139248bc42b074d 0x23741e94919877e 0x16b640885ac91bb)) (q (w 0xe9a408c2690499 0xab4350491b85e6 0x247e16c82a4923b 0x94a490c7d306b1) (w 0x8843e1492381d6 0x249e033811a924b 0x24a6100803103fd 0x77204cc099014d)))) (q (q (q (w 0x4dc0ae40a78276 0x7761f884a682bb 0x5f20edc13b03b5 0x4dc0b1417d8272) (w 0x76609d81d882c7 0x1072253c3f10955 0xfb4210441d87da 0x113e1f7844e8843)) (q (w 0x1aaa255c3cf10c9 0x4dc0af46ab84ee 0x21461f8885082bf 0x20da432c3f11149) (w 0xf94207483786a6 0x127e1f4849e881f 0xb5a157c28d055d 0x4c40b942d7851e))) (q (q (w 0x10461f2841082e7 0x1272209c3e50825 0x4cc0e7449d87d2 0x54e0978152839f) (w 0xc9a221c3e70885 0x4d41ed43278522 0x22963f387ee87b7 0x21aa3f2c6970fc9)) (q (w 0xfa4447486b8442 0x2e0058144911f 0x1227dc4fb0009 0x13d400244fd89fa) (w 0x1627b800489eb 0x50a27bc5230285 0x149c0a145238a4a 0x50e29481428a4b))))) (q (q (q (q (w 0xa5a293c567052d 0x178426542978ad6 0x132e2f184ca8a53 0x142a28ac5e70a29) (w 0x167c286450b8b8a 0x143e2b1850e8a1b 0x14ba2b1c5dd0b45 0x177c291452f8bba)) (q (w 0x149e2ef85268a47 0x13d22b3c5d10b49 0x17442b444f58ba2 0x162de80048ad3) (w 0xa5a292c5bd0a49 0x16542c942978b7a 0x13ee2ca84fa8ad7 0x144a2b6c5950ad9))) (q (q (w 0x155429845138aaa 0x150e2aa85428a63 0x4a27ec55509f9 0x4f40094137826e) (w 0x4b60968012827b 0x4a09cc1390025 0x19f4009413b8276 0x164e34380128aab)) (q (w 0x4a2cac6510025 0x1a54009459f8d1a 0x169634880128b47 0x4a2dec6330025) (w 0x17cc00945c58d32 0x3e00781448027 0xf6a008c0110289 0x21920a2c3e30526)))) (q (q (q (w 0xfc441b43db8696 0x174613587ea87c7 0x1dd22eec133111d 0x2c09d45df9242) (w 0x96413d45e1801e 0x2404f87d68bc7 0x17ce2b0827c8bcf 0x1502281c50308d1)) (q (w 0x1f4c1ad463389f6 0x1d9425b4651896a 0xd24442467d8a36 0x123c1a584928d0f) (w 0x1a462be83048d1b 0x13f234ac45309dd 0x1a6608e80bb016a 0x11a241bc26309fd))) (q (q (w 0x68413e48659062 0x9fc3b384b6910b 0x11bc0d084090ecf 0x15f4180488f88e6) (w 0x248603383110afb 0x224a495c26b09d5 0xadc1b4492d815e 0x24c62b0827a925f)) (q (w 0xd9a328c0b10ca1 0x2c41ad49338152 0x24de0168136926b 0x16da328c2190ca1) (w 0x170c25a49398ada 0x15842e9893b84f6 0x16ea49ec58f0b0e 0x103a221c4430ada)))))) (q (q (q (q (q (w 0x45a2ddc5230b6a 0x228a08bc2ad00ce 0x1294272493f840e 0xc8c16a83a69283) (w 0x179e05285e69287 0x251607581c90499 0xa22457c227115d 0xbc1b449478342)) (q (w 0x252e0b7840e9293 0xf261e483cb0549 0x10021e5c34d10f5 0xac4229887b882e) (w 0xb1c237494d87ba 0xb3c238494f8596 0x115c3b542cf88e6 0x25460e084748ed7))) (q (q (w 0x254e22b83dd0865 0x12c425b81e5093d 0xb8c17082fe92ab 0x11c00e84fc92af) (w 0xc9a4acc30305fe 0x256e1ac835d0122 0x24419389590b09 0x12d2048c35906ba)) (q (w 0xf5a4a5c4b11296 0x16441de495d8f52 0xb6421945918ad2 0x704145495f8892) (w 0xbfc02382d692c3 0x11443ce49638606 0x24be066892e8f3b 0x118c23582e90889)))) (q (q (q (w 0x1eac1e942e98816 0x16824b2c27b088b 0xf3c27749319262 0x25a607e84aa92cf) (w 0x21c24b5c0c91101 0x115c27748718206 0x40c16d83aa92db 0x40c16d83ac92df)) (q (w 0x258c4ac857692e3 0x25d623c835a92e7 0xad60ad82b5080d 0x25de20382cb0805) (w 0x13aa476c8ed07a5 0x9643b64979888e 0x25f61dd83d292f7 0x25fe25a84d304f5))) (q (q (w 0xda24c0c40912a1 0x25742e349838152 0xadc1b3446388c6 0x261e0ed8252930b) (w 0xd824c4c2b306cd 0x1ed408c498b929e 0xb34168879c931b 0x26461e78908931f)) (q (w 0x1144223898f1315 0x264e07d824e9317 0x113c219499582f6 0x26660e981fe932f) (w 0xf522e1c5c304f5 0x81c13d499b8776 0xf141e082a4933b 0x267e17b844e8783))))) (q (q (q (q (w 0x15ce4b185730fd1 0x572208c9390821 0x258e2018401006a 0x93a4d0c0a70409) (w 0xe0415249a389c6 0x3344c24381870a 0xecc1b683d0934b 0xe341c582a4934f)) (q (w 0x26a62bb82d68717 0x105447983530951 0xd34179874a8953 0x23ce11684c08e97) (w 0xea24d5c25b04f5 0x9bc27549ad81f2 0x22fe16c88be935f 0x112c27582470871))) (q (q (w 0x76a4d8c2d91106 0x137c125824f0142 0x13b44d849b3884a 0x115c1ef49b1917e) (w 0x26de4d884ef136b 0x8124dcc4fd0aed 0xc1c45449bb83a2 0x26f6204879c9153)) (q (w 0x4624dfc3350925 0xbc41d349c1815a 0xf0c47a49c385ee 0xf3c4e18380938b) (w 0x8ac25f49c3865e 0x27260e9824c938f 0x270e1c089c31389 0xa5419289b905ad)))) (q (q (q (w 0x2441ac8047003a 0x17a42c386a10606 0xc341e888fb0b2e 0x11e0e988e6803b) (w 0x21be14d84a510dd 0x24d247dc4a50549 0x2504152493586e6 0x3bc34c49418fbe)) (q (w 0x167423446998236 0x27161e083aa9373 0x7c22eac5d507a5 0x2f408e447d88fa) (w 0x15b42e6849c9397 0x27361778868893b 0x23424e7c4090809 0x32c1b249d18206))) (q (q (w 0x4041d749d38666 0xf2c15249d5866a 0x94a1e5c447131e 0x15b42e649d783ae) (w 0x276e1b883d693b3 0xf5a4d6c3351359 0x167423549019202 0x277624b87c28b3b)) (q (w 0x113427284b908dd 0xc644dc887c8973 0x21f62ce83d68633 0x26e6018809f026d) (w 0x6424efc17b049d 0xeec46e49e182e2 0x9941dd876c91bb 0x279611086c293c7)))))))) (q (q (q (q (q (q (q (w 0x1aba4f3c17704a5 0x8844b249e9898e 0x1d6c0c849eb86fe 0x3cc07a84fc93db) (w 0x68c0d484f693df 0x68c0d4814293e3 0x44007867293e7 0x3fc12749f58d76)) (q (w 0x27d600589f493ef 0xd1e1a783470919 0xd1a4fcc177049d 0x28c1d349fb87ba) (w 0x2bc2a349fd8756 0x27fe40383008a8f 0x27d24aac9d912a9 0x75c12649d98d76))) (q (q (w 0x6bc205876693eb 0x133c3b287748ecf 0x102c1e888e10b32 0x93c050824a899f) (w 0x73c263849e91c3 0x15060f085410b9a 0x84428f83890c41 0x28063ef83a88b9b)) (q (w 0x1422501c1470325 0x10042038409028e 0x14ee29d81928803 0xea2502c2ed0641) (w 0x9fa503c2a5069a 0x27409d47c78f8e 0x282e0ec84929413 0xda41b282c90575)))) (q (q (q (w 0x124a506c3310577 0x60441c4a0f865e 0x284e1978a0a9423 0x80a503c897140d) (w 0x4dc0cf4a1582ae 0x8443e34a178272 0x28660ae84068f8f 0x10ea2e6c5cd0d6d)) (q (w 0xb442024a1b82fa 0x287e15882a4943b 0x1cb2510c1611341 0x14bc27b4a239056) (w 0x1d6e3ad818e944b 0x289e2ab87c103dd 0x10e2486c42b1219 0x28a616c83ab05ee))) (q (q (w 0xda41b282b1140d 0xac615883669457 0x243c19b83490755 0x28be1a48336945b) (w 0x2802518c14f0e29 0x22c2519c2a5065a 0x98c3de48b1860e 0xe641218438946b)) (q (w 0x214a51bc4e509ce 0x13b41d5485389c6 0xe7c2774a398876 0x91451c4a3b8846) (w 0x13a2429c85309d2 0x109412184ef0726 0x76451b8a3b10a6 0x1284247848d014a))))) (q (q (q (q (w 0x12ec1f685e0884b 0x10d4178843a90a7 0x195c188890685e3 0x1d42f74a378bf2) (w 0xab41814a3980d2 0x28f6188846a9477 0x1ada231c30d08c5 0x27fc1eb4a319462)) (q (w 0x2f41ad49ff861a 0x1076168841c947f 0x72520c2a10bc1 0x9241d582ad0762) (w 0xfbc219843909da 0x1f72521c6f50d0a 0xab41868075017a 0x13bc22c866f0cc6))) (q (q (w 0x1c143898a43073e 0xa9435d87250e42 0x2940ec8a4106d6 0x18c06980368fbb) (w 0xd642c587af060a 0x197201bc36b055a 0x15243d7830100ea 0x1c040a7830d03de)) (q (w 0xdc35a86a50e12 0x1f2449a4037840e 0x1c5435e86250162 0x57c01b80d38e0e) (w 0xb6c277813b08b2 0xc8c0e482d5073e 0x19ba01bc0a5040e 0xedc2b9415f90ba)))) (q (q (q (w 0x1b14186801d134e 0x1acc35c86bf0d6e 0x1ebc2cb815f0ce2 0x163c2c585870a9a) (w 0x7be1b582ad06b2 0x57c186895d0a95 0x7bc35a87090e02 0xdc4cb845901a6)) (q (w 0xaf4164838d05a6 0x11dc1978a410fba 0xdac19181c9084a 0x107425e8207068e) (w 0xde247848d014a 0x1b5433380f10c8d 0x57e263871c81a7 0xfbc2f041ef8d9a))) (q (q (w 0x25b41cf8953057b 0xdc247848d014a 0xe7c15e8432806f 0x29401b890908a2) (w 0x228201bc48f091a 0xdc42942bd817a 0xde247848d014a 0xc02169c32f0919)) (q (w 0x113c21a441d861a 0x14042bd454985e2 0x1962280c2ad123a 0x11fc1fb46a580ea) (w 0xab42c385ab06b2 0x1f7600585a288ff 0x19da429c729001e 0x2176368800f0016)))))) (q (q (q (q (q (w 0x2c09c81370331 0x198c0074935801e 0x265e331800a92bb 0x25764cb895d0b29) (w 0x66c0cc8053126d 0x2176008885c926f 0x24d2470c8e1126d 0x238412749358022)) (q (w 0x24de080893691c3 0x2576331801112b9 0x2c00780110cf5 0x1a3425349978dca) (w 0x116449b468d891e 0x17562ea84b4926f 0x101a15cc9770571 0xab436f4a4187ba))) (q (q (w 0xf742014a438dce 0x291e1538406948b 0x11c2524c80707ad 0xccc15d4a4b888e) (w 0x293e18783d6949b 0x1822528c4570809 0x139a529c60d092e 0x11642dc4a558942)) (q (w 0x295e0bb843a8b73 0x296614e83ed11e1 0x3400487950d19 0xc661bf831894b7) (w 0x29761b288df019d 0x67252fc275049d 0x2824276802b0062 0x13aa530c20303fe)))) (q (q (q (w 0x3f41d54a638fbe 0xc341ea4a6585b6 0x1196205846494cf 0x29a61ac87db05fd) (w 0xa12535c26d13ed 0x21642344a6d84d6 0x166c2b0883104fa 0x216a42cc3d70b42)) (q (w 0x114c238485b88a6 0xf1c0934a6f882a 0x29c602d8104824f 0x13a2539c4c90cd1) (w 0x111c2734a758fbe 0x29e618e82a494ef 0x1daa53dc0ff0751 0x28aa53ec2d10592))) (q (q (w 0x1ec40c94a2b879e 0x29fe263866c8f63 0x13aa328c3750ca1 0x29fc32b4a818762) (w 0x1c4c1b88a229507 0xdc41ba8620950b 0x18ac1b9871a950f 0xdfc30f4a89950e)) (q (w 0xdfc3084a8b8e02 0x2a24545870c951b 0xd84165877c951f 0x15602a81989523) (w 0x672549c45909dd 0x23dc180405580aa 0x17bc51c830f0322 0xe3c25d46538ca6))))) (q (q (q (q (w 0xa741f882a307da 0x23de22d84ee871f 0x11a254ac3b10751 0x165c2df83d109aa) (w 0x13541e84a978bd2 0x5cc29885769533 0x644263804d05ae 0x110454c85a10a0e)) (q (w 0x5ca21fc469087e 0x15dc2b485310282 0x1341db82d70aea 0x64426389a707a2) (w 0x17242e385070f52 0xc0c14782a9087e 0x5061868a970602 0xf9414682a90821))) (q (q (w 0x112416c843687a3 0x10fe18686be8823 0x1eda220c30d07ad 0xf3c3a3444984b2) (w 0x15de228895e8a63 0x2a2a2e3c22713b1 0x128c48c4747950e 0x178600885e08f6f)) (q (w 0x292a2a0c47b0a81 0x9dc2e6491988a2 0x23fe41188fe8b9b 0x1272437c2a310dd) (w 0xdcc488449d87d2 0xf4615683d09223 0x26da4afc3c31361 0x1a418149a78786)))) (q (q (q (w 0x21724d8c2ad061e 0xac4a4485d8da2 0x1c00481049293 0x1dac1ee88ee936f) (w 0xfb449a866e8ed7 0xc3c30648ef88ea 0x2a1e18785ec9497 0x1c3a545c2ad07f5)) (q (w 0xfbc2384a97898e 0xab439c4a9987da 0x2a761eb865e9537 0x2a7e22a8157104d) (w 0x100e20189770841 0x108639c840b0e89 0x10cc550c05d02f9 0x2a844a94aa3886a))) (q (q (w 0xa0427348039006 0x2a9618885fe9543 0x2c0078011142d 0x3c00885c4954f) (w 0x101a554c72d0016 0x5dc47042b98572 0xd2e1a583649557 0x932556c09b019d)) (q (w 0x74c3464aaf8136 0x1ca424b87309563 0x125c4294ab38e5a 0x3c00885c50f72) (w 0x4f2559cab30016 0xfac005800f0022 0x2ade0088136956b 0x27da2a9c5250aa5))))))) (q (q (q (q (q (q (w 0xcbc46f49f784d2 0x3bc07684fc9573 0x2af607f83aa9577 0x165255fc10304a5) (w 0x66a560c82d0f12 0x94a561c455037e 0x1e40cf4ac58bc2 0x10dc4da8438958f)) (q (w 0x80404d8252936b 0x2b2e01982029593 0x74c4cc80310401 0x2b3e2f08200959b) (w 0xf3c1b44ad18062 0xda4164886895a7 0xb241c8486986ca 0x2b5e0aa819e95ab))) (q (q (w 0x2b2255fc5e1157d 0x116421d4ac983a2 0x2b6e0d885ee95b3 0x7fa56ec0cb0401) (w 0xc8c54a4adf82ae 0x2b8621883ac952b 0x242571c3070605 0x23942604091855a)) (q (w 0xdd4058850891cb 0x7340f845098432 0x16402e84aa95cb 0x3c008861480bb) (w 0x188e311800b0c46 0xbac0c4816d0f79 0x20413e827f07aa 0x142c2ab859700fe)))) (q (q (q (w 0x14743a8836f06da 0x19c18789271172 0xb141b687bc95cf 0xf54175818902da) (w 0x20413e827f07ae 0x142c2ab859700fe 0x4e203fc51d0ea2 0x1a32040c0110016)) (q (w 0x626114816d956a 0x13a2162c7570325 0x11b4261838b024e 0xa1c27383ef089a) (w 0x2122093c2850382 0x44007800b0272 0x114409383f1156a 0xbae264885c824f))) (q (q (w 0x1784400885304d6 0x12b45118011156a 0x7041904127824e 0xfb41f78a9908de) (w 0x12f2237c29d0542 0x24e420944bd8942 0x130e18d82a48827 0x92a285c45312c5)) (q (w 0x1144424475784d6 0x212655a81390f7b 0x2ad4119817d0f79 0x9ac273417d8316) (w 0xfc40be86d11273 0x5f622388490016 0xfc41f68aa11231 0x49c223817d001e))))) (q (q (q (q (w 0xfb4140891882fb 0x139c093817d0022 0x111c0be801107e2 0x115454c8934824f) (w 0x49e093866f037a 0x5f605e80ad0c3d 0x186432b80af0d95 0x185c05786b48da3)) (q (w 0x2b4312417d82fa 0x3c00946b5829e 0x44005859e9093 0x214a550c721001e) (w 0x53c4124ae98022 0x1b0c0a7873695d7 0x225c43483a895db 0x14c2577c3cf065e))) (q (q (w 0x14c2165c2cb05a2 0x2a42166c2c7059a 0x2734343853107fe 0x225c25582cb054a) (w 0xb2e19783cf0752 0xffe53380750ef1 0xab4343c0750609 0x2bce05e81f295e3)) (q (w 0x64c0c780451421 0x2bde03a865e95eb 0x209257cc1af04f9 0x19440f4afb80ea) (w 0x150c2e74afd835a 0xfc41f684ba8a87 0x21842fa86e88b9f 0x21860e984908beb)))) (q (q (q (w 0x114422381c108e5 0x2c061d9856c95ff 0x20da581c22104f5 0x1140b9483784be) (w 0xedc1d9856e808b 0x63c0228192960b 0x234e1bd88d2808b 0x2152580c3b71601)) (q (w 0x5e40cd4b07866a 0x2c2e27e8b049613 0x13c2586c0750235 0x3c431e44f181ea) (w 0x2c3e1d883a68c7b 0x7d251ec1b91479 0x11542774b11828e 0xf5421e8a809627))) (q (q (w 0x157c41887a908d2 0xbdc1c54a818aba 0x128425f8a5509d2 0x12ce24a84b294ab) (w 0x2c5627182cf0fbd 0x46a016c02d02c5 0x8f408c41638ea2 0x8d443a4b178ea2)) (q (w 0x8e443ac1190a36 0x2c6e58b85569633 0x29ba58ec4c90e15 0x2c743654b1f888e) (w 0x2c8e13884e89643 0x13a2592c4950f01 0xc343b84b278942 0x168429089269653)))))) (q (q (q (q (q (w 0x2a5c3654b2b87aa 0x20bc17b82a4952f 0x11b4285482f88e6 0x13c2236c3dd1006) (w 0x112c47c44f181e6 0x1092285c38d0716 0xd0424f480387ba 0x114c44e885a965b)) (q (w 0xb3c3db84c2913b 0x111c22884c388e6 0x1c403584fa965f 0x2cce05281d89663) (w 0x111c59ac45108e5 0x2ce60be865c966f 0xae2417c34d105d 0xc6c53c4b3b87ba))) (q (q (w 0x1dbc501820294f3 0x9f43d285570152 0x15602a8a609407 0xf223d3c0c10f4d) (w 0x14ac25e8b2705a2 0xf261d8878085a3 0x11d225ec31d10b5 0x130218ec417063a)) (q (w 0x105e1158419071a 0x80a42dc1d5137d 0x6424dfc1470152 0x298637781ad00d2) (w 0x1b1459ec21304f5 0x84c31a4b3f8dde 0x18ce31981ce9683 0x1f0a5a1c0671395)))) (q (q (q (w 0xc3c3c24b4589a2 0x2d1e0bb819a8f0b 0xaf43a881c90ef5 0x954555477b9396) (w 0x272c32c821304f6 0x16842b0852113b2 0x19f6204867c9557 0x2aae0318aab149d)) (q (w 0x272c3c2c7510f09 0x2d2e361866b1693 0x50a555c0631556 0x9f4104820f0366) (w 0x6d403f41b384f6 0x6cc131825f09fe 0x155c1ea8b051602 0x6ce4e587510b2e))) (q (q (w 0x1bb43a2866b061e 0x1f8437e872b0d2e 0x18c555837106de 0x21120dac355168e) (w 0x1e1c0c8425f835a 0x16842b0850704fa 0x194131c30f07ae 0x1e1e3588655035a)) (q (w 0x21162af87a9149d 0x211412f8b490cb1 0x3fc3c34aab9472 0x1945a547879556) (w 0x28d23c3c7870cd6 0x1e9418a8209041e 0xc5605e81b3103e 0x1d1433581ad00ca))))) (q (q (q (q (w 0x1bf439586970dda 0xdc41b7836d0fc2 0xd540da866f0f0e 0x9542f941b58256) (w 0x5dc1eb824f0b42 0x1ac407f81a1061e 0x28d6422827e8be7 0x1de41eb4b478426)) (q (w 0x2f418780671693 0x6842f98b470cb2 0x19407f82628be7 0x19bc55586b10caa) (w 0x2d2a131c1a10be6 0x98e131866b00ce 0x1d1433580670629 0x1bf439586970dda))) (q (q (w 0xdc41b7836d0fc2 0xd540da81a104c6 0x55409d41b58256 0x47405482010406) (w 0x51c0c64263905a 0x2a4127820302e2 0x46c08e825501d6 0x1584283852104fa)) (q (w 0x1a1437a84f4831b 0x5d407b8ac50a22 0x98c05d80b5007e 0x41c119811b023a) (w 0x293a01fc78501fe 0x19bc0d6818d0b42 0x2b0201fc95d007e 0x19bc0cd817500ce)))) (q (q (q (w 0xfe01f80631472 0x148408e80a9159d 0x19c1eb83158b42 0xfc3728659061e) (w 0x1560aa8054807f 0x3ee0ba80fb1589 0x98a2f9c1751325 0x98e2f98ac100ce)) (q (w 0x98c12a827d132d 0x293c2d085610a42 0xfe01f81c30342 0x1712131c4c50dd5) (w 0x15602a80fb81f6 0xc0c1ab84d90f49 0x16042d0830f07aa 0x19bc0d68065031a))) (q (q (w 0xdc43358a8500aa 0x20b43c480fa80ab 0x1bb43a280550386 0x20b401f8371150a) (w 0xf4a02ac12b036a 0x3ee25a827b09b6 0x1d443b285570b2e 0x174c07d41b58a36)) (q (w 0x152c3e087a90aae 0x1f0c24d81ce81f7 0x1412a853f13ba 0x7c0e48093049a) (w 0x2bcc0f880eb0086 0x17bc05e89cb11d2 0x17dc10981b501f6 0x18342f885fd0466))))))))) (q (q (q (q (q (q (q (q (w 0x1822002c3710bf6 0x21220e1c999098a 0x20b430181c315a2 0x183430580050387) (w 0x126e117805580aa 0x1ca2002c0050c15 0x277455a8a1714b6 0xc3c3b944db8102)) (q (w 0x136a29fc8771566 0x94c12a819702ea 0x14fc0fb8155049a 0x28d20cbc0ff040e) (w 0x81c0cb866f035a 0x4dc10241978256 0x1784008800b001e 0xdc40cb873103ef))) (q (q (w 0x136e07f8ac4832f 0x14fe4cb81971551 0x14fa3c2c30f07a9 0x14fe02a849b01be) (w 0x126c29f860303ed 0x9ea02ac05501be 0x155c47483d30216 0x152c3e085050f52)) (q (w 0x23a44a281f08937 0x2f410981b501f6 0xdc413a895d13b2 0x251613a824c8a7f) (w 0x11840d084750e7d 0x155c25b827f0812 0x146c3a883070eca 0xf5a4c9c1191192)))) (q (q (q (w 0x1ea44e5835d05fa 0x155c2af87510b0e 0x3ac1268255167e 0x126c0f881c91326) (w 0x19343368213017a 0xdc429f89dd8d8a 0x1540908aa90a7f 0xf7419c88fe946b)) (q (w 0x290c26283270dd6 0xc8c0108abb0b0a 0x23a451f835d01da 0x165c29085871396) (w 0xeec05e83d30b42 0x1bb431c86b106e2 0x19e436e86590dde 0x3bc27d402186aa))) (q (q (w 0x47408d80bb016a 0x50c29080750673 0x6a40d1821d0b42 0xeec4f188dd07a6) (w 0x1ae433886b30c6a 0x144407b4a5b86e2 0x2aae049851189ea 0x18ec318814d00d6)) (q (w 0x2bcc0f8811d0232 0x2f40da80fb11ba 0x3ee1b88a5b0426 0x1954317821311b9) (w 0x207a07dc37101f6 0x7244a2414d80ea 0x126c4c981f101d6 0x3ec4ee449b817a))))) (q (q (q (q (w 0x272a07dc23306e2 0x28d4010499380ea 0x2afa4eec0550242 0x190c2de8a3582ea) (w 0x25140e9885294b7 0x804124819a957f 0x46408d80a900c6 0x40c5604b4781d6)) (q (w 0x14842628abf168e 0x278c1e981a10b42 0x1e244168a5b0776 0x1cc451a87b894b7) (w 0x1e24416837114b6 0x236605488d8946b 0x155c10082530ea2 0x66c0d0827d0bc2))) (q (q (w 0x1714132817500ee 0x1cb43a2864b0cd6 0x28d64168789146a 0x74c52dc4c50c91) (w 0x652560c945157f 0x2d2e08e8b478f1e 0x51c0548b4d82e2 0x2d3e0ff820104a6)) (q (w 0x2afe3378075157e 0x40c2de8acd14b5 0x28d4416862f157e 0x74c39485e0957f) (w 0x27ca5a9c94516a3 0x1a4c39386fb09f6 0x2a405a820103a6 0x46c08c806b00e2)))) (q (q (q (w 0x40c566859496ab 0x2d4c0758b550cd2 0x8742d08521098a 0xeec4f188dd07a6) (w 0x28d4337882d157e 0x5ec52f4abf86e2 0x234c185880896a7 0x17845a748098552)) (q (w 0x1cc451a866f00ea 0x10ea5aacabf0cda 0x9240ad8b5787be 0x2b3406282010406) (w 0x2d5408183a30f72 0x2d3a55fc82d157e 0x19bc0e98b4f80ea 0x2d66262874096ab))) (q (q (w 0x1d143358a3516aa 0x4da51ac121157e 0x2d564cc8acd0206 0x13c2ab8885010d) (w 0x17143a8830700a6 0x3740628119131a 0x13e075866b0152 0x17140ad83a316ad)) (q (w 0x80410182490206 0x99451a8b55009e 0x2afc3a2864b0776 0x98a027c82d0242) (w 0x23644a240dd83a6 0x168429080dd0402 0x18e41dd837107a6 0x1964131c6ed0dde)))))) (q (q (q (q (q (w 0x15409089dd009e 0x236646e8ac0910b 0x16642b0876512fd 0x2c2a4bfc2070b42) (w 0xf4c1eb806d0616 0x46c05d80b512fe 0x8bc46c80eb0232 0x18ec32086310c5e)) (q (w 0xdc410388dd036a 0x1bac1d0886091b3 0x1d9425a8495092e 0x3741e989450b32) (w 0x236431c80210776 0x126a06ec371040e 0x19343778371040e 0x126c0fb86c48937))) (q (q (w 0x37606e87310cda 0x2d417380410ac9 0x46c08680bb0083 0x74c4a280eb0232) (w 0x1ea41ea822f16b2 0xdbc1b687510a2a 0x23742ab85590abe 0x19ac45183bb04ca)) (q (w 0x1a5c37687450c96 0x37c06e86fd0e56 0x1540908885040e 0x144c2c240558d06) (w 0x25604a832701ee 0xd7a07bc30f0bed 0x7d2117c28d0522 0x19ba173c133025e)))) (q (q (q (w 0x24c319449b82ee 0x6b441e40938266 0x17dc0bb866f111a 0x28e424d451382e2) (w 0x221628989cb0c67 0x18040bb81ad0cdd 0xc4f9849a911b 0x2c043f48583064e)) (q (w 0xf5c1db83b3057e 0x8bc1e98a3f06ba 0x223413d8209017a 0xb94221400384fa) (w 0x13741ea818708be 0xb960d1849a830f 0x2c1417282e709fd 0xdb425f8495030e))) (q (q (w 0x2234001836b06de 0x9f413d81670412 0x16242ab8597045e 0x146c3a885e50f66) (w 0x144c05e88850a32 0x94c1268255098a 0xb9641585e08007 0x3fc02a81210006)) (q (w 0x231c474400392ba 0x2f427942e7817a 0x95413d89d90aae 0x1784150805e864f) (w 0xc9c127811300a2 0x10c55540518392 0x2bcc117801f11d2 0x1d443e085871396))))) (q (q (q (q (w 0x27640998557017a 0x93412a832704f6 0x41c11980ff00a2 0xc10380e312ba) (w 0x154c13340038242 0xe001869c80a3 0x4e202fc22b05c9 0x94c10080c5001e)) (q (w 0x20b441580ff00be 0xe00180550456 0x152071c0650f49 0x9d4125411385ca) (w 0x13741f3818684cf 0xc9e415800a8543 0x4f21d9c2ad1085 0x214a193c493064e))) (q (q (w 0x4041938443898a 0x99e13380590742 0x1a7400180550226 0x72455a84928227) (w 0x1041ea42e785ce 0x1ea408c811b021a 0x15642af87510a2a 0x541b7836d0aae)) (q (w 0xeec13288dd1146 0x19c435986350ce6 0x40417380418d72 0x43607581030742) (w 0x1d442ab88a314b5 0x40c080804111d2 0x10634e80eb021a 0x25740018113040e)))) (q (q (q (w 0x147413c8872821b 0xdb424e81868227 0xf541e9830b0612 0x17942ab859704fa) (w 0xa820c3c5190ea2 0xdbc1b684bf092a 0x8bc13e83d306d6 0x17942c485570b2e)) (q (w 0xa8628c851b0ea2 0x2b1a173c2e51289 0x434173432782ee 0xda173c0550006) (w 0x178201bc4890916 0x1f042ab88a30c86 0x117e0e480bd03e2 0xb9c103894513b2))) (q (q (w 0x12fa086c10d0006 0x4344ae42e78716 0x12260a385b8821b 0x1d445081131395) (w 0xc2c4564113817a 0x1a72154c2a906de 0x1240ca410d821a 0x2b342de448b828e)) (q (w 0x74c3ee449b8c92 0x1276115882d1056 0x165408c83bb0541 0x127410080a9018a) (w 0x3ac081849b04ca 0x126e262822b105a 0x126c24ec5e11289 0x1ee224dc22b1056))))))) (q (q (q (q (q (q (w 0x20b441581030016 0x20ac24e849b0456 0x154001810d0456 0xf543bb89ca8007) (w 0x265a02ac30f00ce 0x6b407140038006 0xe001868281c7 0x43612782830335)) (q (w 0xf4a141c0631395 0xdc4305449b86e2 0x276a24ec78507a6 0x276a26ec64b150e) (w 0x13741dd87451496 0xc3430344dd893a 0xc3c30244f3861e 0xdac47984f3082a))) (q (q (w 0x291a289c3d507a6 0x288c2f0451587ba 0x156611682e48aa7 0x53c47984091515) (w 0x165c1e9851306d6 0x272c28d87510bae 0x23ba289ca3913b2 0xf5418384f3037a)) (q (w 0x23a431989228bcb 0x5dc49147dd9396 0x14843ee85f7124e 0x144c33785e50b42) (w 0xf743f884068a27 0xf5c32282a706d6 0x1ebc2cb8a3b0606 0x1f74033851d0ea2)))) (q (q (q (w 0x18d42f68a870c92 0x144c34e84c50776 0x8b409281230ab2 0x434337440792ba) (w 0x18c51c863301d6 0x1782086c9cb11d2 0x179608685598d76 0x1f763628b430c19)) (q (w 0x28ec35e83dd0d19 0x17dc07b86c100ce 0x1f7426285e5021a 0x16842cb85210bd2) (w 0x48c203895d09ba 0x89c172410d824a 0x1796001810d080f 0x1ee43f4c4c50b45))) (q (q (w 0x7fc07087f090e7 0x43411385e50402 0x2a9c33745e58006 0xc52442c06300ca) (w 0x182439484dd00ce 0x1372446c1d3098a 0x1cc43068885062a 0x5d409b4315911a)) (q (w 0x28e4075866f04a6 0x1684290811d0232 0x80405481ff09ba 0xc5410080c502eb) (w 0x20b409281230bca 0x2574001810d044e 0xb540b888da8007 0xab4578819507fa))))) (q (q (q (q (w 0xc34145e5829e 0x15162a281f08007 0x1f840bb87870cdd 0x1e142d085211396) (w 0x43c12783550c66 0xec4172812b0222 0x1617280050006 0xb94554853f0041)) (q (w 0x164ae80050242 0x43e088810f0499 0x43e08783971289 0x1782002c003000a) (w 0xf5413f807d0c06 0x152c3e087a90aae 0x72405e82bd03e2 0xc1d8899713b2))) (q (q (w 0x265a03ec005040e 0x48434e89d908be 0x43c002820700fa 0x17c002c95d0006) (w 0x117e1b8803e80fb 0x1e242f980130b8a 0x6342d0849c8027 0xdc43058065035a)) (q (w 0x1401f81c280cb 0x194376403f8242 0x19bc1d8803f06e2 0x1408881210026) (w 0x117c3a240138006 0x48400280130c1a 0xfe0e98b588027 0x65c1e98a530f05)))) (q (q (q (w 0x4841d8803f06e2 0x4c06f82070006 0x140e8807d03a6 0x65c3a2403f932e) (w 0x37c01f86ef0c1a 0x744090807d0026 0x13c1314013800a 0x1f4009812b000a)) (q (w 0x13e5ac8744807f 0xfc06f806581ba 0x1f4009800503a6 0x12009c003021e) (w 0xc0878013102a 0x101c18a88148007 0x4341138123024a 0x1fc40ba40058006))) (q (q (w 0x7fc07080c512ba 0x89c41680050402 0xc0918125021a 0x1d432a40038d06) (w 0x4e03a82bc800b 0xfe41f89e50c2d 0x1f641f88630c35 0xd540be80b10c21)) (q (w 0x4462628628821f 0x4720bac21b13e5 0x70e057819780ea 0x202131c1110c59) (w 0x173c2f04315801e 0x8741308142880f 0x6bc3c6827d043e 0x1276223873c88bf)))))) (q (q (q (q (q (w 0x175229fc8230e51 0x139c27584950762 0x18ce4f0824a8be7 0xfbc225838b080d) (w 0xe2a3c1c4ed0006 0xe4c1e184071046 0xc3442c478591ea 0x1fc616c83ac8f0f)) (q (w 0x394415838b0fbe 0x4040528407071a 0xc3c1878503b6 0x20c447140e589da) (w 0x101e0d7827d0aba 0xfbc2aec3150495 0x9ec10382e68f07 0x1d44e587510aae))) (q (q (w 0x95426f84070d7e 0x10f4223844b0f06 0x13b4001866f07de 0xe5c12640e581ca) (w 0x1ca4574478389d6 0x2ad418a84348f0b 0xe543e6481589da 0x39455a88150866)) (q (w 0x1a0c4cb84ed0006 0x1e1e0d7878681cb 0x20f2072c0e512b9 0x2cda41fc1ad00d2) (w 0x10a41d64863860e 0x13a412684eb07b6 0x29ac1e3826d01fe 0x1b0c4c9866a84db)))) (q (q (q (w 0xf6e432851c875b 0x1cf41d681af061a 0x23a41098768875b 0xdc43c386670d7e) (w 0x23a43c3866690cb 0x84c13d85570ea2 0x1e1c35f488586e2 0x13a412a8885111b)) (q (w 0x3ac1cb8865092a 0x2a043c6486586e2 0x199a442c1af061a 0x4e10988850026) (w 0xc343c9876f0321 0x195435f8075035e 0x9340b881c90026 0x264c3334013849e))) (q (q (w 0x9ec2ab87510f0e 0x223446cc3710426 0x2194009825509c6 0x4e21e83ad06e2) (w 0x25721d6c8b107ad 0x9ec2ab87511326 0x111c009488d8426 0xec422240138cde)) (q (w 0x84c46c844584f6 0x95444648b186e2 0x22361b882130be6 0x19bc0098aa913b2) (w 0x255409f840e91b3 0x16d44a58479093e 0xc2414b85270b96 0xf4c19d82ad061a))))) (q (q (q (q (w 0x165c51f835d07ae 0x146c3a887650b12 0x2f44e5880906e2 0x196435286ed0d62) (w 0x133446c86e30dba 0x111c3c1413f8cde 0x1c5c2ab827b04aa 0x272c0e481af0ea2)) (q (w 0x1d405e88a1103e 0x197c37086b70a3e 0x13b400180e5027e 0x6bc47140e58cde) (w 0x4fc0c685c8827f 0x93209fc075035e 0x3840fb42978bc2 0x1e0e09b81fe8b93))) (q (q (w 0x23662f0800b001e 0x8ac41688db9056 0x1fb414b48e381ca 0x4fc22385a491df) (w 0x10f456780c50b2a 0x20b41cb810309d6 0x4fe33788ef0fda 0x914494813d0875)) (q (w 0x13b408183a3048e 0x2ad41f78434848b 0x23ce12184ed03ee 0x203415c82ad0e41) (w 0x178455a8075150a 0x7ec1aa84ed12ba 0x23cc05480c50e43 0x2d3c0bd8594901b)))) (q (q (q (w 0x914406892904a6 0x13b4001866f027e 0x1a0c0728997105a 0x248e3f681f6901b) (w 0x265c3e683710889 0x95434181f71552 0x203410380df1246 0x13b400180e511c6)) (q (w 0x3960d786a481bf 0x1116186859d14cd 0x167632382650e7d 0x203653387ab0f19) (w 0x1784471c31504a5 0x264e1e7867e92ff 0x15b44f940df81be 0x8740c0805093bb))) (q (q (w 0x20cc13e8191043e 0x155a4f0c5610a0e 0x141c57a45338a66 0x168405980b903da) (w 0x2ce18683d507fe 0x13ac08d843d07b5 0x9f405983b10216 0x22145408209041e)) (q (w 0x2ce0d7830d00ea 0x15ba05cc53304fd 0xf520f6c3b9076a 0x17c5a743db8762) (w 0x165c46981ec80bf 0x46c10f875109fe 0x974130810b0172 0x7b205cc07504aa)))))))) (q (q (q (q (q (q (q (w 0x23c077802309fa 0x1ea408d819311a6 0x155c2af87510ede 0x1d405c827d0f4a) (w 0x1d442cb88d28173 0x42c4f9811b0ada 0xed41dc807504ba 0x22160d689e08a67)) (q (w 0x278612d80bd01c5 0x1b324f2c2070981 0x1c7435b85ff13c2 0x1fe104807e93c3) (w 0x2f418782a90365 0x1b2436785f90db6 0x38a0d9c6af0cea 0x14dc3068a61046e))) (q (q (w 0x2f44e5851d098e 0x131c3624a359472 0x28e40d98a35148f 0x2a0c0d9c67f13c2) (w 0x6b403f8afc93c3 0x17e405e89cb061e 0x1b3433a86c90d9e 0x64203fca390d5e)) (q (w 0x6b40718a35846e 0x1794401860494a7 0x14dc3d78a530c12 0x146c28e84c90bae) (w 0x28e427680bd1396 0x10f420386be94b7 0x2c9c47a878104aa 0x296c26486c10942)))) (q (q (q (w 0x296c35b4407878e 0x4ac203c07f080e 0x19bc4ae89e10cfe 0x1ec451d48f581be) (w 0x155c49f47b1829e 0x99408e87510542 0x18dc05e80750776 0xa8635786570db6)) (q (w 0x202c39c831d0ed5 0x14dc3d7873f0bca 0x6840d787430bae 0x131c264851b0a3a) (w 0x2f403a89cb0f4a 0x205c53f831d89da 0x2392150c2a1148e 0x13fc36981ed082a))) (q (q (w 0x207c0a4814f040e 0x1b3c3648675104a 0xf5445486d291cb 0x13fc57981ed029e) (w 0x23940d081a904f2 0x97413080b30daa 0x1b3c364867504aa 0x146c3d980bd0552)) (q (w 0x1d44e587510b2e 0xf541b688d68167 0x82427f81ed07a6 0x1e9413d81a30352) (w 0x1d442ab85970166 0x1d405e89cb0552 0x19d436486cf0c6e 0x44a059c6af0cae))))) (q (q (q (q (w 0x1792089c237046a 0x14dc28d85d709da 0x1d44e5851d0f5e 0x14ac18d838a846b) (w 0x1ccc39a831b966e 0x200c58f873a9153 0x20ac11a88a99152 0x9ec0d081af040e)) (q (w 0x1d442ab81130f4a 0x2f403a89cb0992 0xc1c51d423592ba 0x1aec26488a9166e) (w 0x6840d782070d7e 0x155c13e88a984f6 0x46c28e87510f5e 0x18d403a825901e2))) (q (q (w 0xa8405982350caa 0xc7246bc1210cde 0x1b3431f823504b2 0x19bc46b86b70cbe) (w 0x37c33f88f50242 0x182c0898b3c91af 0x1d4429b855714a6 0x28e405e89cb0a3a)) (q (w 0x8fc11c883e91cb 0x1adc2fb87e11172 0x1fe33f807f11ca 0x197c1b8884504bd) (w 0x1fc32a866b0bde 0x235c06f867f0cde 0x28fc04b85dc80ff 0x6a43b28589096a)))) (q (q (q (w 0x207c15e851b0346 0x1d41b882131396 0x2cfa12fc0bd0db2 0x131c3a887450aae) (w 0x97c40b80751396 0x127426187408bbb 0x84c511883f8e7a 0x6840d7827b040e)) (q (w 0x44c3a887a50aae 0x177403a89cb0992 0x177605e84ed04be 0xaf458c8b171069) (w 0x177428f86cd00ea 0x13fc0f645dd817a 0x87c10e81a3106b 0x165c13d827d07a6))) (q (q (w 0x202408d87510aae 0x18d403a825901e2 0x1adc35786c30fc2 0x177435c86710d66) (w 0xf241e945dd8cfe 0x157c24a88b10f52 0x237413d87c30cda 0x195c12c83710426)) (q (w 0x18bc335865f0caa 0x235c03f81210bba 0x1fe06f867f0cde 0xf2640185e50dcd) (w 0x1bac2eb85370f5e 0x132428d851d0dde 0x1ac427689cb098e 0x19622f2c0690cb2)))))) (q (q (q (q (q (w 0xf5c2d085211396 0x1bb41b8830f00d2 0x1b1c358866f0bca 0x1fc370867f0bf6) (w 0xf2437545e581be 0x1a9426384c90dde 0x14dc28d85d709da 0x3c4474851d0f5e)) (q (w 0x1ba21e4c6590d62 0xab4186894b164a 0xec41da856d0b6e 0x23241e982e3057e) (w 0x1bb40108371119e 0x2f436e86e30792 0x1d442cb851b0eca 0x1ac431c80f111d2))) (q (q (w 0x1b1c2f281210cb2 0x19fc337807f0dc2 0x37c42e402181be 0xf4c18581ec80ff) (w 0x14143d4869907ae 0x9840b28224857f 0x9f413f819304ba 0x239a112c5390abe)) (q (w 0x130420a83c98bc2 0x2b9a20ac22b1056 0x131c30645e58472 0x200e03a8a028d33) (w 0x1792422c4c70d39 0x182434986fb0e4e 0x132412a8257164e 0x2b3a2f2ca391406)))) (q (q (q (w 0x1794355841501c2 0x8ac415812b078e 0x8403f88450cde 0x295440d40e18cfe) (w 0x1d450184c904aa 0x23e220ac22b1056 0x17962958447071a 0x20ac39d85c90a55)) (q (w 0x12e417345c98456 0xf5c1e983070762 0x13b429584a106d6 0x1cd2173c22b1056) (w 0x2cdc53783071476 0x1ebc2cb82e7088e 0x1922173c51d0ea2 0xb9c08d80f10bca))) (q (q (w 0x6bc03a84c90b92 0x38409084150342 0x37c33f866f108a 0x1fc010822b1056) (w 0xb4438c407f92ba 0x6b450184c904aa 0x38641585ff0256 0x1c5c264831b0e31)) (q (w 0x96450181a1035e 0x1c7407081210c7e 0x20ac3378075098e 0x1fc36680210456) (w 0x1fe03f865f01be 0x20f42ab823f02c5 0x81c4df40e184fa 0x14844198193023a))))) (q (q (q (q (w 0xf5c2d085610a0e 0x18dc09085f9061e 0xce20b1c07513c6 0x16844f982d18a42) (w 0xeec46e83d3043a 0x6b42fc81210c6e 0x1b3c364867502c6 0x16820b1c07506e2)) (q (w 0xc3c08383d7110a 0x1b3c33a85f90256 0x1de41e942e780ea 0x13fc10181ed0152) (w 0x984103821f028e 0x9f413f819304ba 0xab42f48ae284c3 0x1024207859708ea))) (q (q (w 0x148c25b83d30b6a 0x13b412e82790a66 0x1d415f85d91012 0x68c0d781a106e2) (w 0xb442d0431b8352 0x27cc27f81ed07a6 0x1b5418d827b043a 0x9840d781a30352)) (q (w 0x18dc15f855f0a72 0x20240b182e70242 0x1b24367837100ea 0x58e33f86d90cea) (w 0x98628e85371469 0x98613082390235 0xb4651c80e11472 0x125420483071201)))) (q (q (q (w 0xf1c3c08919166e 0x182c1b884c70c1a 0xb440d081ad0d56 0x1fc0b1867f0256) (w 0xb4606f866f0042 0x382130c07504c1 0x2462130c26100ea 0x1d411c811b0cfa)) (q (w 0x9e4325864706e2 0x6bc0d0881704b2 0xc6e22384c285cf 0x10dc16787b7123d) (w 0x13240b88741093a 0x77c26382410e8a 0x15442ab827b0fca 0x3c408d85190ea2))) (q (q (w 0x13b4396864b0e7a 0x87441a83d28673 0x157c3a8827b0b2e 0x202407882bf0236) (w 0x1bfc397869b0c9a 0x2cdc323440f86e2 0x15b4146895a8973 0x130e4f889f30b06)) (q (w 0x14ce1f483e50961 0x4c409980f10481 0x12e41da85330986 0x87418382e31012) (w 0x165c13d83d307ae 0x15443b285890aae 0x68428c851b0ea2 0x24c2120c371035e))))))) (q (q (q (q (q (q (w 0xc1c4f883d7043a 0x190431884b909e2 0x46c05d80f10c76 0x13242078241023a) (w 0x1d419c8371098e 0x6bc0d181a905ce 0xb4409082610342 0x19fc33780d702c6)) (q (w 0x1fc01081eb01be 0x6443c7892682c7 0x4842ff82370472 0x38403a82590c7e) (w 0xc6c38c40e180ea 0x17fc26384c90e3a 0x6840d781ad0e2e 0x58c38986cd01c2))) (q (q (w 0x38606f866f09da 0x141c2f484470ca5 0x21642d085970cce 0xdc418783c707ae) (w 0x13b433585ef14fe 0x1fc07086570256 0x26f2095c0df0cfe 0xf5c3338955060e)) (q (w 0x1d943d4878711a6 0x157c1d883b9076a 0x1db433684c90ab6 0x9641b884c704fa) (w 0x18bc335865b0cc2 0x38432b812b0242 0x37c337867f00fe 0x1324597866880ff)))) (q (q (q (w 0x198c33384c70cda 0x6840d781ad0bde 0x37c337865700fe 0x1fe070865f01c2) (w 0x1bbc375850b0a55 0x8411584c70992 0x37c03f86c70dca 0x51c28a86e68043)) (q (w 0x17a40ca89b10606 0x16842cb86eb0a0e 0x22e41eb823f0992 0x3861b884ed061e) (w 0xc344aa89bd0dd1 0xf5c1dc83b5060e 0x1bbc3b2859707a6 0x131c264851b0ea2))) (q (q (w 0x48431c80f10236 0x1a9440480e10bf6 0x19bc01086ed06e2 0x1b8436e86e30cfe) (w 0x196406f807f0d8e 0x81c101402180fe 0x64c13f807f828e 0x861e7802081bf)) (q (w 0x2d12070c4471029 0x1e342ce412189b2 0xd4404c412b84f6 0x6d204cc0e901ce) (w 0x25fa073c9cb0426 0x27620b1c82b01fe 0x81c33f80750ef6 0x58e07f866f02c6))))) (q (q (q (q (w 0x276434e837101cd 0x2c040c340e79552 0x1a5c3a289f3098a 0x9ec10982090e56) (w 0x1d442c48557045e 0x272c15487a50a36 0x39a0c3c075017a 0x58c136866f00ea)) (q (w 0x8ac02f40e78cfe 0x58e33780ff00bf 0x131426c849b0e81 0x1d40c688030b42) (w 0x178454c8724831b 0x13b40c681a1035e 0x63634e8b4f03a6 0x1a72120c4c50e75))) (q (q (w 0xb460e981d10886 0xce607f826d049a 0xdc45588ab30f85 0xce412a8aa9156a) (w 0x3fc337818d040e 0x39c0b1867f04da 0x58e05e89d881cf 0x63600580111091)) (q (w 0x99a136c3bb0f59 0x10ea133c4cd05ca 0x91c2768339956a 0x39c13383a30fde) (w 0x102133c82b12fe 0x155c13d82550fd6 0x106075811b0ea2 0x9340e482bd13b1)))) (q (q (q (w 0x1aec4bf435180ea 0x155c3a889cb081f 0x1041a8825504f6 0x19bc03a8267040e) (w 0x1d12020c99301ce 0x3ec0c3864b04ca 0x2234554418789da 0x61e33781870026)) (q (w 0xc1c00981a108e5 0xf5c07d88650172 0x18d43f086c307a6 0x61c35c86710d66) (w 0x3ac08d87510b2e 0x39c337807509da 0x61c20740138082 0x19fc02080e70026))) (q (q (w 0x80c01380988027 0x1ee2013c0c51252 0x168c2d284c50f46 0x1414112889b035e) (w 0x16f40968593027a 0xe8408183a30236 0x7ac06b84ed01d6 0x2d4c09d4041905a)) (q (w 0x10402f866e8133 0x84256822b004e 0x4c073866f00ea 0x2afc013804080bf) (w 0x228c3a2404189da 0x3143dc40b98c96 0x2e41b880dd036a 0x13b426e8041040e)))))) (q (q (q (q (q (w 0x165c2ab81010206 0x106075811b0ea2 0x2e60808245027d 0x95449181f90ab9) (w 0x1f3405c820704f6 0x46c3a885570082 0x1d401080eb072e 0x2645a740418cde)) (q (w 0x19bc010882d004e 0x39c009805f0082 0x74c0fc80648133 0x1042768099128a) (w 0x196073801300be 0x4fc47980a90e41 0x9e3378027169e 0x190c1b882bf0abd))) (q (q (w 0x9ec1f086850dea 0x23bc12a897f1552 0x1040328027040e 0x19bc03a802100be) (w 0x4e33f801301ce 0x9e39f84c70da9 0xf4074800b01a9 0xe2c25f84a5054a)) (q (w 0x276412d831c807b 0x19bc0d9869d10ba 0x214a020c0130cfe 0x7643d0885d0992) (w 0x200202fc0f90742 0xcdc3f84065956a 0x76401e829f00ca 0x1f3400883c70f9a)))) (q (q (q (w 0x7342d1403d878e 0x2c05e88a11002 0x2ad400885e1001e 0xf4103885d13b2) (w 0xf1c3e6840700be 0x19bc01080750082 0xf22010c0130cfe 0x23ec115882b082e)) (q (w 0x8ac415838b097e 0x4411588da807b 0x17e34c85f88083 0x102032c13b0f05) (w 0x86010822b1056 0x19fc33782a10365 0x22e41ab89068083 0x3dc12c80f101c6))) (q (q (w 0x26652d86350bee 0x1ebc2ab88a90449 0x46c28e87510a0a 0x19c431a825901e2) (w 0x2cc04c82350d72 0x19bc06b804100ea 0x8425680130cfe 0x26626286d68083)) (q (w 0x13aa059c84510b9 0xf41e1844d04e2 0xf4c1d88b22807b 0x14ac3a8836b0b2e) (w 0x34c39d811b0942 0x1d4264803d035e 0x8ac059885d082a 0x4c33780210082))))) (q (q (q (w 0xf612f86ae8043 0x155c3a28113167d 0x1d44e58751098e 0x19fc337803d148e) (w 0x2e658d87c48083 0x2f403a81130f49 0x376276883e81ab 0x84c58c80b904f5)) (q (w 0x6840d784c901ba 0x276447280bd01aa 0x19bc01e83c70f9a 0x17da020c0410cfe) (w 0xf413088e5035a 0x19fc33780410bba 0x80c24584fa807b 0x47405480bb016a))) (q (w 0x10628385210236 0x15b420483410961 0xf5c183830908ea 0x1042d085db07a6) (w 0x13b4103821d13e6 0x68403a880906e2 0x16b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(2,100059182391311),(5,1867911),(7,1867915),(8,1867923),(9,4523507237986475854794115932233759),(14,2312474498585014647201034555375650),(16,5050872177251402897982890206306335),(19,138554572750960),(22,126456052375695),(27,1121529912039489715),(30,41210591376570378499015365179094867999),(31,1116992773347090489),(32,71952680103365296570738298463738650638),(34,91284893901607603404111910),(35,8966153550553824026798),(39,138555110080632),(40,2515266397298923014271456770277404),(42,3579082729297818148881),(46,133605092581515),(47,138550948528144),(50,828762946549137542),(62,1116998270905163831),(63,100615380738087),(64,15302221962),(72,56831271426894235268499945912483201058),(73,282270278373146871828672757766),(74,34457485285851971472023562),(76,133053390233658),(83,133053390676114),(89,2064570),(90,180357981753287971290870850867237206155275389414686751),(105,1080966175620202523),(111,792372905794208187097280798734),(112,139104396017887),(114,864753254150823951),(134,5111756537916491486278637495001175),(135,819738700904062999),(136,133051108532248),(139,31133086873863885886242833),(144,4612231005115496538168),(147,139104932995265),(149,96723363809133160428929071),(150,80273610948643),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(160,309519165554813896897805541390),(161,14905419600110310195234),(162,23757471843),(166,2398328957552807895062),(169,10846928735012546469894),(174,100067236438150),(175,16912220219),(176,126455515504774),(177,100061396852759),(182,138555110088882),(185,1342104577746755594),(186,1000285777286411089550051131417),(190,963870386016215063),(196,9298253493974353764530),(198,15302000656),(203,157233317142550),(225,1288077325338140697),(231,11289920815357093109778),(236,102266796662930),(237,133053122240658),(238,136355885498580),(246,123314123386407213708361757),(247,16912957536),(251,15302320278),(274,582583352616985332079934690775999503859726),(279,188022327369750),(288,133057014112368),(304,292766414593712159),(305,138554706690072),(310,1445724206372880413),(321,1288108114348269599),(331,125356943564954),(340,53332153016342),(343,12027736550504451858438),(344,8523395679932774949014),(346,8781690634857973473415),(348,8781690634858845749382),(349,8486502191235264069766),(350,3209985700644520189966),(351,71281879755113446050935068599582433294),(354,1616818657659502606),(357,1094502817858248858),(358,133605092892873),(359,1085498367919333552),(360,138551015956659),(361,134156727894231),(363,181424519471114),(370,16711614643),(371,41209232165417225876896027753264308255),(372,500916249596007452038377671161135122415682),(373,1523827),(376,130857051988138),(394,1867947),(396,36574175493945280184918033),(397,76473524293743485524508817),(403,8781492448434473541767),(412,15973564586),(419,133605831155925),(421,9039904513996642492566),(448,1121521666105204940),(449,1026940026482163865),(453,1121521666105114777),(455,136904567341208),(470,106394364528684370762670168),(473,13208332681419566800943),(480,125359158263965),(485,1139543212178481356),(488,36271648796553706417479720),(493,193528878342224),(495,16242229475),(497,136355885326525),(511,4169401060402902851606),(512,4827785482278861670450123736801302),(513,9150666055327894225062),(520,132507124736170),(521,2434166482744992868098160277864488),(525,1121530463808848073),(526,1504264404458881038),(527,74962293209726508034818248),(528,9298276032309361516649),(530,1139547611231699126),(543,1080963972637270070),(544,193521630584920),(545,16241541245),(546,508963939007823920),(548,29319845686888028321480733),(551,138554573168844),(559,8194885798074592952549515871928349),(561,508966138500882520),(562,13577348635934797389872),(566,73451135912666031086510254),(567,132507124932801),(574,93696068076206599713513494),(575,15237528576022754820183),(580,102816082411559),(588,13872496542212319518776),(589,1585333595798208599),(590,1139547061072363632),(591,13724936101522781667380),(595,138555110105300),(596,623997044361412295409798979800),(597,133605092835482),(601,1693488165703065656),(606,1085497268072161425),(613,224308694499386),(615,309521583996816496009782427728),(621,125356876316829),(622,106394770402078996147478615),(633,131951059804241),(634,14647012050793696149510),(635,14315123789751604543522),(636,2312442300355490579888528234397714),(637,14942159955973048975366),(638,15089733908562725388294),(639,15089887040847405711394),(640,34155991790804699544371238),(641,1445717610041311280),(642,3514655),(643,3547439),(644,4464580488031405129753),(646,3514649),(647,3547417),(648,163425615864559321056148537350),(649,2776766758101789974109369497948148811594129439),(651,3023135),(655,1116998272918749241),(656,3547423),(657,14499591230488700059682),(658,14794739135668052885538),(659,14499591248083033849922),(660,217711624732730),(661,1139547611231617208),(663,3186987),(664,133605160050886),(665,206716307021912),(666,1400645325454360590),(667,3481903),(669,34155991687194967395319822),(670,3186995),(671,15369650290),(672,1819518576525467666),(673,3055923),(674,1589801458478759958),(675,3247018808625449869326),(676,1135039063466459306),(678,3547447),(681,12349497464),(682,80273610948675),(684,12215279670),(688,3547457),(689,3187043),(690,2028448957264014187361744988487686),(691,3252579),(692,14647165200672710262850),(693,3318109),(694,14942313105852063088706),(695,15052993570294320398402),(697,826974172487537723501651214402),(699,16175087821),(700,3023183),(702,360328654200455182),(703,3514703),(707,3383639),(708,3449175),(710,3514711),(712,307039356319737415769300418588),(713,80273610948709),(714,80273610948638),(718,9298239962829606625341),(719,1035908187906162790),(721,1089951383434608754),(722,1080944184179867760),(725,3383655),(726,2941263),(727,3481959),(732,102816082608270),(733,2271889873848535090615370251567138),(734,702641815480746012),(736,3088753),(737,11807055738833969094712),(738,1116972981198831736),(739,106115288473654),(742,8006855301971831169081),(743,16711983320),(744,16980123835),(746,4464634536726975152184),(747,3449191),(751,299616552525258930575983132742),(752,1867955),(753,1441187618846343197),(755,1035943925054292115),(756,3383631),(761,76473265800571343117942840),(762,8855301942176215605295),(778,684627416971264024),(785,1245208),(793,91280836198947207556489230),(798,7895909072372517560347),(808,4464634531228745654297),(823,1425454),(825,819735405792378934),(827,837749804301860922),(829,864771402066083904),(831,1753174),(833,96),(835,1504242962169978911),(836,125903880405126),(838,1135043461848514738),(840,333304857412976654),(842,16175128798),(844,138548129259536),(846,2064508),(848,1504264404458881094),(850,105557411618831),(852,3247018815222519611406),(858,69518842685763405895426071),(872,963872585039691799),(931,117657945710681),(932,783705507583754289),(933,125359158403281),(934,2941249),(935,1445712111812001830),(936,3383583),(937,2629919),(938,176473696845846),(939,1139516821147631786),(940,1117019159009239136),(941,1445681871819456550),(942,1117024659184681049),(943,2941215),(944,157784281120816),(945,102816283074587),(946,3449209),(947,36574175471422335386845231),(948,1292599621294161976),(949,8966189604093008986312),(950,3579082729848245289008),(951,3383599),(952,36574175471427284195803161),(953,4464634536726706651192),(954,13872496542763753201752),(955,2892063),(958,8486502191785355919560),(959,100617260548153),(960,139104597450972),(962,1982578),(964,828762948495417479),(965,1094478076094898346),(966,1441214007528063023),(968,68916963040788673358667911),(969,124523824041332732282282032),(970,1094477525801844870),(971,999917328803635350),(972,166578092195854),(973,1288059732078305294),(974,139104396050640),(975,9187564043226314105007),(977,1139543212849643722),(978,2398346971950243561486),(979,64684283546847403920375894),(980,3514721),(981,2892097),(983,3481935),(984,31133049948863736691679246),(985,3449143),(986,157786428899408),(987,139104530301141),(988,1134987379708313724),(989,80273610948704),(990,139104396001450),(991,1445681871819423758),(992,3383607),(993,4464634531777360658488),(994,2398346976349900914710),(995,2398324453952576495638),(996,1544765462205054998),(997,1292563883072208918),(998,16980418780),(999,2810143),(1000,1292581477405999126),(1001,3088727),(1002,2547999),(1003,8486326530506415587462),(1004,1292563332980850710),(1005,2810191),(1006,86447494081193440946348063),(1007,139103523545288),(1008,1117010367546597430),(1009,2892119),(1011,106115557187708),(1012,1089951383434608765),(1013,16980082875),(1014,16980418748),(1017,16309330098),(1018,1139516821147631770),(1019,103366643826827),(1020,2892079),(1021,999917878961684627),(1022,824241204979908742),(1023,1071959527463968934),(1024,1139547611231699122),(1026,2398346971951317434382),(1027,2892111),(1028,544988887064846350),(1029,9298280537558256320614),(1030,4169401060404111015983),(1031,2744607),(1032,869297544366366874),(1033,1044962120432017583),(1034,15839559903),(1035,1134992872366907451),(1036,8486340029205837258813),(1038,13208413754460270542886),(1039,2398328957551734079502),(1040,783706608773414958),(1041,16309330130),(1042,1771099121151404851214),(1043,74962293218737005958824112),(1044,1035930179346415643),(1045,16711983288),(1046,842274297670213779),(1047,72846562308902719162286256),(1048,3481969),(1051,123617277192009961460531234),(1052,2028404384168011861222355525255174),(1053,13872496542762679066649),(1054,2398346971951317467150),(1056,13872496542762075086873),(1057,13208332681418425950255),(1058,2064443),(1059,13872496541113814548536),(1061,864757652734271518),(1062,9335079444071958790344),(1063,999917328333758611),(1064,136355885498585),(1066,999920077649698963),(1067,1103514963975757970),(1069,133605830877331),(1070,1523770),(1071,1139544860908855483),(1072,1099011913835569335),(1073,139104395591761),(1075,999917328870465671),(1076,68916963067816319242567830),(1077,7084297404314104045593),(1078,13872496542762007986201),(1079,9335174029561080512725),(1080,122059885076619),(1081,1135040156803350662),(1082,18438295717155610424459286),(1083,1094477526070509718),(1084,1094477526070542490),(1085,8892402627248079315142),(1086,4169432588351825379376),(1087,1099011914909311159),(1088,1094496769738989718),(1089,139103120760986),(1091,1094498969164882074),(1092,1585320401323089945),(1093,999917328870744214),(1095,596759038729620380977033912376),(1096,1080982122229792827),(1097,3247018815222519644182),(1098,157786428899416),(1099,122059885224090),(1100,1288077324264357913),(1101,1094498968359362743),(1102,1085497268072161446),(1103,134156727935186),(1104,2066283061724846407694),(1105,1441220604597829661),(1106,12953542780),(1107,9187564047074940551344),(1109,188572754444368),(1110,3579064714900986707990),(1111,869298094457725081),(1113,7626978365444732941555844298317849),(1114,157786428866640),(1115,3579064711049407315982),(1116,436897544447148049),(1117,1288061931101593622),(1118,3579060201952221806617),(1119,139104194674893),(1120,130857051701387),(1121,436897547735875654),(1122,102815746965565),(1123,1292563883072307222),(1124,3579064711049407315990),(1125,1657386792527921249),(1126,3247018808625449877526),(1127,3247018808627060531226),(1128,1094477526070411403),(1129,193522167455817),(1130,869297544769020057),(1132,125356675096722),(1134,4612122915974116999197),(1135,999917878962176135),(1136,8781496958631842013354),(1137,125356876382362),(1139,1035929081647349934),(1140,1288077325875011610),(1141,13208413754460270772294),(1142,3579082729849721864214),(1144,8781695141208057888968),(1147,15503966383),(1148,9335174031210750705864),(1150,122060556353741),(1151,9298276039463033012434),(1152,4464634540575601393744),(1153,436899746759131150),(1154,3579082725450802520081),(1155,360326455177199633),(1156,1974494),(1157,436897547735842830),(1158,8818566106408933826770),(1159,999914579554689163),(1160,3579060207452397232153),(1161,11437373169657520209951),(1162,941305654340567110),(1163,1076485120411271378),(1165,999914580024598730),(1166,12322934004627232448586),(1167,125358554308808),(1168,508947441903681553),(1170,4464634531777360658457),(1171,157232243359761),(1172,101167352135815),(1173,1139540462862344379),(1174,3247018815222519644185),(1175,8523395679382683443335),(1177,999917878962077719),(1178,130857185968303),(1179,842269899086971035),(1180,1139544861982597307),(1181,931027632943218496799532130360),(1182,103674724075314193145274424),(1184,9335174027361922941128),(1185,122060555313227),(1187,106115489857585),(1188,999917328870269063),(1189,931039717331005828323848421448),(1190,1094507216106086601),(1191,1085498367919333575),(1192,8892402627796627103889),(1193,133606502359242),(1194,511805285337479959051515661745160391819330),(1195,183624683593798),(1196,1012735900393173226457181380626),(1197,103375628089503363965288518),(1198,30),(1199,139103389196475),(1200,1085473625417711761),(1201,8781695141208057626798),(1202,3579082729848245289016),(1203,1949911),(1204,1094492920508293259),(1205,8966117537701804040345),(1206,1892574),(1207,122060556165259),(1208,120960373448843),(1209,826968127563246703680042491922),(1210,12618099930801560543254),(1211,1071983720075436198),(1212,139104395952316),(1213,29319845722916825340444701),(1214,1585335794821431325),(1216,8892402614601480544361),(1217,999917328870719511),(1218,8523395679932774531207),(1219,8929066404872709161106),(1220,8191327264457543041159),(1221,9335137990867450216649),(1222,3579082725447916797974),(1223,139104395927753),(1224,1974487),(1225,1826902),(1226,103366643654795),(1227,1572928),(1228,1094477526137757862),(1229,1585335794821365789),(1230,175934276116540),(1231,138554573168861),(1232,8929061901822569136274),(1233,9335119975917305544858),(1234,8523395679932774801543),(1235,1139543761531543739),(1236,224305472954378),(1237,1441220604597854264),(1238,1094496770006950035),(1239,1139540462862344349),(1241,76473598085223930349969590),(1242,133056746307754),(1243,102265051635847),(1244,116009685147786),(1245,842273746773524627),(1248,1288059732078313497),(1249,9335174031210213744855),(1250,8412715207792929251482),(1251,1121530462130856089),(1252,1094478076094898330),(1253,1288077325875011598),(1254,1026942225639629000),(1255,1071983718196101225),(1256,133603213631627),(1257,8966117537701804040339),(1258,1094496768799236243),(1259,1094477525197996179),(1260,1490998),(1261,1585333595798167632),(1262,16617053857906804223007045228454862882),(1263,103366643630219),(1266,136904768684089),(1267,102816284008602),(1268,102266796220470),(1269,4464548965583463874585),(1270,1445681871819456526),(1271,123615100291544634567647238),(1272,117269494144196338226946082),(1273,122105197422654854925770786),(1274,1094478076094660755),(1275,106115422830749),(1276,103366643802266),(1277,133606166700245),(1278,122060556288147),(1279,508960090112999438),(1280,9335079444071958773914),(1282,114912589840528),(1283,8412715216039937900698),(1284,98416425255046),(1285,8966135548799832473746),(1286,8486502191231237513350),(1287,133605831139506),(1288,16616688737389691836617105506075492358),(1289,8966135551548611543186),(1290,1040432681274695830),(1291,8781438389294415822982),(1292,71939609680754869359984774),(1293,8781668103664690380938),(1294,8781690629910171271334),(1295,8523422700980582056135),(1296,599232499111764944048062873734),(1297,15369437304),(1298,11031603344631304355874),(1299,1445686270402904102),(1300,1017935575335125146),(1301,8523422700980447428758),(1302,599230082293228958457462407307),(1303,1089992620221554834),(1304,1035927976296177703),(1305,76473524235187892665254042),(1307,6862837375893399617562),(1308,9664061455),(1309,1504258906229702670),(1310,1657386792259166225),(1312,1094505566838505638),(1313,1035945574924869696),(1314,1094505566905884838),(1316,184174707933264),(1317,1134986279256858705),(1318,73450730043779953600913542),(1319,193520556769297),(1320,127558852591782),(1323,1071980969685639343),(1324,1071983720276967638),(1326,67103352950441142543122578),(1327,9298023807093816131738),(1329,1139540463399272636),(1330,122060555919499),(1331,193521630584924),(1332,3247018815225808371782),(1334,1139516821147680944),(1336,914332989407846546),(1337,16240828446),(1338,1139544861445783740),(1339,139104597450940),(1340,1085492868750647441),(1341,999920077649698973),(1342,133606166700233),(1345,16912957470),(1347,702640713217220636),(1348,136349643120727),(1349,1612345848116207654),(1350,684613670324084766),(1351,136353804386393),(1352,8597218688323234226386),(1353,1818799),(1354,122056126210131),(1355,138552827920470),(1356,132507124932784),(1357,1135033558256771143),(1358,193519952723998),(1359,614091105974070521880817033383),(1360,1884262),(1361,1071986468854382766),(1362,79172421288017),(1363,130857185960078),(1364,2031736),(1366,819740354534367366),(1367,846779546229465235),(1368,9298276039463032807607),(1370,227),(1371,125355533877382),(1372,1094496769738989703),(1373,123615100178952994481725446),(1374,999920077112828061),(1377,1085463728873414798),(1378,125356876316826),(1380,842274297670353043),(1381,896317493198766215),(1382,1094477526137757831),(1383,125356675096726),(1384,1026921882392518791),(1385,118211594469526),(1386,1117012018828206232),(1387,8781474434036232470663),(1388,124258371362986),(1389,648580472037040158),(1390,968375087236792467),(1391,1040432681274720431),(1392,1022438075786420378),(1394,11437499272096421175318),(1397,31131869213123432016953358),(1398,9150620988537844391975),(1399,1094500068206264470),(1400,12322888959833321889823),(1401,11437373169657520111647),(1403,6442835983),(1404,1441214007528095791),(1405,216198623187427350),(1406,2398328957001978265617),(1407,1139543210836107409),(1408,122408351372412926619615298),(1409,1441218405574606873),(1410,123315045737123898500644930),(1411,1094496770007195795),(1412,1071953480082636939),(1414,157233317142554),(1415,122059885199453),(1416,1396207697397170198),(1417,16175055023),(1418,76473450493250893776396464),(1419,1860019085119840278),(1422,133055268962363),(1424,133055269781590),(1426,139104395952245),(1428,4464621029226963206169),(1429,3579082725447916797969),(1430,13724936101522781741108),(1432,122406174417886809864421391),(1433,116010960470195),(1434,132506990543024),(1435,139104395854000),(1436,963870386016665623),(1437,8966189603542111928454),(1438,1441218405574606903),(1440,6715317470896962609180),(1443,1292558934397468686),(1444,3579064711049407283214),(1445,1734183115005848895502),(1446,6308998163283954548750),(1448,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d943d483ad096d 0x2d413d855b0abe 0x2e6130866e816b 0x35618483410b21) (w 0x165c25a8b2d07a5 0x46c28d87510eca 0x14942e584c90472 0x3761b8869b0e5e)) (q (w 0x8e424a87690235 0x9e406e83c709d2 0x954173825704b6 0x1d40d481a306e2) (w 0x1bfc05a873e81bb 0xdc4276869b0e5e 0x252a05ac1af0342 0xcec1a08359055a))) (q (q (w 0xf4c18481ed077a 0x163c2d085db07ae 0x13fc2b580410b6a 0x81c10e89f30a46) (w 0x6a40d181af06e2 0xf4a020c0751012 0x1ea415f83d701aa 0x10413d87c30abe)) (q (w 0x10603a880906e2 0x17c4347831b0d25 0x230a06ac4ed0d0a 0xa3414786f910c6) (w 0x1c8c431890081c7 0x38c02083e907ca 0x132426380b501aa 0x6840d781ad01ba)))) (q (q (q (w 0x217455483710172 0x4c33f8021007a 0x18ca009c3cf0cde 0x228428e81c90a6e) (w 0x1a0a010c0bd1396 0x14d40fa40138026 0x4e009895c807b 0x212020ca670d7d)) (q (w 0x161c04840b585f2 0x53c54540918bd2 0x84c1b884b68173 0x3762b189f081ab) (w 0x16f2071cb410c95 0x39e007800b0022 0x3c00580110b49 0x24419d835881d3))) (q (q (w 0x7423585bf0b0e 0xab41b8830d0816 0x3de2768aa2803b 0x3ee2468b33091d) (w 0x94a009c013132d 0x131c36341138746 0x61e26486c6827f 0x46a0d6ca3b0cc9)) (q (w 0x2c0ae41b381e2 0x19720aec4ed0806 0x14842f4811b035a 0x199a0d6c5a10b2e) (w 0x14840c9811b15b6 0xfc42f041b58a0e 0x5b62f0816c846b 0x2582122c01111b1))))) (q (q (q (q (w 0x1d432b4257824a 0x97e03a866c84b7 0x249a133c3bb07fd 0x48c31f865f01e2) (w 0x111c55a80f684f3 0x1ec42368738853f 0x131c26486c50e86 0x6843378699061e)) (q (w 0xafe1dd80548543 0x168a173c29f0165 0x3c07d82f98992 0xfbc26f800b0022) (w 0x3ee55a885d01ee 0xc5218dc013050e 0x3dc2a4831d87de 0x99a19bc4ed156a))) (q (q (w 0xb9c19b4267817a 0x48c139431b8636 0x1b6c15f8656866f 0xafe35785f90c6e) (w 0x19bc51c867f0542 0xf3c0098123024a 0xc6c14f8337050a 0x3ec14242a18026)) (q (w 0x4940e340fb8026 0xa8407d8013038f 0xf4423540fb8636 0x241c418814906e2) (w 0xee428e8afb1192 0x2f402a80f1076a 0x1b1439f864d0fba 0xafc27984c70d32)))) (q (q (q (w 0x6841e7867f12ba 0xa8407d8273050a 0x19bc18d81250246 0xa7c0af40558026) (w 0x102423340fb8d9a 0x10dc38a843d14a2 0x5c40a3814f054e 0x6440c9890705aa)) (q (w 0x1c5c3a48aa51242 0x1474418853701f6 0x17fc32f827901e2 0x15435b86cd0c7e) (w 0xc6c09181251472 0x156009866f09da 0x3ee26484c70e85 0x26607d80990db5))) (q (q (w 0x19fa07dc51708d5 0x53c20583cf0a02 0x10ec2cf85a505aa 0x2c008800f02ba) (w 0x1a0c55183ef062a 0x13b44ec8ab51552 0x19bc02a822d05ce 0xe8c47140558026)) (q (w 0x2ad418a85e10876 0x48e27681c11532 0x13b414580031325 0x44221415d8ba2) (w 0x57e11687e702da 0x13b414480030cfd 0x17440ae815f079e 0x144a0aec4ed1532)))))) (q (q (q (q (q (w 0x19fc073869d0776 0x13b44ae85e10d06 0x49c41588d50246 0x1fb440a40e7879e) (w 0x4c02a826b088e 0x272c3bb84dc824f 0x276434183cf0cfe 0x2354073812712ba)) (q (w 0x19bc02a81231472 0x8433f40e78026 0xa042e3895d079e 0x68451c80e7040e) (w 0x4c337812302ba 0x99c321402180aa 0xf3c18a867f0e4a 0x2ad4341869d0a92))) (q (q (w 0x13b4135895d13b2 0xa1c0e3828481cf 0x4c33788d501ce 0x39a091c02100aa) (w 0xdc40a040e784d2 0xf3c18a867f0e4a 0x1a0c4ae854900ea 0x17444528aa9156a)) (q (w 0x251a093c22d09da 0xf3c33f8127021a 0x39c27685d10d06 0x154009866f0246) (w 0xfbc12240218042 0x89c02acab501ee 0x1b2a073c0130042 0x90c47340f78c7a)))) (q (q (q (w 0xfbc4b388f1086a 0x91455a829d07da 0x2bec2ca410d89da 0x1fdc05481471042) (w 0x48e10081ff1252 0x178433f87ed0005 0x6844b3812309da 0x20b40868287050a)) (q (w 0x8411384ed01ce 0x1fb412240038026 0x8639280e88027 0x39e55484470be5) (w 0x3a60e1830d1169 0x1d418680f1116d 0x43630786270c32 0x4c0c5826b00a9))) (q (q (w 0x48e15687328027 0x49e03a80e90a8e 0x1d418681ad07ad 0x3a414f80208283) (w 0x2a3c135867f0c46 0x227a0aec18b0006 0x21b439d8733092a 0x1d942648323055a)) (q (w 0x34c28d892d117a 0x3a40e1873d0daa 0x39c0c58003021a 0xc54782070fd6) (w 0x4c114815d0316 0x195a009c3cf0cfe 0x4c4ae40e794e6 0x188c07480208027))))) (q (q (q (q (w 0x62c0018a8f0cfe 0x9bc1e384eb088e 0x4361bf86d881d3 0x4c11483cf01d1) (w 0x9141e387cc81d3 0x265c4ae801301d2 0x3a6301818c8027 0x1d120aec40b0dcd)) (q (w 0x18620afc62d06fe 0x70c336410d821a 0x70c30c416d8c5a 0x14840b684c70cae) (w 0xeec325418d8b42 0x90e1b98a4e838f 0x99e30c84c90c51 0x1d12139c1c10041))) (q (q (w 0x62c02a41c7838e 0x9e6262872880ab 0x1a7455a83f110fe 0x15602a8245050b) (w 0x2ac4143c4c50f09 0x8a4059869d156a 0x8fc0ca405580aa 0x5b60b6870e8513)) (q (w 0xf4c1ea830d0eb9 0xa8609f86ee853f 0x4e0098055132d 0x15651c84f31691) (w 0xafe55a85e11001 0x26c4eb842d1135 0x151a173c0d10bce 0x4c4b6431b855a)))) (q (q (q (w 0xdcc093433784ee 0x4c19b8909024f 0x111c551435184ee 0x1a541ef835788a2) (w 0xc6e03a831a8743 0xeb619788230bc1 0x80c1b480350575 0x4643bb829e8773)) (q (w 0xebc1d380eb0762 0xef61a388fe853f 0x10ac2538353074d 0xd1a1e4c68d0922) (w 0xacc1c883c1122e 0xda41b282bb136e 0x25b41e481f915de 0xe46197882309de))) (q (q (w 0x25b447383ad152d 0x62c13b801306a2 0x2a5c1148390875b 0x35c13b8013075a) (w 0x14840cb439186a2 0x6244b68046875b 0x62c1c8818983a6 0x57a1c8c2770026)) (q (w 0x1a72086c10d098e 0x4c4844287850e 0x131c3a243c984ee 0x90439f43d18db2) (w 0xfa603a89fe8483 0x179c4d080351441 0x103e1868b48880f 0x105e384841580ea))))))) (q (q (q (q (q (q (w 0xa1a13cc2790e61 0x131434e42878722 0x239c13c85e08723 0xc3412042798316) (w 0x178400587d6885b 0x113619783b88887 0x119e007800b156d 0xa7c1d4805b1411)) (q (w 0x2a415f832f11ce 0x11b61d887cd019a 0x65c3a8859707a6 0x9dc009818b082e) (w 0x10ac14f448b8152 0x35c20b832f141e 0x122c11481f90152 0x13bc1e4835101ae))) (q (q (w 0xcdc14382770026 0x4c226867e882f 0x224436a448b84ee 0xcdc1a8848a894f) (w 0x2b541b4448b882e 0x2ca438644b186ca 0x110a25cc7070e12 0x62c221c32f1046)) (q (w 0x81c11484b9082e 0xd441e483370916 0x2a3c23683fe86a3 0x4c0c5852b0eba) (w 0x105e054836b04ee 0x105e20b82291551 0xdac295844d151d 0x8a42218a8e88db)))) (q (q (q (w 0xcdc20b818b08da 0x9dc009835106fe 0x35e1e4828701ae 0x62c06580a711cd) (w 0xee42f380a686a3 0x9dc00983510402 0xbac3c240a78316 0x77206bc0d706a3)) (q (w 0x25ba0eec8510696 0x174406b434b8762 0xc3433340d7850e 0x35e06b895c850f) (w 0xc341eb847f0b2d 0x1864263862c8773 0x1d1400e8738882f 0x131c34d86ff0e7e))) (q (q (w 0x1b4c2638738803b 0x9bc45786228887 0x188a137c0b301ae 0x324226446d81ae) (w 0x1c341b58530889b 0xc0c51d83d7054e 0x14743a887af0b2e 0x1cdc03a830d0236)) (q (w 0x192c078873d12da 0x288c48482bf0db2 0x4c236822704de 0x292223fc0b304ee) (w 0xc34139448b86e2 0x4942cb828b07ae 0x1560cb80550ea2 0x16840d685070511))))) (q (q (q (q (w 0x1c942f0427387ae 0x80c0a38273061a 0x1d402a80a90402 0xcdc1e4846d044e) (w 0x147441882e880ab 0x1d40d6811b14ce 0x1bc43818707061a 0xdec1b880f70e12)) (q (w 0x9bc266805506ee 0x2cc19b83c908fe 0x3de113844c80ab 0x1b2c186848b1475) (w 0x15436a825b0da6 0x11b413b801301ee 0x15619b83c908fe 0x9dc009818b0741))) (q (q (w 0x9ce1868a3a81ef 0xa2639d873500ea 0x1b54369825b04e5 0x802144c2890992) (w 0x14840cb80a90aa6 0xa24590428b844e 0x3dc19b828b0b02 0x29c059846d00aa)) (q (w 0xcdc2368055044e 0x11b411380a681ef 0x502053c055066e 0x192438580f106e2) (w 0xa220a0c4c90e76 0x1b2c18683711492 0x9bc05381410daa 0x3dc05983a1066e)))) (q (q (q (w 0x62c13b801300aa 0x624088405592ba 0x9dc009818b0c5a 0x11a009c05501ae) (w 0x4c11383370316 0x28bc438404780aa 0xcdc13c40a792de 0x4e0098227008e)) (q (w 0x10e4023ca29089d 0x5063cc819081ef 0x5020c4c4c50e1d 0x9340b880eb00ea) (w 0x29b40d085e10eae 0x4c02a826b0fda 0x4c11386228027 0x2a1a009c95d01ae))) (q (q (w 0xd1a02aca4b0776 0xcbc55c84b1121a 0x9be1e78ab881af 0xb2a13bc18b0be9) (w 0x7ac087427987da 0xa2622b876a821f 0x29a145c09d155d 0x2a6441340a7801a)) (q (w 0xba629989548597 0x262193c459064d 0x2a6441740a7814e 0xd1e1878a3a866f) (w 0x35e19780d70575 0xdde23585791475 0x19921bdc0ff1021 0xab436943a1855a)))))) (q (q (q (q (q (w 0x113626486cc8793 0x1862236c4c90bf1 0x2bc45d447f8992 0x12e63d78a3a8917) (w 0x1bc225fc44d0e31 0x4dc15c422f845e 0x46005800f0022 0x1dd2009c0130d05)) (q (w 0x4ea232c4650b82 0xdc436644c383a2 0x2a4c33744d98d96 0x19ba274c01309bf) (w 0x116421a44f19626 0x1ea408e8a9c886b 0x14062ed85d90a42 0x1d12285c4c50e7d))) (q (q (w 0xc443024513898a 0x145e15389328a2b 0xe9a28cc15f0e39 0x4c3374525865e) (w 0x2aa41b886828027 0x1324369452b8cfe 0x1c241b887168a6b 0x132436c45518e7a)) (q (w 0x13622aec7410aa7 0x12fc2ae8371163a 0x158e26c86d8897f 0xa7a2b5c1d115b9) (w 0x2c222c1c32f05b6 0xd3c258407780ee 0x274c0ea80cb0922 0x32c3fd44b18666)))) (q (q (q (w 0x168e0658a0c8b23 0x18542dac2210ecd 0x17062cf867b0b4a 0x172633d82210c29) (w 0x17022e5c0a70fd1 0x13a4547866f014e 0x13141ff86688bbb 0xf4c2d0852102da)) (q (w 0x2a404f88550762 0x3940ca416d8482 0x1ea422040e5831e 0x3942f9c5390bcb) (w 0x5c40b681fd028e 0x13a4120810104a6 0x2a3c2ee866f03a2 0x1e340ae84b682db))) (q (q (w 0x16842cc85610eca 0x904216815d87ae 0x2640b682070cde 0x1ee20b6ca8f09d2) (w 0x279a053c0a70b96 0x29c120c1d10202 0x21da053c09902da 0x1164173816d82c2)) (q (w 0x1102053c0a709de 0x19fc3378027031a 0x29e5498a8f014e 0xb6c0bd80471369) (w 0x1f5a023c3df0206 0x17020c6c1d10196 0x57a173c66f008e 0x634173837f0222))))) (q (q (q (q (w 0x44654980a709d2 0x18520afc9d10b81 0x19bc0af837f13a2 0x44427784590962) (w 0x27aa088c0a709d2 0x195c3088659102e 0xe9c14f80fd0762 0x35c16d80a90956)) (q (w 0x259c19784b10b82 0x19bc053809909d2 0x4440868a930222 0x3040b089ba814f) (w 0x35c023887281af 0x1db2023ca93014e 0x2ac2086c4d309a2 0x116406b89d1027a))) (q (q (w 0x11e053804709de 0xcbc15d41118132 0x135c26a876c82bf 0x131c08686d308ca) (w 0x7600e867e821b 0x720b0c6db0192 0x1b6c0b0815f08ee 0xa840d78477021a)) (q (w 0x29c08884e90cde 0x11c0138a93008e 0xdc44b5867e803b 0x29c088801d06d6) (w 0x9e16d8a2c803b 0x1964337834b07fd 0x1b7a023c67b0152 0x196402380cb024e)))) (q (q (q (w 0x26d2023c66f0c36 0x5ec4b782db1346 0x40c023867b02da 0xee436f40a78cf6) (w 0x5b437580a7031a 0xdfc373840b008e 0x3c33d40478c36 0x13a402386e501ae)) (q (w 0x1d4408e4047803a 0x6bc18680750f26 0x884086c611014f 0x1992088c0a90ece) (w 0x1db2088c111014e 0x277a093c1af0696 0x11c337812704aa 0xec404f8854824f))) (q (q (w 0x27c11881fc813f 0x155c3b7818f028e 0x5c412a827d0eda 0x17040e88253049a) (w 0x11c0d784e9024e 0x4042e0409f8cde 0x19bc274809f0206 0x2a41bf810c813f)) (q (w 0xc0c2f48792821b 0x6bc308830d00ea 0x2a3c1b382a706fe 0x19bc04f810d06d6) (w 0x95441e409f808e 0x57e129824d02e2 0x9e468800d004d 0x93c12681d10271)))))))) (q (q (q (q (q (q (q (w 0x7f62f2855e82c3 0x49c0b0825504fa 0x49e3378047035e 0xd042b6424d8206) (w 0x165c3ba845f07a6 0xc4c18b87650aae 0x464464851b0ea2 0xa7c05487fc853f)) (q (w 0x4b42aa85950b7a 0x40407f859f0b26 0x11c09380eb049a 0x29c32e41278cde) (w 0x26d2053c0a90192 0x5ec00783ef05b6 0x11c33780a702da 0x11e0938371013e))) (q (q (w 0xc52053c0c90f4d 0x7440c682530e0a 0x27c02380a70ffa 0x1ff2023c12706e2) (w 0x11c08180a70202 0x11e04f812706e2 0x27e0238725001d 0x12541d5842909c9)) (q (w 0x8844f587c30762 0x4b63ad827c824f 0x95409380d70c4d 0x6340b082530aa2) (w 0x7404f85a503a2 0x27e02384e90dd2 0x27c08181010b49 0x1a942074047808e)))) (q (q (q (w 0x2a430d865906fe 0x27c0868110813f 0x27e054866f09d2 0xeac19183b111d9) (w 0xdc416d80d7875e 0x2a404f80c90cfe 0xc3407881ac813f 0xf1c35283d30c72)) (q (w 0xb6c57783ab0762 0x196437284c90dd6 0x2bbc26486ea821b 0x1b1c08683710cfe) (w 0xc3443e410d8dca 0x1112088c40b035e 0x102c16d83ab0762 0x1db2093c66f035e))) (q (q (w 0x6b61d883c71032 0xeac126c2d507d1 0x1cd214fc1af035a 0x19fc1b2832f0992) (w 0x199414f836b06e2 0x27c08681270da6 0x11c337801d09d2 0x186c06487fa813f)) (q (w 0xdac1b8837f0cfe 0xebc19a86ea821b 0x1a944ff82d50992 0x19ec363866f021a) (w 0x43604f804709d2 0xd42093c1110cdd 0x185434480a715de 0xdc41bf867f0b22))))) (q (q (q (q (w 0x19fa093c12706d6 0x6b41b5837113a6 0x132439a83350752 0x7409386d30b3e) (w 0x4340d7809f008e 0x2ac111409f8cde 0x148c08d8b310a9e 0x6ac0d385210286)) (q (w 0x21f446485a103ca 0xc341eb890102ba 0x102c33c86e30dba 0x25ac30d410d8dce) (w 0xdac1b8837f0cfe 0x13243758659021a 0x1b1c075866f03d6 0xdc41b2867e821b))) (q (q (w 0x444086412786d6 0x27c274866f008e 0x155c3a88b0c8287 0x199440c815d84fa) (w 0x3f40d780eb0286 0x13a43378047021a 0x160c1334143813e 0x79605480c90c22)) (q (w 0xd941b3832f080d 0xdc41bf867f03ca 0x50e023814306d6 0x6b44fe824d0cc9) (w 0x19bc0d781110b3e 0x26c05386148223 0xcbc17c8676814f 0x19fc05381270146)))) (q (q (q (w 0x50c088837106fe 0x74023809f021a 0xab41ac409f89d2 0x4362cb8587014f) (w 0x154419183b107a6 0x12ac1d783ab0cfe 0x1b54264873b05b6 0x44604f8733008e)) (q (w 0xf4c18483b513b9 0x1be4347815d07ae 0x1d442cb82590e46 0xaea0a1c0750236) (w 0x50c2a881e5094e 0x9ec58188d3043a 0x46c3a885570b2e 0x199c323825900ea))) (q (q (w 0x19bc08880eb01fa 0x27c36a84e90dd2 0x2bbc33f4111808e 0x189c34880c1055a) (w 0x199c06989eb00ea 0xec41e3864704b2 0xcd41d783a905aa 0x13a437484c90e76)) (q (w 0x3062d286d50e4a 0x125412c877f0f85 0x1cec07c84910c8e 0x26c05181270992) (w 0x4442d280c10142 0x13a4374866f003a 0x27c39980470daa 0x11640bc88c0803b)))))) (q (q (q (q (q (w 0x76549801c808f 0x27e0bb81d104a5 0x1d3a060c3c70751 0x32c5774111855a) (w 0x50e1e3864a824f 0x182c356845900ed 0x11240d081b9035e 0xec41e3864b061a)) (q (w 0x131c16d87450756 0x9e37680270db2 0x247427e89571351 0x1ea403782ad14ce) (w 0x5442ab855f0bd2 0x6bc0af812d04fa 0x1cdc37e86970d5a 0x5c42e280890e1a))) (q (q (w 0x74412a809f04a6 0x1bb401385c502c2 0x1de00e873d09d2 0xb5453388071239) (w 0xcd41d483af0762 0x9c2e280770aba 0x7439b873d0e1a 0x1cb4007402789d2)) (q (w 0x54604f818c80ef 0x32c0a88aef0ab9 0x1cb401380770b8a 0x40c2e24027803a) (w 0x1de013801d0202 0x1d451d857f0449 0x1d3413e4151835e 0xf640a381a107fa)))) (q (q (q (w 0x116456c819f0336 0xab448881510d5a 0x1a5c0f5870d061a 0x160a0a8c7370e56) (w 0xa6443480a90192 0x544197884d074e 0x3f4335864b04b2 0x1cb402d805300b2)) (q (w 0x3f627486ed0e7a 0x81c0a3811104f5 0x1bb43868201040a 0x96415d873709d2) (w 0x3e4249864b07b2 0x1714050809b0146 0x1574263874501fa 0x1bb401380770db2))) (q (q (w 0x94a00ec4e9003a 0x9e04f81770276 0x1de54d84c70791 0x27e37783bb0c71) (w 0x2c3a07ec4550fad 0x28c24941118646 0x1d454140a38142 0x5761a6877c82a3)) (q (w 0x1a4200ec9090039 0x16d4308416185aa 0x6bc3df41798cce 0xcc442a418d8f1a) (w 0x43e0878b38835b 0x28f2042c0610109 0x287c29841e59062 0x8761638360840b))))) (q (q (q (q (w 0x1ac203ec07d0d61 0x196435286e715d6 0xbc01583668447 0x89610c8400805f) (w 0xffa126c30f1655 0xacc3c84259815a 0xa7e0df819c84cf 0xa862238451059d)) (q (w 0x2412163c0cd1311 0x203c3cd42cf861e 0x68412a88e085cf 0xd240ae42f984f6) (w 0x1ccc0a786be82bb 0xc5e3fc8a668627 0x2b41a0c7cb032d 0xbe617c827e8693))) (q (q (w 0x298a1a5c14f0691 0xc7c0434361888e 0x272402c878a8773 0xf263a98af880b3) (w 0x7ec09d802b033d 0xac56b41d183a2 0x5f4087865487d3 0x5f601a8aca821f)) (q (w 0xd7a203c14f0079 0xab41af440f8f9e 0x199415e86bc8853 0x19c08e42bd8e0e) (w 0x111628b8302885b 0x11261bc837d0add 0xd9222fc80f0839 0xf3c2d14465879e)))) (q (q (q (w 0x1c00680d0894f 0xd0c04585648963 0x8c0b28a108687 0x64c0c8808f0092) (w 0x1484283811d0236 0x114c453416583c6 0x8c02484fc83c7 0x46c0c98191011e)) (q (w 0x1d43a8876f032e 0x242f382ba8047 0x9fc0b2827c8093 0x22c08c41658ac2) (w 0x64a045c0ab01b2 0x141c06f407f80fe 0xbd44da40ab8ac2 0x155c2e1886c81bf))) (q (q (w 0x88428d87510eca 0x1d942ab893a8323 0x1e3217ac51b0ea2 0xc3448541fd83fa) (w 0x127c2a181ce89ab 0x135e1328af8893f 0x145e28d87b315e5 0x21a180c5790601)) (q (w 0xfc03e40298052 0x21e54884ba80fb 0x1ebc1af89430609 0x2f428d851d0b12) (w 0x3ac34844bb9396 0x1b342f1863e8a47 0x2bc1ad45438dc2 0x13b4201454f86ea))))))) (q (q (q (q (q (q (w 0x9ec3b188988aa3 0x10b22aec5610a42 0xf5a2b2c60f015e 0x165c25b827f08c2) (w 0x146c3a887650aae 0x15be03a816488c3 0x27b22bcc2071019 0x160e0d7878d00ea)) (q (w 0xb60cd802d0331 0xbe2052c0a503b5 0x28f20cdc17708b2 0x5dc3de42f98812) (w 0x5ae0b585ba8b27 0x2af22d1c83704f5 0x211c35e45b585b2 0x174c45945bb8d86))) (q (q (w 0x11e44ad45bd8aae 0x16162c28359067a 0x1706198832f03b5 0xd6414a832512e5) (w 0x165c2f485870122 0x20e214ac2ad07ae 0x5a400b818503ce 0x36c13f808b01b2)) (q (w 0x29c41d44169823a 0x5a413d4185874e 0x79e3aa827a82d3 0x7ec0cf805303a1) (w 0x1b6410986c6833f 0x63e0d7818e83a3 0x20f20fdc4ed1269 0x982192c1410472)))) (q (q (q (w 0xc042344261835e 0x170e1d882588603 0x2af22e5c8ab06b5 0xa6413345dd878e) (w 0x299c0b285a084cf 0x5022fac075035e 0x57c12580eb02e2 0x9541e4811a8283)) (q (w 0x6bc0af814101d6 0x57e24a85d48283 0xf2623d84830ca1 0x53c03a82c50765) (w 0x2f420789ca858b 0xcde3a58336881f 0x295a0fcc1f905c9 0xdcc2f542e588b2))) (q (q (w 0x37e17680de8bf7 0x1676374859d04f9 0x180e39f81af0ddd 0x18260cb880f0d0d) (w 0x13ce2798aa50e2d 0xe3a314c0eb1189 0x1782318c82b0456 0x9ae168826b0fda)) (q (w 0xa12168c1770869 0xa161f883ef1272 0xa041254435848a 0xa1400981fb062a) (w 0x259a0fdc43504d6 0x81c0af424b89da 0x89c1258a8f048a 0x139c27583b1048a))))) (q (q (q (q (w 0xe4c246415f8fda 0x912125c4e1156a 0x9ae27689350502 0x9ac3e6824b06a1) (w 0x188a0afc1fb02be 0x89c01080e90632 0x9140d081bd0376 0x10f41f784ed126a)) (q (w 0x13520afcaa902be 0x18c412241bb855a 0x57c05942278452 0xf3c113868303f6) (w 0xc4418140138026 0x7ee058835c82bf 0x28409c422786e6 0x4e00984e88453))) (q (q (w 0xce01a803310ed 0x74c43c87f30629 0x1e2c1458138806b 0x9161b8877483a7) (w 0x1e32125c0750281 0x129453a426b944e 0x161c4ba42818536 0xa2e15684ba850b)) (q (w 0xc661528381058d 0x74a1c9c32f01a1 0x19c305405980b2 0xe4e19a839283a7) (w 0x42433a86c90a21 0x36411c8043002e 0x9ec08e808b01b6 0x163c2b085210a1e)))) (q (q (q (w 0x426057889306b6 0x149221ac3cf0b21 0x115c52244a5879e 0x6b61e781ac8977) (w 0x3f2027c49d009d 0x2425340fd88a6 0x10462288410894f 0xcda140c2a30501)) (q (w 0x1fb453142a39532 0x57614d815c866f 0x67a0b5c3e502d5 0x1144553419f8492) (w 0xa6e256801c8493 0x122133c29d04cd 0xe2413740498196 0x144402189ca89c3))) (q (q (w 0xab4033840e89d3 0xd14046849e8a4b 0x210406c81f103c2 0x143c1ba80b10432) (w 0x161c2e9858f0a9a 0x78649e835a811b 0x4221a2c3710ba9 0x110432f410986ea)) (q (w 0x117e22f811c893f 0x126a2c8c84b0ca9 0x196432f827b0f56 0x10a605e84288c63) (w 0x24a319c2ad081d 0x244c12e8043003e 0x9ec4e588e915e6 0x9762b085210a9a)))))) (q (q (q (q (q (w 0x3a6074806712b9 0xcce19981d70925 0x18e6004800d00f5 0x1aba2c8c5910cd5) (w 0x8843b841d183a2 0x186c59486e88c7b 0x190e37086e70dda 0x5e633281790cd5)) (q (w 0x2ca2324c0750ccd 0x10b42ff46518432 0x18dc13286da8ca7 0x84c3e24265902e) (w 0x10cc18e843a8cd3 0xc0c2d6881c863b 0x1af405e86648867 0x1abc26486c08877))) (q (q (w 0x19f62cb84408b5b 0xd6a344c2610cdd 0x27a436246938906 0x1f7c1f582d28d33) (w 0x288c11682708d57 0x1f7c355838f0fda 0xd4425084ad078e 0xa7415f8350845b)) (q (w 0x131c367422d845a 0x8b405942718e5e 0xe3e18686e8845b 0x1b52256c2db12d1) (w 0x4f424946ab861a 0xd941d48a090136 0x129419788df05b6 0x131c32646ad879e)))) (q (q (q (w 0xa3c2b9464d8c6e 0xafa360c2ff05c2 0xd4411680b30f9a 0xd64156843a845b) (w 0x434220435186b6 0xf5c1858b04821b 0x88433546cb87a6 0x2b340b646d78c22)) (q (w 0xdc4137867e8dcb 0x102c1bb46eb86d6 0x1a40d887b086ef 0x16f61ba85bc8df7) (w 0x2932381c123119d 0xafa382c009079e 0xf7405142bf8b9e 0x19c25c851c8b9f))) (q (q (w 0x1b1a25cc42d061e 0x1442244c0630912 0x7cc572801f0086 0x15343cd81190116) (w 0x12d42ed85210a1e 0x1e74377849712fa 0x19e436e83d7060e 0x1222383c0ad06fe)) (q (w 0x15343cd81f315ca 0xe3a244c0ad0a42 0xf5c25b84090e0e 0xdfc24485a10bb6) (w 0x186c03e86b10dda 0x1bbc3ce838e8913 0x20ec25b84970812 0x125e183837f0bb6))))) (q (q (q (q (w 0x1ac160c2c10685 0x36c06c81f3003e 0x143c2a6879b0232 0xf4c17184970a42) (w 0x19e436e86e307ae 0x150200fc0ad06fe 0x7c441d84991662 0x15343b2879b0116)) (q (w 0x16842cc85210a1e 0x2b4244866f003e 0x186c1bf86790dba 0x7e03e86b10dda) (w 0x25221a1c4571481 0x279a244c3cf065e 0x103c35844978f2a 0x27ec53e82a48933))) (q (q (w 0xc84502891a8a83 0x1782190c2cd065e 0xdc41ac47078f9a 0x1c2e3a389248e13) (w 0x99238cc2a7044d 0x237a132c255049e 0x56420143bd877a 0x1c9e0ad84028e43)) (q (w 0x7660ec83e30921 0x2a9a10ec21d0ef9 0x142438d472988b2 0x1522284c6b70c42) (w 0x25f22a4c17708b2 0x864463473186e2 0xa8a39ac0ad1382 0xdc41ae42a38342)))) (q (q (q (w 0xec4481473b855a 0x1d061d783a905aa 0xb542cb83db074d 0x3ac08d857d0ea2) (w 0x12bc20943db8e82 0x279a0b7c16f0586 0xac2dc42c39412 0x8640f9402b8062)) (q (w 0x7ee1ba81fa8827 0x13aa1bacb150f01 0xa841b044af873a 0x13ae115820086c3) (w 0x265a04ac0430129 0x178456f47438026 0x1d2622b8b3a8e8f 0x4c06680cb0cf5))) (q (q (w 0x13a627481188e9f 0xa9c1a1c3430f09 0x109621287848eab 0x1ab23abca0f0f09) (w 0x19c2fb475b8a82 0x17fc37d87168ebb 0x13cc35387150d6e 0x217c4d9892a8d4f)) (q (w 0x102c28447638026 0x1c6c51887150e2e 0x1d9e20a81228a13 0x1da6156830f1159) (w 0x52457981670325 0x147429b851b0f66 0x59e24987848293 0x121619183d9090a))))))))) (q (q (q (q (q (q (q (q (w 0x2b12249c3110df5 0x1f6421646fb8e5a 0x1bee0bb86fa8ed7 0x7b2382c7050f09) (w 0x1cc08a8abb0552 0x674290828283db 0x1054220866f0b42 0x2a9a141c0bd09da)) (q (w 0x4bc01e476d89da 0x10b201ec1310266 0x19aa099c30f0f6a 0xcbc3c24771951a) (w 0x123e2478784865f 0x1e12246c48d0f09 0xf743c244918922 0x121e243878487bb))) (q (q (w 0x1e120edc47703b5 0x128c3c244a18942 0xcae19587848947 0x1e12196c32d0f09) (w 0x75c3c24335866a 0x7560ea878483af 0x215a255c4ab0f09 0x11dc1ef477788ee)) (q (w 0x1de644d878487bf 0x1e123bdc8870f09 0x25343c2477d90ee 0x1e0e3db87848eff) (w 0x1e12254c4770951 0x14c43c2478792a6 0x1e2e4e187848a63 0x1e123c7c477134d)))) (q (q (q (w 0x27543c2479193a6 0x1e664d687848f2b 0x1e123d0ca130f09 0x11dc4c347a79466) (w 0x1ed64fa87848f5b 0x1e12346c68d0f09 0x9bc3c242898512 0xb4e169878484df)) (q (w 0x1e123dbcacd0f09 0x26643c247bf90fe 0x1f2e43087848f87 0x1e123ebca0b0f09) (w 0x23e43c2405d80ba 0x9e613c87848fbb 0x1e12166c2cd0f09 0x11dc4da47e595de))) (q (q (w 0x1fa658387848fcf 0x772027c477009d 0x227c3c241dd88ee 0x26623b80988fd7) (w 0x1e120b6c16d0f09 0x11dc07347ed90b6 0x49e093878481cf 0x1e1225fc477097d)) (q (w 0x12943c240a38146 0x8161028784894b 0x1e1201bc0370f09 0x12ec3c247ef90f2) (w 0x1fc64e487848977 0x1e1201ac0350f09 0x11dc06f405980b2 0x1386270878481bf))))) (q (q (q (q (w 0x1e12131c47704c5 0x1fcc3c243938726 0xce01987848fe7 0x16b2356c6ad0f09) (w 0x1bac3c245ad88ee 0x12b625687848dd7 0x1e12199c3330f09 0x173c3c246e58dca)) (q (w 0x15062a087848b9f 0x1e120ecc1d90f09 0x125c3c242bf857e 0x1fde4e88784892f) (w 0x1e123fcc8810f09 0x11dc05243218642 0xef61de8784814b 0x1e12244c4890f09))) (q (q (w 0x1d6c3c247498e92 0x11de23b87628eb7 0x230a3b1c7d9023d 0xf3c3c74785861a) (w 0x70c1b988b48fb3 0x1ab41e5831e9003 0xb3625282cd05da 0xbb6358807d02d1)) (q (w 0xc7e358807d1355 0x6ac206814b0a75 0x6ae13482968297 0xd5a134c94f10f5) (w 0x31c3dd4297956a 0x14ee1648a1c881b 0x1dd41ec849505a5 0x81415386bd11d6)))) (q (q (q (w 0x762102c6bb0a62 0x124449c84e7013a 0x1dd42318495087a 0x1af42dd807d0816) (w 0x1afc10285410706 0xf0c19788691316 0x16ac35d87df077e 0xf4c2cc87650b2e)) (q (w 0x29a0ecc6c30762 0x161c1868091067a 0x28c04e87e48123 0x1d5a051c7a10eae) (w 0xb6425242058ab2 0xf2c4be86c4867b 0x10543a886bf0b2e 0x2a4015869f032e))) (q (q (w 0xf3c53d863506d6 0xcf435b832f0caa 0x1a4219ec26f0d76 0xa9c2dc869f000a) (w 0xb5432a833d06d2 0x12241d480eb094a 0xcf61e7832f10ce 0xc1c186841f0d7d)) (q (w 0x109c35b83811186 0xa9c15982b705b2 0xcbc1e786bb06d2 0xdac25282d5040a) (w 0xf2c34c43bf84de 0x1aec16c84410d7e 0x1adc137836b094a 0x195408c87510b2e)))))) (q (q (q (q (q (w 0x3ac1df80a9067a 0xcf61e7832f0752 0x1244164834f123d 0x26c05083690ff2) (w 0xea402d833d0ce6 0xcbc1e786bb094a 0x1d74193869e80b7 0x195415384d5000a)) (q (w 0x1954433898d1306 0x1a643ca8103027a 0x1f7c4e684ab01d6 0xec4102832f079e) (w 0x1aec02d86b7061a 0x7641e640a186d6 0xdac35b834d020e 0x16c0508299070a))) (q (q (w 0x133c35e41d9879e 0x18d41e386c50a82 0x1adc18683b103b2 0x1aec02d829906d6) (w 0x1afc05083850d86 0x21a41e186988143 0x3ac32a81190152 0x1684290832f079e)) (q (w 0xdac35d86b707a6 0x1b120ecc05b0762 0x17dc1e38951063e 0xec445d82cf0c6a) (w 0xb541c083830caa 0x1f9425588970152 0xf3c35781d904f2 0x14842b0874b065e)))) (q (q (q (w 0x1aec35b83d30b42 0x114402d83b106d6 0x254417641d98142 0xb3c08e80430bee) (w 0xe0c05486170232 0xbbc13c87e50702 0x19c435c82d5073a 0x14842b0874b0d66)) (q (w 0x1adc1e985a10a1e 0x16c1d8836b0d76 0xa6605084510caa 0x17dc002829f0d3d) (w 0x93408d848910ce 0x1e5448780eb027a 0x76432a82990956 0xcbc1e780a108a2))) (q (q (w 0xf4c2d08521040a 0x16c1d8836b0d6e 0x1e7402086b68143 0x1d442cb84c70d8a) (w 0x1abc32a86351176 0x26c3398871095a 0x2a4137805b0762 0xf7410e8a910ff2)) (q (w 0xcbc1e780a1040a 0x1b427e84488083 0xc141e9830900e6 0x1d443d7859705fe) (w 0xf1c34c41d98a3a 0x125c35788bb0c6a 0x1ae40ec81970d3e 0x16c1d886b30ce2))))) (q (q (q (q (w 0xb5429880a9054e 0x195406186170112 0x12ac16d8205027a 0x9bc1e787f90082) (w 0x1f82020c6b70142 0x1d435b84d5045a 0x1af435f869f055a 0x19fc22b845108b2)) (q (w 0x1e0c13482a480b7 0x2861ee8577088e 0x1f74250898f0835 0x28434c41d9888e) (w 0x19fc35d82ad0d7a 0x252a02dc04100b6 0xfac52c42058b6e 0x9a62fd85fe843b))) (q (q (w 0x4610e8ab50021 0x198a10ec18302e5 0x2a840d787b100ea 0x19fc35d866f061a) (w 0xb4c3df82d10512 0xa741f583910166 0x265c1f783ed07e2 0x258a14cc7250e26)) (q (w 0xb261f683eb08ae 0x1f341d885f50cc5 0x19bc37a868507c2 0x265c1f783eb05a2) (w 0xa6614c87250e26 0xc8c144810d1541 0xb4c29f867f0a56 0xfac14c822d05d6)))) (q (q (q (w 0x1c4c1f683f1053a 0xe5448442898e4a 0xe44228831d0f02 0x242214cc3f107d6) (w 0x14fc228831d073e 0xa261f582890532 0xbac3f98b330a7d 0xa6614480130ba2)) (q (w 0xc342ef84d1099d 0x14ac1648aa1055a 0x1704168872d0cfe 0x1fcc29f8323006e) (w 0x4c1f783eb0722 0x1c9414c869d0512 0x11bc01bc2990166 0x1c4c01b84510512))) (q (q (w 0xd6c3e984b6806f 0x3e01b800e8513 0xe0a14cc0370549 0xdc3ef429d806e) (w 0x2e01b800a854b 0x2502164c0370951 0xdc1c042cf806e 0xbbe01b83ca85db)) (q (w 0x1d2a18fc0370f15 0xdc1e0433d806e 0xd3e01b838a869b 0x1e9a1c0c0370bc1) (w 0xdc5034383806e 0xe4601b884c8717 0x28aa1cec0371401 0xdc54f43bf806e))))))) (q (q (q (q (q (q (w 0xf0e01b8ad08783 0x2021e5c03710d1 0xdc5674081806e 0xf8601b87dc879b) (w 0x7da1f5c0370fc9 0xdc40a41f7806e 0x38601b80e087db 0x271218ac0370629)) (q (w 0xdc09343ef806e 0xfc601b841e824f 0x29e2124c0370491 0xdc26d441b806e) (w 0x118e01b8466883f 0x150218cc0370631 0xdc1b04467806e 0x11be01b872886c3))) (q (q (w 0x1d6a1bac03706e9 0xdc3b64497806e 0x133e01b87468953 0x6aa166c0370599) (w 0xdc05141ab806e 0x28601b80a08147 0x104a01bc03703b1 0x7243fa41d98162)) (q (w 0x136e24a84908827 0x36a273c2110691 0x36617180d90582 0x8ba160c3cf1525) (w 0x196a295c6f1017a 0xf8c24845318d0e 0x14fe1e7822e8923 0x1bc420780630491)))) (q (q (q (w 0x926148828d079e 0x1d434382e70c39 0xa3412486a30006 0x9541b04249851e) (w 0x9fc59e82e78342 0xd4c24b43618426 0x1dfc2bb82d30532 0x92448442d387ba)) (q (w 0x9fc36e42498cb6 0x102423a81a1037a 0x174c1eb84b7060e 0x163c2c385610b2e) (w 0xa44146837106b2 0x1b2426386fe86a7 0xc1c20485b90f3a 0xff41fb814700c6))) (q (q (w 0x1ebc2d7830505fe 0xa4c147828d0b16 0x11d611686fc87ef 0x125e149828d1085) (w 0x15fc2a0c6a10de5 0x115c24b86f68ab3 0xa34298857b0bae 0x43c3044497851e)) (q (w 0xa3c14680030cb6 0x125c27745318d46 0x14c60f586a30a62 0x1a8c298849712cd) (w 0x14c6295865a892f 0x16ee148828d0e11 0x16c22a0c7af0a81 0x8b437e88eb0ab2))))) (q (q (q (q (w 0x1bdc149828f051a 0x125a2e0c2490df2 0x15622efc3cf1526 0x92437c828f051a) (w 0x15ec2c485308ab3 0xa3c2dc8063060a 0x51c2ef85c1092e 0xa4c2ac85b107fa)) (q (w 0x162a149c6f7051a 0xa3432d852b0a82 0x259c12486f9051e 0x92624b829308b6) (w 0x13aa149c2d91435 0x8bc30e86fd0152 0x29a42c4837306e2 0xa34350830d0af6))) (q (q (w 0x9243598291051e 0x9243598b510de2 0xdc423a44978de6 0xa3c146830d14d2) (w 0x1bc424b86f30522 0xb6c18e44758df2 0x115c1ee87ed0aaa 0x1acc19783cf125e)) (q (w 0x22ec31d44978492 0x1fdc256865b0d92 0xf3c15d85550152 0x92435984a7065e) (w 0x9bc1b58784895b 0x11d4379828f051a 0x12b423a452b8df2 0x1bcc35085810a42)))) (q (q (q (w 0x14ac14686f9051e 0x1a8a23ac475092e 0x1a4403a84979586 0x3ac029824d0bfa) (w 0x196c23a828f051a 0x182424b40538de6 0x2a402b81330bfa 0x196c02983eb0956)) (q (w 0x11d4379828f051a 0x25c40c2405380ba 0x3402983b114ca 0x223a029c32f079e) (w 0x18741838221084e 0x155446186fd077a 0xdac17682ef053a 0xb4c35682d9094e))) (q (q (w 0xf3c147828d08a2 0x1b7423a8053065e 0x1bcc12486b30026 0xa8c4bd4057894a) (w 0x3f41b586c90c76 0x32c093810101f2 0x1b7400481d50f22 0x1bcc12486b30026)) (q (w 0x3e61d883cf08ea 0x1df41e583c50209 0x155443380cd07d6 0xcbc1e782490d66) (w 0x15c07c805700a6 0x15e484847480a7 0x13b407cc3150671 0x1874057860881fb)))))) (q (q (q (q (q (w 0xa3c14686a30006 0x49e1ee879e820b 0x13ac3c481d50aa9 0xdcc054861d0456) (w 0xb6c1fb8359045e 0xa3409380fd0dee 0x1acc02b81050522 0x196c23a86f30492)) (q (w 0xd4a02bc0530de2 0xfdc37b40fd88aa 0x11d407e8207099e 0x1bcc02986f10b76) (w 0x1a8a07ec2490d66 0x162c3d780fd0d0e 0x1bc4147828d0b76 0x14e379865b00a6))) (q (q (w 0x14e02980570df9 0x1bdc1e783f7045d 0x15ec2c4853e80af 0xa3402b86f90d42) (w 0x1aca02bc6f3051e 0x15c054824903ee 0xf3c08286f080af 0x15e02b80fd8cb6)) (q (w 0x11c01582410aa9 0x132436486090d46 0x196c147828d0152 0x14c1ef82490d66) (w 0x2ac0d786f8820b 0x1a1c2c08909024f 0xa3454986a300ea 0x4c36e865b051e)))) (q (q (q (w 0x41402b82490d66 0x1be414f85fc80af 0xc14350830f00c6 0x416147828d05fe) (w 0x1584348862904f9 0x6642c080630342 0x55c0bb81050b72 0x1b7432d828f051a)) (q (w 0x15c22b86f30026 0x1acc02984c90d92 0x2a409340538492 0x182403a86950b02) (w 0x14c35180fd0d0e 0xa3c146865b00ae 0x92435980130dba 0x9c080813680a7))) (q (q (w 0x161202bc155008e 0xc34122873b12b2 0x16342e9844d097e 0xfec2d885ab0afe) (w 0x154c33f840b055a 0x19dc1168089094e 0x51c0aa80570cea 0xfcc1ef80470992)) (q (w 0x11e4480408980a6 0x3f6186840b021a 0x8b42a9844d097e 0x197a082c2c10cfe) (w 0x1e415680270a46 0xc0418684f30e02 0x10f416a80630342 0xb944b385b90332))))) (q (q (q (q (w 0x224082817705a2 0xf7c22e8459008e 0x18c254407987e6 0x41620d84728113) (w 0x11a2093c7610235 0x147441880790a2a 0x10f403181a10236 0x5dc16885b90332)) (q (w 0x2312099c3df08b2 0x7fc101827d033e 0x49c3a882070aae 0x66403181a10236) (w 0x55c3a181770b72 0x10240f2418588b2 0xa9c49384050a3a 0x55c0c28a3708da))) (q (q (w 0x67e22c84c90e86 0xc443a887930899 0x154c23681b9124e 0x61e009822d030e) (w 0xf7c0c380570265 0x1a72099c021033e 0x4ce26281330b26 0x84080841d0f75)) (q (w 0x4cc19381bf004e 0xb5408d851d0f5e 0x16e4172819900c6 0x11c22c805702ee) (w 0x14d403c8020804f 0x18c183857c80f3 0x4ce1e0819d08e6 0xab423680670d21)))) (q (q (q (w 0xb04099867f037e 0x1e43d1844705aa 0x9c11680990a6a 0x1a52013c45907be) (w 0x22da099c44707da 0x11342b1830d0112 0x132401082c112da 0x61411680990266)) (q (w 0x227419b4027804e 0x64c13e814704aa 0x2cd42de804e830b 0x1c74400830703c6) (w 0x1314070870f04c6 0x13e0c5800308ae 0xcc41df80c30a31 0x131428c41878202))) (q (q (w 0x1ebc1578572833b 0x1e6c293851d0ae2 0x1c74186837d06f2 0xd5416e819d1016) (w 0x131433683f30e5e 0x14620cec05304c6 0x1d40ce82990832 0xac06384050cde)) (q (w 0xca44dc866d0d8a 0x237c15b89a5130a 0x2641e787b9002a 0x676262836b08ae) (w 0x25bc484899f086d 0xf3c0ce817b05b6 0x1c720cec4570132 0x19b44f3866f04b2)))))))) (q (q (q (q (q (q (q (w 0x30c504850b04c6 0xefc1d886c50592 0x6b41988435030e 0x674004800d0202) (w 0x61e1b584c50132 0x1c7433685c304c5 0x1d45a687ac833b 0x2a426280990cda)) (q (w 0x6b4061819c833f 0x19bc0a7850b033e 0x1ce404c83df0a92 0x67626286c5030e) (w 0x6520cfc36b08c9 0x5c438e83b1062e 0xa6416c8a290756 0x19b403a83670566))) (q (q (w 0xca4285836b079e 0x1524337814f033e 0x61c39c809907be 0xcc43dc84c50d8a) (w 0x676262819d033e 0xbec1b3802f0051 0x6c421c80df0c1a 0x6540c981710342)) (q (w 0xf3c08d851d0a6e 0x1ce40a783df06d6 0xa62014c4c5030e 0xd941b383290566) (w 0x142c1b583cf0052 0xf7c2a4866f00ea 0x1a42014c099030e 0xb541d28363054e)))) (q (q (q (w 0x3ac1b583cf0052 0xf7c2a4866f00ea 0x131404c866d030e 0x10244f284208053) (w 0x12042eb83f90682 0x2a408f87630a36 0x1ee433680750052 0x53c0ce80eb0202)) (q (w 0x26428585490cde 0x61c39c83df06d6 0xa64c884c50d8a 0x340bd81030f59) (w 0x3da006c0990052 0xa60bd82db1212 0xf3c014800b0f71 0x2640c383df098a))) (q (q (w 0xa61b5800d086a 0x81c2bb8603024d 0x19bc0be829900ea 0x237c01383670652) (w 0x1ee433680cd058e 0x1bbc01480eb0206 0xf7c0068013086a 0x2641e7836b030e)) (q (w 0x1fc095400d898a 0x264400986ef0c06 0x14743a885370aae 0x9c33780750236) (w 0x40c3dc866d019a 0x26407580ff0202 0x7e42894027898a 0x98c0bd822104a6))))) (q (q (q (q (w 0x1bbc06680c90f72 0x15ac01384c50026 0x4e2014c099040e 0x180a03fc17b0786) (w 0xf3c13288051212 0x1fc0a380130dde 0x81c2b580290406 0x107c04c8027098a)) (q (w 0x15ac014820300fe 0x1c72014c099040e 0x26541d8825512ca 0x32600986ef12de) (w 0x12419880cb077d 0xfbc16c829881bf 0x24bc0ad853b0652 0x8c207bc457134a))) (q (q (w 0xb6418c829904ce 0x62c06f87b90026 0xf3c00680290192 0x4ae0138099098a) (w 0x14428981e90ba9 0x68c18c827b0352 0xf4c2d085610156 0x13241d883c50e3a)) (q (w 0x4c377872f0d36 0x37c3dc80cd020e 0xa406480270316 0x13141e78099001a) (w 0x1fc20f40518652 0x5741d4407f8406 0x1441d540ab8652 0x1fc055812b075e)))) (q (q (q (w 0x37c3dc80cd01ee 0x3426283cf0192 0xa40c580270132 0xc5452f80988053) (w 0x9c03a80290026 0x279a014c4c50cda 0xa433780518702 0x6b2013c099004e)) (q (w 0x1eb404e80a50796 0x9c04c83cf04a6 0x2424285402985b2 0x19bc38e807513fe) (w 0xf3c43389490b72 0x19b416a800d0132 0x4041d287b9098a 0x131416d80990052))) (q (q (w 0x1f9c484844e8053 0x24da03fc3cf0052 0x1d4234866f0342 0xc342cd88b71062) (w 0x19b4075871d0882 0x104417b850b0756 0x1f9c21e84c5001a 0x1fc1e780990052)) (q (w 0xf4c23d85448053 0x1fe10c80ad0baa 0x17cc0a7825f0329 0x142c4b384570e72) (w 0x1b14006871d1212 0x5dc3378171004e 0xa404c84c5079e 0x9e1cc83ca801b)))))) (q (q (q (q (q (w 0xb04264825b0cdd 0x29603a85948053 0xbb416783670566 0x108c0d684e503ba) (w 0x2a4c27780270cde 0xb64014800d079e 0x2142e88128804f 0x5e2042c0631472)) (q (w 0x5641ef40ab80ea 0x11642dc8a1705ca 0xa6419483908193 0x99c01d808481bf) (w 0x1e3c06f8a390f2e 0x18c42780c90cde 0x3401480270bba 0x32433780a5079e))) (q (q (w 0xf3c0148027109e 0xdfc03f402780c6 0x11fc1d8844d0077 0x30c1d485ad0cae) (w 0x19dc198809b0196 0xf3c264822d0aa6 0x274217825280ff 0x1d42ca8101109e)) (q (w 0x1fc4b384590cde 0x39203fc027079e 0x19940a781f50826 0x141c2a680750cce) (w 0x21418383d50b42 0x17741d583b115ee 0x2a43d68171085e 0x1406380250012)))) (q (q (q (w 0x1fc066802b0cde 0x1e3c22b8451004e 0x297204ec00d079e 0x3fc1cd8085067a) (w 0x4a40e28082810b 0x11dc0308a3900c6 0x1e3c04e80ff010a 0x2400683cf08a2)) (q (w 0x19bc0638025019a 0x259c013807f0056 0x268c3f3400985d6 0xa40bd810312de) (w 0x341e7800905b6 0x9627687fe8013 0x9e0548203021d 0x123a014c3dd0d19))) (q (q (w 0x51c1ee84bb0966 0x1d940f881f30392 0x119c158407f8f66 0xda2041c3cf0532) (w 0xf3c15b8085865e 0x20c1958364813b 0x1d5a041c3cf08ce 0xbc402e83eb0452)) (q (w 0xf7422b809d0106 0x20e0bd87bc80bb 0x13b422380a10595 0x123411a8166814b) (w 0x11c2018137066a 0x32627683dd0e42 0x1cdc4148371116d 0x165c4ed8aa88197))))) (q (q (q (q (w 0x28ec06540df8bd2 0x3c414a88cc8197 0x17c42f68371055a 0x19c0e986050bf2) (w 0x37c072c0530196 0x3de27983cf0cfe 0x17bc1b882950ed1 0x3dc332866b0c9e)) (q (w 0x14c27983cf0cfe 0x32634180030192 0x39c065806708d9 0x34c45c860681ef) (w 0x204c17c8742820f 0x57c4e582a70b5a 0x20c4083846d00ce 0xf5c2d0859b0a42))) (q (q (w 0x13cc07b80e7097e 0xf3c33f80df0cfe 0x32427986830006 0x154c22387868193) (w 0x71c065857d05aa 0x3c4187824d01be 0x19ac325860b03a6 0x1a0c1e7867f0db2)) (q (w 0x55c1a140df8192 0x26202dc2a700b6 0x32c181805b0266 0x17a42d085211396) (w 0x16e1b883d70b2e 0x11b402f80a101c9 0x165c2f4805b00ce 0x13b44ae837107ae)))) (q (q (q (w 0x37c34180c90006 0x17a02dc3cf0cfe 0x1a0c02d830f01c2 0x18ba02dc22d0192) (w 0x6cc368405f8aca 0xf5a064c067085a 0x90c30840cb86e6 0x8842a140df8cbe)) (q (w 0x136c43640e58dc2 0x1cd410c81c9039a 0xc8c07280130d6e 0x1d4435485010aae) (w 0x194c38d806701e2 0x2a3c06586cd0c7e 0x16c06f80af045a 0x282033c3cf0cfe))) (q (q (w 0x45c38a81ef089a 0x2bc366863f01e2 0x19c18784f30cfe 0x2a3c33f84ed01be) (w 0x19e1e7805b045a 0x148402f80c912b9 0xf3c02d867f0b42 0x19c527862080bf)) (q (w 0xf3c1168a8f00be 0x2c944a5405f80b6 0xc3433f860b0e76 0x16dc11688c90616) (w 0xec402a83b50ada 0x1d942c4859707a6 0x1d44279830b0612 0x2bc24588c90a36))))))) (q (q (q (q (w 0x17bc30085ed01e2 0x17fc13485eb0bf2 0xf3c33f805b00be 0x224337405580a6) (w 0xf3c3fd405b80ea 0x11ba02fc0c30712 0xd0a033c9cb00c6 0xc604e8031056e)) (q (w 0x2260d181e902d5 0x2b8204ec1231179 0x1d4c4e540c987c6 0x14c27a40df967a) (w 0x3de02984fa81cb 0x15a2083c05309f9 0x14c4f7411780a6 0x4ae02982e88253))) (q (q (w 0x2c0209bc0531575 0x14c288413980a6 0x24e029809282b3 0x11220aec05302c9) (w 0x14c011415f80a6 0x59602981688047 0xa520b4c0530be9 0x14c12e416b80a6)) (q (w 0x5f6029856e82f3 0x5ba0c3c0530d95 0x14c274416f80a6 0x67e02981ec833b) (w 0x362048c0530121 0x3fc3f7405380a6 0x2d617980b481b3 0x1fe20d6c01313b1)))) (q (q (w 0xf940b741b3879e 0x6e61b9831a82df 0xc820e2c45b0e41 0xdc05241cd879e) (w 0x1644318866a806f 0x19b426b862e814b 0x273c23541dd8cb2 0x24440d08831054e)) (q (w 0x110418682830b36 0xcbc1d441e389da 0x7a610c805283cb 0x8020f6c3330145) (w 0x1665a887b700b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,100059182391311),(4,14429347855),(5,135),(6,16913195123),(7,139),(8,15973802198),(9,1581239),(14,9150621010532305518689),(15,614076294640189571752417296415),(16,1966192),(17,15238852603523117629471),(18,1004405533053411494),(19,963871486468358167),(20,1135043461042815090),(21,102816082485383),(22,8781686107067412504746),(23,999917878961627271),(24,127008022519922),(25,896319142465953906),(26,102816619380850),(27,1139543211842601074),(29,36574249231379230812790809),(30,247723820377620494),(31,1116992773347090489),(32,118209714733110),(34,91284893901607603404111910),(35,15168037003),(36,8486502191233452327059),(39,560825388364868412763394849041805784506399),(40,12550791322),(41,3122240456195116118808366857724225041658363910),(42,122608030023824),(43,1017916332405285031),(44,846779546632380530),(45,14965530639),(46,127008022642802),(47,136903627317395),(50,828762946549137542),(51,1288125706534314015),(59,1135033562417520711),(60,8855473085561743728755),(62,1116998272919207993),(63,127247965455200005283831830),(64,1400970),(65,1139543212044017803),(66,999917328065020018),(67,75264635318068610969821394),(68,19442231328228242143259605249863049250),(69,86448526675474818955157523),(70,849264348114804446113095409689),(72,8376924878735887951176224853385250),(73,34456525915544701768908806),(74,34457485285851971472023567),(76,16912957555),(78,594280736224117942634756128793),(79,9298023790046486437952),(80,1139543212849684594),(81,1017931725769457778),(82,74960485185537028854874142),(83,1540287703315832914),(85,614090803520912363533076127759),(89,2064570),(90,8154384206473894936712),(92,13208337187767973240879),(96,1139532765609566362),(100,74962440743135703331070106),(101,1585320400987488281),(105,1080966175620202523),(106,113643491624268673533354039),(107,67102836166825372690341910),(108,842273747042017394),(110,107295856132375647535620130),(111,36573216069578322816000014),(112,16980517087),(113,9150404801458388541468),(114,1787947744971800582),(115,12483190814),(116,1179663),(123,1823976541990764550),(124,1949898),(125,1292595222442278960),(126,36574249303442874983710807),(130,8892402629995918655633),(131,1841990940500246534),(132,460550267830307604527801688089),(134,4169428084752198066258),(135,117659959230487),(136,122059347435603),(137,1004414329884655786),(139,1787984033285242952),(144,4612231005115496538168),(145,1080990361923018823),(147,2398328957551734112270),(148,15089702383366206349318),(149,7626493056676983223126425174900808),(150,2398346971951317467174),(153,16980517095),(155,15089589791726120427526),(156,14942425704640249831496),(157,98416089710726),(158,124804368777350),(159,105565599539264),(160,56523849616816649693028366),(161,1139547059998621724),(162,23757471843),(164,86743637538542289527496718),(165,4169428075403597389838),(166,2398328957552807895062),(168,138550947733519),(169,10846928735012546469894),(172,17530678889124769464139782),(174,1072086299564922611997169934350),(175,15052993577442018426905),(176,914269209343770638),(177,100061396852759),(178,3568508561317665567577431767834423411974782986),(179,124258908258418),(180,279804675603069025059223126047),(181,282281462375986494279235420183),(182,69520134534379144305754226),(183,4132543599405718667321),(185,1342104577746755594),(186,1000285777286411089550051131417),(188,8782565635006665274859172003045405),(190,130869909614858717284810783),(194,53175245745567444087558085030015524878),(195,15054128499942016950360),(196,138552827338838),(198,4169256925423617753102),(199,11142342363015744405542),(200,86749762600709384632279065),(203,157233317142550),(205,1441254696840339512),(206,47521665562563928693280022850672148486),(207,2028481148843523598816441039806479),(213,106115422724250),(214,1581110),(217,118761685434482),(218,130875075058983176161673230),(220,3800466176179932749849),(221,4169428084752198066190),(225,1288077325338140697),(226,9150666051479267565703),(227,9298275991627162722397),(230,118211526918258),(231,11289920815357093109778),(232,9150449853955188408377),(233,1116971880478400527),(234,100617327632498),(235,102816350888050),(236,11437526309087280939033),(237,100067571810419),(238,96723363592960381536296990),(240,5131994359914411246737367526473750),(241,38385981766661308928817048542635089945),(242,999920077984972914),(243,2398346976348290105366),(244,25577627984503713000143540547558546620623458746374),(246,1017931725500735602),(247,16912957536),(251,1499286),(252,136901480046743),(253,12618117929805699014681),(254,4169401058205087760431),(258,1000369195234265582234898202696),(270,1342132616232787978),(273,69520318997255801788555286),(274,4827785482278861670450123669446678),(275,12618009843414642122777),(278,2039994),(293,6899883986427813683231),(299,1085473625417654417),(300,34155733486824979280683033),(301,102258474082319),(304,508942495980576799),(305,138548666589208),(307,999917328266371207),(309,34154552733074675485499430),(310,1445724206372880413),(311,118761685311602),(312,16912957541),(313,12322934004627232448526),(315,1080969473349263407),(316,128107534303346),(320,139104932765884),(322,15237537589268316872726),(323,131947905556510),(324,36573843362474465589395478),(325,67103500019922945465114638),(329,8781668105313957822602),(331,139104395673774),(332,14228750536),(333,8486502173637977514081),(334,119311441690777),(336,139104395796656),(338,16980353224),(340,53332153016342),(346,8781690634857973473415),(348,8781690634858845749382),(349,8486502191235264069766),(350,69521130654015936266649614),(351,139104932790386),(353,6899870498174692049030),(354,31133455808758555693408287),(357,9150670558927857172656),(358,1139531666433908850),(363,181424519471114),(370,124258371461295),(371,139104394649649),(373,1523827),(374,136903762043084),(378,86749762600709384699387960),(393,8855473083357954695207),(394,171),(396,75263823593769874975285383),(398,15973761226),(399,1139547609486778482),(402,19647221500737045271928846),(403,842269348726972551),(406,14295916658),(407,14430134386),(409,1017931725836279922),(410,14161174642),(416,2066283060076048801814),(418,4464634536726975143992),(419,12322888965331752198158),(420,2066283060076048801817),(421,3800281511003024515097),(422,14832697501),(423,136903761952921),(424,12618608874393092939858),(427,1139543212044009646),(432,11807055750379109621815),(442,9335151512113236123824),(443,36574175471421786637598734),(445,106115422896285),(448,179),(449,9335052412577918435442),(453,999918428382363802),(455,1080969470195408960),(456,1139532765609935048),(457,950343094393421938),(462,1139532765609918618),(464,126449676247070),(470,238047421784086),(473,13208332681419566800943),(476,594272881453273220781851115656),(478,623996741539576004203577925746),(481,101167352045703),(484,4464630027627306311705),(486,12349530262),(488,138555109621880),(493,8191300177980471631886),(494,15504007282),(495,15436898419),(496,1139547610761724018),(500,8781474434036232544391),(501,118207835979890),(504,9150670557827942711496),(511,4169401060402902851606),(512,4827785482278861670450123736801302),(515,31131869222130632009891854),(518,7932789085461021802592),(519,3210102802481504575502),(520,16174915754),(522,4169401058203879596054),(523,138550948593688),(525,132505379938449),(526,1504264404458881038),(530,1139547610090487922),(532,12618036865013211652127),(534,157232243326993),(537,36574175471417937675730958),(541,1035927976699158551),(543,1080963972637270070),(544,193521630584920),(545,138553901662310),(546,100953497265085985509793806),(550,12483190880),(559,4169401050506224386062),(560,86744892178375571109584952),(561,167),(567,1433742),(574,93696068076206599713513494),(575,102264782872600),(578,97863179329587),(579,134705409843314),(580,118207097659506),(584,9150580471538992431218),(585,4169428079252425007121),(588,475423984420481293670821388302),(589,1585333595798208599),(590,1139547061072363632),(591,193521630511134),(592,139104933027954),(593,139104664330354),(594,120960709116018),(597,118211057238130),(599,1139540461721452699),(600,117657945956491),(604,3800466176178858934289),(606,1085497268072161425),(609,842273747645841542),(613,224308694499386),(618,508960090112966670),(620,963872582959571002),(622,106394770402078996147478615),(623,1818670),(624,1121514514984001650),(627,2398324453402820730905),(629,1121496924475826326),(632,16175054894),(633,16107307089),(635,14315123789751604543522),(636,2312442300355490579888528234397714),(639,15089887040847405711394),(641,1445717610041311280),(642,3514655),(644,614090803521047506708350033967),(646,3514649),(647,3547417),(651,10588822942266880737311),(655,1116998272918749241),(656,3547423),(658,3800421137435416846353),(660,217711624732730),(663,3186987),(665,206716307021912),(667,3481903),(670,3186995),(675,3247018808625449869326),(676,1135039062660833455),(678,3547447),(679,12618117929806504124441),(680,9150666051479267958950),(686,1072112597870639041122626953241),(688,3547457),(689,1117010367815032890),(691,3252579),(700,6825804267362915459119),(703,3514703),(705,4169256925423617785887),(707,3383639),(708,3449175),(710,3514711),(712,1116998272918429726),(714,80273610948638),(718,96723363809152957745594416),(719,1035908187906162790),(721,1012731670813146649329471389730),(722,1080944184179867760),(725,3383655),(726,102266796138550),(727,3481959),(730,999920077314154653),(732,102816082608270),(738,1116972981198831736),(739,106115288473654),(740,58034047809302028981575737),(741,3579064714901121007638),(742,8006855301971831169081),(743,127003996086386),(744,16980123835),(746,4464634536726975152184),(747,3449191),(753,1441187618846343197),(754,235852828254296),(755,1035943925054292115),(756,3383631),(769,9298239982621621100591),(778,684627416971264024),(785,1245208),(793,3800421137435416846350),(796,9866182799),(798,36574175471427284195876889),(801,74962256289195867029110840),(804,131948911910927),(806,138550948626460),(808,4464621029226963197977),(820,4464404832802530803734),(823,1425454),(825,819735405792378934),(829,864771402066083904),(830,226506979418200),(831,1753174),(833,96),(835,1504242962169978911),(836,783688461931995167),(838,1135043460707270770),(840,333304857412976654),(841,12618090908758831423510),(844,138550948839478),(846,2064508),(850,105557411618831),(851,72544035498902456233623639),(853,1080966171660525626),(854,120960776331378),(858,69518842685763405895426071),(864,100948995705517228201410630),(875,1116976274834137118),(882,69520134538887693346193522),(885,608052477799702617),(893,1116995523670392952),(897,594280736224077410239720448026),(898,1035946121862733938),(899,16980345011),(901,64683139704580399499280409),(908,12618469216075332902937),(915,74962256325246109491847303),(920,12987070844371909402653),(922,4464359791307088150553),(925,12618117938603604238358),(928,8191300209317694275598),(929,1499200),(932,1040449172807925874),(934,2941249),(935,968374535333167168),(936,3383583),(938,127004734013511),(939,124259243802738),(940,1117019159009239136),(943,2941215),(945,16624574865262352122691598),(946,3449209),(947,4868347786614170321137727671885846),(948,3800466176732372844561),(949,2029367048982220685329),(951,3383599),(952,1116976276981882910),(953,4464634536726706651192),(955,1103499570611110003),(956,1017928977057505394),(957,1017935575871864946),(960,139104597450972),(961,139104060350578),(966,1441214007528063023),(972,999920074092601458),(973,1288059732078305294),(977,1139543212849643722),(978,2398346971950243561486),(980,3514721),(981,2892097),(982,6899902032168378056819),(983,3481935),(984,31133049948863736691679246),(985,3449143),(986,846779544618819698),(987,842274297670066290),(989,80273610948704),(990,139104396001450),(992,3383607),(993,842274297670320242),(994,2398346976349900914710),(995,2398324453952576495638),(996,1544765462205054998),(997,1098993770350174322),(999,2810143),(1000,1292581477405999126),(1002,2547999),(1003,8338874179505261527154),(1004,1139528916983570547),(1005,2810191),(1008,1117010367546597430),(1009,2892119),(1011,129755929460851),(1012,999920076105867378),(1013,134155922456690),(1014,124257096065138),(1015,842273747041992818),(1016,846779546565034098),(1019,102816619257970),(1022,824241204979908742),(1026,2398346971951317434382),(1039,2398328957551734079502),(1042,1771099121151404851214),(1044,1035930179346415643),(1048,3481969),(1054,2398346971951317467150),(1056,13872496542762075086873),(1057,13208332681418425950255),(1058,2064443),(1070,1523770),(1077,7084297404314104045593),(1078,13872496542762007986201),(1079,9335174029561080512725),(1080,122059885076619),(1082,18438295717155610424459286),(1089,139103120760986),(1092,1585320401323089945),(1093,999917328870744214),(1095,596759038729620380977033912376),(1098,157786428899416),(1099,122059885224090),(1100,1288077324264357913),(1104,2066283061724846407694),(1105,1441220604597829661),(1106,12953542780),(1110,3579064714900986707990),(1114,157786428866640),(1119,139104194674893),(1124,3579064711049407315990),(1125,1657386792527921249),(1126,3247018808625449877526),(1127,3247018808627060531226),(1129,193522167455817),(1134,4612122915974116999197),(1140,1288077325875011610),(1147,15503966383),(1150,122060556353741),(1156,1974494),(1160,3579060207452397232153),(1161,11437373169657520209951),(1162,941305654340567110),(1166,12322934004627232448586),(1182,103674724075314193145274424),(1198,30),(1199,139103389196475),(1207,122060556165259),(1210,12618099930801560543254),(1211,1071983720075436198),(1212,139104395952316),(1216,8892402614601480544361),(1221,9335137990867450216649),(1224,1974487),(1225,1826902),(1227,1572928),(1229,1585335794821365789),(1230,175934276116540),(1239,1139540462862344349),(1243,102265051635847),(1251,1121530462130856089),(1253,1288077325875011598),(1260,1490998),(1261,1585333595798167632),(1267,102816284008602),(1269,4464548965583463874585),(1275,106115422830749),(1276,103366643802266),(1279,508960090112999438),(1282,114912589840528),(1284,98416425255046),(1290,1040432681274695830),(1292,71939609680754869359984774),(1298,11031603344631304355874),(1304,1035927976296177703),(1308,9664061455),(1309,1504258906229702670),(1313,1035945574924869696),(1326,67103352950441142543122578),(1331,193521630584924),(1339,139104597450940),(1345,16912957470),(1348,136349643120727),(1351,136353804386393),(1353,1818799),(1354,122056126210131),(1357,1135033558256771143),(1360,1884262),(1361,1071986468854382766),(1364,2031736),(1366,819740354534367366),(1370,227),(1374,999920077112828061),(1380,842274297670353043),(1385,118211594469526),(1391,1040432681274720431),(1398,9150620988537844391975),(1400,12322888959833321889823),(1403,6442835983),(1404,1441214007528095791),(1405,216198623187427350),(1406,2398328957001978265617),(1407,1139543210836107409),(1416,1396207697397170198),(1417,16175055023),(1419,1860019085119840278),(1428,4464621029226963206169),(1435,139104395854000),(1438,1441218405574606903),(1443,1292558934397468686),(1445,1734183115005848895502),(1448,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d20ffc0bd0971 0x2852114c21308fa 0x2a541e9402b8056 0x157c2c387a906b6) (w 0x6c0ce422f8aae 0x163406d808b06ba 0x244c2a5850d0a0a 0x5c0ac401b815a)) (q (w 0x5e02180db0116 0xf6a045c3dd0fad 0xdcc2a34159861a 0xdc445a419d855a) (w 0x189c09181fa846b 0x2a412a87a48483 0x916061840c8487 0x2120d5c0ff0355))) (q (q (w 0xa740d94085854e 0x4f409d868c8493 0x30e0618704849b 0xb5a12ec1bf0cdd) (w 0x33a12fc0e50aea 0x1ea4065426583da 0xdcc33f4269860e 0xa0e34183cf0c46)) (q (w 0xecc0fa81c90909 0x65c337428d829e 0x16844fc8521051f 0xe5c4f583d304aa) (w 0x2043de42918762 0x38439e40818106 0x1d442cb84410107 0x19bc07586fa852b)))) (q (q (q (w 0xa5414fc1c31132 0xa0c38d866b0db2 0xa56262869d0992 0xd7423c82fd0ee5) (w 0x64449e81e1023a 0x884262869d0522 0xd1414285968323 0x25e414342859112)) (q (w 0x11e4385877304aa 0x64414283b103c2 0x131434e8283079e 0x25d443641918442) (w 0x19ba0f0c7650b12 0x64432f819b0386 0x8840f0851b0ab6 0xa5417581918506))) (q (q (w 0xab43e841e18e86 0x19ac36c8737053e 0x4c11883cc850b 0x7864c981e10152) (w 0x1ecc2c4869303e1 0xa7c2e8851b00fa 0x19fc33586d90d86 0x2282148c4c9021e)) (q (w 0x86400d8735033e 0x19d436783c90076 0x132422685ad01ce 0x1b8400f86588077) (w 0xa4401d85d10322 0x19fc08784c50d3a 0x7e1e7828303c2 0x1584290850f02c9))))) (q (q (q (q (w 0x32c46485a101ea 0x596183888e8077 0x157a029c05307a5 0x111c1b0888f04d2) (w 0x72400d419189da 0xf3c23187488037 0xc8c3e5419f800e 0x176c2a7886d092a)) (q (w 0x8845a8855d0b1e 0x10540e2866e83c3 0x1fb439e85c5038b 0x13b41ee819f0142) (w 0x6fc01b42698cd6 0x74c337830d0e7a 0xab40ce81b91222 0x19ac05782690e6e))) (q (q (w 0xa0c01bc3cf0e1a 0x9a636c8845003e 0x16c3d2817504f5 0x5dc3f8866f04aa) (w 0x71c09c80d901fe 0x165c06583d30616 0x1cac14f87510aae 0x2bc00986ed0d2e)) (q (w 0x1a741e7870d0cd6 0x7c1418269006e 0x8e40858094806f 0xcec2908899023a) (w 0x12d438585d50bb6 0x42419187eb092a 0x257402dc0af0442 0x25614183cf0e86)))) (q (q (q (w 0x15424a83c70f01 0x223c183841b0ee6 0x15627684470f06 0x1b4c38f868b0075) (w 0x2bc1108b29061a 0xd741e3893c8197 0x884091809d01a6 0x25404ec0cb015e)) (q (w 0xdc4c9822100aa 0x1992065c283003e 0x32c33382870c7a 0x254141822100aa) (w 0x265c00f80371326 0x134c1a240958026 0x88409089eb0197 0x25434e813f01a7))) (q (q (w 0x264c01b80130506 0x265c0f0895c812b 0xdc009801f012a 0xad414c40379326) (w 0x1fb445f84a30f76 0x13b41ee819f0fd6 0x42e1e3863e812b 0xd74466893d01e2)) (q (w 0x4fe32f83cf0e02 0x4fc15680950e29 0x1b340f781090646 0xa0c32f80af03c2) (w 0x8841e78701003e 0x4c01b86e10e36 0x89c11e87c8806f 0x89428d82a711d2)))))) (q (q (q (q (q (w 0x2c427683dd00fe 0x2c5c0f840958432 0x176c2e980af8a9a 0x4fe0de82968213) (w 0x7a20bac3dd0801 0x36c0f983d30032 0x3d4287854d0b2e 0x233c488858f0b0e)) (q (w 0x13b40ba4019844e 0x7243e4822681b7 0xf7406d868d054e 0x2762058c2190162) (w 0x20c34e4175806e 0x19ac01d84c7061a 0xee39586970db2 0x6441e7805b0139))) (q (q (w 0x16e14180d30d3a 0x20e1d082871159 0xfc01d805b12b9 0x43c33f801f0506) (w 0xee0ba8037079e 0x51c2a68b1703e9 0x11040f185a10b2e 0x1a7427680a10e7a)) (q (w 0x1cf202dc66b098e 0x182c183830d15fe 0x1cdc15687691222 0x19ac263869d00b6) (w 0x1c6202dc6ed0db2 0x86404a80db011a 0x1b1c5218018812b 0x27610c86790dc6)))) (q (q (q (w 0x71e046873b0da5 0x4fe53b813f06e9 0x864091868f0031 0x168405785968033) (w 0x125409f80190882 0x71c08488410a66 0xf3c2768095013a 0x664ae84cd0432)) (q (w 0x1cc42c7850f002d 0x166411388cf0a8e 0x36c03f82a70a36 0x14a00bc4c70432) (w 0x1b4039850f0b2e 0x151c488858f0b0e 0x5c03b8227119e 0x2a0c13884c70cea))) (q (q (w 0x16c10c80190d3a 0x43c33f82830076 0x5d401b801f079e 0x1d4433e873c802f) (w 0x133404a829f0142 0x1a5c00d401989da 0x1a74058802911ba 0x19ba00dc2330032)) (q (w 0x118403389cb0156 0x1a7404681910482 0xfc00d828501a6 0x43c33f801f0506) (w 0x5c1198037079e 0xa0c00c401b82ea 0xf3c087867f003e 0x660ba8017006e))))) (q (q (q (q (w 0x7d411381470ea9 0x72428d87b30b12 0x640588029053e 0x43c33f801f0506) (w 0x5d400b8037079e 0x23452182268033 0xee11984cd0ba2 0x146c0a387b303b1)) (q (w 0x5dc0de80670332 0x1cc4322403f89da 0x1d440e4859706f6 0x1d40e181b9057a) (w 0x110409140538cfe 0x18c3a885470b2e 0x19bc2378067007e 0x1a7410c899700a6))) (q (q (w 0xa141e7867f0076 0x7c141801b0032 0xdc1e7810f0cfe 0x25740ba80170466) (w 0x66033828e802f 0x7640fd83f50e29 0x1ecc2c4807f096e 0x197a00dc2190eca)) (q (w 0x1c6c00d851b0032 0xa0c08780170d6e 0xf3c01b867f003e 0x2b7c0158a08802f) (w 0x111c0d081848037 0x189c29b8557009e 0x105403a851d0ea2 0x12c400d866f032e)))) (q (q (q (w 0x184414183cf079a 0x189a00dc47f0c42 0x189407e801f81c2 0xf3c30f862b0506) (w 0x2ad42a8402b802e 0xa9201bc13302ae 0xbd42f58447097a 0x7f40cb8afd0c4e)) (q (w 0x6c10380370cde 0x184431582830056 0xd6a00dc0170c42 0x1d943d985890452) (w 0x98a015c0190a36 0xa0c01586170036 0x184431583cf0c3e 0x97459b401b802e))) (q (q (w 0xc342908627032e 0x22b42c785eb060e 0xae156873b0ed2 0x1fb431381c50c29) (w 0x18941ee80a1033e 0x187c14184ed0056 0x5c310862b079e 0x26c0648ac88077)) (q (w 0xe4c30a87790f96 0x5c3db80590402 0x1cea01fc7f716a2 0x48431283d30fc6) (w 0x2d4401f82070052 0xa0c01d869d082e 0x18441e7861f0c56 0xa600d80170c42))))))) (q (q (q (q (q (q (w 0x2842cc84410c4d 0xee015862500fe 0x1a7409088950031 0xa430b807d0076) (w 0x18ac14184ed0036 0x188430883cf0c3e 0xf3200dc0170c36 0xa61e7810f0152)) (q (w 0xdc33781fd003d 0x43c30d86210506 0x6c0148207079e 0x2043134029802e) (w 0xa431283df01fa 0x18ac30f828308fe 0xa61e780170c42 0xde0cf815b0b91))) (q (q (w 0x18940b5830d003d 0x9c10081d5006e 0x187c3098283040e 0x2a400b86210c56) (w 0xa41e7801b021e 0x1fb43938614803f 0x13b41ee80a1033e 0x8c401f4027802e)) (q (w 0x1884315828300aa 0x6c08780170c36 0xde00f8029079e 0xc342cb80910ee5) (w 0x189401b86270882 0xa0c014801f004e 0x188430f862b0c26 0xf3c00d810f002e)))) (q (q (q (w 0x9e00b8262803f 0x9c103803f082d 0xa600b83cf021e 0x183c20b80ff0069) (w 0x1a74013802911ba 0x188400d810f003e 0x5c30d83cf0506 0x2c5c58885508037)) (q (w 0x11042d085970a9a 0x11fc1ee80a10c4e 0x1844087802b0c4a 0x187c315828309da) (w 0x186431080130c2e 0x5c1e7801b0ba2 0x1cc40d5860e803f 0x105c00c87510b2e))) (q (q (w 0x18b400986170c56 0x187c310810f0c22 0x7c00d8013079e 0x13b40084017802e) (w 0x44c18e4011879e 0x13b455a8381062a 0x229200bc017045a 0x147c0cd401b898a)) (q (w 0x7e03387510aae 0x7dc1f4807b0b71 0x13b442e817700ae 0x7fc2fc4027808e) (w 0x1eb2014c6d30d5e 0xb941d1846f0c72 0xf7c014802b82ee 0xc1ef8993004e))))) (q (q (q (q (w 0xa600884c9002e 0x1b34013c0270055 0xf7c26480170006 0x2452014c0110052) (w 0x2643d18b3705aa 0x1b4c36c84d9055a 0xf7c1e7899309da 0x9402b802c8057)) (q (w 0x960df84ed02ee 0x94264802b0d99 0xc00883df037e 0xb0a015c029002e) (w 0x15c0fb83a3064e 0xc03c804705ca 0x1b52016c3df002e 0x1b4c36c84d901fa))) (q (q (w 0x18c4ff8020806f 0xe8c37d846f06e2 0xc01b82e505aa 0xac33f83df002e) (w 0x1ada01bc3cf0022 0xdc37086cd003e 0xc1e7802d0cfe 0xac0148011002e)) (q (w 0x14200fc22d0992 0xc00f82e50746 0x39c00883df002e 0x941198026803f) (w 0xf7c00b8003003e 0x1c1c4f340258022 0xb942a483a3072a 0x5c0018025003e)))) (q (q (q (w 0x652001c01107be 0xbaa008c131025e 0x59a001c0030036 0x2ad41c080f9073e) (w 0xd42001c00309da 0x112c1f040178b0e 0xd200dc38d069e 0x8d4216401f8202)) (q (w 0x145c4e54025861e 0x51408385a8804f 0xae0018a928053 0x2c4a016c0031211) (w 0xedc1ea40378006 0x57c0c3403b8612 0xec10d84ff007f 0x13e015866e808f))) (q (q (w 0x115c028c00309dd 0x134409c820480a7 0x16842ed88d30936 0xcb42e7808a80ab) (w 0x15e00183dd0ef6 0x16e36c849b0d99 0x18e1f283e71195 0x19e03a81af02b9)) (q (w 0x1d5a036c00311ed 0xfaa03bc13b027a 0xfac33f407981d6 0x4bc0c7868e80f7) (w 0x206015835680ff 0x3ac07881430755 0x30431f408b8006 0x33414d40918006)))))) (q (q (q (q (q (w 0x1cc22f40958006 0x262c29486d501ca 0x1b3431b80ef01da 0x3041ce80a905aa) (w 0x3ac19783eb0956 0x1ce00186db0cea 0x19d431b81370995 0x26e001829b002a)) (q (w 0xb5405387db0d0d 0xf1c06083ab0646 0xab407583710136 0x19bc36980730cfe) (w 0x1b3400186db006e 0x26e02982eb0db2 0xc3426a81151159 0x1b54366809d86e2))) (q (q (w 0x19fc36982ad0136 0x14c17586d900e6 0xdc411783608137 0x1b643668003017a) (w 0x18da050c6af0cfe 0x176c19181790182 0x2f41b880d50512 0x1b5420586cd0006)) (q (w 0x26c35781d10142 0x1b6c36980730cfe 0x3ac17580530db2 0x13942438aa280e7) (w 0x127422883c70182 0x26e001845d0c96 0x8ba050c09507d5 0x3ac13e883d022a)))) (q (q (q (w 0xa841c140ab8006 0x684057c0031106 0x1bac050867f0156 0x8fc11c80eb0536) (w 0x2ae00180370cde 0x2c63c0848706ad 0x26c05580910216 0x1a7407880eb006e)) (q (w 0x15844ce82028123 0x24745448581018a 0x17140aa871b021a 0x1e64191866f0cfe) (w 0xf1c060826103ca 0x192c39e82d505b6 0x3c407587370116 0x272045c0030472))) (q (q (w 0x26e4148647055a 0x27fc18681150b95 0xff410f8152813b 0x1ebc2d7827b15e2) (w 0x163c2c581450ac2 0x3dc05385a90a5a 0x1a3c39981230252 0xb5407980f5013a)) (q (w 0xf1c06083ab0646 0x1bac00a867f0136 0x3c4075829b0142 0x1c5a00ac00303d6) (w 0x54015866f04c2 0x137a00ac2390116 0x54045c73f04c2 0x1cc17580530122))))) (q (q (q (q (w 0x2f403d40158006 0x2463e2807b8152 0x1e9204dc0e30c6a 0x58c0d081bf01d2) (w 0x79433f80af0162 0x27600183c70182 0x1d1434c82130121 0x1c6c3d7891c8123)) (q (w 0x2f4156835f0b16 0xb5439b873d0d86 0x2cf421f89da8157 0x163c2c385610b2e) (w 0x1ada057c37106a2 0x2ac05781630cd2 0xeac0f283230cfe 0x2441e380c1013a))) (q (q (w 0x8f411c80150136 0x14c075807301e2 0x79a00ac00305d6 0x262c1f8407390ea) (w 0x562048c003088e 0x2c41d3409b8006 0x2cdc08282a5140a 0x111c3c184510542)) (q (w 0x8dc13e409d8006 0x68404e40ab864a 0x46c3a885570156 0x1d417580370cde) (w 0x5442e80370cde 0x8401586888157 0x1292055c0ab10ba 0xda41a682a702c2)))) (q (q (q (w 0x28404a89b71116 0x1c74001832f0536 0x126c08880a68143 0x1c74001829b0dd6) (w 0x19fc156869105aa 0x1d442c485970142 0x28639c811b0a36 0xc050815109e1)) (q (w 0x2ac36d87450116 0xc00a82eb00a6 0xcbc0e680908117 0x24415282cc8143) (w 0x29e001832f1116 0x29c057c1630cfd 0xec435640a78152 0x2c62208a6706d6))) (q (q (w 0xdc439d84410e65 0x16842b085e28183 0xec41e283d30c9a 0xa7438e82d9094a) (w 0x19fc31681b306d6 0x1cc05480bd015a 0x1b6c3a286c50426 0xbac00a808b0156)) (q (w 0x1ce26680b2802b 0xc1416f804b04bd 0x1cc00a404b9476 0x12e05d804a802b) (w 0x9fa00ac015132d 0x472039c20f036e 0x17a42d08521088a 0x45a045c0030b2e)))))))) (q (q (q (q (q (q (q (w 0x1ebc2ba83030556 0x47422f851d05ae 0x128418f80868157 0x23f2043c003065e) (w 0x17433f40b38006 0x2ee17580a9017a 0x3260ca823b03e9 0xae414c80070525)) (q (w 0x28c064814712ee 0x4c22b83dd00ae 0xf7405140078cde 0x260409540578026) (w 0x1aac19d805508a6 0x110417185f9060e 0x16c01289db06b6 0x234c02b867f0ac6))) (q (q (w 0x1c36786d90d9a 0x1ecc2c485370b2e 0x14743a885210eca 0x19bc0cb80750a36) (w 0x2ec17583f300da 0x1e00989d9045a 0x1d8c08f823b168d 0x1561e389ae804b)) (q (w 0x8b4221873b07a1 0xa609a802880af 0x2c202dc0eb00f5 0x1d44399806d8b2e) (w 0x2ee03a811d080e 0x1cdc2c485970181 0x272c203851b0ea2 0x8b405d867f00ea)))) (q (q (q (w 0x132411f805b047a 0x1c5457b84068177 0x8f411f805b0176 0x154316405b8992) (w 0x12940598427053a 0xaea05dc32f069a 0x2ee44580bb136e 0x1ec051832f0366)) (q (w 0x2a405680070026 0x132400180bd0cfe 0x2c4189407b898e 0x33603a80248193) (w 0x1d442cb84c90192 0x30457640c98232 0x165c28d8589019a 0x32433f81190ea2))) (q (q (w 0xa2060c22d0cde 0xfe4038806b0396 0x28c43ac802503ea 0x30426487150e2e) (w 0x46428d87b30bae 0x19bc009805b00f6 0x16e11680070056 0x19fc3f081630829)) (q (w 0x16c35b86bf0082 0xac33784c9045a 0xc589805b8026 0x28e40e0847080d7) (w 0x28c2558279084e 0x2ba03dc4510026 0x306054801300f2 0x109c41480550885))))) (q (q (q (q (w 0x28c03d84ab080e 0x19bc00380130082 0x544203407b81d6 0x18d2064c4430d32) (w 0xf640d08829058a 0x111c1ab809d00aa 0x4c03d867f0192 0x8fc060866f000e)) (q (w 0x1ee26480f1047a 0x28c19780ad0175 0x4c1f581b30082 0x131c00180a9000e) (w 0x28e00980af0992 0x110c0a8814f0049 0x2840e0809c815f 0x1c0098041015e))) (q (q (w 0x16c337822d0992 0x19fc14b8056813b 0x146c2c48007013a 0x1ac03d80a30232) (w 0x29c012405780b6 0xdc3378a3115ee 0x111c02a863f01e2 0x1c00986b703de)) (q (w 0x15c02d822d0992 0x7cc0ef8092804b 0x10c0a7807103ea 0x96c04284328087) (w 0x2f433f82eb0d56 0x8b436c86cd0152 0xac337814f0daa 0x9436980130d5e)))) (q (q (q (w 0x47202ac003000e 0x14842a681190086 0xb8402680aa8087 0x10545a5845f067e) (w 0x154355825b07fe 0x53c36a86cd0d9e 0x4c357802b0cde 0xae00380250da6)) (q (w 0x111c1ab81bd0595 0x114411683df0132 0x5c42088248809b 0x46c28e8537032a) (w 0x2c4c337814f04b6 0x19fc30c804d00f2 0x1b4c05480bd015a 0xac00986af000e))) (q (q (w 0x262026c003004a 0xaa02ac3df0102 0x40e74037806e 0x14bc29e81f502e6) (w 0x85c28d84f70f66 0x65c5a5817f041a 0x53c12d8afb0682 0x13402a80370cde)) (q (w 0x1c36986750d9e 0x8b436c80130d5e 0x1b02000c02b004a 0xc3453382ad00c6) (w 0x2572003c36f06da 0x53c0c940018002 0x17b432280690362 0x82c27f40258c8e)))))) (q (q (q (q (q (w 0xde00188968057 0xe2a026c00312dd 0xc1c840558006 0x16e0018a5c80af) (w 0x21c2031c0030575 0xc3f440698006 0x1c6001829a80d7 0xba03cc00301ad)) (q (w 0xc133402f8006 0x2060018abc80f7 0x12200ec0030039 0xc14540498006) (w 0x24e0018318810b 0xef204cc0030e81 0xc1ed409d8006 0x29e00185b48147))) (q (q (w 0x179a001c00303c9 0x62c50c40ab8316 0x2ee0c5816c815f 0x1b92024c18b0091) (w 0x62c35340c18316 0x12dc2f285d88193 0x544ae40cd8816 0x5944ed40018002)) (q (w 0x106c048401586e2 0x111c3c180a1065e 0xa9c0548ad28123 0x1f042d581f31086) (w 0x8b400040a1829e 0x34e1b6816e8003 0x561b087ab0029 0x35e2af87a90161)))) (q (q (q (w 0x1eea01dc03b007d 0x8cc000403f80e2 0x3862e8800081b7 0x2071c9f70001) (w 0x40c00040e582f6 0x3a6080800081cf 0x2076c0ff0001 0x94400040ef849e)) (q (w 0x3ce129800081e3 0x207acb510001 0x91c00040f783ae 0x136026800081f3) (w 0x132a07fc0db0a51 0x257c000410181b6 0x4163da80008207 0x2034c0690001))) (q (q (w 0x36c02241078f86 0x1ae0358000808b 0x205dc0bb0001 0x1fbc00040818102) (w 0x42e3f880008213 0x13e201ac0350001 0x504000410d81b6 0x23606d808c8223)) (q (w 0x2089c24b0001 0xccc00040338066 0x3060608000822b 0x208bc7f70001) (w 0x36c10e41198f6e 0x47e3ec8000823b 0x2053c0a70001 0x36400041298986))))) (q (q (q (q (w 0x7e00f800081b3 0x10a000c0590001 0x1cc431a404381b6 0x165a02cc6c30d8a) (w 0x5e4ed8371002e 0x5c39b81d30c65 0x274126401789e6 0x33204ec32f03da)) (q (w 0x1994335859106e2 0x10a439b40cd8cce 0xd443f083710cd6 0xfc2e240db8cfe) (w 0x1e0038440807f 0x4ae07480e70b3d 0x1aa079c38101e5 0x1672035c3350922))) (q (q (w 0x1d44418855708d6 0xc54079412f8a3a 0x290c24c865881e7 0x11209ac67f0d4a) (w 0x210a022c181144a 0x9ac2ab84810b56 0x47209bc14f0f1a 0x1d8a08ec183144a)) (q (w 0x2f403a840f0906 0x4ee3628a9b029e 0x19b209ec28d06bd 0x340c487390276) (w 0x3cc075804f098a 0x1e8c07c84ae8277 0x3e622887bd088e 0x76c089413f87be)))) (q (q (q (w 0x3a402787330dce 0x3cc09d80f901c2 0x12041d9414187be 0x13c0a0814f0ec6) (w 0x23a428d85d7017a 0x13c03a80f301d6 0x1ec01783b88287 0x139c313829d0072)) (q (w 0x9dc0d086e90b4a 0x2c33d402f809e 0x64c030802f035e 0x147429b8141029e) (w 0x50c33f80090236 0x39c07080f90206 0xf7c02780ed01d2 0xbe09d80f301d6))) (q (q (w 0x2be2030c0e10275 0x6bc039818f008a 0x1ce139865e808b 0xa64039807b0cfd) (w 0x15fc14086110206 0x14e42c8821104aa 0x53c0c9818d100a 0x1ce0278659035e)) (q (w 0x63c022811d0a05 0x16fc0034045835e 0x1dbc003c57f0f52 0x197c14380450a72) (w 0xe8409b820f0412 0x1cc004806f0cfe 0x39c07c85950cce 0x53c030865901d2))))))) (q (q (q (q (q (q (w 0xbc32786610cca 0x4ec07983df009e 0x1afc0ed8110805f 0x3843588005009e) (w 0xbc32a813f01d2 0xbe079804f0276 0x116098807f0cf1 0x127a017c053005d)) (q (w 0xb9c13d406186d6 0x3943f34073903e 0xb840af407f85b6 0x3ce12c841508be) (w 0xb541d880810c69 0x160420e8a670776 0xec402640818b42 0x22c0498a670cf6))) (q (q (w 0x47c05182ed0652 0x1ba435286e1071e 0x13c02980490026 0x3c3fe408b805e) (w 0xbb40fc886f0126 0x24010811f0222 0x14c045804f0092 0x21aa045c00d005e)) (q (w 0x190c30d82070786 0x26c194829900f6 0x1bb43708071012a 0x138c07740718026) (w 0x39402680e700fe 0x1c41c08110809b 0x22c0278009023e 0x340108053005e)))) (q (q (q (w 0x186c1b589c68013 0x67426a80ab0eee 0x1b8436f8a430136 0x4c37386e90d4a) (w 0x4a4089804e801b 0x34010802f0016 0xbc004804f009a 0x1604139400d80a6)) (q (w 0x1c74387807502fa 0x1cbc39f86ef0c06 0x131400687390d36 0x14c0178013009e) (w 0xdc407e400d8012 0x1ba437686e10dbe 0xe04089404d8dce 0x84009804d009e))) (q (q (w 0x340048053005e 0xab4025400992ba 0x260168008801b 0x68c0d480470b45) (w 0x155c2cb802f8076 0x65c3e7873a808f 0x36047800c8097 0x76009801d0dc1)) (q (w 0x3c2026c31501c5 0xdcc45640718862 0x1fe156813c80f7 0x22e0048ab50849) (w 0x21c00580d10175 0x240278053003e 0x1ac03840878116 0x1a40678a09022a))))) (q (q (q (q (w 0x2419784ab07d6 0xf74132805c80e3 0x1c6043807080bb 0x9bc080802300c1) (w 0x11402781af0012 0x155c2af876f0f52 0x1c401886430f1a 0x21c03e84cd009e)) (q (w 0x18a030c0090042 0x2402e8aad065e 0x8c332406180c2 0x4042b381450142) (w 0x13c197804101fe 0x155c3b780450012 0xc432181af0f1a 0x1334004802100c2))) (q (q (w 0x8e027808700fa 0xa9c1ae83ad0b1d 0x115c1ee895d015e 0x11633f8009009e) (w 0x192435f8313004d 0x190c28481fd0cce 0x2c022406180fa 0x19fc0878a8f00c2)) (q (w 0x8e043804f0046 0x172022c0090121 0xc600480450062 0x1b8430d81b90dcd) (w 0x155c03940458cb2 0x1760cb80750ea2 0xe84335808d044d 0x1334308865f0caa)))) (q (q (q (w 0x43c099804500ba 0x13c01180310cfe 0x8e043807d0012 0x1964358834b0dcd) (w 0x6bc0a640318c36 0x190c1038118808b 0x1dc40fe401d803a 0x3ac084405d8cbe)) (q (w 0x1d42c1812702e2 0x13c0d7800900ba 0x403a824280bb 0x17410386d70182) (w 0x84004804f035e 0xd200ec009003a 0x1d4004811b01d6 0x14c00e4035809e))) (q (q (w 0x760438023005a 0x1ad451880810d89 0x1e342b08075031a 0x2c432f4023808a) (w 0x1e342af87a90046 0x13c029801d0062 0xa011c0090042 0x9641d8809f01da)) (q (w 0x196437086b10c36 0xe0048021009e 0x2bec3a8806d1461 0x116004804f032e) (w 0xcbc0d9809b0b99 0x6bc00480450152 0x176010804f00ea 0x18630882110ca9)))))) (q (q (q (q (q (w 0x74011800300ba 0x13fc01d400380a6 0x88c5a5859702fe 0x82c056814f0ea2) (w 0x1b9c018879b042a 0x1ac430d86ef0d4a 0x196433c86e30dc2 0x1c7c01787388047)) (q (w 0xd04518814f0c4a 0x165c2ab8075103e 0x1b12018c1970ea2 0x1ae435b8617005e) (w 0x155c2cb80110062 0x65c28e87510a6e 0x11a017c075103e 0xc63e381f30f82))) (q (q (w 0x13a001c02d0005 0x53c018402f805e 0x197c32a86650cda 0xbc32786610c22) (w 0x1fc312402f809e 0x16243d9804f0422 0x6e435e40318bae 0xc401dc6b70c2e)) (q (w 0x18402781970a36 0xc33f810f005e 0x14c00e804f0046 0x19ec0198ad28007) (w 0x12408b832f0e9e 0x13c004819d0dbe 0x1b8430d86a50dce 0xc029804f0cb2)))) (q (q (q (w 0x183c32080468047 0x95408580ed0c7e 0x155c451827b04fe 0x147429b80110ea2) (w 0x13c0048075006a 0x6540b880d88023 0x41c000814704ea 0x42017c04f0012)) (q (w 0x147429b802f040e 0x13c34e8075006a 0x13c06b878c8023 0xb4333402f8012) (w 0xbe32f802f0063 0x13c1b981fd0061 0xc4017865c8063 0x4b2017c65f0c22))) (q (q (w 0x9d40d780d902e2 0xb40a382550cce 0xbc10381070002 0x13c00480230022) (w 0xa2000c01d0006 0x54335400380de 0x4622386550cbe 0x1c5400ac0750135)) (q (w 0x200ec04f0cca 0x10ac08a402381c2 0x9bc02d8aad0956 0xcbc00080130366) (w 0x2c3dd402f8012 0x2b402185a107a6 0x1882018c04f0012 0x25740188015802a))))) (q (q (q (q (w 0x15405980e90762 0xbc1b5838505da 0x14c1978069003a 0x1440168021009e) (w 0x69c015402f8012 0xd24079803d0296 0x13c1868075008a 0xbc020402b815a)) (q (w 0xbe00480010026 0xfe41f2802b0eb1 0x2405680430b66 0xf6400a804f029e) (w 0xcbc034801d013a 0x13c02980230026 0x24000802d0042 0x194432f4015805e))) (q (q (w 0x5430886650cd6 0xbc016802100a6 0x400980090082 0xdcc3b38226802b) (w 0x8e0e1851b0b12 0x175c011807f0e29 0x70c28d87b30b12 0x212011c67f009e)) (q (w 0x188403a83ff0762 0x13c01186270c4a 0xa1c03d40238cfe 0xae30883a10cbe) (w 0xb401580230075 0x54087867f009e 0x602980010026 0xafa00ac07f009d)))) (q (q (q (w 0x4004801b0012 0xec41ff85948037 0x1a4011c0a9048a 0x6cc02f80210d5a) (w 0x13c2708389065e 0x210a015c0090002 0xe8433381dd0e9a 0x2092017c0bd0876)) (q (w 0x28c457b8717035e 0xffa018c65f0dc2 0x1d7c4214033813e 0x192409187331396) (w 0xc3409740358cce 0x13042048197035e 0xcc0d7814d040e 0x774143826c8067))) (q (q (w 0xce019866d0c5e 0x20940a2820901b9 0x1c8c01a803b804e 0x1ba4324868f0626) (w 0x2401880330cce 0x1bc3d84033809e 0x199c1438029035e 0x2fc01786590cbe)) (q (w 0x13c05e843b016e 0x105438140298012 0xb6403c80eb0106 0xc4019836b069e) (w 0x19fc000804f0052 0xa6029801b0056 0x1b1435f83bb02d1 0x1ae435886350d6e))))))))) (q (q (q (q (q (q (w 0x13c01486550ce2 0xc8c04d40298036 0xbe02786a5026a 0x102400c830d01f5) (w 0x6bc0a682070982 0x14c33f804f005e 0x16c42d580068033 0x130409c8578800f)) (q (w 0x2e40a284090b4e 0x199415480070766 0x6433086590cda 0x19fc02780090062) (w 0x66029801b0056 0x1c3d880030765 0x196432f8287035e 0x2f421d80b7017e))) (q (q (w 0x14c02780090032 0xea001c02b0cfe 0xc4c3918035017a 0x199c37486490d1e) (w 0x29a00cc04f0012 0xc00c4033878a 0xd3c029802b0cfe 0xe00080290066)) (q (w 0x1afc00280670101 0x1ae435886b70d8a 0x13c00186550ce2 0x31403240038036) (w 0x13ac1158117003e 0x6e004800101ea 0xcbc02f806900ed 0xa6004800109c2)))) (q (q (q (w 0xe00d802d0005 0x6cc13780230d59 0xcbc0348001009e 0xf4c57b401b8012) (w 0x14843d481dd0236 0x210c2d985b10ac2 0xf640638ad3054e 0xec4075809d049a)) (q (w 0xcc059803700ae 0xdac14e838705b2 0x30c034801d0036 0x4004832f0042) (w 0x8e029804f0006 0x5341098aed15f5 0x2f4018802f035e 0x197a015c67f009e))) (q (q (w 0x19fc00c802b019a 0x6600180530046 0x6bc21f83770cfd 0x1b0c35f86bd000a) (w 0x6435886b70082 0xc0298009009e 0x1bb402586e6800b 0x53404484b48033)) (q (w 0x84c1b880df01aa 0x1d401e82a90e6e 0x2f40cb851b0eca 0xd04069835c8047) (w 0x8c0a782ad0172 0x36c19180a30612 0x65c28d85890bae 0x19fc05e804f00ea))))) (q (q (q (q (w 0x2f422e804f0032 0xc00289910cfe 0x28c41a0401980a6 0x13c05e80190a3e) (w 0xc00289910cfe 0x32c052401980a6 0x441b8866d0242 0x19642c8865f0cd6)) (q (w 0x264433f84510032 0x46a002c003000a 0x165c29085e9001a 0x144ec400d8b42) (w 0x7c005803e800b 0x14c0018005022e 0x1f5400a40038012 0x10c2d9858f032e))) (q (q (w 0x16004804f017a 0x8340d280970219 0xa008c76b0292 0x3c126401581c2) (w 0x14550400f8012 0xa44ae867f035a 0x2ca002c00300a6 0x122401c829d016a)) (q (w 0x1a4010824d0036 0x2419780c3005a 0xc0928053002a 0x41200cc0050002) (w 0x3c00480f700d6 0x2f4025400f8016 0x19cc3dd85c5003f 0x19fc027800b0256)))) (q (q (q (w 0x39c07480030026 0x14c0028019001e 0x1c1fd400b802a 0x199c1d0814f0816) (w 0x195432f86650cd6 0xc0098053009e 0x19fc002800b000f 0x7c341400b8032)) (q (w 0x171c4ae8aa91542 0x14c027800b04ae 0x6433f80050002 0x266c012400b8006) (w 0x14743a885370b2e 0x19942498666801f 0x28e400789cb0bde 0x6d42d98842801f))) (q (q (w 0xdc56980eb054e 0x53c14e83d9018e 0x7400d809d049a 0xcbc061802100d2) (w 0x5400080090082 0x14027800b1472 0x6001801300a6 0x5c07683230131)) (q (w 0x3242798a39001e 0xc009804f0016 0x1f840dd400f80a6 0x1c00786bf0d7a) (w 0x1451c80150d3a 0x2c000867f0192 0x14c0018013009e 0x17bc1a386648003)))))) (q (q (q (w 0x165c29085e91396 0x13400140078b42 0x1e00384dc801f 0x149457d8011004d) (w 0x1c6c51880bd1396 0x1c4434085ff0e2a 0x5400480070cbe 0x19fc027800b1472)) (q (w 0x4c00280531322 0x1e0018001001e 0x1af402c800d0095 0x195433886b70d86) (w 0x2c51c8015000e 0x14c4c8867f009e 0x40078013000a 0x6))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1390 u95 95) u123 123),(R Z2641 u123 123),Z3910⟩,⟨(R Z378 u16 16),Z1643,(R u61 Z2930 61),(R Z3999 u112 112)⟩,⟨(R u109 Z663 109),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3333,(R Z4115 u112 112)⟩,⟨(R u18 Z1081 18),Z2252,Z3688,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z101 1),Z1413,(R Z2699 u84 84),(R Z3931 u112 112)⟩,⟨(R u65 Z449 65),(R u98 Z1740 98),Z2992,Z4019⟩,⟨Z814,(R (R Z2059 u103 103) u112 112),Z3467,Z4142⟩,⟨Z1182,(R u109 Z2315 109),Z3764,Z1182⟩⟩,⟨⟨(R u1 Z195 1),(R Z1468 u31 31),Z2768,Z3953⟩,⟨Z541,(R u34 Z1812 34),(R (R Z3122 u123 123) u128 128),Z4047⟩,⟨(R u18 Z896 18),(R u34 Z2134 34),Z3560,Z4165⟩,⟨Z1228,(R u109 Z2362 109),Z3828,Z1228⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1514,Z2878,(R Z3973 u79 79)⟩,⟨Z598,(R u34 Z1910 34),Z3222,(R Z4070 u112 112)⟩,⟨(R Z966 u84 84),(R Z2217 u123 123),Z3619,(R Z966 u84 84)⟩,⟨(R u18 Z1297 18),Z2541,Z3869,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1395,Z2647,Z3915⟩,⟨Z406,(R (R Z1656 u95 95) u128 128),Z2948,Z4004⟩,⟨Z677,(R u39 Z2013 39),Z3341,Z4120⟩,⟨(R u18 Z1093 18),Z2259,Z3719,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1427,(R u117 Z2736 117),Z3937⟩,⟨Z512,(R u39 Z1751 39),(R Z3016 u90 90),Z4027⟩,⟨(R (R Z826 u79 79) u112 112),(R u109 Z2091 109),Z3495,Z4148⟩,⟨Z1187,(R (R u109 Z2325 109) u125 125),Z3774,Z1187⟩⟩,⟨⟨(R u1 Z211 1),Z1490,(R u117 Z2782 117),Z3958⟩,⟨Z548,(R u98 Z1827 98),(R u63 (R u61 Z3137 61) 63),Z4051⟩,⟨Z922,(R u98 Z2148 98),Z3577,Z922⟩,⟨Z1235,Z2374,Z3832,Z1235⟩⟩,⟨⟨(R u39 Z310 39),Z1529,(R (R Z2883 u55 55) u64 64),(R Z3978 u79 79)⟩,⟨Z616,(R u34 Z1922 34),(R (R Z3226 u125 125) u128 128),Z4075⟩,⟨(R u18 Z982 18),(R Z2222 u123 123),Z3635,(R u18 Z982 18)⟩,⟨(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3881,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,Z2671,(R Z3919 u79 79)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4010⟩,⟨Z713,(R u39 Z2021 39),Z3445,(R Z4133 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2275 u112 112),Z3745,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1446 u84 84) u90 90),(R u117 Z2745 117),Z3941⟩,⟨Z522,Z1780,(R (R Z3092 u59 59) u64 64),Z4035⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2103 109),Z3525,Z4152⟩,⟨Z1192,Z2329,Z3791,Z1192⟩⟩,⟨⟨(R u65 Z226 65),(R Z1498 u125 125),(R u127 (R u117 Z2834 117) 127),(R Z3962 u79 79)⟩,⟨(R Z560 u79 79),(R u98 Z1839 98),(R u61 Z3183 61),Z4058⟩,⟨Z936,(R u98 Z2158 98),Z3591,Z936⟩,⟨Z1273,(R (R Z2456 u47 47) u64 64),Z3854,Z1273⟩⟩,⟨⟨Z317,(R (R Z1547 u86 86) u90 90),(R Z2907 u128 128),Z3983⟩,⟨Z621,(R u98 Z1937 98),Z3317,Z4081⟩,⟨Z1023,Z2229,Z3644,Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3898,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1404,Z2681,Z3924⟩,⟨(R u65 Z440 65),(R u98 Z1735 98),Z2968,Z4014⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2031,Z3462,(R Z4138 u112 112)⟩,⟨(R Z1177 u95 95),(R u109 Z2307 109),Z3760,(R Z1177 u95 95)⟩⟩,⟨⟨Z172,(R u61 Z1457 61),(R (R u117 Z2751 117) u125 125),Z3946⟩,⟨Z529,(R (R Z1794 u97 97) u103 103),Z3111,Z4042⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3542,Z4157⟩,⟨Z1202,Z2344,Z3813,Z1202⟩⟩,⟨⟨(R u65 Z237 65),Z1503,(R u127 (R u117 Z2847 117) 127),(R Z3966 u79 79)⟩,⟨(R Z588 u16 16),(R u117 (R u109 Z1886 109) 117),(R u61 Z3187 61),Z4063⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z3615,Z962⟩,⟨(R Z1282 u90 90),Z2488,Z3863,(R Z1282 u90 90)⟩⟩,⟨⟨Z332,Z1617,(R u61 Z2918 61),Z3987⟩,⟨(R u109 Z651 109),(R u98 Z1949 98),Z3324,Z4095⟩,⟨(R u117 Z1065 117),Z2236,Z3680,(R u117 Z1065 117)⟩,⟨Z1370,(R (R Z2616 u55 55) u59 59),Z3902,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1392 u95 95) u123 123),(R Z2642 u123 123),Z3911⟩,⟨Z400,Z1646,(R u61 Z2931 61),(R Z4000 u112 112)⟩,⟨(R u109 Z664 109),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3335,Z4116⟩,⟨(R u18 Z1083 18),Z2253,Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1415,(R u117 Z2729 117),Z3933⟩,⟨(R u65 Z450 65),(R u98 Z1742 98),Z2997,Z4020⟩,⟨Z815,Z2064,Z3488,Z4145⟩,⟨Z1184,(R u109 Z2317 109),Z3765,Z1184⟩⟩,⟨⟨(R u1 Z205 1),Z1478,(R Z2776 u53 53),Z3954⟩,⟨Z542,(R u34 Z1813 34),(R Z3123 u128 128),Z4048⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2135 34),Z3561,Z4166⟩,⟨(R (R Z1229 u84 84) u86 86),(R u109 Z2363 109),Z3829,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z300,Z1515,(R (R Z2880 u55 55) u64 64),(R Z3974 u79 79)⟩,⟨Z603,(R u34 Z1916 34),Z3223,Z4071⟩,⟨(R Z967 u84 84),Z2218,Z3620,(R Z967 u84 84)⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3872,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1397,Z2652,Z3916⟩,⟨(R u1 Z411 1),(R (R Z1657 u95 95) u128 128),Z2958,Z4005⟩,⟨Z681,(R u39 Z2016 39),Z3395,Z4121⟩,⟨Z1129,Z2265,Z3721,Z1129⟩⟩,⟨⟨(R u65 Z125 65),Z1430,(R u117 Z2738 117),Z3938⟩,⟨Z513,(R u39 Z1752 39),(R Z3017 u90 90),Z4030⟩,⟨(R (R Z827 u79 79) u112 112),Z2093,Z3496,Z4149⟩,⟨Z1189,(R (R u109 Z2326 109) u125 125),Z3784,Z1189⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R u117 Z2787 117),Z3959⟩,⟨Z554,(R u98 Z1828 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4054⟩,⟨Z924,(R u98 Z2151 98),Z3578,Z924⟩,⟨Z1247,Z2375,Z3847,Z1247⟩⟩,⟨⟨Z314,Z1530,(R (R Z2884 u55 55) u64 64),(R Z3979 u79 79)⟩,⟨Z618,(R u34 Z1923 34),(R (R Z3227 u125 125) u128 128),Z4076⟩,⟨(R u18 Z983 18),Z2223,Z3637,(R u18 Z983 18)⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),Z3895,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1401,Z2673,Z3920⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨Z722,Z2025,Z3449,(R Z4134 u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2303 109),Z3747,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,(R (R u117 Z2747 117) u125 125),Z3942⟩,⟨Z524,Z1781,(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u18 (R u1 Z838 1) 18),Z2106,Z3536,Z4154⟩,⟨Z1196,Z2341,Z3792,Z1196⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1499 u95 95) u125 125),(R u127 Z2837 127),(R Z3963 u79 79)⟩,⟨(R Z561 u79 79),(R u98 Z1840 98),(R u61 Z3184 61),Z4059⟩,⟨Z938,(R u98 Z2160 98),Z3602,Z938⟩,⟨Z1274,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3858,Z1274⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1551 u86 86) u90 90),(R Z2909 u128 128),Z3984⟩,⟨Z630,(R u98 Z1942 98),Z3318,(R Z4085 u112 112)⟩,⟨(R Z1048 u53 53),Z2230,Z3661,(R Z1048 u53 53)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2594,Z3899,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1406,Z2690,Z3925⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),Z2978,Z4015⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2053,Z3463,(R Z4139 u112 112)⟩,⟨(R Z1179 u95 95),(R u109 Z2309 109),Z3761,(R Z1179 u95 95)⟩⟩,⟨⟨Z174,(R u61 Z1465 61),(R (R u117 Z2752 117) u125 125),Z3947⟩,⟨Z530,(R (R Z1795 u97 97) u103 103),(R (R Z3118 u123 123) u128 128),Z4043⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2122 34),Z3543,Z4162⟩,⟨Z1216,Z2345,Z3816,Z1216⟩⟩,⟨⟨(R u65 Z238 65),Z1504,(R u127 Z2850 127),(R Z3967 u79 79)⟩,⟨(R Z590 u16 16),(R u117 (R u109 Z1898 109) 117),Z3196,Z4064⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z3616,Z963⟩,⟨(R Z1285 u90 90),(R Z2513 u53 53),Z3864,(R Z1285 u90 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z2919 61),Z3988⟩,⟨Z652,(R u98 Z1950 98),Z3325,Z4097⟩,⟨(R u117 Z1069 117),Z2240,Z3683,(R u117 Z1069 117)⟩,⟨Z1381,(R (R Z2619 u55 55) u59 59),Z3903,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1393 u95 95) u123 123),(R Z2645 u123 123),Z3912⟩,⟨Z401,(R (R Z1654 u95 95) u128 128),Z2932,Z4002⟩,⟨(R Z665 u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3337,Z4117⟩,⟨(R u18 Z1087 18),Z2257,Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z116 65),Z1418,(R u117 Z2730 117),Z3934⟩,⟨(R u65 Z452 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3003,Z4023⟩,⟨Z820,Z2068,Z3489,Z4146⟩,⟨Z1185,(R u109 Z2320 109),Z3769,Z1185⟩⟩,⟨⟨(R u1 Z206 1),Z1479,(R Z2778 u53 53),Z3955⟩,⟨Z546,(R u34 Z1814 34),(R u63 (R u61 Z3125 61) 63),Z4049⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),(R u34 Z2137 34),Z3572,Z4167⟩,⟨(R (R Z1230 u84 84) u86 86),(R u109 Z2364 109),Z3830,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨Z308,Z1516,(R (R Z2881 u55 55) u64 64),(R Z3975 u79 79)⟩,⟨Z610,(R u34 Z1917 34),(R (R Z3224 u125 125) u128 128),Z4072⟩,⟨(R u18 Z972 18),(R Z2219 u123 123),Z3632,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3874,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1398,Z2654,Z3917⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨(R Z695 u16 16),(R u39 Z2019 39),Z3437,Z4122⟩,⟨(R Z1150 u31 31),Z2269,Z3722,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z126 65),Z1439,(R u117 Z2739 117),Z3939⟩,⟨Z518,(R u39 Z1763 39),Z3071,Z4032⟩,⟨Z830,(R u109 Z2096 109),Z3505,Z4150⟩,⟨Z1190,(R (R u109 Z2327 109) u125 125),Z3787,Z1190⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1496 u95 95) u125 125),Z2793,Z3960⟩,⟨Z558,(R u98 Z1836 98),Z3177,(R Z4056 u112 112)⟩,⟨Z934,(R u98 Z2154 98),Z3579,Z934⟩,⟨Z1248,(R Z2381 u112 112),Z3848,Z1248⟩⟩,⟨⟨(R u39 Z315 39),Z1536,Z2898,(R Z3980 u79 79)⟩,⟨Z619,(R u98 Z1932 98),(R u127 Z3260 127),Z4077⟩,⟨(R u18 Z984 18),Z2224,Z3639,(R u18 Z984 18)⟩,⟨Z1349,(R u98 (R u82 Z2583 82) 98),Z3896,Z1349⟩⟩⟩,⟨⟨⟨Z88,Z1402,Z2678,Z3921⟩,⟨(R u1 Z424 1),(R u34 Z1723 34),Z2965,Z4012⟩,⟨Z735,Z2026,Z3452,(R Z4135 u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2304 109),Z3756,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1454 61),(R (R u117 Z2748 117) u125 125),Z3944⟩,⟨Z525,Z1782,(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2109 109),Z3539,Z4155⟩,⟨Z1199,Z2342,Z3794,Z1199⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R u127 Z2841 127),(R Z3964 u79 79)⟩,⟨(R Z564 u79 79),Z1852,(R u61 Z3185 61),Z4061⟩,⟨Z960,Z2170,Z3613,Z960⟩,⟨Z1277,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3860,Z1277⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1552 u86 86) u90 90),(R Z2910 u128 128),Z3985⟩,⟨Z632,(R u98 Z1943 98),Z3321,Z4088⟩,⟨Z1063,Z2233,Z3665,Z1063⟩,⟨(R (R Z1367 u31 31) u59 59),Z2604,Z3900,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1407,(R Z2696 u84 84),Z3926⟩,⟨(R u65 Z446 65),(R u98 Z1737 98),Z2989,Z4016⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2056,Z3464,(R Z4140 u112 112)⟩,⟨(R Z1180 u95 95),(R u109 Z2311 109),Z3762,(R Z1180 u95 95)⟩⟩,⟨⟨Z185,(R u61 Z1466 61),Z2753,Z3950⟩,⟨Z531,Z1799,(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3553,Z4163⟩,⟨Z1217,(R Z2354 u45 45),Z3823,Z1217⟩⟩,⟨⟨(R u65 Z239 65),Z1512,Z2859,(R Z3970 u79 79)⟩,⟨Z596,Z1905,(R Z3203 u64 64),Z4065⟩,⟨(R Z964 u84 84),(R (R Z2195 u47 47) u59 59),Z3617,(R Z964 u84 84)⟩,⟨(R Z1286 u90 90),(R u117 Z2525 117),Z3866,(R Z1286 u90 90)⟩⟩,⟨⟨Z363,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2922,Z3991⟩,⟨(R u109 Z653 109),(R u39 Z1965 39),Z3327,Z4099⟩,⟨(R Z1070 u86 86),Z2241,Z3684,(R Z1070 u86 86)⟩,⟨(R Z1388 u95 95),(R (R Z2620 u55 55) u59 59),Z3904,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R Z2646 u123 123),Z3914⟩,⟨Z402,(R (R Z1655 u95 95) u128 128),Z2946,Z4003⟩,⟨Z671,Z2011,Z3339,Z4118⟩,⟨(R u18 Z1089 18),Z2258,Z3716,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1426,(R u117 Z2732 117),Z3936⟩,⟨(R (R Z510 u66 66) u90 90),Z1746,(R Z3015 u90 90),(R Z4025 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2089 u45 45),Z3493,Z4147⟩,⟨Z1186,(R (R u109 Z2323 109) u125 125),Z3773,Z1186⟩⟩,⟨⟨(R u1 Z207 1),Z1481,(R u117 Z2781 117),Z3957⟩,⟨Z547,(R u98 Z1826 98),(R u63 (R u61 Z3128 61) 63),Z4050⟩,⟨Z917,(R u98 Z2145 98),Z3575,Z917⟩,⟨(R (R Z1231 u84 84) u86 86),(R u109 Z2365 109),Z3831,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u39 Z309 39),Z1525,(R Z2882 u55 55),(R Z3977 u79 79)⟩,⟨Z612,(R u34 Z1918 34),(R (R Z3225 u125 125) u128 128),Z4073⟩,⟨(R u18 Z981 18),(R Z2221 u123 123),Z3633,(R u18 Z981 18)⟩,⟨(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z3875,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1399,Z2670,Z3918⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4009⟩,⟨Z701,(R u39 Z2020 39),Z3439,Z4123⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2271 u112 112),Z3724,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1442 u84 84) u90 90),(R u117 Z2742 117),(R Z3940 u79 79)⟩,⟨Z519,Z1770,Z3091,Z4034⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2102 109),Z3517,Z4151⟩,⟨Z1191,(R (R u109 Z2328 109) u125 125),Z3789,Z1191⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),(R Z2805 u86 86),(R Z3961 u79 79)⟩,⟨(R Z559 u79 79),(R u98 Z1837 98),(R u61 Z3182 61),Z4057⟩,⟨Z935,(R u98 Z2157 98),Z3582,Z935⟩,⟨Z1260,(R u127 (R u109 Z2420 109) 127),Z3849,Z1260⟩⟩,⟨⟨(R u39 Z316 39),Z1542,(R Z2906 u128 128),Z3982⟩,⟨Z620,(R u98 Z1936 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4078⟩,⟨(R u18 Z985 18),Z2228,Z3641,(R u18 Z985 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),(R Z3897 u79 79),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1403,Z2679,Z3923⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),Z2966,Z4013⟩,⟨(R (R Z746 u16 16) u47 47),Z2028,Z3460,(R Z4137 u112 112)⟩,⟨Z1167,(R u109 Z2306 109),Z3758,Z1167⟩⟩,⟨⟨Z139,(R u61 Z1456 61),(R (R u117 Z2750 117) u125 125),Z3945⟩,⟨Z528,Z1792,(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2114 u97 97),Z3540,Z4156⟩,⟨Z1200,Z2343,Z3799,Z1200⟩⟩,⟨⟨(R u65 Z233 65),Z1501,(R u127 (R u117 Z2843 117) 127),(R Z3965 u79 79)⟩,⟨Z565,(R (R Z1877 u45 45) u53 53),(R u61 Z3186 61),Z4062⟩,⟨Z961,Z2179,Z3614,Z961⟩,⟨Z1280,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3861,Z1280⟩⟩,⟨⟨Z329,Z1606,Z2912,Z3986⟩,⟨(R Z643 u45 45),(R u98 Z1948 98),Z3323,Z4091⟩,⟨(R u117 Z1064 117),Z2235,Z3670,(R u117 Z1064 117)⟩,⟨Z1369,(R (R Z2615 u55 55) u59 59),Z3901,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1412,(R Z2697 u84 84),Z3929⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),Z2990,Z4017⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2058 u103 103) u112 112),Z3465,Z4141⟩,⟨(R Z1181 u95 95),(R u109 Z2313 109),Z3763,(R Z1181 u95 95)⟩⟩,⟨⟨Z194,(R u61 Z1467 61),Z2767,(R Z3952 u112 112)⟩,⟨Z532,(R u34 Z1800 34),(R (R Z3120 u123 123) u128 128),Z4046⟩,⟨(R u18 Z891 18),(R u34 Z2128 34),Z3559,Z4164⟩,⟨Z1218,(R u109 Z2361 109),Z3826,Z1218⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1513,Z2875,(R (R Z3972 u79 79) u112 112)⟩,⟨Z597,(R u34 Z1906 34),Z3221,Z4068⟩,⟨(R Z965 u84 84),(R (R Z2196 u47 47) u59 59),Z3618,(R Z965 u84 84)⟩,⟨(R u18 Z1290 18),(R Z2538 u97 97),Z3868,(R u18 Z1290 18)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 Z2929 61),Z3996⟩,⟨(R u109 Z654 109),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3328,Z4101⟩,⟨(R u18 Z1077 18),Z2242,Z3686,(R u18 Z1077 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2623,(R Z3909 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
