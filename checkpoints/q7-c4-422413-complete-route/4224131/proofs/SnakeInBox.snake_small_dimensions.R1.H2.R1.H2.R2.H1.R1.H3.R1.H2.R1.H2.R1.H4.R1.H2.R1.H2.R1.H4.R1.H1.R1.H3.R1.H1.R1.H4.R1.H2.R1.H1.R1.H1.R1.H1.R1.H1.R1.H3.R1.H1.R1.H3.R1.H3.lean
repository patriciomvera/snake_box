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
private def s2569485 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107957911) (lf 193520556802136) (lf 3162467)) (node (lf 5570224147) (lf 175926223011888) (lf 16175177933) (lf 117657945423896)) (node (lf 12550643867) (lf 14027432077) (lf 136905641107641) (lf 126456051843126)) (node (lf 10994520700901422022666) (lf 119311441748119) (lf 3211559) (lf 10994520700901422022666))) (node (node (lf 11208417415) (lf 66524816023577) (lf 1612345298024710182) (lf 3457393)) (node (lf 116558434312338) (lf 1745101) (lf 1657386792259289136) (lf 10469810204)) (node (lf 6936696433977169445004) (lf 62128917192721) (lf 8389500989) (lf 117660629778496)) (node (lf 1071953480082866342) (lf 66526426882073) (lf 3473719) (lf 1071953480082866342))) (node (node (lf 614411) (lf 3959840795) (lf 13282196226605860028488) (lf 3187075)) (node (lf 100615582834823) (lf 5973352521) (lf 13651113095330339110962) (lf 16107044894)) (node (lf 417827) (lf 16309215443) (lf 3162371) (lf 14362124374)) (node (lf 132504104607919) (lf 14967087307) (lf 3227973) (lf 132504104607919))) (node (node (lf 385035) (lf 68723839311925) (lf 16040878283) (lf 9664225296)) (node (lf 119307817394327) (lf 13758980235) (lf 139104933028083) (lf 105564793733166)) (node (lf 127005875364007) (lf 14564368595) (lf 3277083) (lf 131956831289446)) (node (lf 133603213598867) (lf 53332555767837) (lf 3342675) (lf 133603213598867)))) (node (node (node (lf 9799024774) (lf 101167352135830) (lf 1859683) (lf 3359079)) (node (lf 12013707411) (lf 106115490054320) (lf 1974511) (lf 133051108442136)) (node (lf 33537051025429) (lf 663623) (lf 136905573990584) (lf 138550679928886)) (node (lf 12550758539) (lf 999917878962176198) (lf 3244331) (lf 12550758539))) (node (node (lf 84122371432583) (lf 136902151184567) (lf 127008828350631) (lf 3359091)) (node (lf 30238650343447) (lf 6912811079) (lf 1085498367919587536) (lf 136349911810076)) (node (lf 8117414155484147122316) (lf 114912656949392) (lf 14020088509751603462204) (lf 131954281152576)) (node (lf 1450033) (lf 53332287234073) (lf 3359035) (lf 1450033))) (node (node (lf 13624369291) (lf 103916399583387) (lf 136904835915977) (lf 3375485)) (node (lf 118209782145159) (lf 14564270279) (lf 133605898215603) (lf 11677319203)) (node (lf 1368103) (lf 1089988771796639890) (lf 3293443) (lf 136353804124246)) (node (lf 16174686353) (lf 14832722075) (lf 3162443) (lf 16174686353))) (node (node (lf 385055) (lf 106115557187741) (lf 130857723248842) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 7315497035) (lf 136355885498580) (lf 11677769774)) (node (lf 1515687) (lf 16443449557) (lf 3359007) (lf 133057014022256)) (node (lf 133053390676114) (lf 12839492372788570325020) (lf 3473751) (lf 133053390676114)))) (node (node (node (lf 4764803079) (lf 35737953558581) (lf 827491) (lf 3506535)) (node (lf 14161207443) (lf 581699) (lf 1958063) (lf 10469269532)) (node (lf 10478164998020038606868) (lf 6510223437) (lf 1024059) (lf 12483035194)) (node (lf 7315234859) (lf 999917328870719638) (lf 3506479) (lf 7315234859))) (node (node (lf 110511187370119) (lf 12953526425) (lf 1044962122311188646) (lf 3342709)) (node (lf 47830836371475) (lf 127008023060679) (lf 1085497268139327664) (lf 12214255646)) (node (lf 106113677893785) (lf 63227757764691) (lf 139104127525053) (lf 14362001475)) (node (lf 62126769446959) (lf 136903762043081) (lf 3375425) (lf 62126769446959))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 16175145161) (lf 83572547584016)) (node (lf 963870385950048390) (lf 15638077641) (lf 133605831098546) (lf 14362001443)) (node (lf 10847144907794593103878) (lf 7852433491) (lf 3482023) (lf 16241279072)) (node (lf 32439284441139) (lf 14161633435) (lf 3391821) (lf 32439284441139))) (node (node (lf 936845489248239752) (lf 105565801365660) (lf 130857051963562) (lf 138548129792016)) (node (lf 17044376608779) (lf 7315628109) (lf 66528306077785) (lf 136351119769646)) (node (lf 1450121) (lf 9003002018649834406036) (lf 3490079) (lf 138554706460786)) (node (lf 7852236853) (lf 14832738461) (lf 3318163) (lf 7852236853)))) (node (node (node (lf 4765048839) (lf 66524279136281) (lf 1892455) (lf 3342701)) (node (lf 29139004497941) (lf 696397) (lf 62129454063665) (lf 105563585773596)) (node (lf 103914386186381) (lf 6510223377) (lf 8389566573) (lf 133053390143546)) (node (lf 26941189349415) (lf 53332287348809) (lf 3326259) (lf 26941189349415))) (node (node (lf 106507) (lf 1531963) (lf 66528037642343) (lf 3449251)) (node (lf 47832447049751) (lf 117661167575174) (lf 7852679219) (lf 14362001438)) (node (lf 105563922071704) (lf 12470512451469747699730) (lf 139104060407996) (lf 16241279043)) (node (lf 12953460911) (lf 136903761928345) (lf 3506497) (lf 12953460911))) (node (node (lf 253969) (lf 35738222026805) (lf 16040960171) (lf 95667175669776)) (node (lf 84122774184073) (lf 8560262142083443769480) (lf 66528306159669) (lf 16643981347)) (node (lf 12282290311) (lf 7852499029) (lf 3424537) (lf 16107044965)) (node (lf 92487031319405306755432466) (lf 120960373571738) (lf 3490127) (lf 92487031319405306755432466))) (node (node (lf 1204243) (lf 35738222010417) (lf 62129722466349) (lf 100065759117336)) (node (lf 10404224881745549475850) (lf 15906480331) (lf 1693419988130267192) (lf 12214362166)) (node (lf 1908873) (lf 1540279456911376406) (lf 3227941) (lf 1908873)) (node (lf 1396146674501828646) (lf 1135028616360984732) (lf 3473761) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 193520556802128) (lf 3228003)) (node (lf 3422773267) (lf 175926222979120) (lf 16980484301) (lf 10201333784)) (node (lf 12550627475) (lf 15906611405) (lf 136904835801273) (lf 131953610063926)) (node (lf 102816082649227) (lf 122610110881943) (lf 3309863) (lf 102816082649227))) (node (node (lf 13355901063) (lf 11511056563710617616408) (lf 128108608643271) (lf 3482023)) (node (lf 116558702747794) (lf 14228750536) (lf 132507057856721) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 132505178579089) (lf 8389369917) (lf 12885688384)) (node (lf 130853696299178) (lf 66526963769429) (lf 3506487) (lf 130853696299178))) (node (node (lf 11476770955) (lf 11584825526706189451290) (lf 136905372803303) (lf 3219847)) (node (lf 118207768879239) (lf 5436416009) (lf 134706483716307) (lf 16241279006)) (node (lf 811043) (lf 14430134419) (lf 3187075) (lf 126458199326806)) (node (lf 132503030849681) (lf 14967087259) (lf 3260741) (lf 132503030849681))) (node (node (lf 3154370567) (lf 35738221912093) (lf 16040878251) (lf 117657408552976)) (node (lf 101715094462601) (lf 1663115) (lf 136905641320661) (lf 11677491246)) (node (lf 127005338427527) (lf 14832804051) (lf 3326235) (lf 133056342933606)) (node (lf 102266796662930) (lf 68725987057741) (lf 3391829) (lf 102266796662930)))) (node (node (node (lf 1105927) (lf 101167352037526) (lf 13060808269526108487714) (lf 3408231)) (node (lf 14161191059) (lf 106115490054304) (lf 16175194343) (lf 136349643374616)) (node (lf 51131384569883) (lf 614471) (lf 1121530463204868280) (lf 105565599039546)) (node (lf 102266259726474) (lf 8191327264458147414166) (lf 3309867) (lf 102266259726474))) (node (node (lf 9731907719) (lf 12416639129) (lf 1071984270166999238) (lf 3178869)) (node (lf 47830836387863) (lf 6912925767) (lf 1085498367919587504) (lf 138548935098396)) (node (lf 2080595991) (lf 131955422757008) (lf 139104664527069) (lf 133053792796736)) (node (lf 35737416622125) (lf 66526963769369) (lf 3391803) (lf 35737416622125))) (node (node (lf 13624500363) (lf 102816351084699) (lf 16712016103) (lf 3391869)) (node (lf 819738705199775878) (lf 15638012103) (lf 134156727894226) (lf 12214255651)) (node (lf 56628540203047) (lf 1744981) (lf 3326211) (lf 138552827412566)) (node (lf 132504104607889) (lf 14967005387) (lf 3244363) (lf 132504104607889))) (node (node (lf 97317584773261) (lf 139101174472891) (lf 130857723248810) (lf 131951059927056)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 138554908754132) (lf 126455514972206)) (node (lf 1368201) (lf 14564368533) (lf 3408159) (lf 136355548954736)) (node (lf 7852171315) (lf 16980353237) (lf 3490135) (lf 7852171315)))) (node (node (node (lf 188423) (lf 31339772813337) (lf 860261) (lf 3539303)) (node (lf 12013756563) (lf 614467) (lf 16040911023) (lf 95667980976156)) (node (lf 10478164998020038606860) (lf 7583965261) (lf 942139) (lf 12483076154)) (node (lf 4094042157) (lf 1777753) (lf 3522863) (lf 4094042157))) (node (node (lf 10268844169) (lf 16711688377) (lf 1071984270166769830) (lf 3252619)) (node (lf 47832446984211) (lf 118210990497927) (lf 1990771) (lf 12482723870)) (node (lf 106113677893777) (lf 47834460741651) (lf 139104597410012) (lf 786499)) (node (lf 62125695688721) (lf 119311441666201) (lf 3408193) (lf 62125695688721))) (node (node (lf 112159850864778) (lf 846779546229620890) (lf 16712016073) (lf 85771570872336)) (node (lf 1253401) (lf 15638143177) (lf 2007157) (lf 15435874339)) (node (lf 12282355879) (lf 6241853525) (lf 3514795) (lf 16643981408)) (node (lf 30240126951443) (lf 122060556353738) (lf 3359055) (lf 30240126951443))) (node (node (lf 936845490254913676) (lf 138551150198940) (lf 1941613) (lf 10200793112)) (node (lf 32437673631771) (lf 100344827939109294114947084) (lf 66528306077753) (lf 138550143057966)) (node (lf 1908913) (lf 1761367) (lf 3522847) (lf 138555109113976)) (node (lf 93091568025198314593337364) (lf 16980353181) (lf 3375457) (lf 93091568025198314593337364)))) (node (node (node (lf 10134560903) (lf 35737953542169) (lf 1612345848116297798) (lf 3285391)) (node (lf 46731190542357) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 10469531676)) (node (lf 121508719763613) (lf 7583965201) (lf 8389566557) (lf 136351925076026)) (node (lf 3288719399) (lf 66526963769431) (lf 3424565) (lf 3288719399))) (node (node (lf 2885787659) (lf 4094124083) (lf 62129454243913) (lf 3473785)) (node (lf 47832446984199) (lf 126457260597382) (lf 64329148424243) (lf 786462)) (node (lf 105563922071696) (lf 14430150867) (lf 1139544861982818492) (lf 16643981379)) (node (lf 11879702673) (lf 977398781112287384) (lf 3522881) (lf 11879702673))) (node (node (lf 385041) (lf 35738222026797) (lf 15906660555) (lf 100065222246416)) (node (lf 101715094462613) (lf 1663051) (lf 68727597867093) (lf 16912449571)) (node (lf 15503646887) (lf 6241820693) (lf 3490073) (lf 16241279077)) (node (lf 102816619585683) (lf 122059885199514) (lf 3539279) (lf 102816619585683))) (node (node (lf 1812111379) (lf 1441187618913452080) (lf 13429734148748914294828) (lf 102264782405656)) (node (lf 10537361555) (lf 13758980237) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 1044936280432230536) (lf 1540278906820018198) (lf 3309861) (lf 1044936280432230536)) (node (lf 1396146674501828630) (lf 1827031) (lf 3490145) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 193520556769360) (lf 3309923)) (node (lf 5570256915) (lf 106115557105825) (lf 139104396091597) (lf 126454038577176)) (node (lf 12550627467) (lf 14832738445) (lf 136905574121688) (lf 133053121708086)) (node (lf 12550791339) (lf 119311441649815) (lf 3326247) (lf 12550791339))) (node (node (lf 13356032135) (lf 12953526455) (lf 128108608643239) (lf 3506545)) (node (lf 1237015) (lf 1630279) (lf 132507057856689) (lf 131951865233436)) (node (lf 8117414157133615939732) (lf 132505178546321) (lf 68727329366109) (lf 12885729344)) (node (lf 130853696299174) (lf 53332287332377) (lf 3522871) (lf 130853696299174))) (node (node (lf 13624254603) (lf 103916399648939) (lf 132506789404873) (lf 3244411)) (node (lf 118209782161559) (lf 7047159881) (lf 134706483716275) (lf 16643981342)) (node (lf 434221) (lf 133605092909203) (lf 3227907) (lf 131955757547606)) (node (lf 12953460881) (lf 14832787659) (lf 3293509) (lf 12953460881))) (node (node (lf 253959) (lf 68723839311917) (lf 16040681643) (lf 9664462864)) (node (lf 6789122479188201341064) (lf 1679437) (lf 139104664576213) (lf 117659421818926)) (node (lf 127005875298439) (lf 16443416787) (lf 3391773) (lf 136354877866086)) (node (lf 133053390700723) (lf 53332555702301) (lf 3359063) (lf 133053390700723)))) (node (node (node (lf 73735) (lf 100617260679318) (lf 16309346531) (lf 3424615)) (node (lf 10403111059) (lf 106115489988768) (lf 16175194287) (lf 138548666662936)) (node (lf 51131384569877) (lf 183623811153990) (lf 136904768684216) (lf 12482797626)) (node (lf 4094009387) (lf 999917878962176150) (lf 3359023) (lf 4094009387))) (node (node (lf 110510650499207) (lf 16711622839) (lf 1071984270166999206) (lf 3277173)) (node (lf 47832447000599) (lf 5839052807) (lf 1085498367919390896) (lf 286750)) (node (lf 157232243359766) (lf 131955422724240) (lf 139104664527037) (lf 136352327729216)) (node (lf 62125695688749) (lf 136903762043093) (lf 3522875) (lf 62125695688749))) (node (node (lf 42334217805837) (lf 103366643826858) (lf 136905372803273) (lf 3416479)) (node (lf 963853893275631750) (lf 13490512009) (lf 134156727894194) (lf 12482723875)) (node (lf 56628003266567) (lf 5973385299) (lf 3350935) (lf 15435874400)) (node (lf 1080969475564880016) (lf 14967005339) (lf 3293515) (lf 1080969475564880016))) (node (node (lf 792721505079361672) (lf 139100906021021) (lf 130857723052202) (lf 133050571571216)) (node (lf 1269787) (lf 7315529805) (lf 138555110105300) (lf 131953073193006)) (node (lf 1908903) (lf 16443482325) (lf 3440927) (lf 138554572243056)) (node (lf 7852204085) (lf 14832803997) (lf 3539287) (lf 7852204085)))) (node (node (node (lf 319495) (lf 35737953558553) (lf 893029) (lf 3309929)) (node (lf 14161240211) (lf 680003) (lf 1974385) (lf 100066027552796)) (node (lf 88521223397525) (lf 6510223433) (lf 207816020082746) (lf 126456320278586)) (node (lf 7315267629) (lf 53332287348821) (lf 3277107) (lf 7315267629))) (node (node (lf 13490135177) (lf 136902151184537) (lf 1071983720075411622) (lf 3375481)) (node (lf 30238650327047) (lf 127007083520135) (lf 7852679267) (lf 12885426206)) (node (lf 106113677861009) (lf 63227757748243) (lf 139104597409980) (lf 15435874371)) (node (lf 62126769446957) (lf 136903762043033) (lf 3440961) (lf 62126769446957))) (node (node (lf 112160656171146) (lf 102816283967642) (lf 16040960227) (lf 9663922192)) (node (lf 10330573028832560988180) (lf 14564270217) (lf 68727597867123) (lf 16107044899)) (node (lf 11745419399) (lf 7852466261) (lf 3547567) (lf 16912449632)) (node (lf 32439284424723) (lf 122060556353690) (lf 3440975) (lf 32439284424723))) (node (node (lf 936845490254913672) (lf 138551351550108) (lf 68727060930637) (lf 10200834072)) (node (lf 32437673615379) (lf 14027432139) (lf 66527500640313) (lf 102266795671606)) (node (lf 1515657) (lf 1540279456911474758) (lf 3178789) (lf 1515657)) (node (lf 1499191) (lf 139103053717661) (lf 3408225) (lf 1499191)))) (node (node (node (lf 11208302727) (lf 66524816023605) (lf 1612345848116297766) (lf 3375473)) (node (lf 10182981059645284720658) (lf 1679561) (lf 1657386792527921200) (lf 117658213859356)) (node (lf 121506572181645) (lf 62128917192781) (lf 8389566525) (lf 138550948364346)) (node (lf 1360113478899417126) (lf 53332287348761) (lf 3359031) (lf 1360113478899417126))) (node (node (lf 221195) (lf 4094124059) (lf 13282160193960349040712) (lf 3506553)) (node (lf 100615582834835) (lf 1646665) (lf 7718330419) (lf 827422)) (node (lf 319523) (lf 133605092925651) (lf 1958111) (lf 16912449603)) (node (lf 16174686383) (lf 1117012018828214424) (lf 3547567) (lf 16174686383))) (node (node (lf 3154370571) (lf 35738222026781) (lf 15906660523) (lf 102264245534736)) (node (lf 119307280507029) (lf 1486229663507824650) (lf 68727597867061) (lf 100067235512366)) (node (lf 15503515783) (lf 7852433429) (lf 3522841) (lf 16643981413)) (node (lf 133603213631667) (lf 1810525) (lf 3277139) (lf 133603213631667))) (node (node (lf 3422724115) (lf 1441187618913452080) (lf 13429788191944442740780) (lf 105563317338136)) (node (lf 102814874558603) (lf 14832771277) (lf 1693419987324829752) (lf 12214599734)) (node (lf 1400875) (lf 122610110882003) (lf 3326245) (lf 1400875)) (node (lf 1396146674501730326) (lf 53332555800657) (lf 3514795) (lf 1396146674501730326))))) (node (node (node (node (lf 1204363) (lf 101167352135846) (lf 1585320401323098192) (lf 3342691)) (node (lf 10403094675) (lf 869298094524989600) (lf 138554573168844) (lf 131951596797976)) (node (lf 1286173) (lf 15906480269) (lf 136905574121656) (lf 136351656640566)) (node (lf 11745452171) (lf 118211661586583) (lf 3162411) (lf 11745452171))) (node (node (lf 891803995751907463) (lf 106115288719513) (lf 131407143526567) (lf 3539313)) (node (lf 17044108140563) (lf 5839069255) (lf 132507057660081) (lf 133051376877596)) (node (lf 8117414157133615939724) (lf 131955422757064) (lf 68727329235005) (lf 126456722931776)) (node (lf 130853629149350) (lf 66526963769417) (lf 3211577) (lf 130853629149350))) (node (node (lf 11476885643) (lf 103916399648923) (lf 16175145191) (lf 3309947)) (node (lf 118209782145171) (lf 14027399367) (lf 134706483585203) (lf 16912449566)) (node (lf 1315106070263595042) (lf 16309182611) (lf 3260675) (lf 133055269191766)) (node (lf 16174817457) (lf 14832787611) (lf 3342661) (lf 16174817457))) (node (node (lf 385031) (lf 68723839311901) (lf 15235375275) (lf 9664503824)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 139104933028053) (lf 11677728814)) (node (lf 1450151) (lf 14832836821) (lf 3522845) (lf 138553901154406)) (node (lf 133053122240658) (lf 68725987057693) (lf 3424599) (lf 133053122240658)))) (node (node (node (lf 2617319431) (lf 1515577) (lf 16242229475) (lf 3457383)) (node (lf 12013723795) (lf 106115221553312) (lf 1958119) (lf 10469228572)) (node (lf 10478020865789331144716) (lf 1712209) (lf 1024115) (lf 117660227125306)) (node (lf 3020251149) (lf 999917878962077846) (lf 3440943) (lf 3020251149))) (node (node (lf 10268778631) (lf 136901614297241) (lf 8781695141208057757862) (lf 3309941)) (node (lf 30238650327059) (lf 6912794631) (lf 1085498367650955440) (lf 11677319198)) (node (lf 88521223381137) (lf 1728595) (lf 139104664395965) (lf 138551351017536)) (node (lf 35737416622097) (lf 119311441764505) (lf 3350935) (lf 35737416622097))) (node (node (lf 112710479093899) (lf 103366643826842) (lf 16712081641) (lf 3383707)) (node (lf 963870386017198226) (lf 14564335817) (lf 134156727763122) (lf 12885426211)) (node (lf 10846928735012479320070) (lf 6241820755) (lf 3449251) (lf 16107044960)) (node (lf 1466419) (lf 14966939803) (lf 3342667) (lf 1466419))) (node (node (lf 936836693155217544) (lf 139101174472861) (lf 129757540335786) (lf 136349106503696)) (node (lf 17044376608787) (lf 5436448781) (lf 2039929) (lf 133052584837166)) (node (lf 1515697) (lf 16443416725) (lf 3473695) (lf 136355683172466)) (node (lf 4094074901) (lf 16980353229) (lf 3244381) (lf 4094074901)))) (node (node (node (lf 581639) (lf 66524816023607) (lf 958565) (lf 3244397)) (node (lf 14161436819) (lf 811075) (lf 62129722695729) (lf 102265050841116)) (node (lf 121506840682651) (lf 7584096337) (lf 2072701) (lf 131953878499386)) (node (lf 1433647) (lf 66526426882133) (lf 3309875) (lf 1433647))) (node (node (lf 1138699) (lf 16711622809) (lf 1908841) (lf 3424633)) (node (lf 47830836371463) (lf 127008023044231) (lf 7852679251) (lf 548894)) (node (lf 88521156264080) (lf 12470512450370236071954) (lf 139104597278908) (lf 16107044931)) (node (lf 62126769446929) (lf 136903762026649) (lf 3473729) (lf 62126769446929))) (node (node (lf 3154370577) (lf 1548349) (lf 16040960203) (lf 9663963152)) (node (lf 10330573028832560988168) (lf 15638012041) (lf 66528306159701) (lf 16241279011)) (node (lf 15503581351) (lf 5973385237) (lf 3178773) (lf 15435874405)) (node (lf 63225878470707) (lf 122060556288154) (lf 3457359) (lf 63225878470707))) (node (node (lf 7674638256168252833928) (lf 1581121) (lf 68727060930605) (lf 95667712540696)) (node (lf 32437673615371) (lf 14832738507) (lf 1693419988130267224) (lf 105565330604086)) (node (lf 1908921) (lf 1540279456911474710) (lf 3195173) (lf 1908921)) (node (lf 30239992635415) (lf 139103053652125) (lf 3440993) (lf 30239992635415)))) (node (node (node (lf 13355786375) (lf 66524279119897) (lf 1612345848116068390) (lf 3441009)) (node (lf 86321931657363) (lf 1745097) (lf 1657386792527724592) (lf 10469769244)) (node (lf 121508719730837) (lf 62128917192777) (lf 8389501021) (lf 12885450816)) (node (lf 96768768688294) (lf 66526426882121) (lf 3424567) (lf 96768768688294))) (node (node (lf 352267) (lf 3959840811) (lf 13282196222757368004680) (lf 3539321)) (node (lf 118207768879251) (lf 5436416071) (lf 7718199347) (lf 15435874334)) (node (lf 352291) (lf 16309199059) (lf 1949918) (lf 14362083414)) (node (lf 106114751783057) (lf 14967087315) (lf 3178821) (lf 106114751783057))) (node (node (lf 253963) (lf 68723839311931) (lf 15906463915) (lf 105562780467216)) (node (lf 88520954929289) (lf 1679563) (lf 112434676543674628493180980) (lf 102266258800686)) (node (lf 100617059360903) (lf 102762974726248130400632852) (lf 3244315) (lf 16912449637)) (node (lf 133602945163411) (lf 68725987057749) (lf 3293523) (lf 133602945163411))) (node (node (lf 3422740499) (lf 175926223011896) (lf 16980517101) (lf 10201096216)) (node (lf 10537361547) (lf 15906513101) (lf 136905641238745) (lf 12214640694)) (node (lf 10994466657705893576714) (lf 119311441748167) (lf 3162407) (lf 10994466657705893576714)) (node (lf 1396146124410372118) (lf 1585320401323098192) (lf 3539297) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f23bac3410711 0x6dc3704777882a 0x6c432f47798366 0xc323bcc7790cb2) (w 0xb3c151477b862e 0x1dfe32786088efb 0x1e0e21087818b62 0x16c42b4c64f0ad1)) (q (w 0x1e1e31c858e8f0b 0x1e263a684390ea5 0x1a1a3c5c64f0b61 0x1e363b5874f0756) (w 0x93a2ddc5550b75 0x18e431b478f81da 0x187a3c9c5b50f23 0x18fa30fc6370c72))) (q (q (w 0x1e562b984fb0aaa 0xa8a3cbc40d0855 0x193c2c647998766 0x1e7631c85f68f37) (w 0x1e7e20286378c6e 0x10e427b47a189f6 0x1e962b485f28f47 0x17ca3d3c64f0c69)) (q (w 0x1dfc31a47a98c9e 0x10e43d1841b0f57 0x16a632785a88f5b 0x1ebe3b083210cd1) (w 0x1ec636083210ca9 0x8223d9c5510c1d 0x1ede10687b582d2 0x16722c6c78b0b19)))) (q (q (q (w 0xbd43be478b8f4e 0x1eee327861c8f73 0x15ca3dec63709f5 0x18cc30b45738aaa) (w 0x1f0623e85790f7f 0xa6c23e87bf0b81 0x1efe0c281a688fb 0x82a3e1c14b0339)) (q (w 0x11a23e2c0c102be 0x3b412847c78986 0x1f2e0ee824c8f93 0x1aca3e6c1b10505) (w 0x8223e7c6af030a 0x30c1c747d1817a 0x101427a84a08fa7 0x16c42f9861d0506))) (q (q (w 0x1f560f0800889eb 0xe3a3ebc21703f1 0x18223ecc2c7059e 0x95c3c747db8f76) (w 0x1f7623f84a88f1f 0x14323efc1610859 0x138426747e1876a 0x1f9623f84688fc7)) (q (w 0x17ea3f3c44d0a09 0x1fae2dc87e98bfa 0x188c2eb47ed8806 0x1fbe0e3828e8baf) (w 0x167a2ecc5fd0bb1 0x1e94201454f8a9e 0x3ec07f80088fe3 0x16ae32685aa8fe7))))) (q (q (q (q (w 0x171a3fac7ed0501 0x1fde2be829b0a9a 0x6821d7c3af0f31 0x1fac140479982c2) (w 0x1fee327859c8ff3 0x16c23fec79309f5 0x20060fe87ff8ff6 0x179a401c5530b45)) (q (w 0x201e2b688058c72 0x193c2f2480986f2 0x15b2406c6351017 0x15542c9480f8a9e) (w 0x204640285d48b27 0x1c8437d82170e91 0x20561f782a29027 0x1bf437d839b0e0d))) (q (q (w 0x206640585f2902f 0x15c2325c64d0c95 0x85c3a945538aa6 0xa6a2b8c6fd0e46) (w 0x15342be481b8b7e 0x1384284454d828e 0x207608282508afb 0x93a40fc16d0a19)) (q (w 0x11c126482184d6 0x60c0044823849e 0x209e1a1838c904b 0x11b2414c1850341) (w 0x704144482b830a 0x1f063e08146905b 0x174a417c40d08d5 0x20ce2f988318c9e)))) (q (q (q (w 0x1db241ac39306f1 0x141241bc7670886 0x1214256483989c2 0x167e3c3859e9077) (w 0x10ca3c3c6390ba9 0x1aca41ec1610926 0x143c28886c303ba 0x974355483f8d8e)) (q (w 0x974351484184be 0x60c0d348438e2a 0x48a423c53d108b 0x60c0d1484987e2) (w 0x21360dc81a49097 0x3cc351484f82a6 0x822351c7150d7e 0x12ba428c0bd03b6))) (q (q (w 0x1882429c2cf05a6 0xe6c37848558aa2 0xbfc24348578dca 0x216e080813690b3) (w 0x1b02314c64f0c51 0x18dc203485d895a 0x217e3208540880f 0x21860a380010aea)) (q (w 0x13ea431c43709f1 0xeac27d44d789ae 0x1b1c26a86c490cb 0x150c2a0800090cf) (w 0x7f43c584fc8a83 0x21a61b183f88a87 0x21ae10a82170d15 0x1b74436c2170dc1)))))) (q (q (q (q (q (w 0x15562aa85ac90df 0x21922d6c21909f5 0xeac20388658432 0x21c60a58420880f) (w 0x11c2439c5510b41 0xa0a43ac0470092 0x10e427e4877842e 0x21ee23f846a90f3)) (q (w 0x16da3ddc7bb0ba5 0x134c29945518aa2 0x15462a8862090fb 0x188626982570a6d) (w 0x1ad243fc47f0a65 0xfac40a4881842e 0xf6a441c3d3102b 0x13a2442c1030686))) (q (q (w 0x1ffc0fd488786d2 0xe2a445c27f1113 0x942446c3af017e 0x134c29b488f878e) (w 0xf52449c3dd1123 0x59c0d148958206 0x21ce439860e912f 0x1c244cc3650691)) (q (w 0x11cc29c489b8376 0x52c0fc489d84ae 0x228621b841a913f 0x14da2e4c6410b91) (w 0x6bc33548a384d6 0x22960cb81b10dda 0x1cb2453c80b0c39 0xd041ed48a98432)))) (q (q (q (w 0x22b631c860c9157 0x22be01080250721 0x174a458c3670545 0x5cc25647a78f4e) (w 0xb5415148b38952 0x167c0ce48b586d2 0x22de3d5841c8b3f 0x7f245cc3a109f5)) (q (w 0x1432439c41f10e6 0x5dc28448bb886e 0xb8c1ed48bd8a0a 0x23062a781fa917f) (w 0xa6c000885f0b7d 0x230e29784ec90bf 0x2316146816f0515 0x952463c1dd0419))) (q (q (w 0x1fdc0a348c983ba 0x232e1b485328fef 0x9d2466c36107a5 0xb2415c48cf8a5e) (w 0x234e3fc840091a3 0x189246ac3210809 0xd041c648d78bfa 0xfbc16f83d691b3)) (q (w 0x1f4e1d787d291b7 0x100246ec36d0995 0xc1403848df873a 0x123c41748e185fa) (w 0x4b44038376905f 0x14cc22d84ca900f 0x4b43d2840091c7 0x22ac1e980ed07ba))))) (q (q (q (q (w 0xf52472c34107f6 0x4b2473c3db05ee 0x77426848e98156 0x23b620684ca91d7) (w 0x13a2477c26704fd 0x1ff413f48f1898e 0x10dc26984f68ffb 0x12aa479c42b0996)) (q (w 0x206420248f5838e 0xa2a47cc37911ef 0x10dc25748fb8262 0x88414184fd0352) (w 0x23fe3d2840491fb 0x13f2480c0f30259 0x1e7e21c83ab0f3e 0x23a4055839d1011))) (q (q (w 0x225e44b81a69207 0x17ea482c48308d1 0xc7c24d48d791ae 0xb8c23849078876) (w 0x242e206853d1213 0x242c268818903c5 0xc32486c007081a 0x17aa487c4051066)) (q (w 0x7ea401c1fb1006 0x2446096880f901e 0x10dc283820f03f5 0x17f42d186110836) (w 0x1b74489c3790bd6 0x2b433b4915839e 0x1b941558915076e 0x102445e8393075a)))) (q (q (q (w 0x1b7427184cb099e 0x1e7420049158dd6 0x2e41bc879d8bce 0xf741558857122f) (w 0xf6437286e70d5e 0x2434375891507f6 0x23fc09649158dba 0x138c1d688bc91ff)) (q (w 0x246e18b849a9233 0xedc33b80ad1225 0x133c0e788bd0726 0x244e36e86eb09c6) (w 0x2e4404c8090259 0x215c07686af123b 0xaac48986e70dca 0x102436e83fb0dca))) (q (q (w 0x14f448a804708e2 0x2322486c90d0dd6 0x111c21649138312 0x1394243815b122b) (w 0x14f4150840d0996 0x248618a8404923f 0x1bca491c1c5051d 0xf641f589258a22)) (q (w 0x244c494c6df124f 0x240c357492b921a 0x22f41db86e70cee 0x1bac15580ed09c6) (w 0x53c210492d923e 0xdd42f585fd0c22 0x16bc2c185e1066e 0x42a4854b0be2))))))) (q (q (q (q (q (q (w 0x1b2437180b70162 0x3b401b86af1012 0x1b9c42b86e50556 0x10240fa834b0966) (w 0x1bac29e804708e2 0x1b94495892d123e 0xde171890d07f6 0x1f54268845d04a9)) (q (w 0x144436f490d9252 0x13943798103123f 0x244868093099e 0x1f5448f490d806e) (w 0x132c27286f309a2 0xde01b890d08b6 0xf6435780ed1205 0x19dc37282ab0dce))) (q (q (w 0x246445e83b706ce 0x82a486c6eb09c6 0x246606081590456 0x1c432c49298cee) (w 0x24b60ac88c69257 0x9d22e3c5c70535 0x13941038101044a 0x133c010824d04aa)) (q (w 0x23ac0ee892d08ba 0x24962728924925b 0x249c07689031251 0x1b7449686df0d5e) (w 0x4b2493c6e50556 0xf74200492981da 0x24be13788fa925b 0x15b4496892907b1)))) (q (q (q (w 0x179c32786390be6 0x1abc05c83790bca 0x1b941558857124e 0xdc48683fb0dce) (w 0x249436f45e78dd6 0x1a4a486c4cb11d6 0x14a443783e704d2 0x193c31a864909f6)) (q (w 0x9441bc82570bca 0x243436e81e30172 0x1b9c35782ab10ae 0x1bcc1fd83cf0dca) (w 0x134c27184e50de2 0x116c22f84cb09a2 0x1423986eb0bce 0x57448a45e5806e))) (q (q (w 0x132c27285e7890e 0x1794150840d0c93 0x167201bc53d006e 0x7ec200859d8f52) (w 0x2b447c45e58152 0x126c3ed841a921b 0x249621c8317122b 0x1f52493c5fd0bd5)) (q (w 0x1c0c549318312 0xaec1c4493383c6 0x24de3d2812c926b 0x24e62ff85bb11dd) (w 0x169249dc135051d 0x215c37345a58b7a 0xe24011838c927b 0x115622a853e927f))))) (q (q (q (q (w 0xdc1e9836d0996 0x250e22b853e9283 0x17a201bc0371282 0xffa4a0c3790c46) (w 0x62a4a2c49b11ae 0x71c14449478496 0x252e2d281fe9293 0x127a49ac93f1269)) (q (w 0x2504307494d862e 0x207c05284210726 0x8b410382090292 0x11c402389469283) (w 0x404349494789a2 0x3b405c88fe929f 0x1b740ee891e92a3 0x131445e839312a2))) (q (q (w 0x254e37286af0dce 0x143448ac4371229 0xe4c1ce8677046e 0x254c4a086dd12a2) (w 0x251c20489250de2 0x1b9c35782ab062e 0xf6429e83fb0dca 0xc0c17c847307a6)) (q (w 0x1bac24186f30dda 0x251e01b82a30902 0x940ad89311265 0x13b4225842b085a) (w 0x123c26584d108e2 0xbe42418947081a 0xdd201bc0370546 0xc5c155849b114e)))) (q (q (q (w 0xc5c47b8374914f 0x143420589149267 0x17142f882370c0a 0xe741ca86770536) (w 0xaac49983930732 0x1ba436486e3062e 0xdc19784730966 0x120417286ed0dd6)) (q (w 0xd04372833f0546 0x4b248ac6e7006e 0x10e445349478172 0x1bb448a86f110ae) (w 0xcfc37282a30902 0xcbc23986e70682 0x16fa453c6eb006e 0x16fe14d86010c82))) (q (q (w 0x106a48ac33f0545 0x5bc10549518872 0x17dc402837692a7 0x2456240891492ab) (w 0x112c21681690a19 0x123c4acc40d12af 0x25760ad842c92b7 0x170414d495f8896)) (q (w 0x18cc1cc83950b83 0xa94225842a92c3 0x123c206832f1266 0x256a4b1c037114e) (w 0x1b9437389630726 0x1bb445380370682 0x10b401282b892b7 0x10d24b2c42b12c7)))))) (q (q (q (q (q (w 0x25a6215896782da 0xd0437288571265 0xa943768037065e 0x1034247895b12d2) (w 0xdc48a86e7114e 0x229e2708532806f 0xe4435780a511c9 0x245649a83930576)) (q (w 0x29405488c70db9 0x22bc36f86af11ca 0x24d41c989150a22 0x1bcc49a83b50cee) (w 0xa8c16f83d3102a 0x24a2472c3fb0dce 0xc5c35780b90fe2 0x239c16f83d307ba))) (q (q (w 0x1b7437286ed0546 0x24ce23184d0922b 0x245647289150dcd 0x1bcc4adc815114d) (w 0x8bc060820892d7 0x2435789030cee 0x1b7c082810303ba 0x239c07686e50a22)) (q (w 0x239437282ab0546 0x25ac37389150dd6 0x20641ff4915806e 0x17cc201496d86f2) (w 0x10dc20d86090c9e 0xe7433b82370a1a 0x25be375896d0726 0xf741f3894f07b1)))) (q (q (q (w 0x2e428886df12de 0x1bac15586ed062e 0x247c0ee8940929f 0x1024155894f0dba) (w 0xb7c37384690d5e 0xdc47286e50546 0x25ac48a853d0dd6 0x171414d48e5806e)) (q (w 0x106c2f882a90b8b 0x132c0a384090af6 0x1e8c26984db09ba 0x17ec2fe863d0c22) (w 0x10e44a283ff08ee 0xb7c1e942a9862e 0xe4c15483dd0bf7 0x1b2437186e7126a))) (q (q (w 0xa8c17286eb0dd2 0x245647286f10dda 0xaa248fc4ed0995 0xf4c1ee86e710ae) (w 0x1b24371891505be 0xa8c17286eb0dd2 0x245647286f10dda 0xffc3d183dd10f9)) (q (w 0x220a43ec5f30c6a 0xa8c48a86f305be 0x11f60ca847c922b 0x126c25083a70746) (w 0x1ba4371861d10fa 0x13da43ec6f30872 0x134c1ff89418c6e 0x253e29c853507ba))))) (q (q (q (q (w 0x17cc43e852507fd 0x24943d686090c9e 0x102415583170836 0xb7c373846910ae) (w 0x245429e83fb0dca 0x1bb447286f10872 0xa8c17286eb006e 0x239619184ac90fb)) (q (w 0x19da220c4410835 0xe4c1d5838d017e 0x25ae22784a8922b 0x19624b7c8330805) (w 0x14fa4b8c32300b2 0x25c435749738912 0xa8c43e84891166 0xa04370487d806e))) (q (q (w 0x25d61b383d292e3 0xf6a4bbc461117a 0x2ac3574979820a 0x25f61f588a692f7) (w 0x138c26589770a7d 0x2ac47c497790fa 0xe4c1db867712ff 0xaac37688bd062e)) (q (w 0x184445049818dd6 0x17ac18785fd0952 0x19dc055837911f2 0x7ea2f5c393076e) (w 0x77436e88a18172 0x16840e785110dbe 0x83c20d860f0c46 0x17ac2828509086e)))) (q (q (q (w 0x1b9c35782ab1302 0x25f41fd86f30dca 0x133c20489770a7a 0x1bac01b84e30996) (w 0x122445945eb90fa 0x1dec3d387a28c1f 0x1e9e187890e8c47 0x188c37684891166)) (q (w 0x24d437288570556 0x1bc401b83d305b6 0xda426986eb0bd6 0x25de373887d06da) (w 0xf4a4bec4751289 0xd9c265853f08c2 0xffa4c0c97710fa 0xf743738857062e))) (q (q (w 0x182432785f307a6 0x1b9421c82ab0836 0x122423089350dda 0x10242f586f10dd6) (w 0x25de4c089770996 0x1bcc4c0c3eb0a65 0x25de4bb853e9307 0x1bb249cc9390801)) (q (w 0x25f24c2c6eb12a2 0xaa621c82a9062e 0x13f44bec79304fd 0x249429287ac930f) (w 0x1832154c2ab0552 0x1bb44c2877b0f0e 0x1bb415489828c1b 0x102437486c90dc6)))))))) (q (q (q (q (q (q (q (w 0x1bca3c3c6eb0996 0x1ea430447ad8a66 0x10dc20d84050c13 0x1ea60e486eb0956) (w 0x1e1c459830f0652 0xa8415586e710ae 0x1b9429e86f10dd6 0x17ac4bb84cb0812)) (q (w 0x11a23c3c03710fa 0xaa4311840905b6 0xb6c48742a98556 0x260e29e892588d2) (w 0xca44c184090f51 0xaa437688b3061e 0x1ba436486e30556 0x1b9c42b853d0dd6))) (q (q (w 0x1e1c26984e50de6 0xa8437889770dca 0xfec2f5803710fa 0x9a412742a992ee) (w 0x1e1e17e83d28bd7 0x62a3d4c2ab0ef5 0x10dc27b487d848a 0x25de378896510ae)) (q (w 0x24fc4c1c08f0011 0x18d44bb83fb071a 0xb6c3bd85d30c9e 0x12c4b482a50dda) (w 0xfec22389648ba7 0xda427185d30a7e 0x134426584d30dce 0xdc2068469105e)))) (q (q (q (w 0xa8a2e9c2a9091e 0x11a42e9864f85be 0xdc154840d091e 0x174e40683748553) (w 0x1ff24bbc0ed04a9 0x85414149898442 0x82401082069317 0x263e04480a2931b)) (q (w 0x230a455c3fb1155 0x4fc0bf48c386da 0x10f6209843c82ff 0xb7226fc41709bd) (w 0x4fc0c042dd8526 0x606209843e827f 0x53a0a0c14103b1 0x105423d414f827a))) (q (q (w 0xce614a833883b3 0x54219bc295066d 0x50c205413d827a 0x102e1ce890c82a3) (w 0x221fc5490001 0x1514000447b8a96 0x62a380008a8b 0x51a2a3c575028d)) (q (w 0x15e40a345498aee 0x51e2bd81468a97 0xa6a0f9c59b03e5 0x1744179429b8b86) (w 0xd7e2f1835e85e7 0x14522bac6450a29 0x19342b245158c8e 0xbce32682f28acb))))) (q (q (q (q (w 0x15621afc64d06bd 0x18e40f945598c72 0x156e2fe855a83e7 0x159a2aec5bd0ab9) (w 0x190430045678b7a 0x15e6320857e8aef 0x15222bdc6410b0d 0x18cc30145498c86)) (q (w 0x151631985448aff 0x17022a5c6330a95 0x186c00045878c66 0xa6e30d829a8003) (w 0x177a2cdc5f10b99 0x17c421f45bd8be2 0x17062f885c4887f 0x16122b1c5af0ac5))) (q (q (w 0x16bc2cc45858b5e 0x11ee2d7847a8b33 0x546208829702a1 0x1e8a208c36511e1) (w 0x97413f45af8ba6 0x171604887b68b87 0x127a2e6c5bb0501 0x20341bb45518aa2)) (q (w 0xd8c46e45d189f6 0x13341b284d08ba7 0x178e245853e8bbf 0x13f2132c2650a99) (w 0x10dc2f8c2830f26 0x17f625684a90352 0x22300c1490865 0x9ac29c460382ca)))) (q (q (q (w 0x18ce05588068c37 0xc3231cc2b70721 0x16ec13f4641854a 0x174605685d08c87) (w 0x14da322c47308d1 0x75c488464786ca 0x190632083888c9b 0x126a46ec0ad06ed)) (q (w 0x8642e848f188e6 0x24362e086148ba3 0x18d413f862109f5 0x18862f6880b0b76) (w 0x24fc488c08d0011 0x1240044991871a 0x24fc1e983d5011a 0x265619d8993871a))) (q (q (w 0x22344cbc0c30011 0x11dc23a87f6911b 0x266e27388bc9333 0x62a4cec4e70a65) (w 0x13543d6499f8492 0x25c2e247ad89a6 0x268621b84a88b8b 0x217a4d1c4e90a65)) (q (w 0x9fc37049a580ca 0xfd41fb82a2934f 0x232e1b388ca87eb 0x10aa0ecc61703b1) (w 0xb1c2544617888a 0xb4425549a98596 0x123c3cb49ab895a 0x26b60e584ae8f2f)))))) (q (q (q (q (q (w 0xde24d7c40d123d 0x11a24d8c2ad0026 0x26d624789b3881a 0x26de27e81ed09bd) (w 0x26e6272833d0995 0x82a4dbc9b709ed 0x25ec33b49bb82b6 0xbac173830c92f7)) (q (w 0x12ac0e48328937b 0xa7c15084890952 0x134c27b84371346 0x11ea4dfc6f10a66) (w 0x270618680410026 0xdd41bc8081066d 0xcdc4e085e09387 0x2061ba83790102))) (q (q (w 0x271601b84450f2d 0xa8c22389a90f2d 0x14cc4d984e505be 0xa6a4e3c48b08fe) (w 0xcbc2ee82a9057a 0x1b8c37483751386 0xcfc15445dd8dde 0xad400449c98546)) (q (w 0x27360e486589397 0x10141878319095a 0x11fc4df863d0fd2 0x273e42b83dd0de6) (w 0xf6221ec43d09ed 0x1fa420249d188b6 0x126c29284f693a7 0x161c2f783e88a4b)))) (q (q (q (w 0xb7c1d7899087d3 0xfec1e983d505c6 0x120416f84688bdf 0x268c1b4899493ab) (w 0x275e1fd847f10fe 0xb724ecc1cb051d 0x1ba4edc30d0082 0x12243ee49dd85f6)) (q (w 0x18e606486388fbb 0x126c25082f108f9 0xf524efc43908fb 0x11ac1b282e3133e) (w 0x21fc4d1853908d2 0x277c376848908fe 0xf7437886e30dd2 0x267e20c840f0de6))) (q (q (w 0x264e1fd83411325 0x26cc4f0c2df1391 0x278e3cb89c5088a 0xa94197879d06e9) (w 0x22ac07f83f88f3b 0x279e3f5840093cb 0xa7c15449e984fe 0xb4c1c449af935e)) (q (w 0x27ae15482b10f2e 0x27924f6c3fb0a7d 0xaa4171829d053e 0x22341c549e58682) (w 0x17bc1588814911b 0x22aa2f7c3fb0712 0x31446c49ef81fe 0x171c02f847a93e3))))) (q (q (q (q (w 0x243c05882a713e7 0xf841f2800b11fe 0x40c34986af0012 0xb6c17180ed0202) (w 0x1ba41ee83d307aa 0x180a005c6c90dc6 0x41445f49f590a2 0x27de28986df117f)) (q (w 0x83c21b89f50865 0x14fa4fcc4fb09ee 0x18043eb49fb891e 0x13ec27e84b9086e) (w 0xf5a300c6dd10de 0x18024fec10505c6 0x1e8a300c6e1091e 0x202c3c88375096e))) (q (q (w 0x26124ffc5f30bee 0x16bc2f484b50f66 0xffc005832f06ea 0x25cc376831713fe) (w 0x1bc44fd86eb0556 0x144c36f88570dca 0x111c3ee400b8dde 0x14f44e745af861e)) (q (w 0x10ca4e7c6ef0a1e 0x11144d589a902ce 0x17dc3c889bf102a 0x11fc2d789cf07fe) (w 0x1bbc28786f310ae 0x5ea2d7c00b0a7a 0x1de4115815b0066 0x126c24f84370352)))) (q (q (q (w 0x1eb429b847304d6 0x1b7c28786f309a6 0xb8c1ec47ad8a26 0x1eb44fc49bf820a) (w 0x9424e7c5130dbe 0x24a429c83d908be 0x1b7430080b904d6 0x26fc28786f3139e)) (q (w 0x173a4e7c5130dbe 0x280e4ed8a019382 0xdd41bc89bd066a 0x21543c889cf054a) (w 0x15cc2d288311016 0x17fc2f985f90bee 0x1b2437183dd080a 0x27d41054a05862e))) (q (q (w 0x12dc36e84fb041e 0x25b41ba80a50172 0x1b7c4df89cf054a 0x17fc2d285730a26) (w 0x17e442a85f31016 0x273e1ff85f70f22 0x94421b845d0855 0x27d623985310936)) (q (w 0x294503c22b0411 0x12dc29a837710fa 0x143c37989f909a6 0x282628986df0312) (w 0x180413584e90a69 0x1bc44fa846d1412 0x144c36f850f0de6 0x263c07346018dde))))))) (q (q (q (q (q (q (w 0x13ec107820913eb 0x29405c84b70dba 0xb24166896d06ea 0xf041e18601054a) (w 0x273c1f5881507e6 0x169440588550f22 0x17fc2f985f90bee 0x1b943788a0507fe)) (q (w 0x1bbc28786f310ae 0xc5c00586af0a7a 0xbca300c5af0dda 0x151c1f2804d08f2) (w 0x206c2b0821f01f2 0xcc42a0800109f6 0xc2c01e84b7066a 0x17dc405879106ee))) (q (q (w 0xa9c15685f30bea 0x2ac47c88ff080a 0x1302026c3170a26 0x11c412a8409039e) (w 0x1b743d689f90312 0xddc1ba80b9054a 0x202c31488550f22 0x10142f985f90bee)) (q (w 0xcbc1df83cb079a 0xc5c02686770c02 0x1b8c37485af0dda 0x215c37286f10d92) (w 0x14f437785130dbe 0x22ca026c00b0d5e 0xc3c18b86ed08fe 0x11fc492421f8a7a)))) (q (q (q (w 0x1bb44ff840485e7 0x103c155821f05e6 0x2c29e804d0dd6 0x1bcc42b86e50de2) (w 0x4f2005c6ef0a1e 0x12dc1bb404d8b06 0xdc0c489ca827b 0x123c20689b308e2)) (q (w 0xb8c4e589c8843f 0xd1c36f821f05be 0x271c37989af0a22 0x121a10fc48f13c6) (w 0x123c4d98037053a 0xc2e15a843485e7 0xc2a23cc4370f2d 0x77c004830b82ca))) (q (q (w 0x23ca260c48f081a 0x20c43c8877b054a 0xb6c20285f30bee 0xc5c247809307b2) (w 0xf622b0c40d09a2 0x130448582e3008e 0xaa4268856103c6 0xa9423c44c1881a)) (q (w 0x202c42a83750936 0x11cc20285f30bf2 0x11e619783cb1366 0xc5c24789fb0982) (w 0x18fc0a4894a8983 0xad405c88f3086a 0x26fc0e787d50dba 0x103415484d111d6))))) (q (q (q (q (w 0x27ec3578479091e 0x1bb418b848f0982 0x215c37286f1043e 0x2714179421f8016) (w 0x26bc1e2879d1366 0xf7424788570dca 0x10d4165842c88f3 0x26cc1e0853e8983)) (q (w 0x103424784cb0a56 0x1bb418b89448ac3 0x1e5c4f18473086e 0x15841e2879d1366) (w 0x123c10f83dd08f2 0x87e00588570dca 0x11e605285730259 0x160e370886f0c41))) (q (q (w 0xffa2d7c26b04a1 0x81c18b820f0f7a 0x133c21386ed09a6 0x14fc0ee88eb0bc6) (w 0x133c297824e884f 0x18a64aa84008c03 0x1bb447184d30c45 0x1bac16d853f0912)) (q (w 0x1bb422887dc8c47 0xb72228c30f062e 0x2042e7805f0532 0x2c4418880b1382) (w 0x243c20288f90be6 0xaa4357879d88a2 0x1b8c36f85110de6 0x1bac15584b30d92)))) (q (q (q (w 0x188c14f84ec8f5b 0x1bc40ee84cf0552 0x188c48e86dc8c47 0xf541e980ed0d5e) (w 0x87c3d686eb0556 0x188e37288570016 0xaa414f879d09d9 0x1b2437181dd099e)) (q (w 0x1eb437582ab0966 0x1b9442b800b043e 0x268420d479d8d5e 0xa7c48f840908b6) (w 0x11fc29c47bd8552 0x160c471c26b1167 0xc34376830f0f7a 0x24a41ec82db0f52))) (q (q (w 0x17a42b985d70f66 0x1b7405c83790bda 0x188c29e86af0f3a 0x2c42b86f10f5a) (w 0x1b9410f86eb0556 0xdd41a887a28b07 0x20c440587910102 0xc5c1ff85f30bee)) (q (w 0x40412746238556 0xa7c26783f91186 0x1b7c15481dd053a 0x1bb23cec6f30a22) (w 0x1bac1ee862312e6 0x1b9442b84b3043e 0x2c37186c90de2 0x97446947ad8b06)))))) (q (q (q (q (q (w 0x1ef40e386e08f7b 0x122423f89ab0352 0x1e7448b86dc91e7 0x242e1ee88570dca) (w 0x202c36e80b906f1 0x100430085f303ba 0xfcc34988f30dbe 0xf0c357890b102a)) (q (w 0xf7431186ed0f5a 0x1bc436486e30b06 0xaac00584b310ae 0x160e372821f0dd6) (w 0x95423384ed0999 0x1002300c1dd07ae 0x40434987ad87ce 0x13ec28e827e9217))) (q (q (w 0x16ec370886f122f 0x249640586350bda 0x1d4038813300a9 0x196401689250396) (w 0x2724376830f0632 0xb6c16f87a9061a 0x27f400483d70c02 0x2c1a3833f0de2)) (q (w 0x1b7c48585e90bae 0x20142fb86f30a22 0xaac2c1832f06ea 0x215c372821f0dd6) (w 0x101418784a88c03 0x11744c2841b086e 0x13b412a84cd0812 0x14f437586f103ba)))) (q (q (q (w 0x21bc21b89ac924b 0xc6427d84f70cb2 0x1004202851b061e 0x202c31a88050bee) (w 0x188a437c53d0de2 0x1bb418b84390a4a 0x242c300892510de 0x1b8c37985110dbe)) (q (w 0xcfc25986f10d92 0x17a442a87b30016 0x202c31a88050bee 0x215c2c1832f06ea) (w 0x1b9410f86eb0556 0x2724228830c8a4b 0xaac1eb88db05b6 0x11fc3e3887e88a3))) (q (q (w 0x166c4ed46018912 0x188c0a889bd0c0a 0x18043768985062e 0x1b24371845107a2) (w 0x17a43d985d70966 0x1bac155832f06ea 0x1024322849a88a3 0x1bb44c283170872)) (q (w 0x14f41e586eb0c02 0x2c378852508a2 0xdd42f488550f66 0xaac42b8583065e) (w 0x24b4372821f0dd6 0xcbc1ba88050bee 0x87c37582ab0b06 0xe42005c8570dca))))) (q (q (q (q (w 0x243c47f82a5014a 0xf4c07682db0d5e 0x189210fc3fb07aa 0x149624d845193a6) (w 0x10e418b89a308e6 0x27ec37886ed0dd6 0x1bb418b821f0676 0x143c37983fb13ae)) (q (w 0x100a2c1c00b0dde 0x20c42fc861d133e 0xe2c152830d0bae 0xb6c37580090186) (w 0xf541e985ef0206 0x27f44eb86ed062e 0xe3a1c5c6f307f6 0x79c12a45ef856e))) (q (q (w 0xa8c159838e8c03 0xe4c28786f30906 0x144c36f89fd0012 0x30c4d186ef07f6) (w 0xe2c1a1833b0012 0xe9c1d183ab0cee 0x1b7c4fe85830726 0x1bbc28785130de6)) (q (w 0xe2e00583fb0de2 0x1bb418b88ff0d5d 0xb4c1c887dd014a 0x1bcc15482c9059e) (w 0x160e07683930a22 0x1bcc2b485f31215 0x1bb405287dd025a 0xb3c16983170722)))) (q (q (q (w 0xe4c154821f0592 0xf5435780ed1326 0x160c36f83fb0682 0xe2c1a0899307aa) (w 0xe2210fc00b07f6 0x11fc1c9838b9352 0x1444379848911e6 0x1ddc14c89b68b07)) (q (w 0x7b42a686190c62 0x12843d184fd032a 0x17e42fb88550f22 0x186621c83ff128a) (w 0x3cc311c7f10259 0xe4c1c680a50d5e 0x160c37683170c32 0x20541f986eb0d26))) (q (q (w 0x1bbc37983410ac2 0x1b2437485130a22 0x1f722b0c3dd07f6 0x25ca2c1c2cf05a6) (w 0x1dde005864587f6 0x15e4135886d029d 0x11cc1578547129e 0x13f44c2841d032a)) (q (w 0x12d426c84a10936 0x27ec37587a30872 0x143c37986c90dd2 0x21543c886ed062e) (w 0x17cc2fc85f70efe 0x1bb418b819587fe 0xb6c4b7877a855f 0xacc004810307b6))))))))) (q (q (q (q (q (q (q (q (w 0xeac33b888d054a 0xfec4fb82af0726 0x652157c6ed062e 0x1bb418b86ef07ba) (w 0x6243e98008832b 0x10e424d847308de 0x21544fd86eb081e 0x13661ee84030bf2)) (q (w 0x62421c88f108dd 0xac400486eb081e 0x17e442a84d90566 0x6541d586770806) (w 0xc5c1578343078a 0x20541f787770dda 0xfec377850f0de6 0x87c2b086df07ba))) (q (q (w 0x9520cac6f10016 0x12a2157c2b30faa 0xabc1c482cf05a6 0x404455846708b6) (w 0xa7414f891f07f2 0xfec154848913ca 0x160c1c544d98682 0x7ea1c5c48908fe)) (q (w 0x73c0ee86dd0432 0x13641c588148eef 0x1e7a26cc34107f6 0xe241d986770432) (w 0x22ac16d860d054a 0x247c1fc84090202 0x27ac14e829f0dd6 0x1bc43ce86dd0552)))) (q (q (q (w 0x1bb418b834107f6 0x1bac21386dc8c1b 0x133c26987a3080e 0x17dc2d287910eee) (w 0x2941ff86770bfe 0xe241c883930766 0x1862203c31707ba 0x1bac18b86c90dd2)) (q (w 0xb8c45544278dda 0x245400481050c33 0x101c15982b1084e 0x1bb43068517102a) (w 0x654259834109b2 0x87c1ee85610dbe 0x2e00586f107f6 0x3f60c480fd04a1))) (q (q (w 0x6561eb80950691 0x1baa10fc32f06e9 0x121c23444078f2e 0xc4c23a849a884f) (w 0x15860ee820689b3 0x1b9a306c4450fb9 0xfb4151400b8016 0xc0c24343ed87e2)) (q (w 0x25c23cec4690eef 0x11344d588f50352 0x139c12b82df0546 0x122443f853908d2) (w 0x172440d47c788fe 0xb9c3f8c9db0b93 0xc5c3d483990556 0x11343ee481b86a6))))) (q (q (q (q (w 0x215e18783170dda 0x127a0c0c90d0301 0x8a414447bb8f76 0x21be0f4820c90db) (w 0x942446c3930a11 0x83c28348f18a62 0xcd4058837a91e7 0xc5418889f2866b)) (q (w 0xcd41ba830d0662 0xa8a198c2ab1362 0x62a1d6c3b1075a 0x2436238890b808e) (w 0x2415883430711 0x245616f82e30546 0x24961ef839507fd 0x24a621582c912c9))) (q (q (w 0xee44a5c3b70545 0x3b405588fe929f 0xd841db83d90cee 0x8d414749558726) (w 0xe5402f89a492df 0xc5415583350662 0x173c16e43318622 0xd9c17e877c92e3)) (q (w 0xb6c1e286408efb 0x12ac0b7850c8c83 0x123c23f8443130b 0x6560ca83d2933f) (w 0xadc22480210865 0xb7c48a82a30bde 0x8dc2864915891e 0x19dc23e84371343)))) (q (q (q (w 0x10141a9839d0732 0x145c37186e90806 0x1b941fd89fa88fb 0x269624182a29347) (w 0x23d42ff85cd0dc1 0x95c0d4830f080a 0x110c29c84ab0952 0x26be1c9848f08fe)) (q (w 0x9fa4d8c2350a19 0xb140c0425f84be 0xcc418641818936 0xcc615589270bb2) (w 0x11062e086150881 0x22482c2df1209 0x27f41eb89c58206 0x1b941fd8915056e))) (q (q (w 0x1b7421982a50816 0x8dc11681690cee 0x1bb418b844b0a1a 0x2456247899b133e) (w 0x19dc36e839d0bc9 0x93c0e78237045a 0xf7410789fb0786 0x141429789a30016)) (q (w 0x245440a84490a1a 0xb6c19845e58016 0x12243e384690b72 0x1b2437186e908fe) (w 0x17e423e47c78016 0x1ea419885d70c4a 0xc5c36486e30dd2 0x19dc20586dc8663)))))) (q (q (q (q (q (w 0x241223ec237045a 0x114c0ca82a30a7a 0x266c198850d05b6 0xaac18b847d0dde) (w 0x103c3e386ed0dca 0x1b942f286eb0dde 0x1bcc36f800b0dce 0x14e4124846e8663)) (q (w 0x245616f88db0906 0x934128809303cd 0x268e22c852d133f 0x4e402c806d0cb1) (w 0x14e41368055138f 0x5bc0ba89ed1346 0x14341198237045a 0x27f448a82a308a6))) (q (q (w 0xcc41fd8995117a 0x1b7c2f2840f0016 0x1bbc28786f30a26 0x126c37643318dce) (w 0x14324cac437089a 0x276c174899508fa 0x17c032847b0b9e 0x1b8c155830d066a)) (q (w 0x20c42f286eb0d92 0x17e442a85f31016 0x2c40a88570806 0x154495433587ba) (w 0x11bc0d4818900b2 0x265437684730942 0x10dc22682d705a2 0x5d44e3492b8016)))) (q (q (q (w 0x8cc02a823702de 0x1434295846f0312 0xfec320892b0a0a 0x20c442a83350dca) (w 0x215c20185f30bf2 0xf7440a83ef07e6 0x1b9c2f2840f0662 0x1bcc28986df0d5e)) (q (w 0xcc600586ef0a1e 0x141c47f852d0f91 0x10cc33b81690156 0x255415182c90772) (w 0xe4c241845b08ba 0x1c219ac44b091e 0xb8c3dc88b500aa 0x82436e45e585be))) (q (q (w 0xd241bb80910172 0x92412283d9065e 0x6a43bc85e508da 0x17cc2dd880b0502) (w 0x9b437084050bfe 0x232c280825704d6 0xc5c19a85330a72 0x26bc22586ed1252)) (q (w 0x1b940058393091e 0x241429e8914866b 0x19dc1dc894b0bcb 0x1f1c376831712fe) (w 0xcd4375840f0556 0xe4c00586ef0dca 0x1906247840e866b 0xeb43e3c5e50a7e))))) (q (q (q (q (w 0xcd6005833507f6 0x5240ff815b0db9 0x12fc375848f0866 0x169440583770556) (w 0x17fc2f980ab12fe 0xec41ff86770dca 0x215c16483b905a6 0xe4c19a83dd102a)) (q (w 0x144c37986df0662 0x2c37386af0a1e 0x11ec2e743318dde 0x1f260ed820c866b) (w 0x261245ac22d0a19 0x245623f8489089e 0x1b72495c4370fb9 0x8b411b8677015a))) (q (q (w 0x255601188d09297 0xb24494837f0551 0xdfe3cb840d091e 0xfec15482cb0711) (w 0x278417949858682 0xd1c26849958892 0x271e01b895a935f 0xf4a4e5c0a90259)) (q (w 0x229a4e7c30305f2 0xc5c47f49d787de 0xfec4e783ac93c3 0xbf415149cf8682) (w 0x27ae0ee824e93c7 0x2c1a083b10551 0xc5c4ed49f78662 0x1814244859b0dda)))) (q (q (q (w 0x106c204815108d2 0xdd42f485d70f66 0xb7c4da86eb0556 0xdc4e4832f05ca) (w 0x10dc16984b30552 0x1b9419883930dce 0x25fc35749c993ee 0xe4c15483b90cee)) (q (w 0x276c48385c893f3 0xffc49282e70a3e 0x175c42a85f70f52 0xcbc1ba85e9100a) (w 0x1b8c374831713f2 0x1bac15583930dce 0xcc400589c906fe 0x25ea2e4c9f70dca))) (q (q (w 0xde419782a90772 0x10124bdc39306ea 0x273425749f98726 0x17dc4fc830f0632) (w 0x1bb4244897b100a 0xdfc37582ab0b92 0x1b9419886e70016 0x2022e4c9c913ee)) (q (w 0x1724379497b924a 0x1bac155847c8b93 0xb4c42b850706fe 0x1b9c4fb86e5138e) (w 0xcc42e4800b09c2 0xeb44e789d686ff 0xa94155840688fb 0x172c1cc8586880f))))))) (q (q (q (q (q (q (w 0x1ba420389db0bba 0x17722e4c4b30dc6 0x12cc20385c907fa 0xdd41998a0087fb) (w 0x20c440585dd13b6 0x25b44a285f308ea 0xc5c36486e307fe 0x18943f4840288eb)) (q (w 0x5422e4c7f109b2 0x106c26c85bf8b7e 0x175441888ad0c3a 0x11d41cc83950b92) (w 0xc5c4ca86eb0556 0x12cc37186e9092a 0x261437284370de6 0x1fa440d897a88eb))) (q (q (w 0x187431288311016 0x1bac28f82ab0936 0x1bb44ca831708ea 0x10dc4c286e5089e) (w 0x12cc36486e30dd2 0x119c15744758de6 0x26443ea88ab09a2 0x279449f82a90712)) (q (w 0xaa64c9834107f6 0xa64199833505b9 0x2041ba80410026 0x17cc418880b0ef6) (w 0x4e18b83ff12da 0x4c1ce89a10ced 0x1b8c36484b3080e 0x144436f82a90dca)))) (q (q (q (w 0xdfc37384750de6 0x25b2157c00b0662 0x5bc25743359296 0x8dc33b45c98912) (w 0x17241878335073a 0x101c15786ed0a1a 0x144436f82a90dca 0x1b9c1bf84750de6)) (q (w 0x1baa154c00b0662 0x1fc416d890705e6 0x1ba42eb88550ef6 0xabe18b84950dc6) (w 0x83c10885610db9 0x6d413f81490a9a 0x6040a886e10842 0x187430289b1093e))) (q (q (w 0x171c2e08677115a 0xe641ce85d51062 0x16dc2f485dd07fa 0x1b8c3748317055e) (w 0x1b7c25984ef0d92 0xf7c28f85230a22 0x264c372840707c6 0x11d437982a907ba)) (q (w 0xcc400586e706fe 0xabe47b85dc8303 0x176c4d885bb134d 0xe641ce87f10cee) (w 0x83c2e4830f055e 0x101c0c086ed0a1a 0xf7c1f189930dca 0x11d415483dd0a46))))) (q (q (q (q (w 0x12cc37186e90de6 0xdfc373800b0662 0xaa627088bc8303 0x2c0c0833106fe) (w 0x6060e981f28017 0x74e0a885770a8d 0xa8a0f9c4810545 0x139c15142af86ca)) (q (w 0xcc61ce88dc85e7 0xcd640a899d0545 0x15321bfc6370801 0x12ec0fd43fd836a) (w 0x11d6099828a880f 0x10ca25dc2f71161 0x41448945c9886e 0xd14063838c8bbb))) (q (q (w 0x19de27184ca8c6f 0x1b261a3810307b5 0x11fc2c188cb0545 0x1ba60f082548dbf) (w 0x1012375c5c10c5d 0x250420246ed8736 0x206e22589a08de7 0x235442bc8d70941)) (q (w 0x13543fe48cb8642 0xa8c18184a891bb 0x250604b8348920f 0x121429984ff0951) (w 0x25b61b484ea9297 0x13324bdc8570809 0xbec0294985881a 0x8404880089323)))) (q (q (q (w 0x26760c48250932b 0x24e24d0c18304a1 0xf9c469493987ce 0x88438349a784ce) (w 0x27260c28254938f 0x224e6c1b70e05 0x103423849cf808e 0x279628886f493af)) (q (w 0x27a61d5822113d1 0x9fa4fbc467034d 0x20ea4fcc2590436 0x6ac0a3483b8646) (w 0x2806080825093ff 0x28161b483610995 0x2812504c18504a1 0x2541e94a0b881a))) (q (q (w 0x1bac4db4a0d87ae 0x26de118828e8dd7 0x10e42f84a0f838a 0x1eac20f45f18362) (w 0x1e443d147ab89fa 0xffc4a285f70a32 0x121c4d949458872 0x24a416982a29367)) (q (w 0x2846206848f1416 0x284e00487d5135d 0x137a50ac5f30801 0x165c31781410a22) (w 0xba424d459783d6 0x18442ec8313061a 0x1d42174c77f0c3a 0x1444287871103ba)))))) (q (q (q (q (q (w 0x285e40a83d48c5f 0x10d421b81490a85 0xbd4194442b8856 0xa8c1b383d49433) (w 0x287610182549437 0x278a400c8010505 0x278e1ed83d706c6 0xaea50fc1e309a1)) (q (w 0xaee1c8838d0592 0xd042684a218686 0x28961a08a1e9447 0x82a50dc8e71435) (w 0x8544004a2782c2 0x28a60c584709003 0x974515c3f30d39 0x28be15882a2945b))) (q (q (w 0x21bc0b481e90411 0x15ee2bd854690df 0x6724c5c1b11315 0x1fec0fc458d8b1a) (w 0x11844ba4a318b62 0x28ce2448a2892eb 0x11ba51ac52f09d5 0x28de16f83d70606)) (q (w 0xe441c682b11435 0xac6158838e9473 0x25e41a4836307ad 0x28f61b183489477) (w 0x285a51fc14b0e99 0x191e14f83eb0c8e 0x67250bc4430859 0x214c0f94a418292)))) (q (q (q (w 0xf14122846e83e7 0x223a521c5330a6a 0x14f41eb488f8a62 0xf2c29f4a4588e2) (w 0x91c5224a4788ae 0x14da447c88f0a6e 0x1164122853f077e 0x78c5218a47111e)) (q (w 0x138426684cb012e 0x11ac17c847088b3 0x197402c86b285f3 0x16c0348654911f) (w 0xdc522c0711487 0x28141518469060e 0x291e169817302f2 0x2c52188e107ad))) (q (q (w 0x5cc0bc8a050546 0xb7c523853d05a6 0x281415181850496 0x132c04b82d303c6) (w 0xc5c2924a47899a 0x28fe51f86fc8a4b 0xa8c17c853d146d 0x4ea524ca0505a6)) (q (w 0x2e41bb4a4b80e2 0x11bc1838a4a949b 0x25c0f182df0202 0x290a525c4cd0996) (w 0x11bc183803700ee 0x292c17c849105be 0x25c0f182470512 0x291c5248503099a))))) (q (q (q (q (w 0x2814151817902e6 0xeea01bc2d30996 0x292614e8a47846e 0x1ae2013c0cf004d) (w 0x292e37280cf80d2 0x1a1405688030661 0xcc63a1874d0e02 0xb8c0048169004d)) (q (w 0x227c0054027812e 0x24941f187f0913f 0x1bf438483170026 0x1b2c37c86ff0e06) (w 0x16942eb85f3113e 0xdd42f685e91016 0x168a527c3930556 0x1cfc44f831713a6))) (q (q (w 0xcc452786fb0e8a 0xb5401384270922 0x291c15e82c90772 0x116425983411492) (w 0x28141c9832f039e 0x132c01b8507041e 0x3cc3524027899a 0x1d5201bc7170d82)) (q (w 0x24a215ec7110a22 0x27ec247837d0896 0xbfc19343318996 0x132c29e83cb08d2) (w 0x92c0f1437d859e 0xb7c17f89e308de 0x132c1678097064e 0xcc4013837d099a)))) (q (q (q (w 0x214c0b78506804f 0x12244ea82a308a6 0x9e45e8a05004e 0x11aa198c3410995) (w 0x1ad21bec2f9090e 0x1eec3bd442780d2 0x11c423582db08e6 0x10fc2c547bb862e)) (q (w 0x14d41b684e8913f 0x177c27649d38a72 0x12440d144ed899a 0x291e24681a093c7) (w 0xae21bfc37f09f5 0x103421a4a498982 0x1c9c1558720949f 0x294e206842c94a3))) (q (q (w 0x29560b781690341 0x12aa52bc77f0839 0xd1415d4a5988fe 0x297618c840494b7) (w 0x14d252fc48f0865 0x12443df4a6189c2 0x29960c2847094c7 0x40c1ed8097049d)) (q (w 0x29a60c28a5494cf 0x291a535c233051d 0x24fc0654a47830a 0x5540d24a6d871a) (w 0x29c613a825094df 0x29ce0dd8155033d 0xc9a53aca3104f9 0x128e17f82d10946)))))))) (q (q (q (q (q (q (q (w 0x260c29e80210349 0x14e253bc20b040e 0x5b42834a79902a 0xb8c07f83d694f7) (w 0xcac14e832c94fb 0xcb618b84028657 0x103a53fc4390939 0x20441864a81898a)) (q (w 0x9b4500481186ea 0x2a0e13582889403 0x2154140889d093d 0x10142ff85f90b76) (w 0x2a161f98136913b 0x2a0a543c77d0fb9 0x102c3394a898466 0x2a360e38a829517))) (q (q (w 0x14d2547c5130d85 0x13fc43f4a9188fe 0x2a4e48a844d102a 0x2a1e5498a871229) (w 0x95c35d87f90809 0xb3c187839314f2 0x6a40e384a70d6a 0x23cc13f44a78fba)) (q (w 0x1fe620285ff0b76 0x1fe435a82330a0d 0x1aec273853704ae 0x129c25584850546) (w 0x1f74167830f0726 0x2a1c54989150912 0x129e19282a2890b 0x1e5a3fcc10107a9)))) (q (q (q (w 0x28a2479c2d30592 0x56c0ab81e3000e 0x103424784d11262 0x2a1e225842c922b) (w 0x55c0f180071465 0x24c4223842d02b6 0x103424784711366 0x28e61fd8a389467)) (q (w 0x55c2608a938572 0x12c206848f0316 0x1404b8093011e 0x139441f81e2952b) (w 0xb7c151833f0996 0x103454a8009056a 0xc5c5454a958096 0x132c1b786bb01ce))) (q (q (w 0xb7c1518a11067e 0x1b0435c82a5081a 0x8c4b2844702ee 0x1ac415b82b5003e) (w 0x123c54a81dd0faa 0x221b7c04b081a 0x22545c2b7068a 0x177c32782b5068e)) (q (w 0x1034025836f09a2 0x2a56171800886df 0x6c43dd4a97868e 0x1abc14486bb0d6a) (w 0x1b040b4816702ae 0x132c48f847f0a5a 0xa7c15a84c1152e 0x123c1b7846b054a))))) (q (q (q (q (w 0x23c54947bb881a 0x22549c0050126 0x132c2728a930bce 0x177c23582e3067e) (w 0xdbc17c87bb0546 0x28ca1b7c40d091e 0x103415085df1372 0x179c4d2891e8bcf)) (q (w 0x26d420682b71516 0xcfc32445e786de 0xe7c2c346498542 0x276c1ba85cb072e) (w 0x126c30e88311016 0xcbc03886550636 0x120c360891f02e6 0xb944ea830705fe))) (q (q (w 0x10dc00f86490546 0x1adc35c89650572 0x11cc36282a50d7a 0x1034247836f136a) (w 0x22ac02385e6872f 0x123c1b78471072e 0x14443634397881a 0x1abc0b38a44873f)) (q (w 0xdbc23881870086 0xe5c26082cd058e 0xf62166c40d091e 0x134448f80930a56) (w 0x17422c3c3470996 0x161c00445d18742 0xe5c14f82b5059a 0xb36206836f136a)))) (q (q (q (w 0x123c1b7c2c912ad 0x25921cbc2cd081a 0x2a2c1cb85878896 0xe5e166840d091e) (w 0x112c21680251229 0xb7c166840d091e 0x138c24782a305f2 0x1aca2f3c40d059a)) (q (w 0x179c15a87d50a22 0x1b1c206839709a2 0x2415a8586872f 0x132c2668a8b012e) (w 0xb34206848f072e 0x123c4af8458856b 0x257c1664397881a 0xa8a2c3c40d091e))) (q (q (w 0x78c49882f906de 0xc206848f09c6 0xb341cb82b5000e 0x10342c380270b0e) (w 0x5ac522436f859a 0x10c42c86af02ce 0x2a5c2384587830e 0xe5c15a8003091e)) (q (w 0x10341b784d1059a 0x12c2c389b48bcf 0xad42f3844b085a 0x123c20682cd072e) (w 0xa8c42989568b0f 0x10b40b385870902 0x179c02589b50896 0xe5c15a836f0bbe)))))) (q (q (q (q (q (w 0xad6206848f059a 0x259a166c3dd0a71 0xad43cb840d091e 0xdbe1cf86b2856b) (w 0xe4c1cd850d0d89 0x161e114850c872f 0x177e1cd83a10d05 0x177c345839d0ea5)) (q (w 0x1cfc1d586808bcf 0x1eee1d586728c93 0x25c0f448538d76 0x19243a44915898e) (w 0xb2c49a45e78bce 0xe743a849318712 0x23c0f4495f8d12 0x14fa4b2c20b040e))) (q (q (w 0x61c0d149678922 0x28ce1838052934b 0x1afc545c2b50d85 0x141c1b481f29527) (w 0x5b40d241f38a1a 0xaac47c4a9782e6 0x120416f846c9533 0x2a7618b84049537)) (q (w 0xeea3fac25d0fe9 0x28d254fc29d0542 0x1144c84a3586da 0x1dd61fd87749323) (w 0x20aa4eac48913a9 0x4d4507482b8922 0x177e2ef86489543 0x165a324c4e51301)))) (q (q (q (w 0x122452c45978972 0x269624889a49303 0x26624bfc39d12fd 0xfbc2f24999882a) (w 0x26ce24789b28bcb 0x258a3e3c3ef0f8d 0x53a4b1c797081a 0xc6433840198032)) (q (w 0x296618c8652829f 0x692551c2ab083d 0x14443a54aa58292 0x2aa61558766954f) (w 0x1dca41ec2a51079 0x62a555c7670872 0x2ab623584690096 0x1b1218dc31b0cc9))) (q (q (w 0x2abe21b84390a0e 0x2ac63b184390edd 0x68a524ca490869 0xd941c64ab3830a) (w 0x2ade04680ca956b 0xeea55cc30700a9 0x2341274abb8706 0x2afe0628208957b)) (q (w 0x1582560c3e70d75 0xd942754ac382ce 0x2b160c289e286cb 0x11ea563c341127d) (w 0xf5a078c0f101de 0x249c1bd4ac98202 0x2b3608282549597 0x2b3e42887c50011))))) (q (q (q (q (w 0x2b4624681c30345 0x1906236864108dd 0x824569c08d04a9 0x1584010820895ab) (w 0xfec1c84ad783ba 0xe4416488b095b3 0xb241de48b1871a 0x2b6e0828008877b)) (q (w 0x142256ec3210f41 0x1a3a56fc4e706ce 0xb3c2864ae187e6 0x7742754ae385a2) (w 0x2b560ed8ad489d7 0x1952572c49108e1 0x5841034ae78366 0x22de45b87a295d3))) (q (q (w 0xf62524c15b1491 0x13441fc8aeb88ce 0x3341dd8091053a 0x24ca1c1c0e10706) (w 0x14fc0c48933932a 0x141c1b4896d0706 0x56413582690b0e 0xa3c124820902da)) (q (w 0x1b0a1c1c22502ce 0x6244998aed8a1e 0x22da499c2090d8e 0x133c429843909a6) (w 0x12ac4ca80bd0d82 0x102422e89130012 0x24cc28786c309da 0x9ac36383830d8a)))) (q (q (q (w 0x5b40b381590292 0x894104815b0d7e 0x23456d43838492 0x894104838304aa) (w 0xe0e112820702b2 0xe0e1c1826b107d 0x107435c84090661 0x214e26984f10736)) (q (w 0x8e435787cf0345 0xaac21048b7838e 0x24ce15a86bf0812 0x214c040c2ab0101) (w 0x24cc01386c509b6 0x22dc0a589ed0d72 0x134c36182b50d7e 0x12ac23985290a1e))) (q (q (w 0x1ac412b86ad0d6e 0x202c41881c70706 0x17d432585f30efe 0x1aec1f3830f0806) (w 0x9a4347826b0d8e 0x13dc26d808090a7 0x143c4f686b90736 0x113c22386c50d7e)) (q (w 0x202c3c88853086e 0x100c2f985f71062 0xf9c35686b7061e 0x9a4347826b0d8e) (w 0xc6404048538d76 0x86433981350caa 0x1e4429484fd09b6 0x17dc418880b0c96))))))) (q (q (q (q (q (w 0xe6c20085f30bea 0x1ab435b89ed0d72 0xa3c362850f0d7e 0x5dc227844708e6) (w 0x214c25784ad086e 0xf9c1c186b104ae 0x9a4347826b0d8e 0x214e24486bb038e)) (q (w 0xa9415587750d71 0x22de2868437083e 0x10244cc843b0839 0x91c0888a230132) (w 0xec43398a1b01da 0x20435c8341076a 0x1b0c12b86ad0d6e 0x84c0c040998726))) (q (q (w 0x19cc2a585450136 0x4fc49181350b12 0x67401f8a4300ce 0x8e435e86ad0d6e) (w 0x444042833880cf 0x181404d85bd06be 0x4d40a882ab0ce6 0x29ac32a841d083e)) (q (w 0x19c0d481b3092e 0x14f428c84770132 0x164c2fb85f5062e 0x202c41885ff0ace) (w 0x1dfc11988b70726 0x1abc0a5832d0be6 0x1b0428786c30922 0x9a434783e710a6)))) (q (q (q (w 0x9ac36382570d76 0x2aba033c3830d62 0x19c292852909a6 0x1b0c11988b70726) (w 0x1244357814b0a1e 0x17d432585f30efe 0x95c1c186b1065a 0x1b1c1f388530d82)) (q (w 0x1aec134868f04d6 0xe9c1d185be80cf 0x10e44a284d9083a 0x1dfc42a80670d8a) (w 0xc5c19685f30bf2 0x143c24886af0296 0x1aec1f386bd0d6e 0x9a4347826b0d8e))) (q (q (w 0xe0c35888530d82 0x26c421b84d880cf 0xe6436286730fe2 0xe4c1cd839d072a) (w 0x27b435c82ab0026 0x17e4287883110aa 0x1adc18b832d0be6 0x1aec1f386bd0d5a)) (q (w 0x9a4347826b0d8e 0x1afc03388530d82 0x2662878a8a80cf 0x19e13586c700ce) (w 0x26e283896d0a19 0x8641d080ad0a85 0x84e0eb81fa8303 0x22aa134c3fb0571))))) (q (q (w 0x82a025c0470096 0x283219cc22b02a6 0x23d425887b90a7a 0x1434297852d09ce) (w 0x71c4a4844f0a0e 0xe0e270850686bf 0xed444c853d1105 0x12c45718a190a1a)) (w 0xd7c283852d11ea 0x113c53581370706 0xd7e4a4826f038e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(5,1425454),(9,2312474498585014647201034555375650),(12,1324097326733967399),(19,1121530463943147702),(27,1080966175620202523),(37,133605092581515),(38,1819510327638024198),(51,106115557187614),(64,56831271426894235268499945912483201058),(76,15503171614),(77,1135044011537268920),(103,14362001455),(120,123615100178952994481725446),(126,103366643654795),(158,12618099930801560543254),(159,1342104577746755594),(160,11289920815357093109778),(163,1819509228529090594),(167,1134986279256858705),(168,23757471843),(191,1342097980676988938),(192,4464580488031405129753),(202,8929224051753341321418),(233,4206308063197830414370),(236,1783487032405360684),(249,75264524673641213142171824),(265,11437499272096421175318),(271,1540347076943732806),(303,1441220604597854264),(306,123617277192009961460629538),(308,122608969900166),(333,14794739153262386675778),(340,139104933011672),(343,134704336044232),(344,8523395679932774949014),(346,16309346334),(349,8486502191235264069766),(350,16912957536),(358,139104060145757),(366,181424519471114),(372,1616854395612930118),(377,1139547611365736648),(380,130857051988138),(389,8781690634857973473415),(397,79172421288017),(405,16107839632),(406,193521630584924),(408,134156727894231),(410,1139547610761756872),(411,1522279351851835410),(412,100617059246230),(431,9335174030108353036432),(434,138554908754131),(439,16912957470),(446,1135039063466459306),(447,4464634536726975152184),(449,1139547611231748280),(453,9335137990867450216649),(459,8560117965864955469854),(463,16911917086),(470,136903762043084),(471,119311441690777),(478,1117012018828206232),(500,307039356319737415769300418588),(502,14832697501),(506,139103053611165),(510,123616834470152191827386402),(515,93696068076206599713513494),(517,3579060207452397428761),(520,136355885244595),(531,12885426223),(533,4827785482278861670450123736801302),(542,931039717331005828323848421448),(543,14942159955973048975366),(544,487304290122605574901487301315249060757570),(552,202866405605456),(554,15906660574),(556,1139547611231699126),(570,869298094524833937),(572,238054401105946),(573,15089733908562725388294),(574,1139547611231625431),(578,139104932995102),(593,15906709713),(595,1085484072456257681),(605,121510599155912),(608,1071983720075436198),(619,13872496542212319518776),(623,13724936101522781667380),(629,9298262511619103187123),(630,1135043461848514738),(634,124523824041332732282282032),(650,222109671243834),(658,508966138500882520),(672,14351864145614343323654),(674,14647012050793696149510),(675,1747451634491162658),(676,1769969632628015138),(677,1787984031137497122),(678,1842027226665943074),(679,3449143),(680,1445717610041311280),(681,3514655),(682,3547451),(684,3449113),(685,3514649),(686,3547417),(688,1094477526137757862),(689,3350811),(690,3416349),(691,3547421),(692,3383583),(696,1116998272918749241),(697,3547423),(698,217711624732730),(699,3187043),(700,3186983),(701,1346631267655188514),(702,1139547611231617208),(703,3252579),(705,139104395927753),(706,3350823),(707,1121523865061171383),(710,1445681871819456550),(713,3547439),(715,1819518576525467666),(716,3350835),(717,3318091),(718,2892087),(719,1400645875545751590),(722,3547447),(724,3383611),(725,3416379),(726,13872496542762075086873),(727,1139516821147566234),(733,3547457),(736,14942313105852063088706),(737,1441187618846343197),(738,14161469587),(739,15052993570294320398402),(740,1071983718196101225),(742,238048629981232),(744,4464634531228745654297),(745,133605831188693),(747,3481935),(748,3514703),(750,133603213631627),(751,117657945710681),(753,16175128798),(754,139103389196475),(755,136353804386393),(757,869297544366366874),(759,8523395679932774531207),(760,36574175471422335386845231),(765,122060556353741),(766,596759038729620380977033912376),(768,8929066404872709161106),(769,1040432130444902538),(772,2941281),(774,1139543212379734217),(775,16175169744),(779,8892402627248079315142),(780,133605092442251),(781,1139540462862344379),(783,3088753),(784,103674724075314193145274424),(785,3579082725447916797974),(788,3579082729849721864214),(791,100617327452256),(793,3247018815222519644185),(795,8966117537701804040339),(796,8523395679382683443335),(800,133056746307754),(801,238048629981240),(802,1974487),(803,1139532765811146906),(804,139104530301141),(805,3416445),(806,34758794281953104282992662),(807,14228742344),(827,1121529913046376658),(849,1035930179346415643),(868,1094496768799236243),(879,139104395927756),(884,1094477525197996179),(885,511805285337479959051515661745160391819330),(886,1585333595798167632),(889,4464634540575601393744),(954,133605160050886),(955,138554573168861),(956,864786795631353905),(957,1504264404458881094),(958,14832836817),(959,3383655),(960,2941249),(961,1445712111812001830),(962,2629919),(963,999914580024598730),(964,1117019159009239136),(965,3088695),(966,1117024659184681049),(967,102816283074587),(968,3449209),(969,3088705),(970,1292599621294161976),(971,133606233923782),(972,8781690611216795689130),(973,3383599),(974,9298240007917235052746),(975,36574175471427284195803161),(976,4464634536726706651192),(977,13872496542763753201752),(978,2892063),(979,941305654340567110),(980,12322934004627232448586),(981,36573843430029008950460454),(982,1585335794821431325),(983,8855473062466563088465),(984,1080943081916342302),(985,3481959),(986,100617260687510),(987,12282380438),(988,119311240405195),(989,684613670324084766),(990,29319845722916825340444701),(991,130854434496678),(992,37480722248663320767070242),(993,11142297321521979711530),(994,828762948495417479),(995,1139543761531543739),(996,842273746773524627),(997,1094478076094898346),(998,1441214007528063023),(999,94012136865822),(1000,828762948696744083),(1001,8191322754810400415879),(1002,1094477525801844870),(1003,11437526296992653131814),(1004,999917328803635350),(1005,3023207),(1006,139104396050640),(1007,8781695141208057634991),(1008,1121523864993988761),(1009,1139547611231568050),(1010,1139543212849643722),(1011,1121530463808848073),(1012,3514721),(1013,2892097),(1014,176478126571600),(1015,132504104665248),(1016,826974172487537723501651214402),(1017,10537361542),(1018,29319845686888028321480733),(1019,247613398103517356856889933858),(1020,999920077649698973),(1021,3383607),(1022,4464634531777360658488),(1023,2629943),(1024,2398324453952576495638),(1025,1544765462205054998),(1026,3449175),(1027,3247018815222519644182),(1028,3247018808625449877526),(1029,3383639),(1030,3088727),(1031,1292563883072307222),(1032,3247018815225808371782),(1033,9150548936445525671993),(1034,16980353224),(1035,1117010367546597430),(1036,2892119),(1037,136904701575321),(1038,103366643761291),(1039,136903694680231),(1040,1139516821147631770),(1041,103366643826827),(1042,842269349062525062),(1043,999917878961684627),(1044,1071959527463968934),(1045,129755929600175),(1046,1085473625686343855),(1047,133606502359210),(1048,3383631),(1049,2892111),(1050,1540350375411367958),(1051,9298280537558256320614),(1052,1139547611231748312),(1053,9335137999662871871633),(1054,1044962119425318983),(1055,138550747488286),(1056,1134992872366907451),(1057,8486340029205837258813),(1058,1071959527396786315),(1059,1004405532986228875),(1060,7563885732483294199948),(1061,1071959527463968907),(1062,130854837149862),(1063,130854837215407),(1064,842274297670213779),(1066,3481969),(1067,1589832797848731696),(1068,138554573168849),(1069,842261651407437968),(1070,8781713142958827372574),(1071,2028448957264014187361744988487686),(1072,247607957051759257103510880262),(1073,1693481561117065272),(1074,13872496542762679066649),(1075,1135043453391888414),(1076,1135028616293875868),(1077,1116976274834137143),(1078,1121502422705299632),(1079,1089973376687194258),(1080,13208332681418425950255),(1081,31435871654542306642804758),(1082,130857051578507),(1083,1441218405574565936),(1084,13872496541113814548536),(1085,1139543212849643690),(1086,851278747542053002),(1087,139104597450972),(1088,864757652734271518),(1089,1139532765609935048),(1090,999917328333758611),(1091,136355885498585),(1092,1445686270402904086),(1093,2398346976349900914710),(1094,136905573728345),(1095,12483428410),(1096,139102986403957),(1097,139100838338653),(1098,999920077649698963),(1099,15973343402),(1100,1103514963975757970),(1101,936844939492425864),(1102,626464154967882281909660164144),(1103,11031450212346624032774),(1104,11437373169657520209951),(1105,1139544860908855483),(1106,1080943079768596527),(1107,1139547611231781084),(1108,9150449786876590481433),(1109,133605092835482),(1110,3449191),(1111,999917328870465671),(1112,8191349782456284315798),(1113,139104395952316),(1114,136904768684215),(1115,886440332726693785998234796062),(1116,13872496542762007986201),(1117,136903694680169),(1118,16712106200),(1119,122059885076619),(1120,1896046233139953686),(1121,136355885326525),(1122,12953551008),(1123,1094477526070509718),(1124,1094477526070542490),(1125,4169432588351825117201),(1126,999920078119674058),(1127,1103503417627091100),(1128,119311374540934),(1129,3579082729848245289008),(1130,1585329197751664657),(1131,3023201),(1132,1094496769738989718),(1133,139103120760986),(1134,37783396492985339442855992),(1135,1585320401323089945),(1136,995408229403074696),(1137,1139543211641413819),(1138,8892402629995448893585),(1139,122059885224090),(1140,1288077324264357913),(1141,1094498968359362743),(1142,134156727935186),(1143,1441220604597829661),(1144,9335119975917305544858),(1145,133606166700233),(1147,188572754444368),(1148,3579064714900986707990),(1149,869298094524833945),(1150,7626978365444732941555844298317849),(1151,3579064711049407315990),(1152,1288061931101593622),(1153,3579060201952221806617),(1154,139104194674893),(1155,72846562326917117336223944),(1156,130857051701387),(1157,102266259726491),(1158,8781668103664690380955),(1159,436897547735875654),(1160,85222285721734),(1161,1094477526070411403),(1162,134704335896755),(1163,113650833522998796316319800),(1164,12282175623),(1165,1657386792527921249),(1166,3247018808627060531226),(1167,9298276039463033012434),(1168,193520556769353),(1169,106115221422225),(1170,12987070831177098764368),(1171,3514711),(1172,8781695141208057913558),(1173,139104395853929),(1174,193528878342232),(1175,1139516820946133145),(1176,8597218688323234226386),(1178,8486502191785355919560),(1179,194065882890262),(1180,4612122915974116999197),(1181,869295894964674705),(1182,1117010367009726510),(1183,999917878962176135),(1184,1089988771796639923),(1185,15906619595),(1186,309521583996816496009782427728),(1187,1288077325875011610),(1188,132504104698040),(1189,626472924403076050965243756749),(1190,1657386792527863856),(1191,136903761952921),(1192,13208413754460270772294),(1193,100617193570454),(1194,119311374540951),(1195,1121527164602958040),(1196,1121529913851830488),(1197,1139547611231781064),(1198,1071984270166999223),(1199,1089954680358510679),(1200,119989577382464785461379138),(1201,8966189604093008986312),(1202,1089973376754573478),(1203,1818799),(1204,130857387704518),(1205,1121528814340243664),(1206,138554908754137),(1207,1121502421899804825),(1208,224305472954378),(1209,1974494),(1210,8818566106408933826770),(1211,102816283967515),(1212,999914579554689163),(1213,4169432588351825379376),(1214,207262304403512),(1215,3579060207452397232153),(1216,139104396050608),(1217,98416425255046),(1218,134156727935154),(1219,4464580488581832212536),(1220,4464634531777360658457),(1221,11806425149669825175577),(1222,101167352135815),(1223,116560246309013),(1224,13624279181),(1225,133605428494551),(1227,968358042658816138),(1229,139104932790485),(1230,103366643630219),(1231,1089974476467519658),(1232,846779546028163211),(1233,76473598085223930349969590),(1234,11812593803),(1235,4612122915974116933661),(1236,1085498367919333575),(1237,1085498367919333552),(1238,8892402627796627103889),(1239,133605830836371),(1240,1121523865061171353),(1241,9298253519815964197066),(1242,133606502359242),(1243,106114684551321),(1244,1139544311555875029),(1245,127005942538390),(1246,183624683593798),(1247,120960373448843),(1248,1012735900393173226457181380626),(1249,103375628089503363965288518),(1250,102814740201606),(1251,9150404751430072582169),(1252,102816284008602),(1253,1288059732078313497),(1254,8855256846250518388753),(1255,94018647244934),(1256,1067477921022230682),(1257,1139547061408858300),(1258,16175087821),(1259,1094505566838538410),(1260,1085473625417711761),(1261,1504383700329660486),(1262,7674768884197953249416),(1263,500916249596007452038377671161135122415682),(1264,4169401058202805813270),(1265,11812593834),(1266,102266796220470),(1267,176478126571608),(1268,4464548965583463874585),(1269,1094478076094898330),(1270,1949911),(1271,1094492920508293259),(1272,8966117537701804040345),(1273,2028448957264014187361745860968454),(1274,534854176828931903333271257224),(1275,1071981519508463782),(1276,1441187618846318617),(1277,1892574),(1278,122060556165259),(1279,122105197422654854925770786),(1280,139100771664029),(1281,826968127563246703680042491922),(1282,133605831155925),(1283,100617260572822),(1284,103366643802266),(1285,133606166700245),(1286,122060556288147),(1287,106113610752145),(1288,1094501717608415436),(1289,1094498966815457414),(1290,226505905635416),(1291,9187564047074940698790),(1292,114912589840528),(1293,999918428382363802),(1294,6899906535768877908119),(1295,8966135548799832473746),(1296,8486502191231237513350),(1297,133605831139506),(1298,8966135551548611543186),(1299,1040432681274695830),(1300,8781668103664690380938),(1301,1139532216121606172),(1302,76472712515323478541836347),(1303,1040449725651321031),(1304,1445686270402904102),(1305,130301792723082),(1306,134706416558269),(1307,1017935575335125146),(1308,1040449725516693654),(1309,599230082293228958457462407307),(1310,1089992620221554834),(1311,1035927976296177703),(1312,1360178899908419626),(1313,1179695),(1314,936845488912662575),(1315,1085470326346080422),(1316,8781690634858845888646),(1317,14362722390),(1318,12617969311018801094687),(1319,1094505566838505638),(1320,1035945574924869696),(1321,1094505566905884838),(1322,130854300278954),(1323,1860043827621675046),(1324,702640713217220636),(1325,73450730043779953600913542),(1326,193520556769297),(1327,127558852591782),(1328,1139547611231781052),(1329,12550791334),(1330,1071980969685639343),(1331,999910180568653971),(1332,130854434578607),(1333,136902151110816),(1334,67103352950441142543122578),(1335,130853696299143),(1336,9298023807093816131738),(1337,96218677125255),(1338,19647258430258388293517350),(1339,67404403669590202182320266),(1340,139104060244156),(1341,136905573728423),(1342,122060555919499),(1343,13577348635934797389872),(1344,134705611301043),(1345,1139516821147680944),(1346,1139532212565377168),(1347,1121527164602957990),(1348,1139547607875936432),(1349,15503081502),(1350,1139543209829425336),(1351,16240828446),(1352,139104597450940),(1353,7651246110),(1354,13624295558),(1355,15973818543),(1356,3800466176732373319702),(1357,132507124736170),(1358,193521630584920),(1359,119311374590104),(1360,12953264273),(1361,1612345848116207654),(1362,130853696299047),(1363,138552827101243),(1364,1135033558256771143),(1365,9298276032309361516649),(1366,1071986468854382766),(1367,9002839832431151603742),(1368,9150675058121249792105),(1369,130854434504879),(1370,9039904513996642492566),(1371,819740354534367366),(1372,130302598029450),(1373,8228225254555254980759),(1374,846779546229465235),(1375,968375087236792473),(1376,68725718106141),(1377,1094477526137757873),(1378,12550799535),(1379,1094496769738989703),(1380,999920077112828061),(1381,1932092074401251350),(1382,102816283967627),(1383,6899911046515867721866),(1384,132502896590993),(1385,842270998262898835),(1386,842274297670353043),(1387,1094477526137757831),(1388,118211594469526),(1389,102814740267142),(1390,36574286196927723263688721),(1391,1139547609755197624),(1392,139103052218396),(1393,136903225057464),(1394,124258371362986),(1395,648580472037040158),(1396,1040432681274720431),(1397,1022438075786420378),(1398,16241369118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569485,get4 s2569485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8c21dc3230545 0x252429684e70962 0x141a23bc44f038e 0xd7e1af8477089e) (w 0x14d223bc48910f5 0x2a4340449784d6 0x52c43944b18172 0x1acc055870e89b3)) (q (w 0x2ac37d45198cf6 0xf52258c4b10cf2 0xfec1a088e71162 0xb2c16987748a87) (w 0xb1c16787748597 0x1dd421189308b13 0xb2c15184bb0ba6 0xfec1ea88e71156))) (q (q (w 0x1e544e542cb8682 0x16f605c81fc8847 0x9f22dfc0f31395 0x12d420e45f58b1a) (w 0x1a435d479589f2 0x21ce0d8828090a7 0x1d4243dc21504fd 0x24ce3aa88f58a1e)) (q (w 0x1ca22ccc5990c61 0x1ba3bcc8a50ef2 0x242a452c07302e2 0x11a423785e50922) (w 0x25260ee84ce9217 0x122423f81cb0959 0x1bec258864c8397 0x26561ef85c08c9b)))) (q (q (q (w 0x9924ccc22104fd 0x1e4c13e426184c2 0x614500426589fa 0x144c12d81d28f27) (w 0xc744ef840283a7 0xe8c1d385c715df 0x181457785c095e3 0xe8c1d384b502a2)) (q (w 0x21543f484fd09f2 0x16d42db85b90f22 0x87412c843904fe 0x2bbe1fe8630896b) (w 0x13e41d181f109be 0x4fa579c27f09fa 0xf7c2e34af5807e 0x2bd40ce4af787c6))) (q (q (w 0x24861d3892095eb 0x1f7a4cac3e31329 0x2a5c21647df82e6 0x127c28f840295f3) (w 0x16e43f485b710aa 0x20760c4881c95f7 0x107257ec3471129 0x6621c89510032)) (q (w 0x6427e858515e1 0x1dfc3c888550fd2 0x16c42da85b70b72 0x15e400c45858872) (w 0x96431a85470efe 0x6d42c2827f15e6 0x10122c2c4390362 0x1dfc3f4861d15e2))))) (q (q (q (q (w 0x151c2bc80190c22 0x6d42c2821d07fa 0x11ec57b41b58362 0x15e6288870e8a8f) (w 0x10342c2c157150d 0x152c0ec4a878922 0x152e0a481fe83b3 0x2bc60dc8131136d)) (q (w 0x2b7639f85e715b9 0x12c410a888910f5 0x1d12444c6fb0d02 0x204c0db8383089e) (w 0x1c8413f8281041e 0x111e223898095e7 0xd4c1d382f107d1 0x1d2420188d5093e))) (q (q (w 0xe0c42a87e90642 0x5bc2db85b90e8a 0x95c14081bd02e6 0x41c3a587410e62) (w 0x11cc1664aff8352 0x21543f4849f0806 0x253a166c5b70b72 0x142453085370606)) (q (w 0xa0c107881309c2 0x1d14580c321059a 0x1d2c0d48aff037a 0x218a581c7210af2) (w 0x1d24409886389a6 0x11fc45385330956 0x2c162bc874b091a 0xbc4162835307d1)))) (q (q (q (w 0x235424f84a10806 0x2c143a281b70642 0x16e43c888550fd2 0x46c57985b50b6e) (w 0x1d2c3a0873104ae 0xb1639081070af2 0xfcc2bc88b30e95 0xb14178c5790e96)) (q (w 0x1cfc09786631606 0x1d140db8b0086a7 0x198c58182c506a6 0x1d2c390812f0e7e) (w 0x8c06842c58af2 0x3ac249809f0866 0x10e41c9874301d2 0x1cfa1a9c4f90ffa))) (q (q (w 0x101439f43e98642 0xd4c1f484a109e2 0x16e43c888550fd2 0x204c57985b50b6e) (w 0x1d141c186630e92 0x5bc0dd816702e2 0x1c8412b81bd02e6 0xfa424f43538352)) (q (w 0x6ec2db866310aa 0x138423988130506 0x1c840d485370a72 0x6f43a283f307d3) (w 0xd4e2bc874b06a6 0x11fc2468a970955 0x294a278c5790e96 0x10e43a1849302ae)))))) (q (q (q (q (q (w 0x16d43c884f9086e 0x134c3a4881304fe 0x15e43a58533114e 0x26143a14af38e42) (w 0xc5c24d8439130b 0x204c13f85b710aa 0x253a24dc7210e92 0x1cfa580c8bd0906)) (q (w 0x11cc2968b010936 0x15e43a5825715e6 0xb141a984f10e8a 0xb162bc874b07e6) (w 0x1d0c0ab840d0981 0x18ec42a891a86a7 0xa8c1a9843909f2 0xd4e39f84730906))) (q (q (w 0x134c270874909ca 0x1d2c29b87450a72 0x138440984910af2 0xfcc2bc874b0a6e) (w 0x15e43a582c505e2 0xc7c1ab885e858b 0x234c05780b50072 0x1cfc48082cd063a)) (q (w 0x15a436887410e62 0x3cc08881130b62 0x97414085b30aca 0xb14138411187ba) (w 0x1d1408883e885e3 0x1bec0d482f1037a 0x1a7439085790e96 0x44638786b9058a)))) (q (q (q (w 0x22cc23f89ab1029 0x12441a94357891a 0x138427287491026 0xd4e29b853909a6) (w 0xd4c29f83bf099d 0x16e43f4832c87d3 0xfa4270881304fe 0x9741a983dd0e7e)) (q (w 0x1d1424887210d3a 0xb1408882f106ae 0x4462bc874b0e1e 0x1cfc0dd8aff0cc5) (w 0x13844328748858b 0xfcc162853709a6 0x1cfc14185b50f22 0x1bec0d482150e96))) (q (q (w 0x16c42b489ca85e3 0x1a7412e80f304f6 0x85435c81a905e2 0x5a41c1427b8df6) (w 0x124424d81a5152e 0x1d1457984730a5a 0x16d43c883f3160a 0x15e43a5825704fe)) (q (w 0x1d12178c7210e7e 0xfcc1a9c8b306a6 0x8542bc874b05e2 0xbc637d87210d02) (w 0xd5e2b482410259 0x4b42b6823b1181 0x9ec17843e9847a 0x15e439081110d02))))) (q (q (q (q (w 0x16c443d427b8e1e 0x3cc178c9cb0ad2 0x1a0413d869d04ba 0x1c8437d870f0222) (w 0xd5c2d841118d72 0x12c41f4888910f6 0x9ee37d8681042a 0x1c3c1f4c5130e8d)) (q (w 0xd4a260c1110937 0xfa4390874b058a 0x43c1ad809c858b 0x5fc0a2818f0226) (w 0x150421f85570b16 0x240405780b5007e 0xb1434e80f30486 0x16cc2b485a90aca))) (q (q (w 0x1b4439882810b62 0x1ae439081970df6 0x2760e781a901a6 0x1fec3eb84911549) (w 0x1d24409827f0b62 0x43e0e787210df6 0x43c2708b01114d 0x130404e874b0936)) (q (w 0x28ca04ec70f0af2 0x2240928129025e 0x245450f80070126 0x79429b8539098a) (w 0x27412b825d0d3a 0x15e43a5870f0982 0x4443a3409d8e42 0x1bec38781cf03ae)))) (q (q (q (w 0x1c8413d86b8821f 0x227a04ec70f013a 0x24040bf80af016a 0x90c089818f0076) (w 0x16cc2b485a90aca 0x253a01dc0f30b62 0xfa4270850907de 0x1c8413f820f1026)) (q (w 0x1cc41f9869d0076 0x1ae40cb86fb0da2 0xee3908a2d07ba 0xfcc34e825d1115) (w 0xec34084b1042a 0x1bec387810f013a 0x1ae439085790e96 0x276269887e8077))) (q (q (w 0x2602057c4e10a6d 0x224456e40b582ee 0x83c33180b50e8a 0x2bc414682890266) (w 0x1d242bc874b04de 0x21fc3a5410f8076 0xc5c3cf41118af2 0x15cc2df8a2a828b)) (q (w 0x1a042f384010bfe 0x5fe39f83dd0df6 0xa3c09a80590cc5 0x73c4c2418f8462) (w 0x13f40fd87450872 0x134c3c8854f0222 0x1934211856d0e8e 0x179c25882190b7e))))))) (q (q (q (q (q (q (w 0x1a74079818f0d02 0xec0dc86fb021e 0x43e35c87490e1e 0x5fa088c2310511) (w 0xec08781b9031e 0x1ae438785790e96 0x117453d81a0821f 0x1d1c22c88a709c2)) (q (w 0x8cc4b3853d0a26 0x15e43a5810f0372 0x20520bfc03b0e1e 0x1d1c2be838305a6) (w 0x43c0bf82330a26 0x1c3c2bc874b0076 0x43e553870e8077 0x256a01dc03b1495))) (q (q (w 0x5fe1dc894f0906 0x1f5a0c7c40d08b1 0x192421d41d78b3e 0x11fc24484ad1356) (w 0xa360e3898084f7 0x18e031805d087d 0x12b2162c09703c5 0x1ae21a9c47f0912)) (q (w 0xc8c25344238962 0x10ee0b081a48647 0x129e0a989a514ed 0x129a05ac1bd0169) (w 0x129e01d8973037a 0x129a260c3f30a71 0x29e205ac745016a 0x2d408744a79356)))) (q (q (q (w 0x13c6116803a816b 0xfa22a0c9d50669 0x2f40044557881a 0x74c2c080188af3) (w 0xa0410e825b0a92 0x1dfc31385bb0506 0x1d0418b84f50942 0xec0fa870f0da2)) (q (w 0x12d41fe40198872 0xc5c0da81510c0e 0x1cc43a180190a26 0x7d438786d10e82) (w 0x1f7a00cc7490076 0x1c3c00c843b0aae 0x145c01d86e50e7e 0x1b9405a810f0e42))) (q (q (w 0x2d60b983828033 0x6920dac70f07d2 0xec0da81d382a6 0xe4c45d41b589e2) (w 0x1b940da8018843b 0xf7443f4019821e 0x6d60bb895c821f 0x107a00cc0cf0031)) (q (w 0xd5426f44b58292 0x12ba278c4f909fa 0xa8a222c445064a 0xee428644f58c92) (w 0x292a2abc22f0892 0x11cc4ad45818922 0x622cfc5250b17 0x77c4d740198b02))))) (q (q (q (q (w 0x16a60a989648b03 0x65627384570329 0x9fa0f9c1f30955 0x1cbc38485bf842e) (w 0x193628d87fc8c77 0x297234ec1af10ed 0x2a368c5b90fd2 0x1bee55986e59486)) (q (w 0x9442ff82570b99 0x6a418c8185080a 0xa0a2e6c6f70202 0x1ad23a0c2170da2) (w 0x6a42e6874100b2 0x16436245cd8dca 0x1d022e6c5cd0e83 0x4ec37d85cd0736))) (q (q (w 0x1d0e05283388e83 0x2c0d18183159d 0x15c00547df9486 0x240b388449027) (w 0x81a422c7c510a2 0x21144098167107e 0x143c39547df8fbe 0x1d063ef87409027)) (q (w 0x13ec13f85270801 0x1e442d885f30a4f 0x149a422c56d0ad2 0x1fec3f485b10c6a) (w 0x2a942de45278b46 0x1ff426e814090ef 0x412b859511ba 0x540e78083049e)))) (q (q (q (w 0x16f40fd80ed007a 0x149c32a80b9128e 0x8e432d8217108a 0x197c33886570cc2) (w 0x143c33640018736 0x290c32c40838ac2 0x59c04144dd83a6 0x19bc000808389ba)) (q (w 0x2a26ec7410ce2 0x173437d45959566 0x15c559893c8b9b 0x17341cd86c502de) (w 0x173626e813b06e6 0x62e680010cdd 0x22e6c3190805 0x2aca000c4dd0456))) (q (q (w 0x42c13f44dd8376 0x1fa42d889470802 0x19662d187fb0aa6 0x1db23a0c275049d) (w 0x10dc24c81a9095e 0x1e442d884fd0506 0x23fc2b68569061e 0xc242024499825a)) (q (w 0x16e440587e906f2 0x93c12b863b0b62 0x7ec0e7849901da 0x1b1c10b80b90cb2) (w 0x231dc7090d56 0xd2c48f487b89ba 0x143c19b872b081a 0x5c07885e114a2)))))) (q (q (q (q (q (w 0x29341bc80ef065e 0x17cc2b9880b128e 0xf9c05c84010bfe 0x1cb434c86f70736) (w 0x1b3c38f86b50e5e 0x157c07c401786e6 0x85c49c40ef8a8a 0xe6c03486b10d1e)) (q (w 0x3b40e787408a8b 0x196424c855f83f6 0x151431d44998172 0x1a4362463b8736) (w 0x21ec005863b0cb3 0x18ee000812f002e 0x1d040ee850f0d4d 0x9d44ce800890f7))) (q (q (w 0x224642888899232 0x2244fc18914e1 0x103c23848bb9232 0x824105824b02ca) (w 0xf3c0048ad70182 0x22464288891020a 0x2242460c50f0edd 0x77440948dd825e)) (q (w 0x446e863a9027 0x1a4c0b788768c77 0x1a3c29385450d2a 0x149e107839b1272) (w 0x245a2a2c93910f5 0x17fc2fb85bb0f22 0xc542a34693841e 0x1a4c200840500be)))) (q (q (q (w 0x3b409680b70162 0x1a4434785270a8a 0x24e4422869b0d42 0x2522293c39b041e) (w 0x134c26a872b079a 0x1d042fb879109f6 0x5c1f388130802 0xe6c10785270d32)) (q (w 0xe6c1078498802f 0x1c2224cc6ab0e5e 0x5c36384990456 0x5bc43b893c802f) (w 0x83c1b9870700d2 0xbbc01c885e8933 0x4b408980b70162 0x23040ee874101da))) (q (q (w 0x15943f484030932 0xe641ca85690ff6 0x24e42d885b30b72 0x1b1447783e704ce) (w 0x1b6439687730d52 0x83c00b873b0eba 0x6000812f0c76 0xe633280590d75)) (q (w 0x157c4a344998002 0x23bc2d885690ff6 0x1aec37e85710172 0x149e3aa87230d3e) (w 0x15163aa862f0e81 0x214410480c115b5 0x151411587550c5e 0x424c812f0a4e))))) (q (q (q (q (w 0x3e42b185e08003 0xdea042c085066e 0x2a07cc291052a 0x2bec1404499830a) (w 0x15160d2800a8a4f 0x151e0d481490336 0x12ba24cca430931 0x225c005455f889e)) (q (w 0x9422b1c4991486 0x4bc2b145658932 0x202c10f83d88ac7 0x101448785f305b6) (w 0x2e44078946843f 0x1314227837c8b67 0x19c2317c5090a1a 0x5b4105463b80b2))) (q (q (w 0x8bc284850701c2 0x81c070881e8d27 0x138c4c748138412 0x27fa422c50901ce) (w 0x170444582810422 0x148c35086910d2a 0x100415f83e707be 0x20142d885f306f2)) (q (w 0x201c2b68569052a 0x1c0a43bc12d11fe 0x269c23681b10902 0xb9443b80b90d2a) (w 0x2c3178393129e 0x92c0e780ed14e6 0x1f5404981e7079e 0x4ec082809303ce)))) (q (q (q (w 0x93243bc0010ac6 0x1a4005487b84ea 0x21c248ac185112f 0x245443d49178556) (w 0x21de2b18877127b 0x14324aec03301cd 0x10041968393106e 0x13fc0118844930b)) (q (w 0x26be262842d086a 0x141c1c989e1106d 0x52c3b389af0a12 0x7fc0a481a70016) (w 0xa407681cf0496 0xe541558440935f 0xcb44c283150622 0x1cf427786230802))) (q (q (w 0x170428a44418ebe 0x1d7c39e82390732 0xc5c15588368a2b 0x143428a88ff06f2) (w 0x2aa40ae84328a2b 0xe4c27f8379054a 0x11041f083e50a2a 0x26bc26884cf0812)) (q (w 0x153c05c86ab0966 0x17cc2b688ad100a 0x57607689470ad2 0x240ae81e71279) (w 0x1c2408283cd0206 0x158c09d800110ee 0x1b020aec001046e 0xe4c4a780130902)))))))) (q (q (q (q (q (q (q (w 0x11c423684c50a12 0x12cc35b86ad0496 0x6ac17781d88883 0x100c19685290422) (w 0x192c47782810226 0x182c2dd85670fd2 0x52c21086130c22 0x1024269887b0f9e)) (q (w 0xaac22084d1099e 0x3b411c80990d7e 0x99c56086bd0d5a 0xf3457686c70d1e) (w 0x8dc089c6c7079e 0x158c000815d0d62 0x95c48a825082bb 0x2c0c28a7083b3))) (q (q (w 0x158c0ae82ef80d2 0x14a6229850c8a2b 0x182e4a785678546 0x138c26383d905be) (w 0x113c00986c0898f 0x131c28485070726 0x1b0c35b86ad0e82 0x26435f82ab0a1e)) (q (w 0x14540ae85630002 0x52c3df800a898f 0x2640fc86bf0292 0x1a3c47785b10ff6) (w 0x131c1078741039e 0x57628a815d0ac6 0x298a0fcc3e70d1d 0x57435844c78292)))) (q (q (q (w 0x5762b1851503f2 0x23e2325c1bb14dd 0xa9e1538399062a 0x5760ae85150d8d) (w 0x145611788511175 0x14523dfc0c10011 0x8bc4288889020a 0x214408288ba8a2b)) (q (w 0x158c28a815c906f 0x16432f415d8002 0x4bc2b1c6b50a2b 0x2014446837890ef) (w 0x15b41078a51098a 0x4b42d989d708e2 0xdcc076824b079e 0x1ad417781cf0172))) (q (q (w 0x2944438800a898b 0x103445681850e4e 0x13442b6887b0812 0x1d0407683cd025a) (w 0x2e4287872b098a 0xdcc37b88770d6a 0x5760ae872f0002 0x221e6c22f1025)) (q (w 0x1a4c44c8919137e 0xf340ee822f10a2 0x60ae800106e6 0x29cc3ea415d8072) (w 0x143c3a88a71020a 0x21ec1e6c755030a 0x1aec034800b030a 0x6000815d025e))))) (q (q (q (q (w 0x57612882850345 0x2e40ff81491099 0xe6c2004285839e 0x16ce1cd866e898b) (w 0x1bb22e6c5cd0802 0x1bb2426c6a914b2 0x21341f38773029e 0x8c441645cd8b9a)) (q (w 0xc6418b866a905b 0xe4c22789b0909b 0x21de2018401109a 0xa1443dc0590cb5) (w 0x18ba142c5ff0b4a 0x1a9c20281850726 0xa1443b83e714b2 0x8d42878a430016))) (q (q (w 0x12644bb42858c76 0x17fc2b9887b128e 0x164329462f90ee 0xa14317863b07ce) (w 0x572142c1350262 0x1f3c16d824d0882 0x20c402d830d0016 0xc6415584030be6)) (q (w 0x26428786bf0d86 0x1b1c03381f90caa 0x4c411c8235050a 0x5740054235826a) (w 0x251c521849901da 0x17342ff857310f6 0x2c41686c082bb 0x1afc18c805b128a)))) (q (q (q (w 0x7e432a80990736 0x57436380670d8a 0x57609a8131046a 0x143c0fcc0590cd9) (w 0x4d431d823583ba 0x89c409800102ba 0x2a142c00102ba 0x8d43388057109e)) (q (w 0x2c4128254846b 0x15cc0968a4301da 0x82405285cd0bfe 0x8d410480c10883) (w 0x214409a8131050a 0xa16000815d044e 0x93c12680c1139d 0xa14033883f0412))) (q (q (w 0x40ae822710a2 0x126602c8664850b 0x409a82850071 0xa1622584328003) (w 0x4ec08d81170ac9 0x16740fd45658002 0x4bc1e182ee8b3b 0x2a177c0010aca)) (q (w 0x14a226ec06909ba 0x4ec1f883ed129e 0x249c41a88b68acb 0x7fc2d085a30f66) (w 0x6a442e45a18556 0x253c4d380130606 0x29442283930efa 0x1f3c014814b0b42)))))) (q (q (q (q (q (w 0x784538889f0012 0x26436186bf0556 0x4bc089868f0a1e 0x41ee82390aca) (w 0x1ab435a86c7039e 0x44e17786b10d6e 0xa0c52181a90b29 0x17fc34785bb025e)) (q (w 0xe6c10b84011272 0x1ad435881130d8a 0x41ee82ef0d8e 0x46c08b824e8227) (w 0xbbc1e1874085df 0x44e00081130acb 0x1b0c2cac50f0d8d 0x173611b81128b43))) (q (q (w 0x2c20080570b65 0x7ec2d181a50fd2 0x273414145b38172 0x17fc00585bb148e) (w 0x196c40b84011486 0xdcc09785b30dee 0x73c107800107ba 0x44c2e6816f02d2)) (q (w 0x16cc26e813a8b67 0x4bc0b786fa89bb 0xe6c11b86c48b67 0x1ad42d9868f1272) (w 0x83c2b284dd0d8e 0x13aa089c0010226 0x44c34984dd86da 0x1f7c04145b38002)))) (q (q (q (w 0x19c2041c12f0226 0x4bc08980830fbe 0x44a041c1130456 0x1736041813b11ba) (w 0x173400b88c10ee5 0x16cc041811303ba 0x20fa00bc0010aca 0x5c0ae8135046a)) (q (w 0x19c40f84408107 0x81c12780e10182 0xf0c42880830412 0x4c409a815d044e) (w 0x1b9a00bc001002e 0x944332818500ae 0x1aec08d812f022e 0x1b9a02bc001002e))) (q (q (w 0x1aec09d83cd00d2 0x23d202bc057002e 0xf0c12788cf099e 0x1d5402b82ef077e) (w 0x1262000c001002e 0x5c35d8001026a 0x854056888a8003 0xd9c16983ba802f)) (q (w 0xa8a02bc5090a0e 0x724257408388a6 0x1ac208bc44f0227 0x271c33c411b80d2) (w 0x22a433e415d90d6 0x2b4339423590d6 0x1a22177c3730962 0x74a1e6c68d0a1e))))) (q (q (q (q (w 0x254c0d244418376 0x120c029449982a6 0x79c003809f0252 0x39a029c0af0a72) (w 0x139c0f3898f011e 0xcc11b88bd0afa 0xcc11b80e68acb 0x173652b85f28b67)) (q (w 0x1fa427d88930801 0x18be2da85b90f22 0x1a4e26983dd06fd 0x93a373c5350a72) (w 0xfcc136810100a6 0xc5c44e40538276 0x16dc42a894c8df7 0x93a3a0c1b10502))) (q (q (w 0x12aa3efc5390786 0x204e29e844f0392 0x205437dc1b10df5 0x12141c983b90d82) (w 0x1596005812f0aca 0xe641ca83e50fed 0x1014196821104c6 0x16ec3f487cd0502)) (q (w 0xc5c24f86270c4a 0x11cc24286c10362 0x98e35e86b70d5a 0x12842028437072d) (w 0x16e442a87e9072f 0x6c418b82810b6e 0x95c24286c1046e 0x1a3c2b282630fbe)))) (q (q (q (w 0x225c35d86b50d62 0x14f40008053025e 0x85c32d40538016 0x117c1ec45658cde) (w 0x93c29c84110c4b 0xfcc13681010a6e 0x1bec36044119402 0xc5c16687cc8c4f)) (q (w 0x1a436047f78362 0x46c10b87f7104b 0xe6c37d88248fef 0x19643fb8531105b) (w 0x10dc1878112906b 0x1e443f484fd080a 0x85c13f85b50b72 0x20d2422c39b0a7a))) (q (q (w 0x279a41ac00b08fe 0x85c416827f07ba 0xf7444e482d8736 0x1c0c0d8831711a6) (w 0xe6c3fb8257105a 0x95c42247f78cb2 0x46c1cd82170dce 0x2c41a87f70cb2)) (q (w 0x4ec429800b084e 0x14f400080530822 0x226431240538016 0x40429b80af0a72) (w 0x196650083f304da 0x22373c1b11299 0x94448c87f78312 0x142422982f2906b))))))) (q (q (q (q (q (q (w 0x213e4a782f38a1a 0x182a42ec22f0906 0x14d41f7836d045e 0xb8c236436d8a72) (w 0x128410e84048c17 0x16dc2dc88550fd2 0x8760d883170502 0x91c43bc98d0011)) (q (w 0x14f43054889820a 0x8744098824911b 0x8bc42e836d04ae 0x2074004436d8016) (w 0x2c1b684269027 0x214432c813b10a6 0x2c1b98053045e 0x20d21b6c53d0002))) (q (q (w 0x2a6241ac851106e 0x56c03886bf061e 0x241cd804302ce 0x29406f80690d8a) (w 0x158456b820904aa 0x11c2021c85103ba 0x24640ad840f152a 0x914428853d0416)) (q (w 0x14c423f862681bf 0x1b14004839b111a 0x91406f80c100d2 0x37e428853d0002) (w 0x37c4c687f704a9 0x2c41a88890086 0x4ec005842710a2 0x14f4000836d0822)))) (q (q (q (w 0x8ac005885300a6 0x235c196400180a6 0x6c421340438dce 0xc5c42b832c80a7) (w 0xcb43f587cc81bf 0x41fd80ce86db 0x14f425340018016 0xf842e344a788fe)) (q (w 0x1ed4463462787ca 0x20d603486b28fef 0x20de41a8069073d 0x6c442bc4850d81) (w 0x1afc204891690bb 0x1b0c3bf818f08b2 0x217414085130b62 0x46c034868f04ba))) (q (q (w 0x4bc0058837106a 0x223600080190dca 0x1aec1cd86d10d39 0x100234ec6c50caa) (w 0x134c41687e9021e 0x9fc3fe86c70b72 0x9741cd82171272 0x1b1435d86b10d66)) (q (w 0x1b9409780690d1e 0x400c800b111a 0x2592087c00b084e 0x1b46286857d02da) (w 0x223600088350015 0x19c2449c44f0a19 0x10dc465489d8a22 0x227e2be83830726))))) (q (q (q (q (w 0x138444f887f0d81 0x195442e86c307e6 0x8bc1cf85130276 0x2c087888d112e) (w 0x215e10e8856913f 0x227c097868f04ba 0x2c4468897073e 0x1aea087c10f045e)) (q (w 0x13da087c10f112e 0x24aa20bc4170826 0x101436086eb061e 0x1e443f486fb1242) (w 0x16e41ee83e507c2 0x234c36385130b6a 0x9741cd85110502 0x1a3c36286b70d7a))) (q (q (w 0x225c35986e5025e 0x40058019021e 0x144c13d86c2821f 0x195436085110d8e) (w 0x43c0d481b1035e 0x225c000800b0d66 0x15f2000c8970d76 0x109c005410f82fe)) (q (w 0x61fd800102ff 0x16f213dc4430a19 0x1444a743e58ffe 0x148e291864c8b7b) (w 0x1d403683010105 0x1434284817309c6 0xc1c17f88a48107 0x15f41dc894f12b6)))) (q (q (q (w 0x3941b5898e8603 0x3f43ea436b81d2 0x143c3b4464d849e 0x1bee1f387ec8dd7) (w 0x2634105801d06d5 0x144438b401d8182 0x24c3e8436b8eda 0x1fb6117884e8fa3)) (q (w 0x7a43ffc16d0705 0x48c06e82090416 0x1b4448c8009009e 0x392091c3f7045e) (w 0x27c05e820b02d6 0x144432e41238246 0xfde44e865c83d3 0x48a427c16b0415))) (q (q (w 0x1fb448c87f3045e 0x1fb641b800a8247 0xa0a446c50f0e31 0x14f441d462f8c5e) (w 0x208e41188769077 0x13d200ec01d1025 0x13d641d847f1356 0x204e29e840d1491)) (q (w 0x14f40bb81690859 0x149e1338526885b 0x17643f489250101 0x163c2c88393100a) (w 0x5f40ce82370106 0x40432682510052 0x1ab418b85270d1e 0x1afc28786c30d6e)))))) (q (q (q (q (q (w 0x7ca2c7c6c70132 0x14f40e4844f046e 0x1afc0a5858f0d82 0x1ac43638a430132) (w 0x75a2c7c6b90d66 0x5f404c86bf0296 0x4041278251039e 0x1b141cd89a70d1e)) (q (w 0x1ae435986b10d8e 0x444b86af0b1e 0x163e196870283af 0xf0c34782630a71) (w 0x85c31742638202 0x392317c6c50736 0xc040f38089011e 0x98c12782370066))) (q (q (w 0x1abc35c8a430c5e 0x98e182806e81cb 0x1ac444b800101c9 0x2c0453040e5912e) (w 0x394359462f89c2 0x208a072c89703ae 0x75e1178851107e 0x40412781db1175)) (q (w 0xe6c4d3868f01fa 0x75c35c86c70d8a 0x214432c801c81fb 0x3042bc401d845e) (w 0x7740c48a0703af 0x1144373464d8f96 0x11cc23f86c1062e 0x1b141cd864d13a6)))) (q (q (q (w 0x1abc07e86b9003a 0x3943598001112e 0x224a00ec3fb112e 0x120447240e5846e) (w 0x253c07240fd8a7a 0x202c040445181fa 0x146c27d40819062 0x2042f9863507fe)) (q (w 0xc3c19282a30696 0x52c3d58437095e 0x143c04c86bf0556 0x26636282170736) (w 0x1ab429e86c708a2 0x3f435886b90d6e 0x6c436081af0caa 0x19660d488970d5e))) (q (q (w 0xd4c23f832514f1 0x6a436086550cb2 0x1abc00e81af0362 0x52c5514659912e) (w 0x85c1cd84fc9047 0x1b1c3268aec90ef 0x224e32c88970d66 0x2174326847f13a5)) (q (w 0x224c0d886b30d82 0x7444b86af0cb2 0x16f4041401d87f6 0x290c11b803300da) (w 0x149c287868f0d86 0x2a4a041c6c7062e 0xe6c132850f0872 0x21642344265842e))))) (q (q (q (q (w 0x1441ec88a50986 0x25b408083ed05be 0x143413a83b9129e 0x7340b781730a0e) (w 0x1b0413286c50106 0x1b1c12b86af0a7a 0x20e2288a4280a3 0x20c0e6c1c91485)) (q (w 0x1ae435880510d5e 0x10fa028c001112e 0x1fc2cb80bb007e 0x52c3eb81fd0bea) (w 0x136c36182b50d7e 0x1fec3c884fb10ce 0xe6c13e85b10b6a 0x1abc02886c5042e))) (q (q (w 0x1b1c35b86ad04ae 0xfe44b86b90d62 0x1b040d784510ca9 0x6a444b86af0362) (w 0x195407e8099007e 0x6a40d881af0d82 0x1adc35886c7007e 0x14f435c86b30d5a)) (q (w 0xfe00e88970d5e 0x21543f48237072d 0x20b42db85b90d8a 0x1ac436083170502) (w 0x1a72028c2570d72 0x1ae435886c5108a 0x1abc028848500ff 0x1b02028c257112e)))) (q (q (q (w 0x217403f40838362 0x225c35780510106 0xfec01f801d04ae 0x95c10e86c0807f) (w 0x1abc00e803f045e 0x13ac1034051912e 0x7cc28383b702ce 0x8bc29e844f01ca)) (q (w 0x2bb2028c03f00a2 0x40400486c71226 0x1fe115891910a2 0x1a3c49c820f1121) (w 0x1b141cd86c70a7a 0x225c02886b900fe 0x8ac42b4051807e 0x724019807480ff))) (q (q (w 0xc6418b86550d82 0x16e43f48405061e 0x111c35f40838502 0x222440a821f0556) (w 0xcc03a830f064a 0x6c40d786c10caa 0x1b141cd80830352 0x1ae4115885100fe)) (q (w 0x225c357805104ae 0x1acc01f801d0002 0x1b0a00ec3fb112e 0x1b9a01fc5130c5e) (w 0x134c23984fb0c3e 0x85c1f985370a72 0x11fc26040518736 0x6435880510d82))))))))) (q (q (q (q (q (q (q (q (w 0x14da028c6c50472 0x16e426987e9125a 0x1a3c12e827f0ffa 0x1b1410b839b00a2) (w 0x1abc358839f007e 0x7411c8019112e 0x225c1cf801c807f 0x298423f86c080a3)) (q (w 0x97428986c3043a 0x8e411781230d1e 0x2041a7837480ff 0x4c250861d1016) (w 0xaac1cd83170872 0xfcc3de868e8027 0x1b0423f853907ba 0xe6c35b86ad0026))) (q (q (w 0x20e36182b50d7e 0x6a40d884a70d81 0x1fc36285130106 0x6400088970d5e) (w 0x14401f801d0472 0x9f41078300807f 0x290c48b86130b76 0xad422c86bf0812)) (q (w 0x95c35885130d86 0x7411c8019007e 0x225c357805110ba 0x43c36140018002) (w 0x144000822f0a26 0x29d2000c897003a 0x26040d485f5047e 0x1eac21b84390d82)))) (q (q (q (w 0xad435f814b0556 0x1ac410b85130d86 0x2a5203fc6c50736 0x1fcc10483d9017a) (w 0x8ac48c8a810986 0x14f41f98aad10fe 0x1b04138847f056a 0x1adc35682390026)) (q (w 0x20e36182b50d7e 0x6bc36084f50ca9 0x1b0c04181a90362 0x4362807f0a26) (w 0x6444b86af0a7a 0xfc12b801d0472 0x14f4556400180a2 0x132c16284cc803b))) (q (q (w 0x61fd8000807f 0x1aea028c84f01d1 0x168a000c8970002 0x40bf407f9596) (w 0x20e49489568003 0x2204cc32f07b1 0x144438540fd8bba 0x48e289870a821f)) (q (w 0x1fba0d7c3fb0e8d 0x2b9c36041f38462 0x3144fa8abe843b 0x8fe09a89d8843f) (w 0x82a132c0690d8d 0x314067427d82ce 0xb165078000819f 0x290a180c2b5151d))))) (q (q (q (q (w 0x290a162c00b058a 0x400582c5026a 0x144c28887708003 0xb14446871c858b) (w 0x8244c68578858b 0x1b141cd88ca872f 0x87436086550d72 0x1afc00986c4843b)) (q (w 0x1ab435b86c10d72 0x129e06880e688a3 0x4da260c0e10415 0x71c1a944db838a) (w 0x103c272887e89d7 0x11fc00e88150546 0x20ec2758325088e 0x760e3828f026e))) (q (q (w 0x71e14584db0511 0x1aca26dc2ab0ec1 0x40e344eb951e 0x10e40cd841e89eb) (w 0xad435f84510556 0x17cc289877f0d86 0x1acc3608317080a 0x740cdc6b90d8a)) (q (w 0xeac11284f500ce 0x403486730d8a 0x246a00ec3fb032e 0xe0c21b84530b16) (w 0x17e428988550d86 0x1b041c98317080a 0x1acc00e835f0da2 0x1a411284f500ce)))) (q (q (q (w 0x4cc521401d832e 0x7413782250516 0xad621c88ca803b 0x1c9a00ec01d084d) (w 0x144c34444518872 0x71452144f58cf6 0x1d2a293c2250512 0x29aa2c5c68d073a)) (q (w 0x1c6a2dec1c50266 0x4cc14745f58a22 0x18be1128a43038a 0x18bc139806900cd) (w 0xc5c3c642738a4e 0x1cba293c4010806 0x9cc213462f821e 0x9bc23a401d803a))) (q (q (w 0x281422983ba84e7 0x23aa23ac3830afa 0x171404686e908c6 0x27ea326c0cd08c7) (w 0x2ab232cc277003a 0x250234ec48908fe 0xfcc3fc824f0c8e 0x9415d46af8202)) (q (w 0x149a012c20b0722 0x3b41ee812d0f4a 0x247a293c3db07a6 0xc6433646d1940a) (w 0x1bae375876c8dd3 0x11c22e2c5c510dd 0xd0401247ab8312 0x1f5e1128a8c8f7b)))))) (q (q (q (q (q (w 0xef61c683bd0721 0x13a64438ab509d1 0x9ac43681730b0d 0x1fce1ee89fc8fdf) (w 0x167a13ec27d1505 0x15f4557839305a6 0xd7c36084e10706 0x196454786bf0452)) (q (w 0x8a641b80690d66 0x90a1afc3170d81 0x1284076841d0332 0xf6c2048257039e) (w 0x133c2aa877f10aa 0x17e454a84cb0a6a 0x32426985ff0be6 0x1bcc2028473018e))) (q (q (w 0xd0418b8525004a 0x10e41d586b30336 0x7441b89730d82 0x1b1432c86bf04ee) (w 0x2a3c11280690452 0x273a012c0690d66 0x93c1268209011a 0x6660ee8ad700ce)) (q (w 0x1a401282298b42 0x1abc09b424d844a 0x17943f781c5075a 0x103c135828b1506) (w 0x71432a41998332 0x66436284391196 0x2a0c0d48277003a 0x9412687d70d82)))) (q (q (q (w 0x1a432c86bf01a6 0xeac3f786c481a7 0x9403480d30726 0x1a32012c225049a) (w 0x94069c67b0a22 0x8c1c288d08333 0x1dcc0098766844b 0x144436d873d0eda)) (q (w 0x93609a89228027 0x1d9a0ccca430332 0x34a1c2c7150a22 0x6660128199044e) (w 0x942aac0690ce5 0x1ffc260896e8b3f 0x1306113857d016a 0x168611380c50f79))) (q (q (w 0x20d20d9c1b31195 0x168435c45e58a26 0x66a357c6c50736 0x13044b986af0b42) (w 0x167c0cc8277003a 0x1a427580690cb2 0x27f451e88be8333 0x9de51b84868337)) (q (w 0x8a2260c50f0e95 0x6640128673044e 0x89c126422980d2 0x161c070827c849b) (w 0x386113826b0516 0x10e410e80c504f9 0x1afc0b980e10d8a 0x2a0c54686c10cb2))))) (q (q (q (q (w 0x19cc113824d0452 0x96012819900d2 0x3860a783e714b1 0x66633d839d0e1d) (w 0x2b1c1de89751409 0xfec563421d8682 0x8a60cb8778844f 0xbba126c48f13ad)) (q (w 0x122c222427d83ea 0xf9e29e849885df 0x2af2222c48f12c5 0x124452a4499811e) (w 0x10ee249843a8b0f 0x9420cdc0070335 0x66c162459f8792 0x1686241890a8337))) (q (q (w 0x8761a0821d0575 0x1c5232cc2ab0d7d 0x9435d46af8556 0x144c388477980d2) (w 0x1f5e289865c8f7b 0x144c33d47ef8cda 0x20b605589008fff 0x1cc241ac7bd0ea1)) (q (w 0x187c3d140f981f2 0x1244414461f94fe 0x76c004482982a6 0x1c3c1cd87109077) (w 0x21164b3800a8e1f 0x18ec363484f8ef2 0x11ae248846a8c77 0x215e3aa839b0e95)))) (q (q (q (w 0x1dca42cc50f0ed9 0xd041e9485d8a1e 0x1de63bc800a90cf 0x1d8c436c5130e29) (w 0x1aec15a865490df 0x144c38b42b58d8a 0x1d141cd874e910f 0x144c38d48898ed6)) (q (w 0x1c3a448c76f111b 0x20d4448839b07d2 0x224e0dc828e87d3 0x22761a082e30a4d) (w 0xef244fc04b0345 0x77c06384cf06d2 0x209a452c3450c6e 0x31c5104827818e))) (q (q (w 0x22de11085f09153 0x1b0a0cdc19b0011 0x2306132850f00d2 0x2a72029c0530339) (w 0x230400548c78fd2 0x1f3422884fc9183 0x17fc2fb85bb0f22 0x40c4e44451880a)) (q (w 0x23040cd88cb83b6 0x7743fb419b858a 0x66c29f864d0fef 0x19020cdc9670fda) (w 0x414171818904ee 0x31c3db4277881e 0x9dc004464d83b6 0x23060cd864d04ef))))))) (q (q (q (q (q (q (w 0x66c46088a501f9 0x1ad442089e89183 0x3fc1ee86b30ce6 0x29445583d30a4e) (w 0x2294004821d05c6 0xb1442789ed0682 0x1f220cdc8c10336 0x87605e885102d2)) (q (w 0x234a13bc19b04ee 0x3f2293c51d0a36 0x3f60cd8277043a 0xd0415d4277858a) (w 0x148428f88d29083 0x144429387150c3e 0x4e00980188a3f 0x149e38e884f018a))) (q (q (w 0x2104259884f0025 0x12cc28f871d0a4e 0x213c005862f0362 0x259c07e819b04ee) (w 0x62009c0fd06d6 0x4c1c9839b13e2 0x213c0cd80fd04ee 0x3f63da87c88027)) (q (w 0x28ea0cdc1831599 0x8ac4ae427785c6 0x149e427817e8a3f 0x17c40d982210ca1) (w 0x88422841b38872 0x6ce0d986850f5e 0x14ea2f8c0690d7d 0x1fcc469453b88e6)))) (q (q (q (w 0x95c4ce461f8362 0x187e293800b0c3e 0x18be1ee80911129 0x4e40b7817500e9) (w 0x524187862f040a 0x1e6c3f4819d080a 0xa0446985b10b72 0x5f412b826d0366)) (q (w 0x240ed8255049e 0x6c4009884f0c3e 0x27120bac00b0a4e 0x5d60ba81b3820a) (w 0x2c0ba83ab0aa9 0x9de003827682eb 0x1ebe062862f9226 0x16e23dac83b049d))) (q (q (w 0x95c14087c9918e 0x149c0d8861f0f6a 0x2714082861f8016 0x147c09d461f8c3e) (w 0xcec4c7822b00a2 0x9545008277071a 0x213c06787f70312 0xe4c0ba80130016)) (q (w 0x2902028c61f0736 0x8ac2d882050f36 0x95412b817d0502 0x15e400481db0f6a) (w 0x2c29381b100a2 0x27a2028c1b302ea 0x62412882570fe6 0x14442787290d0e))))) (q (q (q (q (w 0x87c46d83ae819f 0x62450082bb0676 0x1fdc13b820b02d6 0x4c06787af0456) (w 0xf5c22f8532819f 0x27a43fe83dd09a6 0x1634140413b8442 0x4ec10e868682d7)) (q (w 0x1ed412a888904ae 0x33c00481db0c9a 0x14442787290026 0xf7431440518366) (w 0x33e1ed83d7065e 0x25ea09dc5130e55 0x5d621c81b1062e 0xb8c1eb83dd01bd))) (q (q (w 0x37e00581b10872 0xf741f9884311a5 0x109c06f85f0840b 0x2a06fc00b109e) (w 0x209c004421d82ea 0x8741c9839b0032 0x18dc00c421d909e 0xf5410283930736)) (q (w 0x242898763068e 0x4c427821d0e2a 0x149c0d880df00a2 0x29c11140138016) (w 0x51c2a480630b4e 0x25ec47f81ed035a 0x1c7c18b86f308a2 0x1c9c21c86cf0e4a)))) (q (q (q (w 0x644f8867c81bf 0x37c1c9839b0756 0x7d4289872b0d6a 0x37e38580ed0016) (w 0xe4c1cd838d0031 0x1440ba80de828f 0x17c4009884f0016 0x227427a41ad8016)) (q (w 0x7b605280c50ce6 0x7b41c683410b89 0xe4c1cd83ab0032 0x6b64278051035a) (w 0x5d600581750be1 0x24440a380950011 0x4c06f81ad02ea 0xdd2009c84f00a2))) (q (q (w 0x17cc40580518556 0x51e412800a81bf 0x2bbc27840138026 0x12440c3890882eb) (w 0x4e4b38012835b 0x7b60c281db04a9 0x1e0a102c3f307a9 0x2694378421d8556)) (q (w 0xc5c3fa81a90362 0xf5c1ee83f30d52 0x1c6c28882e30ee6 0x25c210fc72d0c5e) (w 0xcb43d4847b137a 0x20c43f480610556 0xa040a685b10b72 0x1b6437881b102d6)))))) (q (q (q (q (q (w 0x1e43a487650e76 0x7b412a817d0012 0x243da81db04ae 0x1dac427872d043e) (w 0x20cc3d4414d8026 0xf6c1ee82db065a 0x534448834707aa 0x1dac3a4821f0012)) (q (w 0x53642780130eca 0x1bc40c18153033d 0x16ec14081a90362 0x27f41ee832d0bfe) (w 0x22420f6c99d04ae 0x22420f6c1ed0c32 0x24063864d0a86 0x1cb43b5814d03da))) (q (q (w 0x6cc0a6c84f0026 0x10843c0828083db 0x68c20481490352 0x1bc42488ae5034e) (w 0x1d943a482ab00d2 0x294062889c843f 0x220c1e9829d1162 0x1aa412e821f0682)) (q (w 0x12402380ff0d8a 0x9fa10fc84f0e5a 0x8341078149043a 0x213c39687490412) (w 0x102412e82bb0eca 0x25407d84d10d52 0x87c0048093011a 0x1c6c44885110ee6)))) (q (q (q (w 0x4c396814d03da 0x76c07e4013909e 0x536568866c81fb 0x1aba0f6c9a10f69) (w 0x134210ecaa90a22 0x24d204ac093012a 0x25cc009421f86ce 0x4ee09d870a8447)) (q (w 0x9de36088b70ce5 0x4a2228c16f0349 0x41451d451f8202 0xe1c1ed4527800e) (w 0xb8408283d6870f 0x15e61a188948a93 0x1ff213ec27d0845 0x108e29c84d304ae))) (q (q (w 0x1dd22c6c05500dd 0xb1c1c445a7945e 0x8d611a86f6858f 0x157a2e2c2190855) (w 0x8c4449455f8912 0x187e15987d28c33 0x692314c2fd0951 0x70c177462f8386)) (q (w 0x11fc24489aa85df 0x19360b181a48c6f 0xa1624981570509 0x6822c2c4930b09) (w 0x6a40d146f182e6 0x87e1b1821e8e93 0xd8e3b0814b0e05 0xa0a090c0db0241))))) (q (q (q (q (w 0x10242e647498e92 0x1e0623f8a788b9b 0x25aa05ac16f0169 0x11c3e547838912) (w 0x295410547af93d6 0x1f2e29e87b582a6 0x2a3e9c203034d 0x9f435847f38346)) (q (w 0x7e4361427d8962 0xe941d485c683f3 0x6a421d800a874b 0x14321d4c28110e6) (w 0x113415742d785ae 0x67a157c50d0a12 0x12c60c18105143a 0x22a2166c2cd0505))) (q (q (w 0x5bc2d445c787f6 0xd6c03d885e8feb 0x35403d812c86b7 0x1a4377407b814e) (w 0x1bbe16f83ac814f 0x29a3e4c7c90f99 0xa8a413c6c312ce 0xf4c1eb833b0b42)) (q (w 0x14ea2d0c81507f6 0x215414086e704ae 0x10142ff85f90b76 0x50229dc3170362) (w 0x21ca0a0c4df0b32 0x1f4c105426784ce 0x12440c28153040e 0x54e0c2853d14aa)))) (q (q (q (w 0x1fd426fc53d03a5 0x76c569415382a6 0x1b9e40c83788b33 0x1c8a3e9c22d0411) (w 0x455d47f5803a 0x143457183ba9067 0x12ac0de816f0002 0x1b12420c53d089e)) (q (w 0x57411a4843890a 0x21464988504846b 0xdda2a0c47f0a81 0x2be242fc3a10156) (w 0x1e3c47448918a7a 0x1e3e2dd857304fe 0x224e10589550a19 0xeea44ec20f06d9))) (q (q (w 0x124c0d348a58002 0x253c2be48a982ae 0x230604b81e6916f 0x1d260c284910e91) (w 0x20ae24182df1055 0x12440d1816714c5 0xec52588cf830a 0x23460c284768077)) (q (w 0x234e24681570349 0x1f72130c26104fd 0x2b2246bc35302e6 0x21e438048dd85be) (w 0x18d447e48798e0e 0x12dc4e148e58b62 0x23be2f0837506a2 0xdd414c83331405)))))))) (q (q (q (q (q (q (q (w 0x17cc418880b0102 0x2182199c2ab080a 0x354006819303de 0x64e06b828300f6) (w 0x7be001810503d9 0x1ed624881850f69 0x20a20c9c19304fd 0x2b6a414c20702de)) (q (w 0x166412a882902be 0x12440d348298f6a 0x6143da88290406 0x6760d8819c8f6b) (w 0xde41bd834d066d 0x20a607986a6869b 0x2b4247ac2f513b9 0x23dc1bb48fd830a))) (q (q (w 0x242e1f98ac89213 0x2112488c03101cd 0x2456275891380d2 0xd24048808b01cd) (w 0xd44a782370fc2 0xd6229829f053a 0x1e82045c29d0c3d 0x1a4c548461f89a6)) (q (w 0x12fc2e8469391c6 0x18fc3ca44bf8972 0xb7c32045d18c26 0xf6a309cab900aa) (w 0x29923cac3d710d2 0x80c53147e18922 0xfcc080812490d3 0x238e037805504da)))) (q (q (q (w 0x1ac13683f30a3d 0x290c0e288e30272 0x2b8c14e817b0016 0x774169809b05a6) (w 0x804434801b0406 0x20ec060829f0142 0x1ae100852903b6 0x2092050c0a70d85)) (q (w 0x266c27383930a76 0x99448288150546 0x150429e8853003a 0x284005850f04ca) (w 0x774207806b10d2 0x1ae26e8056803b 0x80c00e844b14bd 0x142200ec83b0046))) (q (q (w 0x8e1b2834906c2 0x1b4114884d0941 0x1bac2b7861310aa 0x5cc09c883f025a) (w 0x10dc00d80a5004a 0x92c07687f90136 0x7740ed802307aa 0x20ec06080c900d6)) (q (w 0x744b9801d0402 0x961ce86508047 0xf5c44c84570a65 0x11941ed406b87aa) (w 0x15c297834904a2 0x1902035c06b15be 0x26e02b852b0792 0x26c29c81950a6d))))) (q (q (q (q (w 0x1ae03582470496 0x76c0ee853f0046 0x7406480c10402 0x77449940239076) (w 0x1ac29f40238046 0x7410081db0046 0x20ec06481dd0182 0x74531800a803b)) (q (w 0x122c50b401d8406 0xeb44a780cc8047 0x1ac51a854880d7 0x12c40b9850d0a0e) (w 0x77408283fb03da 0x80400e800303b6 0x76c00e8003019a 0x7bc00e409b8016))) (q (q (w 0x14f447340a78016 0x741238183034e 0x141c03588990406 0x76c0ee81730a1a) (w 0x80404d80c50006 0x67c00580a7003a 0x2c00e81830406 0x41fd80cc8137)) (q (w 0x3161c08978814f 0x149a0bdc81d0039 0xb4c17b8833018a 0x1424283806b06ce) (w 0x27f2035c003146a 0x5ec0358003014e 0x80400e809b032e 0x1d3a00ec1dd03b6)))) (q (q (q (w 0x4da035c84d0636 0x614235409b8822 0x4de24c8008818b 0x137a0bdc3bf0995) (w 0x12b41af41838372 0x1de20cac53d061e 0x2b41bc41838306 0x220d3c39d033f)) (q (w 0x60c42741ed8126 0x7600e820a8307 0x1c820f7c4630fed 0x80635a867d0c66) (w 0x80e117894f1221 0x39a114c39b0f45 0x28c43e640e785ae 0xb5e24684ae84db))) (q (q (w 0x81a18dc1c3095d 0x202c09e401d803a 0xb5e22782d68693 0xd960ac822d0039) (w 0x1cc03880290271 0x1ce1a080cc8053 0x4da053c0a707ad 0x16433741378f5e)) (q (w 0x1ce1a380728823 0x424366870d01dd 0x35411e803d001a 0x157413f807b01ae) (w 0xddc2f685bb0ae6 0x2084c0ab100e 0x8c4143446395d2 0xfec433446b838a)))))) (q (q (q (q (q (w 0x12662478a528917 0x11aa258c3fb0af1 0x142e3446b826a 0x147e249864c89bb) (w 0x87a293c4891535 0x6f4469421f853e 0x10c411288b48a53 0x112c0ad822d0416)) (q (w 0x10c62778222844b 0x89a101c0c10405 0xf407744ef876a 0xd7403e81408a57) (w 0x16b406a81fb03d6 0x15741d080ad0432 0x202c31a85ed0b4a 0x7ae2e085968283))) (q (q (w 0x7aa1aec62106ed 0x10e40c0407d80fa 0xe6c1bf41eb8296 0x4261d081088a5f) (w 0x1aea08ac1150145 0x22043584541953a 0x15e63f584c48a93 0x171e35a86bb04fe)) (q (w 0xdfa309c1a90349 0x87420d46338432 0xe74487464d8efe 0x19ec110871a8dd7) (w 0xd140f084d08ef3 0x1ebe0b38952868b 0x1daa403c5490d89 0x20763818729042e)))) (q (q (q (w 0x1ca23cfc2210f3d 0x1c9c396867d028a 0x9dc36247278e46 0x6dc32a42778d7e) (w 0x14f453748338d82 0x6dc166484d8376 0x213e467800a859b 0x222a433c2190289)) (q (w 0x28f41ed4869842e 0x1fc0ff488187ae 0x1c0405c86be80ff 0x1bd428987049133) (w 0x13ac05c88f891a7 0x238e1c98835062e 0xa7415082851149 0x7fc21f804c9223))) (q (q (w 0x3d407b804d8b4a 0x23fc03485ff0482 0x20d405c8317153a 0x238c15582ad09d6) (w 0x1c6436b87390726 0x103c16f85a0887f 0xfec4fd83ad0762 0xfbc420894a8b43)) (q (w 0x122436f847f0542 0x210616285a112e6 0x54c471c89709d5 0xaac19988f89247) (w 0xc5c49189fb10de 0x1da421f8705106a 0x1b5c2d088410936 0x10fe1c982c50e72))))) (q (q (q (q (w 0xb7c241818b0c81 0xa16142800a8b43 0xa9415580690e2a 0x1c5c27a831712fe) (w 0x1acc16286df129e 0xfec24d843f0a26 0x1fba24dc915106a 0x244415c884d00b2)) (q (w 0xa8448288a5081e 0xfec359849b053a 0x10fc28989150a7a 0x259c2d042a1858a) (w 0x120c32088db008e 0x62a21fc2df058a 0x297c15c8003034a 0x112c286816902de))) (q (q (w 0x14f41fd8905081e 0xb7c2418641087e 0xae615082c5053a 0x114c286816908a1) (w 0xb1445e84e70546 0xa8629e82b90542 0x3d415582ad0099 0x23e42ff80f70482)) (q (w 0x1ce405c840511fe 0x238a026c5130dae 0xb32150c9150542 0x1b7c41c42ad8642) (w 0xae6226829d0542 0xdba166c9e50e11 0xc94089432180b2 0x241a089c489089a)))) (q (q (q (w 0xc9624483670efa 0x138c1fc83030c51 0xa84192850507da 0xea192c44f0912) (w 0xa8200cc0190306 0x115422c443f8552 0xee41d88057045a 0x205415084e1087e)) (q (w 0x9c221fc2a114c2 0x10fc228c23307e6 0xe0c169857c887f 0x10fe1508815087e) (w 0x1c4a22ac0ab06dd 0xe1224dc75f0a22 0x139e204840d0836 0x1dd227ac3170e51))) (q (q (w 0x1e5c10e80190762 0x27ba2bec2a1054a 0x148424f45a185c6 0x102421085470502) (w 0x21543bd82db0f3a 0x17e42dd88310efe 0xc5c19685ff0be6 0xf7438e87170e16)) (q (w 0x151e18b836a8a43 0xdba314c2650015 0x6221fc43f1226 0x1fbe152821d0eea) (w 0xe143f785bd0a41 0xf0429e81131366 0xa7c1fc80590cba 0x10fc1b782bd053a))))))) (q (q (w 0x1b9c46f45218542 0x34c28c821d0b7b 0x14841c983b911e6 0xa841fd801907ba) (w 0xb32290c43f057a 0x52405280b90416 0x87411b842106f2 0x11a44da8409070a)) (q (w 0x17cc181880b0efe 0xd9c1dd84010546 0x6429e83dd0726 0x14841e082a107f6) (w 0xc0e21f836f057a 0x146416683390001 0xfec00c80a50172 0x6e786de))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14966702233),(5,1425454),(9,74962256289212361784475745),(11,3210026235790281293849),(12,14362820694),(14,1121499123901980838),(17,1121528813870399654),(18,5608458770086332391440),(19,1121530463943147702),(20,62871226962404327608647815),(26,1121529362283831449),(27,1080966175620202523),(28,1179744),(29,14362787926),(31,1099011914909302966),(33,4169450602750603173935),(37,133605092581515),(38,4908583311050903731679642020855839),(40,1540287703315832914),(41,11142698173774585741350),(43,9187577548526832779416),(49,14942159963120948469778),(51,106115557187614),(53,16107307089),(57,1094490718129545350),(61,86448526675474818955157523),(62,289708195437664667597495754773),(63,26297162157928486757777430),(64,8376917447770183825685918350065698),(65,9187550532977523704022),(66,34457485285851971472023562),(69,999917328266371207),(74,133605830647955),(76,120959836307539),(77,9335169496819763970192),(78,139104395952245),(80,16241770610),(83,66498373347121390960132230),(87,1139547611231649980),(90,139104933011633),(98,129757540212911),(103,67102836166825372690341910),(105,138550948593688),(111,1589827299216908370),(112,9297861653862831333457),(114,136905372663961),(115,75263602169775199091867796),(119,163425615864559321056148537350),(120,123615100178952994481725446),(124,188030850195478),(126,102816619348115),(132,460550267830307604527801688089),(135,105565599539264),(136,106115489988761),(137,136905372541073),(138,954851642091675794),(139,1121528814340014225),(141,12214255663),(144,465521373494125413362618785932),(145,105565599457344),(155,8965964399369407094918),(157,133053793386560),(158,12618099930801560543254),(159,1342104577746755594),(160,849264348114804446113095409689),(162,4464621029226963206169),(163,16107552880),(166,8929309595404296142864),(167,1134986279256858705),(168,23757471843),(169,133055873736879),(174,1116992773347090489),(181,2398346971951317467174),(186,4192708897484635846834146376609091886793498658),(189,1099011914909606109),(191,12886327360),(192,4464580488031405129753),(193,1581239),(199,1139547611231740086),(201,29233222134314316329596799643072931737703702249482),(202,8707867602271345451038),(204,7896044216647773003834),(205,102816284008587),(206,11142342363015744405542),(207,12617969311017995788313),(211,12618009843414642122777),(214,15168037003),(215,133055873171542),(217,12550627462),(218,1071983720075305143),(227,869298094524825752),(229,1139543210836107409),(230,16174686255),(233,130854166069423),(235,100615582834826),(236,102814672461855),(244,102264246083600),(245,36574175471421784959868953),(246,98416693690502),(247,1094506113641406611),(249,132504104468633),(252,16241524850),(256,64684615583702492689989658),(257,75263159447916880306798727),(258,1139532765609566362),(265,11437499272096421175318),(270,1135033562417520711),(271,1035949974918717653),(273,9150621010532305518689),(274,136904701657271),(275,133605160050823),(276,113643491678320666228826199),(282,1116998272919207993),(287,1085473625417654417),(294,133606166577322),(303,1441220604597854264),(304,123624471534807940591976482),(305,8154397742012795330696),(306,16912449583),(307,11806479219254303776797),(308,122608969900166),(310,34154552733074675485499430),(313,1139516820946133137),(315,614090803520912363533076127774),(317,1121528813870317752),(318,117659959230487),(322,136904701427758),(326,139104396050625),(333,14794739153262386675778),(336,16712089786),(339,53332153016342),(340,139104933011672),(342,76471494575357098660921361),(343,9187564034978970435768),(344,8523395679932774949014),(346,74958713987363625830318110),(348,1139547611097276602),(349,8486502191235264069766),(350,16912957536),(354,16913416378),(355,8191327264458147504329),(357,133606300901530),(358,138550948839478),(363,1121528812326486191),(366,181424519471114),(372,1616854395612930118),(375,1085494517279613073),(376,2398346975798534291481),(377,1139547609419579576),(380,130857051988138),(384,15502630942),(385,9298280530967428284474),(389,8781690634857973473415),(397,8892402627796626956433),(400,16912957457),(401,132505379938449),(402,9298280541962813112506),(405,16107839632),(406,193521630584924),(408,134156727894231),(409,2312449739784081361135498709712919),(410,1139547610761756872),(411,1522279351851835410),(412,100617059246230),(418,1094498968694907027),(420,15237537589268316872726),(422,103375628089502813068115986),(425,139104395854000),(427,1860019085119840278),(429,16617236399593237087901235419493253126),(430,5131994359914411246737367526473750),(431,131947905556510),(433,8855473083357954695207),(434,136901748514951),(437,138554572750960),(438,4169401060404111015983),(439,16912957470),(446,1135039063466459306),(447,4464634536726975152184),(449,1139547611231748280),(450,138553901662310),(451,8191322753710955905175),(453,9335137990867450216649),(459,828762948696744074),(463,16911917086),(466,123314123386405014953541657),(468,11806956639300933394492),(470,136903762043084),(471,119311441690777),(478,74961592138866218084008086),(486,138554706690072),(498,11843201539279130247199),(499,122607828852886),(500,1117025762857664601),(502,14832697501),(506,139103053611165),(507,138550948528144),(510,123616834470152191827386402),(515,93696068076206599713513494),(517,3579060207452397428761),(520,136349106503711),(523,206716307021912),(529,626471715292707876371197075512),(531,12885426223),(533,4827785482278861670450123736801302),(534,127008761438393),(536,8486502173637977514081),(541,127005875372207),(542,931039717331005828323848421448),(543,136904097636538),(544,130854166061201),(546,1094502268303753416),(547,139104396042416),(552,9335174019112968339641),(554,1135009366517424151),(556,1139547611231699126),(561,8523400165938068603033),(565,106115489800337),(570,76473745663672971284643992),(571,139104396001450),(572,238054401105946),(573,15089733908562725388294),(574,1139547611231625431),(578,139104932995102),(581,133605428486346),(587,1139544861982597307),(588,133606233923750),(589,16912957541),(593,15906709713),(595,4381530368342877960578152063369350),(600,120960708993171),(602,1612380482799722566),(605,121510599155912),(607,4464630027627306311705),(608,138552827338838),(610,1585333595798208599),(611,12550791207),(619,13872496542212319518776),(620,31435871654542306642878486),(621,1080990361923018823),(622,126458267099283),(623,122607828861103),(627,108208159109021977254101062),(628,9150688575524450263190),(629,16241868830),(630,1135043461848514738),(631,1121529912307687559),(632,931043344219167655751412285492),(634,1080969470195408960),(650,105562780467231),(652,963872585039691799),(655,127005405601927),(656,9298280530966354542650),(657,4612231005115496538168),(658,508966138500882520),(659,16174915754),(660,16175128751),(661,19949415999091713996111878),(663,4464634536726975143992),(669,626471412470475264000929570863),(672,193521630511134),(673,133605092442262),(674,130853696225326),(675,1135039059975741521),(676,864791192133902366),(677,1396207697397170198),(678,1842027226665943074),(679,3449143),(680,1445717610041311280),(681,3514655),(682,10200932376),(683,1121523314298642585),(684,3449113),(685,3514649),(686,3547417),(687,136905372598448),(688,1094477526137757862),(689,12886081600),(690,9150404794861318774800),(691,1121515068699803832),(692,3383583),(696,1116998272918749241),(697,3547423),(698,217711624732730),(699,3187043),(700,1445722007349723223),(701,1346631267655188514),(702,9298280537013668495431),(703,3252579),(704,133605830877331),(705,139104395927753),(706,136904701657263),(707,12416573610),(708,133605092892873),(709,9298122867041077305433),(710,62871669612204502599942280),(711,12987588791864161697846),(713,3547439),(714,16912375838),(715,1819518576525467666),(716,842273747041968275),(717,3318091),(718,1589801458478759958),(719,995407130697097386),(720,133605092466827),(722,3547447),(723,8966158070098450612428),(724,1089973376754573487),(725,3416379),(726,13872496542762075086873),(727,1139516821147566234),(729,9187451410349575798929),(733,3547457),(734,29319845722928920706359318),(735,1441218405574606903),(736,14942313105852063088706),(737,1441187618846343197),(738,4827785482278861670450123669446678),(739,58032903867947036598272030),(740,1071983718196101225),(742,1589895470011703334),(744,130568453148416927244681254),(745,133605831188693),(747,3481935),(748,3514703),(750,133603213631627),(751,117657945710681),(753,16175128798),(754,12483190831),(755,136353804386393),(757,869297544366366874),(759,8523395679932774531207),(760,15435874351),(762,136351925117048),(765,122060556353741),(766,596759038729620380977033912376),(768,8929066404872709161106),(769,1040432130444902538),(772,2941281),(773,130857722790027),(774,1139543212379734217),(775,16175169744),(777,130853629116465),(779,8892402627248079315142),(780,106114617442457),(781,1139540462862344379),(783,9039449585004812304440),(784,103674724075314193145274424),(785,3579082725447916797974),(786,1067474072060125338),(787,123314123386407213708361757),(788,16912859260),(791,1085498363825406097),(793,36574286124867380446683161),(795,139104395796656),(796,8523395679382683443335),(797,16912613500),(800,133056746307754),(801,238048629981240),(802,1974487),(803,1139532765811146906),(804,139104530301141),(805,130853628944519),(806,1022614643262699829323285413975),(807,14228742344),(812,126449676247070),(827,1121529913046376658),(841,5132046375160415784968385706262584),(846,1139543212044009646),(849,1035930179346415643),(855,1035930174715650106),(868,1094496768799236243),(872,9298276039463033053394),(879,139104395927756),(882,1425552),(883,1135029714126585879),(884,1089950282312065105),(885,3579060207452665987097),(886,1585333595798167632),(887,136903762043083),(888,1071984816164257958),(889,4464634540575601393744),(893,1445724206372880413),(903,963872582959571002),(915,74962256289195867029110840),(928,4169450602748791193647),(929,100617059246103),(932,1441254696840339512),(954,133605160050886),(955,138554573168861),(956,9150422813657874776121),(957,1504264404458881094),(958,14832836817),(959,3383655),(960,139104395788476),(961,136905372827856),(962,2629919),(963,999914580024598730),(964,1117019159009239136),(965,3088695),(966,1117024659184681049),(967,1072112597870639041122626953241),(968,3449209),(969,139100771704989),(970,9298158924430633566362),(971,133606233923782),(972,8781690611216795689130),(973,3383599),(974,9298240007917235052746),(975,36574175471427284195876889),(976,4464634536726706651192),(977,13872496542763753201752),(978,2892063),(979,941305654340567110),(980,12322934004627232448586),(981,1071980969685639307),(982,1585335794821431325),(983,12282372246),(984,1080943081916342302),(985,3481959),(986,12550856879),(987,12282380438),(988,119311240405195),(989,684613670324084766),(990,12483190880),(991,824242854582960266),(992,37480722248663320767070242),(993,11142297321521979711530),(994,828762948495417479),(995,1139543761531543739),(996,4169401058205087760431),(997,1004403333963006102),(998,1441214007528063023),(999,94012136865822),(1000,828762947153240211),(1001,136901480038550),(1002,1094477525801844870),(1003,102264246001680),(1004,999917328803635350),(1005,3023207),(1006,139104396050640),(1007,9335115473417257050290),(1008,124258371461295),(1009,1139547611231568050),(1010,1139543212849643722),(1011,1121530463808848073),(1012,3514721),(1013,2892097),(1014,16912957614),(1015,9298253514317399277639),(1016,826974172487537723501651214402),(1017,130853696258094),(1018,1004408282301333551),(1019,133603213631638),(1020,999920077649698973),(1021,3383607),(1022,4464634531777360658488),(1023,102264782872600),(1024,2398324453952576495638),(1025,1544765462205054998),(1026,3449175),(1027,1116998272918429726),(1028,3247018808625449877526),(1029,3383639),(1030,3088727),(1031,1292563883072307222),(1032,3247018815225808371782),(1033,8966158073946673963142),(1034,16980353224),(1035,1117010367546597430),(1036,2892119),(1037,136904701575321),(1038,9150666030035837517881),(1039,136903694680231),(1040,1139516821147631770),(1041,13208337187767973240879),(1042,16107044911),(1043,16242163826),(1044,8928926755893415239707),(1045,139101979762863),(1046,10551929455767118389273),(1047,133606502359210),(1048,3383631),(1049,1080943079768596510),(1051,16912957487),(1053,842273747645841542),(1054,1044962119425318983),(1055,138550747488286),(1057,139104395132958),(1058,1818670),(1059,1004405532986228875),(1060,7563885732483294199948),(1061,1071959527463968907),(1062,122607291736199),(1063,1531950),(1064,75264635318068610969821394),(1065,786479),(1066,3481969),(1067,1135024762164027481),(1068,138554572169328),(1069,842261651407437968),(1070,138555109081203),(1071,12618117929806504124441),(1072,247607957051759257103510880262),(1073,1693488165703065656),(1074,13872496542762679066649),(1075,4464621029226963197977),(1076,4464404832802530803734),(1077,1116976274834137143),(1078,126456320385126),(1080,13208332681418425950255),(1081,1441214007528095791),(1082,130857051578507),(1083,113643491624268673533354039),(1084,931005871429744064899861381174),(1085,100065222246431),(1086,851278747542053002),(1087,139104597450972),(1088,8929224048454000656530),(1089,1139532765609935048),(1090,999917328333758611),(1091,131953878524016),(1092,1117024663345430617),(1093,2398346976349900914710),(1094,136351925076083),(1095,12483428410),(1096,1040455773703233702),(1097,75264192524140601371189414),(1098,999920077649698963),(1099,1425439),(1100,1035927976699158551),(1101,936844939492425864),(1102,6825804267362915459119),(1103,8966189594743468843147),(1104,11437373169657520209951),(1105,1139544860908855483),(1106,8228225255655572308142),(1107,1139547611231781084),(1108,15503581354),(1109,133605092835482),(1110,3449191),(1111,999917328870465671),(1112,8191349782456284315798),(1113,139104395952316),(1114,136904768684215),(1115,9335174031208602861721),(1116,13872496542762007986201),(1117,100615582793866),(1118,16712106200),(1119,122059885076619),(1120,133055068422323),(1121,136355885326525),(1122,12953551008),(1123,235852828254296),(1124,1094477526070542490),(1125,102816619552915),(1126,999920078119674058),(1127,1532079),(1128,1139543212044017839),(1129,133053390700598),(1130,1585329197751664657),(1131,16980517072),(1132,1094496769738989718),(1133,139103120760986),(1134,999920077314154653),(1135,1585320401323089945),(1136,995408229403074696),(1138,1020135438933372122259253633049),(1139,122059885224090),(1140,1288077324264357913),(1141,1094498968359362743),(1142,134156727935186),(1143,15054083459546891345990),(1144,9335119975917305544858),(1145,133606166700233),(1146,923349534779777160),(1147,188572754444368),(1148,3579064714900986707990),(1149,869298094524833945),(1150,132503701938321),(1151,3579064711049407315990),(1152,1288061931101593622),(1153,3579060201952221806617),(1154,139104194674893),(1156,3579064714901121007638),(1157,1139532765072941213),(1158,8781668103664690380955),(1159,436897547735875654),(1162,16242163898),(1163,13208332681419566800943),(1164,12282175623),(1165,1657386792527921249),(1166,3247018808627060531226),(1167,9298276039463033012434),(1168,193522167455817),(1171,3514711),(1175,1139516820946133145),(1176,8597218688323234226386),(1178,8486502191785355919560),(1179,194065882890262),(1180,4612122915974116999197),(1181,869295894964674705),(1183,999917878962176135),(1185,15906619595),(1186,309521583996816496009782427728),(1187,1288077325875011610),(1188,1099011913835569335),(1191,136903761952921),(1192,13208413754460270772294),(1196,1121529913851830488),(1197,1139547611231781064),(1199,1089954680358510679),(1200,119989577382464785461379138),(1203,1818799),(1204,130857387704518),(1207,1121502421899804825),(1209,1974494),(1212,999914579554689163),(1213,4169432588351825379376),(1214,207262304403512),(1215,3579060207452397232153),(1216,139104396050608),(1217,98416425255046),(1219,4464580488581832212536),(1220,4464634531777360658457),(1221,11806425149669825175577),(1224,13624279181),(1225,133605428494551),(1226,122408351372412926619615298),(1227,968358042658816138),(1228,1441218405574606873),(1229,139104932790485),(1231,1089974476467519658),(1233,76473598085223930349969590),(1234,11812593803),(1236,1085498367919333575),(1238,8892402627796627103889),(1241,9298253519815964197066),(1243,106114684551321),(1244,1139544311555875029),(1245,127005942538390),(1248,1012735900393173226457181380626),(1252,102816284008602),(1253,1288059732078313497),(1256,1067477921022230682),(1257,1139547061408858300),(1258,16175087821),(1261,1504383700329660486),(1263,500916249596007452038377671161135122415682),(1265,11812593834),(1268,4464548965583463874585),(1270,1949911),(1273,2028448957264014187361745860968454),(1275,1071981519508463782),(1276,1441187618846318617),(1278,122060556165259),(1282,133605831155925),(1284,103366643802266),(1285,133606166700245),(1286,122060556288147),(1288,1094501717608415436),(1289,1094498966815457414),(1290,226505905635416),(1292,114912589840528),(1293,999918428382363802),(1295,8966135548799832473746),(1297,133605831139506),(1298,8966135551548611543186),(1299,1040432681274695830),(1300,8781668103664690380938),(1303,1040449725651321031),(1306,134706416558269),(1308,1040449725516693654),(1311,1035927976296177703),(1313,1179695),(1314,936845488912662575),(1318,12617969311018801094687),(1319,1094505566838505638),(1320,1035945574924869696),(1322,130854300278954),(1324,702640713217220636),(1325,73450730043779953600913542),(1328,1139547611231781052),(1329,12550791334),(1331,999910180568653971),(1332,130854434578607),(1334,67103352950441142543122578),(1342,122060555919499),(1346,1139532212565377168),(1347,136905507004591),(1348,1139547607875936432),(1349,15503081502),(1354,13624295558),(1355,15973818543),(1358,193521630584920),(1359,119311374590104),(1360,12953264273),(1362,130853696299047),(1364,1135033558256771143),(1365,9298276032309361516649),(1368,9150675058121249792105),(1371,819740354534367366),(1372,130302598029450),(1377,1094477526137757873),(1378,12550799535),(1386,842274297670353043),(1387,1094477526137757831),(1388,118211594469526),(1392,139103052218396),(1394,124258371362986),(1397,1022438075786420378),(1400,106114617417881),(1402,91284893901607603404111910),(1403,123315045737123898500644930),(1404,1071983720075223206),(1406,1094496770007195795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7427386090659 0x143419284370e2e 0xf0429e83dd0542 0xc0c21f82bd0a42) (w 0x34c0cc85bc8607 0xf7418182370032 0x10fc37382bd07f6 0x1034221879c8333)) (q (w 0x14840cc821d088a 0xfec00c853d0782 0x5ea0ccc2a1087e 0x10fc0cc84e1081a) (w 0xfec00c86af0542 0x8dc45b4303887e 0x1c5c18b897f0cf6 0x205438882b90d66))) (q (q (w 0xfec00c830307de 0x6661508199087e 0x117403b8a550dc9 0x4e40038a611572) (w 0x8b40f18451016a 0x253c16a80570466 0xfec29e82a90efa 0xfbc1f984e102f6)) (q (w 0x10fc1df87e3102a 0x44c3b640778542 0xeec4bf814f062e 0xdbc0cc851101a6) (w 0xefc476821d057a 0x1dc15083fb0032 0x285215cc367087e 0x141c21b82d58c9a)))) (q (q (q (w 0xf741c982b9046e 0x102415e83fb0032 0xa84476838502f6 0xae603b843f077e) (w 0x8dc21b858b05a9 0xe1415c85090a0a 0xf740bd88ed0812 0x144415083fb0032)) (q (w 0x10fc15e83bf0332 0x11243cb417b80ee 0x1aac152821d07da 0x15cc405890106f2) (w 0x2ac20085ff0be6 0x641ee80d30b16 0x66428882a107f6 0x1dc21f82bd06de))) (q (q (w 0x1dc22683248573 0xffc4b085ca85ab 0xba42f985d913b6 0x1024273864d0c22) (w 0xb541b5879d062e 0x87411b850d086e 0x14f41ee8959070a 0x1cf424d83fb0032)) (q (w 0xaf41e081990a22 0xae41508077087e 0xc5c199862285ab 0x1aac1b5838501e6) (w 0x13fc1f88325088a 0xb544a783b90726 0xdbc15e817b0572 0x144403b873d0db6))))) (q (q (q (q (w 0x10fc1fd80190332 0x1de15084b307ba 0x29405c83390599 0x41b783fb0032) (w 0x25fc069839311f2 0xaf41fd8019062e 0xfec00c821d06de 0x1640f4814e82f7)) (q (w 0xde440585f3080a 0x1f1442682cd0172 0xb320ccc36f057a 0xf6407687d1123a) (w 0xdbc11b8077068e 0x7a61508a87043a 0x61c293817b06d5 0x8740cc81e90012))) (q (q (w 0xe4c15088a5150e 0xed400c83b70772 0x5ee11b894f05be 0xe1415e88f700a1) (w 0x1dc16f83d3065e 0xb5a0ccc2a1150e 0xc5c0f4c36b037a 0xaf400c8199061e)) (q (w 0xed41c9817b0fda 0x240c1b7417b929e 0x1e0c1b5419981da 0xdbc4bf830f062e) (w 0x34c0cc83d908b6 0x87419f8677057a 0x5ec1b983bb1416 0xdba0ccc2a100ee)))) (q (q (q (w 0x34c18b82b992fe 0x5ec169857d057a 0x20dc00581e90332 0x122a0bdc199059e) (w 0xa840bd80190dde 0x118429f417b80ee 0x7a60a588448333 0xc6018811501d1)) (q (w 0x151a074c6eb01a5 0xc841fb82bd0226 0x3a208ac2db061a 0xc2074c2bd05b6) (w 0xc610180c1045e 0xc5c1fb811306d5 0xaf407480c18632 0x1dc0bd89930032))) (q (q (w 0x11242be40e98542 0x5ec4c98019043a 0x3a4089c2a100ee 0xa8c004803101d3) (w 0x5ec0cc8677143e 0xf5417182df0542 0x240c15e403180ee 0x3b44c9801901a6)) (q (w 0x25420687ef06de 0x5ec03b83d50062 0x8bc07341998542 0x21c046817b0332) (w 0x24c26784e30546 0xa8403b83d50062 0x7a4210408785be 0x102408a85d5115a)))))) (q (q (q (q (q (w 0x25420687ef070a 0x24c26784e30546 0xc404382cd05be 0xa8403b817b07aa) (w 0x201422a837a8063 0x264c00c81150baa 0x44c197807702f6 0xa84018833f0546)) (q (w 0x12d2043c0d305be 0x82c1c280e7886e 0x5ec11785570a1a 0xb3405c836e8333) (w 0x22b41bd80a50332 0x21c08a85d5100a 0xcbc19f82a30226 0x5ec4c980190062))) (q (q (w 0xc616f82a100ee 0x5ec286823701d1 0xe741bc408788a6 0x184406989270156) (w 0x10dc0f1841b045e 0x141404483850fde 0x102420684cf0a12 0xa8c33b84e306e2)) (q (w 0xf2c1b782bd010e 0x264c00c82df0062 0xc6150807702f6 0x25fc18b844f06d5) (w 0x5ec4c9801906de 0x34c15e82a100ee 0xdbc060897e810f 0x1dc0bd89930032)))) (q (q (q (w 0x138c15140c18542 0x122425485050902 0xa84187831706d6 0x21c06082b902f6) (w 0x5ec4c98019057a 0x21e06982a100ee 0x243421a81630011 0x1fbc247840d10ea)) (q (w 0xa9401883d7141a 0xa8403b817b010e 0x14f44ac821c8183 0x264c00c80870182) (w 0x21e150807702f6 0x103443a85851451 0xc41eb82a1091e 0xabc24340c180ee))) (q (q (w 0x12440c540e9846e 0x16444d83f68227 0xbfc183802f06de 0x44c2348a2901d2) (w 0xc41e9808702f6 0x5ec284402f80ee 0x1dc01883d30986 0x21c01782370542)) (q (w 0xb9c14987f0805f 0x130c45e40e9861a 0xc41e9817b0542 0x1f6c48d411380ee) (w 0xb3421b82bd1046 0x6411b89190a1a 0xa8403b817b1326 0x11cc0608385010e))))) (q (q (q (q (w 0x11bc244800b06d6 0xbc089847115ca 0xc450680090062 0x81c253402f80ee) (w 0x1324285816d02f2 0x1fb2060c2370986 0x11c05180c115ca 0xcfc017800314fa)) (q (w 0x264c1eb83d3141a 0xc4150807702f6 0x2a5c286402f810e 0x14f40bd8031846e) (w 0xbe01780870002 0x11e0f1809307b1 0xf6425181191489 0x2c023818304e2))) (q (q (w 0x116c22e87e30342 0x5e41dd847506c2 0xb4c281817302da 0x253c1fd853d015e) (w 0x1dc45e88a70906 0x21e150802f09c2 0x116422d80470fc5 0x21c1c188a7045a)) (q (w 0x11e150802f00ee 0x17b42dd827f084d 0x11c197827d06ee 0x116422e81a10016) (w 0x5bc0b48233045a 0x253c0438383041e 0x2bc12b88a70906 0xe4c1fd80190a7a)))) (q (q (q (w 0xbc2708077117a 0x190c2f640478542 0x3b419783770402 0x116c1eb83d304fa) (w 0x83c119822d08b2 0xe4c02380af04ae 0x22f41d68019129e 0xa8427088a70906)) (q (w 0xa8a043c02f00ee 0x11d4169845b119a 0x253c1d680870706 0x120c02384e1117a) (w 0x1dc150802f114e 0x11e06f8a9c805f 0x1004202831515ed 0x19cc11086c480ef))) (q (q (w 0x28e0de84de810f 0xe4c1cd82270031 0xaac05c84d88183 0x44e034884e81bf) (w 0x45629e80690fe5 0x224208cc3a111c9 0x1104005417982ae 0x1bdc213865f02f7)) (q (w 0x66605283e68317 0x1aa438d80f3025a 0x251c1fd80188343 0x1c6c07981a10e0e) (w 0x296a0d0c8970d52 0xdda0f4c00507f6 0x80640587fb080e 0x1c2a101c40d0129))))))) (q (q (q (q (q (q (w 0x542954207898e 0x4b403d81fd0426 0x18fc2b9855d0b4a 0x1cbc26a87ad09f6) (w 0x1c7c202830f0fba 0x8de05483ab0d9e 0x16940fe8213040d 0x8dc27a42078152)) (q (w 0x18fc20284fd086e 0x1cb41d582070bfe 0x81e33e82350dee 0x10dc39787dd09e9) (w 0x18fc43284fd09aa 0xd6a109c30f0756 0x5402e82378586 0x4b406b80d503fa))) (q (q (w 0x84c2b9855d0b4a 0x1c94202840105d6 0x2a41d586cf0e3e 0x135c0318596802b) (w 0x1e4403d81fb10ca 0x17dc2b9855d0b4a 0x81c00580150bfe 0xeac367871f0152)) (q (w 0x8d437b872d0cfa 0x17605f8996802b 0x2722031c48f149d 0x2d454442078faa) (w 0x282c47982a28427 0xca450c87868543 0x2622157c5890682 0x202c1ba42b98bbe)))) (q (q (q (w 0xb4e15281a68587 0x2be216ac6d1127d 0x6d410542d782c6 0x230c267416582ca) (w 0xb1c49a41b583c6 0xb1e0dc8ac483c7 0x1bf434181810ea5 0x614248837c85ff)) (q (w 0xc1e1cd87ac8607 0x2a44e58219101d 0xc9605c87468643 0xd6418f831d00f9) (w 0x2194200840501aa 0x231203ec2190756 0x21fa099c26f0266 0x148c3b8847f0846))) (q (q (w 0xe6c1bc431d87ba 0x282438c431f8556 0x1b5c13c81748653 0xbb43e041758eb6) (w 0x9640ba849d0942 0x5d63ad86d704b6 0x298a12cc48d0c5d 0xe840cf42798042)) (q (w 0xbb61e48538833f 0x1b0a19fc6370f01 0x123454b4359825a 0x2840de89810142) (w 0x209a1adc5110ee2 0x85c1b0c70502a6 0xbc3b780a1055a 0x2352156c7690472))))) (q (q (q (q (w 0x16e41fd87e907d2 0xab412b8281122a 0x1cac0d487690ea2 0xbc05081bb0cda) (w 0xd6c28887710472 0x1282156c0a10372 0x8bc10443719562 0xdee11c802e845f)) (q (w 0xdec3b788670ea1 0xe0e1ad87690ec6 0x12444a389ed0e8d 0x1caa1dbc6c30142) (w 0x90c0ba82570222 0x15bc2d5879110aa 0x1a241db856b0ada 0x1dbc55882ad0706))) (q (q (w 0x14441ad876906f6 0x2452088c0a106c2 0x8e4050870502a6 0x90e1f48a9c82eb) (w 0x254418982bf0535 0x15dc1fe815106e2 0xd54315862d0c62 0x215427e84f909e2)) (q (w 0x16d42db877f0f22 0x1b5c10b827f0b62 0x2ac43b1875b0e72 0x2a9420e42bf8ede) (w 0x13c4315857702a2 0x2842488791115a 0x1d1c1fd89148627 0xb044ed43618556)))) (q (q (q (w 0xd844a882e90536 0x18b42cd857702a2 0x13c41aa85970c56 0x17543ad873909f2) (w 0x107c0fb83588537 0xa6c31a877f06c2 0x144411c83130ada 0x2ac43b78763055a)) (q (w 0x7441ad876906f6 0x1d420eac11103aa 0x13f431e87e9153a 0xdec3b78ab103aa) (w 0x7e20eac35b0ed2 0x8641478689026a 0xafc39581d5041e 0xd6c3b4851103a2))) (q (q (w 0x8ec1bd876f055a 0x1c12088c1750222 0x2840a983fb064a 0x6940b0811082eb) (w 0xab405089470e0a 0x17cc01782428223 0x14f41b981110ad2 0x1c641ad87690ea2)) (q (w 0x2840be8185035e 0x74645480a08223 0x75629e8a550141 0x143408a84a50ed1) (w 0x247416d83930f52 0xaac23880c50ede 0x7443b1840f063e 0x15bc40285d703aa)))))) (q (q (q (q (q (w 0x5d4382812d0ada 0x1d4429e80a102a6 0x1dba062c1af0222 0x6be54e839b005e) (w 0x53605080590299 0x17fc2b981750259 0x5340d7876883a3 0x3141fd874703a2)) (q (w 0x1dba062c7510222 0xbc11e824110d2 0x54c56287050e32 0x4bc4db872b0142) (w 0x4463368175018a 0x3cc38c8ac50141 0x16408886a7018a 0x1640dd866c8223))) (q (q (w 0x446088814d8142 0x3b4050823d0651 0xf404241af84ae 0x7464148718810b) (w 0x5c37481330e55 0x3cc120804d0d4e 0x1d1c4af8a090e32 0x65c0a983fb0e0a)) (q (w 0x1d4406280ed0142 0x3140d781110d12 0xbc0e789c8809b 0x1c1405482151116) (w 0x31407680a109be 0x4ce0a681110d12 0x1da4382807d03f5 0x1fec3c885590fd2)))) (q (q (q (w 0x16e418e815302ea 0x8841d585b10b6a 0x4cc3b7899913d2 0x1d44050875b0e72) (w 0x13412b81110d12 0x9ac13781d080fb 0x314026807d0e56 0x259c3618113058a)) (q (w 0x17841a6404d8142 0x2860b08a6280fb 0x3160c186e10276 0x58424c81730875) (w 0x3160c186e1018a 0x2842088c52b0259 0x132099c40d13aa 0x1164026406380c6))) (q (q (w 0x536511804c8277 0x54e27d878b1141 0x231454481c51509 0x216c127417584d6) (w 0x2a240e2826b118a 0x23041258624835f 0x5d430d899f035e 0x5d613581830426)) (q (w 0x60c45189a30c35 0x1b140f586be835f 0x74633986b10d82 0x1d343a7843905fd) (w 0x7420eac753147e 0x5d4163800b00d2 0x9f20e8c1830076 0xaac1bc41eb8306))))) (q (q (q (q (w 0x8640fe85a3124e 0x28fc3a686fd0d06 0x5d42f3800b0ea6 0x7ac16381830076) (w 0x1d9410c869283ef 0x86442141f984d6 0x17b42d2806903fa 0x7e40a582ab06f2)) (q (w 0x5d42f381d10016 0x7ac16381830076 0xb1c005855503ee 0x7ae08d800a83a3) (w 0x7460c181d1058e 0x7de155831911f1 0x7e6163818303d5 0x251c33984bf0d89))) (q (q (w 0x7ec0e7824f01da 0xde42f685730b4a 0x274c22e842f054a 0x123c24c804d133e) (w 0xa24107816902ee 0x9f40c1826b038a 0x60c0ba803b0bce 0x5d404d81f903a2)) (q (w 0x1b9204dc26b118a 0x8c41458135058e 0x13204dc09b04d6 0x1f8c026417589a2) (w 0x7461d682f282ef 0x189a0f4c1e90099 0x19409580f1054e 0x13d447e870a81e3)))) (q (q (q (w 0x16447c80f30cbe 0x1a6452881991012 0x1ad41fd87230e42 0x4ae3fa80c50016) (w 0x19f4000853d0061 0xe4c1cd839d0e5a 0xa943cb8a508063 0x233c38580f31012)) (q (w 0xfec390853d152e 0x4ac37b80b902fe 0x1ad41fd87210d32 0xfec39087230062) (w 0x14f403485448063 0x5fe0df896e8257 0x1320ccc53d0f31 0x1eec36241f9905e))) (q (q (w 0x8ee1a0804c8427 0x132121c4cd0099 0x133c026424b8996 0xa2e206804c84df) (w 0x79a14dc7d50099 0x138402641e78966 0xafe272804c855b 0x132160c33d0099)) (q (w 0x77402642c7868e 0x79625981e483bb 0x1320f0c1e10099 0x22ac02641df83be) (w 0xbce259840e85d3 0x13217fc8eb0099 0x229c0264313923e 0xc964dc804c863b)))))))) (q (q (q (q (q (q (q (w 0x132194c7970099 0x1924026433d8ba6 0xd1e3ba804c8683 0x1f1a1a6c47d0099) (w 0x1b2402643558966 0xd6e502804c86b3 0x1321b0ca250099 0x26cc0264027804e)) (q (w 0xdce259860086e3 0x28d21bdca130099 0x13b402643838966 0xeee222804c876f) (w 0x132113c2270099 0x2b0c02643318662 0xf0656b804c877f 0x1321e9c5610099))) (q (q (w 0x12cc4e943e794c2 0x10364a4804c87ff 0x132207ca1f0099 0x256c026404b8096) (w 0xb2e165804c883b 0x132211c5890099 0x12cc320442f8a86 0x2be057804c886b)) (q (w 0x1320c7c18f0099 0x2bf4026424d849a 0x10fe259899e8877 0x13201fc03f0099) (w 0x12cc27444419026 0x1116476804c8887 0x16a2162c4b30589 0x1fdc02644498966)))) (q (q (q (w 0x113e2c0804c889b 0x132228c4b309d5 0x12cc1f44455913e 0x25604a804c87d3) (w 0x13222cc48b0099 0x2d402644698b4e 0x11be464804c816b 0xd2238c4990099)) (q (w 0x4dc02640358966 0x11d6277804c826f 0x1321e6c4b30799 0x1cc02641ef83de) (w 0x11f6259888080e7 0x234a240c9930099 0x12cc48a448b8966 0x306060804c8933))) (q (q (w 0x13224ec5a10099 0x80c0264345868a 0xa86150804c8407 0x1320dac1b50099) (w 0x81c02642a98552 0x128e2ee804c840f 0x132252c8d90099 0x12cc46042af855e)) (q (w 0xb5616a804c894f 0x6ba099c1330099 0xc402641af8966 0x1362b2865e8063) (w 0x10d2254c317121d 0x1b7c19344b385be 0x116421182f50902 0x1bdc11a819285eb))))) (q (q (q (q (w 0x1bdc11a825e8847 0x266076809884bf 0x185a1c4c3fb0711 0x25f427c44b59352) (w 0x28bc4b444c3842e 0x10242698330898f 0xa9438089510f46 0x6d2234c34708d2)) (q (w 0x9bc24b8535011e 0x1e8c29284d308e6 0x1c0443c82350872 0x1c0c23482a1075e) (w 0xfbc11d88b10716 0x17cc3bf881507d6 0xf7420085f70f22 0xd4402841b58e0e))) (q (q (w 0x14640583170102 0x53404a808f085d 0x1c21a8c3610103 0xc64381865b0392) (w 0x250c29c41c9862e 0xf540a6824708b2 0x91e11d83fb06a2 0x91c38489370f59)) (q (w 0xf5434a80ed0d62 0xfec1c880a50ff2 0xd1c37e83930476 0x22fc004424786a2) (w 0xfec47383ad044e 0xd440a681e10476 0x1c40e2813886c3 0x7c43d806f00e3)))) (q (q (q (w 0x1ac409680a50722 0xe4c20085f30ad2 0xbf4182822708ea 0x40408283f906f6) (w 0xfec189836101da 0xcf41ee83510476 0x17fc23c88b080df 0x1bf4037840107de)) (q (w 0xdec35882270726 0xd4411d83fb020a 0xe4c0da406f87ba 0xc4c37e83fb044e) (w 0xc1611d833d06c2 0xc14004804b0b3d 0xcc417483611186 0xc161a8814d03c2))) (q (q (w 0x1be18280ed00dd 0x1bf417d81c9121d 0xe4c1ad87b90546 0xdec11382b3003e) (w 0x91c16d8105054a 0xd44037845907aa 0x1b72037c23b07f6 0x298c0f541c980d2)) (q (w 0xfec11d81eb915e 0xc5c3078702848f 0x116c37e890f061e 0x8ec1fd8391054a) (w 0xe4c22c82db00de 0x1b7c1664305844e 0x116416f8a9d0e06 0x17cc37e82270726)))))) (q (q (q (q (q (w 0x91c358812d0ad2 0xf540768305014a 0x193a123c3fb0476 0x129413782c906d2) (w 0x2404680930722 0x11641ea8049048e 0x22024c23b07f6 0xb341ac810503d6)) (q (w 0xfec40a84bb05d2 0xfe20f5c0490476 0x1bf41b38107036a 0x7ac14e83b10726) (w 0x1c02083c3fb0092 0xfcc38482a1128a 0xc5c1ee81070d2a 0x12414e83930dfa))) (q (q (w 0x1c0c0f583b10e0e 0x22c41f782cc820f 0x3b4358812d014a 0x17fc2b9823b07f6) (w 0xf741c986fd0802 0x97c38441b58092 0x1a5432d83f3135a 0xebc358890100b2)) (q (w 0x10bc47380a5075a 0xfec37a81b50596 0x15cc2dd877d0476 0xe4c37e84010bfe) (w 0x41c244804907ba 0x196c4d68422836b 0x19e40968059007a 0x10bc1d683af014a)))) (q (q (q (w 0x1bfc1e482f70596 0x16ec3be86f90d96 0x10042ff855d0ae6 0x1241ee83930dfa) (w 0x7ae08384890d62 0x196c08d862f0db9 0x25e40048059115e 0x6d435881eb06b2)) (q (w 0x8ec1fd81070912 0x1f742c786fc820f 0x15a42f985110e12 0x1bd435886951202) (w 0x23400488bf093a 0x294113804907ba 0xa2c0f18931094a 0x8ec1fd810700de))) (q (q (w 0x17c23d83a480df 0xc34200831100ca 0x15bc2b485d70be6 0x1a541f982cc836b) (w 0x1b7410386f51202 0x1b2c37f81b500d2 0xa9402483dd0df2 0x1e416d8347014a)) (q (w 0x2435880bf0cf2 0x129403782e905c6 0x1bf4083822707f6 0x1be01788168093) (w 0xcca083c4910391 0xec37c86cb00de 0xb0a0dac3170092 0xcb409d85f3102e))))) (q (q (q (q (w 0xa641738371066e 0x173c2f082dd05ca 0x1dec4e082db0082 0x12401d86f90d96) (w 0x1061458317092a 0x20c42f9806f1539 0x1240da87010082 0x8c0b4827a8083)) (q (w 0x2c405b89f28047 0xa8c306870880df 0xc3c037834b07be 0x1314490840505d6) (w 0xec37c86cb0dfe 0x1be14589d50092 0x11fc1a084b50545 0xeea05bc28b13aa))) (q (q (w 0x13dc1898437053e 0xcbc22284d3016e 0x17dc405879106ea 0x1c1c40b806f0be6) (w 0xec14581330046 0x160c3f340238092 0x1be23f841d055a 0xd4c32d81c30391)) (q (w 0x205c199830f0632 0x8c38082cd00de 0x1be436580410e06 0x12401d80b1020e) (w 0x5b419440238dfa 0xa94155870100c6 0x8e024803b0046 0x1992020c7f50189)))) (q (q (q (w 0x15e42df4025804a 0x2c60c8813e80df 0x13f2083c3dd0659 0x215c3b94133901a) (w 0x1fc0e782428277 0x1fe0a482a50852 0x486098812111f5 0xebc02781311091)) (q (w 0x32c06880dd01fe 0xa3a027c1830006 0x32c071813102e2 0x3aa06ec1830006) (w 0x32c09880dd0462 0x37602781830006 0x29a022c0450241 0xb62053c003023a))) (q (q (w 0x49c1f6832b070e 0x11ac06c8045014e 0xa1c0dc800102e6 0x13c068813101b6) (w 0x60c00180cb01ba 0x18640008a7c808b 0x60c00180cb0262 0x3fc06e8045023e)) (q (w 0x11409881f2808b 0x1160c180030196 0x2082027c3ad14d9 0x1e1448040a7839e) (w 0x35a068c0b90b86 0x36617580d5046e 0xd4a06dc4d310c9 0x1b1c18787b1037a))))))) (q (q (q (q (q (q (w 0x3761cd8307080a 0x3e2071c3fb12cd 0x1ada07fc7310172 0x230c137411d80d2) (w 0x48622e842c823f 0x1b8a093c3fb01f1 0x4fe294813180d2 0x16fc0d48257067d)) (q (w 0x130a0b8c2170506 0x10dc12b83f5013a 0x11fc255833f0c6e 0x4fe09f86b6836b) (w 0xc3c21b831b0cc1 0x1ecc186841b00b2 0x2e407c85e90bae 0x1cc414b82930522))) (q (q (w 0x1cf209fc13f0e6a 0x298c3ee870d0a22 0x106c0a4830f086e 0x175c3d9830d0842) (w 0xa5c14982910bd2 0x4fe09f86b68373 0x1b8a0e4c02f0e75 0x27b409f411d823a)) (q (w 0x1cca09fc11d091a 0x7ae2ec81e38ef6 0x18420f1c5d703c5 0xbc39d895103d6) (w 0x1cd414b82930522 0x4720f9c13f0e6e 0xa440f5420792ce 0x7ae09f87370526)))) (q (q (q (w 0x5240f98a630239 0xa5c0f586110842 0x17a20f5c7350522 0xa4435b80ff03c6) (w 0x27b409f87370526 0x3fe08e81eb0926 0x19fc39d80a5045d 0x20141ce839b01f2)) (q (w 0x1dec18b85d51022 0x1be414a82930522 0x1be40ee873101fe 0x72209fc73301fe) (w 0xa4418b88110736 0x4fc39982950526 0x89209fc7370e62 0x72607f86f90516))) (q (q (w 0x1adc38689010d35 0x2405284a3093a 0x137411d83fb0576 0x12a20f1c0ff0df2) (w 0xa4c14882270726 0x7ae39b813f0e66 0x176c2b981e3027d 0x1cdc14987330ef6)) (q (w 0x7260e481eb0522 0x2402582e30499 0x1cd431c828b089e 0x22b40e4873b12a2) (w 0xa4c148877b0baa 0x1ccc07f86f9052e 0x4fc11d83fb0e6e 0x1be20e4c973027f))))) (q (q (q (q (w 0x72409880ff0146 0x3e209fc6b7027e 0x3e639a83fb0372 0x1dec2ea8805024d) (w 0xa4c14880f90e6e 0x6143e540f98e66 0x3fc37c85130e1a 0x47407c80a5027e)) (q (w 0x476465800881f3 0xa0a07cc0f9040d 0x3e2093c5bb0c26 0x4fc289870d0142) (w 0x1adc09880ff0df2 0x57c0d6811c81f3 0xc7c4e088ee81ff 0x1ef41f483170452))) (q (q (w 0x1dfc2ec89270c6a 0x10e4155841f0c22 0x1e426e888d0032 0x3fc3668009005e) (w 0x6b4289814902be 0x47607c841905e6 0x10e402384b70de5 0x1ef41f48047862e)) (q (w 0x38c00c802f111a 0x1f208ec11d14c6 0x6ec08a407d88f6 0x4c619184ac822b) (w 0x1f5a09fc7b50e2d 0x284447415f80b2 0x3fc53141b98a26 0x6e4179815f01ff)))) (q (q (q (w 0x144c08e813e8373 0x70c0af411d90da 0xbcc07f811d03a6 0x6ec0d241c98922) (w 0x7240dc81610922 0x7262f2800a8373 0x9e444b41d38372 0xfec00485ef0d8e)) (q (w 0x78e2878393058a 0x27f44b9877708d9 0xfec0f1818905c6 0x225a0f1c48f058a) (w 0x28e44c186c71392 0x1400381030686 0x78e28782c503c6 0x2c0f5c50f04c9))) (q (q (w 0x78c16282f30606 0x6e444b41e38c8a 0x12c20dcc50f0d8e 0xdcc04784a71162) (w 0x6e416283fb04aa 0x298c44b41b985be 0x1b1c16283fb115e 0x40c1e880090a1e)) (q (w 0x6e617182c50372 0x6e421a8973090d 0x6a44f141f387f6 0x2154034849f0016) (w 0x1d5454e83170bf2 0x78c29388590d8e 0x6e421a84730a1e 0x12e42ce41b983e6)))))) (q (q (q (q (q (w 0x864054837f0802 0x143c0c2862883c7 0x22c20dcc1b9058a 0x38c0e441f3878a) (w 0xe3c159800881c7 0x14cc22183ad066a 0x14fc0f984570962 0xb7c07181b907f6)) (q (w 0x290c038858c8393 0x1a413b407180aa 0x1f840b182f283e7 0x220a0b1ca630012) (w 0x1c2103c2a30676 0x290c3ec808b005a 0x58c0058355040e 0x38c0e4890b110a))) (q (q (w 0x221400483fb0372 0xb61fd80e30392 0x58e0f980690425 0x1ef40e4c3ab03c5) (w 0x122c35987ff07ba 0x23406380bf07aa 0xbc44680090686 0x952063c3fb0a26)) (q (w 0x40c442808f08ca 0xfec06389ed0012 0x29c02940c7805a 0x1b0435f814b03fe) (w 0x17fc2c985a500d2 0x214c038830f0806 0x119448583d707ba 0x14052837302fa)))) (q (q (q (w 0x2c08d80c30036 0xb406380c904f2 0xfec1aa848f0912 0x1df453640538372) (w 0x29e08083c700e2 0xb3c0b7850d02c5 0x4e4193806d05a2 0x154521885300e2)) (q (w 0x40405381af084e 0x1224247835500a6 0x32400281b907f6 0x9e400580c30036) (w 0x12ca00dc02d018e 0x6c4f6402d8906 0x10d200dc3fb0932 0x62408289fd11e2))) (q (q (w 0xfec00d82e301c6 0x14f4534401b8372 0x156145808280a7 0x1b6052820b04f9) (w 0x8b40ad88930865 0x1432038c44b0a7a 0x14c0c2881f0de2 0x2a5c21940838a7a)) (q (w 0x17cc4058379054a 0x29e05c81570a7a 0x90a063c28b076d 0x524145847110c6) (w 0x1e440fd81fd039e 0xa8415840e38a9e 0xe4209cc3fb0546 0x56e1fd82b70476))))) (q (q (q (q (w 0xa8409c82c10719 0x7b40a6413987f6 0x4e417c804b085e 0x4e6145848f02b6) (w 0x20220a6c18908ed 0xe6c15580f30666 0x19a432e86570ca6 0x58e07c80590822)) (q (w 0x5be03583fb0032 0xe6c0d7c33303ed 0x1afc36286ad0caa 0x1ac1fd801902de) (w 0xa2c0bc416f81f2 0x5e601c800102de 0x78e000822b0891 0x19aa0afc15f08a1))) (q (q (w 0x57c0bc41ed80b2 0x5e620886c482bf 0x1f5c1fb80b702c5 0x6bc35f416380b2) (w 0x114435686551516 0x58e07c839b02c6 0x5e401c815f0a7a 0xfda0d7c3fb0032)) (q (w 0x7ce29e87d7016e 0x247440487430cb5 0x3cc0f986690556 0x296418c865d0caa) (w 0x640bc839b035e 0x57c01c800107f6 0xe74202415f805e 0xc040b1816e82f3)))) (q (q (q (w 0x1acc36283190a26 0x6429e80590d76 0x10f20b1c3fb005e 0x64337831f013a) (w 0xbc47f8315062e 0x3841f085c10c2a 0x20142f9840107ba 0x1ac18a83110f22)) (q (w 0x20b447f856d0ad2 0x199c32980f30156 0x94328865d0caa 0x640af81630cca) (w 0x2182012c0f907f6 0x3dc4fc825b00ca 0x1a406283a901ea 0x1a4434a80ab11fe))) (q (q (w 0x6434786a10d2e 0x10142ff85bb07f6 0x4d40bf409d81f2 0x22d40b6801c818b) (w 0xadc031401d845a 0x120c19284c680c7 0x38624781f90516 0x860ad802100c5)) (q (w 0x624247828b06f9 0x3d626d890280c7 0x24e049808d0f6d 0x7a20adc103110d) (w 0x19403e415f811a 0x15b440284db00be 0x57c3a280b9128e 0x1b0407686d500f2))))))))) (q (q (q (q (q (q (q (q (w 0x3e40ad80930e06 0x1e608188870406 0xec43b586330e9d 0xdfa03ec3dd0726) (w 0xf743b5874f0f1a 0xbc343876b0432 0x2fc047826f09a6 0xb1c03c83d5085e)) (q (w 0x1e4102836a8127 0x1e94262415b858e 0x1d3c0ad86a51202 0xb1c03c83d507ba) (w 0x1b0405c876b0e2e 0x1c0c01780930e8a 0x1d3c14580128127 0x113c002836b02ee))) (q (q (w 0x24e163809303be 0xa6c0ba846704a9 0xb1c1ed8093000a 0x51a049c00700f2) (w 0xa6c0adc0791392 0x2baa0afc005000e 0x2a8401241639186 0x864343892f02db)) (q (w 0x1c0c3b5820f103a 0x73c0ef870302a6 0x22243b586c10e8a 0x134c04983fb005e) (w 0x20720a9c15f06d6 0x1a94005868715e2 0x240448b85ad09f6 0x202c2b987b30c6a)))) (q (q (q (w 0x2e418f85ed0bd2 0x5be204876b03ea 0x83c11083970d0d 0x5de0c18729000e) (w 0x95c1ee89d10a71 0x1ca40bb87fd0a5e 0x1d840b787030306 0x134c0a981750516)) (q (w 0x1d3c3a282c700f2 0x1dac1b587170d82 0xfec0af802f1112 0x13cc20d41538126) (w 0x17a42d287b31142 0x2e40b7831f0bda 0x10243b084db0e06 0x92c22281cf03be))) (q (q (w 0x1dac444815304de 0x1b040af8717005e 0x24c1fd87450e9e 0x26c42c4093858e) (w 0x7941fd809302a7 0x57e0fa8093103a 0x18d452684b709f5 0x22842d187fb124e)) (q (w 0x24c3b5888902be 0xfec3a286c1039e 0x69c184817882bf 0x5be3f489270d0e) (w 0x6a40058ac5110d 0x16c4049828300d2 0x1d1436088a10ff6 0x3140f6417587f6))))) (q (q (q (q (w 0x5d4394816f0002 0x1b043a788a10b46 0x221a062c3fb0e8a 0x614016415382a6) (w 0x854343800110b2 0x24c1fd81530e52 0x221c0e7815f018a 0x1ca410a8687129e)) (q (w 0x314107850902a6 0xfec0e7809302be 0x1c0c41d888682a7 0x14003809302a6) (w 0x5be443809282a7 0x22c20bac2570b7d 0x239c44a80051306 0x54c03c8097000e))) (q (q (w 0x253c2d9417782de 0x5c03786870ed6 0x5e381843f04ae 0x5c122845f0a69) (w 0xf741ed88e7039e 0x19ac42c87290e9e 0x26c4b3800b00b6 0x76c0bb874510b2)) (q (w 0x25c0a9816f112a 0x1c00280891306 0x51a00bc09300f2 0x1a1a037c0791412) (w 0x114c10a850d129e 0x9ac29683350e52 0x3141078859005a 0xe0c38183d502be)))) (q (q (q (w 0x25c00b883b048a 0x14037815b039e 0x221c0498079000e 0x7bc29f40178126) (w 0x1be07c847a805b 0x265203cc0f913bd 0x3e4077408981f2 0x25e07c83a48127)) (q (w 0xcca062c0f90325 0x3e403b40ef81f2 0x44607c811080ef 0x142078c0f901e1) (w 0x3e406c405181f2 0x3e6080846e81b3 0x3820a3c2e112f1 0xadc00480630312))) (q (q (w 0xe040a3406383c2 0x18c12a40e1875e 0x8ec1c481b30096 0xfec00380cb01c2) (w 0x5c00440078306 0x952003c00700c7 0x38603181b30096 0x239c2d7821f07f1)) (q (w 0x8ec0d9804b07aa 0x38403181e1008a 0x10ba003c3fb000e 0x98a003c0070366) (w 0x4d447a845905fa 0x89c1d780590cd6 0xfec11d8391003e 0x14dc15f83bc803f)))))) (q (q (q (q (q (w 0x1db41ee826b069a 0x8ec1fd87ad0802 0x1d3c00382270726 0x1a1c4e585690be6) (w 0x1c0c18703003e 0x14dc06d876a803f 0x1db41ee826b069a 0x17cc3a787ad0802)) (q (w 0x1a1c2b685690f22 0x7c05280c3025a 0x1c0c35282270726 0x40407680070306) (w 0x73c0fd401f8d82 0x134c2ff826f0b4a 0x1dac10c807d0802 0x12ec02786870e9e))) (q (q (w 0xe4c05280c307ba 0xf6c21783d511ce 0x1400f823b044e 0xfec0c18703000e) (w 0x31401e812c800f 0x17fc2dd85730aba 0x1c0c343840110d6 0x32406183dd009e)) (q (w 0x10bc1ea88e7014a 0x8ec1fd86d50eb2 0x7e1138393002e 0x17cc06a810d0801) (w 0x272c2b685690ab2 0x11610a80a905e2 0x12e0ee80c90419 0x209401481bb0015)))) (q (q (q (w 0xbd4441866b05f6 0x24e43b6805907de 0x22c23a83af103a 0x40435280450d0e) (w 0x1c394801f01da 0x1c0c11383930e9e 0xfec11d88af0096 0x124422a40078d82)) (q (w 0x19ac034800b0376 0x1c00486c100b2 0x60c3fa4007802e 0xa61fd84a4803f) (w 0x2212020c1830081 0xfec220404587f6 0x13e24982d68097 0x1b12031c3fb055d))) (q (q (w 0x1a3a03ec8070b8e 0x32635a86c704ce 0x23e418b80a306d5 0xfec00c87550e86) (w 0x215c34682390002 0xfec0c1872f0442 0x202c184837881ab 0xc3c05587730232)) (q (w 0xc5c3b6802f01b7 0x162c0c1872f0a7a 0x1dca070c0190d1a 0x15740628221005e) (w 0x17fc07b85bb0ae6 0x2ac070840511fe 0x1b6c3af868d0b16 0x60c39782390032))))) (q (q (q (q (w 0xa942e484a081c3 0x17e44bf81a910aa 0x14f454e83170256 0x18ec0dd8ac481db) (w 0x39607283028203 0x40601781010c51 0x2aa42ff8161024d 0x60c397897f02f2)) (q (w 0xc5c06d813e821b 0x1a340708221021a 0x1cbc3b9874b0a7a 0x20f447740db8306) (w 0x7c41fe84371556 0x1e8413f828309fa 0x1cbc3b986db0ebe 0x8f438e40e18306))) (q (q (w 0x2944c188ff108e 0x5841d48a2708c6 0x1e44070820f0f8a 0x16ec2f9880b0bee) (w 0x1d2c18b8a9d0bfe 0x60c397889701b6 0x1b1c3aa81010276 0x11c02840e187f6)) (q (w 0x1e4407087670452 0x1b6c54e85f30bee 0x40409d87730e96 0x36a070c75507f6) (w 0x225c3aa813b0672 0x4361fd86c70202 0x1dcc4058743063d 0x40409d889701b6)))) (q (q (q (w 0x1d2c3b386c70eaa 0x212c004411987f6 0x4343e2871d017a 0x10dc27e820f01aa) (w 0xc3c0a781c3095e 0x14f42f98635080a 0x4ec44b80db0ee6 0x1db436387550202)) (q (w 0xfec3a58aa901c2 0x18bc33840d58232 0x1db406a816100b2 0x1b1c29e889701c2) (w 0x1094093863e81ab 0x9a421b842b10ee 0x70c177851f095e 0x4ec29e830f029e))) (q (q (w 0x1b1c1fd874b0172 0x35438482170eaa 0x38a06dc1010ee6 0x1e842f985f70402) (w 0x85c06d80e1880a 0x40409d87730eaa 0x1b1c06a87090172 0x38206dc3fb0e96)) (q (w 0x3863a587090172 0x4360a78231047d 0x1d5408680a70809 0x962053c74b0e12) (w 0x12bc21b81810292 0x864070830f029e 0x1cbc0e080a70d1a 0x1b1c3a5853d01b6))))))) (q (q (q (q (q (q (w 0x40409d87730eaa 0x29e06a870907f6 0x1a3431d81bf1275 0x83c10b82190e5e) (w 0x29c3b6831701c2 0x1dcc3aa86c7112e 0x1c241fd81010276 0x39c25740a781aa)) (q (w 0x1a400581c304b2 0xc3c18b87b30eda 0x16447c85e90ce2 0x29c3b38aa9063e) (w 0x4ec06a87090172 0x1b1c3aa81010ee6 0x29e29e83fb0e96 0xd4206ac21901b1))) (q (q (w 0x6142c340db868a 0x1c74034800b01c3 0x4dc10440e78d8e 0x22080c1dd0782) (w 0x8240c285990336 0x39c44b81dd0782 0x13ea073c6c70472 0x442086c217080e)) (q (w 0x35c03d83790022 0x168c2ad8553124e 0x24a008c0a91142 0xf406b807b001a) (w 0xf60e18980801b 0x45a03dc1870c15 0x2fc0f440938a7a 0x2fe0e1800a8153)))) (q (q (q (w 0x4460b381730865 0x32a03cc0790659 0x1fa40bc411781b6 0x146c2d64119861e) (w 0x16ec0ba85368257 0x10143d085ff09a6 0x20ac0298566826b 0xfec01785e6826f)) (q (w 0x4ec04188968277 0xfec2f386730726 0xec00e80188107 0xfec2f38083073a) (w 0x143c053401d8726 0x1aec089802e8107 0xfec2f3801d0277 0xf0c0ec89e8803b))) (q (q (w 0x61408a413f87ba 0x1a402c800b0cc6 0x4561fd86b90032 0x134c29a812104a1) (w 0xf0c4f4837f04ae 0x1eda090c22107ba 0x235c3b5414790fa 0x1b14089871a829f)) (q (w 0x11420adc51302a7 0xc243d0415f83a6 0x18841ae8379096e 0x88428780a7027e) (w 0x14bc1a485f2827f 0x22cc1af416191be 0x12dc15c87a104ae 0x4fc0b083dd06ba))))) (q (q (q (q (w 0x143c053801d07f6 0x4f445c413f8442 0x225a09ec791100a 0x16d409f86bb0e92) (w 0x4f600e8221027a 0x4fe020815b02be 0xc7c0b083dd0c41 0x1ef4091886d0ef2)) (q (w 0x54a0afc513003a 0x13d20b0c513027a 0x2944005897f11a2 0x58439186b5003e) (w 0x4fc179815302be 0x29c289818307f6 0x187c29d413f8a1e 0x111c00586c106be))) (q (q (w 0x26ec09087af00a6 0x1ad404386c5003a 0x51c1ff40538306 0x11fc0a688d108ee) (w 0x1afc02386c10243 0x1aec362805305e6 0x4fc05280ab0a32 0x4542878513014e)) (q (w 0xc82029c01d07f6 0x72410c801101e2 0x11443668713097e 0x4628987bd0916) (w 0x5639180150d69 0x56c008809b027a 0xec13e850f014e 0x461fd801d00a6)))) (q (q (q (w 0x16ec2b9855d0189 0x5e447f85ff01ee 0x31618785fc80a7 0x16e206cc0d90801) (w 0x11fc0b885fd0232 0xc02540f18a7a 0x12e15281108007 0x2662088c0ef11f1)) (q (w 0x5e412b85ff0b76 0x134c197840c8233 0x17b431f885f1172 0x4f611081dd0f1e) (w 0x24034804f0015 0x13e1458003089e 0x14f4034817b0821 0x42c042413f8d8a))) (q (q (w 0xd3c2b988e9047a 0x13ec15c837f0c7e 0x424197844509a6 0x10454580858442) (w 0x21fa020c01d07f6 0x1e8401284d307e6 0xd042fe830f0646 0x14a085c53d08fe)) (q (w 0xc5c38a87570da6 0x51e0558221028a 0xdc1bc83f30c41 0x2ac11084db01ea) (w 0x10407ac147006f 0x4fc08a82210216 0x1afa0a3c01d0022 0x51c360835f0f3e)))))) (q (q (q (q (q (w 0x10400e82210216 0x106008813f022a 0x10435a80590315 0x1060c181f50a7a) (w 0x27a40a3c51d0a5d 0x43c0a6c2210a46 0x60c00e8041014e 0x462020c115027e)) (q (w 0x11fc2fe87df061e 0x2a2c35f81450d82 0x8840a6813d01ce 0x213a073c1dd0a7a) (w 0x7402080e7003e 0x7e08a813f0022 0xafc004830b0545 0xc222844f120a))) (q (q (w 0x1a7a020c53d0516 0x202431080f307e6 0x1aec1fd873f06f2 0xaac020874c81cf) (w 0xaf4084832f01ce 0x1aec055813d0e22 0xfec39f8011003a 0x7c39187530442)) (q (w 0x904401401f8306 0x15b41528947034e 0x14f414580e30b8a 0x7ea020c219015a) (w 0x18d4055c5a506ae 0xa2c21540ad8c7e 0x100400780d48213 0x16942f980d703fa)))) (q (q (q (w 0x17b440580f70aba 0x3e0d3891d12fe 0xda06ac53d0211 0x14c042810b062e) (w 0x4400e815d059a 0x1b2c1fd827d0076 0x1ac437a87070dfe 0x9cc43d4037803e)) (q (w 0xc5c47f80f3013a 0x1bd429e80b70e06 0x72c381409d8d62 0x25fc32d830f062e) (w 0x27206bc2ab03ee 0x35c380828b085a 0x1ac400880370dee 0xfec01d827d059a))) (q (q (w 0x29a01bc01d003e 0x14441878317029e 0x1b6438d86c500a6 0x21407a40538eba) (w 0x53405380f107f6 0xd7c47c4085803a 0x3c40428a8b0cb2 0x574029814d014e)) (q (w 0x9f401d8011003a 0x14e01b801f07f6 0x5242d2835703fd 0x2a7407685ff0be6) (w 0x29c29e80b70ed6 0x1daa042c6c50a22 0x19bc18783170396 0x1d9415581f712fe))))) (q (q (q (q (w 0x1b1428880a7010a 0xb4a042c72d0e36 0x86402080d50282 0x1c2c528800e8083) (w 0x27610c86cf0e4a 0x35e0a0831f0e29 0x86426d86d5001d 0x17fc05585f2801f)) (q (w 0x10dc146800f153a 0x35c056841709fa 0x8641fd8041013a 0x72c32a400f8a2e) (w 0x23e40fb830f06be 0x2a2c32c86b50d7e 0x1574006400f801e 0x69c48e83070bda))) (q (q (w 0x38c152856d0bee 0x36288821901aa 0x1942ae85f301b1 0x25fc2f6880b00be) (w 0x3410e81a7123a 0xdbc24d85110d9a 0x21410c800f014e 0x9f401d801d00a6)) (q (w 0xdc00f801107f6 0x3408986b0801b 0x44c006400f803e 0x18d40958400806f) (w 0x69c40581410be6 0xdc3628a8b0cb2 0xfec01d8011003a 0x3c0068239003e)))) (q (q (q (w 0x11c4197807e801b 0x1c8a007c0d5088a 0xaac3a780e7051a 0x10dc007874d0f12) (w 0x2b42d684fd09a6 0x86435d8711057a 0x1bf435d81130ea6 0x4400e827d001a)) (q (w 0x361fd801f0076 0x153c402810d06ed 0x44c3ff400f8f22 0xd4a008c00d0ce6) (w 0xc5c3438069017e 0x7dc47c8651061e 0x13c342401f8556 0xfec340801d003e))) (q (q (w 0x2b5201bc00d0d06 0xbfc206808d02c6 0x40410480730012 0x10625181dd0782) (w 0x1a142008819063d 0x10410780c70a46 0xdc05380d303ba 0xfec340868b003a)) (q (w 0x4400686830ce6 0x17dc54e8686806f 0x7c34280e3016e 0x13e08980d28083) (w 0xdc33c82350082 0x1a2c00e853d0022 0x1a0c33983fb0d02 0x1eaa008c00d0cfa)))))))) (q (q (q (q (q (w 0x76c179883b152a 0x1b410489bb02b2 0xfec13e80a50a7a 0x1a1c3d78446806f) (w 0x74070800b0f92 0x9f4052867d0d06 0x1ffc01b820f07f6 0x1a1a020c00d0022)) (q (w 0x1a1417980470242 0x1a0400e87ff0082 0x29400686830d16 0x1061fd801104fa) (w 0x1a1a029c0030c05 0x3bc187831711ae 0x8240ef80530d0a 0x19d400e820f00da))) (q (q (w 0x29400686830d02 0x1041fd801104fa 0x113c0b2800880a7 0xe29e828b0006) (w 0x1a2c00e844d0215 0x294006867d0d06 0x1041fd801104fa 0x1443d0405f80a6)) (q (w 0x1a1c54e83170be6 0x14c001868500be 0x1a2c33a801d0082 0x29400686830d02) (w 0xe1fd801104fa 0x34a020c00d0799 0x9f40018041089a 0x341fd8011014a)))) (q (q (q (w 0xd5c2a588908007 0x17fc2f9800b0b4a 0x2dc3438a9d00d2 0x7c34287ff0516) (w 0x7429e867304fa 0x1a0c0c186790d02 0xfec001809b0cf6 0x13c3394003801a)) (q (w 0xda001c00d0006 0xbc001400d845a 0x112c02a40118226 0x7f200fc3fb0a7a) (w 0xa1201bc1270292 0x1b0420587c9054a 0x143c053848506be 0x1aec03886b1042a))) (q (q (w 0xfec35c8003003a 0x9f2020c0110d6a 0x12141af88f9001a 0x1964017850f014e) (w 0xc00e86bb0d72 0x361fd80410022 0x10600680111515 0x1b0400580570a75)) (q (w 0x121405a84df045a 0xc00e83fb055a 0x65447c404f8d76 0x2b541df80a508ba) (w 0x2411687d3089e 0xbc41f84a306ca 0x1aec001801d009e 0x1ad41fd86b90cb2))))) (q (q (q (q (w 0x36020800d0022 0xc3c1af80930ca9 0x196413e840b03ee 0xec35886bb0d7e) (w 0xc00e83fb001a 0xba006c0410022 0x20c1fd80030136 0x7e001801f001a)) (q (w 0x106287809b014d 0xc3c1af81c50abd 0x19640fb88f90caa 0xc00e80110d7e) (w 0x60c1fd827d0076 0xc09d800d003e 0xc00886728007 0xc05080008007))) (q (q (w 0xc4678000801b 0x761fd83e90023 0xfec01d800d0031 0xc00681e2803f) (w 0x5c454e8716801b 0x48c00785b50bee 0x44c289848b111a 0x22a2027c50f014e)) (q (w 0x13c05c848b030a 0x2e400785b4809f 0x15c437e87110e92 0x3402787530e46) (w 0x144c00e80030002 0x12c47c400d803e 0xce40cc835f014a 0x1f3c001853d0a52)))) (q (q (q (w 0x1b02007c513032e 0x2a7406e8437007a 0x16e43c887e910ee 0x201c35887490b6a) (w 0x11443c9868f001e 0x3436286b50d76 0x7428780a7003e 0x206a006c0030002)) (q (w 0x143c053882b129e 0xc000800d005e 0x23fc04c8908801b 0xc0eb8338801f) (w 0x197200ec3fb0076 0xc00088cf00b2 0x233c388401f8a26 0xd4c16d87a6807b))) (q (w 0x1c3c15582c50fca 0x7429e87150e36 0x417983fb035a 0x23f428987110006) (w 0xc000800d0386 0x1d803e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14966702233),(1,1826968),(3,1080982120619196528),(5,1425454),(6,127008559857779),(7,544754671618522574629923708950),(8,1827003),(9,74962256289212361784475745),(10,9150449851754152353856),(11,16107331696),(12,14362820694),(13,1761395),(14,9150670550678566232095),(16,127008022519922),(17,6863008513227921547287),(18,122608030023824),(19,1121530462801936498),(20,118761685434482),(22,999901933895573618),(23,2039994),(24,1004408280489803840),(26,1121512319182119027),(27,1072149774553597796582104162326),(28,1179744),(29,14362787926),(30,11744837690),(31,1099002566376079474),(32,1004420377601335411),(33,4169450602750603173935),(34,118211057508499),(35,36574249303442874983710807),(36,118209714733110),(38,9150449851753615007760),(46,118207768879242),(49,118211526918258),(51,106115557187614),(53,16107307089),(55,1841990940500246534),(59,15054128499942016950360),(60,500954132654754361014764268051952931831880),(61,130857722830987),(62,74960485185537028854874142),(64,124259243548786),(67,1116976274834137118),(68,14942425704640249831496),(69,999917328266371207),(74,124255217016946),(75,15052993577442018426905),(77,139102583791803),(81,132506117922991),(83,16913260668),(84,1035946122064060530),(87,1139547609687883890),(88,1342132616232787978),(91,1139543212849684594),(96,6862796847897752903769),(98,596759038729228549667041058872),(100,96723363592960381536296990),(103,67102836166825372690341910),(104,26296534919090934823247901),(109,1017931725500735602),(110,871562683474723135670792208413),(111,31435871731103500308176927),(114,76171514132202620955517081),(116,100948995705517228201410630),(124,842273747042017394),(126,102816619348115),(127,124257364795567),(128,846779546632380530),(131,193528878473313),(135,105565599539264),(136,282281462375986494279235715106),(139,68312241727916948677771378),(141,12214255663),(142,8855473085561743728755),(143,9150580471538992431218),(152,8892402629995918655633),(153,1544801199621603384),(154,5131994359914743292633194414145591),(155,76473745573595481044902063),(156,127008022642802),(160,849264348114804446113095409689),(163,37783396411922746649845816),(168,23757471843),(181,2398346971951317467174),(182,1004408832259227801),(184,11807055750379109621815),(193,1581239),(199,1139547610426032242),(206,11142342363015744405542),(207,12618117929805699014681),(208,86447346691911527884062751),(211,12618009843414642122777),(218,626470506440477099446680166455),(220,16913195123),(227,869298094524825752),(230,16174686255),(232,1139547609352470712),(234,614090803521047506708350033967),(238,102816619585650),(243,100067571810419),(245,16912375855),(265,1116976276981882910),(273,9150621010532305518689),(275,118761685311602),(279,1121496924475826326),(282,1116998272919207993),(285,14430134386),(304,123624471534807940591976482),(310,34154552733074675485499430),(318,117659959230487),(325,15504007282),(339,53332153016342),(340,139104932790386),(342,139104933027954),(346,74958713987363625830318110),(349,8486502191235264069766),(350,16912957536),(355,14161174642),(358,138550948839478),(362,623996741539576004203577925746),(372,118211057238130),(374,1139540461721452699),(377,15436898419),(380,130857051988138),(385,1135039062660833455),(398,1139547610761887858),(399,12618117938603604238358),(401,132505379938449),(406,193521630584924),(412,100617059246230),(415,139104395690160),(416,139104060350578),(422,1139547609486778482),(424,1017931725769457778),(431,131947905556510),(433,8855473083357954695207),(434,136901748514951),(438,4169401060404111015983),(439,16912957470),(441,6899902032168378056819),(449,134705007009907),(450,138553901662310),(463,16911917086),(470,136903762043084),(471,119311441690777),(480,842274297670066290),(486,138548666589208),(489,842274297670320242),(498,11843201539279130247199),(499,1139547610761625714),(511,1139547061005811827),(519,8338874179505261527154),(520,136349106503711),(526,1139547610761724018),(531,12885426223),(535,118207835979890),(536,8486502173637977514081),(538,129755929460851),(541,999920076105867378),(543,846779546498056307),(550,102816619348082),(552,12483190814),(571,139104396001450),(574,8191318250108308570227),(576,120960776331378),(588,14899691635),(593,102816619257970),(595,116010692010099),(608,138552827338838),(650,105562780467231),(657,4612231005115496538168),(672,193521630511134),(676,864791192133902366),(678,1842027226665943074),(680,1445717610041311280),(689,12886081600),(696,1116998272918749241),(697,3547423),(698,217711624732730),(701,1346631267655188514),(703,3252579),(714,16912375838),(722,3547447),(727,1139516821147566234),(733,3547457),(735,1441218405574606903),(742,1589895470011703334),(744,130568453148416927244681254),(748,3514703),(753,16175128798),(755,136353804386393),(757,869297544366366874),(760,15435874351),(762,136351925117048),(765,122060556353741),(802,1974487),(803,1139532765811146906),(805,130853628944519),(812,126449676247070),(846,1139543212044009646),(849,1035930179346415643),(879,139104395927756),(886,1585333595798167632),(893,1445724206372880413),(903,963872582959571002),(915,74962256289195867029110840),(928,4169450602748791193647),(955,138554573168861),(959,3383655),(968,3449209),(970,9298158924430633566362),(973,3383599),(980,12322934004627232448586),(988,119311240405195),(991,824242854582960266),(993,11142297321521979711530),(996,4169401058205087760431),(998,1441214007528063023),(1010,1139543212849643722),(1012,3514721),(1013,2892097),(1021,3383607),(1024,2398324453952576495638),(1027,1116998272918429726),(1029,3383639),(1034,16980353224),(1038,9150666030035837517881),(1040,1139516821147631770),(1041,13208337187767973240879),(1042,16107044911),(1049,1080943079768596510),(1053,842273747645841542),(1062,122607291736199),(1064,75264635318068610969821394),(1065,786479),(1066,3481969),(1068,138554572169328),(1070,138555109081203),(1075,4464621029226963197977),(1080,13208332681418425950255),(1081,1441214007528095791),(1083,113643491624268673533354039),(1089,1139532765609935048),(1096,1040455773703233702),(1098,999920077649698963),(1099,1425439),(1100,1035927976699158551),(1102,6825804267362915459119),(1117,100615582793866),(1118,16712106200),(1119,122059885076619),(1123,235852828254296),(1127,1532079),(1128,1139543212044017839),(1131,16980517072),(1133,139103120760986),(1134,999920077314154653),(1136,995408229403074696),(1148,3579064714900986707990),(1163,13208332681419566800943),(1164,12282175623),(1165,1657386792527921249),(1191,136903761952921),(1203,1818799),(1209,1974494),(1213,4169432588351825379376),(1216,139104396050608),(1217,98416425255046),(1219,4464580488581832212536),(1221,11806425149669825175577),(1224,13624279181),(1229,139104932790485),(1234,11812593803),(1258,16175087821),(1270,1949911),(1275,1071981519508463782),(1278,122060556165259),(1293,999918428382363802),(1313,1179695),(1331,999910180568653971),(1334,67103352950441142543122578),(1349,15503081502),(1354,13624295558),(1355,15973818543),(1358,193521630584920),(1359,119311374590104),(1360,12953264273),(1365,9298276032309361516649),(1371,819740354534367366),(1388,118211594469526),(1392,139103052218396),(1400,106114617417881),(1402,91284893901607603404111910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569485 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc00080ff0239 0x11c38b401f85e6 0x233c38a871b0e1e 0x7c01d80030002) (w 0xf41fd800d003a 0x7628980030002 0xc468894f01c9 0x7401782f313aa)) (q (w 0x7e00680030002 0x14f400b864b0011 0x12e017801c807b 0xbe44a7899b026d) (w 0x7c02581850606 0xc000853d003a 0x233c228800d05e6 0xa006c0030002))) (q (q (w 0x2bc4006801d82da 0x1040018001001a 0x1a7a006c3fb001a 0x7e37e857101a2) (w 0xde29e85a5006d 0xd0429e81c30261 0x3414588908083 0x12e001800102ae)) (q (w 0x40dd89a50011 0xe6c208404f8006 0xe6c15a400f801e 0x1b1435f86c11066) (w 0x3e2b1806b001e 0x13c01283f30072 0x28c05280bd152a 0xc00083391232)))) (q (q (q (w 0x14602583fb0032 0x1ec15e8777001d 0x2f40048a95009e 0xce448c80a3014a) (w 0xc000853d00a2 0x13e02583fb0032 0x14f40de8a971301 0x8a028c0030002)) (q (w 0x6dc02640238172 0x1042026c28104fe 0x14e2dc87e90dda 0x95c029804d0a29) (w 0x264400b809f0252 0x8c00783cf152a 0xfec00c800d0006 0x1ac012804f0096))) (q (q (w 0x201c1cd8134809b 0x14e35a86c50d62 0x5541e589f7081d 0x8c026800f000a) (w 0xc000853d00a6 0x13c02583fb0032 0x1ac006802507e6 0x102007c03900a2)) (q (w 0xc000800d08fe 0x68418f86a2804b 0x640068023025a 0x202c2ff857307f6) (w 0x10e443b40398be6 0xe436286b10d7e 0xfec00c85f70f22 0x117404a83d88073))))) (q (q (q (q (w 0x68c00682c708be 0xe419683dd0a72 0x24012803d0a7a 0x3c42681bb134a) (w 0x3401880030002 0x96025804f04e2 0x94388801f0d75 0xfec00c800d0062)) (q (w 0x1ee4075401f809e 0xd040d2807502d2 0x40dd800d0a7a 0x96001812f0066) (w 0x34296845b007d 0x49416383d9004a 0x2407d809f025e 0x213400681bb134a))) (q (q (w 0xfcc0018001001e 0xe12007c01f009e 0x85c01b85ed063e 0x6400180010bea) (w 0xb3408780a707f6 0xfec00c800d0046 0x3c053804f0096 0x3c15e800f06de)) (q (w 0x253c241841c801b 0xbc006400f8772 0x7600e800d8022 0x340018af10001) (w 0x181a000c011003a 0x259a001c15100de 0x44b9400d8002 0xc441f184028023)))) (q (q (q (w 0x7e04b8076803b 0x8e00e821b0a9a 0x14fa012c00d0015 0xce24780318002) (w 0xde20984151235 0x126201cc0010bc5 0x3444b403d8002 0x21543f48078801b)) (q (w 0x16dc2dc83a3074e 0xc5c21c85bf130e 0xcfc0da8270807f 0x235a020c4910386) (w 0xf74240404b80c6 0x13654e832d0726 0xc8a027c4270049 0x14623f88d70682))) (q (q (w 0x8ec156834d10a1 0x42fd40538002 0xe0a1800280ab 0xcb4155803701d1) (w 0xde1cc8395062e 0x15e02685cd06a1 0x6432c839b0221 0xbc362405780ae)) (q (w 0x1ab421c805680b3 0x1b0454586bf0306 0x52c02c800d06be 0x1aec0068a8b0d7e) (w 0xaac0884057801a 0x259c02b800a80b3 0x44b98001007a 0x17e00083d680af)))))) (q (q (q (q (q (w 0x236a031c00107b5 0x44fe40658002 0x1b6000889480d7 0x220a037c0011435) (w 0x432340718002 0x1d60008a6c80e7 0x22fa03bc0010575 0x453340798002)) (q (w 0x1fe000843a80f7 0x4a041c0010861 0x406740138002 0x22e000808a810b) (w 0x1e52046c0010445 0x423e40938002 0x25e00082d4812b 0xb204cc00111b9))) (q (q (w 0x6f400540018002 0x2760cb869c805b 0x2a04fc0dd0015 0x15c358400b8082) (w 0x18f2020c00d0306 0x15e21c84fd118e 0xfc240825d15c1 0x15c1c9839b0d72)) (q (w 0x1af435986c108a2 0x1ad435f86c50d76 0x7d4020800d100e 0xb40da403f8a2e) (w 0x12240da81cd0912 0x12c04f803a805b 0x16e43f486bb0016 0xf4016868f02e2)))) (q (q (q (w 0x1b1435a81f5007e 0xea005c041001a 0x2744f68409122e 0x5c42d8877f0016) (w 0xfc24486b503ea 0x10400686c50d7e 0x1bb2005c00d06de 0x235a016c39b018a)) (q (w 0x11fc1a0804b0646 0xa940528ad8807f 0x1fec3bf81fd10e2 0xe84099409d8296) (w 0x16ec2e8409f833e 0x27a050c4390f9a 0xbc005409f8556 0x1fac016400b8066))) (q (q (w 0x41c18e402d82e2 0x1d042dc84730fd2 0x11cc02140a390e6 0x95c05783e707ba) (w 0x1ad435d86c10146 0x30402c80188087 0x2c00686b08033 0x28e020804e80b3)) (q (w 0x4c21c80c112f5 0x1afc36083170d8a 0x16e43f4804c8027 0x4c021839e814b) (w 0x1b0435d8a8b0362 0x164051800d0d66 0x4e0208025007a 0xf603487a90d75))))) (q (q (q (q (w 0xdba01cc0390025 0x34009845100a2 0x114402580188083 0x4c35d83190106) (w 0x1ab400586b10d8a 0x195428886c70d7e 0xe4020800d0d66 0x4e00e801e8017)) (q (w 0x8e4005c02f0015 0x760c4800a8033 0x2a00fc1050015 0x944005402f8206) (w 0x106129800a8073 0x2a025c24f0015 0x774005405184aa 0x20e124800a80b3))) (q (q (w 0x15d2035c06b0015 0x1b400540a38032 0x29e2d7800a80db 0x2a03cc0790015) (w 0x1ec00540ab87a6 0x2b600c8af480f7 0x2a033c0670015 0x1134005407f80fe)) (q (w 0x2d607e800a815f 0x2a05ec43f0015 0xdcc00540bf8bd6 0x31600c81408183) (w 0x2a063c8210015 0x26c00540cf8946 0x3461e0800a8137 0x2a00cc0190161)))) (q (q (q (w 0x20ec00540998132 0x34e1b2800a8163 0x2a06ac0f90015 0x40054045808a) (w 0x1e003800a8003 0x22005c1010015 0x25e11d80db012e 0x1b14403839b00ad)) (q (w 0x2a7202bc6c10d7e 0xf9413f4037806e 0xb1c08f807e81af 0x23c002807680ff) (w 0x31c04d81e7094e 0x143c02d8670818f 0x24c470805e80b7 0x79c00480bf0056))) (q (q (w 0x16c0e28465003a 0xae0188025018e 0x179c13e808503a9 0x2a8401580450076) (w 0x31c012846500b6 0x1a4033402b8062 0x16c11981c50512 0xae01580c7004a)) (q (w 0x1d9c5558219013d 0x143c42c83cd0e12 0x1dc01d8aa110ba 0x3040028051011e) (w 0x1442538a43014e 0x1ba002c02b004a 0xe0c28388bd08a6 0x129c119805b80da))))))) (q (q (q (q (q (q (w 0x1405e80c100a2 0x22c00440058056 0x3403e402b812a 0xdb442940518076) (w 0x1140158235002a 0x17c1ee881500a2 0x95c00e803108ca 0x6c01d4015804a)) (q (w 0xd8c394881d01ae 0x95c00a86c10e06 0x117c1ff4015804a 0x5402581e700f6) (w 0x85c06f4015800a 0x1b1c3b3872f1556 0x130428788590e12 0x1401281b910ba))) (q (q (w 0x142134015802a 0x52c050402b804a 0x1afc35886c50a92 0x94002802b001a) (w 0x1400b80c0800b 0x95c01c4005802a 0x6342bd80ac802b 0x18c16d803c802f)) (q (w 0x19cc0e880350076 0x1f344c582a3041e 0x95c2ec85b100e6 0x1f0c0b585910f36) (w 0x6c4032800502fa 0x1ac435f814b0056 0x1aea002c025001a 0x17643f4861d006e)))) (q (q (q (w 0x6c43e185910f36 0x1dfc4384035804a 0x1f3413685b1097a 0x15ec00c403d8296) (w 0x543a040198322 0xf410886bb0032 0x18401d8659006a 0x1afc35880050036)) (q (w 0xac00686ad0d7a 0x20940124005804a 0x940f58005002b 0x7ac01240058022) (w 0x1f9404182ec8057 0xd6244847708fe 0x116015801b0135 0x6c40ce801710e5))) (q (q (w 0x5c00c8550802f 0xda00bc1b1033a 0x662ec87e90c3a 0xd7c00b85910f36) (w 0x196401e82110d76 0x1b0400d80610076 0x52c02286b5006a 0x3435686bd0d7e)) (q (w 0xac00282f3004a 0x1601980250236 0x10d200bc3930a81 0xe2015c2e3003a) (w 0x1ac00f802b0a62 0xe6c023401d803a 0x24402d804a803f 0x2c4116802f016a))))) (q (q (q (q (w 0x7600e80d30012 0x1ae400e801f0d89 0xcc35f80050036 0x342ca800d0d82) (w 0x16008800d0d76 0x4c0d5802304c1 0x1c8a009c5b10be6 0x10200dc183011a)) (q (w 0xe7447c401d88ce 0x940348042803f 0x3340574023800a 0xcc000805301a6) (w 0x2a7c36f402b800a 0x63c02982a90046 0x72011c0050056 0x32c4c1808100fe))) (q (q (w 0x8ec174842f00f2 0x45c09c401d800a 0x8c00e402b8516 0x89c0348016803b) (w 0x16e43f48025000a 0x7401087270f9a 0x1c0118235004a 0x8ec03b4017800a)) (q (w 0x5c002802b156e 0x54404e85f0802f 0x8ec02480a30afe 0x1f342d88005004a) (w 0x1c00b80210e4e 0x8c11a8517000a 0x1f244124017804a 0xcc11a872703aa)))) (q (q (q (w 0x9400b803b0bce 0x1401f40178046 0x122400280b6803b 0x1b1406281a68043) (w 0x19cc35d86b10cb2 0xec01080690a2e 0x140128017003a 0x83c06840178046)) (q (w 0x1f2200dc01b0e4e 0x9403486bb0426 0x740348086803b 0x9400d8825004a) (w 0x5c0088033000a 0x13435d40178046 0x1f342dc87e900d2 0x140038025084e))) (q (q (w 0x19cc10a86b08037 0x6c027801d801a 0x7f43fd80128037 0x4400d40139002) (w 0x1b1c0a580128037 0x19cc35d86b10d7e 0x9400686ad0d7a 0x109c00d827d003a)) (q (w 0x4e0198017004a 0x1401280a50f99 0x7600886c08037 0x7200dc6bb0036) (w 0x76012839d0f92 0x19cc00e801b0d71 0x5f40b5401b8d76 0x1b0413a81b101aa)))))) (q (q (q (q (q (w 0x2c008814904ae 0x3400d820f0156 0x4c0128005009e 0x184001400b802e) (w 0x1aec01686c48007 0x92009c47f0d62 0x118404040178be2 0x89c03a8ab705d2)) (q (w 0x8ec00581830052 0x1004429401b800a 0x2742048026803b 0x17cc0e3820f0a02) (w 0x60c03386bb009a 0xcc0088007002e 0xeb402a83f1004a 0x8ec00580310036))) (q (q (w 0x1240128069000a 0x6e002800b0306 0x1afc36288670d75 0x1c019800d0ce6) (w 0x12400d80050022 0x1e0058183000a 0x196435d835f003d 0x9400880690ce6)) (q (w 0x60c003827d0076 0xaa2003c0330016 0x1c002800f000a 0xa403c805c8017) (w 0x1400383b50476 0x3241af86fa801f 0x209403486c70d1e 0x6e005802510a6)))) (q (q (q (w 0x66308877f0031 0x181428680891139 0x245c4118151086e 0x1b1c35f82a70032) (w 0x214c00686bd0d6a 0x3c01d8025000a 0x245a005c0330016 0x2ec35d80190006)) (q (w 0x2c05c88990166 0xec0198025000a 0xfc404c4003801e 0x253c00180148017) (w 0x46c003801b0016 0x43df4003804a 0x1c02c822f019e 0x44001400b800a))) (q (q (w 0x17401440038016 0x1411d8079000e 0x18443f4801c8017 0x30c56c82a510e2) (w 0xf7404b80090812 0xecc16f805500e2 0x5c0058393075e 0x1411d80a900f2)) (q (w 0xcc0128003000e 0x3402b86ba8013 0xc01980090076 0x1f2004c0250236) (w 0xe6c3638523028e 0x201c35d86c50026 0xec244800d0d6a 0xe00180090c8a))))) (w 0xc06780011175 0x1a000c007000a 0x9452180011542 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2090 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h16 h31 h39 h55 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2569485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1370,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3765⟩,⟨(R u1 Z421 1),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u117 Z2782 117),Z3929⟩,⟨(R u109 Z654 109),(R u98 Z1944 98),Z3113,Z4044⟩,⟨(R Z1048 u53 53),Z2200,Z3500,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z128 65),Z1413,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z3953⟩,⟨Z718,Z2031,(R u61 Z3186 61),Z4068⟩,⟨(R Z1177 u95 95),Z2233,Z3577,(R Z1177 u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u61 Z1466 61),(R Z2673 u20 20),Z3866⟩,⟨Z546,(R u34 Z1810 34),(R Z2936 u59 59),(R Z3977 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2102 109),Z3317,Z4116⟩,⟨Z1217,(R u109 Z2304 109),Z3635,Z1217⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),Z1513,(R u117 Z2738 117),Z3904⟩,⟨Z598,(R u109 Z1887 109),Z2992,Z4019⟩,⟨Z961,(R u98 Z2145 98),Z3446,Z4154⟩,⟨Z1280,Z2342,Z3706,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1390 u95 95) u123 123),Z2488,Z3784⟩,⟨(R u65 Z440 65),(R (R Z1654 u95 95) u128 128),(R u127 (R u117 Z2834 117) 127),Z3937⟩,⟨Z677,(R u39 (R u7 Z1965 7) 39),(R (R Z3120 u123 123) u128 128),Z4049⟩,⟨(R u117 Z1069 117),(R Z2217 u123 123),Z3521,(R u117 Z1069 117)⟩⟩,⟨⟨Z172,Z1427,Z2636,Z3833⟩,⟨Z518,(R u39 Z1752 39),(R Z2906 u128 128),Z3959⟩,⟨Z722,(R (R Z2059 u103 103) u112 112),(R Z3203 u64 64),Z4075⟩,⟨Z1182,Z2241,Z3589,Z1182⟩⟩,⟨⟨(R u65 Z238 65),Z1481,Z2681,Z3873⟩,⟨Z558,(R u98 Z1827 98),Z2958,Z3981⟩,⟨Z917,(R Z2114 u97 97),Z3325,Z4122⟩,⟨(R u84 Z1227 84),(R u109 Z2311 109),Z3661,(R u84 Z1227 84)⟩⟩,⟨⟨(R u39 (R u7 Z320 7) 39),Z1529,(R (R u117 Z2747 117) u125 125),Z3912⟩,⟨Z616,(R u34 Z1911 34),(R (R Z3015 u90 90) u114 114),Z4026⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2157 98),Z3460,Z4162⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2354 u45 45),Z3721,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1395,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1663 1) 34),(R u127 (R u117 Z2847 117) 127),Z3941⟩,⟨(R Z694 u16 16),(R u39 Z2013 39),(R u63 (R u61 Z3128 61) 63),(R Z4056 u112 112)⟩,⟨(R u18 Z1083 18),(R Z2222 u123 123),Z3542,(R u18 Z1083 18)⟩⟩,⟨⟨Z176,(R u84 Z1437 84),(R Z2644 u123 123),Z3849⟩,⟨Z525,Z1780,(R Z2911 u128 128),(R Z3964 u79 79)⟩,⟨Z815,Z2067,Z3223,Z4081⟩,⟨Z1191,Z2257,Z3614,Z1191⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),(R u84 Z2692 84),Z3895⟩,⟨(R Z564 u79 79),(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),Z3995⟩,⟨(R Z940 u20 20),(R u34 Z2125 34),Z3335,(R Z4138 u112 112)⟩,⟨Z1236,(R u109 Z2320 109),Z3672,Z1236⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1547 u86 86) u90 90),(R (R u117 Z2752 117) u125 125),Z3917⟩,⟨Z620,(R u34 Z1922 34),Z3085,Z4032⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2166,Z3465,Z4166⟩,⟨(R u18 Z1306 18),(R u109 Z2364 109),Z3756,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1404,Z2594,Z3817⟩,⟨Z471,(R u34 Z1723 34),Z2878,Z3946⟩,⟨Z705,(R u39 Z2020 39),(R u61 Z3182 61),Z4062⟩,⟨Z1130,Z2228,Z3561,Z1130⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1447,Z2652,Z3861⟩,⟨Z531,(R (R Z1794 u97 97) u103 103),(R u61 Z2919 61),(R Z3970 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2090 u45 45),(R (R Z3227 u125 125) u128 128),Z4097⟩,⟨(R u84 Z1213 84),Z2269,Z3618,(R u84 Z1213 84)⟩⟩,⟨⟨(R u39 (R u7 Z309 7) 39),Z1501,(R u117 Z2730 117),Z3900⟩,⟨Z593,Z1850,Z2969,Z4013⟩,⟨(R u84 Z951 84),(R u34 Z2134 34),Z3434,Z4145⟩,⟨Z1260,(R (R u109 Z2327 109) u125 125),Z3686,Z1260⟩⟩,⟨⟨Z406,Z1617,Z2769,Z3923⟩,⟨(R Z643 u45 45),(R u98 Z1937 98),(R (R Z3093 u59 59) u64 64),Z4036⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2195 u47 47) u59 59),Z3491,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3761,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3769⟩,⟨(R u1 Z423 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2787 117),(R Z3931 u112 112)⟩,⟨(R u109 Z663 109),(R u98 Z1948 98),Z3117,Z4046⟩,⟨Z1063,Z2203,Z3505,Z1063⟩⟩,⟨⟨(R u65 Z129 65),(R Z1415 u20 20),Z2623,Z3830⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2897,Z3955⟩,⟨Z719,Z2053,(R u61 Z3187 61),(R Z4070 u112 112)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2235,Z3578,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1468 u31 31),Z2678,Z3868⟩,⟨Z547,(R u34 Z1812 34),Z2946,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2103 109),Z3318,Z4118⟩,⟨Z1218,(R u109 Z2306 109),Z3637,Z1218⟩⟩,⟨⟨(R u7 Z317 7),Z1514,(R u117 Z2739 117),Z3907⟩,⟨Z599,(R u117 (R u109 Z1898 109) 117),Z2994,Z4020⟩,⟨Z962,(R u98 Z2148 98),Z3449,Z4155⟩,⟨(R (R Z1282 u81 81) u90 90),Z2343,Z3708,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1392 u95 95) u123 123),(R Z2513 u53 53),Z3786⟩,⟨(R u65 Z441 65),(R (R Z1655 u95 95) u128 128),(R u127 Z2837 127),Z3938⟩,⟨Z681,(R u39 (R u7 Z1971 7) 39),(R Z3121 u123 123),Z4050⟩,⟨(R (R Z1070 u81 81) u86 86),Z2218,Z3524,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z173 84),(R u84 Z1428 84),(R Z2641 u123 123),Z3842⟩,⟨Z519,(R u39 Z1763 39),(R Z2907 u128 128),Z3960⟩,⟨(R u7 Z735 7),(R (R Z2061 u103 103) u112 112),Z3220,Z4076⟩,⟨Z1184,Z2242,Z3591,Z1184⟩⟩,⟨⟨(R u65 Z239 65),Z1490,(R u84 Z2682 84),Z3874⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z935,Z2117,Z3327,Z4123⟩,⟨Z1228,(R u109 Z2313 109),Z3665,Z1228⟩⟩,⟨⟨Z393,Z1530,(R (R u117 Z2748 117) u125 125),Z3914⟩,⟨Z617,(R u34 Z1916 34),(R (R Z3016 u90 90) u114 114),Z4028⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2158 98),Z3462,Z4163⟩,⟨(R u18 Z1297 18),(R u109 Z2361 109),Z3722,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1397,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R u127 Z2850 127),Z3943⟩,⟨(R Z695 u16 16),(R u39 Z2014 39),(R u63 (R u61 Z3137 61) 63),Z4057⟩,⟨(R u18 Z1087 18),Z2223,Z3543,(R u18 Z1087 18)⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1438 84),(R Z2645 u123 123),Z3854⟩,⟨Z528,Z1781,Z2912,(R Z3965 u79 79)⟩,⟨Z817,Z2068,(R (R Z3224 u125 125) u128 128),(R Z4085 u112 112)⟩,⟨Z1192,Z2258,Z3615,Z1192⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1498 u125 125),(R u84 Z2693 84),Z3896⟩,⟨Z565,(R u98 Z1839 98),Z2965,Z4005⟩,⟨(R u84 Z948 84),(R u34 Z2128 34),Z3337,(R Z4139 u112 112)⟩,⟨Z1238,(R (R u109 Z2323 109) u125 125),Z3680,Z1238⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1551 u86 86) u90 90),Z2753,(R Z3919 u79 79)⟩,⟨Z621,Z1929,Z3086,Z4033⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2170,Z3467,Z4167⟩,⟨Z1311,(R u109 Z2365 109),Z3758,Z1311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1406,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z472,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z3947⟩,⟨Z713,(R u39 Z2021 39),(R u61 Z3183 61),Z4063⟩,⟨(R u7 Z1135 7),Z2229,Z3566,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z200 1),(R u61 Z1454 61),Z2653,Z3862⟩,⟨Z532,(R (R Z1795 u97 97) u103 103),Z2922,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R u109 Z2091 109),(R Z3228 u125 125),Z4099⟩,⟨(R u84 Z1214 84),(R Z2271 u112 112),Z3619,(R u84 Z1214 84)⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),Z1502,(R u117 Z2732 117),Z3901⟩,⟨Z594,Z1852,Z2977,Z4015⟩,⟨(R u84 Z952 84),(R u34 Z2135 34),Z3437,Z4147⟩,⟨Z1273,(R (R u109 Z2328 109) u125 125),Z3688,Z1273⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1627 u16 16) u31 31),(R Z2776 u53 53),Z3924⟩,⟨(R u109 Z651 109),(R u98 Z1938 98),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R u84 Z1021 84),(R (R Z2196 u47 47) u59 59),Z3495,(R u84 Z1021 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 (R u109 Z2420 109) 127),Z3762,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3773⟩,⟨(R u1 Z424 1),Z1646,Z2793,Z3934⟩,⟨(R u109 Z664 109),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4047⟩,⟨(R u117 Z1064 117),Z2205,Z3506,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1425 84),Z2624,Z3831⟩,⟨Z512,Z1746,Z2898,Z3957⟩,⟨Z720,Z2056,Z3194,Z4071⟩,⟨(R (R Z1180 u71 71) u95 95),Z2236,Z3579,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z227 65),Z1478,Z2679,Z3869⟩,⟨Z548,(R u34 Z1813 34),Z2947,(R Z3979 u79 79)⟩,⟨(R u18 Z894 18),Z2106,Z3321,Z4120⟩,⟨(R u84 Z1225 84),(R u109 Z2307 109),Z3639,(R u84 Z1225 84)⟩⟩,⟨⟨(R u39 (R u7 Z318 7) 39),Z1515,(R u117 Z2742 117),(R Z3909 u112 112)⟩,⟨Z612,Z1905,Z2997,Z4023⟩,⟨Z963,(R u98 Z2151 98),Z3452,Z4156⟩,⟨(R (R Z1283 u81 81) u90 90),Z2344,Z3716,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1393 u95 95) u123 123),(R u117 Z2525 117),Z3787⟩,⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),(R u127 Z2841 127),Z3939⟩,⟨Z690,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128),Z4051⟩,⟨(R u18 Z1081 18),(R Z2219 u123 123),Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨Z174,(R u84 Z1429 84),(R Z2642 u123 123),Z3847⟩,⟨Z522,(R u39 Z1764 39),(R Z2909 u128 128),(R Z3961 u79 79)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2062 u103 103) u112 112),Z3221,Z4077⟩,⟨Z1186,Z2252,Z3596,Z1186⟩⟩,⟨⟨Z267,(R (R Z1495 u95 95) u125 125),Z2690,Z3875⟩,⟨(R Z560 u79 79),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨Z936,(R u34 Z2119 34),Z3328,(R Z4135 u112 112)⟩,⟨(R Z1232 u86 86),(R u109 Z2315 109),Z3668,(R Z1232 u86 86)⟩⟩,⟨⟨(R Z400 u71 71),Z1536,(R (R u117 Z2750 117) u125 125),Z3915⟩,⟨Z618,(R u34 Z1917 34),(R (R Z3017 u90 90) u114 114),Z4030⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2160 98),Z3463,Z4164⟩,⟨(R u18 Z1303 18),(R u109 Z2362 109),Z3724,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1400,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1668 1) 34),Z2859,Z3944⟩,⟨Z698,(R u39 Z2016 39),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4059⟩,⟨(R u18 Z1089 18),Z2224,Z3559,(R u18 Z1089 18)⟩⟩,⟨⟨(R u84 Z187 84),Z1439,(R Z2646 u123 123),Z3858⟩,⟨Z529,Z1782,(R u61 Z2917 61),(R Z3966 u79 79)⟩,⟨Z820,Z2080,(R (R Z3225 u125 125) u128 128),Z4091⟩,⟨Z1197,Z2259,Z3616,Z1197⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1499 u95 95) u125 125),(R u117 Z2727 117),(R Z3897 u79 79)⟩,⟨(R Z588 u16 16),(R u98 Z1840 98),Z2966,Z4009⟩,⟨(R u84 Z949 84),(R u34 Z2131 34),Z3339,(R Z4140 u112 112)⟩,⟨Z1247,(R (R u109 Z2325 109) u125 125),Z3683,Z1247⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1552 u86 86) u90 90),Z2767,Z3920⟩,⟨Z630,(R u98 Z1932 98),Z3091,Z4034⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2191 u47 47) u59 59),Z3488,(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1341,Z2374,Z3759,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1407,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R Z483 u2 2),(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3950⟩,⟨Z715,Z2025,(R u61 Z3184 61),Z4064⟩,⟨(R (R Z1151 u31 31) u55 55),Z2230,Z3572,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u61 Z1457 61),(R Z2670 u20 20),Z3863⟩,⟨Z541,Z1799,(R u61 Z2930 61),(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2093,(R u127 Z3260 127),Z4101⟩,⟨(R u84 Z1215 84),(R Z2275 u112 112),Z3620,(R u84 Z1215 84)⟩⟩,⟨⟨(R u7 Z314 7),Z1503,(R u117 Z2733 117),Z3902⟩,⟨Z595,(R (R Z1877 u45 45) u53 53),Z2978,Z4017⟩,⟨(R u84 Z953 84),(R u34 Z2137 34),Z3439,Z4149⟩,⟨Z1274,Z2329,Z3703,Z1274⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1628 u31 31) u64 64),(R Z2778 u53 53),Z3925⟩,⟨Z652,(R u98 Z1942 98),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨Z1023,Z2197,Z3496,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),Z2446,Z3763,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1389 u95 95) u123 123),(R (R Z2461 u16 16) u64 64),Z3774⟩,⟨(R u65 Z437 65),(R Z1653 u95 95),(R (R Z2805 u86 86) u114 114),Z3936⟩,⟨Z671,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128),Z4048⟩,⟨(R u117 Z1065 117),Z2211,Z3517,(R u117 Z1065 117)⟩⟩,⟨⟨(R Z139 u71 71),Z1426,Z2633,Z3832⟩,⟨Z513,(R u39 Z1751 39),Z2901,Z3958⟩,⟨Z721,(R (R Z2058 u103 103) u112 112),Z3196,Z4073⟩,⟨(R (R Z1181 u71 71) u95 95),Z2240,Z3582,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1479,(R u84 Z2680 84),Z3871⟩,⟨Z554,(R u98 Z1826 98),Z2948,(R Z3980 u79 79)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u109 Z2109 109),Z3323,Z4121⟩,⟨(R u84 Z1226 84),(R u109 Z2309 109),Z3641,(R u84 Z1226 84)⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),Z1516,(R u117 Z2745 117),Z3910⟩,⟨Z615,(R u34 Z1910 34),Z3003,(R Z4025 u112 112)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2154 98),Z3458,Z4157⟩,⟨(R (R Z1285 u81 81) u90 90),Z2345,Z3719,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1394,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),(R Z3940 u79 79)⟩,⟨(R Z692 u16 16),Z2011,(R u63 (R u61 Z3125 61) 63),Z4054⟩,⟨(R u18 Z1082 18),(R Z2221 u123 123),Z3539,(R u18 Z1082 18)⟩⟩,⟨⟨(R u84 Z175 84),Z1430,Z2643,Z3848⟩,⟨Z524,(R u39 Z1765 39),(R Z2910 u128 128),(R Z3963 u79 79)⟩,⟨Z814,Z2064,Z3222,Z4078⟩,⟨Z1190,Z2253,Z3613,Z1190⟩⟩,⟨⟨Z282,(R (R Z1496 u95 95) u125 125),(R u84 Z2691 84),Z3881⟩,⟨(R Z561 u79 79),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125),Z3987⟩,⟨(R Z938 u20 20),(R u34 Z2122 34),Z3333,(R Z4137 u112 112)⟩,⟨Z1235,(R u109 Z2317 109),Z3670,Z1235⟩⟩,⟨⟨(R Z401 u71 71),Z1542,(R (R u117 Z2751 117) u125 125),Z3916⟩,⟨Z619,(R u34 Z1918 34),Z3071,Z4031⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2163 98),Z3464,Z4165⟩,⟨(R u18 Z1305 18),(R u109 Z2363 109),Z3745,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1401,(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1669 1) 34),Z2872,Z3945⟩,⟨Z701,(R u39 Z2019 39),Z3177,Z4061⟩,⟨Z1129,Z2226,Z3560,Z1129⟩⟩,⟨⟨Z194,(R u84 Z1440 84),Z2647,Z3860⟩,⟨Z530,Z1792,(R u61 Z2918 61),(R Z3967 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2089 u45 45),(R (R Z3226 u125 125) u128 128),Z4095⟩,⟨Z1202,Z2265,Z3617,Z1202⟩⟩,⟨⟨(R u7 Z308 7),Z1500,(R u117 Z2729 117),Z3898⟩,⟨(R Z590 u16 16),(R u98 Z1841 98),Z2968,Z4011⟩,⟨(R u84 Z950 84),(R u34 Z2132 34),Z3412,Z4141⟩,⟨Z1248,(R (R u109 Z2326 109) u125 125),Z3684,Z1248⟩⟩,⟨⟨Z405,Z1606,Z2768,Z3922⟩,⟨Z632,(R u98 Z1936 98),(R (R Z3092 u59 59) u64 64),Z4035⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2193 u47 47) u59 59),Z3489,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1355,Z2375,Z3760,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1410,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z486,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨Z716,Z2028,(R u61 Z3185 61),Z4065⟩,⟨(R (R Z1176 u71 71) u95 95),Z2231,Z3575,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u61 Z1465 61),(R Z2671 u20 20),Z3864⟩,⟨Z542,(R u34 Z1800 34),(R u61 Z2931 61),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2096 109),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4115 u112 112)⟩,⟨Z1216,(R u109 Z2303 109),Z3632,Z1216⟩⟩,⟨⟨(R u39 (R u7 Z315 7) 39),Z1504,(R u117 Z2736 117),Z3903⟩,⟨Z596,(R u117 (R u109 Z1886 109) 117),Z2990,Z4018⟩,⟨Z960,Z2140,Z3445,Z4151⟩,⟨Z1277,Z2341,Z3704,Z1277⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2781 117),Z3926⟩,⟨(R u109 Z653 109),(R u98 Z1943 98),Z3111,Z4042⟩,⟨(R Z1046 u53 53),Z2198,Z3498,(R Z1046 u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3764,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
