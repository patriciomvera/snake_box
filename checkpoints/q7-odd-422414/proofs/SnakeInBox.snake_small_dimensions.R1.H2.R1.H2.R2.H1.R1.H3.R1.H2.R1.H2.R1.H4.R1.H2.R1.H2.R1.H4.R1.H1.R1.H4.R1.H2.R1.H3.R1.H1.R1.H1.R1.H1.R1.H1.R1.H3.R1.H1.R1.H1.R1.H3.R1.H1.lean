import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123159664394326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1080961228892078224) (lf 123709622509781) (lf 3522841)) (node (lf 114908697059469) (lf 103366643761306) (lf 6376087631) (lf 3309923)) (node (lf 120409073885339) (lf 14027399367) (lf 130307900334283) (lf 16644177936)) (node (lf 8486322021408760414342) (lf 132506252353681) (lf 139104933028083) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 16644784218) (lf 11208302727) (lf 11208302727)) (lf 7852171315) (lf 1794139) (lf 3408183)) (node (lf 14161240211) (lf 68723570810909) (lf 15101264080) (lf 3539307)) (node (lf 990878240020267148) (lf 58829174300683) (lf 132507057873101) (lf 131951596797976)) (node (lf 10994520700901422022666) (lf 118211795902611) (lf 1892535) (lf 102266795671606))) (node (node (node (lf 2885804043) (lf 16242221170) (lf 2885804043) (lf 2885804043)) (lf 31339772698647) (lf 53332555817045) (lf 3195205)) (node (lf 12282175639) (lf 1441222253529727008) (lf 1941733) (lf 3309941)) (node (lf 2214797329) (lf 14027432139) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 4094042157) (lf 14564368595) (lf 14020102025498287898684) (lf 119859250413626))) (node (node (node (lf 95118293082253) (lf 16644980850) (lf 95118293082253) (lf 95118293082253)) (lf 136901614280857) (lf 139103053766869) (lf 3473751)) (node (lf 972878684850667668) (lf 1630279) (lf 136905372803303) (lf 83572547584016)) (node (lf 1417385) (lf 53331750412361) (lf 1666395641519816786) (lf 14631067738)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 8657969249) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 128657222615126) (lf 1204363) (lf 1204363)) (lf 63225878454323) (lf 123709622509721) (lf 3178789)) (node (lf 936845489248256136) (lf 4094124077) (lf 53332555800609) (lf 3457383)) (node (lf 14698111115) (lf 14564335817) (lf 129758144315562) (lf 10939990040)) (node (lf 3825606697) (lf 1080987069898621072) (lf 139104933028021) (lf 1425486))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 7852236853) (lf 12765570287955625000986) (lf 3359035)) (node (lf 86321931657363) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3342701)) (node (lf 10335993998) (lf 129207314768011) (lf 139104396091565) (lf 10469269532)) (node (lf 129204361732267) (lf 120410953375891) (lf 16712114393) (lf 119858981978166))) (node (node (node (lf 5033517067) (lf 128658296356966) (lf 5033517067) (lf 5033517067)) (lf 1396146674501730326) (lf 51133398294557) (lf 3162443)) (node (lf 12282159239) (lf 614467) (lf 1612345848116297766) (lf 3187075)) (node (lf 319523) (lf 15906513101) (lf 132507057660081) (lf 16644276252)) (node (lf 11879686315) (lf 14832836821) (lf 139104127525053) (lf 126456320278586))) (node (node (lf 1171471) (lf 1531963) (lf 123709890928797) (lf 3211609)) (node (lf 32437539397651) (lf 56630687948871) (lf 136905372803241) (lf 100065222246416)) (node (lf 1876141) (lf 53331750412305) (lf 16443662563) (lf 1876131)) (node (lf 7583703085) (lf 14430134423) (lf 3187075) (lf 14362001486)))) (node (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 102816485367955) (lf 123709622493337) (lf 3309861)) (node (lf 5570256915) (lf 68723570860085) (lf 106390194929471084095537232) (lf 3260777)) (node (lf 8043618171440365453450) (lf 14564270217) (lf 62129722712141) (lf 10201186328)) (node (lf 12416524455) (lf 63228026200147) (lf 2040051) (lf 1425509))) (node (node (node (lf 13745036271623) (lf 16644833376) (lf 13745036271623) (lf 13745036271623)) (lf 12685090997) (lf 121510733373595) (lf 3350935)) (node (lf 1237015) (lf 851282596235411612) (lf 1089999767986790562) (lf 3457393)) (node (lf 1228942) (lf 5436448843) (lf 9298226494919463764140) (lf 102265050841116)) (node (lf 129205167022219) (lf 1744981) (lf 2072701) (lf 128655075131446))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 12282290327) (lf 53332555767837) (lf 3440975)) (node (lf 1253401) (lf 11953940565911115726914) (lf 15638257831) (lf 3416479)) (node (lf 1368227) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 12215148598)) (node (lf 11879686285) (lf 14832803989) (lf 139104060407996) (lf 16644522042))) (node (node (lf 96216999387271) (lf 1414163272303001642) (lf 139103053717661) (lf 3473755)) (node (lf 10404224881745549475850) (lf 126457260597382) (lf 1925227) (lf 117657408552976)) (node (lf 56628540153895) (lf 53331750363153) (lf 16309182643) (lf 15704809578)) (node (lf 11216124826914660876304) (lf 48934106603545) (lf 3350935) (lf 1876046)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 136904298930329) (lf 3244331)) (node (lf 10403111059) (lf 8389107765) (lf 123709890961617) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 58829174317131) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 12416524425) (lf 63228026183699) (lf 1990887) (lf 16107552880))) (node (node (node (lf 110512261243017) (lf 15705350250) (lf 110512261243017) (lf 110512261243017)) (lf 16443220149) (lf 120960977617050) (lf 3506497)) (node (lf 47832446984211) (lf 4094042145) (lf 893029) (lf 3424627)) (node (lf 53328528777241) (lf 7315529805) (lf 62129722499121) (lf 119857237147676)) (node (lf 1417261) (lf 6241853525) (lf 68726792364093) (lf 138550679928886))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 3825655849) (lf 123709890978005) (lf 3342675)) (node (lf 84628054252200188107210760) (lf 1745101) (lf 1908841) (lf 3441023)) (node (lf 10773348927599370633250) (lf 1712209) (lf 1990771) (lf 1335374)) (node (lf 97318524510351) (lf 48934106488855) (lf 25636634718) (lf 14630469699))) (node (node (lf 783705509597364358) (lf 103916399648939) (lf 6510338139) (lf 3490145)) (node (lf 14698127515) (lf 7047028807) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 127005338443943) (lf 132505178579089) (lf 68727329415253) (lf 16241680498)) (node (lf 132503030849705) (lf 53332287332377) (lf 3547567) (lf 16241279054))))) (node (node (node (node (node (lf 1138823) (lf 14362124374) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 136903762043093) (lf 3244315)) (node (lf 114908697059465) (lf 102816283967642) (lf 6376054863) (lf 3342691)) (node (lf 12550627475) (lf 14564270279) (lf 129207851638955) (lf 138548129792016)) (node (lf 1384489) (lf 1008921229187940496) (lf 139104664576213) (lf 12215238710))) (node (node (node (lf 10134610055) (lf 138553095848026) (lf 10134610055) (lf 10134610055)) (lf 4094107701) (lf 51133398278219) (lf 3424567)) (node (lf 14161436819) (lf 68723570745373) (lf 123709823844560) (lf 3178861)) (node (lf 990895282651873428) (lf 99739700883462732043010058) (lf 139104127639757) (lf 133051108442136)) (node (lf 10994736873683535806474) (lf 133605361361107) (lf 1761463) (lf 12214362166))) (node (node (node (lf 5033287691) (lf 2031717) (lf 5033287691) (lf 5033287691)) (lf 30239992635415) (lf 53332555817037) (lf 3227973)) (node (lf 14429659287) (lf 1441222253529661472) (lf 2007269) (lf 3342709)) (node (lf 53328528744465) (lf 14832738507) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 3288702989) (lf 14832804051) (lf 139104664527069) (lf 123157785346106))) (node (node (node (lf 112711552966797) (lf 138554706460786) (lf 112711552966797) (lf 112711552966797)) (lf 136901614182553) (lf 139103053766861) (lf 3490135)) (node (lf 972878684850667656) (lf 47834058006599) (lf 132506789404873) (lf 85771570872336)) (node (lf 1482921) (lf 62127843434569) (lf 1666395641519816754) (lf 15033172003)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 1056881) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 63225878470707) (lf 136903762043081) (lf 3195173)) (node (lf 1204243) (lf 4094124061) (lf 70925010313297) (lf 3506535)) (node (lf 14698373275) (lf 15638077641) (lf 129207784521898) (lf 11678187544)) (node (lf 7046832169) (lf 1728595) (lf 9298276040563618513076) (lf 14362722390))) (node (node (node (lf 13355901063) (lf 128657893703776) (lf 13355901063) (lf 13355901063)) (lf 12416622771) (lf 12765570287955624935450) (lf 3391803)) (node (lf 99516339658901) (lf 139100906021021) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 10335993998) (lf 119860459298954) (lf 132507057627309) (lf 10940022812)) (node (lf 102816082649227) (lf 133605361344659) (lf 16712016089) (lf 123157516910646))) (node (node (node (lf 9597722763) (lf 131956831289446) (lf 9597722763) (lf 9597722763)) (lf 1396146124410372118) (lf 51133398229021) (lf 3342667)) (node (lf 14429642887) (lf 680003) (lf 1612345848116068390) (lf 3219847)) (node (lf 352291) (lf 14027432077) (lf 132506789224625) (lf 138548935098396)) (node (lf 12684992683) (lf 16443449557) (lf 139104597410012) (lf 128655343566906))) (node (node (lf 43431850270727) (lf 33539064487979) (lf 139103322218701) (lf 3359067)) (node (lf 50031738724379) (lf 47834057990151) (lf 8855486620552901755048) (lf 102264245534736)) (node (lf 1876149) (lf 62127843434513) (lf 134706483716307) (lf 15435874339)) (node (lf 3288670225) (lf 972895731106496662) (lf 3227907) (lf 14630469710)))) (node (node (node (node (lf 1543626759) (lf 123159932829786) (lf 1543626759) (lf 1543626759)) (lf 133603213615283) (lf 136903762026649) (lf 3326245)) (node (lf 5570453523) (lf 68723570860077) (lf 106390194929471084095537184) (lf 3309929)) (node (lf 1286173) (lf 8560262142083443769480) (lf 62129722712109) (lf 117657945423896)) (node (lf 15637749927) (lf 63228026216531) (lf 2040039) (lf 1876142))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 12416622741) (lf 120410684874907) (lf 3375425)) (node (lf 30238247673875) (lf 1135011022027194524) (lf 1876069) (lf 3482023)) (node (lf 10335993998) (lf 6241755211) (lf 9298240007367613317292) (lf 10469531676)) (node (lf 6862972516324592599178) (lf 5973385299) (lf 68727329366109) (lf 131953610063926))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 828762948696850582) (lf 68725987057741) (lf 3457359)) (node (lf 48930482233367) (lf 1679561) (lf 15504007335) (lf 3359103)) (node (lf 1400995) (lf 12322848423588720623630) (lf 132506990543024) (lf 12482723875)) (node (lf 15906250925) (lf 1761367) (lf 1139544861982818492) (lf 138550948364346))) (node (node (lf 11745239183) (lf 1414163272303001626) (lf 139103053652125) (lf 3490139)) (node (lf 10537361555) (lf 1646665) (lf 59930565173323) (lf 119856431841296)) (node (lf 56628540137479) (lf 62128917192721) (lf 133605898215603) (lf 16107044899)) (node (lf 97318524526737) (lf 53332287348809) (lf 3449251) (lf 15435874382)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 8929043885775664726162) (lf 136903761928345) (lf 3309867)) (node (lf 12013723795) (lf 4094009373) (lf 123709823844560) (lf 3441003)) (node (lf 85837127663781805736280076) (lf 58829979623499) (lf 110016824868412175078228012) (lf 15369175064)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 1990871) (lf 16241770610))) (node (node (node (lf 900812294115631238) (lf 16107044965) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443154581) (lf 120960977551514) (lf 3522881)) (node (lf 47832446984199) (lf 3825606689) (lf 958565) (lf 3195253)) (node (lf 2214830097) (lf 5436448781) (lf 62129454063665) (lf 123155772080156)) (node (lf 3288703019) (lf 7852466261) (lf 14020102025498824900700) (lf 12482797626))) (node (node (node (lf 42333143965709) (lf 133057014022256) (lf 42333143965709) (lf 42333143965709)) (lf 3825655833) (lf 123709890977997) (lf 3359063)) (node (lf 119307280507029) (lf 1876173) (lf 62129454243913) (lf 3473791)) (node (lf 1384611) (lf 53331750412365) (lf 64329148555347) (lf 14362001443)) (node (lf 96218744414351) (lf 47834326425623) (lf 8658067569) (lf 1876035))) (node (node (lf 1187857) (lf 103916399583387) (lf 6510338135) (lf 3514795)) (node (lf 102814874558611) (lf 5973352521) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 100617059360903) (lf 132506252353737) (lf 68727329415221) (lf 2031651)) (node (lf 132503030849681) (lf 53332287234073) (lf 3383707) (lf 2031694))))) (node (node (node (node (node (lf 1204359) (lf 15369683030) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 123709622509769) (lf 3375389)) (node (lf 114910844559501) (lf 1548349) (lf 1843297) (lf 3408231)) (node (lf 14698111123) (lf 15638012103) (lf 129758144512202) (lf 85772107743256)) (node (lf 3288670247) (lf 1080978823225868432) (lf 139104664576181) (lf 12483674170))) (node (node (node (lf 11208351879) (lf 15033213024) (lf 11208351879) (lf 11208351879)) (lf 3825639445) (lf 51133398278171) (lf 3506487)) (node (lf 15944596496403) (lf 95509714816837451367415836) (lf 1859683) (lf 3244397)) (node (lf 990895282651873420) (lf 99740291233316286277107722) (lf 139104127639725) (lf 16644243480)) (node (lf 102816082665643) (lf 120410819158163) (lf 1117025763931635894) (lf 12214452278))) (node (node (node (lf 2885902347) (lf 2031845) (lf 2885902347) (lf 2885902347)) (lf 1396146674501828646) (lf 68725987057755) (lf 3293509)) (node (lf 12282159251) (lf 1441222253261226016) (lf 1892455) (lf 3252619)) (node (lf 6509830169) (lf 15906480331) (lf 132507057856721) (lf 131951865233436)) (node (lf 7315267629) (lf 16443416787) (lf 139104664527037) (lf 12483076154))) (node (node (node (lf 918828891648401546) (lf 16913465468) (lf 918828891648401546) (lf 918828891648401546)) (lf 833265998702641304) (lf 139103053766813) (lf 3539287)) (node (lf 972878684850651272) (lf 56630151028807) (lf 136904835915977) (lf 10939924496)) (node (lf 1876137) (lf 44535523123217) (lf 1666395641519685682) (lf 15033720928)) (node (lf 1450033) (lf 14564384979) (lf 1056865) (lf 2031683)))) (node (node (node (node (lf 1335443) (lf 133055269191766) (lf 1335443) (lf 1335443)) (lf 63225610002451) (lf 136903762043033) (lf 3227941)) (node (lf 1812127763) (lf 8389107771) (lf 70925010280529) (lf 3211625)) (node (lf 120409073868947) (lf 14027399305) (lf 1941613) (lf 100065759117336)) (node (lf 7046897705) (lf 50033618231379) (lf 9150688575524852891828) (lf 14631157850))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 12685058227) (lf 12765570287405265141786) (lf 3522875)) (node (lf 954862087250813074) (lf 139100905971869) (lf 1053968771944571042) (lf 3375473)) (node (lf 1261718) (lf 128656552321162) (lf 139104127393965) (lf 11678220316)) (node (lf 129205167055019) (lf 1089988771796639890) (lf 136905641238745) (lf 15369420854))) (node (node (node (lf 10403029131) (lf 133056342933606) (lf 10403029131) (lf 10403029131)) (lf 100617327796375) (lf 68725718605853) (lf 3391821)) (node (lf 14429905047) (lf 811075) (lf 1612345298024710182) (lf 3375485)) (node (lf 417827) (lf 15906611405) (lf 132506990739664) (lf 1425443)) (node (lf 15906218155) (lf 14564368533) (lf 139104597409980) (lf 131953878499386))) (node (node (lf 9731956875) (lf 33539064422427) (lf 123709890863261) (lf 3391835)) (node (lf 50031738707987) (lf 56630151012359) (lf 9150634525732254580904) (lf 9664225296)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 134706483716275) (lf 15436374118)) (node (lf 7583703081) (lf 1777753) (lf 3293443) (lf 15033172046)))) (node (node (node (node (lf 2617368583) (lf 14630559834) (lf 2617368583) (lf 2617368583)) (lf 102816619585683) (lf 136904298930377) (lf 3162407)) (node (lf 10134659219) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3342697)) (node (lf 51129505521691) (lf 1663051) (lf 68726792478797) (lf 119856968712216)) (node (lf 12416589993) (lf 50033618214931) (lf 2040023) (lf 15436464230))) (node (node (node (lf 9740205152083657170950) (lf 15436914790) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16443187381) (lf 120960977617098) (lf 3408193)) (node (lf 30238247673863) (lf 4094107697) (lf 827491) (lf 3359091)) (node (lf 18143888220177) (lf 7315497035) (lf 1974385) (lf 10469621788)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 68727329366077) (lf 133053121708086))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 1515577) (lf 53332555702301) (lf 3490127)) (node (lf 48932092911641) (lf 1745097) (lf 15503777959) (lf 3383707)) (node (lf 1466531) (lf 12322848423588720590862) (lf 132506722107568) (lf 12483584058)) (node (lf 12684992653) (lf 48934106587207) (lf 1139544861982818492) (lf 639043))) (node (node (lf 11745222795) (lf 1414163272302936090) (lf 8265136760400524181660) (lf 3318163)) (node (lf 10537361547) (lf 5436416071) (lf 59930564976683) (lf 123154966773776)) (node (lf 10847144904496058220550) (lf 132506252353741) (lf 1099011914909499570) (lf 16107462768)) (node (lf 132503030849709) (lf 53332287348761) (lf 3482023) (lf 15704342606)))) (node (node (node (node (lf 9597689991) (lf 131956025983066) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 8265118743802991411352) (lf 3211569)) (node (lf 14161207443) (lf 8389107757) (lf 15101296856) (lf 3457387)) (node (lf 121506572230805) (lf 58829979639883) (lf 110016824881924623227781164) (lf 126454038577176)) (node (lf 58827831877675) (lf 102158438020455122562727954) (lf 1990839) (lf 2031790))) (node (node (node (lf 1138699) (lf 16108003440) (lf 1138699) (lf 1138699)) (lf 1499191) (lf 120410617757850) (lf 3547567)) (node (lf 10268893331) (lf 1441184869865881632) (lf 1876195) (lf 3228021)) (node (lf 53328528777233) (lf 7315628109) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 4094009387) (lf 5973385237) (lf 14020102025498824900668) (lf 12482887738))) (node (node (node (lf 86321394720907) (lf 16644964464) (lf 86321394720907) (lf 86321394720907)) (lf 3825639449) (lf 139103322218715) (lf 3408215)) (node (lf 828746454143238280) (lf 1876181) (lf 13282128667113555558440) (lf 3506559)) (node (lf 1417379) (lf 62127843434573) (lf 64329148555315) (lf 14362632278)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 8658067553) (lf 15435874371))) (node (node (lf 26940249612303) (lf 103366643826858) (lf 6510338127) (lf 3539297)) (node (lf 120407060603027) (lf 7047094345) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 127005338427527) (lf 123709085524113) (lf 13724904574675183108148) (lf 2031779)) (node (lf 132503030833297) (lf 12691760790363645214744) (lf 3293449) (lf 16912449614))))) (node (node (node (node (node (lf 1335431) (lf 126458199326806) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 136904298930391) (lf 3490077)) (node (lf 936828446616682632) (lf 4094124085) (lf 53332555800657) (lf 3424615)) (node (lf 12550627467) (lf 13490512009) (lf 129758144512170) (lf 10200834072)) (node (lf 7046766631) (lf 1080987069898653840) (lf 139104933028053) (lf 1425475))) (node (node (node (lf 13355835527) (lf 15369764960) (lf 13355835527) (lf 13355835527)) (lf 7852204085) (lf 12765570287955625001034) (lf 3522871)) (node (lf 46731190542357) (lf 139100906021045) (lf 63229100089443) (lf 3309933)) (node (lf 990895282651824268) (lf 129207314784459) (lf 139104396091597) (lf 138548666662936)) (node (lf 96218878664843) (lf 133605361377491) (lf 16712114409) (lf 117659958689846))) (node (node (node (lf 5033385995) (lf 16913309820) (lf 5033385995) (lf 5033385995)) (lf 1396146674501828630) (lf 53332555816989) (lf 3342661)) (node (lf 14429642899) (lf 581699) (lf 1612345848116297798) (lf 3449251)) (node (lf 6509830161) (lf 14832771277) (lf 132507057856689) (lf 133051376877596)) (node (lf 7315365933) (lf 14295916693) (lf 139104664395965) (lf 15369453626))) (node (node (lf 918828892453707914) (lf 1116994424628740264) (lf 139103322218709) (lf 3178841)) (node (lf 1269787) (lf 56630687899719) (lf 136905372803273) (lf 11678122000)) (node (lf 1482925) (lf 62128917192783) (lf 1666395090623021106) (lf 1876003)) (node (lf 3288702993) (lf 119311441748119) (lf 3162371) (lf 16912449603)))) (node (node (node (node (lf 89070240874630) (lf 16644751446) (lf 89070240874630) (lf 89070240874630)) (lf 63225878437907) (lf 136904298930389) (lf 3260709)) (node (lf 5570224147) (lf 33539064504349) (lf 53332287299617) (lf 3228009)) (node (lf 120409073868939) (lf 15638143177) (lf 68727060930667) (lf 102264782405656)) (node (lf 11879653543) (lf 63227757764691) (lf 9298276040562678857908) (lf 15033811040))) (node (node (node (lf 7305658333200028598407) (lf 133055940280416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16443154611) (lf 121510733439131) (lf 3277117)) (node (lf 954862087519248530) (lf 139100905906333) (lf 1089997568963535010) (lf 3408241)) (node (lf 1261710) (lf 1679437) (lf 8855504637150434525356) (lf 100066027552796)) (node (lf 129204361715851) (lf 1089990970819895442) (lf 1121530463204868280) (lf 126456051843126))) (node (node (node (lf 10403045515) (lf 16644882534) (lf 10403045515) (lf 10403045515)) (lf 12282388647) (lf 68725987057749) (lf 3408207)) (node (lf 7896026202252887867526) (lf 630857) (lf 15638257891) (lf 3391869)) (node (lf 811043) (lf 44535523139655) (lf 132506990739632) (lf 1425571)) (node (lf 12685025453) (lf 16443482325) (lf 139104597278908) (lf 133053390143546))) (node (node (lf 9731956871) (lf 32439015923739) (lf 139103322218653) (lf 3440987)) (node (lf 50031738707979) (lf 56630687883271) (lf 9150666052578913616040) (lf 9664315408)) (node (lf 1368103) (lf 62128917192777) (lf 16309313747) (lf 15704342563)) (node (lf 7583703057) (lf 53332287348821) (lf 3326211) (lf 827470)))) (node (node (node (node (lf 4764852231) (lf 15369715802) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 123709622395033) (lf 3162411)) (node (lf 10403094675) (lf 4094074909) (lf 106390194929471083827036192) (lf 3359083)) (node (lf 33537051025421) (lf 50033081294923) (lf 68726792478765) (lf 123155503644696)) (node (lf 15637815465) (lf 63227757748243) (lf 2039991) (lf 15704899690))) (node (node (node (lf 92919001391241) (lf 15704342629) (lf 92919001391241) (lf 92919001391241)) (lf 12685058197) (lf 990912328639266970) (lf 3473729)) (node (lf 47832447000599) (lf 4094107681) (lf 860261) (lf 3391859)) (node (lf 2214830105) (lf 6241787981) (lf 62129722695761) (lf 117658213859356)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 68727329235005) (lf 16644489270))) (node (node (node (lf 13624369291) (lf 16644915306) (lf 13624369291) (lf 13624369291)) (lf 3825655861) (lf 68725987057693) (lf 3162451)) (node (lf 84628054252200188107210772) (lf 1876169) (lf 1044962122311188646) (lf 3408255)) (node (lf 1859747) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 639011)) (node (lf 15906349229) (lf 48934106587159) (lf 1056863) (lf 14362001475))) (node (node (lf 11745222791) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3375457)) (node (lf 12550643867) (lf 5973286983) (lf 58830516477995) (lf 15369109520)) (node (lf 96218610196615) (lf 123709085556881) (lf 2007157) (lf 16241279011)) (node (lf 97318524493969) (lf 48934106505241) (lf 3514795) (lf 16107044942)))) (node (node (node (node (lf 10134560903) (lf 133055537627226) (lf 10134560903) (lf 10134560903)) (lf 3825639475) (lf 9150562459341049888920) (lf 3359031)) (node (lf 12013756563) (lf 8389107741) (lf 15101296848) (lf 3506539)) (node (lf 121508719730843) (lf 50033081278475) (lf 139104396091627) (lf 128653061865496)) (node (lf 58827831861259) (lf 120410953392339) (lf 1892567) (lf 16912859260))) (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 31339772796967) (lf 1810525) (lf 3178821)) (node (lf 10268893319) (lf 1441222253529727024) (lf 1908965) (lf 3277173)) (node (lf 6509830173) (lf 100344827939109294114947084) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 7315234859) (lf 7852499029) (lf 14020102025498824769596) (lf 117660227125306))) (node (node (node (lf 112710479093899) (lf 138554572243056) (lf 112710479093899) (lf 112710479093899)) (lf 101717107974297) (lf 123709890977949) (lf 3424599)) (node (lf 972861642219094152) (lf 125358554317000) (lf 13282160193960214593576) (lf 3539327)) (node (lf 1482915) (lf 44535523155985) (lf 64329148424243) (lf 14630469667)) (node (lf 96768768688270) (lf 12617996333166656897046) (lf 1056893) (lf 15704342595))) (node (node (lf 82209907429036952849055752) (lf 103366643826842) (lf 6376087639) (lf 3162467)) (node (lf 102814874558603) (lf 7047159881) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 6715398561535624495238) (lf 132505178546321) (lf 13724936101521842143284) (lf 16912449571)) (node (lf 797232803100295312) (lf 12691792317210304249880) (lf 3375377) (lf 119861129461846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd42433c4b90a35 0x131a434c36708fa 0x1322435c2c7059a 0xb7a436c149029e) (w 0x1b54319486f8612 0x18ee2fc863a90e3 0x1762439c1ef0589 0x19da2fdc5fb0da6)) (q (w 0x1b5436948758daa 0x125c43bc5d90cee 0x18a636a862890f3 0x56432286750c21) (w 0x1a2243ec2d110f7 0x21fe26686898bea 0x1ab2440c34110dd 0x1a92441c6d30daa))) (q (q (w 0xb4428d86430d8a 0x22160d681e28a37 0x221e40e84470e89 0x1b7a444c6dd0bb1) (w 0x1d22445c5d90bf2 0xa2c3a2488d8516 0x224604c812e911f 0x85c00748938262)) (q (w 0x334099489582aa 0x226614682be912f 0x153244dc6290c65 0x13842a7489d8a3e) (w 0x127c1e08880913f 0x228621d8439093a 0x1282451c51f0a09 0x30c09848a5882e)))) (q (q (q (w 0x22a6061812c914f 0x30c3d348ab8f16 0x3a456c12d0182 0x22c603a88af8eba) (w 0x22ce20480c301bd 0x1e0c3a88075001d 0x19e633d8678916b 0x194a31cc4950c72)) (q (w 0x10642d746538d66 0x22e61bd84a0916f 0x188a32ac67b0ca9 0x1b5433545f38be6) (w 0x18ae368862a8c47 0x20ca335c5e50f85 0x179440948bb8bbe 0x1d863b0800e917b))) (q (q (w 0xb0a311c6230d99 0x1e0400746398c72 0x1d963b2800e917f 0x3d43aac755001d) (w 0x1b642ec48c181e6 0x222e44586268db3 0x230e235846705bd 0x231624084830ffd)) (q (w 0x231e23f84810fd1 0x232623e84831001 0xb7c3b4c769001d 0x414084800e9197) (w 0x120c3ae87ff119b 0x1b5430f48cf8902 0x1892468c6330c3f 0x130c2e545f78bee))))) (q (q (q (q (w 0x10d444086258982 0x197a469c45d093e 0x1b5432d465f8d8e 0x1d463a8800e8cb7) (w 0x77a46ac65f0ca1 0x118c16f41a7834e 0x196e32d867691af 0x5b246cc6d10d9d)) (q (w 0xb423aec8050eba 0x130c2e648db8c7e 0x1e040b648dd8982 0x17c43094781908e) (w 0x89443d45f182b2 0x1d4097422585a2 0x21ee05e812c8c27 0x42c09948df8206))) (q (q (w 0x41c081876091c3 0x1d409948e38216 0x239e315862091cb 0x3a474c1050259) (w 0x11ec24a48eb820a 0x19b6368866c91db 0x179441848ef8cba 0x23ce344866091e3)) (q (w 0x206247ac6c70ca1 0x23e642688f78726 0x23ee146828b0e95 0x176416188710da5) (w 0x1d0247ec29f10e3 0x1f3a47fc7c90516 0x1e7a480c7470516 0x2162481c72d053e)))) (q (q (q (w 0x3a482c743053e 0x47405749078e9e 0x3a08ec09707a2 0x129c41547598eb2) (w 0x153c18584ec9213 0x19ec36e490b8aa6 0xc2418785548dbb 0x17d62fa86b0921b)) (q (w 0x1cec419844d1025 0x1a5e36a86968d63 0x1ad2487c6c70d71 0x59c13346b58daa) (w 0xd0c19646d582c2 0x4ba488c439087a 0x1dc3c4491380a2 0x31c09649158eb2))) (q (q (w 0x1adc3688620922f 0x2466079812c8c43 0x246e06580c7001d 0x14c248ec55310b5) (w 0x31c474491f8982 0x248e05881309243 0x2496160889b04e5 0x1ada493c6c90bcd)) (q (w 0x188412349298da2 0x1adc36886848c43 0x213c2cf880e8d6f 0x164c2ca88069257) (w 0x1654406492b9256 0x203a497c591125b 0x24c649788610b36 0x24ce3d3859d1019)))))) (q (q (q (q (q (w 0x24cc2d1859b0f69 0x17a42f380009267 0x17a607c812e8bcf 0x1d92357c8d90d5d) (w 0x7240db4935820a 0x24e60148130926f 0x24de0f1893703c1 0x24ee0a8815303c5)) (q (w 0x96c3924937926e 0x226e44d8274927b 0x24fe2eb828d0582 0x9da4a0c10b0871) (w 0x17e431649438416 0x18b606581308bf3 0x1fa44a2c5950ff5 0x252612d8712928f))) (q (q (w 0x4b24a5c0b10259 0x11f43f4494d813a 0x12f4257494f88f6 0x25144a7495182ae) (w 0x15c285494588fa 0x1654418494f80aa 0x23264a287ed1192 0x153c2a9830b0705)) (q (w 0x144029850a928b 0x255628f850692a7 0x24924abc5770b95 0x173a492c5d70516) (w 0x256e2bb8959850a 0x24924aec51f0b95 0x165c41849258416 0x16543d3495f8f56)))) (q (q (q (w 0x82c2b349618b2e 0x244e02a891292c7 0x25962c98591095d 0x91a46bc46111ad) (w 0x255a468c2c111a2 0x10e24abc5610a1a 0x1acc34e4967821a 0x174411c85ca92d3)) (q (w 0x7340e981de92d7 0x72c0e781de92db 0x25b64b685d112df 0x6024b8c18f03bd) (w 0x77c0f1818f0052 0x24dc02a81e2831f 0x3c49d874e92e7 0x25de105827292eb))) (q (q (w 0x10d234cc6d10d31 0x14ba4bcc4610746 0x129c498497b8a92 0x14342e8497d9256) (w 0x1ae4363869a92ff 0x9c235cc56109f2 0x138c2a649818bf2 0x2616286854c9307)) (q (w 0x17424c3c1e50aa9 0x1b2432b4989879e 0x262e26c84c68caf 0x2082324c6c90c91) (w 0x41448a48eb91d6 0x4c4096804f0fd6 0x21ce2eb8872922b 0x15024c6c50f0b81))))) (q (q (q (q (w 0x1b1c343498f8a1e 0x264622d82de8d8f 0xb7a4c9c4010939 0x65c27649958792) (w 0xb7a276c54d0aa6 0x101416f49978796 0x73c15849998802 0x267620a82de9337)) (q (w 0x26424cfc99907d5 0x42409749a188b2 0x239e47382469347 0x78a4abc95709f1) (w 0x25a427e49a5835e 0x1c26384800e934f 0x26a63f88481102d 0x239e4a1820b11cd))) (q (q (w 0x18fa4a1c4810f19 0x18fe1688001124e 0x29c05280330062 0xc609a80d701b2) (w 0x163a019c9430f11 0x2082052c5c70472 0x3a053c7fb0902 0xdec16f40d782b6)) (q (w 0x56e036812e81b3 0x163e38884810e29 0x171e25083470939 0x249e16982d9083e) (w 0x23143f5847f0fd1 0x201424187f0918b 0x1e24241878a9287 0x1d6424188ae9357)))) (q (q (q (w 0x127c184849c935b 0x26c61e585ca935f 0x26ce3fa84831011 0x26d637884830ddd) (w 0x26de40584830fed 0x26e63ff80eb0e6d 0x26ee3c5847f0f19 0x33a256c4bd0959)) (q (w 0x11742e749bd813a 0x10f41a18438937f 0x270e1bb849e9383 0x1b5a4e2c8770925) (w 0x176421389c78cda 0x11e42ee84451393 0x166c2cf84ae9397 0xc5c18f863e895f))) (q (q (w 0x10d402b832c939b 0xa7c16049cf8872 0xd3429849d18bbe 0x274e085827e8a63) (w 0x275627f826f0acd 0x15524ebc50f09f1 0x196c24b49d989c2 0xe3431f465b87c2)) (q (w 0x104416f4395872a 0x103c4ce49db882e 0x3661ba80d8933b 0x109c34e86b30ce1) (w 0x9f234ec31d09fe 0x78a359c22f0472 0x66401d497192e2 0x277e291850493bb))))))) (q (q (q (q (q (q (w 0x278626d836f0a79 0x4a2445c88b048d 0x17dc331412980da 0x1b6c2ec45f7848e) (w 0x278e1b3853c8db7 0x1b762ec86dd0cc5 0x27124f2c6d70bb1 0xaac39649e788ae)) (q (w 0x1114223879f13d3 0x27b622289c493d7 0x1b3e36786d10dad 0x27be2dd86d78bb2) (w 0x1242323c64705a1 0x198a369c6d310ea 0x1b3c2e046638cf6 0x17e436f46cf8bb2))) (q (q (w 0x9de2ec827710eb 0x4b24f8c5910f39 0x14c09749f38136 0x189e31e862693eb) (w 0x23324fbc8c30939 0x5144e248cd8e9e 0x27ee14a827293f3 0x126a4fec0bf0259)) (q (w 0x17624ffc34d0692 0x190c16848839106 0x28062c085ca8c87 0x10d23a7c74f1235) (w 0x127a48dc32708b6 0x19141684a0386b2 0x13340c384de8c8b 0x1b4c2ec4a05898e)))) (q (q (q (w 0x19ce33d86728da7 0x1762503c10f0879 0x11842e5487590ea 0x141402c832a9413) (w 0x21d41394a0b8a0e 0x1a1e47a868690eb 0x160c47ac4670b95 0x21de43b8494941b)) (q (w 0x10a2507c0e70851 0x12824e3c5d9138e 0x172a508c49f0792 0xba41a84a139186) (w 0x21a61748868942b 0x4c250bc4e10a99 0x12b250cc12d009e 0x5440bf44ad82ae))) (q (q (w 0x1636261858c82ff 0x86a258c1570961 0x54c0d9421b82aa 0x6de0a981b68367) (w 0x6020dac1530369 0x130c2c5418182a2 0x8660aa82188b17 0x13aa297c4c10a5d)) (q (w 0x12fc27744eb897e 0x14ce260853289df 0x2924b2c15712c9 0x55c25740a5879e) (w 0x68e0a581a2895f 0xc8a192c2c90649 0x12dc26e43238592 0x137e25b84de89bb))))) (q (q (q (q (w 0x15f22bfc4bb0afd 0x12e428e457d8976 0x146625c85188a3b 0xe6a1cec2cb0739) (w 0x52c0d0439b8596 0x5d60a481748343 0x12aa254c14f0951 0x13044bd44ab829e)) (q (w 0x269603a89a492f7 0x23aa0c7c93b031d 0x11ec32d48eb8efa 0x24ee16489cc8cb7) (w 0xe524e6c47913d9 0x177c47e43958596 0x17b62f6800091fb 0x22f7c5ef0001))) (q (q (w 0x18240ac40018bd6 0x182630581588bd7 0x562305c60d02b1 0x18440ac460d8c1e) (w 0xb4632082d082b3 0x176219fc64d067d 0x1b4419f45d98dbe 0x181e33d8606867f)) (q (w 0x19fa300c63d0c01 0x1b2430a460f8d92 0x185636486168c23 0x182230bc6cb0d75) (w 0x1b2c16846098d96 0x18f6362868e85a3 0x2320c6c50d79 0x1b1430540018d8a)))) (q (q (q (w 0x190e36286428c17 0x1832326c6ab0d21 0x19d42fe460d8d56 0x17b633a85ec8bfb) (w 0x17ba322c6750c89 0x54400745ef8c62 0x57e0af800e82a3 0x3a0abc157001d)) (q (w 0x554007415382a6 0x5760ae800e82ab 0x3a318c76d001d 0x1dd400746758ef2) (w 0x19fe395800e8cf7 0x3a347c77d001d 0x1b9400746918ee2 0x1e003816c801f))) (q (q (w 0x5b2005c00b02d9 0xb34254400d801a 0x12a616684aa82db 0x12a20b6c4b502d9) (w 0x12f425844a9896a 0x29626180a48957 0x2262258c34912f5 0x17744e646ab8bbe)) (q (w 0x1af647984c68d77 0x193a362c31d1429 0x1b143c446c98cda 0x3ac4fd46cb86b2) (w 0x2c00381548da3 0x1b9614582c08dbf 0x2722395c66d13c9 0xd342a9476d863a)))))) (q (q (q (q (q (w 0x1dd62ef879e8ee3 0x18ca3bcc023019d 0x220c2a0477d8bf6 0x23ce46a83569133) (w 0x4ba4bdc8ef0859 0x273603489c981ce 0x15342aa81d3123d 0x275c4b486da93db)) (q (w 0x14ba50ac7970f32 0x28762e78a1b83ae 0x3dc13f4a1f91ea 0x288e14e85f09443) (w 0x289617582e30c7d 0x3d4097804b0241 0x220e441853c944f 0x49404a82370159))) (q (q (w 0x1a0a056c12d0242 0x11b44e146838bde 0x28a602881b49387 0xb0a515c77d0589) (w 0x140884a2d8c66 0x28c60348130945f 0x1b3a519c19d10f9 0x1b3e3cb87990a1e)) (q (w 0x10d244cc50f1131 0x14345054a358682 0x15844878650946f 0x1ac17683549473) (w 0x28f61cc893a9477 0x1b2c364c6c9084d 0x1e2418e84810726 0x28fe05883e28d97)))) (q (q (q (w 0xa0413e81030435 0x170451b86ce9483 0x10fc36b879f1206 0x1164234846712a2) (w 0x164c4f8879305be 0xb7c22c80330f3a 0x1df416040338f26 0x16bc12a89030276)) (q (w 0x1b9c3cb8a0b0a8a 0x1e3439683810d96 0x154a365c5930f2a 0x7942e086d78a1a) (w 0x23f64f288fd11b2 0x16543c586cb1421 0x11642348467087e 0xf24019859312a2))) (q (q (w 0x1e743c982df079e 0x26ea019c9f10f36 0x11643ce80330b2a 0x16ea019c79305be) (w 0x2364213856109e6 0x1b442af842889e7 0xf142e746cb8b7e 0x26ee0e685328da3)) (q (w 0x542019c0330939 0xb8c49d49f1804a 0x191434942e385d6 0x290e28f8a0a946f) (w 0x1982341c68302d9 0x129c1ee84f912d2 0x29161c9831d05d2 0x4c2523c06f0261))))) (q (q (q (q (w 0x1a44914a498192 0x292e073894a9247 0xca29ec50f0a79 0x1e4c16f879d081e) (w 0x287650e85ca8067 0x161c2e54a4d8b0e 0x29461468870949f 0x1b2e22680eb0d95)) (q (w 0x1632529c2390ba1 0x243c33742398472 0x4b406d812094ab 0x295e26c854c81b7) (w 0x8e62e582390ba1 0xd5a52cc3430a09 0x153252dc12f00d2 0x27ac2e84a5d86b2))) (q (q (w 0xd3c24849eb887e 0x19b433c83dd084e 0x1b644f288890cbe 0x1b4e1b386d2869f) (w 0xb7a1a7c393069d 0x4aa52fc47108e6 0x26c2530c0e700d2 0x298e11c89b18792)) (q (w 0xb024eac9d50859 0x71c28c4a65828a 0x1462533c5bb0b7e 0x13644c245198d4a) (w 0x154c185854e930b 0xf84009835694d3 0x149c4e74a6b85d6 0xccc1a84a6d8a3e)))) (q (q (q (w 0x4c2f74a6f866e 0x29c61aa83510086 0xf84047839d0cb2 0x73c2a7439d87ba) (w 0x29d607c843894e7 0x1bc53bc09d120d 0x10e421d812d00a6 0x24c1cd4a79825e)) (q (w 0x1412049c5630ac2 0xc9253dc521064e 0x10e1aa83510086 0xc9619e833309f1) (w 0x1cb231ec63d0d49 0x17c434a4a7d827e 0x2a062e1854c94ff 0x299e32286a714cd))) (q (q (w 0x86a52bca57098d 0xa0c1408a83845a 0xc24187889c950b 0x189c1018246950f) (w 0x3fe07f82809513 0xeb2545c6330589 0x246c546c43b0142 0x2a3e16c845b064e)) (q (w 0xf72548c0d9093d 0xba41f04a9385d2 0x264e4c98a90952b 0x2a5e16984e313d9) (w 0x10ea175c2eb1275 0x240508a99865a 0x2a5254dc9cf075a 0x2540574a958162)))))))) (q (q (q (q (q (q (q (w 0x1b0a54ec0e301ca 0x19e44764a9f8be2 0x1cb41c58a7491db 0x271432f845707ba) (w 0x28fa53ac2e90db2 0x28fe21c812d0716 0x1e14396820b13f5 0x28fc073810b01f2)) (q (w 0x197c31585970f06 0x1e7417486d913ca 0x2a862c98794947f 0x1e7c3cd879d147e) (w 0x4ac05f8a76947f 0xc54194835300d2 0x1c2c07c84390876 0x29de09f81450e5a))) (q (q (w 0x2332551c2550581 0x2c4096813100de 0x1a4c502855b07c6 0xda43228a670dce) (w 0xfbc1f9849506b6 0x197c36388d90cf2 0x1b644f28889138a 0x14d42c9879505d2)) (q (w 0x13c43ce87870f22 0xd9c47688888ab7 0xf822adc55b0f32 0x1a40588355091e) (w 0x1cb407c812f025a 0x1b6c32f8653027e 0x164c3ca82e90db2 0x1e7c21f855b0f3a)))) (q (q (q (w 0xd344dd455b8f36 0x28fa466c5050a16 0x68a2adc78f0ab6 0x1e720d1c60b0c32) (w 0x156e2ad878b0b2a 0x1c2c03681430dcd 0x4b4455812f0e9e 0x164c3ce474f8f16)) (q (w 0x26ee0f282c291db 0xa1419382df14d2 0x25742e885050b0e 0x236a51fc7930a3e) (w 0xccc021c0430c92 0xd9c43483f305d2 0x16543c546498772 0x125424b864914cf))) (q (q (w 0x18ec51f879906ce 0x22242ec86530cf2 0x23b43ca89510db6 0x13c43c687870f22) (w 0x27a40d946498f3a 0x141c19481cb027e 0x6ce28f85d10a0a 0x6cc3cc836714ed)) (q (w 0x23b44a886db0ca6 0x22720d9c78d0c92 0xd641b3879909ce 0x192409f84948c93) (w 0x119439688890cf2 0x156c0d9843f11ae 0x1e343c7879d0f26 0x156e2d984f88367))))) (q (q (q (q (w 0x195c21d8093062a 0x1cb446d8a7501f2 0x1e4422b844f090e 0x243c253878d0f0e) (w 0xd844f286990db2 0x3e453c409386b6 0x1e7c48188fc8c93 0x1b9c04986490e5a)) (q (w 0x1e7c3c6835906d2 0xc542ad85608127 0x3e421c843b0716 0x1e622adc4570e5a) (w 0x156c24a83670126 0x222448786990cf2 0x1e5425386d913ca 0x1e7c3cb878d11da))) (q (q (w 0x241c063878a8127 0x2814011806d05d2 0x1914349812d025e 0xd843c38791089e) (w 0xda4373835b06ce 0x1e2c1fa870a8caf 0x1b448380c7017a 0x1a4e096812f0046)) (q (w 0x1b1c3cf8657138a 0x195e1b486e70db2 0x22ac21b83c70159 0xba418a804b144e) (w 0x8c1aa835300f2 0x4b4097869300d2 0x24c3cd404b81f2 0x1cb2049c1b30f1e)))) (q (q (q (w 0xda4373813f0c92 0x12440258a7c8c93 0x1a6432986790ab6 0x279436d8889121e) (w 0x23b43ca84a70db2 0x12e3cf87970c92 0x4ba2adc06906a9 0x12c049464980d2)) (q (w 0x6cc3c7878d0f36 0x24e29385ca8097 0x10ec1c5831512ad 0x165c3c146938872) (w 0x158a455c20b0dcf 0x1e14455827312b6 0x1a6434980e70216 0x1b644f2890f0c56))) (q (q (w 0x1e6c4768795094e 0x12c3c6879d0f2e 0x22ac4fd404b8366 0x42c07c87850e5a) (w 0x125432b88ab81ce 0x2794315879f0f3a 0x4b232bc8890cf2 0x1cb407c874f152a)) (q (w 0x156a47ec48f027e 0x22ac3a7812f05d2 0x18ac329865711fa 0x1b644f286db0cbe) (w 0x1e7c4768795094e 0x156e21f87970f3a 0x7942d782550589 0x139c2a685550b86)))))) (q (q (q (q (q (w 0xd641b383ed0f32 0x1e7421f8495138a 0x176431d88890cf2 0x235c232872d027e) (w 0x1e4c0d9804b0ab6 0x12e3c6878f0f36 0xb7a0d9c4e705bd 0xb7a2adc40b0806)) (q (w 0x21ba209c41b0826 0x153220dc3c9068e 0x2a3421a46578a42 0x21be14682c08e9f) (w 0xb0a07ec0fd0871 0xc9c4ef48ab851a 0x162415385ce864f 0x240e24e804a91fb))) (q (q (w 0x233418a843114b5 0x116c01982e91172 0x254453388890caa 0x1e3448185930f2a) (w 0x682483c79d0096 0x13ec30ac5eb0c2a 0xa8414a82a30642 0x1e643678a150a1e)) (q (w 0x131c26681871172 0x1e7c3a6879105d2 0x1b1c22f872d087e 0x129c4f286990db2) (w 0x164c3ca879b0f2e 0x1e34481845b0066 0x1e74533879d0096 0x117424e42a1920e)))) (q (q (q (w 0x12c3c682a10547 0x1b6448785608543 0x1d3c440849e8d9f 0x267422d840f1207) (w 0xa84203878d0f26 0xf8a025c04b0f3a 0x164c3ca82e91296 0x198c339842901ce)) (q (w 0x11141c9879d1112 0x1e3c3cf879b0096 0x1742150c79d14ce 0x2e4373478d855e) (w 0x121c1f9864714e2 0xe4c17483dd07c6 0x110c3a687870f22 0x1e743c78a670882))) (q (q (w 0x12c44486630caa 0x1b9e47687950f36 0x132c3cc84d91139 0x29c400c835906ce) (w 0x23418b86471276 0x109c1f183f307de 0xe4c174834f0852 0x19543a687870f22)) (q (w 0x1b1c44486730cc6 0x299c3cd804b0db2 0xa8447687950dce 0xca046c79d0f1e) (w 0x283a019c2d505b2 0x2c424e812d087e 0x2224331867307c6 0xe4c2c9879505d2))))) (q (q (q (q (w 0x1e74046879b0096 0x2272150c79d14ce 0xe4c53346e781b2 0x1e744abc76d120f) (w 0x12c22287970f36 0x256e150878f0f3e 0x27540cf83990bdd 0x11044f586470f0a)) (q (w 0x1d343c387910886 0x1d3627c850d09fe 0x27524f4c2e914cd 0x14344f58785120e) (w 0x164c3ca84a709f2 0x2794339890f0d32 0xc743cd88890db2 0x1e3c02582a10f2e))) (q (q (w 0x1e744ab879d12b6 0x12c15087970f36 0x14344f48a568f0b 0x1b1c34c80d909f2) (w 0x129c36c89e5142a 0x1e4c3cf88ed0f2a 0xa843cb831d0f36 0x1e14019879d0096)) (q (w 0x281431e851c8067 0xbf419c8537037e 0xd4426384f909fe 0x279432a86c70d32) (w 0x129c4f488890db2 0xcc2d888ed0f2a 0x1e441508797063a 0xce3cd804b0f3a)))) (q (q (q (w 0x1aea150c3911479 0x1e2c206870b028a 0xfb43ce8445069e 0x1e6c025878f0066) (w 0x18f60a28492869f 0x1e3a3c2c3931525 0x1c2c2fd86770c7a 0x198c3c2878b081a)) (q (w 0xfb447687951112 0x1e74019879b0096 0xbb4172874c881b 0x1d3231ec4a7063a) (w 0xd5c2668361002a 0x1e7c206863d06a2 0x1e5c18e84a7069e 0x1b1c4878699011a))) (q (q (w 0x1b644f286550ce6 0x1e3c47687951112 0x195a046c79b0096 0x1b743c2434f81b2) (w 0x101c3c58aa1081b 0x12c01983ed011a 0x155a019c79d0f36 0x75c2e7404b83fa)) (q (w 0xd341a28434811b 0x14f61b3853c8aaf 0x173231ec3410a99 0x149c50046578a52) (w 0x1b761d188d705be 0xce3ce85910065 0x1b2a3a6c43f0939 0x31c48c46cb852a))))))) (q (q (q (q (q (q (w 0x7c4304861c8f23 0x159c110857e83e3 0x293416f42218ac2 0x235c52782de8c3b) (w 0x1e5e04d827e8f2b 0x8e23cfc5770b5d 0x17c2476c2df0a46 0x15f2483c1e903da)) (q (w 0x265248cc6450d82 0x2a7c2be49578686 0x8a41dd891892b7 0xb7a114c5c10b76) (w 0x16ee28f8a871362 0x86202bc057025d 0x85c1414995845a 0x27a617e84c693ab))) (q (q (w 0x13fa4f5c0c50259 0xeac07e49fb833e 0xb64293823881fb 0x172c1a48a1a941f) (w 0xb642974a158b9e 0x289e1c983de9437 0xf7251ec0f30255 0x225413f4a3f8726)) (q (w 0x109c47783e2949b 0x101c22d874e91df 0x230c24f4a4f933a 0x23b646188ec94b7) (w 0x127a52dc41514b5 0xcc3c44a6788ba 0x1e262f2878e8067 0x12823bac7750065)))) (q (q (q (w 0x1e243c9878f94b6 0x29d62d485ca94b7 0x1b2618e86c90d89 0x1e6601985e30f31) (w 0x173253bc5850b9d 0x296c3ce45858b0a 0x1e7252dc7750066 0x12743c98375133a)) (q (w 0x1e6452d80d908ce 0xcc3c487930eea 0x1dd62fc82748067 0x1e2616f834d0a99) (w 0x1e4e16f83c1139d 0x15323ccc0a30759 0x296e29385cb0b5a 0x4c202dc05b067d))) (q (q (w 0x3ac214433f8182 0xcec1de822494f3 0x46c08c81890386 0x46e07987508233) (w 0x54a0e1c1ad0505 0xa542e0422580aa 0x46e07a811a8677 0x16fa1dec1b10505)) (q (w 0x29f614c82c1044e 0x2a36236846905bd 0x2a4e143825d0581 0xa0454ac22d0505) (w 0x17ec1458a2c953f 0x2a8623385d0945b 0x772552c3690dd1 0x1c40f044d189a2))))) (q (q (q (q (w 0x2a9e03981e080e3 0x77a554c07303bd 0x6b41404aab83f6 0x41405e8132955b) (w 0x25c40c081e2955f 0x173a559c1af1563 0xf244c84ab5845a 0x10ec05084349323)) (q (w 0x2ae60db81dc956f 0xd3e207834f1339 0x4ba55dc1fb03c1 0x6b41964abd81ee) (w 0x270614189c1087a 0x2afe25685750b49 0x23ce17488f30f09 0x25ee1c9897b0f09))) (q (q (w 0x142c28383450655 0x2b0e10b827e9583 0x2b161fa89610f6d 0x49a26ac4d50301) (w 0x1742563c125012e 0x602564c1cf03a6 0x5e40ee4acb8326 0xa0404f827c959b)) (q (w 0x2b460e78552959f 0x1e0c3d280731549 0x48c0ea8064954b 0x5bc0f140658242) (w 0x295e3448a5683ab 0x10e22a8c4d90aa1 0x1adc2b04ad391ae 0x2b5e117821a95ab)))) (q (q (q (w 0x55256cc50d0a81 0x242a56dc09b0046 0x20ca56ec16103ea 0xd041c14adf93ae) (w 0x175c12d88d095c3 0x8b611682b291a3 0x552468c28b11a1 0x145c2de4ae38136)) (q (w 0x2b9e0d58a8495cb 0x2ba60a9815103c5 0x2bae06580c70ec1 0x2bb6145813b0585) (w 0x24d2577c14110e5 0x31c38449358212 0xe2c2b34af18e26 0x2bd6314827295e7))) (q (q (w 0x142257bc20b0ac9 0x2bee18a8af98a1a 0x159257ec4d90991 0x82c1224aff9252) (w 0x2c0e1b587ec9603 0x2c16082809d0265 0x2c1e07c84650875 0x281c1d683c30875)) (q (w 0xc00480ce9613 0x2c361e183ac9617 0xb5423086d115a5 0x814148827088c3) (w 0x2f405f87608523 0x234610588d08da3 0x158a587c4a71035 0x139c2a64b11894e)))))) (q (q (q (q (q (w 0x141c1a2850a9627 0x2c5e1748354962b 0x141258cc36b0a85 0x3dc0964b1b8982) (w 0x2c7e2f1885e963b 0x17624f1c5e113c5 0x186a4c0c28d1302 0x19d230dc1a10bda)) (q (w 0x2c86420800b000e 0x2c8e00688df0f8d 0x4c2592c10b0505 0x21ea593c0bf00ee) (w 0x1d40ef4b29820a 0x13c4f84b2b8356 0x5424f8c1df03ba 0x2cb60ee807500ee))) (q (q (w 0x10fc22685d10f71 0x2cc60d58152965f 0x41c1404b338502 0xa0456789f0966b) (w 0xeba59cc1a5166f 0x247a59dc42f0786 0x247e2a785550692 0x4ca59ec07712dd)) (q (w 0x57a59fc0bd0206 0x9fa5a0c07500ee 0x3040964b43842a 0x2d1e118827c968b) (w 0x2d260ca819103b9 0x16325a5c2a91481 0x6a449b49899312 0x14a456e41a983c6)))) (q (q (q (w 0x6944b7828095bb 0x8ae1158b4692df 0x1fda2c5c9890b15 0x1d2a4c4c36906e6) (w 0x1d925a3c445088e 0x2d363e181070206 0x15525a7c43f0935 0x147c2a74b5181b2)) (q (w 0x1dc0c8818096a7 0xd425aac1df03ba 0x25cc0974b57863a 0x2d6e02a818e96b3) (w 0x245a5aec055036d 0x1d400749178206 0x4ca5afc07700e6 0x1640a94b6180ee))) (q (q (w 0x1ce422b882296c7 0x1441404b47968e 0xa0a5b2c107025e 0x171c23b4b678436) (w 0x2b6c13f4b69893a 0x16042e64adb825e 0x2b6e5b28ada8b03 0xe5618f83170729)) (q (w 0x4ba5b2c34d0a5d 0x6b45604b6b820e 0x24e649c888496db 0x22125b7c1ad0a15) (w 0x1dc0f14b718052 0x244a6891096e7 0xb4c16a847696eb 0x1ac65a386b096ef))))) (q (q (q (q (w 0x2d962e68b650b9d 0x1272038c17700e1 0xdf416f4b798832 0xa40f04b7b86ee) (w 0x235c23a4b7d8046 0xf3c52f83471186 0xe1c169838896ff 0xe260ca854e870f)) (q (w 0x6da5c0c3670929 0x5845a481e100a2 0xd425c1c1950322 0x257246ac3dd11aa) (w 0x1742529c51f14a6 0xd4a5bfc5cd16fe 0x120418e88890caa 0x2e1e03481de970b))) (q (q (w 0x2e262c482a70b99 0x126a5c5c35910ed 0x147c2e64b8d81b2 0x2e462c485ca971f) (w 0xb7a5c9c31d0855 0x40421c4b9586fe 0x1a1e34384c6972f 0x220a56acad5098d)) (q (w 0x13ba441c5db0a1e 0x139416f4b99861e 0x22ee2f288ba89cb 0x2e6e52f82af0ba9) (w 0x5142f2825b1455 0x129c43f86da9457 0x2e761c988ee90ff 0x13ba5cfc0730709)))) (q (q (q (w 0x5ec01744ef8616 0x20c2017c0770192 0x159a5d0c72507ea 0xe1235bc4c70d6e) (w 0x5425d1c2d505b2 0x203a5d2c1050212 0xc7442c4ba79742 0x1c441fa87e89753)) (q (w 0x1c8c1fa882e9757 0x14602881dc975b 0xb64233852f0ba9 0x2ec6186803a975f) (w 0x2ece16f830d0941 0x22e2028c05103c1 0x7825dac2d313b6 0x247a0c9c1970326))) (q (q (w 0x76c1414bb789d2 0x2ee606282150266 0x9fc14081ab15c5 0x10fc4bf85409777) (w 0x117c4504bbd8d5a 0x2f064cc84a0977f 0x18e6145813f0c71 0x2f0e05e80bf0ea1)) (q (w 0x12ba4b2c4bd12c9 0x74c25844af897a 0x2cee0508b3a8963 0x1352298c4c10a61) (w 0x3045e1402d805a 0x28262c18a0889ab 0x263a455c5df1155 0x3436f498f8bb6))))))))) (q (q (q (q (q (q (q (q (w 0x26362ed898c8dbf 0x291a513c47f144d 0x5a456e4bc3817e 0x1b1624086c495bb) (w 0x2e023c2c4810f09 0x17945324b818bc2 0x246625d891894cb 0x103229ec5e10a79)) (q (w 0x52c30d440d8902 0x234609b88d08c37 0x2e6a230c2dd08c1 0x4145ba4b9b82d2) (w 0x2ede0b08bb696eb 0x29aa34ec4810d39 0x17843694a6b8906 0x25ee240897a8da7))) (q (q (w 0x29f2477c47f11dd 0x120c46a4a7d8bbe 0x293e2078a4e91ab 0x27824fcc5e513f1) (w 0x11fc51f49e18bc2 0x2e0623e8b80947f 0x1b4a573c00915cd 0x12043b6447d88fa)) (q (w 0x1db624188f28da7 0x2942364c4830d91 0x177c4c048f38bbe 0x294623f8b9c9303) (w 0x14ba522c4831489 0x10fc21c4b9d839a 0x2f1e25384c8978b 0x4cc517c003145d)))) (q (q (q (w 0x1ff41b487029793 0x1b8c1b487349797 0x2f3e0e681b6979b 0x2f3a21bc38b086d) (w 0x12825e7c1dd00a2 0xd041954bd1933a 0x2f5608289ea97a7 0x12f416d84c11415)) (q (w 0x12fc260854e97af 0x1ff4174885097b3 0x2f7607989ea97b7 0x280a5efc0c502a5) (w 0x3d40974a03887e 0x1cc0984be180ea 0xf0c1c2849a97c7 0x77a5f2c2d505b2))) (q (q (w 0x29fc26e4be780a6 0x3140648ae889bb 0x2c0e58186f497d3 0x14ce2838b150a65) (w 0x2ba25f5cb751681 0x343474bed801a 0x2fbe42280070016 0x20025f8c0751345)) (q (w 0x13fa5f9c813144e 0x6b459b4bf5863a 0x2fe629485d097ef 0x195a5fdc3930ac1) (w 0x266232bc5290b16 0x6b42834bfd88da 0x2c006815697ff 0x1fe2600c4bd000e))))) (q (q (q (q (w 0x2082601c6ff06d6 0x1852602c749089a 0x52c02481bd837a 0x18be306862e980f) (w 0x9fa604c4d90b5d 0x40421d4c0b8146 0x281e1948a06981b 0x1abe4c686af131d)) (q (w 0x191a607c5f5131d 0x162c2e64c11920e 0x162c50d858c8b17 0x254c4424a1b96ca) (w 0x286c0e9858a9827 0x14cc0e985069437 0x305e1c58bc4982b 0x91a1cec2e90739))) (q (q (w 0xa9c13f4c198416 0x307625088c89837 0x2bc408489f50879 0x1c4c38d899f0196) (w 0x10bc1f4812c933f 0x116416f8301133e 0x163c464871b08b6 0x307438884830e26)) (q (w 0x1c6c2c7845b1332 0x1c4424187131192 0xf4c0658af087d3 0x2c006870887a7) (w 0x163e38d80070e36 0x3400580070d21 0x694567499f9072 0x34003815293eb)))) (q (q (q (w 0x2c003875895e3 0x77260fc7f1001a 0x104c2d74c2182ee 0x28de51b84de9847) (w 0x204a612c4a71031 0x772613c7ed063a 0x1d82614c16f0336 0x30ae33f8765088e)) (q (w 0x2c00680070ec9 0x19fc09e800e985b 0x4f409c86e0985f 0x940db81de9863) (w 0x2c0074c338006 0x30b64138c2c986b 0x2c00680070c61 0x345904835906a))) (q (q (w 0x30de2ed86da9643 0x30e645d858911e1 0xea57bc39315ed 0x2122041c30d0106) (w 0xd541a982e9063a 0x30f62f1885c9877 0x30fe1308263183d 0x2aaa620c3cb083d)) (q (w 0x5dc0f04aab80e6 0x310e227864482ef 0x22ba511c2991445 0x311e5938c4581ea) (w 0x4b2622cc45025d 0x312607b8adb95b6 0x191a625c19b09f9 0x310a626c453089e)))))) (q (q (q (q (q (w 0x1cc55e4c4388a6 0x6600c8174989f 0x4ba0bac0f310f5 0xcf428d4c5180e6) (w 0x314e0d781de8a37 0x56a62ac96909f5 0x1dc4574c5781ea 0x15d4281843c98b3)) (q (w 0x182c28c45038756 0x143c62a8c368a33 0x1dd63ba85d88c17 0x316e0fc81f50eb9) (w 0x317624e846916f5 0x16444074c5f8942 0x318e0f78b1898c3 0x1cda632c5591261))) (q (q (w 0x50409d871302ea 0x1dc03a86f1115e 0x7945be4c6780e6 0x31ae02a88ae98d3) (w 0x2645ac818f0052 0x31b6098812f16b3 0x170251ec0bd1479 0x26742868549169e)) (q (w 0x20145478507182a 0x129c5794b4f8b62 0x1692579c8091222 0x1d457981dd169e) (w 0x5bc073819b0266 0x9c446488c50162 0x236460c8b0104e6 0x187c31486b50bf6)))) (q (q (q (w 0x177c16086330c6a 0x1e9c406820b051a 0x2b0231ac951100e 0x66c0f2850b17ce) (w 0x2366462898111e6 0x1dc03a8b29115d 0x66c0f281de95e7 0x4ba5a7c98111e6)) (q (w 0x2bcc5a78b27119e 0x23664a888d90fd2 0xd5c2f582ed0bcd 0x3b4077819d00d2) (w 0x21d44c08b4f0ca6 0x1fa4462831d0db6 0x1d6c40187d70ffe 0x201c3df828d0bbe))) (q (q (w 0x2bcc6364b4f9012 0x203410588d9169e 0x96c389825704b2 0x18d63d387bf0c6a) (w 0x22bc4738b271291 0x2645ac894f0336 0x4bc058818f01ce 0x1efc3d38c670262)) (q (w 0x18d640689510c6a 0x18d446cc4c51255 0x23142fd463598ca 0x77c5be8c6a91cf) (w 0x13d421549498132 0x239c31944f58b82 0x1c4c623873691cf 0x4bc04c81410276))))) (q (q (q (q (w 0x9ca579cc670262 0x1cc3784b4f9496 0x2d3e5a7824696b3 0x2f9e15682af0eb9) (w 0x14a42e88a6914bd 0x2b2c5c5855494bf 0x311e1b68c109717 0x235a633c0d90aa5)) (q (w 0x945654c6b94d2 0x31b61a489da9597 0x29de5f38a770eb9 0x15fa53cc44714f1) (w 0x18442f5457f876e 0x31be2738b508c23 0x29de0f981f714ed 0x17a45938053115d))) (q (q (w 0x2032638cb071652 0x1e9c1058c7398c2 0x2f44584c758f7e 0x44458c12d025e) (w 0x95c0dd85eb0bce 0x3b4160827104b2 0x18ec2fc80e701de 0x231c2ec887110ea)) (q (w 0x200c3eb8c710ffe 0x20443d387bf0eb6 0x1efa638cc750c6a 0x187c31487a7169e) (w 0x1c4c12d82c10c66 0x2d3e3d38c7518e2 0x2a44638c40f0939 0x2004407880b18eb)))) (q (q (q (w 0x31de40285e50bc6 0x231c09180e710e9 0x231e2f487ff0156 0xafc31989c915e9) (w 0x82c463871304b6 0x7dc4068be70eba 0x31dc0f28a7703e6 0x7ce57986f100e6)) (q (w 0x231e51e8b271889 0x2f8c4a4c949025d 0x7cc57986f100e6 0x18d44088c77169e) (w 0x22ba0f9c7bf0f4e 0x231c458807501e6 0x3d462c48c7964e 0x2c4096813101e6))) (q (q (w 0x187c630880d1832 0x31dc0f282c50c66 0x4c230fc71304b6 0x3cc62c49499292) (w 0xf453bc12d0262 0x2c040c285eb0bce 0x189c05880b3016a 0x20042ec888b1456)) (q (w 0x1d6c40187d71192 0x48a059c20b04b6 0x22bc53b80f3012a 0x187c4a4807700ea) (w 0x7cc14287a7118e 0xf3409340b58f7e 0x127c5bd80850247 0x5144008085893a))))))) (q (q (q (q (q (q (w 0x1bc440288c70e26 0x1bc4039894915e6 0x7cc14280b515e6 0x49e24f88c8816b) (w 0x18cc314897718e5 0x1cdc14581e50586 0x7ce3df87a7016a 0x187e59388b101ce)) (q (w 0x17944008b79101d 0x10445bd461f8c3e 0x20044a4c49d093e 0x2bcc09f86f114ef) (w 0x2d439b88050c3e 0x39c34989b88c3f 0x201c4068977094e 0x1a5c31485930b22))) (q (q (w 0x1d7452988090d6a 0x203c40581f503f2 0x1a5e39b828b0bc6 0x4bc21c80231379) (w 0x1ad607389b9025a 0x18d4408869703e6 0x1e9c12d82bd0c66 0xa2c30f8713026e)) (q (w 0x7943df80b50e6e 0xac40b1818083e7 0xaf60eb8bcf1866 0x39c43a88cf0fd1) (w 0x21d230fcb271162 0x1c4c35a825b124a 0x3194406820b0c3e 0x2d439b828b0f4e)))) (q (q (q (w 0x169c2a7461f8f7e 0x257415e46978b8a 0xaf62c986970b96 0x173c2c385a91719) (w 0x2004407880b057a 0x204440285e50bc6 0x7ce0f980b50c6a 0x4fc3788a770e25)) (q (w 0x7cc30f8af3026e 0x2d605a8737100a 0x2644528b0b0221 0x11745f1837d025e) (w 0x18d440888051186 0x24c20f9c073016a 0x125433e85f912ee 0x232440089b9027e))) (q (q (w 0x29a41ac88c311ae 0x1cdc21f88050aa6 0x187e5c087e8857b 0x9c4378819b1551) (w 0x176443885f903de 0x271233ec92f0416 0x20040a288c9174e 0x1df453246978e26)) (q (w 0x2cc49746b584b6 0x232435a82870512 0x1a5c46387131002 0x1e9c3df846f118e) (w 0x2d421f86351022 0x1bc41b487e88167 0x10fc464863903f6 0x2cc39b8801016a))))) (q (q (q (q (w 0x1fa234bc1e50f7e 0x18e434b880b06ce 0x2d421f88c91002 0x7943df80b30e6e) (w 0x1bc44738aec8c73 0x79431c845d03e6 0x1cdc05a86351022 0x2e2a31cc7bf0166)) (q (w 0x147c2948bcf1866 0x19f44058593057a 0x10fc31a88110f4e 0x18e43df828b016a) (w 0x200409f88c9101e 0x21d215ec0b30e6e 0x25dc497467d8416 0x7bc16186330c52))) (q (q (w 0xa2c4028c6f1016 0x26e437887370276 0x230c22e846703e6 0x2cc31c880f057a) (w 0x20443d387bf100a 0x22e2059c0b50c6a 0x202c0f9c8c3082a 0x17942f18801101e)) (q (w 0x18d440888050166 0x111c43b40b3816a 0x133417c84de816b 0xd3416f42bd8992) (w 0x1332314c553121a 0x267445c44a98952 0x1284236899c8c6b 0x2cc3c54639893e)))) (q (q (q (w 0x158c2bf85668167 0x183c361816d0aff 0x173a34bc5eb0be2 0x147c2a946b58b06) (w 0x1efe1c0849e8efb 0x298a314c3c90c51 0x117424f849d18da 0x233e274875c9163)) (q (w 0xb46168866907f9 0xff60e481d30a11 0x154c2aa852b0365 0x14ae1bc8b948367) (w 0x165c40741b38366 0x8c42e646698166 0x129c2b348e7846a 0x1460288ab89373))) (q (q (w 0x26f621f82850ba9 0x15fa19ac3350a39 0x1a6427f4a778d86 0x1e2a554c4a713ca) (w 0x1d40d348c7918e 0x2ae61e289ce834f 0xddc576c99d0939 0x2d3e1bb899c95eb)) (q (w 0x230a57acaf5093d 0x2bd63c78af506fa 0x18da579caf30f15 0xdf44524b79981e) (w 0x219422288209717 0x3fe0d580fe972b 0x2f3e24a83690ff5 0xf8a36bc6d710b9)))))) (q (q (q (q (q (w 0xca5f3c2c70596 0x794034816f03c2 0x31162748554981f 0x316612c81eb0589) (w 0x1cd2152c62f0549 0x73c44f462f853e 0x7dc0384c6583ae 0x2f3e5e7870080e3)) (q (w 0x31b63a4845710c9 0xd9c37e4c77979e 0x1eda4c4c9890dde 0x2c5784c79927a) (w 0x217428f885695e3 0x2c864208b2098f7 0x14225fcc2a917f1 0x11143794c7d8652))) (q (q (w 0x179c3514c7f8e06 0x320e2f288009903 0x32163f580eb0e69 0x10aa570ca6915c1) (w 0x279443b866d0662 0x288c6264c878886 0x1c0068c349913 0x322e14586e2986b)) (q (w 0x16f2646c2fd1231 0x180c0784c8f844e 0x51c37140018002 0xa8421440f1827e) (w 0xf4406f42a18856 0xba426646038792 0x1fd428787f69923 0x325620d81209927)))) (q (q (q (w 0x2c003800d0cfd 0x4a607a8128992f 0x32661f9836110f1 0x159a64dc13f0e69) (w 0x28b264ec20b0726 0x21f2516c5e5027e 0x1f6640a875f0fb2 0x1dcc41d87e110f9)) (q (w 0x153c0eb891e90fb 0x3b407785ec993f 0x328e1c7863e9943 0x65c652c1c915e1) (w 0x32a60a28720994f 0x3400580070ec1 0x32b6174884a9957 0x30d2655c8171955))) (q (q (w 0x50c3714c358dee 0x2192618cc310e0a 0x20425e7cbcf088a 0x1ff2657c72707ea) (w 0x4e439a4cb19926 0x4e43a24cb38e22 0x324c2e04cb58e42 0x11843cc4c938ffa)) (q (w 0x4042328b9704fe 0x32de1b388788f33 0x1bfa5e7cbcf1041 0x191a65cc7f906d2) (w 0x32ee1b6836f07f2 0x17442c6852d1571 0xdcc4c7452d8b9e 0x27be28789ee9573))))) (q (q (q (q (w 0x2f3264bc73f192d 0x202a5e5cbcb08ae 0x1cda5e6c72107ea 0x268a65ec70507ea) (w 0x1b402b4cbf80da 0x32d423e8cb280af 0x740414cb3938a 0x20e06183d2803b)) (q (w 0x2d5a1e9c483162d 0x178c6314b178902 0x11e623c8a7896af 0x287a485cbd91215) (w 0x12dc26e4a1f88ce 0x195e0b3865689bb 0x185253cc3c117c9 0x52c0de46158296))) (q (q (w 0x2ee60818bb8837b 0x31ba28cc4b90a31 0x12e428d4be585aa 0x11fe23f8c3a8a37) (w 0x1e620d9c1690365 0x5a452f47998556 0x11ee23d8c7694bf 0x2e4a61dc2d71769)) (q (w 0x160c50f4b938902 0x22662ed8898943f 0x6ca314cbd90c51 0xabc52f41b383fa) (w 0xa8624082a083fb 0xd4a1cec4830739 0x3245ef448186d2 0xf0c16c8a9894bf)))) (q (q (q (w 0x20aa1e1c911075a 0x24a42794a998a1e 0x284420f44f38cda 0x249c1c28bdf8942) (w 0x31be075874a98c7 0x31de3e0844d0e61 0x48e23481230939 0x32d624e84111521)) (q (w 0x289c660c2e91031 0xdac1e94cc387c2 0x2f9e5f387d6998b 0x331e3a080eb1031) (w 0x392664c21502a9 0x2082072c4a11762 0x6945784bb1888e 0x2e965d2812e9997))) (q (q (w 0xf4a666c1530a65 0x1d45b54ccf86ce 0x3145dc825296d7 0x51c5af4bb9842a) (w 0x334e0a2870e99a3 0x54a66ac5a30cd1 0x335e140827f042a 0x336608180f70cfd)) (q (w 0xa0a66dcb450e11 0x336a66ec15502a6 0x9545dc4cdb828a 0x18cc66b82850582) (w 0x304266bc68f0bf6 0x21d41b783b3043e 0x11e416089c5190e 0x111c51680eb016a)))))))) (q (q (q (q (q (q (q (w 0x19cc2fd86330516 0x184c3ce421f9112 0x11e664782c08767 0xf8a44bc075112d) (w 0xfbc211893b0026 0xba41e988691702 0x1fec1b38cb71932 0x22c421877b1042)) (q (w 0x19dc40783b30d1e 0x222433186550bf6 0x2aba608c85d109e 0x32dc1e98ba700d2) (w 0x195460887fb06ce 0x213c242880f1112 0x168c1d9868f10ba 0x1d22557c1070767))) (q (q (w 0x1dec410821f01ea 0x4243e888430fca 0x2abe42e83b3155e 0xecc55781030d1d) (w 0x87c07987489823 0x1f4442187e50ef6 0x2abc347885d1042 0x1a3c0828c110766)) (q (w 0x1a3a1d9c3b3155e 0x1a3a557c103020e 0x1d243808bdd18ae 0xece1d9813f028e) (w 0x159a608c2e90ff1 0x26e2643c14d029e 0x304442649b98726 0xcaa608ca2707c2)))) (q (q (q (w 0x17246354c8f8686 0x2ad264ccbd918d7 0x8c4158422f845e 0x51c0a286e0956b) (w 0x336c060815b19bf 0x336266dc9eb025a 0x19fa670c107027e 0xe5c6514ce3827e)) (q (w 0xf7c17782e71947 0x2714331833707c2 0x1dec430888910f2 0xf442788430fca) (w 0x3045d380b1101e 0x167444b848511ca 0xf666d868f0f3a 0xb9e0048cdb19ad))) (q (q (w 0x222432a83d319a9 0xda4427806905ce 0x31409980730e02 0xf601e879d0ff6) (w 0x32409880771355 0x78c0ca8cca85cf 0x168c17342ef83c2 0xb4c2918a1285cf)) (q (w 0x21cc64586ea912f 0x43c58448738582 0x75c29648e58012 0xe7c11c852f02ce) (w 0x14b6464845d139e 0x203c297c4830ff5 0x2f544d189ac9613 0x1d44d54c8b85ce))))) (q (q (q (q (w 0xb9c5ea89ad1916 0x175c43942e78b46 0xb9c2d188c490e7 0x7fe0d681fe85cf) (w 0x322e25f84c10a99 0x259a298c5310aa5 0xd2453143a98752 0x12744b3c4071332)) (q (w 0x335e24e88c89997 0x14b251aca35139d 0x364464823913fe 0x26641f2891a8473) (w 0x101442282de8a5b 0x42c56d491b880e 0x2b6e09d86e093ff 0x246a523c0cb148d))) (q (q (w 0x232448dc40108b6 0x49e60e8127014e 0x4b23b4c9210ed1 0xe8c4e74c1d9676) (w 0x268424f4cdb85b2 0x339e59389aa99cb 0x1ff2672c94319c9 0x5043714ce98906)) (q (w 0x2b6c3824ceb826e 0x1bf40a0872095b7 0x33360ae8ccc99db 0x1aba677cae30259) (w 0x55c66646af83de 0x254c2b7843c999b 0x33a44084cf18652 0x1cdc241873499d3)))) (q (q (q (w 0x2240e8806699e7 0x49c5844067810e 0x203424187f88113 0x140e28189d4824f) (w 0x3a67ac29f1319 0x120c3d24cf78282 0x1c4a67cc2e70f4e 0x1ef267dc7110906)) (q (w 0x2cc24180b711a2 0x7fa468ccf905ce 0x141c2a681970392 0x33d440841ff8aa6) (w 0x33f639b88091016 0x232425084071189 0x101c6724cff8112 0x232404484a1082a))) (q (q (w 0x66400e408999fe 0x30c45388b301c2 0x66604488c90932 0x232424c8c1d07d5) (w 0x16540534c1d8112 0x2de45774ce5918a 0x2bbe044835903de 0x2de646484090939)) (q (w 0x29c67fc4070939 0x215a680c8c51192 0x34463c886515de 0x41c33d40d185ce) (w 0x16445204d038206 0xdec4d089929a0b 0x339442e80891192 0xf9451a4d07908a)))))) (q (q (q (q (q (w 0x228446443e5893a 0xf9c0964d0999ca 0xfa4068870087cf 0x2dec1808c1d0186) (w 0x22446484591342 0x22446483e519ca 0x3462cd8d0719ca 0x1da21f2c6130f35)) (q (w 0xb6c1c28cbf148e 0x341c29a80d105ae 0x8e2068cce50112 0x28d41d3839f12ce) (w 0x2324068845d0c4a 0x3462ca8ce50112 0x26aa11cc29f0d5d 0x8e44da43a78c26))) (q (q (w 0x33a406c8b7b136e 0xd6467989b31286 0x1174044843f01a2 0x232411cc45f08b2) (w 0x20f416f46af99ca 0x107c05f89148ed3 0x120c66b89af0782 0x41408480b3135a)) (q (w 0x232451a8d090216 0x3394210808905ce 0x1abe06889430d5e 0x36448ac9a119b5) (w 0x339404488c906f6 0x336a4d5c0d11286 0x2bbc4da8b7b08b2 0x22446489ab136e)))) (q (q (q (w 0x96c4a189b319ca 0x34224d5c0d119f2 0x234439a80f908be 0x33ec67489ab024e) (w 0x120c67288c91286 0x26ae17380d10166 0x130c25f82650b5d 0x1de24d9c16b02ca)) (q (w 0xb9c097812d16ea 0x26ac672810b01a2 0x293c1a48a0081a3 0x228424e8433133a) (w 0x1abc3128089146a 0x339446480d108ba 0x106411c849c81a3 0x339446480d10d5e))) (q (q (w 0x8e62cd88c481a3 0xb9c2cd852f0165 0x116406c885c8a5f 0x2d8a357c0891192) (w 0x307428385050196 0xc0406884af1242 0xc0604488c91342 0x49e67988d1024d)) (q (w 0x7bc2fa8ad90601 0x33ac43987010c6e 0xd642eb8b7b0d5e 0xb9c63c83e90112) (w 0x2114464845908be 0x29c22f852f024e 0x2312180c8c907d2 0x1644093452f8b2a))))) (q (q (q (q (w 0xc04297845f0b2a 0x3404093c8c907d2 0xfa62cd8b088603 0x218a2ebc93f0fa1) (w 0x1ee43a587d3124a 0x1424675819b0bae 0x26644408b7b0692 0x127407380f90802)) (q (w 0x34404488c91142 0xfa458481270602 0xfa642282e718f2 0x33ec38d852d19ad) (w 0xc0406888c907d2 0x14b62c883e9824e 0x2bb22ebccff1191 0x3442eb8637951e))) (q (q (w 0x16544a145d79192 0xfa429685d70d5f 0x56a093c1270602 0x22542814301820e) (w 0x8c2cd8b0b019e 0x27fc096812f014a 0x296068810b05ce 0x250c1d1888119ad)) (q (w 0x2942cd84390876 0x49c04482390216 0x33e4a9812e814b 0x2a0c14181b102a5) (w 0x1e211cc0d105ce 0x250c1418b7b035a 0x8e400480c70136 0x27fc096812f0046)))) (q (q (q (w 0x42c04488c908b2 0xf9c24e402381a2 0x26e08584391192 0x8c04d89431141) (w 0x232405280a70216 0x2962c8809b824e 0x14bc08580231141 0x49c04d86af014a)) (q (w 0xf440cc40239192 0x232404480d91326 0x171c19588cc8137 0x4b402784af16f2) (w 0x232420480d10262 0x23144d4809b0186 0x2de4011409b8046 0x474013815e814b))) (q (q (w 0x13c217819907d6 0x30c5948131025a 0x2c6a013c8c90812 0x9c05240a7897a) (w 0x4241d340278046 0x8a052c09b004e 0x49e04d802719ce 0x120c09380a50eb1)) (q (w 0x2ca417380270166 0x4ba052c09b0046 0x26b4068810919e2 0x237c09680bf0472) (w 0x9c052810b13fe 0x1a0a011c0230136 0x332c0444027859a 0x36204dc0231192))))))) (q (q (q (q (q (q (w 0x1894044895d0b06 0x232401180d108ba 0x26fc4ca8574814b 0x160c1d189790a02) (w 0x4142c8841f141a 0x26bc24e88a10216 0x117431282e70b36 0x232401180d119ca)) (q (w 0x1174312809a824f 0x339409388c90046 0x12744ce8b088137 0x1174312809b151e) (w 0x232401180d119ca 0x15ac4ef409b824e 0xe144698881112e 0x25244d7849d1746))) (q (q (w 0x189404480a5024e 0x8c0688ce508ba 0x18dc45840899192 0x1894044809b16f2) (w 0x8c4648ce508ba 0x33ac56d402381a2 0x1c3c09b87308113 0x1ff45c988228137)) (q (w 0x31bc41140a590b2 0x49e2ed885c81a3 0x6663f681470ddd 0x23ca11cc1470df5) (w 0x8c39542e78046 0x1c5409b87388657 0xe9e0a2871e8747 0x20aa1f3c8b91519)))) (q (q (q (w 0x50437a42398472 0x1dc21f4ccdf0e2e 0x10be1a183fd068e 0x1a42241c37d0941) (w 0x188c5c944af98ae 0x8c2fd4501931a 0x14b601188768a07 0x2072297ca991059)) (q (w 0x275a2b5c7eb06ce 0xe9c4154583863a 0x175e0368086874f 0x1bca2fdc51f14d1) (w 0x101446146238276 0x11f409f8744880b 0x11f601189c51936 0xca31bcc790589))) (q (q (w 0x177c43240338046 0x18be31787fc8d07 0x1b7a357c5df1045 0x2932395c213034a) (w 0x1cac13f477181fe 0x7e40bb472b8502 0x3ec0a9827c82ef 0x3ee07f8771112a)) (q (w 0x2c7a07fc52f1065 0xa1459b452f8bbe 0x18fa3b8c2c103ca 0x1dc4162431b8636) (w 0x21ce64d87ec8ee3 0x21de3a2813f1059 0x13b2440c023138d 0x13b646e851f16fe))))) (q (q (q (q (w 0xf7244bc4e90a99 0x8c24b43dd8046 0x124e0118492892f 0x10a2215c0230855) (w 0x8c21344298046 0x12560118494884f 0xf82248c0230921 0x8c1f143e18046)) (q (w 0xf7e01183de87c7 0xd4a216c0230859 0x8c1aa43538046 0xd46011835086ab) (w 0x27121abc02306ad 0x8c44548a18046 0x176601185d89117 0x279236cc0230db1))) (q (q (w 0x8c44448b18046 0x1b6e01186da9113 0x9da462c02314e1 0x8c36542778046) (w 0x23260118a3a8d97 0x10a468c02314dd 0x8c43c40438046 0x234e011898090f3)) (q (w 0x21fa441c0231105 0x8c367487f8046 0x23ce01189f88d9f 0x21d2492c0231455) (w 0x8c61b48758046 0x182e011860a927f 0x226227ac02309e9 0x8c43848998046)))) (q (q (q (w 0x2d601180b490e3 0x303a4a1c0231551 0x8c3ba49538046 0x25e60118a2c8eeb) (w 0x27ba33ec0230cf9 0x8c66149818046 0x12060118480931b 0x279a4cac023179d)) (q (w 0x8c65949a98046 0x26b60118be69357 0x3042279c02309e5 0x8c1d949b58046) (w 0x26de0118cb68767 0xf210fc023043d 0x21043c740238046 0x26fe2ef8862807b))) (q (q (w 0x31c406c403d807a 0x27161bd8841151a 0x207c0cd831d09f9 0xe2c01989cf03ba) (w 0x194434c865f07c6 0x13f642a87f90c9e 0xf4c03482ef0065 0x98c39180b709fa)) (q (w 0x8c459082b10322 0x12c42a285290b5e 0x173c3da82e90a1a 0x21042cb89310b96) (w 0x21344ae83590ff2 0x77c01942ef8b26 0x161c17744b180d2 0x103c1ba837b1186)))))) (q (q (q (q (q (w 0xf44e2884101b2 0x198c1f0403d937e 0x13f62ef881085df 0x2f6c42886bd07b9) (w 0x17de2fb83de8d7b 0x211a4dfc5df10a1 0x7d401948478bbe 0xba43438356938b)) (q (w 0x271e2ef87fc8d0f 0x21624efc5910079 0x2dc2fb49e58bbe 0x279e2a584a08bef) (w 0x27be0ef80250301 0x282a4fcc06907a5 0x16ba4ffc3750a8a 0x2b2c0ef434f869e))) (q (q (w 0x11fc4044a0183ba 0x2f8c0194a2b863a 0xfe41fd8646945b 0x28d6063813087f3) (w 0x150251dc6290941 0x19dc3568495067a 0x110c24a433d86da 0xa7c3a3444386b6)) (q (w 0x288c23c4a4d90c6 0x2b4223ccc4d0be2 0x63426e4a4f8a52 0x4b4079867494df) (w 0x4a60948bc314e3 0x2a66037806d0ce9 0x1d1c0a381290dfd 0x2aa60a28723027e)))) (q (q (q (w 0x2f405f8c570ce9 0x1d1c37f8aa91597 0x51409f81470e46 0x2fc05e86749553) (w 0x2b665f1879a95a3 0x1e6a56dc629093d 0x37a577c675164e 0xef2584c49d023a)) (q (w 0x140c36643bd820e 0x1bfa58fc5c11637 0x1d1c20b813b0906 0x20bc420846f1186) (w 0xc544664b639552 0xba432a885506a2 0x24c442688891132 0x1fe443089650b26))) (q (q (w 0x218c2ef88a506b2 0x30ec42d81ef16c6 0x210409d8747151a 0x2de637f8aa9105e) (w 0xcea094cacb0251 0x215428186cd15f2 0x41c40f85010f9e 0x32fc02b80e700aa)) (q (w 0xa7c2ef843f02b6 0x218c5bc81290e8e 0x2b4456c405796c6 0x15e3fc8b7900ae) (w 0xd342a981fb0f35 0x216c1c084a113b6 0x20bc4208b7900ae 0x21044a440579552))))) (q (q (q (q (w 0x4a602b8aa9105e 0x36a0adc63b0bb1 0x1bfc09d87470696 0x127442089db0252) (w 0x127c554882f00ae 0x15e02b8aa9105e 0x15c07a80f315dd 0x4a437f813b0e8e)) (q (w 0x2645be867480af 0x50437f8be318a2 0x1e6c0f280570e46 0x11bc156808481b7) (w 0xa3444d86aa810b 0x66c590808510c6 0x96c0f181a903ee 0x19d43da802916fa))) (q (q (w 0x2645f487cf01ce 0x1cc5f18c4f18a2 0x1d1c42080db0066 0x1c8c0a086ff026e) (w 0x216554882f00ae 0xc44042805d0bad 0x1d1c62f8a8d0932 0x1c8c0a086ff026e)) (q (w 0x2104554882f00ae 0x17407a812081b7 0x127c5bd83cd010a 0x1bfc3a38c5f01b6) (w 0x15c3918141026e 0x15e4208aa9105e 0xbc202ec1ad12e1 0x288a042c3eb0b3e)))) (q (q (q (w 0x36e16282c1030a 0x2442094c10b0875 0x10b2086c10d013a 0x2ac20d4c56714aa) (w 0x25bc00542ad835a 0x2202178c1ab12e2 0x7e4019433b8726 0x175e1ac83508a03)) (q (w 0x18e252ac3930859 0x211c341899d06ea 0x2162554c8bb0a5e 0x136435e84a70a0a) (w 0x15341c9885112a2 0x26441a686af142e 0x10541f689df0ab2 0x26741ba840709fa))) (q (q (w 0x22ec29788470d06 0x1a0c4ce8375093e 0xd3645d852f108e 0x1044c8cc810a39) (w 0x29ac27c84ff037e 0x1a1432a86630d32 0x131c34383970d16 0x129c2a684d90d7a)) (q (w 0xfb429a89df10b2 0x271c3f3877f065e 0x285c5ed8851062a 0x26741ba834d068a) (w 0x101c27e852f108e 0x7fa1cbc8bb0d06 0x25ec06887d30f7e 0x25441cb8a8f0d5e)))))))))) (q (q (q (q (q (w 0xd144ab8a1710a2 0x2aa44e3834d062a 0x10541f689df0ab2 0x26741ba840709fa) (w 0x22ec29788470d06 0xb418941ff8bbe 0x22ea010c1810042 0xf8a016c1ff0942)) (q (w 0x19b432f84291496 0xf4c1c9864f0ca2 0x26844df86af05d2 0x277c423843f0b26) (w 0xd644e384fd0d06 0x127429788bb06f6 0x1a401681ff1176 0xd364d0849c8627))) (q (q (w 0xe5e423837b03fe 0x6045178b7d0265 0x77c0f081ad0322 0x15242d785970066) (w 0xf3c4a88a0b13fe 0x15642c98a8d1342 0xdd40ff868313be 0x14bc01680d906f6)) (q (w 0x127418988bb108e 0x2fb2189c8bb03fe 0xb2003c00b000e 0x2e45d852f072e) (w 0x193c336874d084d 0x1abc1c9831d162e 0x1a0c29789df0016 0x271c27e81ff1176)))) (q (q (q (w 0xc4c4f2802d06b2 0xba42c989be8017 0x271c27e86830016 0x30b2005c6830b2a) (w 0x7fe4e2802d8bca 0x20b2189c28b0e75 0xb21cbc5e50bc6 0x13f60b5816502d2)) (q (w 0x2e242e682a90059 0x15d4430452f8016 0x24a327c38b0726 0x13a429746518b4e) (w 0x1a1e2f288288d07 0x2072357c5e310b5 0x1af62f1880b0726 0x1d36131826115e1))) (q (q (w 0x7723f3c5e51055 0x2d54019484793de 0x17943d548bb8b2e 0x25ac527802c92af) (w 0x1f324dfc00b0ba2 0x2e0c01949c78416 0x98613085ae93cb 0xe5a4f7c5e5105d)) (q (w 0x1da220acc3d082a 0x166443047698bc6 0x285e2f187cc93ff 0x2072517c5e30e89) (w 0x178c3904aa98bc6 0x2b662f1880a9597 0x2e4a577c1fb0065 0x17943f64af98ce6))))) (q (q (q (q (w 0x143452b866096ab 0x129c1748a450f0a 0x190c1b286f494af 0x10b41da848b0596) (w 0x8742bf826f1726 0x7ec0fa8641005a 0x67428e80330d4a 0x1a644948b1717ea)) (q (w 0x1a2c34286550ce6 0x14d400585b1098e 0x129c5aa831d072e 0xe64216448b8972) (w 0x1a8c35385e71942 0x52c0cf819d0a3a 0x1a14339869917ea 0x6a228ec31d0d16))) (q (q (w 0x26420d4c399041e 0x2e4a107c19f033a 0x19cc320c275137a 0x2fd4350869f0bf2) (w 0xc742d881a9041e 0x243c1df85608d0b 0x2fd41c8869b0d3a 0x3b42f3820f11b6)) (q (w 0x1474436868501de 0x122c16382e505da 0x14d400585b10972 0x83e2538b55072e) (w 0x109411083bf0d71 0x88627c869b121e 0x1902212c5e51049 0x6a2077c0ef033e)))) (q (q (q (w 0x88421341a981da 0x1b0c3238391085a 0xb9407781a90bde 0x21b426484c70036) (w 0x17e4363867310d6 0x13e4350869b0d3e 0x13642d684e9041e 0xcbc29385530a9a)) (q (w 0x129c52b8c830ab6 0xe5c1f6800b0b62 0xc7421288f109fa 0x16444f740ef96aa) (w 0x23c445e80ef0353 0x235c52d879281df 0xcbe2808396841f 0x122e0588beb0261))) (q (q (w 0x61c346819d0c11 0x133450284fb0292 0x19843448969098e 0xb410e848b07c2) (w 0x10941cb8535065e 0xba43f389ef094e 0x320c0198b550d0e 0xfb417988f10816)) (w 0x2434589850d0a52 0x1f9c0778591041e 0x13f41cb88f10016 0xef8d0e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,8412526041763293757582),(5,2064513),(6,1026919682631073939),(7,657604719695413264),(12,1324114368224616471),(14,114910240563337),(16,574473699432974587808892387495),(17,74961887142624318423302241),(19,32040297801453765893636102),(22,1008905284121591937),(23,891813343278465159),(24,3122240455364105195389349438561857214248787978),(25,174),(30,9187568552323432063090),(33,454634856505781752285016908601761049657410),(37,8892393620597372199057),(40,8633913992795529773222),(43,16241279009),(45,1032474637155697984122497769489),(46,1058448728514699406),(50,66498447057536491931697290),(51,62871669594184056575180936),(56,96218610016391),(65,118207634554904),(66,7969961829224554872966),(68,85772108693537),(70,1139544862049927341),(73,1139544862318362829),(77,837755302798901281),(82,104581381609640741120475162),(83,15772459210),(86,8117522241875204046988),(89,117660227911766),(90,4722803382066648186909),(103,129207784128651),(104,9298140883638609731611),(107,92918531571846),(108,1085492869623087313),(109,8296297848208914210847673874137120),(114,557138306461838821665126088838),(119,70730646958655340616359995),(120,85771571437601),(125,8965964399368870273158),(126,1094495670428213395),(127,9298240005718076661856),(134,8634062617628936134794),(140,212523165492200682788326650029407069528578917757329434),(141,819741454247182390),(142,121508115734677),(145,1013427026764472460),(147,136355549028477),(148,120960977551547),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,2629760),(174,95117554827398),(175,99515601338502),(182,194620672491619),(186,10537345171),(187,1085463728806281351),(191,819750800968704134),(192,1035927981128999046),(199,8486322025257252348046),(201,128104850071694),(204,123154966626337),(208,1342104577746755594),(209,262473513392650549699564290058),(211,96768768712843),(212,136904231100530),(217,1121528812594897041),(218,1053937981860438154),(219,1053944578930204810),(222,30225396254380090508771338),(225,1058448728716075162),(234,96218677100583),(248,277328793864097631546246447120),(249,9335174030110702182621),(254,1139543208688459933),(255,8892339548812461015169),(263,5132066196709851471584584313471176),(268,837769598330101906),(269,1089971177462849682),(271,21269940092461194271025220169612132381),(272,61811617107548294877971291647435685915),(274,94018647244934),(276,517250467903342506548398626695164291776578),(277,102816753819818),(278,1135011021960085660),(279,139102986346675),(284,1053965467771551777),(304,9187577554574280925337),(315,576493191252230170),(328,11585118260682304167978),(336,57491443542417847953778846112267059206),(337,139103322202328),(338,2515266397298923014271456770277404),(342,71032878246906568029356166),(350,108816532138533191453835302),(360,247614909629780805311978291224),(369,2028466291749552967052931537059858),(371,68723436552224),(373,16617195862012337906097615703833329682),(375,1932092624492609558),(376,68915671611061580860604555),(384,12550545547),(393,1008892084880908347),(397,145657470238016244339653328211612732047366),(401,12175256455500821782538),(402,1630361895557636173),(403,1139539913509396685),(405,2842752),(410,13429788193594314154028),(413,4722884447410435317786),(414,124524082295749764014538784),(415,12282175630),(422,1026944424797208776),(423,616567892931504986278508372152),(424,1504246261309063238),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(451,131956429430928),(452,1085497268139139241),(458,2028466291749516073564784185065478),(459,16107962497),(461,12470404365078758055954),(462,3813882065134531181969828853543102339344777250),(465,981870490875019297),(467,1053965468308422689),(468,990912328974688403),(473,74962256289190918019350625),(478,129205167079563),(481,73148646149317537614151818),(489,12322888959833724805134),(494,1540279456911474758),(495,1540279456911474710),(496,1540279456911376406),(497,1540278906820018198),(498,133051242864754),(499,8892357587952935305373),(500,123155504037921),(508,123314123386405014953541657),(510,129206173704365),(514,9335079445721964552407),(518,38689869442725882091987023),(521,1121521666105114777),(522,131955959603329),(525,125359158403281),(530,15033442405),(531,1558296054712647754),(532,1558296054712647706),(533,1558296054712582170),(534,1558295504352788506),(535,1085496717645291693),(539,990912328102002771),(545,106390194929469433955590176),(560,1139531116543705242),(572,284378990019264941660099769285159261259874253878345760),(573,7140032177224344669734709418975264),(574,8855139787297709064280),(575,827014676888993628745944915982),(576,12322861933837510909966),(577,123709555286161),(581,1053962721476075543),(584,12987084341976316444752),(585,12987084341976316444704),(586,12987084341976316379168),(587,12987084341976047943712),(596,108211921663782136048042022),(597,16242262243),(598,15705358563),(599,8633783371911648034922),(600,11812552719),(616,1049465718582927530),(618,84122774093878),(622,31738066224962816010682402),(623,1621357445551554600),(626,9187528014429429596364),(629,1080992019110232232),(630,76473708761182573486997692),(631,1117024664621293736),(633,8458081755156015649691427482067026),(634,63145347830456800377835441619514777626),(638,15369764993),(640,16174686377),(641,3383424),(652,277331515939561726010775109666),(653,307042076882487431396084695084),(661,1085492868750647441),(662,576514084792041504),(663,75264635345091306299129985),(664,76171219020328988810018988),(665,9298240006267967209642),(670,111225787599529900205940815),(680,1085497266528452713),(683,130306826453197),(685,1121521666105204940),(693,1080983763846643793),(702,1675403390463148084),(703,112443752373284640605503538),(704,1139547611231781052),(705,109412398870107956041179215),(706,1139544312226742453),(709,9335169527061367193780),(710,1117027414004367540),(711,810742502202212376),(733,9335137998015148269772),(739,15101264077),(747,1504317179809054790),(748,3539072),(755,14351864145614343323654),(756,14698127502),(757,14315123789751604543522),(758,14942159955973048975366),(760,15089887040847405711394),(761,3449143),(762,3481969),(763,26599578134316626766872601),(764,3547451),(765,1139543212648112304),(766,3318025),(768,3547417),(769,995412625906122888),(771,3514653),(773,563012083009732650),(774,14794739135668052885538),(775,3187043),(776,10884029392041627942946),(777,11745312907),(778,30225285546889652440727562),(779,3219829),(781,19949416044135956002979846),(782,626472924366164552817562976456),(783,106393367841511005443768352),(784,1670866251771428886),(785,981863889644036125),(786,16980418780),(787,3547447),(788,1085489020795486384),(789,3416379),(790,14429569159),(791,138548934721597),(792,1035908187906162790),(794,9187564041576979726537),(795,96723215973969597569564704),(796,1121521666642018461),(797,3547457),(798,1085497268139303115),(799,2028448957264014187361744988487686),(801,14647165200672710262850),(802,14942313105852063088706),(803,15052993570294320398402),(804,1261583),(806,3285353),(807,74962403845126357521195091),(808,9335174030111037685965),(809,3481935),(810,3514703),(811,9335169527061702738093),(813,316941969755201819257287737366),(815,3449175),(817,3514711),(820,14362820694),(821,123157785616442),(822,3416411),(825,3514715),(826,1089951383434608754),(828,3514721),(829,1080944184179867760),(830,4722884429816101527578),(831,702641815480746012),(833,616567892931509490427622809729),(835,126458870636646),(836,3481959),(839,136349240868998),(840,1053922586415644778),(841,7505387898412236316570225952514146),(843,503638508409663170661393010583121042931746),(844,3416427),(853,1441220604195176496),(855,133057014145138),(856,1135030266030686301),(857,134702725243050),(858,1139544311153205436),(859,34760454700612563551961138),(861,563003285842886688),(862,8855419057755753701459),(866,100949254004974105169363023),(867,3449191),(868,264950301641537240492568870991),(869,7708172398800220013494626989596701),(871,576524531696156754),(872,981868841540862042),(873,4722848418613416312911),(874,136351858475181),(875,1117007068609249389),(876,3440768),(877,3473536),(878,626472924476876542457144828104),(879,1026919683100868776),(882,11806492700365767835677),(883,76473450479742294387597524),(900,684627416971264024),(917,73450656103665879947215002),(934,9187505471138766872729),(935,8929215044004330766538),(936,819735405792378934),(938,837749804301860922),(940,80273610948686),(942,963869287847886934),(944,981864992377716826),(946,1008886590141939808),(948,1080980472493310081),(950,284757342233196325944452268046),(952,96720965439677303217389600),(954,576493741612023834),(956,7896026202252887867535),(958,1139543212648169648),(960,1135006073687965820),(962,103367400792108542938767439),(964,72846340947973834312122568),(966,1139540462862180509),(967,1139547610225058000),(968,14429692051),(970,76473745632148873740386504),(971,846779544618852499),(972,9335142492817742848157),(975,1121523865061097589),(991,132506252443793),(1004,539769061058762446553242501160),(1011,128657893892202),(1050,1035926881885814886),(1059,8486322025807343861928),(1075,13429788191944845393964),(1076,100949475365906288218857546),(1079,11806492736649853075488),(1080,70372771102752),(1081,123155771932705),(1082,576493741612089370),(1083,1080987066341130273),(1084,576514084523606048),(1085,10336018579),(1086,594245071879327059109264850984),(1087,4722884455657577693222),(1088,576511335945879578),(1089,563012083009781840),(1090,1058448728514674830),(1091,8855419025868775497821),(1092,3506304),(1093,576491542320398358),(1094,136349911326779),(1095,1080949679992578107),(1096,10134642830),(1097,1204366),(1098,1094477525801844870),(1099,1121528814205796521),(1100,563012083009585200),(1101,1445688469694529562),(1102,1139543212648366288),(1103,1121528814205984944),(1104,576514084792107040),(1105,1139543212648317130),(1106,123709018415257),(1107,14429659278),(1108,14429667481),(1109,1441220604195110944),(1110,84672663699510),(1111,963850593868234838),(1112,3408000),(1113,1013428123927216264),(1114,819735406127923254),(1115,9187577554574884929689),(1116,132506252411081),(1117,1121522763469029546),(1118,123159933100122),(1119,1134987379708313724),(1120,837755852756664378),(1121,1139536065151606984),(1122,8296332496021207130562548075782162),(1123,117658281517142),(1124,12322888955985366491143),(1125,7822338331537795268742),(1126,9298240006267967611082),(1127,75264524651110567131840598),(1128,1504253408134668358),(1129,68723436568618),(1130,26599578134329822517215302),(1131,1139536064883155144),(1132,1892438),(1133,14315123807345938333762),(1134,16980418748),(1135,12550611091),(1136,120409073827982),(1137,102814740168794),(1138,8929210537655118815371),(1139,139104060121269),(1140,14698070163),(1141,1116977929001156698),(1142,626472622208501129055070486728),(1143,27808651550416138681237526),(1144,16644833409),(1145,53332488683545),(1146,1139544861982859477),(1147,8486484121853924925523),(1148,8929260079443331440723),(1149,138548934582331),(1150,1139547609687875765),(1151,1035930179346415677),(1152,1089973374874959933),(1153,599231896087867832412541731028),(1154,1135035759427665981),(1155,15089945614031377539106),(1156,8634085096041432768608),(1157,9150670557827942449320),(1158,132505715417264),(1159,3449203),(1160,1053962723422060682),(1161,1400971),(1162,73450877644759643230740680),(1163,14429937811),(1164,35365286459720864111280180),(1165,1013431426891849943),(1166,8929287095548503801968),(1167,9298244509318241452204),(1168,14698602643),(1169,188431),(1170,53330005327897),(1171,1117016417008984216),(1172,3416435),(1173,835670),(1174,136905438937174),(1175,16711041110),(1176,933974),(1177,7651115062),(1178,1008926723457204320),(1179,8633913992245169733770),(1180,1058448728514478215),(1181,2028466290842674116885172300431366),(1182,136349642858551),(1183,28455182449),(1184,120960977617083),(1185,4722884455657577725994),(1186,8892393616199057277072),(1187,704590),(1188,1026944424863801489),(1189,1261591),(1190,14161232019),(1191,129207784136843),(1192,16242229475),(1193,3288653839),(1194,1139543212648317098),(1195,123157517180982),(1196,139104597278781),(1197,289712427268365146958739079202),(1198,1139544862318485724),(1199,15033172022),(1200,16710811702),(1201,13651108582383788974135),(1202,2040035),(1203,626470808303217832652583919825),(1204,3481963),(1205,139104060407989),(1206,1139531663749259406),(1207,842269349196808334),(1208,96218677321870),(1209,8633913992245169840270),(1210,80273879416966),(1211,11585073225236054728730),(1212,53330273763357),(1213,284757342233196325944452268058),(1214,7181459542),(1215,139102986403949),(1216,4722929496602325114972),(1217,1085497268072218825),(1218,132505110683753),(1219,132506722107441),(1220,131951059804241),(1221,1612416766616289350),(1222,846820508149126327687409426454),(1223,13577366650333239574576),(1225,1085492869623152855),(1226,871585959134110359619122241568),(1227,1103507267595632840),(1228,1026944424662982860),(1229,851282596235452572),(1230,1121521666642092236),(1231,1053941280395296874),(1232,1026944424931451080),(1233,14698004619),(1234,129204361674891),(1235,1914089222441615402),(1236,4722929486155286315037),(1237,72541305245646266477281368),(1238,188030850195478),(1239,15101296841),(1240,139104060383445),(1241,1121522215793639576),(1242,103372086837060417840930838),(1243,4722875442959758254112),(1244,111829881547431942942285874),(1245,1441249196128043040),(1247,72846488503911475454476417),(1248,66196437098682903925309578),(1249,123708816728209),(1250,16174686381),(1251,8855274888140710928435),(1252,1163291),(1253,563003285842837578),(1254,221199),(1255,1053963273782313164),(1256,1441220603993653277),(1257,120409141239986),(1258,1094477525197996179),(1259,13356005721448725102666),(1260,1121528813870252208),(1261,1026944424662892697),(1262,900821639964467334),(1263,1121528813466951794),(1264,13577312604388663763017),(1265,13577312604388730871887),(1266,128655344214185),(1267,1085495618402189489),(1268,13208332681419164295238),(1269,12282183827),(1270,9298244509318241714380),(1271,133055940403314),(1272,792729753094414482),(1273,12013748371),(1274,846779546028318867),(1275,1139536065151566024),(1276,12323069112615382417487),(1277,13355924648406880313355),(1278,10336018567),(1279,16644890738),(1280,8597218666330316988586),(1281,15100256337),(1282,891425031278863905493223014470),(1283,1058466323049701515),(1284,1139544312226996437),(1285,1062978719844090060),(1286,1139544312227045589),(1287,9335169527061703000269),(1288,15101239504),(1289,9335151509363786260680),(1290,9335151511563212128465),(1291,131953878638650),(1292,1228939),(1293,626472622208523650349258932401),(1294,9335151511563212128460),(1295,76473524289237686672859340),(1296,103366643826845),(1297,15089999657227509891106),(1298,16617114724944771795730637837180223498),(1299,12618090910408166268950),(1300,1053937981860438159),(1301,6774904233079173723743311811403790),(1302,1228945),(1303,131951865372700),(1304,1228815),(1305,145657470096019569166547312004427082432546),(1306,14429610126),(1307,277330306792417224490123542568),(1308,1508769654561849426),(1309,1085491220087177392),(1310,86321931640974),(1311,12618090910408166268998),(1312,8929070911221921120426),(1313,9335137998015014060236),(1314,284758853980834210783664201807),(1315,14429593735),(1316,12282085511),(1317,221207),(1318,1135040157474242621),(1319,1139543210836074669),(1320,34760011924705551143452694),(1321,1139543212648267957),(1322,12765664862997775466522),(1324,1062978719844114637),(1326,132506990739537),(1327,100616790794378),(1328,10066550799),(1329,9335169527061367455961),(1330,1441205211099496473),(1331,139103322202320),(1332,132506990485680),(1333,103375480398456633684475911),(1334,9335137999114123043026),(1335,31738066224965565326655522),(1336,8928931279289554354290),(1337,1085497268139172013),(1338,1139547610761887961),(1339,123324084749816303177859122),(1340,1080987619922960528),(1341,1085496717980950733),(1342,14020966716625668972576),(1343,13318999609771288756258),(1344,9335156015712461103312),(1345,1089975025887764626),(1346,8929066404872709161106),(1347,1139543212648243401),(1348,1950157048700657686),(1349,1855553418979311648),(1350,1026944424931295389),(1351,8929282601297611768013),(1352,1085492869623152852),(1353,11806492700365566509081),(1354,851283146058317978),(1355,9298244509318174605513),(1356,1089951383904444530),(1357,73148646153823890047664332),(1358,65289816507438526236926088),(1359,102816485294234),(1360,1139540463198052540),(1361,1441253594174554144),(1362,819733753773039670),(1363,96768768655505),(1364,131956026122330),(1365,132502896590993),(1366,1058449279075868826),(1367,136351992471686),(1368,8486322025257252274310),(1369,71032878224384719387189382),(1370,851282596570955932),(1371,120960977551507),(1372,111225787599529899735777297),(1373,1085463728604979342),(1374,12550643854),(1375,614092012594657280801826586802),(1376,1058470171877130378),(1377,1094478076094660755),(1378,819708464468508697),(1379,990895282651816076),(1380,139102986313901),(1381,131951596937240),(1382,1040428282691272873),(1383,103366643761299),(1384,1089955232597753970),(1385,9335079442422691332250),(1386,35063091988392191936053318),(1387,1103514961828012178),(1388,131955757686870),(1389,1085491219818741936),(1390,9335169526511208620205),(1391,896344759033901351275193958474),(1392,72846488503905427805044880),(1393,98416425255046),(1394,114852675792886373519163437),(1395,8929066404873044705419),(1396,788210208669253766),(1397,981902926401323098),(1398,1121521666642116812),(1399,16174686353),(1400,1026919682631098536),(1401,117653515804689),(1402,1139547610225057937),(1403,111829918476942290041921591),(1404,15827788350986566361114),(1405,129204025663563),(1406,1612416766616289318),(1407,1878064824006098994),(1408,11437499272096421175334),(1409,1008885488952279121),(1410,120410684416142),(1411,139102919409821),(1412,68010047157495888950247560),(1413,963870386017198219),(1414,1089992620221554834),(1415,8634058074443668545626),(1416,13651113095330943262770),(1417,1121528814205796553),(1418,129207784546474),(1419,12322906976431257542726),(1420,111225898279992691517685777),(1421,3121280),(1422,12550643862),(1423,576529479028670524),(1424,1089970077414260850),(1425,6641602578040591900730),(1426,120409074057386),(1427,11745304711),(1428,14698094739),(1429,102816149790859),(1430,792729753094340751),(1431,71333560152741101678542877),(1432,842269349062525062),(1433,6936818041062713081990),(1434,103366643761291),(1435,846779546095444138),(1436,846779546095444141),(1437,133055739748507),(1438,103915594293383),(1439,102814606057614),(1440,99517547561103),(1441,846779546565034131),(1442,12282183833),(1443,1135026963334570077),(1444,101716571013289),(1445,76473487157030168680571050),(1446,1008891537675518010),(1447,9187505493132019638417),(1448,8892375604000980631728),(1449,1139543212648366256),(1450,15033442382),(1451,1657386792259280913),(1452,963866537121988624),(1453,69519950030899164897984651),(1454,1053944578930204827),(1455,96217066496016),(1456,96217603424391),(1458,9335151511563211866284),(1459,73146911988722732079726738),(1460,9298172442927037055132),(1461,12550791307),(1462,8670987648018593210506),(1463,1058470170803527855),(1464,8670811983991209574535),(1465,96218677297287),(1466,15705268371),(1467,1135028616763613340),(1469,1026944424327389329),(1470,96768768532615),(1471,9335115476167445512380),(1472,12987016787981905813536),(1474,4722848418062922276878),(1475,96768768688143),(1476,1139547610761617589),(1477,123708548259985),(1478,8892357587952868196564),(1479,1139544862318485692),(1480,1139547610761887925),(1481,12765628834750780792858),(1482,1135043460169736285),(1483,990912328639144093),(1484,1117024664621359272),(1485,9335151509361906786461),(1486,1080994218401956011),(1487,8855378519866314449039),(1488,1117015863091470423),(1490,120407731585158),(1491,1117015867252736089),(1492,9298212923638247186507),(1493,963853889651286094),(1494,8929233021562488823895),(1495,626471413208890032881357258924),(1496,1117012560865632285),(1497,8412728726289198448777),(1498,1085492869622997145),(1499,9298280541963685331113),(1500,842274297670394003),(1501,6936818041062713122950),(1502,1020139063865796266407922106416),(1503,1026944424796725402),(1504,1026944424528707788),(1505,10268844167),(1506,120410617364573),(1507,13208386729564038815782),(1508,8043618171440029876359),(1509,9297861653862831333457),(1510,8855401009271242760281),(1512,1121521666642018508),(1513,119860794843274),(1514,14698340499),(1515,15772459226),(1516,16175112368),(1517,1135033558256771143),(1518,12282208403),(1519,9150598488137800417432),(1520,11745337483),(1521,11745280145),(1522,9187564041576979701936),(1524,824254949210833034),(1527,136351522848936),(1528,14698274955),(1529,846818694760842776950768074774),(1530,13355924648408021327914),(1531,1058449279075877039),(1532,1139543211641364653),(1533,13651113095330339184727),(1534,8412728729038313152669),(1535,1062978719843836079),(1536,124806650757288),(1537,1089950282312196177),(1538,1117012564825317469),(1539,30225912776728252397215784),(1540,1121530462130864233),(1541,950362888018804883),(1542,990912328102273181),(1545,8670987630975357599883),(1546,9298240006267967250602),(1547,120406858768467),(1548,11437499272096421175318),(1549,1139513522210095258),(1551,98967590600782),(1552,792729753094529159),(1553,75264635327079107953885337),(1554,8486484121854260568154),(1555,1008926170479853643),(1556,96768767647783),(1557,67707889381477186628796509),(1559,47153494062834282639663137),(1560,702645114417979425),(1561,70729023428980979902242951),(1562,810742502202146832),(1564,134705208270977),(1565,132506252288153),(1566,16644964481),(1567,1121498023584800846),(1568,9150688561780017922200),(1569,122408351372412926619615298),(1570,1121528812326486185),(1571,18777373921608059924081185396179214370),(1572,12617998493),(1573,1630397080600928330),(1574,123315045737123898500644930),(1575,102816082534545),(1576,11745312913),(1577,1058442681200525451),(1578,1914089222441812010),(1579,10537279627),(1580,11806492698165737947153),(1581,8892294512816187367510),(1582,8412728726288996737169),(1583,1026944424595398801),(1584,16309207126),(1585,74962256266689966742110352),(1586,1121528813870096557),(1587,8892393618399490113712),(1588,96217401974833),(1589,76473450448211049077776560),(1590,1135043456008986717),(1593,14362230870),(1594,1121528813669064924),(1595,8043618171438351753274),(1596,136351656902713),(1597,1139547061072298090),(1598,1062978719373934731),(1599,9298140877039728304144),(1601,123159664664662),(1602,981870485908709403),(1603,203417369329699),(1604,2535548817784198423396314847182882),(1605,16175112400),(1606,289712427452832603640900894772),(1607,121510666264714),(1608,13208332681419566997542),(1609,940910601039015798629649203260),(1610,68916778546300497022845068),(1611,810742502202245148),(1612,9335137990317962666160),(1614,111829881506892948957519927),(1615,9298244509318241558704),(1616,122407096840672632358789126),(1617,19109680895795185690677187267669344262),(1618,1026919682966642856),(1619,1049464069583937707),(1620,1080947480969617441),(1621,981883686357368922),(1622,8855473044873370263623),(1623,9298122867041077305433),(1624,1135039063197065294),(1626,1085492869623152793),(1628,1089950282312065105),(1629,1010193227901060130431339872281),(1630,7895909108658951888924),(1631,14698029195),(1632,8486484108109022879815),(1634,100949475365900790123339790),(1635,8486484144393913065499),(1636,842273747645841542),(1638,9298240006262598221958),(1639,100949475365906288218857486),(1640,788210208736026657),(1641,837753100084658209),(1642,12483747926),(1644,842258351731556380),(1646,842257802512646278),(1648,842258351462817825),(1649,5756041752418271895585),(1654,1080947483117223969),(1655,98416626581638),(1658,14020088508102268911645),(1659,5387097863744825597977),(1662,940910601039015845912944279638),(1665,1080966725309087856),(1666,9187325328253854843050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c07785ab1139 0x14ba077c39711e2 0x147c44e88970b5a 0x61e1cb88f10016) (w 0x23c42a685ad0d05 0x29140d4432f872e 0x2d5447883ed117a 0x80c2bf440b9906)) (q (w 0x1a340cd861704fa 0x25a44948a0509f6 0xf84330865d0d12 0x16c410e80330916) (w 0x10941cb853507da 0xbcc5aa8c8305d2 0x16444f784a70016 0x2392245c7e711e2))) (q (q (w 0x29040fc81b500b2 0x2a6c2e4848b005a 0x14a428685970b22 0x2c1cb85270ab6) (w 0x243416a84fd11e2 0x149c2ad840b041e 0x61c3f3832f0a1a 0x2c34380ef0cd6)) (q (w 0x164c27e839711e2 0x164c34340ef91e2 0x2d541f6850d148a 0x22f43f384031906) (w 0x106c1bc85bb139e 0x14ac1e0859113de 0x23c427e839701de 0x3bc29589b10016)))) (q (q (q (w 0x61e1cb800b09fa 0xb2107c59311e1 0x2c0fa81f91722 0x24a197c39711e2) (w 0xd24197854f0b5a 0xc2401981870706 0xe5c27e80ef0836 0x215a077c00b11e2)) (q (w 0x1fea0c3c0ef133a 0x21821bcc0ef133a 0x2674427403d807a 0x26c4548438381de) (w 0x100e07784990016 0x1edc392820b0bed 0x2f64201440b98f2 0x2c4b58bee8807))) (q (q (w 0x2672245c0ef0932 0x7d40fc848b0c4a 0xdd424c800b0806 0x13044ce440381de) (w 0x122e07783750806 0x2fbc153840b0fa1 0x235417084d702f2 0x24ac2d0800b0726)) (q (w 0x2c2ac84ab0b9e 0x3bc24c835907da 0x24032440b898a 0x27e10c809f0562) (w 0x1514294840b13fd 0x208418e83cb13b6 0x126454883c1139e 0x147c0c383790916))))) (q (q (q (q (w 0xdd420184c10016 0x2cb40ef421981de 0x167404f821704f2 0xe042ba85cf045e) (w 0xf341e585490a52 0x130424c8a910782 0x86425680ef06ea 0x27e00584030a3e)) (q (w 0x27c01e8a45101d 0x273c41082190706 0x122c54889990782 0x143428f8379030e) (w 0xfb400584030982 0xcc07783750932 0x1c9405b87b6813f 0x3bc04f8a10842f))) (q (q (w 0x8be235849e8433 0x109a13cc45d1535 0x14343368a63087e 0x1e1452283930cba) (w 0x203c13c8821063a 0xfb400589990706 0xde642b87fb01de 0x5ac0b2816917dd)) (q (w 0x100e2358a0e8707 0x199431382490f6d 0x5bc63c8217144e 0x9e426b88210b42) (w 0x12ac1878303101e 0xde416f899913b6 0x2c1c184030b76 0x3bc01e821907da)))) (q (q (q (w 0xf4645878e807b 0xf604f80ef0016 0x866077809f093d 0x193a13cc5990079) (w 0xf8447786651512 0x16743db8c79042e 0xba4540880f1042 0xc7413c84ad109e)) (q (w 0xc3c4108187101e 0x11ac2028417150e 0x86421f88c308ba 0x15644ef87fb0706) (w 0xfb4005809f007a 0x16843d9403d81de 0x164461e409f9096 0x19241a94187807a))) (q (q (w 0x1da4235849f06b2 0xf420a8c3d081e 0x866073800b01de 0x10b213cc5e31095) (w 0x1974329866d0432 0xe4c1f683df0cc2 0x2b6418e81870d5e 0xf40778c3d080e)) (q (w 0x1db4530897a8433 0xc0c2f1809e8607 0x1abc10c80b1016e 0x101c56c83ed030e) (w 0x3bc61e84191596 0x127a04fc31d007a 0xd1453a418796f6 0x103c20a876908d6)))))) (q (q (q (q (q (w 0xf40058c3d01de 0x8642c8874e8433 0x103c3b4846b080e 0x2aa40778415187a) (w 0x27e005803d013e 0x29d210cc5e30fed 0x11ac2f188530a46 0x105461e840f0ed2)) (q (w 0x86404f800b01de 0x11bc24e403d807a 0x1b142538a38813f 0x12741cb40ef8726) (w 0x120c4fb4303807a 0xde64428032861f 0x5bc50b806910a6 0x92460c83d3162e))) (q (q (w 0x199433086270ca6 0x1ecc12d80b707c6 0x9e417485e30b2e 0x165456c83930b26) (w 0x101661e85910d5e 0x19b41aa89cd0851 0x102e330865d0ca6 0x38c119811d0259)) (q (w 0x2c405b872101be 0x1abc35e840b07c6 0x10fc61e830d0b22 0xc0c22e8aa91186) (w 0xf41cb883d15b2 0x2b2a08ec5e30016 0x230c08e88a5080a 0x20f4181845d1552)))) (q (q (q (w 0x4762f1800b072e 0x9e2057c0af01bd 0x474202c2e90b26 0x178c56c8c3d0f66) (w 0x24ea08ecc3d0b2e 0x9241f8820d02e6 0x18043138031048e 0x29441f1831f0cca)) (q (w 0x1abc12d80b70d7a 0x164c2c887b304f2 0x1f843b98c3d0b2e 0x2aa4179843f1076) (w 0x2b642378a2f08ba 0xf418786fd06be 0x4741ac88a51596 0x20f400583031186))) (q (q (w 0x30f420283970bc6 0xc661e859515b2 0x27da08ec2ab1891 0xc0e1c182799172) (w 0xe5e01e800b11e2 0x2a045c644058062 0x102e2c385a701b2 0x2c641880504f1)) (q (w 0x10142ca8031007a 0x277c0d444058726 0xc420283970353 0x2d4c267890a872f) (w 0x72c0b08ac912aa 0x147c5298aa10562 0x2e3424d8341139e 0x27c22e84351282))))) (q (q (q (q (w 0x2c47883831042 0xf413c4405807a 0x205a20ac0310016 0x2c20a862508ba) (w 0x6cc5704415872e 0x161c1588a4f039e 0x2c2e5896b0ba2 0x10e44a080f914da)) (q (w 0x16ba241c00b086a 0xf40058c3911ce 0x7fc28080308917 0x12662458a6903ff) (w 0x13f424188d709ce 0x101420a800b117a 0x126e018838b072e 0x12b6004805916cd))) (q (q (w 0x4cc267c18f0065 0x10c4196805900a6 0x14762cb800b08c6 0x2d042a4802103c5) (w 0x6dc01688bb0066 0x414085810913ca 0x16bc2cb851d087a 0x14a428f85c30b26)) (q (w 0x120c46b84e70936 0x101420a84fd117a 0xf4005838b072e 0x2d0449b43978062) (w 0xcc2a4802d0042 0x16bc45d859713ca 0x14a42e181b70b26 0x2c478803d09ce)))) (q (q (q (w 0x120c46b84e70932 0x2c478803109fa 0x860858109020a 0x8428f89650a09) (w 0x2c4788031087a 0x17ec24581fe8043 0x120c46b84e70a3e 0x2c478803109fa)) (q (w 0x10160fc800683ff 0x840ff85930a39 0x8647880310906 0x164416a85950759) (w 0x149c196800911e2 0x27920ffc00b0a3e 0x8c42cb802d095a 0xb7c2c384610b5e))) (q (q (w 0x13f4219832d03fe 0x164428f85270a52 0x7fe00588f1007a 0x4a42e78ab50b5d) (w 0xf416f88d70b0e 0x2c58384fd11e2 0xeb459d894c8253 0x164428f85951536)) (q (w 0x149c09482d511e2 0x4a60ff800b0a52 0x19ac174820b0d6d 0x23f425389571906) (w 0x1a1c2cb839f13de 0xb7c46b86dd005a 0x136427384e909c2 0x149c28f87e70252))))))) (q (q (q (q (q (q (w 0x23c41cb80310a52 0x86010800b09fa 0x139c3ca88d70ca1 0x4a600584fd11e2) (w 0x2c2318a730ba1 0xcb64e28a6883ff 0x23c427e81ff0f2a 0x140453441ff8016)) (q (w 0x7fc01684fd11ae 0x7fe478800b0916 0x7fc2a7832f0065 0x8601880210252) (w 0x1b1432682fb1409 0x320c35f8a4505d2 0x10b421385950442 0x1a7c36386550ce6))) (q (q (w 0x16c425384f90d36 0xc7421280310a6a 0x2c478859113de 0xd0c44b89be8253) (w 0x2c2828a430682 0x154456a41ff91e2 0x15dc01682e9039e 0x17442e5896b1906)) (q (w 0x129c1cb800b0b2a 0x15644a881ff0fce 0x23c40d4820f0d0e 0x3ba016c0310042) (w 0x16542e58c830aee 0x2c016835901df 0x7fc3f38687117a 0x6a42ac820f12a2)))) (q (q (q (w 0xb6018802111e2 0x1a1c45e80ef0015 0x83c4a881ff0fce 0x8447881a90ab2) (w 0xb42748a5d0062 0x257a016c03111e2 0x13342b3848d0486 0x1a2432f890f147e)) (q (w 0x19bc17486c911de 0x16542138c830ce2 0xc74253802d087e 0x22f41cb81ff0fce) (w 0x156410789510d0e 0xc401088f10352 0x147c09487e6805b 0x83c343802d0a1a))) (q (q (w 0xc40058021117a 0xfc2f34021872e 0x842608278805b 0x3be005803d0062) (w 0x2e32094c58711e9 0x4a609485cb0986 0xf401884c30815 0x267a0d4c00b0042)) (q (w 0x1d7465588350d92 0x290c5398359032a 0x239c2e6854d0a9e 0x11ac0d485af0b2a) (w 0x2544094843f08ba 0x15641cb803d0016 0x3bc018802113be 0x12fc13c40ef8b26))))) (q (q (q (q (w 0xf4018802101de 0x2c01083030016 0x1e32010c031007a 0x161c0d940318a52) (w 0x862077c5291736 0x843f88b5504f2 0x2a2a005c00b007a 0x27142a940218a06)) (q (w 0x4a61c98428807b 0x1cea0cac39307c5 0x6a600587c30dca 0x16ba0ffc15b0581) (w 0x2dfa107c4e90712 0xd0450542198a3e 0x7d459c42218a0a 0x10bc0e585d08607))) (q (q (w 0x172a197c52912aa 0xa2c551438994da 0x139c39a88730b5e 0xe2446b845d08ca) (w 0xe2c4a383930fd6 0x82c2b185670aee 0x18cc36c890f0fe2 0x2c2cb87a50a06)) (q (w 0x9541eb888a872f 0x1fb443985af1142 0x10fc46b845d09ce 0xe4c3f587990712) (w 0x1e943f8838b0abe 0x251c3fc800b0b2e 0x821c4c5770b2a 0x14b412a8359130e)))) (q (q (q (w 0x139c3f688730b5e 0x2c21f88d708ba 0x42c349439f8fe2 0x1b644878799073e) (w 0x1ef400588b10d32 0x10562ca87f9072e 0x30fc16081370e21 0x1cd427485af04aa)) (q (w 0xa1415482ab183e 0x307a212c5cf11fa 0x306c2e482a9041e 0x10fc19d80e704fe) (w 0x80c20a87eb084a 0x243c2bb83890ace 0x2c28186330db2 0x251c3fc83970f7a))) (q (q (w 0x170c52e852c841f 0x18f44e74389887e 0x21cc1c48a6d086a 0x105420585a70fda) (w 0xe2c1c987eb0f32 0x251c2ca820f0d9e 0x1ef4278800b0fe2 0x14b2107c7f9072e)) (q (w 0x2c4c3f6887306b2 0x83a1c4c45d08ca 0x1fcc2c887f9094e 0x11941cf420f8b26) (w 0x141402c895d191e 0x83c3fa89550a3e 0x323c1c482de872f 0x1fc4005843f0686)))))) (q (q (q (q (q (w 0x7940cc88708687 0x225c5a986e70a56 0xa140e58c1f09d2 0x16242c383430ba2) (w 0x25542828059072e 0x1fd428f800b0fe2 0x1dc202cc965041e 0x140c3564199835a)) (q (w 0x7bc2a0420f8a86 0xe262ed87fc8687 0x16f21cbc66307c5 0x28ac1a9439f9636) (w 0x105657f88b08817 0x21c2212c13b16b1 0x1096212842f8016 0x1cda219c593101d))) (q (q (w 0xc044574461989e 0x4dc38988df1786 0x313c3c543018cd2 0xc0618087370cd2) (w 0x32d2241c9a70db5 0x1bc2245cc3b151a 0x3252180c30115e6 0x2a409040818102)) (q (w 0xb5418480ae8153 0xc264b486da815f 0xe7e28785db073d 0x12360eb81d317ed) (w 0x200224cccbb0929 0xc0421f845d1702 0x12b6051821a8937 0x13864a48b8b1185)))) (q (q (q (w 0x200427ec367092d 0x147618083ed0832 0x14ca297c00b0a05 0x10cc423454592ca) (w 0x59c0b08a41039e 0x1e2c29a81ad0a8a 0x2bf22a2c80f0166 0x15262d7892b12fa)) (q (w 0xbf462186391001 0x14fc39b815906b2 0xad414f829d0a82 0x15242bb89810b7a) (w 0x202428786d90d8e 0x1f5c3ad88030a8a 0x203c12a800b100a 0x1ab43d3825704b2))) (q (q (w 0x1564408852f0d9a 0x14743f4429d98e6 0x1c4c407800b053a 0x14bc33b87a704b6) (w 0x21fc2c98806853b 0x71448386a910ce 0xbfc17b89e30a86 0x1fa41b3849705a2)) (q (w 0x1d6c401845108aa 0x1ab412b83010fae 0x14bc33b829d0b62 0x203c3d3825b18e6) (w 0xc04400861f0016 0x147639b852f0cee 0xa8401a811700fd 0x10fc2fe88c909b6))))) (q (q (q (q (w 0xa142e881591256 0x1504438850d038e 0x194c1b58b5703de 0xd6458866d0db6) (w 0x1ffc2a0849b12fd 0x1d6c401803506d6 0xa143f481ef0602 0x138437881ef0586)) (q (w 0x201418087370a3a 0x17fc319825704b2 0x14bc33b829d0d5a 0x1e9c12d871318e6) (w 0x96c38988c70016 0x2c45f140358f4e 0x1b642f9824900ff 0x18cc16281ef0de2))) (q (q (w 0x1e2c00580350602 0xd600585030f4e 0x33f408bc43f1291 0x33f214ec80509c2) (w 0xa8639b881108ae 0x203440384a70afd 0xa842d885910b26 0x1b0c463829d1002)) (q (w 0x7bc48387130de2 0x203c12d8257047e 0x200c14282c10586 0x14d43d383010eb6) (w 0x1b3431984f1006a 0x126e00586d9121e 0x2d9440385771621 0x147627881610b26)))) (q (q (q (w 0x1afc5b281b90c19 0x16c42b1857f0aee 0x8429c84948a8b 0x14742e8823f087e) (w 0x69427d875d0a1a 0x1e9c1808a410336 0x25a401a878b0a6a 0x2cc36c890f0db6)) (q (w 0x2d9228ec80d0016 0x14722a4c1670b12 0x14d4278854912fa 0x1264479451d8b22) (w 0xdbc1fd84968933 0x19dc28e880e87f7 0x7bc55c451d8936 0x12641fd84788aa3))) (q (q (w 0x249406d81ed03d2 0x143c463871304b6 0x200c28e88110542 0x1e9c18087d70eb6) (w 0x13c400580350a6a 0x36e36686770c66 0x1c4c12d89d108c1 0x1e2c05987a70602)) (q (w 0x33f440281168543 0x13c41508535118e 0x36c40086cd0c66 0x18e439b41179022) (w 0x263c407829f06b2 0x45c37881ef0586 0x2c40283011022 0x36c40086ad0c66)))))))) (q (q (q (q (q (q (q (w 0x24bc4be8544822f 0xb144078257047e 0x1d6c40181ef18b2 0xd429a87a70602) (w 0x1b64487863309e2 0x45e08b849b0016 0x96c38988c70539 0x1e2a14ec5350f4e)) (q (w 0x79401a816f154e 0x45c378829d0042 0x2c18080db1002 0x2c28186cd09e2) (w 0xaac212873681b7 0x23f42c88a41050a 0x6b40ee81e5110a 0x202401a816f0166))) (q (q (w 0x305208bc78b01b6 0x6b40ee853512ca 0x202401a816f0166 0x2db214ec78b01b6) (w 0x304c2e48aad0862 0x25940d685070a16 0x2cc3c5829d022e 0x36c404803502de)) (q (w 0x40c0e14035901e 0x45e0d6895481b7 0x230c23384e316a1 0x2e24467854e853b) (w 0x66c0d284fb0a1a 0xfee61187128543 0x153c12d85270b8a 0x211c50087711692)))) (q (q (q (w 0x1e9c18082a1166e 0x140c31980b3100a 0x202c00586db12d2 0x151c1fd42a1806a) (w 0x2e2412a825b0a4e 0x79462d82c50b12 0x129c28186330542 0x1e9c18080b3100e)) (q (w 0x202c0058809100a 0x45c4078593006a 0xd440580b3101a 0x104c4928712822f) (w 0x151c1a785af1002 0x2c54283822b0d66 0x8ae62d81e5100a 0x1a54150c23f0579))) (q (q (w 0x243c12c8a230ac6 0x1b6401088710d12 0x200c40484a70db6 0xaf640383010eb6) (w 0x79415e81ad0455 0x222215ec80f1016 0x1fa41a9834f8caa 0x1a42858359062a)) (q (w 0x28040ef8bb70aaa 0xfee01a880b108e 0x5642f683210fd1 0x6c0b88517041a) (w 0x87426484fb0ac6 0x1a244b4890f098e 0x1b6c36c84d90eba 0x247c5db84a71286))))) (q (q (q (q (w 0x66c0d681a51012 0x200c00582bd07f6 0x20343d387d70eb6 0x204401a880b0166) (w 0x203c46c8807022e 0x191c17287e8843b 0x5c428b85150be2 0x25a426384c909f6)) (q (w 0x129c36d84d90d12 0x6b40d28809123e 0x200c05983fb0336 0x202c3d387d70eb6) (w 0x15e42bd8807006a 0xaf6408880f0016 0x21c44b485b509f5 0x6b440484a70db6))) (q (q (w 0xfee40383010336 0x16d427c8c0709f5 0x84438896904b2 0x8ac40484a70db6) (w 0x2c15e81e507f6 0x201c10e857b101e 0x200c08b881111b2 0x2cc13487a70602)) (q (w 0xd640680351016 0x1e2c01a843312a1 0x2ce18e8482806b 0x14b201acc610069) (w 0xc742164117888a 0x1e943d8821d8726 0xaf63da822b8f52 0x191a1fdc19b0a11)))) (q (q (q (w 0x1b12209c3ef07e6 0xd743234425869e 0x164c3db435d86c6 0x2282219c7af06c7) (w 0x115c29644458016 0xcac15e44578bba 0x167c4a7800b006a 0x78c0c784d30b32)) (q (w 0x4c4073810900aa 0x1564498751025e 0x1e84145889b0585 0x2be20c7c0e70e5e) (w 0x2cc2868889165e 0x42c13d87b10f52 0x2c09b818f110a 0x1c3409780e70f4a))) (q (q (w 0x66c5be81e5017e 0x1cbc02a802903c6 0x63e0f7887080ab 0x10ba02ac0550261) (w 0xcae09d82bd8516 0x1cc374872f03ca 0x1d43a881030f42 0x1cba230c05500ee)) (q (w 0x1e8403986e90656 0x1dc03a87510206 0x9e43dc447980aa 0x103436587b307da) (w 0x16444b087b5198a 0x100c4cc44838f5a 0x7bc3d9440384f2 0x100e3d685a50806)))))) (q (q (q (q (q (w 0x1ecc1ac8adb04f1 0x15644998cc507a6 0x222432a87ad0806 0xfea201c7a50f5e) (w 0x1dd428687b1062a 0xa542e08b930856 0x120c20187b9089a 0x195433986cd0bf2)) (q (w 0x1ebc44485030bb2 0xd8c3d480e70f4a 0x1e84230800b08f2 0x1a43978103020a) (w 0x1ba403b80750ea2 0x22221b1c05500e6 0x2222177c2e905de 0x118633184038016))) (q (q (w 0xd543d98653127d 0x26841ac837b0f72 0x127425087a908ba 0xf841f183ed0726) (w 0x1ed43d782e908c2 0xd43db85910b26 0x1eb409680b1018e 0x1d43a880690f4a)) (q (w 0x1561b1805500ee 0x2b8a1b1c3ab1221 0x1eda23cc12d00ee 0xb9a241c7ad133a) (w 0xf9c3d9849983de 0x11b43d681410906 0x3144374846f0f72 0x184c09684d50e1a)))) (q (q (q (w 0xd2c090448380aa 0x1eda090c065093e 0x13263da849b8b22 0x1d4404a84830241) (w 0x184c628812d00ee 0x2563d08055025e 0xe4c1f182e90865 0x10ce00586d88243)) (q (w 0x1ed4241c4610241 0x2c406580350936 0x3e403b87a90262 0x1543d280950236) (w 0x1ed432f8120812b 0x1ea401a849b0db2 0x2c3a880b1018e 0x184c0968bbf00ee))) (q (q (w 0x15404a80f7157a 0x1e9202ac7a50f5a 0x26dc3d940958906 0x4e45be8ac503f6) (w 0x135439787510e1a 0x32fc09885e90132 0x2c3d2807318a2 0x21e2090c0550f56)) (q (w 0x1ba41b484838016 0x1543d587a50242 0x2c9c45a85e88937 0x4f4386872f1652) (w 0x135602a87ab0286 0x2c9c45a89a30ea1 0x126c562870d1652 0x1eac09086e909aa))))) (q (q (q (q (w 0x111c19d449b80aa 0x1dc073811b0e5e 0x2540588131025a 0x1eac005849b0f52) (w 0x2d43d4409580aa 0x22d4374813d020a 0x4c45f1872f154a 0x22b40618b270236)) (q (w 0xd402a87ab0016 0x1ea409086e8827b 0x111424b844706d2 0x2b1400587a50272) (w 0x1543d5813d0e1a 0x4b406388b480ab 0x19dc02a4121825e 0x48408d872f0a06))) (q (q (w 0x15604a80350016 0x15408dc0770c59 0x1562648095006a 0x217204ac28d163d) (w 0x11343a141218b2e 0xc2427f413990b2 0xc260e18032827b 0x7740b7894b0495)) (q (w 0x584294890a8937 0x9de10582768993 0x2b3226ac5db1111 0x13e43ef44e383f2) (w 0x15f227fc2c9059a 0xa3404a85bd077e 0x2182284c5030d9a 0x2643cb450b8b26)))) (q (q (q (w 0x14764b285068a2b 0x216a293c3ed0b5d 0x14c5e9454583f2 0x104420b88ec80a7) (w 0x157e1558a208ab7 0x18a20d8c1b11669 0x7d436f45618836 0x1fcc4dc87e883eb)) (q (w 0x15d63f587f90fea 0x1b822bcc9091051 0x305c1ef45b587ea 0x170e36c865f1142) (w 0x171654689c315d9 0x206a0cac2e90329 0x1d0a2edc81f1622 0x2f3441645ef9622))) (q (q (w 0x17f616c861c8bef 0x176e2b283930bb5 0x17fe4c48b031059 0x18061fa80b707c1) (w 0x2d2a1c4c3890fed 0x324099460982ce 0x259c481461780ee 0xf2e24e8a670796)) (q (w 0x6d230ec5150265 0x33620dac06d00e6 0xb6450f461f820e 0x18b616b8be48c53) (w 0x21ba231c463141d 0x11bc24f463d8bbe 0x13f62f084fc8c83 0x43219ec5e10679))))))) (q (q (q (q (q (q (w 0x241b1410d8012 0x12362468bfe86c7 0x1582326c5971a09 0x23745bf456197b2) (w 0x68e0a581a28c9f 0x156a057c30d015d 0xe24649455b8832 0x19462ee89a88713)) (q (w 0xbc2042c0c30109 0xb2c65142f1820e 0x11f6005847c8cbb 0xb0a10fc13f043d) (w 0x177c04a42c38016 0x177e2f089b6812b 0x87a178c07505e1 0x2fc5b0421f8bca))) (q (q (w 0x198607c812c8bc3 0xf7a332cb270065 0xa9c600466b8162 0xa4c572466f8552) (w 0xf042dd89ce8527 0x299c3128a9106ea 0x112c22486448b77 0xd5466087fe8897)) (q (w 0x331440c440b8816 0x19c63ff86f3103a 0x32f2341c3ed07c1 0x1a1643c8caf08ae) (w 0x102a343c34f1989 0x2f2c450468b869e 0x176c47c468d90f2 0x1f0a2edc4151252)))) (q (q (q (w 0x329c2a6469399a6 0x2c5429082210aa6 0x3ee15580fa8443 0x208a046c08d0b95) (w 0x66c50045219752 0x8861108a428d37 0x1fec41885df10b9 0x154c0cb854c8d3b)) (q (w 0x1cc414f87d2832f 0x7e40fa469f91f6 0xf7617483dc83eb 0x10ee21d8b0d0879) (w 0x1fda21ecc8f0a09 0x106c3c446a1995a 0x4ec37a43c98792 0xca351c0f10e76))) (q (q (w 0xd9c3e646a598a2 0x7e60fc8c448d4f 0x10e19982c90085 0xd8462646af86a2) (w 0x68a24bc493092e 0x9cc13880450376 0x46617d81188d67 0x171631c837d0b89)) (q (w 0x265a35bc0b11115 0x1ae6237809f135e 0x270c5e0899918b9 0x1b165ff80328d7b) (w 0x13ae185854b09d5 0x11ac233816909c9 0x13ac25044e5893a 0xaf2272c16109ca))))) (q (q (q (q (w 0x11bc3a3805703ca 0x73c0e98581093a 0x1f3c0b3864c89d7 0x74c2c081c909d6) (w 0x2c45844eb839e 0x2bda364c66d0a97 0x1cbc05b820b0c42 0x1cbc12d87050e72)) (q (w 0x2dec37046218e0a 0xcac43881370942 0x16bc2bb86210516 0x1174233846f04ca) (w 0x2ecc54e42658016 0x9540ad82be8c43 0x5a40b381e50c42 0x1274235846708de))) (q (q (w 0x1394132800b0516 0x59c0b08169093a 0x82c20a415b83ca 0x56c39c872f0726) (w 0x15dc24e845d08de 0x2c0e781d30b9a 0x18220adc4eb0b2e 0x73c0e985810392)) (q (w 0x139600586ce84cb 0x14743e487cb094e 0x15dc1c982650b26 0x7240e985970b9a) (w 0x18243e04265839e 0x13ac0ad859704ca 0x73c0e985810392 0xd20adc49d08ba)))) (q (q (q (w 0x820adc15b0b2e 0x16540ad41c98016 0x996145874282b7 0x37a275c31d06a5) (w 0x230a119c0e30466 0x1cd228ec46f0e7e 0x96c38a46218516 0xd0e1b583428d9f)) (q (w 0x207442989b91095 0x162a36ec80b10b6 0x162e15481670b2e 0x165c12781dd0f39) (w 0x162c0e981cd04fa 0x12820e9c59d0552 0x20c2127cb9909de 0x4fc392870109c2))) (q (q (w 0x13be42281370276 0x162e075828b0ee9 0x1b9e41881470e01 0xcc6198833909f1) (w 0x1bc6392893d14c9 0x1c5a238c4710d69 0x1cea35ac705027e 0x1c3635a8145026e)) (q (w 0x1cbe3e584a70f91 0x89239bca8d093d 0x31445558b27017a 0x22540e1422597c6) (w 0x147c52c8a428ea3 0x114176863e8eb7 0xbd41cc839117ea 0x129c5c983570662)))))) (q (q (q (q (q (w 0x194c18e84eb0da6 0x222433986db12d2 0xda40a1887885eb 0x37e1e080de8287) (w 0x20b4415857915bd 0x214414f87408723 0x20fc5fd88028c7f 0x1d7625d84b5102a)) (q (w 0x1bea2edc5db1161 0xcaa3b4c6f91372 0xf1c06f476d83de 0xd365c5834c81bf) (w 0xb9c29685390129 0x70c1168aac8ee3 0x1cb6039872c845b 0x12360d6848d0a65))) (q (q (w 0x14ce06580c70d1d 0x1e1607a80f30d1d 0x2eec17881ab1529 0x1e2e03b8a488f13) (w 0x2f223c6c3591309 0x28023c9c077017e 0x45a3cbc1cb18ca 0x1b0c28441178bba)) (q (w 0x234c483855d0a13 0x25a4287829109f6 0xe7c2ec85f9127e 0x241c28445dd851a) (w 0x1574646853e8a13 0xa4427d88d30bba 0x17e449f89690bea 0xa341cf83bf0bb2)))) (q (q (q (w 0xa462878095066e 0xcdc14882fd1465 0x1aac44c853f04b2 0x176431d893f0bea) (w 0x254146839f077e 0xd443fd42918a1e 0xf8217ec65509ee 0xe6c2f683550026)) (q (w 0x275c21180910646 0xbe417f82fd0ace 0x210c3f2877b0c8e 0x25a444486630caa) (w 0x49c4588929127e 0xa341cf83bf0a6a 0x1f440cf850f012a 0x1372009c6590c96))) (q (q (w 0x4c1678325094e 0x25449f89690a76 0x49c2878509120e 0x7a40ac87d10a6a) (w 0x4e42181ed0ef6 0x4c441835d0ff5 0x241c284820b12ee 0x1f943bd82910bba)) (q (w 0x49c2ec85f91086 0xa341cf83bf0a6a 0x1f4442b850f012a 0x91c52588748027) (w 0x189c0098257040a 0xa3429a81270bb2 0x39c24d40138fa2 0x176431387b703ca))))) (q (q (q (q (w 0x39c6288700824f 0x2f4392419f8f3a 0x1a3c438812d0282 0x816097807700ea) (w 0x27ac34742cf83ca 0x77c093802500ea 0x67c167820503ba 0x39c3ce819b0016)) (q (w 0x49e3e8826d04de 0x2eba0cfc1070ce9 0x2dec35c812300c2 0x186237849f1386) (w 0x1bfc1ac81ef1131 0x48e42085c50c72 0x6b4102c17d16e5 0x9b4083815684db))) (q (q (w 0x6b41408acf12a2 0x1dc03a867484db 0xb3e5d6893084df 0xbf6417800b1142) (w 0x2a645e1819f025d 0x268465a419f91be 0x18d44d043239876 0x191a19bcc7508b6)) (q (w 0x228443c844106c2 0x222433c844307f2 0xfe651d849e8737 0x28da22dcad114e1) (w 0x2ef20c6c18d05fe 0xdcc005852d0a06 0x126e02b828503de 0x126c417855b0941)))) (q (q (q (w 0x6c433a449b9082 0x156c04f890111be 0x2c9c1c382851082 0x216c3cd86ff0936) (w 0x67c62b8900870f 0x1e6c1c38be315a2 0x315c0d88900833f 0x96c0104387850a)) (q (w 0x2df43da81e50937 0x2641c3867517d2 0x1cc628800b0262 0x1ed21c3c0570f36) (w 0x178c064849b8936 0x137637f885b03de 0x137433a80c50935 0x1bfc42d81ef0bc6))) (q (q (w 0x4b4079826e8937 0x1e6c480849b0262 0x24e433a449b80ae 0x1e6c556810304de) (w 0x1c8c1c382850936 0x134c4a8419f833e 0x2694309894f04df 0x116a0cfc79b033e)) (q (w 0xe1e3cd8b2717c2 0x1e6c33a8ae301b5 0x116e03b8b7081b7 0xf9206dc79b01b6) (w 0x21043c443e5820e 0x126e06d879b08b6 0x13c4a7826f1109 0x36e3cd80db0936))))))))) (q (q (q (q (q (q (q (q (w 0x19d404c8ae30505 0x300c48e426f87ca 0x195428684eb06b2 0x1fe442a88890166) (w 0x66c04c8c510016 0x19d406d810d103e 0x1e6c0ec806907ca 0xf9433a889104de)) (q (w 0x96c634802081b7 0x1c8c3da800b0f36 0xc3cd8ad1005e 0x36c02b801f0056) (w 0x36e635895c805f 0x862137c43112d5 0xe1c39142198bf6 0x29a4327855287cb))) (q (q (w 0x14d442080608937 0x6940e9860880c3 0x24040178be283a7 0x840f786ff00c2) (w 0x178c29a879b033e 0x108c1a84061850a 0xd9c1ec835489a7 0x4fc05a44dd8bbe)) (q (w 0xe1c24282ce8a13 0x14b4223874710f2 0x17f2167c00b00ae 0x21a418a874f05aa) (w 0x218449785950ff2 0x194c420850b109a 0x15c296843f0db6 0xb3c40f85350016)))) (q (q (q (w 0x24bc1c38bac859f 0x2c29dc879090a 0x14fe02b84570e8e 0x288c1cf822703fd) (w 0x21e417f8c4d120e 0x220c0c587e30a5a 0x218c28186ad131e 0x15c0058855059e)) (q (w 0x2182167c777107e 0x21821cfc8630a7e 0x21a43fc453f925a 0x95c2f884130666) (w 0x21c40ff81e903da 0x194c41f87e30eee 0x1ed42c9884d0db6 0x14b429f88610b2e))) (q (q (w 0x67c02b800b10f2 0xb3e29a82cf073e 0xcce5a985a712b9 0x218c22b83870e8d) (w 0x12145d688610666 0x15c296843f10f2 0xcce167885b0016 0x1e6c0cc863d0f9d)) (q (w 0xccc29f419980ae 0x132c2c38c088667 0xc543a6816f0e9e 0xd440ef81e112da) (w 0x10941748069103e 0x16544268bad07a6 0x218402c850b125e 0x1b6436384851082))))) (q (q (q (q (w 0x21e41f686db0ca6 0x2c02b852d087e 0x21543cd82cf10b6 0x14ec3a341df8666) (w 0x15c0ef886308ae 0x2c820efc8610016 0x14342c485410a8a 0x218c2e88ac90b9e)) (q (w 0xfcc3da82591912 0x1f8c3bb892f0b2e 0x10fc005879b107e 0x21c4010828503ca) (w 0x14b40ef81e510c2 0x140c356805710f2 0x9b424641df8016 0xcf4114850f10aa))) (q (q (w 0x1e6c41f87e310b6 0x1f3c43882850d9a 0x140c31988631156 0x121c17d80570016) (w 0x2ac070422983be 0x7e417e83031642 0xd64242879b0452 0x1d1c0108255050a)) (q (w 0x1f3c0178871053e 0x140c31988631156 0x121c1f680570016 0x2152055c86103be) (w 0xc5455682811896 0x10fc2dc8c0d0202 0x2ac35d88a1103e 0xa7c45587470f9e)))) (q (q (q (w 0x140c319879b10c6 0x21c414286db12d2 0x2182055c0570016 0x8a63da81018b2e) (w 0x9b642d83670ff1 0x1e6c47e8b2103f2 0x73432642cf86b2 0x218447e82cf0ba2)) (q (w 0x10fc0558871050a 0x77c00580571142 0x1ed449283e4839b 0x7344808597059f) (w 0x218402b800b10e2 0xdb402c885a839b 0x104c49742fd86b6 0x1d1c14d85f105fa))) (q (q (w 0x1ed412c8861059e 0x77c41f87e30eee 0x2c01088710446 0x2ac0e683ed00ae) (w 0xba449740ab8202 0x2ac0f289d9109a 0x4060ef87f906b2 0x404265816f154d)) (q (w 0x155442684d91972 0x2c36c86c713b2 0x2ac0f281df06b2 0x77c13688610f36) (w 0x40610c877c8157 0x29320e6c56107cd 0x20bc42088c3151a 0x106424e81df8156)))))) (q (q (q (q (q (w 0x21c4010825b0e46 0x20bc02b800b10c2 0x9644ad42198156 0x17040ff83b10a2e) (w 0x77c16f8a7d0b7e 0x1ddc24e85c7087e 0x20bc02b8841107e 0x1b3431988550156)) (q (w 0x1bfa136c00b0a06 0x22640f78861169e 0xd64055882f1082 0x1c8c05b89b4859f) (w 0x1044406839d05fb 0x3644c987f90762 0xfb420d82cf10b6 0x21043f1877704da))) (q (q (w 0x142c42680ab105e 0x198c32a835910aa 0x207a136c00b1112 0x16ec208880d05fa) (w 0x142c42080d91326 0x2ac417849d07da 0x20bc2078860859f 0x7bc10c42fd8156)) (q (w 0x216c17e8b7b0dfe 0x218c461849d059e 0x2ac417884104da 0x86600588890cc6) (w 0x127c2b081df1375 0x2ac41780570942 0x1064391426d8016 0x15c010825b10c2)))) (q (q (q (w 0xb3e00580ab105e 0x2c281863304d9 0x1b3467a426d8432 0x218c00587470a06) (w 0x210421f88c3151a 0x216c42a80ab105e 0x2ac417849f04da 0x313c3e742198432)) (q (w 0x218c4e8863d0e8e 0x1c8c12d81ff00c2 0x20bc02b879b1716 0x140c31982190156) (w 0xa7c091874680c3 0x26ba091c0ab105e 0xe4071426d88de 0xbc0e985491642))) (q (q (w 0x48c431826d1202 0x95412d88610e46 0x21c401082cf050a 0x14d403086ff03de) (w 0x2ac41780570f36 0x20ba030c21910aa 0x48e42080ab176a 0x117459d8c0b075d)) (q (w 0xc145c685a507d6 0x1554486862d005e 0x7fc0f282851202 0x48c391825b0042) (w 0x36411e850b00ae 0x86416a806110b6 0x190442080ab105e 0xb54030885b01b2))))) (q (q (q (q (w 0x2104055882f0432 0x27b427388608247 0x18442d80d90246 0xb4c055882f1082) (w 0x186005821905aa 0x4bc1ca80e71101 0x1954034806b06a2 0x24c444482e90d0e)) (q (w 0x213441f8777103e 0x1a1a035c2f30a16 0x233449784310c92 0x2134430806b08ba) (w 0x216c1ac850b12a2 0xdf437f87f906f6 0x20bc4d7843f0016 0x2182035c0610156))) (q (q (w 0x2104169806b17a2 0x382035c0ab105e 0x2c5416f849d07a2 0x2544420802f035a) (w 0x1ac3cd80610a16 0x2ac41788610832 0x79434d85ae805f 0x1d1c43883cf0b16)) (q (w 0x2a340ef82df103e 0x210424e85c71342 0x20bc28580570f36 0x106401787cf0156) (w 0x20bc12a825b0e46 0x2184035823d0156 0x4040cf402f8016 0x66414281e510c6)))) (q (q (q (w 0x18cc01781ff0042 0x15c420800b0a06 0x151c500402180c2 0x860108228805f) (w 0x101c39240578b36 0x1ae2ca872480c3 0x2f8a055c34f162d 0x7bc37041238106)) (q (w 0x2c63c81fe8333 0x77e2538582833f 0x147c54389b1083d 0x2c0461482708433) (w 0x8a610586270bf2 0xb3e07a80f302a5 0xd4217ec0f30e11 0xf8c1f9848f072a))) (q (q (w 0x198c32a82e905de 0x134c24843059112 0x2c400883048667 0x1cc07981310e12) (w 0x1c643838be118a2 0xfa438b86b50bca 0x2f8409140118e16 0x4438981238e16)) (q (w 0x1ad2008c6b507d2 0x82182c3e90246 0x166438e433d8b32 0x1c4c1c980210022) (w 0x31443854011860a 0x4c43358712860b 0x220433184890246 0x1c2403785e51112))))))) (q (q (q (q (q (q (w 0xc1407380f501e6 0xfa438b86b50022 0x3e418240118e22 0xfa435a80110e2a) (w 0x48e05f80ae80df 0xc1639080b70f65 0xd3e17483690cb5 0xdb61f183931041)) (q (w 0xe1e23480d90c71 0xe7622e85bb04f1 0x821cfc3db0069 0x164401043af922a) (w 0xa3c10482728763 0x101c51380348413 0x15a4010428f87da 0x2a7c42282f087cb))) (q (q (w 0x215c5c2882087cf 0x25c45f7440f8016 0xf9c44a8077167a 0xf9e1418a9f0502) (w 0x141f386171505 0x2b3c347441b8502 0x7d45c3441f8836 0x77c2d9885d05ea)) (q (w 0x21143bd88430fca 0x80c36c890f0ac6 0x25a4253831d09f2 0x31e2218c00b0db6) (w 0xbd40ff8069167e 0x172c3a4843f09de 0x143421888650556 0x210c3f2831d09f2)))) (q (q (q (w 0x84410a87fb0ef6 0x107c142841b0d1e 0x158c2bb86db12d2 0xf9c010884f094e) (w 0x2c10186d9121e 0x10c448888208863 0x106c34780a310ae 0x17242e088648863)) (q (w 0xba440783a9087e 0x2fbc02e806906ae 0x2ffc18a850d03ae 0x1b342188b6f16da) (w 0x1fec44485030caa 0x8441f38951109e 0x107c142841b0d1e 0x2a7c17841d78016))) (q (q (w 0x2aa0ebc84503ae 0x1864176864313d2 0xc7409e81a10c36 0x68600586d90d8e) (w 0x2fba0ebc1d70505 0xbb654f82810552 0x131441083931255 0x25bc5f742f183ae)) (q (w 0xea60d68a9f00ba 0x6b41d484790505 0x2aba1d4c3a900ea 0xea61d483e780ee) (w 0x2cc1ac836b0dad 0x2c42b8821081e 0x106c086812c8837 0xf9c034819b03b2))))) (q (q (q (q (w 0x1dc34783a90ff6 0x436039870100ea 0x106e48880a31649 0x219454b87371809) (w 0x217441884e305da 0x1b4c1ac836b06d2 0x106c41082f1081e 0x4340eb89d50042)) (q (w 0xf9c42b884500d2 0x1dc34783a90ff6 0x2c039870100ea 0xbb620c834c821b) (w 0x83a178c0b700dd 0x71428c420f8016 0xb8e1718352869b 0x62410582570d65))) (q (q (w 0xf9e00586b68753 0x8220dc59d0041 0x15642c642138426 0x10c644a8020883f) (w 0x82234c5590955 0x15cc01044798ada 0x12262b78020890f 0xafa162c00b0589)) (q (w 0x156410d42bf8016 0x123e00584928437 0x821d6c5590759 0x15c401043ab8756) (w 0x124e00585408923 0x16f2255c00b0b81 0x2c24a44d38016 0x138e00585be892b)))) (q (q (q (w 0xb02281c5590b49 0x2c2a142c18016 0x14662ac89508a17 0x8229dc00b1115) (w 0x18a4010453f941a 0x150e00585d88a83 0x1b4a2a2c00b0db5 0x282401045478016)) (q (w 0x156e00586ca8a93 0x2a3a2b0c5591535 0x2c20645698ab2 0x15b60058a92881b) (w 0x2b9a07ec0fd0041 0x2c43f456f8ab2 0x15ce56180208ae3 0x14b22c1c00b1631))) (q (q (w 0x156432b452d8016 0x16062c080208b1b 0x13d22c8c5591435 0x2c05a44f58016) (w 0x16660058774816b 0x19f223dc00b08f5 0x2c4ca459b8016 0x169600589aa8b3b)) (q (w 0xeca279c00b09e5 0x156423143b38016 0x8e005802288c7 0x822d3c00b0c6d) (w 0x2c44045b38e56 0x110e00584428b77 0xf0a19dc00b0675 0x156452043c38ab2)))))) (q (q (q (q (q (w 0x16fe2ac8ad68b7b 0x1b9213bc00b04ed 0xd8c01045c18016 0xbbe00582ee86c7) (w 0x2ca09ec00b0279 0x2c21240b38016 0x170e00585c2884b 0x1a122bac5590ae9)) (q (w 0x156454245c98016 0xf2e2ac83ca8bb3 0x10522eec00b0d19 0x2c34344158016) (w 0xa4e00582928bc7 0x1b7221dc5590875 0x2c34545e58ab2 0x3ee07d80208bdb))) (q (q (w 0x63a2c5c00b0b15 0x2c0ff418f8016 0xd0e005834283ff 0x8224bc00b092d) (w 0x2c17a447188e2 0x17d6005877085eb 0x176a148c00b0521 0x1d722edc5590016)) (q (w 0x2c1cd45fd8ab2 0x18263a880208737 0x50a256c5590959 0x15640e941438016) (w 0x1426005850883a7 0xcca055c00b0155 0x2c1a743338016 0x862c280208017)))) (q (q (q (w 0x10ca1a7c88f0f99 0x2ec441845598be6 0x185e2538bf48b0b 0xe4230cc5731665) (w 0x2be4201461b984e 0x16545574629889a 0x46c66e862d8236 0x96c0ff411b922e)) (q (w 0x18b4309811a8c6b 0xa5427a82748237 0x2aca14ac0eb089a 0x125227ac00300ea) (w 0x31e40e4462d86b2 0x190e105853a8c6f 0x19262a284a718a9 0x13ea325c7f30fea))) (q (q (w 0x15144b480b3184a 0x193e12d8c188c9b 0x195e3e585710f91 0x311a32cc90714ed) (w 0x514008436f86de 0x196e52387648023 0x1f343e185df0f79 0x1ecc12d86428cd7)) (q (w 0x3ac19d46758e42 0x1a1602a87828cfb 0x2b2343c11b0065 0x192345c2df0696) (w 0x10041e68b0b0102 0x4bc096868b05b2 0x3e422f89af093e 0x2062308a2680cb))))) (q (q (q (q (w 0x7de0bc81f7154d 0xb6615f852f0c65 0x2efa118c23104cd 0x194c2a243cd81f2) (w 0x49e09382708d17 0x5a446b85290659 0x1a3656e8032865b 0x1ad61d8869b867a)) (q (w 0x158a025c37f0095 0x1cbc5e381ff047e 0x243c36387c90f96 0x39c21b423f8866) (w 0xdfe105859b0aca 0xd041bf86a3047d 0x15dc0188a4f0366 0x1e5426c8433121e))) (q (q (w 0x14644aa8b8d09ce 0x17441428c650396 0x161c35a8bf90a52 0xcb404685ad02d2) (w 0xcb42e881cf0a9e 0x23634680318a52 0x14a42a781cb09a1 0xc42c6808d039e)) (q (w 0x1d22018c0330d6a 0xabc2c6408d89de 0xb7a0d9c69b011a 0x894019423f88d6) (w 0x153c3cb8032844b 0x1f0a157c1cf0a52 0x31d2196c731027e 0x8f415741f383e6)))) (q (q (q (w 0x89438642af8366 0x139c02543418d46 0x572025c52901de 0x2b1c09280f50cca) (w 0x744031894481df 0x18e025852901de 0x18c23989c51289 0xabc1a0804b07d2)) (q (w 0x6cc0f981b30a52 0x165401a404b82d2 0x3be4e281fc80c7 0x49629685850e91) (w 0x166a0d9c1e50391 0xa842bf41d18516 0x18342f886bf0d2a 0x126a0f9c25704b2))) (q (q (w 0x7cc0d981ff050a 0x16c429a87c50ea6 0x1b1c02585290372 0x211a0d9c433121e) (w 0x27140198161034a 0x6ce0d9823d02c3 0xca0fec32f1485 0x1cbc150c2a90606)) (q (w 0xc428c81fd0366 0xabe14281fe8367 0x6ce0d982a10f91 0x74666381d10e81) (w 0x20544aa8b0f03e5 0x9c4075814b0336 0x14d414585c112ee 0x146402581b90b62)))))))) (q (q (q (q (q (q (w 0x150c2fc863b0416 0x744219890f0d8e 0xa8601880ef0366 0x17ba181c4a70e85) (w 0x14a42e6857703fa 0x255418181f283fb 0x7f414281cb03fe 0x74415087290e7a)) (q (w 0x82c21986c7121e 0x16c429a85190366 0xc4077804b0372 0x1d240f2889e8367) (w 0x3ac41041b9885e 0x72c268803283a3 0x164c2c681cf0a9e 0x1d220d9c5290366))) (q (q (w 0x16140dc41cb83a2 0x3bc02580310a5a 0x14a4346855306b2 0x27140d983b11062) (w 0x5a414e868c8097 0x27140d9804b0762 0x17440e78c668373 0x14a429f81690372)) (q (w 0x1a32025c1b30096 0x5a446180d91306 0x17341e781b30b02 0x14a402582850ba2) (w 0x11d41a3803c8367 0x17442e683cf0366 0xc4077804b050a 0x277430140318a52)))) (q (q (q (w 0x91201ec3d101c2 0x20200cc2470032 0x12e60c86cf01aa 0x12a06ac14517e5) (w 0x12e18082f10ab2 0x109c07682eb0fd9 0x198c33983e30852 0xe4c20188250ec6)) (q (w 0xfd41fb83f11026 0x10fc232830100de 0x118406a40ed88de 0x11bc232806f01da) (w 0x10342d0882881ab 0x34c0a288130fda 0x1a4c025868501aa 0x11bc232830100de))) (q (q (w 0x2f84019404b823a 0x34c3c8865a81a7 0x1bc1f4814501ab 0x1cfa025c46f0096) (w 0x4ba076c71b026e 0x1360338087009a 0x1cc39681370e15 0xc3c1888b7b009a)) (q (w 0x230c044870d01da 0x1c34233846b01da 0x28a4097404b8096 0x41c2b783bd0bb2) (w 0x229409180d6809b 0x21e2338165047e 0x3b661a813b192d 0x41c5a2821b0099))))) (q (q (q (q (w 0x1a8c02588df010e 0x2694019404d81da 0xac40d9cb6501df 0x2f4584812c8373) (w 0x107c0dc808703a3 0x2a74026819104c6 0x8fc20b8c3b0072 0x119c02580ed02ca)) (q (w 0x2d0462940398d46 0x2d940d9804d82fe 0x57c0b182010462 0x57c0b1804c810f) (w 0x39411b8b650366 0x57c0b18201010e 0x8d411d80e4809b 0x30ec026408782c6))) (q (q (w 0x2fc04380c1017a 0x105c452830d0466 0xe4233816b047e 0x21c130804b0d46) (w 0xc2c1868233017e 0x5ac11f8417114a 0x12c351803908ce 0x59c0e8815c8073)) (q (w 0x21e0028122809b 0x1b540ad81a70065 0x13400480af0182 0x22941868a9d010e) (w 0x59c0b4823f082e 0x1a8c233804b0072 0x1c0409d87488073 0x11dc01c83b0809b)))) (q (q (q (w 0x12742e380e107a2 0x21e351804d0832 0x2f0c55785930c61 0x4c40278255010e) (w 0x4b408580f711be 0xe3c1df84e4810f 0x66c0ea8244815f 0x17cc4bb8277056e)) (q (w 0x82c2a5862b0866 0x1dc66887648247 0x2dc60c415b80ea 0x10ca0b3c7ab0f86) (w 0x41c2b7417f921e 0x69e05f815e8323 0x6ce00781470ec9 0x1fb20dcc2890d2d))) (q (q (w 0x16d437a41d19756 0x7f65ca883083ab 0x40c56781db0c39 0x76c1538bee83b7) (w 0x5e40be819102a2 0x70a100c5a10b26 0x70e0c8810319de 0x5540ab8b2516d9)) (q (w 0x6440d682050386 0xc743ac41558b42 0x40c4718a550d22 0x16420e1c6c901ce) (w 0x93a10dc8dd080a 0x22438684d703f6 0x86c05f802b02c6 0x4c407b827b0386)))))) (q (q (q (q (w 0x11a42d08191025e 0x208210dc1e103c6 0x1784073810b043a 0x18dc3368b3f0d1e) (w 0x86c3fd88570a96 0x4340f081e50322 0xd4100859302aa 0x4320aac0330b42)) (q (w 0x41c0af41918b26 0x21c59f80bf025e 0x21e16c842f18f2 0x41c13d820515d1) (w 0xb0a100c12f0206 0x7942a1863b009a 0x2af40fb817903c2 0x70c09741f797de))) (q (q (w 0x784595817d0387 0x21e262808703ca 0x6c40ed820502a1 0x7da0d8c1ad110a) (w 0x8040d88035010e 0x6c40e18034810f 0x69a0becb6b02fa 0x80c4e941a7967e)) (q (w 0x20402a853b1042 0x69c63c8ba700ab 0x69e0f181ab006a 0xb8426b89e7049d) (w 0x14ec10189d306da 0x31e402a83ed0f6e 0x15601a84330cbe 0x69c02a80bf0385)))) (q (q (q (w 0x58c0d88469006a 0x2c40f181ab03c2 0x1cfa02ac17d0262 0x1e04003829f157a) (w 0x145401580d682c7 0x25c426b81ab0262 0x1540b181790326 0x8040d88469010e)) (q (w 0x1052015c1550322 0xe4c2cd833b0b6e 0xacc4e940558416 0x5ac16e82db08ee) (w 0xbdc18d408782d2 0x109c27980470776 0xe4c19d808107c6 0x20e4043845f102e))) (q (q (w 0x5cc3e3803317fe 0x92460c8203041a 0x130425984bd0a76 0x189c3c087db0ece) (w 0x19b4219865f0a86 0x5a40b2816b0a96 0x745844087887e 0x2c40968131003b)) (q (w 0x26cc250849d010e 0x1eb42ca8035106a 0x12fc2d782550b2e 0x5ac1d885930986) (w 0x43c16902ca 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,8412526041763293757582),(5,255044967790932804960025493521),(6,1026919682631073939),(7,657604719695413264),(8,1008889885925007393),(9,9150639005135713214519),(12,93702598165047054264844328),(14,4564077014091612789087757596278927),(16,1139540460714762354),(17,9150620989089882620001),(19,32040297801453765893636102),(21,614088082847680097930114859123),(22,117570471080877648846643206),(23,72846525437937515333279914),(24,139104395567159),(25,174),(26,14362787926),(28,9335047882586253582369),(30,547234787217611050929297162374),(33,454634856505789181738788928763192979030086),(37,1139532211961094177),(38,136349912006689),(40,8633913992795529773222),(41,119860794843279),(42,37783175023969513712836634),(43,1761394),(44,1139547611097399374),(45,1032474637155697984122497769489),(46,1058448728514699406),(48,1013429227599626264),(49,16711598166),(50,68917073739274659877331096),(51,62871669594184056575180936),(53,14429650968),(55,123155503128600),(56,96218610016391),(63,11745239063),(64,517963990832963606),(65,118207634554904),(66,7969961829224554897542),(67,1135044010664796376),(68,85772108693537),(70,139104865189921),(73,1139544862318362829),(74,68726725247035),(77,837755302798901281),(79,139103322177693),(82,104581381609640741120475162),(83,15772459210),(84,8117274542246364078220),(85,481935193277063238),(86,8117522241875204046988),(87,517967839459205205),(89,486447589735653418),(90,436899197002973213),(103,129207784128651),(104,9298140883638609731611),(105,1286283),(106,1008924524568256608),(107,92918531571846),(108,1085492869623087313),(109,626471413245788026278073835696),(111,959382729375531144),(114,557138306461838821665126088838),(118,6641602578040793202721),(119,15771943051),(120,85771571437601),(125,9334894770645156020338),(126,990912325082046578),(127,9298240005718076661856),(128,9335137998015148032176),(134,136351992635535),(139,563003285842821152),(140,25942769225122153660669548427196984680334556897306),(141,14429937839),(142,16980074653),(144,16107626608),(145,52895744001403356337938458),(146,74961665939322517894856736),(147,94909827262511470151614491),(148,12765664863547799822362),(156,9298212941231439978587),(158,58830449360938),(161,436897547668365329),(168,91819019944070),(169,94018043199622),(171,124804368777350),(172,14905419600110310195234),(173,1008902533597487137),(174,95117554827398),(175,99515601338502),(176,1085493966584332461),(179,6288101630491383426676629151612953),(182,194620672491619),(186,10537345171),(187,1085463728806281351),(191,371),(192,1035927981128999046),(195,1026944424864284817),(198,277330306792439746886575341625),(199,62126433763345),(202,103367400792108542871592982),(203,132506990543017),(204,684626315781218328),(207,1116992773347049504),(208,9774940824157369249809953751065190916739494461450),(209,32040223802813787805122570),(212,96722330548270654896406560),(217,8264798949741574537249),(218,1053936882281488527),(219,1053944578930204810),(220,4125806660891960694058131874778857705832775714),(222,30225396254380090508771338),(228,3758489632),(229,1117012564824776731),(230,8892357587952934977693),(232,1008923974476439630),(233,1139513521807401075),(234,8264825971336050040848),(235,9150620991290315456666),(239,896306371617738378730550288463),(248,277328793864097631546246447120),(249,4126125166682962754164105734556009662746296354),(250,8892357563211104788655),(252,1121528812326477993),(254,1135043460573380701),(255,4026990624),(258,127005338452103),(260,11585073224685896048666),(263,62129386946608),(265,102816485367922),(267,1116992773347270679),(268,76473708761182572614697112),(271,279804675603064522010156875805),(272,76473450479740095230066868),(274,16174489745),(276,1072109273214080734491128037431),(277,856725237389530740534217719834),(278,76170997447705630625464474),(279,139103322112205),(284,1053965467771551777),(306,1053928081825701947),(310,139103322054813),(311,9335115471219240378523),(315,517946396431958042),(316,1139543212178546904),(327,846826250805483333048840445974),(328,20771479611373917140677596261791432738),(329,14020088509751536082989),(330,940939013525403961419945697309),(337,139103322202328),(338,2515266397298923014271456770277404),(342,71032878246906568029356166),(343,12684034080),(350,32438814507037),(351,175925887434800),(352,175925887434784),(353,175925887369248),(354,175925618933792),(359,94018781536390),(360,247614909629780805311978291224),(364,4026990640),(369,454633859402235799525011484646539853447182),(371,68723436552224),(374,9187505493132153397393),(375,463919145969901590),(376,8264825939997686505495),(378,19109822912281631034617071769791774734),(382,5792975780659187466264),(384,14362001441),(386,8855256894083166822423),(388,129205167079578),(391,1139536065151565969),(393,1008892084880908347),(401,1085492869623144601),(402,1630361895557636173),(403,1139539913509396685),(405,32438814482449),(406,1008908581581832225),(408,1630361895557537869),(409,7140235153751439452691640003190854),(410,13429788193594314154028),(411,1121528813669064923),(413,517964540790104090),(414,1892466),(415,12282175630),(416,132506184810529),(417,1657386792527716369),(422,277331515939561726011110653986),(423,1080966175620202557),(424,1504246261309063238),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(430,123314603015258981840576578),(433,1053962719663906930),(439,2292159902540046377448017102250018),(444,129205166981262),(449,2031845),(451,9187564041576979865757),(452,114857251103395480815124540),(456,7342856270845887814182767992504394),(458,2028466291749516073564784185065478),(459,1932092074401251350),(461,1010189298781438891347935494169),(462,1139543212178546907),(463,963870381386031127),(465,981870490875019297),(467,1053965468308422689),(468,6368961373795883989433495803322417),(469,120410684416114),(470,963886882650996851),(471,70730573176183745253277810),(472,2039922),(473,9150666050926625734753),(481,70730241085215083955568755),(484,8892375604000712237256),(485,76473598022165837844799603),(486,125359426855069),(489,12322888959833724805134),(494,12618036865563303231567),(495,1540279456911474710),(496,1540279456911376406),(498,16443531378),(499,83016886444082),(500,123155504037921),(508,132506252345520),(509,129758144315435),(510,129206173704365),(513,428),(517,827014676889565655717609332750),(518,4243215057748501389391),(519,9150639022724879081486),(521,123314123386405015691821122),(522,63779392602162),(525,1499250),(530,3948067152569081397327),(531,1558296054712647754),(533,1558296054712582170),(534,1558295504352788506),(535,4026925088),(536,842271545871089778),(537,420),(539,990912328102002771),(541,8080637785666051260531),(542,8707921672962987212938),(545,12986944727088460570656),(546,53332488683552),(549,122407429003680743806222365),(555,563003285104230429),(557,1058448728514551943),(560,343),(561,9335169526510470668403),(568,1139527816330846322),(572,134705409581170),(573,871585959133831136440144814112),(574,1080949678986199128),(575,827014676888993628745944915982),(576,12322861933837510909966),(577,53332220182560),(579,124808731189362),(580,15235440754),(581,1085492869622636697),(582,9298240006267967332527),(583,1585320401323098144),(584,14161436786),(585,1657386792527724592),(586,1585320401323032608),(587,8276094665860160089353458796740640),(588,563012079787966481),(596,108211921663782136048042022),(597,1711436585126035516),(598,950359589014364275),(599,8633783371911648034922),(600,11812552719),(612,9335169526511208628397),(615,1035927981263085710),(617,1711436585663037500),(618,28723617905),(622,826978101976098343806891646990),(623,1621357445551554600),(624,1139536065151049873),(625,1711436585662906428),(629,12322906976431257542670),(630,76473708761182573486997692),(634,1058472368484507787),(638,12987016787981637378080),(639,199027308986435),(640,16174686377),(641,1117019165787865203),(644,53332421509149),(645,1657386792259289136),(652,15436898419),(653,307042076882487431396084695084),(654,1139534415615557660),(656,9298212975317508284491),(659,1121530463204606041),(661,1085492868750647441),(662,53332488618016),(663,413),(664,76171219020328988810018988),(665,136353871487114),(669,30790016974870),(670,111225787599529900205940815),(672,9335133493865563725938),(673,432),(674,424),(675,481935743771099215),(676,1139540462795399282),(677,416),(680,13577366650333239713809),(683,130306826453197),(685,940939013525403965817992208413),(687,139100771729565),(688,70730278001254219290083443),(692,8670983144970533838963),(693,1080983763846643793),(694,1441184319908610073),(695,6899902034917157068915),(696,517972787932479526),(697,846779544618819698),(698,916146359718113035512695078962),(700,8634112177563386011744),(702,1675403390463148084),(703,112443752373284640605503538),(705,13577312602188029493265),(709,50031738830877),(711,810742502202212376),(716,32989308600346),(717,517946946456313882),(718,106394770402113081007939616),(722,8855139800491848597592),(723,11807033199947459985440),(729,68915708536074926610923634),(733,50583642456090),(734,6936818044912748806259),(735,1103481976277581939),(736,1441184320109936669),(737,66194370657973198062354454),(738,1121521666641600657),(739,15101264077),(740,76170222544830296958304288),(747,1504317179809054790),(748,6899902032168378056819),(749,70730646931578211273465906),(750,9297861653862831292448),(751,508960090113040416),(753,4169428079254035374094),(754,7505085835300621971024521898885170),(755,14351864145614343323654),(756,14698127502),(757,14315123789751604543522),(758,70730646931632084994351118),(760,15089887040847405711394),(762,4612194978517769216032),(763,8855446079355061403737),(764,3547451),(765,1139543212648112304),(766,1666451723256750181),(767,131956428898385),(768,12618009843414642122777),(771,3514653),(772,71031291772857637833588850),(773,563012083009732650),(774,14794739135668052885538),(775,3187043),(776,10884029392041627942946),(777,11745312907),(778,30225285546889652440727562),(779,109412029908202684592807978),(780,6936818041062712983666),(781,60152678570769512973785292020720164960),(782,846779544618819726),(783,102814740168732),(784,85767141957691),(785,981863889644036125),(786,16980418780),(787,3547447),(788,4612167953620597448730),(789,3416379),(790,1585381974309830688),(791,138548934721597),(792,1035908187906162790),(794,32989040082969),(796,1121521666642018461),(797,3547457),(798,1441220604195176480),(799,1135033560404377661),(800,139103322112157),(801,517946396499173398),(802,14942313105852063088706),(803,15052993570294320398402),(804,517973337956999210),(805,8634112117639532363818),(806,69521277926230652866912298),(807,11437499272096353820694),(808,563003285641101341),(809,3481935),(810,3514703),(811,70730646787462470421659686),(812,61479310108603576808765418594160222242),(814,2332724718724998253256490438705158),(815,3449175),(816,14698127510),(817,3514711),(818,1253511),(820,14362820694),(821,8855446063957603205152),(822,3416411),(823,1139535512979595432),(824,6774919088359793276237139554197518),(825,3514715),(826,72542264476330953554747414),(828,3514721),(829,1080944184179867760),(830,4243165518152532975645),(831,702641815480746012),(833,1540350375411367958),(834,1490998),(835,1761467),(836,3481959),(837,335),(838,1139547061341700269),(839,136349240868998),(840,1053922586415644778),(841,1008908581313396769),(844,3416427),(846,1117024664016322592),(847,138550948626493),(848,1080990361923018823),(849,123155772473377),(850,1261713),(851,8855274878243026100282),(853,1441220604195176496),(855,55497419007054343473973257905663180870),(856,1135030266030686301),(857,6368939089060312379133258705018920),(861,563003285842886688),(862,1026944424528289937),(866,129758144512187),(867,3449191),(868,347),(871,981868287690743863),(872,981868841540862042),(879,1026919683100868776),(883,136354475409441),(888,11807033183451094679607),(900,684627416971264024),(902,123155772538913),(919,8634112156672665083962),(938,837749804301860922),(940,80273610948686),(941,9335137998015014084826),(944,981864992377716826),(946,1008886590141939808),(948,7505070978808051422927532427984912),(950,62126366629905),(956,7896026202252887867535),(960,1135006073687965820),(962,136349979205766),(965,12282355847),(966,132498466873425),(967,1139547610225058000),(968,14429692051),(969,8043618181885793083527),(970,76473745632148873740386504),(975,1121523865061097589),(991,132506252443793),(1004,539769061058762446553242501160),(1050,1035926881885814886),(1059,8486322025807343861928),(1076,100949475365906288218857546),(1083,1080987066341130273),(1085,10336018579),(1086,594245071879327059109264850984),(1090,1058448728514674830),(1091,8855419025868775497821),(1094,136349911326779),(1102,1139543212648366288),(1105,1139543212648317130),(1106,123709018415257),(1107,14429659278),(1108,14429667481),(1113,1013428123927216264),(1115,9187577554574884929689),(1116,132506252411081),(1119,1134987379708313724),(1120,837755852756664378),(1121,1139536065151606984),(1122,8296332496021207130562548075782162),(1124,12322888955985366491143),(1125,7822338331537795268742),(1126,9298240006267967611082),(1128,1504253408134668358),(1129,68723436568618),(1133,14315123807345938333762),(1135,12550611091),(1136,120409073827982),(1137,102814740168794),(1140,14698070163),(1141,1116977929001156698),(1147,8486484121853924925523),(1150,1139547609687875765),(1151,1035930179346415677),(1154,1135035759427665981),(1155,15089945614031377539106),(1159,3449203),(1160,1053962723422060682),(1161,1400971),(1164,35365286459720864111280180),(1165,1013431426891849943),(1167,9298244509318241452204),(1168,14698602643),(1169,188431),(1171,1117016417008984216),(1172,3416435),(1173,835670),(1176,933974),(1178,1008926723457204320),(1179,8633913992245169733770),(1181,2028466290842674116885172300431366),(1182,136349642858551),(1186,8892393616199057277072),(1189,1261591),(1191,129207784136843),(1193,3288653839),(1194,1139543212648317098),(1196,139104597278781),(1198,1139544862318485724),(1201,13651108582383788974135),(1202,2040035),(1204,3481963),(1207,842269349196808334),(1208,96218677321870),(1209,8633913992245169840270),(1210,80273879416966),(1211,11585073225236054728730),(1212,53330273763357),(1221,1612416766616289350),(1222,846820508149126327687409426454),(1225,1085492869623152855),(1228,1026944424662982860),(1229,851282596235452572),(1230,1121521666642092236),(1238,188030850195478),(1239,15101296841),(1241,1121522215793639576),(1244,111829881547431942942285874),(1248,66196437098682903925309578),(1250,16174686381),(1251,8855274888140710928435),(1252,1163291),(1253,563003285842837578),(1256,1441220603993653277),(1259,13356005721448725102666),(1261,1026944424662892697),(1264,13577312604388663763017),(1265,13577312604388730871887),(1272,792729753094414482),(1273,12013748371),(1274,846779546028318867),(1276,12323069112615382417487),(1277,13355924648406880313355),(1278,10336018567),(1281,15100256337),(1282,891425031278863905493223014470),(1283,1058466323049701515),(1285,1062978719844090060),(1289,9335151509363786260680),(1290,9335151511563212128465),(1292,1228939),(1294,9335151511563212128460),(1298,16617114724944771795730637837180223498),(1299,12618090910408166268950),(1302,1228945),(1304,1228815),(1306,14429610126),(1310,86321931640974),(1315,14429593735),(1321,1139543212648267957),(1322,12765664862997775466522),(1327,100616790794378),(1331,139103322202320),(1333,103375480398456633684475911),(1335,31738066224965565326655522),(1340,1080987619922960528),(1341,1085496717980950733),(1343,13318999609771288756258),(1347,1139543212648243401),(1350,1026944424931295389),(1359,102816485294234),(1366,1058449279075868826),(1367,136351992471686),(1368,8486322025257252274310),(1371,120960977551507),(1373,1085463728604979342),(1374,12550643854),(1375,614092012594657280801826586802),(1376,1058470171877130378),(1383,103366643761299),(1385,9335079442422691332250),(1393,98416425255046),(1396,788210208669253766),(1397,981902926401323098),(1399,16174686353),(1400,1026919682631098536),(1402,1139547610225057937),(1403,111829918476942290041921591),(1405,129204025663563),(1408,11437499272096421175334),(1410,120410684416142),(1411,139102919409821),(1413,963870386017198219),(1417,1121528814205796553),(1422,12550643862),(1425,6641602578040591900730),(1426,120409074057386),(1427,11745304711),(1428,14698094739),(1432,842269349062525062),(1440,99517547561103),(1441,846779546565034131),(1442,12282183833),(1443,1135026963334570077),(1446,1008891537675518010),(1453,69519950030899164897984651),(1454,1053944578930204827),(1455,96217066496016),(1458,9335151511563211866284),(1460,9298172442927037055132),(1462,8670987648018593210506),(1466,15705268371),(1467,1135028616763613340),(1469,1026944424327389329),(1470,96768768532615),(1472,12987016787981905813536),(1476,1139547610761617589),(1478,8892357587952868196564),(1479,1139544862318485692),(1481,12765628834750780792858),(1483,990912328639144093),(1486,1080994218401956011),(1487,8855378519866314449039),(1488,1117015863091470423),(1490,120407731585158),(1491,1117015867252736089),(1499,9298280541963685331113),(1500,842274297670394003),(1504,1026944424528707788),(1505,10268844167),(1506,120410617364573),(1507,13208386729564038815782),(1512,1121521666642018508),(1514,14698340499),(1515,15772459226),(1516,16175112368),(1517,1135033558256771143),(1518,12282208403),(1519,9150598488137800417432),(1521,11745280145),(1524,824254949210833034),(1528,14698274955),(1534,8412728729038313152669),(1535,1062978719843836079),(1536,124806650757288),(1538,1117012564825317469),(1548,11437499272096421175318),(1549,1139513522210095258),(1552,792729753094529159),(1557,67707889381477186628796509),(1559,47153494062834282639663137),(1560,702645114417979425),(1561,70729023428980979902242951),(1562,810742502202146832),(1565,132506252288153),(1568,9150688561780017922200),(1569,122408351372412926619615298),(1572,12617998493),(1576,11745312913),(1579,10537279627),(1583,1026944424595398801),(1585,74962256266689966742110352),(1590,1135043456008986717),(1594,1121528813669064924),(1595,8043618171438351753274),(1596,136351656902713),(1597,1139547061072298090),(1598,1062978719373934731),(1599,9298140877039728304144),(1602,981870485908709403),(1603,203417369329699),(1607,121510666264714),(1608,13208332681419566997542),(1611,810742502202245148),(1612,9335137990317962666160),(1614,111829881506892948957519927),(1615,9298244509318241558704),(1616,122407096840672632358789126),(1618,1026919682966642856),(1620,1080947480969617441),(1623,9298122867041077305433),(1624,1135039063197065294),(1631,14698029195),(1635,8486484144393913065499),(1636,842273747645841542),(1638,9298240006262598221958),(1639,100949475365906288218857486),(1642,12483747926),(1648,842258351462817825),(1649,5756041752418271895585),(1654,1080947483117223969),(1655,98416626581638),(1659,5387097863744825597977),(1665,1080966725309087856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42ec81b5025d 0xc540ff8b23014e 0x1f1c33684271366 0xcec33e854b01ce) (w 0x10fc22e88170726 0x189428e846f050a 0x16bc12a80870b9a 0x130c0b282d702d6)) (q (w 0xec426084bf02d2 0xe62cb8595006a 0x1c6c05b82ef0fe1 0x1eb401c83ed0832) (w 0x16542cb8835006a 0x5a40b2816b0b26 0x21e36288388073 0x1bda01cc0391089))) (q (q (w 0x4bc62880690902 0xe441387f1063a 0x2f5c41c85450ca6 0xac4232811f102e) (w 0x130c2e6816902d6 0x29e01986250982 0x111408fc2550a4d 0x10fc14284bf03fe)) (q (w 0xaac39f813f0c4a 0x209c26084c30b9a 0x29e1c180a70072 0x123c241844f06dd) (w 0x16bc5ec83ed107a 0x19dc12a825703ca 0x130c29781ff085e 0x1f6c3b384bf0966)))) (q (q (q (w 0x29c3c08039104e 0x1eb40b4816502d6 0x47c0e441558b2e 0x2f641ac81e50906) (w 0x130425f84c30a9a 0x192208fc039104e 0x20f404381638a1e 0x1f1c2de819b023e)) (q (w 0x12f40aa8285051a 0x29c1d887810982 0x5940b48593106a 0x21e422859702d6) (w 0x2f0c62b81751195 0x4fc0a3873f186a 0x5a40b282d702d6 0xe441382dd05b6))) (q (q (w 0x10744d94087810e 0x21142ca8597010e 0xe601c82dd05ae 0x124a043c45f172d) (w 0x1382053c37303de 0xe5c201411f8072 0x59601c86bc82ab 0x230a0b4c03905bd)) (q (w 0xe44cc416b8072 0x36601c80d882f3 0x276a0bec0391339 0xe400641918072) (w 0x64e01c8a12801b 0x264a0d3c0390f29 0xe43c741b18072 0x70e01c86de836b))))) (q (q (q (q (w 0x2dea0edc03915a5 0xe45c641f78072 0x83601c86388403 0x16ca10dc03915e1) (w 0xe45fe421d8072 0x8ce01c8a8c8463 0x1a11ac0390a55 0xe418740078072)) (q (w 0x8ee01c8c5e846f 0x9e20c3c039030d 0xe4245423f8072 0x98601c8bc0849f) (w 0xf2a131c0391949 0xe41e442798072 0xa7e01c85c4853b 0x8820fac03903e9))) (q (q (w 0xe419142218072 0x36e01c80da8543 0x31d2155c039066d 0xe457a42d78072) (w 0xb7601c83ae85b7 0x73216fc0390739 0xe417641cd8072 0xbae01c8bd085c3)) (q (w 0xe1a080c0390201 0xe403242ed8072 0xe601c83cc80cb 0xd52181c0570069) (w 0xb344b142e385c6 0x164c3f2430b8596 0xb2c1638154861f 0x1a2c1ab42cb8fae)))) (q (q (q (w 0xb1c164813100d2 0xc6e34583508623 0x1f5416580b10621 0x5fc18542cb80ae) (w 0x3124399417f8596 0x72416c813b050a 0x15540f281fb0dda 0x1eec0d68bff005e)) (q (w 0xb2c28c823d02fe 0xc6c3ea402f861e 0xbc1ac82c9058e 0x16544d6402f8f0e) (w 0x10cc36384cd0482 0x1f7416682c70fca 0xbe0178461061e 0x131c1a8878d09f1))) (q (q (w 0x1514363865312d2 0xb3416482c70866 0xbc3ef830f0fba 0x124421c402f8faa) (w 0x1b1c21942cb88ba 0x1e1c03f89ac8617 0x5fe0bf87ba80ff 0x1a429b888509fd)) (q (w 0x13341ab835102de 0x1b1c3298969098e 0xb2416384330a8a 0x1f843ee8787059a) (w 0x5fe0bf87d5005e 0xdac376859f00fd 0xb2416387d506a2 0x19540bf802f0fc2)))))) (q (q (q (q (q (w 0x802017c4030cc6 0x1fe16a845d150e 0xbc3d185970fc9 0x5fe11a8552805f) (w 0x1744b78a9f000d 0x4dc2e04235835a 0xb263ad8a52858f 0xd5c216802d0ccd)) (q (w 0xb6017893b07fe 0x5240a78c910ed5 0x17741b481d4859b 0xb2411041d58b92) (w 0xb260178a248443 0x217216ac34f03fd 0x2b8c474430f8762 0xca188c009000a))) (q (q (w 0xc6e08280091382 0x1c8441685f70285 0xc6c04e88e88287 0x2c433a409d8622) (w 0x2f545948105025a 0x276187809d0f9a 0x1e2082c6050231 0x1e60048005023e)) (q (w 0x202a187c5a10765 0x207420d85a30676 0xc4643d80e7013a 0xd242c583fb0bd9) (w 0x2e7c204835900a6 0x1fdc2d0849d093e 0x113442f8079135e 0x4c40348311087e)))) (q (q (q (w 0x20742cb830f105a 0x1468187cd017a 0x21ec0798745013a 0x100c32a82e280a7) (w 0xd644058a3100f3 0x1fdc24e849f0812 0x10fc4438449105a 0x207441d87730116)) (q (w 0x3cc3a2809d017a 0xc1c1f5430f90f6 0xc1e20488b3010a 0xe5430781730951) (w 0x28c41e9836511b6 0xcf44258a2d0dfa 0x2e4c18f83170592 0x195433986890856))) (q (q (w 0x16ec2018545071a 0x1fdc183880b0cfa 0x207441d87730116 0x28404b80e7017a) (w 0x2740028d030f9a 0x1ecc43d80f30e8a 0x14e017830f00a6 0xb544bc81050a11)) (q (w 0xd3c43b847d0a5e 0x1d141878053105a 0x39c68180f30f9a 0x20ec3b9800510f6) (w 0x14e017809d103a 0x1a92082c25b058d 0xcf435042c781e6 0x100c3318a2707c2))))) (q (q (q (q (w 0xd6410642c9903a 0xb241f8885d00f2 0x1bf40a1812f00d2 0x1e444058305058e) (w 0x1c8441d87730116 0x1fdc04e881d00a6 0x1eca03cc23d01e6 0x41203cc07917ba)) (q (w 0x14c390852f0c66 0x4843d980790e8a 0x1e434387cc80f3 0x217c2af8886820b) (w 0x50e65486bb088a 0x1f3404e881d042a 0x4142fb882d00f2 0x10c40a1421580a6))) (q (q (w 0x17dc10a83050102 0x1441681051016 0x14c04e881d0012 0x1eca082c0790f9a) (w 0x9fc14286350242 0x1f3408180530e42 0x240028cef00f2 0x4dc03c87cd0206)) (q (w 0x4863a280530e42 0x12841ac82e30fed 0x22c04083ed07e2 0x1c8440e883b0ee6) (w 0x2af403480b100a6 0x195458e80c71016 0x1f3408281210806 0x33b2045c09d00f2)))) (q (q (q (w 0x15cc14286350d4a 0x2c7406287b30116 0x1e43e681030242 0x982029c0530e42) (w 0xbc3224079845e 0x27601786468117 0x2312063c02f0bcd 0xbc48c4105805e)) (q (w 0x50e0178c428243 0x328210ac02f0a35 0xbc000422f805e 0x87e017821e8003) (w 0x104a163c02f05a1 0xbc1ae42c9805e 0xb56017844a85a3 0x125a08cc02f0231))) (q (q (w 0xbc17a42e3805e 0xa46017829085eb 0x632182c02f0735 0xbc0d0418d805e) (w 0x6865988032805f 0xca187c6190065 0x121400840fb81f6 0x63625b818c8023)) (q (w 0x142176c2ed05ad 0x46c01543119866 0x10bc0f787008057 0xc6e49b80328237) (w 0xca185c30b178d 0x5ec01941ad835a 0x1de03b803282f7 0x2dc4088caf0015))))))) (q (q (q (q (q (q (w 0x1482005c8110e4e 0x2f445f84f50212 0xcc5938131025e 0xd44034823d098a) (w 0xba41b4868b07a6 0x2192005c00b1022 0x66c2cc431f8b2e 0x2c18f87b88647)) (q (w 0x41446882c88017 0xca18fc0b907b2 0x78c019407180e2 0xcbe53c83ac83c7) (w 0xca19bc45d14a5 0xc844fd43478f16 0x9c402282728693 0x1a2448781f284e7))) (q (q (w 0x10cc0e484a70512 0x214c173842f0a8a 0x17aa1a7c7731076 0x1cc3774355818e) (w 0x8a6114803286af 0xd76019807315d1 0x15c21b6c3ef1275 0x6bc63e436f82de)) (q (w 0xdce4e387b2835f 0x88c17fc2ff14dd 0x19dc16182c509fa 0x1cc01942238c66) (w 0xdfe0588a2c80e7 0x2b21c1cb5f0065 0x1c02056c4010462 0x56209ac749026a)))) (q (q (q (w 0x30c51641438286 0x7760ee8032870f 0xe3638181471065 0x32c1c7c0770261) (w 0x117c032849c8197 0x7dc2ca813480cb 0x1ac24e84a108b2 0x246c0c38088826b)) (q (w 0x33403281350802 0x28b2032c12d0186 0x4dc066c00f0106 0x42407c867f0276) (w 0x19649080cb00ca 0x1d940a381450199 0x34c03289210196 0x1b46718764819b))) (q (q (w 0x1c3435180c30256 0x19449080cb019a 0x3e46718934819b 0x248403280cd0212) (w 0x1a7c2cd40658196 0x1c341c386a2819b 0xca06ac0d50257 0x4c43c8813582b6)) (q (w 0x44575415b8256 0x354032815b0186 0x2a2008c12b01a6 0x1e440d940a981e6) (w 0x4ac00880d30196 0x3560a086ea8023 0x102407a805f0159 0x128c204806119ee))))) (q (q (q (q (w 0x17e065846d0f22 0x18625084090111 0x17e030805f04c1 0x1024454801d114d) (w 0x35c0a0806b0106 0x1e44065800f02be 0xc1a00ec05f01a6 0x13c08880a1012e)) (q (w 0x22406188a7025a 0x4403280cb003a 0x168c0af8266803b 0x37c1d080e1006e) (w 0xdf40fb8085078e 0x30c20485950196 0x14ca01bc4090942 0x13e2508a2d080e))) (q (q (w 0x35c09b823b192d 0x28d4065815f02ba 0xddc0bc806b00e6 0x740088037009e) (w 0x31442cf8b5a8023 0xcc2d1806d17c6 0x2192008c01d0022 0x14c33d40138026)) (q (w 0x166c15b8642803b 0x13e02e8032806f 0x4202ec56f0065 0x315c1ae40118d0e) (w 0x12ba02fca470f22 0x1a42030c12d017a 0x2f0c03080f501e6 0xe9c11c813f0e86)))) (q (q (q (w 0x13643cf4061890a 0x184c0194065882a 0x5400b857080d7 0x114023813c802b) (w 0x1164b78032802f 0xca023c1a50065 0x12944c5406d843a 0x21614686348107)) (q (w 0x1e943d4840d0f5d 0x2b655680328143 0x1cea061c2890585 0x8d401940cb88ca) (w 0x38663c853a81bf 0x92207ac1f90065 0x26343f5412b82de 0x2dc32f80818102))) (q (q (w 0xca050c0a10866 0xad41d4415b908e 0x61e0dc82c282f3 0x10e1f783f30085) (w 0x21a41748b8106ce 0x1f243de87c50cd6 0x43c0eb41a58f9a 0x212a087c68f0356)) (q (w 0x21a20d5c7f30bbe 0x20843fd8857063a 0xdcc2f241b390ba 0x18f20dcc54b1252) (w 0x14bc31982e702f2 0x5520fcc54b0c56 0xd9c212421d8cba 0x208442e884f10ae)))))) (q (q (q (q (q (w 0xba419942358ff6 0x2174427836707ba 0x5fa11cc7fb1042 0x2e043fd417f83f6) (w 0x66308801883f7 0x1edc432828d12ed 0xd9c111850a8477 0xd6c22984948447)) (q (w 0x36c1e281da84c3 0x118c08085fb02d2 0x30c356822281b7 0x7ec42e40c38c66) (w 0x12dc25c89e28203 0x76e0ce827082d3 0x25427183390241 0x14bc366828d0a5a))) (q (q (w 0x48414985f08447 0x9e450a8a668243 0x2172133c45d05be 0x193432540138026) (w 0x5bc648866884f3 0x134a129c2530b46 0xa4e359855d069a 0x13ea15ac00b0e05)) (q (w 0x4f2183c19d0a2e 0x15fc13584fb066a 0xa242f886a90d86 0x4f6219890f050e) (w 0x6760ce81c509f5 0x4f40c581850615 0x62e25381ff0392 0xac204ec2f70139)))) (q (q (q (w 0xcdc276899b0992 0x784019407f80fe 0x7dc4d78bde838b 0x596237811f02ca) (w 0x2272065c45d0195 0xca041c2210106 0x12e4269417f82fe 0x65441041e18976)) (q (w 0x2bec255426b909e 0x47c3e942b18856 0xb1217bc6eb0e1e 0x45c3e941ed83da) (w 0x1a9c3de42c58f82 0x7b612c81ec8667 0xc9e28f83271289 0x129c0c5819d03e5))) (q (q (w 0x20dc0fc8858866b 0xcd619a834e866f 0xe2c50e85570b95 0xce62b185670aee) (w 0x53c3b7860b0efd 0x26bc1c2434d8296 0x184415435b893e 0x1f040ca87bc80c3)) (q (w 0xdce230835d8f92 0x9e05d80271939 0x1aba1bbc43f0a59 0xd9c5c082e902d2) (w 0x33a1bec3f307de 0xccc16240cf8212 0xe1e27a8032870b 0x272c05d80b906d9))))) (q (q (q (q (w 0x1f4c1ae83610d76 0x100c33187bd058a 0x10cc4878393190e 0xd86593868e858b) (w 0x2408483290875 0xca65f880328013 0x234419080150439 0x333c5c083f3063e)) (q (w 0x19ac19982e910d2 0x19543e287c90f9a 0x1b1c16684030cf2 0xdf433440158866) (w 0x195427880b500ae 0x19e41b3852f0d5a 0x13d41b040b58806 0xdf42ef421d8066))) (q (q (w 0x195417486010e42 0x1ab420186790cc6 0x17c2ff43218a5e 0xa543a24117822e) (w 0x2e04199856b10be 0x19e43398b470a5a 0x1b342a185f90806 0x7540e843618a5e)) (q (w 0xda422b41d18bba 0x1f4c37587310f7a 0xdb6073833a83ab 0xd7219cc20b0671) (w 0x33321cac70f016e 0xe5e5f88b29164e 0x1f44432855b1041 0x8c445c82328737)))) (q (q (q (w 0xe5c01941b18362 0x1d603a80328463 0xca0ecc1d90065 0x25c4019423392e6) (w 0xe764f88032872f 0xca1d0cb6d0065 0x2df401943a797d2 0xeb65a080328753)) (q (w 0xca188c3110065 0x2e7c01943af93ea 0xefe5dc8032877b 0xca003c0070065) (w 0x3084019417782ee 0x7d60fa8032878b 0xca1e3c7930065 0x2ac401943c99576))) (q (q (w 0xf3630480328797 0xca1e7c48d0065 0x116c019422d845a 0x74e0e9803287bb) (w 0xca0ebc1d70065 0x48c019410d821a 0x81610280328247 0xca015c02b0065)) (q (w 0xab4019405180a2 0x6be0d78032855b 0xca087c10f0065 0x44180403386ae) (w 0xbbc05f8ba08603 0x4c4058809912ea 0xc041e98069025e 0x2ca45e1863086af)))))))) (q (q (q (q (q (q (q (w 0xdb409643e1997e 0x30c43328c2e87c7 0x5d4069875487d7 0x1de409743fb8cca) (w 0x2e9c2d243ff825a 0x32fc5e18ccc8803 0x7940e244059652 0x189c58081c902de)) (q (w 0x1cc38044078a86 0x104e0e4840703de 0x124c14484db0429 0x83e0bc842f041e) (w 0x1a7429683b90826 0xd9c427884309e2 0x1ab442e88310ff6 0x10562a185f90a5e))) (q (q (w 0xc5c16480b90209 0x2c1c410823904d6 0x23443482e9062a 0x195433184150602) (w 0x14bc1b384030cee 0x210c3fd885d109e 0x16c43e888310ef6 0x36c0ec8132820b)) (q (w 0x1f44299827701ce 0xe1c0cd85030442 0x8f428c810512aa 0x100c32a835681b7) (w 0x8e609a8974820b 0x4c45d380bf0f09 0x1c04039805f0d4a 0x71c10a405f8e92)))) (q (q (q (w 0xd0c08d84db038f 0x17c03d81ef0b06 0x14b435680b50772 0xd9c278852f0d3a) (w 0x16c442e88310ff6 0xd9c082884f01b6 0x20c43fd885d109e 0x8e202fc23d070e)) (q (w 0x89433280f102ea 0xd4203dc14500de 0xda4241852d0086 0x10842a4817f0e02) (w 0x100c32a82e91086 0xd641bb895c8087 0x10c110808307ca 0x147c27884330d8e))) (q (q (w 0x213c03d87fb05d2 0xe1c02b80351062 0x10e02f80db047a 0x7f202fc285085d) (w 0x20c42fa811b080a 0x20e432828d10ba 0x333c0348a3d0439 0xc0409f87490ff6)) (q (w 0x18cc32a86f10106 0x213c2978403051a 0x1f44418885d10ca 0x7fa041c043047a) (w 0xe1c03d40b5851a 0x3c60ba86a281b7 0x41633282250eca 0xc0a05ac0b510c9))))) (q (q (q (q (w 0x219442184f103f2 0x1f44418808301b6 0x50a0bfc23d0086 0x120c22281e706e2) (w 0x3f410e421585ce 0x88c21f81fd18da 0x20c4278823d03f2 0xfbc1f988651086)) (q (w 0x1cc2f440fd9062 0x8543a488210e02 0x210c3bd86510d76 0x96412b80fd03fb) (w 0x36c0bf80b5127a 0x1f444188083047a 0x1baa021c04310ca 0x93c10c4083846e))) (q (q (w 0xac205ac09f0362 0x6fc0d140db8646 0x38c18683bc81fb 0x229c20480790b8e) (w 0x140c12a893d0a66 0x1e642e823d0826 0x190423881f70e01 0x7243a4828503de)) (q (w 0x14bc31985c103fe 0x5fe51885e281c7 0x8743fd8701017a 0x24c4071893d023e) (w 0xe1c42e884f00f2 0x248c1e94079847a 0x1fec1f6835905de 0xc04046809f0c82)))) (q (q (q (w 0x213c3e8804300f2 0x87203cc4030caa 0x46c0cf8a2d017a 0x68e146885d047a) (w 0x1a9404c83a90d1d 0x7940f78701145a 0x4b4079804c8363 0x24f410e80bd145a)) (q (w 0xe1c0d181b10d56 0x14bc319885d047a 0x1e63e8807910ca 0x67c1f28c3b0325) (w 0x72c14582210b36 0x2d4046874900fe 0x10c278823d18f6 0x2d603c85350fa2))) (q (q (w 0x72c60280db1041 0x1b34339824f0542 0x8f42978403033e 0x1f438040db851a) (w 0xfe41ac838107a6 0x13203ec30103ca 0x24f411280f3849e 0x18cc32a807d0d56)) (q (w 0x36c3fd852f0806 0x1f4402180b510ca 0x1654021c079109e 0x1f618f819480f3) (w 0x1bac0b7837f0491 0x7240f281ef038a 0x2e0205ac5430c4e 0x19ac0d2833300fa)))))) (q (q (q (q (q (w 0x1f143e487cd0f7a 0x195429786770ea6 0xca03ec4030cc6 0x101c0f7895309ba) (w 0x189c0e48c191602 0xce20186550a86 0x198409682cf1581 0x1a42f1863081b7)) (q (w 0x2f44ba83830eb2 0x132a06dc66501b6 0xfb41ec83d700ca 0x90451685ff0906) (w 0x95421986c70162 0x18840bc842e80cb 0x64e2a185f90fde 0x19dc032819506f9))) (q (q (w 0x198c32a852f0d5a 0x30a032c5df0806 0x5a403282cd02f2 0xe1c27880db0326) (w 0x17e429786ad12ca 0x82c21986c70a86 0x8f42ca80350066 0x108c0aa40658762)) (q (w 0xba44348321063e 0x1c441b385df1702 0x19438e87190e0e 0xec4278803304b6) (w 0x19dc11e8595006a 0xce20186550a5e 0x1804032c6650e41 0xcc02986a10cf6)))) (q (q (q (w 0xec41c384f100fa 0x198c11e8595006a 0x1c5a019c0430806 0xe1c0b381a901b6) (w 0x10bc06d831280fb 0x1f412d81790e2e 0xcc3e18825105a 0x150c31986270bf2)) (q (w 0x25941c384f10a5e 0x10c2ca80350762 0x28b43514033847a 0x8e402980bd01b6) (w 0x193c349407d8cca 0x189c03e806f05e2 0xec44b283870a86 0x8f40218595006a))) (q (q (w 0x12d42b140338066 0x1cc375407d8976 0x2d60e480b503de 0x1274151850d0879) (w 0xbdc38783430832 0x1ef41c380b504b6 0x146401985b10f9a 0x8f4021852f0d5a)) (q (w 0x1b8406d86e282d3 0x101c0f780b700e6 0x14640e48c190b82 0x150c313852f0c66) (w 0xd0a0d1c23d070e 0x64c3718a0b0a1a 0x47c15180db08d6 0x1ab428c8419093a))))) (q (q (q (q (w 0xa2c11e83870a5e 0x1f40d18179085e 0x17e4219890f0416 0x173a06dc4f10a86) (w 0x1c1404f846f0b52 0x10bc142828b01b6 0x13c40d1825b02f2 0x82c03e85430bf2)) (q (w 0x19206dc433121e 0x7403b840704b6 0xd40b480db070e 0xcc021823d00f2) (w 0xd0c0be808280cb 0xc54282850d0a46 0x1f343de82e906a2 0x6d41ac83010f92))) (q (q (w 0x124c286850680f3 0x166c13b82b90336 0x3064058812d01ce 0x20e31383590a32) (w 0x9cc13880fd0925 0xadc12c825702f2 0x17e41ac84f10106 0x272409140838416)) (q (w 0x20c00e807701b7 0x1e4105807d070e 0x10cc3568655121e 0x6d429785430806) (w 0x10c11e851900ca 0xce02183b10066 0x96c38782310709 0xcc3e187cd016a)))) (q (q (q (w 0x7bc039870280cb 0x83c03cc1c9080e 0xd9c2ef8b810772 0x20cc428885f0ffa) (w 0x17e4487807d03f2 0x150c21986770d5a 0x82c01984f10a5e 0xe2c21a406580ca)) (q (w 0x1bac46086a481fb 0x1a4c19681470cca 0x39c09141478f86 0x22fc0398a3c8247) (w 0x5a6332838d0e96 0x4b40c9c0bd0269 0x166c0cd80e70796 0x19940b4828d11a6))) (q (q (w 0x8f409f814500de 0x64c1f4413f8416 0x516352812d025e 0x20cc146859b01ce) (w 0x8f41c38147027e 0x2332032c0650066 0x106424e8231191e 0x2d412d870f027f)) (q (w 0x146401980430f9a 0x2d611e838700ca 0x1e412d813f0e4d 0x243c03e81f910be) (w 0xe1c05a820b0866 0xcc02184f1047a 0x26a03cc0650a32 0xdb205ac2310072))))))) (q (q (q (q (q (q (w 0x106424e812d087e 0x1f041b983950162 0x1f3426a8663016a 0x10c03280330fa6) (w 0x33b205ac0790602 0x1274041845903ee 0x15a40be82eb0462 0x1994676413f8022)) (q (w 0xa7c1068083003a 0x1b42041c23d070e 0x252c0968089032a 0x39c6428cc70d4a) (w 0x198c180869f0b36 0x4fc04181698806 0x10cc356890f00fa 0x2d4105852f0a86))) (q (q (w 0x10c11e8079070e 0x10c1d880650066 0xa142c48b8e8067 0x17ec138850104c6) (w 0x147c4aa81a70336 0x175c589406594f6 0x147c45181a7062a 0x28b40ea407994f6)) (q (w 0x2f43aa40838cc2 0x1c3c03c8083017e 0x100c32a86630c02 0x1f0c3e487bd05d2) (w 0x165401a83870a32 0x20e11e80330086 0x243c03e81f90ff9 0x1c9a05ac20b0866)))) (q (q (q (w 0x2f6c3818601044a 0x7e441988510016 0x243c032807d016a 0x100c21985f90cc6) (w 0xd428c84f10a86 0x20c105823d0b2a 0x18a005c0330086 0x1f143e187c1058a)) (q (w 0x2c1108043047a 0x17c2041c0330a32 0x15b4580828902e2 0x18cc182825b0c6a) (w 0x1f42a186270a5e 0x4fe1058433121e 0x1c9c11285950569 0x20cc4288823027e))) (q (q (w 0x243c03e81f90efe 0x2d61058433016a 0x5c633281750c61 0x2c11080b50105) (w 0xcc28c804309e2 0x1bc12d81668017 0x150c313807b020a 0xe1c0058301047a)) (q (w 0x10c1d88033047a 0x19603282208017 0xf8a037c0790441 0xe54058824f18ee) (w 0x1f4c15587c106ba 0x165401a82e900de 0xcc11e87c90f7a 0x198c32a85190016))))) (q (q (q (q (w 0x166a037c0430806 0xaac176869f01a2 0x82c03e806503f2 0x10cc2fc890f00de) (w 0x2c02184f10a86 0x10c1d880330a32 0x89401e8b6880cb 0x2ddc1e380b10832)) (q (w 0xb5c110835d072a 0x10c01982ab05da 0x146403283010016 0x8f41c3816880df) (w 0x884201866300de 0x2c03285190556 0x2c17680430066 0x10c1d880330086))) (q (q (w 0x6140a480188017 0x7245808289050e 0x1f42a1862703fe 0x661058433121e) (w 0x95c0bc877b030d 0x1f40fc801904b2 0x10cc31985f9121e 0x1f44105852f0a86)) (q (w 0xce00584c509e2 0x1b9c03981230d49 0x1e12021c033028e 0x196058894b071e) (w 0x92c0aa801b045d 0x5b43408065006e 0x1dec4108393193a 0xc0426284f10072)))) (q (q (q (w 0x10cc48785430c4e 0x39c352401b8416 0x234026823b00cb 0x8f42a185f90036) (w 0x1f4402180330016 0x2c2c04c81108037 0x440448a2d0d4a 0x19940ba88be8067)) (q (w 0x21ec347404381a6 0x34c332878500df 0x4b41c782fc80f3 0x1ee06980b1016e) (w 0x20e3a5813b0e05 0xafa04cc6230e71 0x2d631d822903ca 0x164c00d833d0015))) (q (q (w 0x27840a1400b8016 0x1ef400a80628037 0x1f0c00587cb047a 0x243c19c40158fa2) (w 0x40441840d18866 0x213c25380d1087e 0x54297867710ae 0xdf403141058016)) (q (w 0x214c3fa884909fa 0x14bc35686771056 0x50e21084030caa 0x15fc1eb82271831) (w 0x22c2ca86c1006a 0x14b4222833105f6 0x158c06883b7087e 0x150c313823d0ace)))))) (q (q (q (q (q (w 0x82c03e854b0d32 0x59e2d88433121e 0x7bc38e83e10df1 0x643f980c304b6) (w 0x59c0a784a71096 0x95c32c414f8a5e 0x119406581a9057a 0x1d8c416857901a2)) (q (w 0x8f40828143029e 0x82c03e852f0c66 0x16c40058433121e 0xa1c1aa40cb802a) (w 0x5240b9808f03d2 0x2c0460c81c903fe 0x82c03e85430c4e 0x18cc0f68433121e))) (q (q (w 0xb94055408f8a5e 0x23c12d8821058e 0x1fec27e83670692 0xedc03e852f0cee) (w 0x10cc48785630ace 0x152c34c83250416 0x217411a884f094e 0x20c429786770202)) (q (w 0x5d434840d190ae 0x1c7c3a180d30cca 0x212440d813f043e 0x20ac3b788530fea) (w 0x10cc487820b00fa 0x243c2ca8574820b 0x22c36041438866 0x95c01a857f07e6)))) (q (q (q (w 0xd24192808f0b2a 0xedc0a184fd1702 0x8f425385670ac6 0x152c34c852f0cee) (w 0x10cc487820b00fa 0x2ac220809c8117 0xd9c5c089070886 0x1fcc061881904ae)) (q (w 0x22c3b580190356 0x82c03e852f0cee 0x22e0828433121e 0x1b1c3b983351095) (w 0x82c03e854b0d32 0x18a04ec433121e 0x22c41488131372 0x32c0688105013a))) (q (q (w 0x10cc487823d0b62 0x18e00a820b0016 0x22e07380f90199 0x159c18a843f086d) (w 0x4e00580128197 0x14bc33b8bc51701 0x243c25385670716 0x6a066c20b0866)) (q (w 0xc1c28785f50af6 0x129c2b180cd0ffa 0x1f42a586990d5a 0x7b4219890f0416) (w 0xbfa00dc52f0c66 0x30c12b853d03d2 0x640d587f310a2 0x14bc356834d0036))))) (q (q (q (q (w 0xbec464401b866e 0x21f40f880c705c6 0x17ac2f883b70122 0xd242cd825704b2) (w 0x67413085670ac6 0x1fdc253828d0c7a 0x1dcc425885f069e 0x14bc33b86330036)) (q (w 0x152c34c84030caa 0xcdc219890f00fa 0x2c031820b0116 0x32c04a401b802a) (w 0x3fc41985790722 0x10cc487808b0036 0x82c005854b0d32 0x1c9a00dc063002a))) (q (q (w 0x208c1b0813f0086 0x2c19b88510ffa 0x31fc032859a8123 0x2442a8828d0bea) (w 0xcdc29786ad069a 0x5400580630036 0x207408b83608123 0x2440dc885f0fee)) (q (w 0x18c00d8337047a 0xcdc30d80150016 0x1a6400a80630036 0xf0a00ac00b0a96) (w 0xca45ba81350246 0x17fc205401b8022 0x15d406d806900e6 0x10cc48784030caa)))) (q (q (q (w 0x51c00d820b0022 0x99a00ac00b002a 0x6f200dc0150016 0x7a430a40638532) (w 0x18c0ff842f04ae 0x1f4c0b189d70092 0x1f2c3e681ed0036 0x18cc3e287c90e5e)) (q (w 0x2c2a586990a5e 0x214424c86f880c7 0x25619489108123 0x24425385670716) (w 0x82c04586a5066e 0x2c00d8433121e 0xcbc04a40c380c6 0x30c029885d0b2a))) (q (q (w 0x18c00d808b0d4a 0x175200dc0150016 0xd4c21f853900be 0xbc00b80411726) (w 0x158c1db83990aee 0x100c33986550ace 0x143430b8433121e 0xc7427c85110a26)) (q (w 0xb42017c54b0d32 0x2e4c2168353076a 0x18542f880170082 0x13e4289802f040e) (w 0x19543de8617063a 0x152c34c84030ce6 0x1cbc3e487c50ea6 0x7b400d87c10f96))))))))) (q (q (q (q (q (q (q (q (w 0x2c29786330f9a 0x1f4c0ef87bc802f 0x1f2c3e687c1002e 0x2c2a586990f92) (w 0x2c42b40178036 0x1274179816a805f 0x2ec1f683bb005a 0x2bdc20680b70172)) (q (w 0xd417481950726 0x212440d802f0b2a 0x195411e876f0fea 0x121420186730cc6) (w 0x10cc487820b00fa 0x1afc2bf402f8016 0x18cc0f6807d0c1a 0x10cc48784a70a5e))) (q (q (w 0x10614482870416 0x52c3af86170ead 0x17e4093859a80bf 0x104031c20b0a86) (w 0x152c34c884f00be 0x1b3c26c88b68083 0xba404784c704aa 0xd42ba89b90692)) (q (w 0x159c2b185770b2a 0x243c363823d094e 0x82c2a586990866 0x23dc21f854680bf) (w 0x1c7401a8419093a 0x1fcc40c825b0b2a 0xbc020805f0032 0x6c00b85b1047a)))) (q (q (q (w 0x214a017c00b002a 0x2c2d8802f013a 0x19402a402f802e 0xd442888190122) (w 0x8f4009859500be 0xbc00d8337002a 0x217200bc0170016 0x6c00b81b90b2a)) (q (w 0x195a00bc00b047a 0x1ef417489b90486 0x1f243e587c106e6 0xdac3b4401b8016) (w 0x1cc017c40b0ce2 0x1062ba80db00d2 0x99c0dc801b0416 0x243c2018655047a))) (q (q (w 0x4400a800b0866 0x26a02ac0170602 0xd0c37582e1053e 0x143c3e8801b0f7a) (w 0x1ab43e587cd0fa6 0x2c219890f0a5e 0x15400b8301002a 0x21242f186fa802b)) (q (w 0x178c381405f8fea 0x17c14888510ffa 0x30641a682bb04ae 0x1a403b80b1003a) (w 0x22c06d86a5025a 0x1f42a186270652 0x54219890f0416 0x2c00b830100aa))))) (q (q (q (q (w 0x7402081b8803b 0x4418080150416 0x100c32a823d002e 0x560058433121e) (w 0x1d2200bc7d10b26 0x18c49e828b00f2 0x164c00ec4c50032 0x200bc015002e)) (q (w 0xf7c535803f0172 0x12741ac83ed09d6 0x109c21f8115093e 0x1f0418e839314aa) (w 0x1f2c0a382670f7a 0x198c32a83010ea6 0x600584030ce6 0x1cc09a80f107d1))) (q (q (w 0x2e427b8026807f 0x9dc01b8a550092 0x321c64e84030ce6 0x10cc48783010726) (w 0x252c03780e0804f 0x8f4410802701ce 0x99c2c980278416 0x36c03b8075007e)) (q (w 0x54262800b0002 0xfc06d4001802e 0x4a01bc147002f 0x600a85930002) (w 0x1063e880158762 0x1f42024c3bb0af9 0x4ac11940558762 0x8f4181405f8162)))) (q (q (q (w 0x3f40aa40658002 0x21a421f831f062a 0x6cc080836705d2 0x1dec418869d0ff6) (w 0x19dc0328843109e 0x2c20186550a5e 0x17a411a406590ba 0x2c01f808d1062)) (q (w 0x419e80650602 0x4ba032c013002a 0x2c01f813100be 0x41d8806480bf) (w 0xfcc1f7812080cb 0x1db433f406f8592 0x2ca4194800f0cf6 0x3e3328039023e))) (q (q (w 0x22e1a580a90d1d 0x27c320846f0322 0x236032866501a6 0x47c42e888d0235) (w 0x2360328041011a 0x23463c80e310b9 0x19411e80010082 0xa34432408d802a)) (q (w 0xec40468012811f 0x299c019408d8002 0x24608f816503ee 0x1904069808b06b5) (w 0x1d0a045c66508de 0x1bba04ac6fb0276 0x1d0204dc6f9084a 0x26c09d8735084a)))))) (q (q (q (q (q (w 0x5ac24f409b8602 0x26c1ac88a5013b 0x3c0458099012a 0x9b4631400f867a) (w 0x24400780110112 0x19400a85410082 0x8f4046800b0002 0x1c0c0a08726801f)) (q (w 0x3e0078012802b 0x3a009c0430105 0x642000c0010762 0x3e11f83f906ea) (w 0x1060b781e500a1 0x213c25381f30315 0x18c14488570ef6 0x1a6436385b10a6a))) (q (q (w 0x10cc487807d0a96 0x400587d10416 0x1f4400b8043803a 0x10e02187d080cb) (w 0x11fc04a83590c81 0x9c26284a70aea 0x1d40398821193a 0x1954487806900ee)) (q (w 0x82c201843301b6 0x10c16f83010022 0x400587d100ca 0x180403c8724804f) (w 0x20c442787fb05d2 0xd419e84030cc6 0x10e013823d00ae 0x120c22884550319)))) (q (q (q (w 0x5bc1b484cb0a5a 0x7fc02882250e02 0x18cc36381e50de2 0x10cc17489790516) (w 0x213c3fd87490a5e 0x2c3e880431062 0xd419e80310a6a 0x9c11e800100ae)) (q (w 0x4bc5ae84ce8087 0x10c19e803f0262 0x4018800b047a 0x1ec3414043804e) (w 0x24f2032c24f013e 0xaf42e081e5001e 0x1fec17480650e92 0x18cc33187d1109e))) (q (q (w 0x15c01a852f0806 0x8f40218027067a 0xd6404e400f8002 0x26461d80950136) (w 0x2c11e8033023e 0x192019c00105be 0xcc42787fb05d2 0xc0419e84030cc6)) (q (w 0x40138043001e 0x1efc06a870e801f 0xbda013c46f049e 0x9c39881370276) (w 0x81c15240278b62 0x5bc0c082450306 0x7940e080510622 0x2c11e81ff0392))))) (q (q (q (q (w 0x1f143a980310b62 0x10e2a186270002 0xfec387825b0762 0x3c2c98113001e) (w 0xbe453f84de80cb 0x60432b8bc70306 0x794028831102de 0x7fc0e4829b052e)) (q (w 0x1f143a980310a6a 0x10cc36387c90f96 0x4007800b0762 0x79c3754079847a) (w 0x1c3c14d8225085e 0x1cbc03c825b03e6 0x10cc363890f0762 0x16c429a800b0f92))) (q (q (w 0x43e28753001e 0x3c2c980650e62 0x20e0ed81f280cb 0x2c58080410391) (w 0x42a186270062 0xd44fc83ca8083 0x165433281b706d2 0x1d0c37d80d30fea)) (q (w 0x5e438f8979044a 0x2c11e882b1092 0x19542a185f90062 0x243c105807d0806) (w 0x96c000800f0866 0x129c09e80828117 0x1a6436385430bf2 0x243c105807d0a96)))) (q (q (q (w 0x5c2041c2590866 0x2ec125408d81a6 0x17ac0b780c71256 0x7940f380e900a2) (w 0x23fc15e897704e6 0x89437c808d0e82 0x14d400580830e3a 0x17e431380310b62)) (q (w 0x243c105807d0a86 0x96c12b80010866 0xe7a018c04104b2 0x1dac2b8824b0b2a) (w 0x22c0188149190e 0x189c11e820b0082 0x194219890f0a86 0x164c00783b1001e))) (q (q (w 0x1e40214065801e 0x10bc14d87308087 0xbdc38781e7049e 0x1f24021825b03e6) (w 0x2c3a987c50e5e 0x1942d880010a6a 0x10e219890f0d8e 0x93c13240418082)) (q (w 0x17e40bc871f085e 0x243c105807d0a86 0x92a03cc25b0866 0x321c3b5857107b6) (w 0xd403c80310292 0x194000823d0b2a 0x10cc48785430c4e 0x3c021820b0082))))))) (q (q (q (q (q (q (w 0x164c00783b10016 0x1060a38031801e 0x5e02080170061 0xcc05a846f12b1) (w 0x82c2ed85770a86 0x5c16f8301004e 0x10600580310002 0x1a432083590815)) (q (w 0x2c0f180330aea 0x5bc0cd84030caa 0x17e4138894b0496 0x10415b859b01ce) (w 0x10cc48780270416 0x400b801105be 0xec401885430c4e 0x3e0078593001e))) (q (q (w 0x5e169829d0125 0x1f44013c08f00c5 0x18b42a94031801e 0x66c324850d0b72) (w 0x7240f28bb702b6 0x14bc33b86330582 0x8941fd81d48067 0x1f4c019825b0e1e)) (q (w 0x8f43e587c30f92 0x4018800b001e 0x1dfc04188508067 0x66c5db815a8083) (w 0x10417388d303ca 0x643bf818a8083 0x1a6429786330c7a 0x243c105807d0a96)))) (q (q (q (w 0xcdc00cc0410866 0x14d411e80330416 0xc4005800f0002 0xf440724031806e) (w 0x89433285c708ee 0x2edc20c849d0542 0x18d412a81e50e1e 0xbb434f81ff085e)) (q (w 0x2c00780310fa2 0x3c01340338002 0xcc10583370032 0x2c0078535047a) (w 0xaac3e840198002 0x6418080010036 0x6e0188433121e 0x64008823d0a05))) (q (q (w 0x4e0098014804f 0x415582ed02d1 0x6406d80750062 0x56013801b001e) (w 0x3c432401980aa 0x15c03780348037 0x1afc02484e308a6 0x7f438081e70c1a)) (q (w 0x1bc412b8259044a 0xb9c31e877b1062 0x215c00d828d03c2 0x18cc00a8001047a) (w 0x64005852f0d9a 0x6a013c0150762 0x208200dc0150762 0x93c1508749052a))))) (q (q (q (q (w 0x400588570e4a 0x9c00d80850762 0x17e429786cd002a 0x6420186730a86) (w 0x1b9a00dc1470033 0x9e02f893d044a 0xa413a819b0795 0x4c415b80e70466)) (q (w 0x8f401f805f025e 0x2c2a185f90c4e 0xfe200dc01b0032 0x4c018c38115de) (w 0xf041018abe8027 0x1ec24e853b1882 0xdec11e824f039a 0x262019c3f901b2))) (q (q (w 0x31e401940378136 0x36416e8037049e 0x8f41fc835906f6 0xc442b83010022) (w 0x1aac079893c8023 0x18cc018801103ca 0x2c00a87d10a5e 0x3c00c801b0026)) (q (w 0x2e00a83b10002 0x2c3e8801d0679 0x460138000801f 0x1340a0824f0e49) (w 0x189c00880310e02 0x164c00780010a86 0x46424740018016 0x170422380eb0a12)))) (q (q (q (w 0x19e4303828b12f2 0x1d2429786330806 0x210c3bd88210f0a 0x4342400b8046) (w 0xb9c0e3842e801f 0x28b438081ef014e 0x1f441f783f30182 0x7ec3fd85df174e)) (q (w 0x19a429786770d5a 0x46278800f0b46 0xc0bd80770635 0x2172009c5a10766) (w 0x4600780130022 0x44009c597001d 0x1eaa00ac8310023 0x4400a80010b2e))) (q (q (w 0x562d1800e8023 0x6c4380832b0e91 0x1f4400880090072 0x219200cc00f0b46) (w 0x6413387010932 0x1a3a008c0110fa2 0x1a9406480c50212 0x460078011145a)) (q (w 0x28b43fd817f0e01 0x9ac3fd4019909e 0x19a400c80b10037 0x442018663002a) (w 0x1d62008c01310ba 0x3a00ac761032a 0x3a008c0110836 0x4600880198b42)))))) (q (q (q (q (q (w 0x28b41d3825101dd 0x944119401d80e6 0x28b43528073003a 0x13200ec0010d0a) (w 0x1a3a013cb450f0a 0x2245ee803381a6 0x443428347004e 0x46009801d0002)) (q (w 0x2e9200ec0010f6d 0x1cc57781c502f6 0x2c3e840278022 0x5ec013800b9062) (w 0x1cc57781c5003a 0x9bc099401d8022 0x76452f8501000e 0x228c4aa81af064e))) (q (q (w 0x44346851f0442 0x19dc23d8830804f 0x19943c240378a5e 0xdc66a4041968a) (w 0x170a01bc00f0082 0x20c40e880f91296 0x3c2d18669174e 0x16744184037806e)) (q (w 0xde01b852f0cee 0x740078519004e 0xca45ea868e804f 0x78a020c00f068e) (w 0xc0bd8077036e 0x4434680410016 0x7401b8027001e 0x44018800b8032)))) (q (q (q (w 0x215c1b780508033 0x213c008807f0d1a 0xa4c1af83d2803b 0x314099825300d2) (w 0x1acc34788eb0406 0x14d427883470012 0x1dec42184210022 0x1f4429786cd0ff6)) (q (w 0x1a2432985430bf2 0xf4a004c6690a8a 0x15c4502895306ca 0x21940048857094e) (w 0x19a41748695003a 0x9742d1884f0be2 0x7940f581e704aa 0x7fc2d086530d12))) (q (q (w 0x210c29a85450656 0x6438087fb0ef6 0xe43a4828b0e4a 0x2c00882a1001e) (w 0xd1c01940098fa2 0xf424e400b97ba 0x30ec1fc80d90822 0xd9416a401d8182)) (q (w 0x56442b840f05ea 0x7940c482210962 0x17041cd819b0376 0x19cc104858b0656) (w 0x1d2431986cd0bf2 0x14bc2a184030396 0x3c28c884f0016 0x1dec42187d10022))))) (q (q (q (q (w 0x1c0400488210ff6 0x2600785a10032 0xe0c12781410e11 0x2f7406989750472) (w 0x434283470022 0x25d409d83828017 0xd1c1948bd50cfe 0x2c1a080108033)) (q (w 0x25c12f80dc804f 0x140408880ed0076 0xcfc00e8075138a 0x2240608b451876) (w 0x2c00c80270062 0x243428011068e 0x1c72000c0130002 0x263888715032a))) (q (q (w 0x2e20186630101 0x106a008c0310111 0x9a4000c00f0002 0x1742568910801f) (w 0x4e0008a9f0506 0x200cc2110001 0xa9c000401d8426 0xce0d68000804f)) (q (w 0x201bc4310001 0x41c00040398216 0xf607b80008077 0x2020c1030001) (w 0xa04000404384fa 0x13613f80008093 0x2028c2830001 0xaa40004047808e)))) (q (q (q (w 0x15e13d800080ab 0x202fc8df0001 0x23f4000406391c6 0x1be470800080cb) (w 0x203ccacf0001 0x2d0c000405d80ba 0x1f60078b4c80f7 0x203fc3a10001)) (q (w 0x114000408186f2 0x20e5c48000808b 0x2042ca070001 0xebc000408b9836) (w 0x3e00782a4811b 0x2047c3bf0001 0x187c0004091955e 0x1b603680008127))) (q (q (w 0x204ac0ad0001 0x13c00040978612 0x2663378000809f 0x204dc61d0001) (w 0xf34000409d8bb2 0x29e1e78000813f 0x2054c22d0001 0x74c00040ad87ba)) (q (w 0x3060eb8000816b 0x2061ca9f0001 0x47400040c5821a 0x32e5928000818f) (w 0x2066cce10001 0x68400040d181f6 0x3560b0800081a7 0x206dc30f0001)))))))) (q (q (q (q (q (q (w 0x1a1c0004087810e 0xae015800081bb 0x2070cb1d0001 0xab400040e39992) (w 0x37e06f800081cb 0x1a000c10f0001 0x63c3744007872e 0x11400340e98f66)) (q (w 0xd142b040078186 0x13a464c854f156e 0x1654045800d0a02 0x2d92022c04d0762) (w 0x185c3d240eb8b7e 0x1fa077c7af0f52 0x3ac02140f1929e 0x17403f407980f2))) (q (q (w 0x32c4325405d81e2 0x17628c805c81d7 0x232079c2030099 0x140a006c00d00aa) (w 0x1dc06f405581ba 0x2046c387013e 0xe406e8ba713fa 0x1dc0a980ca8003)) (q (w 0x10e40378a190922 0x11142e1843f0162 0xd401c83630002 0x15401c808d01ba) (w 0x2dd409a40019062 0xe40468001025e 0x323c2e9400180aa 0x11e4600852507fa)))) (q (q (q (w 0x7604c8043003a 0xf5434484cd109d 0x219435d85bb0a8a 0x7435888311042) (w 0x1dc040804f02de 0xe7407884a502ae 0x234073803d0082 0x37401a8033070e)) (q (w 0x13200ec00100aa 0x31e41f38203055e 0x10e03b89fd0266 0xd9c286819700a5) (w 0x20843fd83590166 0x22c006812510ae 0x10c01b80d301a2 0x66c00e800100aa))) (q (q (w 0x13e34280c11226 0x1fec3a484471725 0x39c01e882110ae 0x42018673009e) (w 0x34a00ec831003a 0x3043788133017a 0x10c06d8285018a 0x10e297863300aa)) (q (w 0x1ac45e18ba70889 0x10c01e809108f6 0x14bc33b80350d0a 0x20c406e8001003a) (w 0x1994066807c803b 0x31c01f870d025e 0x10e0a2801c807f 0x1d62027c0ad01c9))))) (q (q (q (q (w 0x39c04980630c52 0x1002037c0410076 0x1bc33280290792 0x3742018673014a) (w 0x4c401e86b101ce 0x4c4027806100e6 0xec02083eb00e6 0xfc0008043007a)) (q (w 0x4ca000c831003a 0x8c00ec0c900ee 0x1041a3868e8047 0x441880230076) (w 0x25c4f9809c8003 0xe4011c033011a 0x4c5ba80d28053 0x4ba01fc0290072))) (q (q (w 0x34c06540438072 0x1d448880370756 0xa401c803f0086 0x141e183b0806f) (w 0xdc01c800301ba 0x282001c0010052 0x54318400587ea 0x2f406983cb00ea)) (q (w 0x1409680b10012 0x3742018663006a 0x5600083b10006 0xec4002c0050011) (w 0x1dc4fe81330162 0x420180150cc6 0x5600180dd006a 0x39c0318c2b0251)))) (q (q (q (w 0xa6020803b007a 0x143419d82791035 0xde0328083087e 0xe3c05880bf0009) (w 0x100c33980290cc6 0x37401a8003002a 0xb2002c0010762 0x2dc05c82fb015e)) (q (w 0x151c32a86730176 0x100c2bc81550156 0x1741c9840d1056 0x204c3b188250f56) (w 0xec441487ed05d2 0x37401a8003000a 0x600085970002 0xe0428489019d))) (q (q (w 0x2a40538487010d 0x940ee81cf03ea 0x30c1658003013e 0xcc06f8097012a) (w 0x14c410040038002 0x3bc3d8400581b2 0x34c038821a802b 0xa140794025808e)) (q (w 0x16ac2d480168053 0x178c33d401782fa 0x1dc1c187590c62 0xca40978b7500d2) (w 0x85c01a402d8072 0xe4001802c8067 0xfe06e803500aa 0xa841b180dd07fd)))))) (q (q (q (w 0x1540018001007e 0x2b409840038072 0x10401fc15700ee 0x1541c3808d00fe) (w 0x1a42f140038006 0xe0c3ac86310cf6 0x17c332806b025e 0x13414282c08087)) (q (w 0xcc3db82470406 0x18ec313804318f2 0xce06e80350a86 0x17c332806b0d1d) (w 0x1b403b8176809f 0x13c0cf405d81b6 0x154019805d050a 0x2e4c50184248067))) (q (q (w 0x18c34887590c62 0x37401a80010cca 0x13e020803b01ce 0xe3c1d481e50b4d) (w 0x13c34785430c76 0xec00184030ce6 0x13a001c0330082 0x93c07640338d92)) (w 0x10c1d6815d01ae 0x1a9406e803500be 0x1ac09780770002 0x156062812e809f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1884384),(1,136354878373920),(2,623994626214553095130647494828),(3,11409768590),(4,846820508149292975717028659222),(5,8486484121852985401366),(6,139100301885587),(7,307039355139001662269479469084),(8,1085491215724642337),(9,8634062614881432191091),(10,896339319089546933522122850346),(11,1139547611097473241),(12,12148170899),(13,103372308198059123155853334),(14,12282183815),(16,1139540460714762354),(17,129208052793498),(18,98967523311761),(19,16980091061),(20,10335264819),(21,1117019713396113523),(22,1080992568866201687),(23,276897381699053497761763306008533316047864030399184910),(24,16175079569),(25,1053968768856973465),(26,14362787926),(27,42041886266114733410299901874947833882),(28,1794203),(29,1269899),(30,1286299),(31,129207851171978),(32,1269907),(33,1080990364742131799),(34,42041886283447102923147974728899313811),(35,1417387),(36,12617859226),(37,1139532211961094177),(38,12617924762),(39,1035927980189360161),(40,11946770586),(41,16107331696),(42,2031770),(43,12684976283),(44,1139547611097399374),(45,1032474637155697984122497769489),(47,1253523),(49,10402971738),(51,62871669594184056575180936),(53,1261707),(58,1171595),(59,1171591),(60,626470204061502300142557282419),(61,103366375194771),(63,129207784652938),(68,85772108693537),(69,139100369076378),(71,12349530259),(72,16644268166),(77,103364428980366),(78,819748601005752435),(90,16979959923),(98,2031759),(105,11476811910),(106,132506587676845),(110,215),(112,1286294),(113,100617327558790),(116,8855256889681630380064),(117,76171182126845782951313450),(120,129207784652955),(122,136905372598441),(156,9298212941231439978587),(168,91819019944070),(174,95117554827398),(175,99515601338502),(189,12282290311),(204,684626315781218328),(218,139104932864208),(225,98968060395688),(228,3758489632),(236,11879669903),(241,11409866894),(250,132503232209073),(258,15503540359),(269,98967590625448),(277,856725237389530740534217719834),(287,139104395993304),(327,846826250805483333048840445974),(336,132506252435609),(343,12684034080),(352,175925887434784),(353,175925887369248),(364,4026990640),(365,139104932864145),(374,136905372737693),(389,517972787999858726),(413,517964540790104090),(414,1892466),(452,114857251103395480815124540),(455,1228935),(465,981870490875019297),(468,11812397191),(472,2039922),(481,70730241085215083955568755),(482,96768433135751),(499,83016886444082),(513,428),(517,827014676889565655717609332750),(530,3948067152569081397327),(537,420),(615,1035927981263085710),(663,413),(673,432),(674,424),(677,416),(698,916146359718113035512695078962),(711,810742502202212376),(749,70730646931578211273465906),(766,1666451723256750181),(791,138548934721597),(794,32989040082969),(797,3547457),(799,1135033560404377661),(810,3514703),(817,3514711),(818,1253511),(825,3514715),(834,1490998),(839,136349240868998),(850,1261713),(871,981868287690743863),(900,684627416971264024),(1004,539769061058762446553242501160),(1154,1135035759427665981),(1159,3449203),(1160,1053962723422060682),(1161,1400971),(1167,9298244509318241452204),(1171,1117016417008984216),(1202,2040035),(1204,3481963),(1256,1441220603993653277),(1278,10336018567),(1292,1228939),(1302,1228945),(1322,12765664862997775466522),(1327,100616790794378),(1410,120410684416142),(1413,963870386017198219),(1442,12282183833),(1458,9335151511563211866284),(1486,1080994218401956011),(1499,9298280541963685331113),(1596,136351656902713),(1615,9298244509318241558704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xcc01fc03f00fd 0x15401c803b0082 0x2414212863e8067 0x794010835905b2) (w 0x15c0128b9d00ce 0x22426789270752 0x43fd8c790746 0x6c00f8077007a)) (q (w 0x198c347838f0162 0xec020803f0806 0xcc02a80390006 0x400880dd006a) (w 0xcc0018055007a 0x8c01c80f08007 0xb2008c00312ca 0x37401a80010542))) (q (q (w 0x18d40cc401b8022 0xb401a401f8586 0x2c2c50c402181ba 0x44010402381ba) (w 0x247c2d580048043 0x2c141d2804503b2 0xec400983c30146 0x400180dd01aa)) (q (w 0x4400d80231222 0xf9a009c021000b 0x2412d86350052 0x5403b81330162) (w 0xd404e819b01a6 0x15144b484030cc6 0x6e00880dd0026 0xa14004863501d1)))) (q (q (q (w 0x198c099809b0162 0x7c00a40218806 0x144026819b050a 0x15144b485430c76) (w 0x80c0178574802b 0x14c0108069002a 0x100c32a86a50036 0x4c0218433121e)) (q (w 0xec406e80350022 0xacc02440158006 0x8fc035815f01a6 0xbb420c805f13fa) (w 0xa1431a8008803f 0x198c099809b0162 0x6404540218806 0x102c1ac80f5001a))) (q (q (w 0x1954000801700b2 0x37400880030806 0x1c7c120830a801b 0xb0426c80090e3a) (w 0x7641428c9f0c6a 0x100c3318051009a 0x2eda011c5430c76 0x8c00c81c303ea)) (q (w 0x1a140108069001a 0x4c06e80350036 0x354008801f0762 0x360008003002a) (w 0x4e31786350e21 0x199421f833b00c5 0x560738419093a 0x1bcc18c851100b5))))) (q (q (q (q (w 0x1f6440e881b0fd6 0x10fc0e0833b001e 0x18d412d849d0392 0x241f683f707e2) (w 0x4c41ac80b10016 0x198c2a581b505b6 0x53410385b10806 0x86c2bb81830bb6)) (q (w 0x66c02b803716ca 0x39c20186730456 0xe4219890f0bfa 0xc0068011002a) (w 0x405a80dd006a 0x1c240f283c48013 0x9c31a82c30b1e 0x150c31d8079050a))) (q (q (w 0x34c03b8008801f 0x10401d80b5001e 0x39c20186730456 0x3400880150072) (w 0x406e80350006 0x295418e81388013 0x1b3c4e8400f8676 0x4c00788230e72)) (q (w 0x150c31d84030ce6 0x2400b823e801f 0xd41158015001e 0x19cc01e80e70002) (w 0x4400680390806 0xa004c0dd0006 0xb2004c0090762 0x37401a8039000a)))) (q (q (q (w 0x66c02440058022 0x102c1c480eb050a 0x12741ac843f0096 0xd400583ed0942) (w 0x14bc36684030caa 0x4bc03483b10162 0x406e804f025a 0xc00880050012)) (q (w 0x2c4147849c8017 0x22419d8a2d087e 0x37401a80150746 0xec4006c03d01ce) (w 0x198c00480010016 0x2e00180050806 0xc4006804f0111 0x198c00583b105da))) (q (q (w 0xc00480050806 0x5ec0a840018002 0x954157807a8007 0x34c070808f0112) (w 0x1a945a2891314be 0x144002c001003a 0x1d412681e28013 0x1400480e31432)) (q (w 0x34a002c001003a 0xec0208a5f071e 0x78a004c001000a 0xc004809100ee) (w 0x4002803b0082 0x1a000c0010b2e 0xac19e4003818a 0xc0008047000b)))))) (w 0x11c102815c8007 0x14020803b0002 0x42c980010006 0x10b42))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h60 h61 h79 h80 h95 h96 h97 h103 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4115,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1234 u96 96),Z2250,Z3439⟩,⟨Z383,(R (R Z1497 u95 95) u125 125),(R u63 Z2396 63),Z3773⟩,⟨Z654,(R u98 Z1826 98),Z2732,(R Z3916 u60 60)⟩,⟨Z967,Z2057,Z2992,Z4016⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4131 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1297 18),Z2276,Z3574⟩,⟨(R u65 Z450 65),Z1519,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3809⟩,⟨(R Z719 u80 80),Z1868,Z2782,Z3936⟩,⟨(R Z1044 u23 23),Z2094,(R u127 (R u123 Z3062 123) 127),Z4034⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4148,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1349,Z2330,Z3633⟩,⟨(R u79 Z544 79),(R u32 (R Z1629 u31 31) 32),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u32 Z794 32),(R u98 Z1932 98),(R Z2883 u55 55),Z3955⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),(R Z3201 u61 61),Z4055⟩⟩,⟨⟨⟨Z287,(R Z4165 u60 60),Z287,Z287⟩,Z1436,Z2361,Z3721⟩,⟨(R Z614 u80 80),Z1746,Z2678,Z3895⟩,⟨(R u82 Z906 82),Z2016,(R (R Z2933 u59 59) u61 61),Z3998⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),(R u63 Z3272 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1242,Z2256,Z3488⟩,⟨(R Z404 u80 80),(R u32 Z1502 32),Z2448,Z3789⟩,⟨(R u79 Z659 79),(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3921⟩,⟨(R u18 Z981 18),(R Z2062 u103 103),Z3004,(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1306 18),(R Z2299 u61 61),Z3589⟩,⟨Z486,Z1535,Z2511,Z3817⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1898,Z2794,Z3941⟩,⟨Z1053,Z2103,(R u123 Z3100 123),Z4040⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4153,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1366 u31 31) u59 59),Z2336,Z3661⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z2901,(R Z3959 u60 60)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3223,Z4059⟩⟩,⟨⟨Z300,Z1447,Z2368,Z3726⟩,⟨Z624,Z1763,Z2691,Z3901⟩,⟨(R u82 Z912 82),Z2020,(R u123 Z2940 123),Z4004⟩,⟨(R u32 Z1197 32),(R u123 Z2212 123),Z3318,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4123,Z88,Z88⟩,Z1267,Z2262,Z3495⟩,⟨(R u1 Z424 1),Z1507,Z2456,Z3797⟩,⟨Z669,(R u98 Z1840 98),Z2756,(R Z3928 u103 103)⟩,⟨(R u82 Z998 82),Z2070,(R u127 (R u123 Z3045 123) 127),(R Z4026 u23 23)⟩⟩,⟨⟨⟨Z146,(R Z4139 u60 60),Z146,Z146⟩,(R u82 Z1325 82),Z2311,Z3613⟩,⟨Z512,(R Z1547 u96 96),(R Z2539 u97 97),Z3829⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1906 34),Z2804,Z3945⟩,⟨Z1069,Z2117,Z3177,Z4045⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u123 Z1387 123),Z2342,Z3683⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R u123 Z2629 123),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),(R Z2908 u119 119),Z3984⟩,⟨(R u82 Z1114 82),(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128),(R Z4063 u60 60)⟩⟩,⟨⟨Z332,(R (R Z1469 u31 31) u61 61),Z2374,Z3738⟩,⟨(R Z639 u15 15),(R (R Z1795 u97 97) u103 103),Z2700,Z3907⟩,⟨Z926,Z2029,(R u123 Z2954 123),Z4008⟩,⟨(R Z1205 u23 23),Z2227,Z3328,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,Z2268,Z3521⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),Z2472,Z3803⟩,⟨Z694,Z1855,Z2776,Z3932⟩,⟨(R u82 Z1010 82),Z2083,(R u127 (R u123 Z3055 123) 127),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z528,(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3837⟩,⟨Z790,(R u34 Z1917 34),Z2875,Z3951⟩,⟨Z1076,(R u34 Z2128 34),Z3197,Z4049⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1399 32),Z2356,Z3706⟩,⟨Z590,(R u98 Z1739 98),Z2647,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2912,(R Z3994 u103 103)⟩,⟨Z1158,Z2179,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4083⟩⟩,⟨⟨(R Z349 u103 103),Z1478,(R u63 Z2385 63),Z3762⟩,⟨(R u79 Z648 79),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z950,Z2053,Z2971,Z4012⟩,⟨Z1215,Z2236,Z3339,(R Z4111 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2252,Z3445⟩,⟨Z386,(R (R Z1499 u95 95) u125 125),(R u63 Z2399 63),Z3774⟩,⟨(R u79 Z656 79),(R u98 Z1827 98),Z2745,Z3917⟩,⟨Z970,(R Z2059 u103 103),Z2997,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1299 18),Z2281,Z3575⟩,⟨(R u65 Z452 65),Z1520,(R (R Z2487 u80 80) u128 128),Z3810⟩,⟨(R Z720 u80 80),Z1874,Z2787,Z3937⟩,⟨(R Z1046 u23 23),Z2096,(R u127 (R u123 Z3063 123) 127),Z4036⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4149 u60 60),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1355,Z2331,Z3635⟩,⟨(R u79 Z545 79),(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z795,(R u98 Z1936 98),(R Z2884 u55 55),Z3956⟩,⟨(R u18 Z1088 18),(R u98 Z2148 98),Z3220,Z4056⟩⟩,⟨⟨⟨Z293,Z4166,Z293,Z293⟩,Z1440,Z2363,Z3722⟩,⟨(R Z616 u80 80),Z1751,Z2679,Z3896⟩,⟨(R u82 Z907 82),Z2017,(R (R Z2934 u59 59) u61 61),Z3999⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),(R u63 (R u32 Z3273 32) 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1248,Z2257,Z3489⟩,⟨Z406,(R u32 Z1503 32),Z2449,Z3791⟩,⟨(R u79 Z660 79),(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),(R Z3922 u23 23)⟩,⟨(R u18 Z983 18),Z2064,Z3013,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1316 82),(R Z2300 u61 61),Z3591⟩,⟨Z497,Z1536,Z2513,Z3823⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z1900 u97 97) u103 103),Z2795,Z3942⟩,⟨Z1063,Z2109,(R u123 Z3105 123),Z4041⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4154,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1367 u31 31) u59 59),Z2338,Z3670⟩,⟨(R u79 Z556 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z2904,Z3960⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z307,Z1452,Z2369,Z3733⟩,⟨Z628,Z1764,Z2696,Z3902⟩,⟨(R u82 Z914 82),Z2021,Z2946,Z4005⟩,⟨(R u32 Z1199 32),(R Z2218 u111 111),Z3321,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1268,Z2265,Z3496⟩,⟨(R u1 Z426 1),Z1509,Z2458,Z3799⟩,⟨Z671,Z1850,Z2757,Z3929⟩,⟨(R u82 Z1000 82),Z2076,(R u127 (R u123 Z3049 123) 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R u82 Z1328 82),Z2320,Z3614⟩,⟨Z515,(R Z1552 u96 96),Z2541,Z3830⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1910 34),Z2805,Z3947⟩,⟨Z1070,(R u34 Z2119 34),Z3194,Z4046⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1388 u95 95),Z2343,Z3684⟩,⟨Z572,(R u98 Z1735 98),(R u123 Z2635 123),Z3880⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),(R (R Z2909 u119 119) u128 128),Z3985⟩,⟨(R u82 Z1115 82),Z2170,(R Z3228 u125 125),Z4064⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1470 u31 31) u61 61),Z2375,Z3739⟩,⟨(R u79 Z645 79),Z1799,Z2706,Z3908⟩,⟨Z937,Z2031,Z2958,Z4009⟩,⟨Z1211,Z2228,Z3333,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1285,Z2269,Z3524⟩,⟨(R u65 Z446 65),(R u32 Z1514 32),(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨Z695,Z1860,Z2778,Z3933⟩,⟨Z1023,Z2086,(R u127 (R u123 Z3056 123) 127),(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4145,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z532,(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),Z3843⟩,⟨(R u32 Z791 32),(R u34 Z1918 34),Z2878,Z3952⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),(R Z3198 u61 61),Z4051⟩⟩,⟨⟨⟨Z262,Z4162,Z262,Z262⟩,(R u32 Z1400 32),Z2357,Z3716⟩,⟨Z595,(R u98 Z1740 98),Z2653,Z3884⟩,⟨(R u82 Z901 82),Z2013,Z2920,Z3995⟩,⟨Z1167,Z2185,(R u63 Z3266 63),Z4088⟩⟩,⟨⟨Z353,Z1481,(R u63 Z2388 63),Z3763⟩,⟨Z650,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z960,Z2054,Z2972,(R Z4013 u60 60)⟩,⟨Z1218,Z2241,Z3341,(R (R Z4112 u60 60) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,Z2254,Z3451⟩,⟨Z395,Z1500,Z2435,Z3786⟩,⟨(R u79 Z657 79),(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨(R u18 Z971 18),(R Z2060 u103 103),Z2998,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1302 18),Z2283,Z3578⟩,⟨Z460,Z1525,Z2488,Z3813⟩,⟨(R Z721 u80 80),Z1877,Z2788,(R Z3938 u60 60)⟩,⟨Z1051,Z2097,(R u123 Z3068 123),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4150 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1363 u31 31) u59 59),Z2332,Z3639⟩,⟨(R u79 Z550 79),(R u32 (R Z1631 u31 31) 32),Z2594,Z3854⟩,⟨(R u32 Z796 32),(R u98 Z1937 98),Z2897,Z3957⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3221,Z4057⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4167 u60 60),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1441 u96 96),Z2365,Z3724⟩,⟨(R Z617 u80 80),Z1752,Z2681,Z3899⟩,⟨(R u82 Z909 82),Z2018,(R (R Z2935 u59 59) u61 61),Z4000⟩,⟨Z1182,(R u123 Z2199 123),(R u63 (R u32 Z3274 32) 63),(R Z4099 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1251,Z2259,Z3491⟩,⟨(R u1 Z417 1),(R u32 Z1504 32),Z2452,Z3794⟩,⟨Z663,(R u98 Z1838 98),Z2753,Z3923⟩,⟨(R u18 Z985 18),Z2065,Z3015,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1319 82),(R Z2302 u61 61),Z3596⟩,⟨(R Z509 u66 66),Z1545,(R Z2537 u97 97),Z3826⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z1901 u97 97) u103 103),Z2799,(R Z3943 u23 23)⟩,⟨Z1064,(R Z2114 u97 97),Z3111,Z4043⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4155,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1381,Z2339,Z3672⟩,⟨(R u79 Z557 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),(R Z3981 u23 23)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u79 Z328 79),Z1455,Z2370,Z3735⟩,⟨Z637,Z1765,Z2697,Z3904⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z2947,Z4006⟩,⟨(R u32 Z1200 32),Z2223,Z3325,(R Z4105 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1273,Z2266,Z3498⟩,⟨(R u65 Z434 65),Z1510,Z2459,Z3800⟩,⟨Z675,Z1852,Z2761,Z3930⟩,⟨(R u82 Z1007 82),Z2077,(R u127 (R u123 Z3050 123) 127),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4142,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z520,(R u32 Z1617 32),(R u34 (R u18 Z2551 18) 34),Z3833⟩,⟨Z788,(R u34 Z1911 34),Z2859,(R Z3949 u103 103)⟩,⟨Z1072,(R u34 Z2122 34),Z3195,Z4047⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1394,Z2344,Z3686⟩,⟨Z584,(R u98 Z1736 98),(R u123 Z2640 123),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),(R (R Z2910 u119 119) u128 128),Z3986⟩,⟨(R u82 Z1119 82),Z2172,(R Z3229 u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1471 u31 31) u61 61),Z2377,Z3756⟩,⟨(R u79 Z646 79),(R u34 Z1800 34),Z2710,Z3909⟩,⟨(R Z940 u23 23),Z2051,(R Z2963 u125 125),Z4010⟩,⟨Z1212,Z2230,Z3335,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1288,Z2271,Z3546⟩,⟨(R u65 Z447 65),(R u32 Z1515 32),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3806⟩,⟨Z704,Z1866,Z2779,Z3934⟩,⟨Z1032,Z2089,(R u127 (R u123 Z3057 123) 127),(R (R Z4032 u23 23) u60 60)⟩⟩,⟨⟨⟨Z194,Z4146,Z194,Z194⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨(R u79 Z539 79),(R u32 (R Z1627 u31 31) 32),(R u98 (R u82 Z2577 82) 98),Z3845⟩,⟨Z792,(R u34 Z1922 34),(R Z2880 u55 55),Z3953⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),(R Z3199 u61 61),(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4163 u60 60),Z275,Z275⟩,(R u32 Z1406 32),Z2358,Z3718⟩,⟨(R Z612 u80 80),(R u98 Z1742 98),(R Z2671 u60 60),Z3885⟩,⟨(R u82 Z902 82),Z2014,Z2921,Z3996⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),(R u63 Z3267 63),Z4091⟩⟩,⟨⟨Z361,(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3764⟩,⟨Z651,(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z962,Z2055,(R Z2989 u60 60),(R Z4014 u60 60)⟩,⟨Z1224,(R Z2247 u60 60),Z3357,(R Z4113 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,Z2255,Z3456⟩,⟨(R Z401 u80 80),(R u32 Z1501 32),Z2446,Z3787⟩,⟨(R u79 Z658 79),(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3920⟩,⟨(R u18 Z974 18),(R Z2061 u103 103),Z3003,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1303 18),(R Z2297 u61 61),Z3579⟩,⟨Z472,Z1533,Z2499,Z3816⟩,⟨(R Z723 u80 80),Z1886,Z2793,Z3939⟩,⟨Z1052,Z2102,(R u123 Z3099 123),Z4039⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4152,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1364 u31 31) u59 59),Z2333,Z3641⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u32 Z797 32),(R u98 Z1942 98),Z2898,Z3958⟩,⟨(R u18 Z1094 18),(R u98 Z2152 98),Z3222,Z4058⟩⟩,⟨⟨(R Z298 u66 66),(R Z1442 u96 96),Z2367,Z3725⟩,⟨Z618,Z1754,Z2690,(R Z3900 u23 23)⟩,⟨(R u82 Z910 82),Z2019,(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨(R u32 Z1196 32),Z2200,Z3317,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4122 u60 60),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1254,Z2261,Z3493⟩,⟨(R u1 Z421 1),Z1506,Z2453,Z3795⟩,⟨Z664,(R u98 Z1839 98),Z2755,Z3924⟩,⟨(R u82 Z997 82),Z2067,Z3017,(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R u82 Z1323 82),Z2309,Z3602⟩,⟨(R Z510 u66 66),Z1546,(R Z2538 u97 97),Z3827⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1905,Z2802,Z3944⟩,⟨Z1065,(R Z2115 u97 97),(R Z3123 u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4156 u60 60),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u123 Z1382 123),Z2341,Z3682⟩,⟨Z562,(R u34 Z1719 34),(R u123 Z2622 123),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),Z1959,(R (R Z2907 u119 119) u128 128),(R Z3982 u23 23)⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u79 Z331 79),Z1464,Z2371,Z3737⟩,⟨Z638,Z1766,Z2699,(R Z3906 u103 103)⟩,⟨Z917,Z2028,(R u123 Z2952 123),Z4007⟩,⟨(R u32 Z1202 32),Z2224,Z3327,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,Z2267,Z3517⟩,⟨(R u65 Z437 65),(R u32 Z1512 32),Z2460,Z3801⟩,⟨Z679,Z1854,Z2762,Z3931⟩,⟨(R u82 Z1009 82),Z2080,(R u127 (R u123 Z3051 123) 127),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z184,Z4143,Z184,Z184⟩,(R u82 Z1331 82),(R Z2324 u111 111),Z3617⟩,⟨Z522,(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3835⟩,⟨(R u32 Z789 32),(R u34 Z1916 34),Z2871,Z3950⟩,⟨Z1074,(R u34 Z2125 34),Z3196,(R Z4048 u60 60)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4160 u60 60),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1395 32),Z2345,Z3697⟩,⟨Z588,(R u98 Z1737 98),(R Z2643 u119 119),Z3882⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),(R Z2911 u128 128),(R Z3993 u103 103)⟩,⟨(R u82 Z1120 82),Z2174,(R u63 Z3235 63),Z4081⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1473 u31 31) u61 61),Z2380,Z3758⟩,⟨(R u79 Z647 79),(R u34 Z1801 34),Z2719,Z3911⟩,⟨Z949,Z2052,Z2965,Z4011⟩,⟨Z1214,Z2232,Z3337,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1290 18),Z2273,Z3572⟩,⟨(R u65 Z449 65),(R u32 Z1516 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3808⟩,⟨Z707,Z1867,Z2781,Z3935⟩,⟨Z1043,Z2091,(R u127 (R u123 Z3061 123) 127),(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1343,Z2329,Z3632⟩,⟨(R u79 Z543 79),(R u32 (R Z1628 u31 31) 32),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u32 Z793 32),Z1929,(R Z2881 u55 55),Z3954⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),(R Z3200 u61 61),Z4054⟩⟩,⟨⟨⟨Z282,Z4164,Z282,Z282⟩,Z1423,Z2359,Z3719⟩,⟨(R Z613 u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2673 u60 60),Z3886⟩,⟨(R u82 Z903 82),Z2015,Z2922,Z3997⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),(R u63 (R u32 Z3268 32) 63),Z4093⟩⟩,⟨⟨Z379,(R (R Z1496 u95 95) u125 125),(R u63 Z2394 63),Z3765⟩,⟨Z652,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z964,Z2056,(R Z2991 u60 60),Z4015⟩,⟨(R Z1229 u96 96),(R Z2249 u60 60),Z3392,Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
