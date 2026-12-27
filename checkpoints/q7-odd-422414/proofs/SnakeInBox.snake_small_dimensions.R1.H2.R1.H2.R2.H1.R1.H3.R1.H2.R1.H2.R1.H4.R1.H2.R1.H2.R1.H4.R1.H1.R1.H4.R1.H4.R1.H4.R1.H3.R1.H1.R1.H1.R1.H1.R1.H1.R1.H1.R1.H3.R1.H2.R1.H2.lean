import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138550679928886) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 120410953375891) (lf 134706483601589)) (node (lf 95667176464518) (lf 102816619585683) (lf 12765570287955624935450) (lf 3424537)) (node (lf 1269787) (lf 136901614297241) (lf 1612345848116068390) (lf 3293523)) (node (lf 127005338443943) (lf 1646665) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 16443416787) (lf 136904835801273)) (node (lf 12013707411) (lf 16443154611) (lf 68725718491165) (lf 3326245)) (node (lf 120407060603019) (lf 12550824107) (lf 62129454243881) (lf 3309923)) (node (lf 3825606697) (lf 1486237360156401674) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 62126769446929) (lf 999917878962176198) (lf 1056863)) (node (lf 3691192343) (lf 100617327796375) (lf 9298154428528259072156) (lf 3309875)) (node (lf 157231907782670) (lf 12953428125) (lf 1080992019110232232) (lf 3342701)) (node (lf 58827831877675) (lf 14832738507) (lf 1085497268139327664) (lf 136349643374616))) (node (node (node (lf 9887797121270329483274) (lf 136355146301546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1466419) (lf 14564384921) (lf 3326211)) (node (lf 819738705199775878) (lf 35737953542169) (lf 1810641) (lf 3408193)) (node (lf 1417385) (lf 12953526449) (lf 1071986469458690218) (lf 3342709)) (node (lf 837765199746654346) (lf 132505178546321) (lf 1099011914909499570) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 119859250413626) (lf 9799024774) (lf 9799024774)) (lf 1360113478899384334) (lf 981902380739747986) (lf 1117027414004367540)) (node (lf 10035389073414974177288) (lf 837769598330101906) (lf 122610245066955) (lf 3522845)) (node (lf 6107144219) (lf 136902151184537) (lf 131407277777063) (lf 3424599)) (node (lf 100617059360903) (lf 14027399367) (lf 132507057627309) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 1753174) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 16443416725) (lf 1121530463204868280)) (node (lf 12013756563) (lf 16443154581) (lf 14832853149) (lf 3162411)) (node (lf 837755303000948874) (lf 102816283967642) (lf 66528037642281) (lf 3457383)) (node (lf 12416524455) (lf 129206375243915) (lf 13577380161132188991536) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 128657491050586) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 999917328870719638) (lf 8658067577)) (node (lf 5838659603) (lf 828762948696850582) (lf 778327) (lf 3424567)) (node (lf 157236471185422) (lf 16979959965) (lf 59930564976683) (lf 3441009)) (node (lf 10994736874783114616842) (lf 15906611405) (lf 63228563054643) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 63225475784723) (lf 16711885013) (lf 3514795)) (node (lf 1253401) (lf 66524816023593) (lf 63229100089443) (lf 3522881)) (node (lf 1368103) (lf 1745097) (lf 1941613) (lf 3449251)) (node (lf 3288703019) (lf 50033618231379) (lf 66528306159701) (lf 131953073193006)))) (node (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 131403519221927) (lf 6241820755) (lf 66528306077785)) (node (lf 1812127763) (lf 1482805) (lf 999920078253867162) (lf 3473695)) (node (lf 3959644179) (lf 9150449853405299277976) (lf 1071984270166999238) (lf 3359067)) (node (lf 819750800968704134) (lf 14564335817) (lf 1135039063399170220) (lf 95667175669776))) (node (node (node (lf 110510650499207) (lf 1966192) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446959) (lf 47834326425623) (lf 1711438235534524524)) (node (lf 29139004497941) (lf 31339772698647) (lf 121510733389981) (lf 3408175)) (node (lf 981886983751221386) (lf 16980123835) (lf 132506789404841) (lf 3342697)) (node (lf 15637815465) (lf 1679437) (lf 132507192074449) (lf 105563317338136))) (node (node (node (lf 13624270987) (lf 138553095848026) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 66526426882073) (lf 8658034753)) (node (lf 5838921751) (lf 35737953558581) (lf 14967087321) (lf 3211577)) (node (lf 1286289) (lf 1581121) (lf 1630362445917274154) (lf 3359091)) (node (lf 129204361732267) (lf 1712209) (lf 1666395090623021106) (lf 119857237147676))) (node (node (lf 3154255887) (lf 63225878437907) (lf 136903761928345) (lf 3244301)) (node (lf 31337759285257) (lf 94300641405253634983526424) (lf 15705358563) (lf 3227973)) (node (lf 30239724199943) (lf 56630687883271) (lf 68727060930637) (lf 3219847)) (node (lf 15906218155) (lf 63227757748243) (lf 68727597867093) (lf 105565330604086)))) (node (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 1071953480082866342) (lf 7852499029) (lf 13872528070709319761976)) (node (lf 5570256915) (lf 11363716797751741530132) (lf 1810525) (lf 3195173)) (node (lf 6107389979) (lf 172627285393450) (lf 1071983720075411622) (lf 3539291)) (node (lf 1035927981531652230) (lf 15638012041) (lf 16040943847) (lf 1179664))) (node (node (node (lf 900812294652502150) (lf 119861129461846) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695672337) (lf 122610110882003) (lf 16980549869)) (node (lf 954862087519248530) (lf 1396146124410372118) (lf 16980353229) (lf 3211569)) (node (lf 1279072873654468620) (lf 16980074669) (lf 136905372803241) (lf 3457387)) (node (lf 8560118009301034123400) (lf 5167996941) (lf 1085498367919587536) (lf 126454038577176))) (node (node (node (lf 7453250302387237781643) (lf 136354877866086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 136903762043093) (lf 3187075)) (node (lf 118207768879239) (lf 35737953558553) (lf 1827033) (lf 3506491)) (node (lf 1581209) (lf 175930450911280) (lf 131407411962059) (lf 3506547)) (node (lf 102816082649227) (lf 14027432081) (lf 133605898215603) (lf 133051376877596))) (node (node (lf 96216999387275) (lf 102816619602099) (lf 51133398278171) (lf 3490065)) (node (lf 12416393367) (lf 106115288719513) (lf 57731273482279) (lf 3211591)) (node (lf 10846928735012546469894) (lf 127008023044231) (lf 139104396091627) (lf 3441021)) (node (lf 1941677) (lf 118211795902611) (lf 139104933028083) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 133605092909203) (lf 139104933028053)) (node (lf 26939175854093) (lf 133603213631667) (lf 12765570287405265141786) (lf 3522841)) (node (lf 1946378259) (lf 136902151184565) (lf 1612345298024710182) (lf 3391829)) (node (lf 100616656707719) (lf 5436416071) (lf 130307900154029) (lf 3441023))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 35737416622125) (lf 14832836821) (lf 136905574121688)) (node (lf 10403111059) (lf 1515701) (lf 14832853205) (lf 3211559)) (node (lf 120409073885339) (lf 12550824091) (lf 66527500755017) (lf 3359079)) (node (lf 7046832169) (lf 1486246156249423882) (lf 70926084186217) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 91880723694654925561987088) (lf 999917878962176150) (lf 25636634718)) (node (lf 5838675991) (lf 828762948696850582) (lf 1826911) (lf 3522869)) (node (lf 1288081172219478030) (lf 16980123821) (lf 1117020816129196200) (lf 3285391)) (node (lf 32438747488267) (lf 15906480331) (lf 1990771) (lf 138548666662936))) (node (node (node (lf 9887797121271134789642) (lf 138554169589866) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 32439284441139) (lf 136903762043081) (lf 3350935)) (node (lf 963853893275631750) (lf 66524816023605) (lf 1777873) (lf 3440961)) (node (lf 1482921) (lf 696397) (lf 1071986469458493610) (lf 3252619)) (node (lf 1053937981860438154) (lf 16174948497) (lf 133605831098546) (lf 117659421818926)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 1135041812513849524)) (node (lf 10035389090457605750792) (lf 1089973376620331187) (lf 120410684874907) (lf 3359007)) (node (lf 50029725442067) (lf 136901614182553) (lf 128108608413863) (lf 3473751)) (node (lf 127005875364007) (lf 14564270279) (lf 139104127393965) (lf 3277185))) (node (node (node (lf 13745036271623) (lf 1785946) (lf 13745036271623) (lf 13745036271623)) (lf 26941189333009) (lf 9003002018649834406036) (lf 136904768684216)) (node (lf 14161240211) (lf 1499191) (lf 139103053766869) (lf 3244331)) (node (lf 981870491076804746) (lf 12953542837) (lf 13282196226605859799080) (lf 3539303)) (node (lf 11342766217) (lf 129207314768011) (lf 13577380161132188794928) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 132503030849709) (lf 1777753) (lf 8658067569)) (node (lf 47832446984211) (lf 101167352037526) (lf 1827035) (lf 3473719)) (node (lf 10537345169) (lf 864793395117523100) (lf 58830516477995) (lf 3457393)) (node (lf 10994736881380184383498) (lf 14832738445) (lf 1666395641519816786) (lf 105563585773596))) (node (node (node (lf 1140973579) (lf 136355683172466) (lf 1140973579) (lf 1140973579)) (lf 32439284424723) (lf 136903762026649) (lf 3547567)) (node (lf 48929945346069) (lf 66524816023577) (lf 194620672491619) (lf 3547567)) (node (lf 30239724216359) (lf 1745101) (lf 68727060930667) (lf 3473785)) (node (lf 7315267629) (lf 47834460741651) (lf 66528306159669) (lf 136351119769646)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 131403519221903) (lf 7852433491) (lf 13872528070710125199448)) (node (lf 3422740499) (lf 3825639475) (lf 999920078253801626) (lf 3490079)) (node (lf 6107127827) (lf 1531963) (lf 1071984270166999206) (lf 3391835)) (node (lf 1035927981531660455) (lf 15638077641) (lf 16175194347) (lf 100065222246416))) (node (node (node (lf 92919001325703) (lf 1982578) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 12617996333166656897046) (lf 1711438235534524508)) (node (lf 46731190542357) (lf 1396146674501828646) (lf 139103053766813) (lf 3440943)) (node (lf 1286173) (lf 12550840477) (lf 136904835915977) (lf 3359083)) (node (lf 12416524425) (lf 5436448843) (lf 132507057856721) (lf 1245208))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 132504104607919) (lf 66526426865689) (lf 8657969217)) (node (lf 47832446984199) (lf 31339772813337) (lf 14967087313) (lf 3359035)) (node (lf 1581213) (lf 175926222979120) (lf 1630361895557480490) (lf 3391859)) (node (lf 102815948431499) (lf 62127843418129) (lf 134706483716307) (lf 126454307012636))) (node (node (lf 3154239499) (lf 11289668611578937106450) (lf 9150562459341049888920) (lf 3244303)) (node (lf 10330573011789929414664) (lf 106115288719541) (lf 16242229475) (lf 3293509)) (node (lf 56628540203047) (lf 1468220762355195910) (lf 68727060930605) (lf 3375485)) (node (lf 1450157) (lf 12470404365078758055954) (lf 68727597867061) (lf 1490998)))) (node (node (node (node (lf 13355786375) (lf 119859653066816) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866318) (lf 102762974726248130400632852) (lf 136905641238745)) (node (lf 5570453523) (lf 12416622771) (lf 68725718605909) (lf 3227941)) (node (lf 102814874558611) (lf 172627285393434) (lf 1908841) (lf 3318163)) (node (lf 1384489) (lf 8560262142083443769480) (lf 16040943791) (lf 117657408552976))) (node (node (node (lf 900812294652559497) (lf 126458199326806) (lf 900812294652559497) (lf 900812294652559497)) (lf 35737416572945) (lf 119311441748167) (lf 16980549853)) (node (lf 1237015) (lf 101717107957927) (lf 14832738461) (lf 3244337)) (node (lf 1286299) (lf 16980074653) (lf 132506789159081) (lf 3539307)) (node (lf 1400875) (lf 6241787981) (lf 1085498367919587504) (lf 128653061865496))) (node (node (node (lf 15944059559947) (lf 138553901154406) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 119311441764505) (lf 3227907)) (node (lf 118209782161559) (lf 66524816023607) (lf 1827025) (lf 3522875)) (node (lf 1581201) (lf 1441222253865271344) (lf 131407411962027) (lf 3539315)) (node (lf 129205167055019) (lf 132505178579089) (lf 134156727894226) (lf 136349911810076))) (node (node (lf 96216999387271) (lf 133602945179827) (lf 51133398212635) (lf 3522833)) (node (lf 119307280507017) (lf 136902151184567) (lf 56631493189671) (lf 3342663)) (node (lf 10847144907794660253702) (lf 126458200129735) (lf 132507057873101) (lf 3539325)) (node (lf 1433647) (lf 133605361361107) (lf 136905641320661) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 133605361344659) (lf 139104933028021)) (node (lf 44533509398543) (lf 133602945163411) (lf 121510733439179) (lf 3375389)) (node (lf 1946378251) (lf 136901614280857) (lf 131407277777123) (lf 3359063)) (node (lf 127005875314855) (lf 5973286983) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 26941189365777) (lf 16443449557) (lf 136905574121656)) (node (lf 12013723795) (lf 16443187381) (lf 14832853197) (lf 3309863)) (node (lf 120409073868947) (lf 12550758555) (lf 66527500754985) (lf 3408231)) (node (lf 7046897705) (lf 129207314784459) (lf 62129722695729) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 138552827412566) (lf 5033287691) (lf 5033287691)) (lf 91882494582086001678942224) (lf 972895731106496662) (lf 1958111)) (node (lf 47832447000599) (lf 101167352135846) (lf 6376087639) (lf 3359031)) (node (lf 157236471218198) (lf 16980123805) (lf 1117024664621220008) (lf 3375473)) (node (lf 58827831894059) (lf 14832771277) (lf 64329148555315) (lf 95667980976156))) (node (node (node (lf 95117487743115) (lf 133057014022256) (lf 95117487743115) (lf 95117487743115)) (lf 63225610018867) (lf 119311441666201) (lf 3449251)) (node (lf 963870386017198226) (lf 66524279119897) (lf 122060556402896) (lf 3473729)) (node (lf 1482925) (lf 178126521466952) (lf 1062978719843958954) (lf 3375481)) (node (lf 1053944578930204810) (lf 1080978823225868432) (lf 2007157) (lf 119858445107246)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 1089990970819895442) (lf 1135043461982617780)) (node (lf 7674638247921714299016) (lf 1089971177462849682) (lf 999920078253867210) (lf 3408159)) (node (lf 50029725442059) (lf 7084382990303170461848) (lf 131407143526599) (lf 3490135)) (node (lf 127005338427527) (lf 15638012103) (lf 1080994218401956012) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 1884262) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688745) (lf 1761367) (lf 2072701)) (node (lf 14161436819) (lf 31339772796967) (lf 121510733455517) (lf 3309867)) (node (lf 981886983818403986) (lf 12953542829) (lf 136905372803303) (lf 3178857)) (node (lf 15637749927) (lf 119860459298954) (lf 13577380161131920359472) (lf 100065759117336))) (node (node (node (lf 10403045515) (lf 133055537627226) (lf 10403045515) (lf 10403045515)) (lf 106114751783081) (lf 66526426882133) (lf 8658067521)) (node (lf 3691175943) (lf 100617260679318) (lf 1827031) (lf 3506487)) (node (lf 1286297) (lf 1135009372759752860) (lf 1630362445917470794) (lf 3482023)) (node (lf 102816082665643) (lf 15906480269) (lf 1666395641519816754) (lf 1277980))) (node (node (node (lf 1140973575) (lf 138554706460786) (lf 1140973575) (lf 1140973575)) (lf 63225878470707) (lf 16711885001) (lf 3383707)) (node (lf 31337759301641) (lf 66524279021593) (lf 194621209362531) (lf 3178821)) (node (lf 56628003282983) (lf 14228750536) (lf 68726792478797) (lf 3539321)) (node (lf 11879686315) (lf 63227623530515) (lf 68727329415253) (lf 138550143057966)))) (node (node (node (node (lf 4765048839) (lf 138550948364346) (lf 4765048839) (lf 4765048839)) (lf 131403384971407) (lf 6241853525) (lf 13872528070710125199416)) (node (lf 5570224147) (lf 3557187605) (lf 990912328639266970) (lf 3522847)) (node (lf 3959644171) (lf 32439015923739) (lf 1044962122311188646) (lf 3440987)) (node (lf 1035923583082487942) (lf 15638143177) (lf 16175194343) (lf 102264245534736))) (node (node (node (lf 756688309946753158) (lf 2031736) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605713) (lf 12617996333166656798742) (lf 1711438235534458972)) (node (lf 10182981059645284720658) (lf 1396146674501828630) (lf 16980353237) (lf 3457327)) (node (lf 1279038238836817932) (lf 16980074677) (lf 136904835915945) (lf 3391851)) (node (lf 15637881001) (lf 6241755211) (lf 132507057856689) (lf 117657945423896))) (node (node (node (lf 13624369291) (lf 131956831289446) (lf 13624369291) (lf 13624369291)) (lf 132504104607917) (lf 66526426767385) (lf 14167680481138641338432)) (node (lf 118207768879251) (lf 66524279136309) (lf 1827037) (lf 3391803)) (node (lf 12953264273) (lf 1441222253865271344) (lf 131407546245323) (lf 3424627)) (node (lf 129205167038635) (lf 62127843385361) (lf 134706483716275) (lf 128653330300956))) (node (node (lf 3154239495) (lf 11289920813158069854226) (lf 1794139) (lf 3375377)) (node (lf 10330573028832560988180) (lf 136901614297269) (lf 16242262243) (lf 3342661)) (node (lf 56628003266567) (lf 127008023060679) (lf 13429734148749316948012) (lf 3391869)) (node (lf 15906250925) (lf 120410953392339) (lf 13724918087124272185396) (lf 117659958689846)))) (node (node (node (node (lf 10134610055) (lf 126456722931776) (lf 10134610055) (lf 10134610055)) (lf 1071953480082833550) (lf 14564368595) (lf 136905641238713)) (node (lf 82814444134824463330082835) (lf 1482931) (lf 68725718605853) (lf 3260709)) (node (lf 120407060603027) (lf 172627285327898) (lf 66528037642343) (lf 3514795)) (node (lf 3825541159) (lf 1663051) (lf 16040911023) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 62126769446953) (lf 119311441748119) (lf 16980484317)) (node (lf 1677910035) (lf 101717107957911) (lf 16980353181) (lf 3162419)) (node (lf 1810589) (lf 12953493661) (lf 136904835670185) (lf 3178861)) (node (lf 32438747504683) (lf 7315628109) (lf 1085498367919390896) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 131957099724906) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 14564384969) (lf 3285391)) (node (lf 118209782145171) (lf 31339772715033) (lf 14832836817) (lf 3350935)) (node (lf 105563586494608) (lf 1581241) (lf 131407411765419) (lf 3178869)) (node (lf 129204361715851) (lf 16174948553) (lf 134156727894194) (lf 138548935098396))) (node (node (lf 79174434898054) (lf 133603213615283) (lf 12765570287955625001034) (lf 3424531)) (node (lf 14564139161) (lf 101717107875993) (lf 1612345848116297798) (lf 3162443)) (node (lf 10847144912192706764806) (lf 117661167575174) (lf 132507057873069) (lf 3359103)) (node (lf 26941189349415) (lf 120410819158163) (lf 136905641320629) (lf 131953610063926))))) (node (node (node (node (node (lf 1204363) (lf 117660227125306) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 1089990970954121427) (lf 136905641074869)) (node (lf 10035244958226898321416) (lf 133603213598867) (lf 121510733439131) (lf 3391773)) (node (lf 3959660571) (lf 136902151184553) (lf 128108608643271) (lf 3408215)) (node (lf 127004935774343) (lf 7047028807) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 16443482325) (lf 136905573990584)) (node (lf 14161207443) (lf 2007221) (lf 16980353243) (lf 3326247)) (node (lf 120409073868939) (lf 102816351084699) (lf 66528037642313) (lf 3424615)) (node (lf 11879653543) (lf 120410282221707) (lf 13577380161132188991568) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 999917878962077846) (lf 1949918)) (node (lf 3691175955) (lf 101167352135830) (lf 778331) (lf 3408183)) (node (lf 157236471218190) (lf 16980025501) (lf 1925227) (lf 3408241)) (node (lf 58827026554891) (lf 15906513101) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 136355548954736) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878454323) (lf 136903762043033) (lf 3482023)) (node (lf 963870386017198214) (lf 35737953443865) (lf 1859683) (lf 3506497)) (node (lf 12081004712) (lf 1679561) (lf 1071985919098699946) (lf 3424633)) (node (lf 1417261) (lf 1728595) (lf 68727597867123) (lf 126455514972206)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 131403519221931) (lf 1089990970954113170) (lf 2039929)) (node (lf 3422724115) (lf 1089973376486105234) (lf 8191345281055680184474) (lf 3440927)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 131407143526567) (lf 3539287)) (node (lf 127005875298439) (lf 13490512009) (lf 1135037413930401964) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 1917034) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 48934106587159) (lf 14020102025498824900700)) (node (lf 15944596496403) (lf 31339772796951) (lf 139103053766861) (lf 3359023)) (node (lf 981886983818403978) (lf 12953542813) (lf 132506789404873) (lf 3309929)) (node (lf 12416589993) (lf 128656552321162) (lf 132507192107217) (lf 102264782405656))) (node (node (node (lf 11476787339) (lf 136354072559706) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 66526426882121) (lf 8658034801)) (node (lf 5838659591) (lf 1515577) (lf 14967070935) (lf 3522871)) (node (lf 12953297041) (lf 1135012671294636188) (lf 1630362445917470762) (lf 3539313)) (node (lf 96218878664843) (lf 8707854109071898132620) (lf 1666395641519685682) (lf 117658213859356))) (node (node (node (lf 25839664226311) (lf 138555109113976) (lf 25839664226311) (lf 25839664226311)) (lf 63225610002451) (lf 16711884953) (lf 3522823)) (node (lf 48929945346057) (lf 94298575369917379513745432) (lf 133606435250403) (lf 3195205)) (node (lf 56628540153895) (lf 1630279) (lf 68726792478765) (lf 3187075)) (node (lf 1417387) (lf 63228026216531) (lf 68727329415221) (lf 102266795671606)))) (node (node (node (node (lf 79187223900077411688054791) (lf 1572928) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 792729753094504590) (lf 7852466261) (lf 13872528070710125068344)) (node (lf 3422773267) (lf 7852204085) (lf 999919527894007962) (lf 3178789)) (node (lf 6107127819) (lf 1414162721943142426) (lf 1071984270166769830) (lf 3490139)) (node (lf 1035927981128999046) (lf 14564270217) (lf 16175194287) (lf 105562780467216))) (node (node (node (lf 900803498022609030) (lf 2064508) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446957) (lf 12617996332616565440534) (lf 139104664527069)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 14832803997) (lf 3522863)) (node (lf 1279072873654468628) (lf 12550774941) (lf 136905372803273) (lf 3441003)) (node (lf 15637749897) (lf 7315497035) (lf 132506789224625) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 14564384981) (lf 3162371)) (node (lf 100615582834823) (lf 35737953558569) (lf 14967054545) (lf 3440955)) (node (lf 1253521) (lf 175930450911288) (lf 130307900137643) (lf 3473779)) (node (lf 129204227498123) (lf 16174948557) (lf 134706483585203) (lf 131951865233436))) (node (node (lf 9961448974183116652550) (lf 11289920815357093109778) (lf 51133398278219) (lf 3457297)) (node (lf 10330573028832560988168) (lf 106115288719529) (lf 1892455) (lf 3162439)) (node (lf 56628540137479) (lf 118210990497927) (lf 13429788193594314162220) (lf 3416479)) (node (lf 1417357) (lf 133605092925651) (lf 13724936103172250435636) (lf 119858981978166)))) (node (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 1071952929991475342) (lf 14832804051) (lf 136905641107641)) (node (lf 10403094675) (lf 12148170901) (lf 68725718556701) (lf 3309861)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 62129454243913) (lf 3162467)) (node (lf 7046766631) (lf 58829979623499) (lf 1080995317913796782) (lf 126453501706256))) (node (node (node (lf 1006739467) (lf 131955757547606) (lf 1006739467) (lf 1006739467)) (lf 62125695639569) (lf 118211661586583) (lf 139104597410012)) (node (lf 1677910023) (lf 101717107859607) (lf 139103053717661) (lf 3277107)) (node (lf 1812127759) (lf 16980123829) (lf 1117024664621465768) (lf 3244397)) (node (lf 58827026571307) (lf 14027432139) (lf 1085498367650955440) (lf 133051108442136))) (node (node (node (lf 42333143965709) (lf 133056611369066) (lf 42333143965709) (lf 42333143965709)) (lf 8855301943827497320616) (lf 16711885015) (lf 3293443)) (node (lf 118209782145159) (lf 66524279136281) (lf 1810649) (lf 3375425)) (node (lf 160532187676712) (lf 1581233) (lf 1071986469458690250) (lf 3277173)) (node (lf 129205167022219) (lf 14027399313) (lf 134156727763122) (lf 105564793733166))) (node (node (lf 95667176464522) (lf 133602810945683) (lf 12765570287955625000986) (lf 3227925)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 1612345848116297766) (lf 3342667)) (node (lf 100617059377319) (lf 126457260597382) (lf 139104127639757) (lf 3383707)) (node (lf 26941189349391) (lf 133605361377491) (lf 139104664576213) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a438c3ff0881 0x1e5a3efc2330482 0x1e463ef87910462 0x1c8a3efc39106d9) (w 0x1dfc34547238efe 0x51443ac6df10e7 0x21e608c814490ef 0x1b9a43dc66b0dd1)) (q (w 0x1b9e349835b0cd2 0x1b8c43ec7690ecd 0x1d9c3b4874890ff 0x1d9e120835a8e93) (w 0xdb2440c4ef0a21 0x1dfc357446588ca 0x184a441c7650d5f 0x1e1c32148858a3a))) (q (q (w 0x1a4c444c669110f 0x190a446c1491117 0x1d943bec66d0efa 0x22461758616911f) (w 0x1a7a369c77f0da5 0xd940af86f30e36 0x225644786169127 0x140c44bc6670e51)) (q (w 0x226e0d482c69133 0x223c442489d859a 0x22860d68544913f 0x1f7a451c3ff0919) (w 0x1dfc3a248a5877e 0x1a563358694914f 0x87a33cc71d0cf1 0x5cc10248a983b6)))) (q (q (q (w 0x22b635787449157 0x1a42457c23106b5 0xb1a458c6b50e9a 0x5a416648b38176) (w 0x22de06c8446916b 0x81a45cc119028d 0xa1c00448bb838a 0x1af63b786bc917b)) (q (w 0x9d60af82750d2e 0x183245fc2db0565 0x17cc31848c1854a 0x14a42d448c38c92) (w 0x6401c48c5845a 0xe241c88446918f 0x18643a485a89193 0x233645881469197))) (q (q (w 0x1b7a467c29b0511 0x15e42dc48d18da6 0x199c35a820891a7 0x235e0a4869111ab) (w 0x19fe33887630cfd 0x18aa46cc18b0a25 0x164c32348db88ce 0xd6443a814891bb)) (q (w 0x209c197881491bf 0xd1419d880291c3 0x14dc31148e191c2 0x19b6336877291c7) (w 0xadc332c6650d91 0x2396336868a8d93 0x239e3ba87770dc1 0x47608e81210011))))) (q (q (q (q (w 0x1b52388c77f0e21 0x23ae34688e98eee 0x2208ec11d1011 0x47408dc11b023e) (w 0x23b63888772823b 0x190a477c6630de9 0x12d41b647838f06 0x116c23248f18972)) (q (w 0x23ce33386b488cb 0xada46ac8d50dc9 0x1c09648f5859e 0x1324414412d825e) (w 0x1b163bf86c4825f 0x1b7a43fc87f0c2d 0x1b3247bc2b70d8a 0x23e634982b70cd2))) (q (q (w 0x1a3c384c7690e11 0x1c163bf870491f7 0x5042d688a70d15 0x229e332868e8d17) (w 0x23f62d6866b0e9d 0x222c0a046e98dd2 0x24063be86de91ff 0x1d343c2490386b2)) (q (w 0x824482c6430d6a 0x242633586b6920f 0x12bc1b6490b8412 0x243e3bb8774921b) (w 0x59a334c6690d25 0x1dc434c4911835a 0x59a489c15f0da2 0x197435f4915848e)))) (q (q (q (w 0xd9232ec69d04ee 0x198c35049178dda 0x132c323466382be 0x24662fc86268d43) (w 0x245248dc4cd0c8d 0x17f44884915849a 0x22488c6270c56 0x1004221491d83b2)) (q (w 0x24860ed8562923f 0x1772491c8e90d8d 0x13bc2b049258bf2 0x24a63bb8712924f) (w 0x1924412492b8e0e 0xf5c272492d8c9a 0x180c29b88f106da 0x191a497c6270c56))) (q (q (w 0x1a540a049318b3a 0x24d61ee88f09267 0x209249bc5f90c45 0x20ea49cc64f0ca6) (w 0x145a49dc83f0a5a 0x52249ec1810a62 0x1ad635a86670d22 0x24fe26484c71071)) (q (w 0x25060c5859d0a2d 0x5224a1c51d0a01 0x244c17846e78dce 0xa7e14f80b885e3) (w 0x16fa489c5890b71 0xe4c2a14945835a 0x1f4a4a3c5bd0b76 0x1e1a4a4c80b020e)))))) (q (q (q (q (q (w 0x16fa349c6930e3a 0x1d2a3c3c391072a 0xf1c2c8494b8cce 0x1cce3bf8732929b) (w 0xd6a4a7c1c50639 0x23541ad4951845e 0x254e320822f11ab 0x1b5c3aac7690ea9)) (q (w 0x1dfe3bf87508daf 0x16fc2dd83c70b1d 0x255e0d4819292ab 0x256631988e706ad) (w 0x256e3a987770d8d 0x18cc336c66d0ea1 0xca40f781e28ea3 0x257e3b7865692bb))) (q (q (w 0x25860af80010d2e 0x1d4a4b1c1bf038e 0x1dfc3b247538eee 0x259e0e2820a92cb) (w 0x25a643082db103d 0x2161c2610585 0x1d1a32bc6590cae 0x179c2e74659921e)) (q (w 0x1b2616f86c88e8f 0x25ae36a87770d61 0x25b616c82db0f81 0xd32468c8d10639) (w 0x25c60b0896f82c6 0x25ce40981c50fd5 0x1b6a4bac26d063d 0x179c319466b8cd6)))) (q (q (q (w 0x25de0b985028db7 0x1b2a369c6d30ee5 0x1542b349798cce 0x256c2e7497b80a6) (w 0x13c028856692fb 0x260616d835a92ff 0x15824c1c51d0c31 0x199c37249858af2)) (q (w 0x261e2f2863e8ccf 0x18fa333c6670e95 0x220c30c49898af2 0x2436255890c9107) (w 0x494248498b891a 0x1ce63a68738931b 0x86a4c7c2a70c7d 0x1ca24c8c1ef03e6))) (q (q (w 0xa9c304472992f2 0x9b418d49798c7e 0x1cd63bb87349327 0x13a42a949958d8e) (w 0x26663358318932f 0x81a4cdc52f0b71 0x1dbc37e48ad915a 0x26762f388368dfb)) (q (w 0x1d9a4cfc51b0c31 0x8bc3d147678c82 0x26860fd82310fd2 0x18d24c1c6411305) (w 0xb7c41249a38ad6 0x269e2618646934b 0x16aa4d4c3ff092d 0x137c22149ab8ad6))))) (q (q (q (q (w 0x1c9e3b48726935b 0x124a44dc89b0329 0x12941b649af894a 0x26ce251848c9363) (w 0x11224dac4a50919 0xdb24dbc023004e 0x9c22349b98846 0x26b64d684909377)) (q (w 0x12424dec38b0885 0x6c42a149bf8782 0xdb24e0c5b90b7a 0xdb24e1c425072e) (w 0xd2a4e2c45708ba 0xe241b6434b83e6 0x271e2728447077e 0x27261b684230921))) (q (q (w 0x185a4e5c46d06d9 0x98416649cd92ca 0x27460b08310939f 0x179c30b89650b9d) (w 0x275620f836c93a7 0x188c31582a50c15 0x276625189b093af 0x207a485c90b0ed9)) (q (w 0xad24edc81d09d2 0x179431149239246 0x1dcc2d4862f0a36 0x18aa4eec6410e8a) (w 0xc324efc2cf0a36 0x6d42a049e18536 0x5724f1c6230c4e 0x1ada4f2c12301b2)))) (q (q (q (w 0x65235bc51d11fa 0x226c16648fd8352 0x25d4136892293cf 0x44af86ec9247) (w 0xb401586ed86ca 0x3d407b80b3015e 0x16742cd84f08167 0x98c135896092bf)) (q (w 0x27a6153860c92eb 0xf741b649eb8c76 0x27be27385dc93db 0xca24f8c2830599) (w 0x65416249f38506 0x17024fac16305e6 0x109431f49f78442 0xf5c2d7836d13f3))) (q (q (w 0x27ee335831a8b5f 0x27f63cc822f0fc1 0x124a4ffc3ff0885 0x176a500c4af074a) (w 0xfec2488a03884e 0x188c0da8626940b 0x26f64de8448940f 0x57a504c0710f25)) (q (w 0xf2c046465d8cba 0x166449343cb878a 0x26fe4df8496924f 0x282e05483230251) (w 0x283626480c30289 0x1a32507c2830bc5 0x179c44a4a118eee 0x285649487809427))))))) (q (q (q (q (q (q (w 0x285e1c983890a2d 0xc7250cc4ef0bb5 0x41c5068a1b91d6 0x287e22f8442943b) (w 0x12442468055075d 0xad445381489443 0x28960fc81669447 0x1822513c64d06ad)) (q (w 0xd5a514c2a10bae 0xf9243fc65110fe 0xdac1b484e502a2 0x28b61e4858e9457) (w 0xc562a983150ba1 0x1532517c2590b75 0x14b42df4a318ad6 0x1c4e50887129467))) (q (q (w 0x1d343c2c7850c85 0x88428d85be9423 0x28d6175835b0c32 0x27b24e5c4691395) (w 0x7d451649ed87ae 0x51251bc5bf0b72 0x1a4c0a34a39820e 0x1b7437f46938c86)) (q (w 0x28ee00083a30cc2 0x177251ec57f0abd 0x9842ef4a3f8506 0x222c0a24a418bca) (w 0x291645382b49487 0x291e21988fb0291 0x144a524c1df13e5 0x29360c28a4b8a62)))) (q (q (q (w 0x1ddc527c7810c85 0x290a529c77514a3 0x1a44464a558232 0x1dd43bb878094af) (w 0x1e06529862e8eeb 0x292a37ac6f506c9 0x292e0b38591030e 0x1392444c8890e2d)) (q (w 0x16cc3114a5987a2 0x1c3638e870c8b67 0x1dd632187750c69 0x1e2252dc00703c1) (w 0x2976321831f0cd6 0x1b3a52fc87b144d 0xad43c486cf8dd6 0x942214a618c86))) (q (q (w 0xbc0464a638882 0x298c1bf8440805f 0x299e225844094cb 0x169c3a5ca110e95) (w 0x29a622f89e29423 0x652535c45f09c9 0xb141638a6d8046 0xb1c0b18a6c94df)) (q (w 0x3440a24a6d858a 0xf241e384e494e3 0x223e447861894e7 0xb2a53ac51d09f9) (w 0xbdc1624a77835e 0x29ee05382c694f3 0x14d428981a90c55 0x17f413d85dc94fb))))) (q (q (q (q (w 0x2a062cc864694ff 0xad2378c6f106c9 0x9c1be4a8381a2 0x2a1e2888a858a26) (w 0x228628888a10a31 0xc7436aca510da9 0x2a26190828894a3 0x188a545c52d0c45)) (q (w 0x17e431f4a8d8842 0x26d61d289b4951f 0x18ac548c1ad0a81 0x17f413d85de9527) (w 0x1bce3798364952b 0x176c2f182a10c19 0xd9447786a6952f 0x140c0cf852a8d4f))) (q (q (w 0x117c532419f89fa 0x2a6626c862691df 0x1c5a54dc46b0c4d 0x49c24b47178e3a) (w 0x2a762c989c08e3b 0xc6a05bc0b70855 0x115c532442b8daa 0x157c02b83ac8dab)) (q (w 0x5a41624a9f8ac2 0x2a8e25a863e9543 0x285423f4aa58bfe 0x14b42dc4a158c86) (w 0x2aa60b484fe954f 0xb12555c2d906b5 0x189a556c2c70046 0x6ac4634aaf85f6)))) (q (q (q (w 0x286050829e8357 0x27aa14fc4cf1351 0x133453548c7884e 0x221632788849353) (w 0x231243cc4c710f1 0x13344d948c58c9e 0x27ae25b8a2a9367 0x16ba515c4cf1359)) (q (w 0x197c00044dd89ba 0x197e33080008b5f 0x5a000c65b0001 0x19f404e40178cde) (w 0x196e34b815e813b 0x57a330c69902bd 0x1a740af466f8d36 0x57e34f815e8cfb))) (q (q (w 0xd9214cc6c30531 0x1c0c20d43658dde 0x190e3c486428837 0x1a1a32ac78b0ca9) (w 0x1ddc20d46878eee 0x1a063b486808837 0x19da04ec7690139 0x1bac33d46778e9a)) (q (w 0x1a0e37586828cf7 0x5a344c6eb0d11 0x1bac14c40178dd6 0x1a5e3b7871e8533) (w 0x1aa234cc76f0ded 0x1dc4330469b8ede 0xd963b883648cc3 0x19ba000c7630001)))))) (q (q (q (q (q (w 0x1d8c378466f8ec6 0x19f63a1867c8d3b 0x16ba34fc71b0e01 0x1c6c37945af8e36) (w 0x197e36e865e8d53 0x26ca361c4211451 0x132453846dd87ea 0x13761ee84dc8dd7)) (q (w 0x1bbe227844d0d51 0xc6a378c5b10c45 0x150c2df46f391d2 0x1bde2c781f502c2) (w 0x18c2380c10f0635 0x1c6e5278703921e 0x1c7e20480ad0bb9 0x1d0e29185251125))) (q (q (w 0x1d3600280a713cd 0x1d8e00380ab12b9 0x16aa3b4c9fd06b1 0x1c4c0a3474b8e96) (w 0x1dc62d786c08edf 0x1dde44386691419 0x59a3c4c1070635 0x1bcc346478b84b2)) (q (w 0x26ce36782b48de7 0x27024f3c1090dd5 0x107c5014a298b0a 0x177421085e29407) (w 0x29c62ca864694d7 0x16e42df81f50b1d 0x16360fc858c9563 0x32432f4aa39546)))) (q (q (q (w 0x2a2a559c149019e 0x239431a4ab58bf6 0x2ade480835a91cb 0x18c255cc0a70811) (w 0x13643234abb8cb2 0x2afe1f385de957b 0x2832560c1690a2d 0x9844f74ac38212)) (q (w 0x1dd62b5877493df 0x1d2a562c52d146d 0x37c004474b8ad6 0x69c1624ac781ba) (w 0x4041f384909593 0xa0c4ae4acb8866 0x2b3e1df848c959b 0x129426589a907fe))) (q (q (w 0x2b4e1bc844895a3 0x18ca56ac4691569 0x23b423f4ad794a6 0x11fc495843295b3) (w 0x24ae1f784510186 0x2b6e181830702cd 0x18ca56ec90106ad 0x21d41ab4ad995b2)) (q (w 0x2b860f8859095bf 0x2ec2234ae38ace 0x22ce13088b295cb 0x1cba573c5e50b95) (w 0x1d4c2e54ae98d52 0x2bb65388a6495d7 0x224a577c3f514c9 0x1732578c5730ae2))))) (q (q (q (q (w 0x19ac3804af384c2 0x2bde061888c95eb 0x180c57cc58d0c7d 0x2bf6301863e95f7) (w 0xd6a57fc3e70885 0x127423f46e98dd2 0x2b43a64b018212 0x2c0e1b784488e9b)) (q (w 0x25e2582c0210891 0x197c37d4b07878e 0x17fc1fb80b69613 0x2c2e3318740816f) (w 0x25e44fcc42313f1 0x2c3e2b5862e961b 0x111c22080a70819 0x15d639f85749623))) (q (q (w 0x2c4e1c683890b71 0x2c562de83930b75 0x220245bc379116d 0x13bc54b48818b32) (w 0x2c66277855e962f 0xfdc2ed4b1b8b32 0x36c2234b1d8bfe 0x2c861e183ae963f)) (q (w 0x2c8e2bd83a50abd 0x2b4a469c59311a5 0xed42a64b2581be 0x133c3234b27877a) (w 0x2cae2f38b0e9653 0x2cb609383ab0925 0x2cbe09383ab0929 0x144a050c0a101fd)))) (q (q (q (w 0x29b2598c519071a 0x2a7a536c60d1182 0x2cce2778b190782 0xa3259ac379088d) (w 0x2ce61948b37853a 0x110259dc37706d9 0xe544694b139626 0x15e45898b3d8722)) (q (w 0x1b7c1ad4b138b26 0x124c055840a967f 0x1d8e05687629683 0xe245884b438816) (w 0x14bc5584b4586d2 0x2bfa5a3c3670b2a 0xf9c2e74b498176 0x2ec4464b4b84c2))) (q (q (w 0x2d3e2c28978969b 0x2ac5a8c3af0925 0x2d4e510840b000e 0x234c54f852f09e5) (w 0xb125aac5790b26 0xb3c1ab4b578506 0x12c4256836c96b3 0x159c1e48ae0895b)) (q (w 0x1aac0e444b18abe 0x9c0c84ae18cde 0x2d762c2863e96b7 0x2d6e2898b5b0a21) (w 0xb34165829b051d 0x2b162ca8ac496bf 0xdb25b0c53706d9 0x78222cc46308b2)))))))) (q (q (q (q (q (q (q (w 0x37c59a4b6380a6 0x14441c58a8696cb 0x11c4235836c96cf 0x11c621389d688d7) (w 0x1f7e21183c50fbd 0x2da61b4853713ad 0x16e25b5c9d514c9 0x182c3134b6d8af6)) (q (w 0x2d065a0848c96df 0x5225b8c3090c55 0xb2a077c08b01de 0x6425b9c4470a16) (w 0x145401181a9057e 0xbd43124b75888e 0x16bc3524b778c0a 0x28f61d28a3c96f3))) (q (q (w 0x28042bf83250ac9 0x280651e8645074a 0x191c51ec59909e5 0xe4c4eb4b7b9402) (w 0x1d542e54b7d86d2 0xbd43134b7f8f06 0x2e0e153860a9703 0x14d45c2c2ff0c55)) (q (w 0x2e260d7862a970f 0x164c5c5c5390b76 0xf044d44b8d8af2 0x58c3054b8f877e) (w 0x27b44694b918a82 0x2e561e885be9727 0x2e025b6c9ed16d9 0x29f45ad4b818bfa)))) (q (q (q (w 0x2e6620285e2972f 0x12325cdc0c10289 0x2a3a5cec3c90786 0x2e7422c4b9f895e) (w 0x191a5d0c3ff099e 0x2e845cf4ba38b3e 0x16145474b9f88b2 0x1c7c2ed4ba186da)) (q (w 0x2e961418a6e8e3f 0x189a5d3c1f103c1 0x198435c46078c0e 0x180c4f14245848a) (w 0x1bf41d146b986d2 0xc045cb43a3922e 0x2bec1b649178c56 0x2e5e1c9862295f7))) (q (q (w 0x24345d4cafd06d9 0x51c0828ab29757 0xdb42bf8978975b 0x47608e8490975f) (w 0x59a1b2c3650df1 0x198a37cc343067e 0x13fa5d8c237047a 0x5220b7c52502de)) (q (w 0xf044dc4bb381a2 0x2bfe57f847e976b 0x2ede20180dd0885 0xfdc5dcc5fb0bb5) (w 0x2ef630d871e9777 0x15e459e89f906d9 0x2cf60d785be93f3 0xa2237bc3c30ded))))) (q (q (q (q (w 0x1bdc4e04bbf853a 0x2f0614383288def 0x11fa4eac3c113a9 0x1074206476f8ede) (w 0x14441ca88a09787 0x2f1e3868758978b 0x2d3a5e4c5e50b9d 0xc2c3154b4f86d6)) (q (w 0xfbc2194bcb8a6a 0x30c1f78a46979b 0x2ebe4788bae948f 0x188a5e7c2610589) (w 0x18143134bd18c6e 0x2f5656d862497a7 0x1f7e31f87df0c45 0x288a5ebc57f0c7d))) (q (q (w 0x2bac3834a238182 0x2f661b0862a95d7 0x16142dc861b0c7d 0x2f7613689fa97b7) (w 0x182a5efc3070c55 0x2f8e3128be1884a 0x22825f2c10f08fd 0x29c0044be789de)) (q (w 0x11842234be98046 0x2fb617587fe97d7 0x159a5f7c1db0651 0x6ec10d4bf189de) (w 0x149c2948af097e7 0x199e33389aa97eb 0xd5a5fbc09704e9 0xa5c3194bf985c6)))) (q (q (q (w 0x8a432d4bfb86ae 0x23441ac4bfd8446 0x44c08b85ae91a3 0x12ec25b836c97ff) (w 0x300617083568977 0x300e111822902bd 0x176a602c29d0651 0x872603c425083a)) (q (w 0x13bc6034c0980f6 0x303620e84089817 0x272a211c4231361 0x144a4d8c46916da) (w 0x107455c4c0f8302 0x15841e183ac9573 0x6b40cb4c118ace 0x2c642778ae29827))) (q (q (w 0x2c661ca836c95c7 0x305613e85fd0bb9 0x59a60bc1810431 0x306e1968c198656) (w 0x81a60ec1f30b79 0x131c0a34c1f8466 0x2ec4d94c218212 0x253c36989a29367)) (q (w 0x308e48684908da7 0x188a612c1690411 0x2e444f1447188e2 0x17943144b9193ae) (w 0x30964848c24984f 0xb3c2e5895b056d 0x256e311862b0bca 0x30a62208be9088d)))))) (q (q (q (q (q (w 0x1ca615b87290a05 0x30ae0b0824b128d 0x259644289650b95 0x22b64d581c51159) (w 0xd3a4e4c9bf1391 0x30be0f98c2d853a 0x111a47bc8f706b5 0x2940044bc39786)) (q (w 0x176c15082889863 0xe2c1bf4c338bc6 0x30de2248443186b 0xffc2f14c398802) (w 0x176c15085e29877 0xa242f14c3d87fe 0x2ce261fc3ff187a 0x199c1ac4c4183b2))) (q (q (w 0x165c32346678482 0x31161d7848e9887 0x23da623c18b0595 0x6b40c848f785b2) (w 0xc720c8c5110a32 0xf242c84c4992d6 0x25ae4b583189897 0x2e9c2af4c4d840e)) (q (w 0xca44024ba78ace 0xdb2627c26104da 0xa3c1634c5186ea 0x2d7c0ca81630352) (w 0x5d40b6896098a7 0x315e27485ca98ab 0x1e5262cc6d70b9d 0x9b42e74c5b8466)))) (q (q (q (w 0x179455d85a898bb 0x317e31586270a36 0x173a1b2c36506e5 0x24241024c618ea6) (w 0x319613682b298c7 0x111a555c2311555 0x2e8a633c395071a 0xd741864c698986)) (q (w 0x31ae3138a070546 0x30d2636c63b1705 0x30d622484430042 0xe9424983c90ac9) (w 0x31c60fc859098df 0x14624b5c96b0415 0x269a639c01f0042 0x17e42ed4c758b2a))) (q (q (w 0x2246228889098ef 0xc645e7c169179d 0x31e6484866b040a 0x273a63dc52d0a25) (w 0x13a442449cf82d2 0x31fe2b5863098fb 0x16e02d805d12c1 0x16e202ec4e90b99)) (q (w 0x2c643124c818a6e 0x2a242b24b19919e 0x15fc31f83c1053a 0x121419085649513) (w 0x19142494c838c7e 0x12243234c858ace 0xc8c64245558aaa 0x320c2aa83210c7a))))) (q (q (q (q (w 0xe5438f8625119e 0x2b4544836d08b2 0x301c2fc85dd0bb6 0x2a2619c81668aab) (w 0x189c50388cf0536 0x17742ed80ad0aaa 0xf0c2b345558bf2 0x10e438f4c838ac2)) (q (w 0x176c2ae83a50c8e 0x1ad4105455d980e 0x321603887988d6b 0x321e21c84cb0e3d) (w 0x32262ed8c070c8e 0x4ba645c45f0e3d 0x8c440b4c8d88be 0x117c4d7871e991f))) (q (q (w 0x3246603839506da 0x117c072837b0051 0x24141054c9388de 0x32243228c90920b) (w 0x301c1b683270aba 0xe542a081630512 0x15762ee85db015a 0x322a483c173120d)) (q (w 0xdb4641864518de 0x10ca644cc07072a 0x194c5554c9181a2 0x324440c87b51557) (w 0x1a3c43987090dbe 0x1a441887f3028e 0xc8c6444c939926 0x177405681630512)))) (q (q (q (w 0x176c1ca855d0a82 0x132c1d289ae8abb 0xc1c0d98c92935f 0x242b2858302ce) (w 0x26bc5968101064e 0x1f844e58423074a 0x11bc323859b12ae 0x112c1f3846d0996)) (q (w 0x18944678c8d0536 0xffc2ee80ad0aba 0x15766038c8b0bb6 0x322640281070f99) (w 0x322e40781070fad 0x301c2ed8c871501 0x6bc312455d8aba 0xdb429e8787190f))) (q (q (w 0x159c60a81d502ce 0x1c7c59184891632 0x157446e85930872 0x17742ed80ad180e) (w 0x164c2be85608873 0x7540fc85608913 0xa6c0b388cf0abb 0x2b421c8a070c4e)) (q (w 0x26a23c3c5dd0bb6 0xd9c2aa83370982 0x278c1ff839306d2 0x233c0ea84890b32) (w 0x281c313829b02ce 0x188c2ee85db015a 0x13922aac7870872 0x7e42b24b19890a))))))) (q (q (q (q (q (q (w 0x155438f8b191927 0x16644f183690726 0x75424487870c8a 0x188c467829b02ce) (w 0x2b421c8627140e 0x158221cc5dd0bb6 0x190a2aacc8318e2 0x16bc35647879332)) (q (w 0x85c2ce81969333 0x107c2064b198436 0x35c1664c95890e 0x165c6154c978312) (w 0x177453588c09857 0x326e2cb82189933 0x146264ecb3106f9 0x107c2044c9f89de))) (q (q (w 0x328e0fc863e9943 0x1582615c5871855 0x166c0e88ca58b02 0x32a62cd8646994f) (w 0x32ae0d781a9042d 0x177207ec0fd1851 0x319c2a14c2992be 0x32be4f685be995b)) (q (w 0x32c6221861f0bb5 0x2c62659c5790b75 0x26fc1d74cb59956 0x6241664cb7892e) (w 0x32ee2cd8c109973 0x20ca65ec5990a2d 0x179c42f4cbf933a 0x1ea42f387a49983)))) (q (q (q (w 0x164c2ca84f09987 0x331e27487f8998b 0x22a265dc1db1975 0x179455f48a98b36) (w 0xd9c1b484c0957f 0x110c53180e09993 0xf641ef836c9997 0x74011821c87b3)) (q (w 0xb146188645199b 0x7442444ccf8596 0x189c1ca8a9099a3 0xda45494cd38c4a) (w 0x2a4e669860b084a 0x335610e804f03c9 0x4ba66bc51d0b51 0x2d1a66cc4c30892))) (q (q (w 0x2faa5a3c36913da 0xa9c4c44beb899a 0x266e2ca899a99b7 0x337629685950b75) (w 0x4a266fc4cb1441 0x16542a14ce180aa 0x572671c5bd0b82 0x27b42724ce58676)) (q (w 0x339c3228cae99cf 0xf861f0836c99d3 0xdfa477c4cd11dd 0x33ae2068b11000a) (w 0x2846325856b1421 0x18840da83950a89 0x33be0e2854e99db 0x33c61ca838b1101))))) (q (q (q (q (w 0x33ce1be80050811 0xdb267ac2cb0511 0x1e1267bc57b0a5e 0x1eba44cc4e91132) (w 0x1eb267cc81308a2 0x18aa67dc7ff08a2 0x2b41474cfd85f6 0x340615085d719ff)) (q (w 0x340e1b4836b07c9 0x11c44eb8d0589ca 0x342615082c49a0f 0xdb2680cd01058d) (w 0x121c2528441071a 0x1b7626584e50dba 0x2992685c66d0c61 0x13fa686c441071a))) (q (q (w 0x13c10c47258e4a 0xb14052828e9a1f 0x343c10e4d118596 0x344e1f18c849a1f) (w 0xfbc5e68bc70ba1 0x6c40d6821c978f 0x345e29c89549a2b 0x3466220838d0c55)) (q (w 0x13c468dc18102cd 0x347e08387c69a3b 0x2ae2211c45d0845 0x109c6364ab9887a) (w 0x32560558c9498db 0x2c8a438c4cf10e1 0x166c4904b238b26 0x2a9e2ca8aa69243)))) (q (q (q (w 0x24f2690c64d06b1 0x192c4d5493d8b2a 0x1b6e32486da9357 0x32424d1c64b1345) (w 0x13145e64c918992 0x305e2ce8c16979b 0x32e2659c5931965 0x116c05b4cb981be)) (q (w 0x2c062638b00816f 0x22e25a2c3911689 0x19245fc48b9898e 0x2ece2648bb297f3) (w 0x24aa68cc4631a31 0x164c4d8492b898a 0x1b4e32586d29363 0x345a333c6530ccd))) (q (q (w 0x193c44f4d1782c2 0x284e3248a12913f 0x2db24acc64d12b1 0x19345fd4b6d8b26) (w 0x291e2638a4697f7 0x1dda559c4c91565 0x192438d4d238992 0x317e3258c5e8e37)) (q (w 0x20251ac6511469 0x39a03fc07f0006 0x26d2040c0e5000a 0x12fc05b40e58996) (w 0x39e3278b2a816f 0x2b8a25fc64d11a1 0x1c62048d18b32 0x2b8e2cc8b32936b)))))) (q (q (q (q (q (w 0x2f9a595c36716a9 0x19344814b338b32 0x2f9e326878696ab 0x271a456c64b1159) (w 0x19cc03b49c7899a 0xcac30640778002 0x18342ee46738662 0x745824c4194d6)) (q (w 0x34960c48b5e960b 0x4a600180050251 0x2a1644084ef1509 0x304a693c4e909fd) (w 0x2aba285c0270a16 0xd9c2c74d299396 0x34ae14e82c68b1f 0xbdc696c2f302cd))) (q (q (w 0xa3c00281949a5f 0x34ce1bf84469a63 0x165c0c5817f128d 0x34de00e82ca9a6b) (w 0x150a69cc4db0c8d 0x62c66945438b1e 0x151269dc2cb0b1f 0x21ba69ec5131662)) (q (w 0x139269fc85b0a3a 0xda41b5841f07ca 0x157c02b81e09a83 0x1a8c0bc41e18ac2) (w 0x1a8e28785dc82f3 0x350e31282a1058d 0x351642b851d10d5 0x211264ecc9d0a31)))) (q (q (q (w 0x16f26a3c8410bce 0x23b43194d499a72 0xe6401c48ed9602 0x353626584929a97) (w 0x34e26a7c0db058d 0x136c4a24d518b26 0x354e1418c98928b 0x13c26aac4e30b81)) (q (w 0x2d5c6abcc41030a 0x13345384d598506 0xb9405882989ab7 0x26bc2c885648163) (w 0x127449542998756 0xf545784d5d8212 0x358613c81669abf 0x21926b1c4210c15))) (q (q (w 0x213a6b2c8690bce 0x2f326b3c7db093a 0x33ec3fa4d698186 0x35ae2138b9099f7) (w 0x178a6b6c51d0c29 0xffc2ed4d6f8156 0x35ce1ff8a629ae3 0x35d608281030cbd)) (q (w 0x1c726bbc5e51ae1 0xcdc6b0471d8756 0x196632c89aa9af3 0x15926bccd790651) (w 0xca251ec563147a 0x8c1634d7b8146 0xb1a6bec28316ae 0x35fe01181831ac2))))) (q (q (q (q (w 0x110c224838b1371 0x36062288bcc9373 0x18aa69bc01f1a6d 0x38a6c1c3930722) (w 0x182a6c2c45f08de 0x87a305c28304f2 0x166c2b34d878312 0x22a42cd897e9b13)) (q (w 0x150e2a189549b17 0xb126c6c0dd058d 0x6146b04d8f8316 0x1b6a6c8c2c70596) (w 0x18ca529c64914a6 0x1dcc55fc47f157e 0x364e443877d0e2e 0x14e46cacbe319f9))) (q (q (w 0x18945f0862a9b2f 0x366e18385351b33 0x2bc45fa844f0c25 0x9b415a4d9d8c92) (w 0x342e68585cc9b3f 0x368617a82ff02cd 0x368e0298057053d 0x4041f38c59063d)) (q (w 0x59a62cc493091a 0x5cc3f94da585ee 0x41c3e84da7905a 0x36ae0a388b91b53) (w 0xc6c0e281070fa9 0x36ac34688e90632 0x36be2fc86249b5b 0x35526d4c1191b51)))) (q (q (q (w 0x14e4312862b0c72 0x35561ae86f904b2 0x5cc67789950565 0x2ba24cac26d09d2) (w 0x68c29583b70826 0x154c2e885cd070e 0x265410284ff0a06 0x225c47984e9038a)) (q (w 0x1b1c3a986cb0e72 0x26560b9826d0566 0x1f824c2c5931309 0x3043da4ae98b2e) (w 0x7143fd4db181a2 0x79410d4db38fde 0x1f226dac003003e 0x30c4034db78212))) (q (q (w 0x30c3fa4db98f5e 0x22e26d8cdb10f5a 0x1eea6ddc2071162 0x1c43d04dbd82b2) (w 0x36ee0388dba9b7f 0x2162631cc630c85 0x36ea6e0c7ff02e6 0xffc4d64dbb838a)) (q (w 0xe5443849ad899e 0xe444384dc3871a 0x141c6864dc58712 0xdb45da8a0310e2) (w 0x12444df829f1b86 0x2ca25dac3ff099e 0x192c3c24dc792be 0x372e06882b69b93))))))))) (q (q (q (q (q (q (q (q (w 0x27ba6e6c1071735 0x185445f84ff0bca 0x27be43e86650e4e 0xd62652c1d51949) (w 0xb641ab4dcf8462 0x374e6bf82ca9ba3 0xb126eac26b0571 0x14d45ef4dd785f6)) (q (w 0xc1417a80e09bb3 0x2c026edc0070006 0x1cc2d74ddd8e26 0x31761f78c5c9bbf) (w 0x1e464d087911041 0x2686329865110cd 0xa226f0c56b19dd 0xb6c55b4de3800e))) (q (q (w 0x127432688ec956f 0xc14185816691db 0x28042cd8b629bcb 0x177a500c55f0aca) (w 0x2942214b638506 0x257c2ad81e29bcf 0x27460b289d083c7 0x4646f4c071028d)) (q (w 0x1d865d887609bd7 0x17d26f6c0430395 0x159a2fac2970ec2 0x37b410447618756) (w 0xa9c6204ded840a 0x81c007817c9bdf 0x5fc0b3417d840a 0xce419a81669be3)))) (q (q (q (w 0x37d66b082c49be7 0x32726fbc7390a9d 0x45432b4df998e6 0x37f629686249bf7) (w 0x15d26ffc46f0c4d 0x33dc2de45758cde 0x380608387ce99ef 0x24c2701c24b02cd)) (q (w 0x1d0c27f4e058986 0x15ec1d285629c0f 0x178c53584089c13 0x38360b482b89c17) (w 0x152631a85490901 0x2b661f385e515b1 0x2afa707cad513d9 0x2fca55fc90f1252))) (q (q (w 0x335460b4bf380d2 0x38460b48216982f 0x59a709c0cd0cad 0xd1e1a38e158692) (w 0x16f270bc4d50c8d 0x7c6094e1993da 0x386e2c289ca9827 0x1242209c4130bed)) (q (w 0x14dc65745f78996 0x387e136842a9c3b 0x2d52710c64f1ad9 0xe1c2954e238462) (w 0x37ea712c4ff0a06 0x389e32d8dfb8222 0x38a6038815b0f35 0x25d2709c0c71c25))))) (q (q (q (q (w 0x6f40e1817102d6 0x1e1e0e287869c57 0x26aa47ac0bb11e9 0x1a5c2754e2d8466) (w 0x104c2e844eb8cb6 0x14d45ea44138b9a 0x377e03a8dde9c5f 0xa22718c1bd0409)) (q (w 0x377c3904e33815a 0x164c2de472189da 0x377c0af4e358af2 0x32f427a85149c6f) (w 0x22c645882069c73 0x2d8271dc4ef1939 0x38f62de85bf0b12 0xc621f0c3db07c1))) (q (q (w 0x95c0b34e3f838a 0x33346184e4184b6 0x62c62382c51a1e 0x334c1508a92988f) (w 0x22ce459831a999b 0x1742667cd0f199d 0x8845ca4cd389d2 0x15041ca8626972b)) (q (w 0x22ba721cb770c0a 0x2c2c2bb49019202 0x380670088069617 0x15da722c2311205) (w 0x154c33183b70e82 0x1cc4712474199de 0xa7415182c49c8f 0x22e016808a9c93)))) (q (q (q (w 0xdb2725cddf1805 0xa145cc4e4d8a76 0x393e0bf8d109733 0x22ea728c1691a21) (w 0x29ba624c1c51892 0x394e17d852d04a6 0x39563ec85e70fb9 0x9da72bc2db0f8d)) (q (w 0x8bc4c042778ee2 0x26061f785ce8ee3 0x372a6bcc11f1af1 0x7bc1a748a7914e) (w 0x16bc6014e598652 0x39761f38b629cb7 0x1f8272fc8891601 0x25c13b4e61843a))) (q (q (w 0x398e0b987e084ef 0x1baa732cc851119 0x237a733c0d1148a 0x24743f04e6980e2) (w 0x39ae168865a923b 0x39b62eb85d90871 0xdb4737c53d0c55 0x7e40f98cdc9ce3)) (q (w 0x39d6038888c9ce7 0x1fca734c22f1cd1 0x14e46b04e7781a2 0xa9c0b34e79865a) (w 0x39f648a87e09cf7 0x20d273fc07517fd 0x109c3054e8185b6 0x3a1663686269d07)))))) (q (q (q (q (q (w 0x25463be86df12a1 0x1eb2743c2d90fe5 0x1ec23d6c96d17da 0x12224b6c96d134a) (w 0xc1431349a583aa 0x17e438f4bed8c0a 0x3a2e6ba86f49d13 0x3a362fc8a0702cd)) (q (w 0x3a3e3d382db0f25 0x3a461ac8357045e 0x2c8602b85571641 0x27e04f84290171) (w 0x10a63eb81091095 0x81a749c6570e79 0x309416548cd919a 0x3a5634a8c20984b))) (q (q (w 0x317274bc1071485 0x290a36bc9930dae 0x2ec6124e999912 0x28e2612c88d0c86) (w 0x9842154e9b9166 0x1a4e64486929d3b 0x344274fc0711849 0x7fc45c4ea1830a)) (q (w 0x221c5aa8a510cd2 0x38d441748b98232 0xb3c1654e359062 0x3a96296862a9d47) (w 0x29ba753c6691841 0x140954ea99ac2 0x19142ae4eab8006 0x49c09280088abb)))) (q (q (q (w 0x14d429c88549d5b 0x3abe0b481730372 0x4c2758c2a102cd 0x189a098c003000a) (w 0x6b46884eb38c06 0x218275ac62b1232 0x8c455b497392e6 0x193445c4eb78ca2)) (q (w 0x3ae62c885629173 0x82a722c6531c89 0x144a5e7c319179e 0x3aee32281b50352) (w 0x30426fcc6451bf1 0x6bc1874c118c8a 0x3af62fe8626861f 0x15ac4184ebf860a))) (q (q (w 0x395c3ed4ec1905e 0x3b0e74087f29caf 0x3b1613683ef0ba1 0x19142b081ef03c1) (w 0x176c71985dc9d8f 0x238647087ca9d93 0x39c2652c6451949 0xf9c24a4e718d72)) (q (w 0x3b2e1b38b32892b 0x59a766c585154d 0x3b3e0d881ed83da 0x59a768c1731a4d) (w 0x41c0a34ed38686 0x3b5e1678d9e9dab 0x1e8274ace950e31 0x1e6276cc80d1bd6))))) (q (q (q (q (w 0x369c1044deb9bd6 0xa9c2ee4edb9212 0x253a76fc29d1dbb 0x71442e4ee1820e) (w 0x2846a74ee3901e 0x7145e740a181b6 0x1a44479868d11d2 0x25ae0e2896a979f)) (q (w 0x1e6262dcc5b101d 0x1f32772c8310466 0x41c3c74ee79842 0x3ba664582330f2a) (w 0x28e276cced91091 0x39d43cd4eeb8176 0x1ecc0618e989ddb 0x19ec0774eef9052))) (q (q (w 0xbd45e940ef8d2a 0x1ecc6448a0c97a7 0x3bce0618a389de3 0x3bd606180710291) (w 0x51c50680710f19 0x3be66f4879a9def 0x20ba075c0eb026d 0x4243e6496b92d6)) (q (w 0x3bf676088369df7 0x18d277fce491a21 0x18ca780c8371d82 0x3c0e42288431a8e) (w 0x2b2a782ca7f02cd 0x2b2e3c18a430e12 0x2e94196850f1e09 0x3c1632382fb16ae)))) (q (q (q (w 0x2f04507855b1599 0x38c003874d0146 0x35f432382c7030a 0x291a566c28316ae) (w 0x291e42887a900e2 0x7862c9857903c1 0xb2c2248027186d 0x3c2664481449e0f)) (q (w 0x1232785cc07152d 0x109443845598ab2 0x32642ef850d1182 0x109c510442587fe) (w 0x1502460c8c106d6 0xbec557862508c6 0x324e0eb8c929e1b 0x355e0b18d5714f1))) (q (q (w 0xbec6a9850f09e1 0x3c3e14182c713e2 0x3c3654088dd1e19 0x350e17d8d431b29) (w 0x37ae4028deb1055 0x3c464348a1310c9 0x3c4e72a88850fa5 0x3c5640a81c510c5)) (q (w 0x1d345af802718a5 0x110c78cc4471e2f 0x3a860b18ea09e37 0x3aa278ec0bb1cc9) (w 0x3652754c2fb065a 0xbec323832b0a12 0x3c4678888669e3f 0x15041b4839516dd))))))) (q (q (q (q (q (q (w 0xbec53782791b2a 0xbdc0b18d9696df 0x3c8605d8e989b2f 0x3c8e40281191055) (w 0x2ae42ed4f25828a 0x3c92793c5f91232 0x1474447488b9116 0x3c34150828e9e4b)) (q (w 0x14c44aa4f0d94de 0x3aa2794c16104b2 0x380477c4f2b9b2e 0x1f2408488089e5b) (w 0x2a4e5498d109e5f 0x3b52798c0270329 0x34c46884ed580e2 0x15ac66b4d3194de))) (q (q (w 0x3cce3d487a10f46 0x219442e8d6500b9 0x33062b58cc09e6b 0x215c42985e718fd) (w 0x236a79bc85510b6 0x236e23380db16e6 0x1f42349cc850d25 0xb2a5b9ca3910f2)) (q (w 0x15ac3c04f1d9e3a 0x6140d885129e73 0x5560aa87b29e77 0x212a79ec2331199) (w 0xa9c3124f3f9346 0x252c7164f419b2a 0xb342878c989c5b 0x352e0db8d4a9933)))) (q (q (q (w 0x35ca04fc2a9013d 0x7ec3c842a9899e 0x29362ca8a4c8f23 0x23625f8c59917e1) (w 0x166454248d98b3a 0x35ce0b18d9a950b 0x311a457c653115d 0x14e47294c478b3a)) (q (w 0x335e3278cd69b37 0x365a667c645199d 0xa8c6954d979aaa 0x350620e8d409a57) (w 0x3ad270ec3691c39 0xc0446d4e5385fe 0x365617d8d9491b7 0x2eb26acc1631ab1))) (q (q (w 0x17fc55144c98992 0xe461c88b7c9547 0x1dc25bec1631ca5 0x13145e347718ca2) (w 0x2ade3288ab6898b 0x28023a5c64b0e95 0x3c7c6fa4a018afe 0x32fc4424bad9ae6)) (q (w 0x21525e3c831105a 0x2d426fac8671e6a 0x32dc205841f06d6 0x2c140108bc296a3) (w 0x2f0e0f88166960b 0x36941638cff1e0d 0xcc41a1833f19ff 0x184c5fa86309b4b))))) (q (q (q (q (w 0xb9443e890f093e 0x284c3c18a4f14a6 0xbb46af449f8bce 0x16a42d685f30be2) (w 0x5225fac6130c32 0x9cc05d86c11bbe 0xfc41308293058e 0x1a541558b7f0b9a)) (q (w 0xb3c3c187550c86 0x1c457b87c287e3 0x1e8a6afccc30bce 0x2bda729c7bd1dea) (w 0x1e3c3d58af780e2 0x1e8457b87ba9d6b 0x3bd463f88369deb 0x1dcc34a8d5f1ca6))) (q (q (w 0x1ee279ac77d0c86 0x2a047a1c79f15ee 0x357c34a8e53113e 0x1efa729cf350c86) (w 0x394c79ac7a515ee 0xbb402d80869ca7 0x3b405f80bd05ca 0x1df47768a130cea)) (q (w 0x1e6c41f80710466 0x1ed442287cf1082 0x2bdc42146759ca6 0x19d457bc7a70f82) (w 0x9841948cf88ceb 0x173c0dd8101020e 0x1d5421782071dee 0x1e0c44688f30d2a)))) (q (q (q (w 0x1c411987850c86 0x1f0c3de878d0bce 0x33e622887ab0f7e 0x2fc1e98e8b1df1) (w 0x190c77680ef0d2a 0x114c22a80710466 0x1ed43e7879b107e 0x3be57b867519f2)) (q (w 0x2260438b950111 0x3bd42748a711e85 0x3bdc08383f111ba 0x357c34a88951d6a) (w 0x3be79a80ef0c86 0x132437a84a114a5 0x113c22688870cd2 0x1f0c228878d00e2))) (q (q (w 0x3bc22887ab0f7e 0x894082896081df 0x19a402d80871df2 0x2fc05e80ed0cf2) (w 0x223444382e505da 0x16e3cd80711426 0x35d437a84a11e05 0x1dcc22984551df2)) (q (w 0x1df402d80bf0cd2 0x1e6c038888d110e 0x1ed442287cf1082 0x56c0ac8af701de) (w 0x231c565405b82a6 0xf9c3ce879516c6 0x19a40a4843300e2 0xb1a043c8870e1a)))))) (q (q (q (q (q (w 0x2ec6dc828306ba 0x1e9c228878c81db 0x3b40a4808700e2 0x19a477b8109020e) (w 0x56c0ac88871d6a 0x2e92043c05b02a6 0x16641968d2f159a 0x3cb43238f0f0c8e)) (q (w 0x221c44686690176 0x21c3cd807103f6 0x5640ad815300b6 0x21e2e4855280b7) (w 0x1e5202dc33100b5 0x3b60838db91cea 0x19a47968ef71d6a 0x56402d80ef910e))) (q (q (w 0x3bda02dc15302b6 0x221c75a866901da 0x12341428ce081db 0x2962112c5e30922) (w 0x6b478e42ed8932 0x7ec7958f4116de 0x3b402d815b05f6 0xfc60ac815b02a6)) (q (w 0x16c17d832d1759 0x56c0a980ed07e2 0x3c7c66640ed82b2 0xb2c1638d431cf2) (w 0x223433480bb1e5a 0x3b43cd8071110e 0x56c0a9805b05f6 0x5640a980ef0662)))) (q (q (q (w 0x2b3478240ed82b6 0x54c07743f185f6 0x56407683f102b6 0x1e8202dc1fb00b6) (w 0x71477180ed8466 0xfc632c80e681df 0x1136404849d0f91 0x113e4478a131a7d)) (q (w 0x1f74264c0711841 0x1f622e4c7a910a2 0x19663d2884d0992 0x19d644386691b55) (w 0x15440be83b30d4d 0xece2b581c51356 0x71418e88c317ed 0x1eea2a8c56b0f0e))) (q (q (w 0x211a33cc83d08a2 0x1f82353c7d3021e 0x243c78047cf849a 0x85c69b80e29083) (w 0xb141658321014a 0x54c1a687e102fe 0x1f3c0b0816302b2 0x2212426c2f700b6)) (q (w 0x223a4ccd70e92 0x13a44b248c38502 0x62c2ce8d3c92cb 0x20fc22887bc94b3) (w 0x223c2278d449597 0x20ec22887b8889f 0x1f6c0618e96911f 0x1df43b28bc6959b))))) (q (q (q (q (w 0x1efc36d87c295ef 0x2dbc2288f0296df 0x16b41e884e50932 0x14743be87450ee6) (w 0x2bdc4478acb0896 0x2bde65487e09597 0x2b364218acd0f81 0x19843688ef305dd)) (q (w 0x351c66182970472 0x113c44f8f130342 0x221c334877d0eca 0x1ef477987d685df) (w 0x215c24f87b88da3 0x1d9478982ef10b6 0x115457842ef8efa 0x185411f82e508a6))) (q (q (w 0x21143cd87b50c62 0x223c28e8ef11a8e 0x1d943b9866905de 0x8fe402877d110e) (w 0x20fc3de8c8b0eed 0x20145668acb047e 0x1f8211fc3511836 0x5640ad823f188e)) (q (w 0x21341ae835f02a6 0x251a11fc05b0556 0x310c3f042e58a86 0x8fe11f82ef80b6) (w 0x3c4224fc59b0ac1 0xcac620444f889e 0xa0c3f0895f0a87 0xbb44d145618c8e)))) (q (q (q (w 0x1dde22582ed9422 0x202c3dc8ef30fa5 0x1b4440747b59076 0x3bcc3ed46d1907e) (w 0x20ee42187c11026 0x284241fc3d50d51 0x2140a4484d810a 0x1e546dc8a1117ea)) (q (w 0x2fd242bc7af101a 0x22343c787d5109a 0x1d943a280c31de6 0x213644386690efa) (w 0x28445fa8085028d 0x213441e879b1c02 0x19a43be87650e8a 0x21466b479b910e))) (q (q (w 0x41c2b58a11028e 0x1e6c3c687ab0f76 0x1df43b2874510ae 0x21628e88870cd2) (w 0x1f743e18ef31029 0x1ddc33c479b908a 0x1e6c41d851d010a 0x54c0ad87b50da2)) (q (w 0x1df444387730cd2 0x16c2b087e11952 0x1f844988159047e 0x355c537408580b6) (w 0x191c1418d530b2e 0x21211fc8dd09e2 0x36fc612408585de 0x1df43a285a90ad6)))))))) (q (q (q (q (q (q (q (w 0x158674f87a685df 0x3cca33cce9f0f3d 0x1d142b086791d3e 0xb122b0c15b0efa) (w 0x31fc3d046799552 0x1b4611987a91986 0x9840388b4d058d 0x56c3688df50f46)) (q (w 0x1d4c3be87730ac2 0x8cc3d346d1949e 0x1584368886702b6 0x184463f88528ac3) (w 0x330430a46118a3a 0x1d943a286110b52 0xd92308c77d0ee6 0xf4c53a84ff002a))) (q (q (w 0x13a422a84530b5a 0x216c3e18d3f0f52 0x1d14308886d10c6 0x11563c187270efa) (w 0x1c45bf8b491119 0x217442a87a309d2 0x35b2308c8651aca 0x1154119879f1986)) (q (w 0x113c3b2844b0c22 0xb3c216815b0efa 0x35d437f83a088ab 0x28c41e981c702ea) (w 0x81c10481471842 0x1cd447986690e96 0x1e14443823300e2 0x13a43ed87a7149e)))) (q (q (q (w 0x2164430815302b6 0x1154435886f10ce 0x11563f080850ac2 0x103414c8d7f0011) (w 0x40419082811a82 0x51c16582c71e0e 0x221c44686690176 0xcb40ad8c8509e6)) (q (w 0x59a22ac08508aa 0x1b4617b8611865a 0x1f8422a86ff85e6 0xa0c278854288ab) (w 0x56c64288fe8a87 0x147455f87248e97 0x1fac3f687e7093a 0x1d2c3e287e50fd2))) (q (q (w 0x47c2738101024e 0x5a405d8c411492 0x363416389f50012 0xcb46978d7d16ae) (w 0x21422a82830a86 0x179c2748d0a88ab 0x1c9619589148a87 0xc8405d8a57042d)) (q (w 0xcac6f882c50596 0x1bfc22a832d0e4a 0x1bfe1b78ae488ab 0x11522b0c5610fc1) (w 0x17a41b2445582b2 0x1c9627488628bd3 0xb040568b030a01 0xa74688828f02d2))))) (q (q (q (q (w 0x28e41a087d48e97 0xd923cdc80d02ce 0x18c41dd83830be2 0x442b589a31422) (w 0x28e419e87d48f6b 0x22343da880d0f36 0x2ec0b4817f0a02 0x14743a582c7058a)) (q (w 0x1dcc3218695085a 0xcf63c187270efa 0xb1420881691c0d 0x13a4130826716fe) (w 0x294c318856d0ade 0x359442e8df5101e 0x1c9c79b833d10ca 0x293c3c187730ea6))) (q (q (w 0x1d2c33c433d8efa 0x34fc27487830e4e 0x21b4434886310b6 0x148428f88928cf3) (w 0x70477f816909fe 0x153c2f785ed164e 0x225c39c86310c6a 0x37242b584e90ee6)) (q (w 0x216440988610efa 0x19e419e886b10ce 0xcf604284550ac2 0x1dcc2f382ed10bd) (w 0x1d9430a844f0896 0x3bac22345218efa 0x29d40a9836f1caa 0x21b4431881509d2)))) (q (q (q (w 0x21428e86150a42 0x1df43b286430d2a 0x113c22587830e4e 0x148619e82cf08aa) (w 0x15863be87731e6d 0x1f5c2b684a10f01 0x114c13381530e86 0x1ef46fa880f0c2a)) (q (w 0x21944348d6510ba 0x59c0f385610a42 0x293c22787650ea6 0xbcc16784550efa) (w 0x20d419e82f705f2 0x17946b8844c867b 0x316a226c6310c6a 0x89c2a8844d029e))) (q (q (w 0x170c2b58cd7118a 0x2ec51c87dc829f 0x8140b482cb02a6 0x1ea2226c6951212) (w 0x3c54226823302b6 0x56c177444d902a 0x11340a7815b01da 0x19ac28e84f10556)) (q (w 0x1df43b987450c86 0x1aa41ea824281db 0x684337815f0d76 0x79c176844b1e4a) (w 0x147450883bb069a 0x18c42f989a30832 0x53e1a881530ad6 0xb1c2f08ab905d9)))))) (q (q (q (q (q (w 0x17946b8814f04f6 0x2142b58cd70c62 0x41c459414f8a3a 0x190c33586951472) (w 0x90c0a987dc8487 0x54c3ea42ed902a 0xbb40a7880d0486 0x1df43a2877301da)) (q (w 0xcf422a84f1010a 0x53e0e28c7881db 0x211c24e81530fa5 0x268c31885e51ae2) (w 0x214c2b5877d0ee6 0x214076824390b6 0x1f5a076c33d09e2 0x322c74d42ed82a6))) (q (q (w 0x190c33586950fae 0x11540768153101e 0xbbe1e9883e81db 0x1df479287730eed) (w 0xeee28e80ed059e 0x4645b9849d01d5 0x35c442481530faa 0x1a243b286150bca)) (q (w 0x190c3be8f250d2a 0x2141dd880d0f76 0xb3c19e845509e2 0x20dc28e80ed05f2) (w 0xcf427880850486 0x35c41ff88c081d7 0x43c2a48a508487 0x21a4121884b093a)))) (q (q (q (w 0x24a43be877310ba 0x3ac40782ed149e 0x1154278808501da 0x35dc6b340eb867a) (w 0x1dcc0a986350c62 0x21842b580850efa 0xcf4075886f10ce 0x316c74f40eb89e2)) (q (w 0x29ba076c7950fc2 0x51a121c74b12e2 0x1a546428c251dd2 0xbb63f0815b0c86) (w 0xbe607584551952 0x1e7a19ec5e71065 0x185428e89491bd2 0x190c34a815b067a))) (q (q (w 0x3ac57b877d0eca 0x20c417c8455059e 0x40451542f9906e 0x36ac0a380bb07fe) (w 0x1a540ad8c85111a 0x1f8404288050c86 0x115407582f91952 0xbe60b18e4e81d7)) (q (w 0x3ae41a815301d5 0x399405d832d1b21 0xd743f080eb02b6 0xbdc79d8c46867b) (w 0x13d419e8a590b3a 0x1a4a19ec0eb1502 0x24c419e87e102b6 0x355c60d433d81d6))))) (q (q (q (q (w 0x2afa1ddca810506 0x253c1308849093a 0x1a3447481071b5a 0xbb21e9c7cd1b56) (w 0xbb6075833d0776 0x1ea411980711199 0x1f7478a810702b6 0x11221eac869102a)) (q (w 0x230415e85db0a1a 0x32141e983ff084a 0x56c4028a810c8e 0xcf41dd87e105da) (w 0x1f841ea808501d6 0x3ac19e83bb1502 0x3ae0a980eb1262 0x2ec1638b4b1e0d))) (q (q (w 0x293c3a98c85111a 0x17cc05842ed8bce 0x2c411589628163 0x1f6442f87a5017e) (w 0x5a410582ed0f7e 0x24416382cb04c2 0x309444681470176 0x221c3348159190a)) (q (w 0x23743f086431212 0x2c61ae80eb010a 0x17445bf85eb04e5 0x16bc51586c107ce) (w 0x24405f8101020a 0x1c444681470176 0x1f0c3d485c909d2 0x218c42d87dd10da)))) (q (q (q (w 0x293c33487530162 0xaac0ac87e1110e 0x3ac04288dd0626 0x34c2058c15b02a6) (w 0x25c4115ca6f053a 0x3c2405d8f1a85db 0x221c3348a130896 0x2044770885e867b)) (q (w 0xb3c19e83bb8fb2 0x1f84321866b05da 0x3b543d442ed82a6 0x56c17688150fba) (w 0x1f84443866902a6 0x2c4075808511ba 0x2dfc2f782728163 0x21841f384e90ba2))) (q (q (w 0x16bc46e86c11456 0x4040838105109e 0x308405d80bd017e 0x19a43a9888d028e) (w 0x1e9c4438a4f00e2 0x5640ad87db0f82 0x3ac04282ab02a6 0x21643f5886b10de)) (q (w 0x2c60758a710162 0x20243e484c90f29 0x4146428daa820b 0xbb60ad88870cd2) (w 0x89419eca03152d 0x13c417683d387fe 0x8fc3f0808511ba 0x29c40a980b101d6))))))) (q (q (q (q (q (q (w 0x2160758c4301d6 0x212058c2f705f1 0x3ba452840eb8662 0x3a620a7c14f038a) (w 0x33fa11fc0bb02a6 0x1f8402d83431e42 0x21419f834501d6 0x896253822487ab)) (q (w 0x892212cac914dd 0x53c76c422587fe 0x3b444386430cd2 0x13c40ad82250fc2) (w 0x892076c7e100b6 0x53e1ff84a70ab2 0x20140a78c850ce9 0xd74076815b0c8e))) (q (q (w 0x3ac3f0805b068a 0x862076c08507aa 0x2c241b9414f99aa 0x5640a98eee87ab) (w 0x273c281444d81d6 0x111c1f3836f0ba2 0x2c437c444f8886 0x2c607580ed010a)) (q (w 0x17741308da90855 0x20d4402889f0bca 0x3ac0588225105a 0x3b42268ca909e2) (w 0x2012058c153010a 0x2b445a445381d6 0x35041b7840d1286 0x2dcc05d8443088e)))) (q (q (q (w 0x169c2b4897888ab 0x129c27283d11a06 0x19a4393894b08aa 0x114c44387830f0a) (w 0x112c0ad81530a3a 0x114e042844d0162 0x1d4c39380bb089d 0x41c52787831486)) (q (w 0x218440987db09d2 0x3ac416845310d6 0x54c076844d1952 0xb2a227c0b10896) (w 0xdbc4a1816906ba 0x1c9c5b980bb088e 0x201444387830cd2 0x89441688350896))) (q (q (w 0x3ac0a980b1089e 0x3b42268ca909e2 0x3692058c831010a 0x3b63f0805b047e) (w 0x221c3348dab0209 0x8940ad8c8502a6 0x2374278815301da 0x1f84058808500b6)) (q (w 0x16e0588c4301d6 0x32146448ee51199 0x15456384488163 0x894248848d0a1a) (w 0x2c2076c3ff094e 0x20bc0ad8153038a 0x2a0407587e1100a 0x29c402d893100b6))))) (q (q (q (q (w 0xa146c6405b80b6 0x3ae06e891e8163 0x30a211fcc8f0409 0x1136141895f1bde) (w 0x113e141889b13e1 0x31c2229c3ab0b3d 0x114c0ef8a3d18de 0x2d7a229c4f3024e)) (q (w 0x2d5a22ac2cd015a 0x1340b3817f1956 0x76419483350672 0x21ec45744a18506) (w 0x148605180088a07 0x15462cd81dd0ec1 0xdfa2acc4b30921 0x107469945619192))) (q (q (w 0x290a2b6c40d06d2 0xfbc66945c99df6 0x208c44c881e8bc3 0x2f3441945f3903a) (w 0x15b62b68c368cf3 0x59a349ca2906d9 0x1d342f1453b8a76 0x7bc4c24285850a)) (q (w 0x8620f0c1e10d77 0x1b062cb825102fe 0x218a3a1c8dd103d 0x216c4368f15132e) (w 0x1d860568a7a8e97 0x3fa3a6c74d18a5 0x9d21c5c38b071e 0x165c629427583d2)))) (q (q (q (w 0x1e6e0548d6e8eef 0x4bc261845f16c9 0x2ce1d880b28f6b 0xb323dfc00516bd) (w 0x111c01387bf0646 0x4bc06f845f0552 0x1f1649f87bf8986 0x108432386f114d1)) (q (w 0x27c464a840d1352 0x111c01383770262 0x1f1406f845f0886 0x1426187b50f7e) (w 0x2e3c2528d4c8263 0x111c1fa837706da 0x4bc06f845f0886 0x20aa098c1310986))) (q (q (w 0x4c609884c7898e 0x1d22378cd531af9 0x4ec09447b58ad6 0xffc5078cb70f7f) (w 0x1f1609780030986 0xfd41bb83d907c9 0x2714510844709ca 0x1efc6a643778986)) (q (w 0xddc1b589790786 0x4bc06f8131094e 0x2cea1bbc4f10f8a 0x2714531844707ea) (w 0x8c43a447bf8986 0x20c465f88370ad6 0x1ed23a4c44b105e 0x20c465f88371dca)))))) (q (q (q (q (q (w 0x1d2440b815b105e 0x3c6453147498896 0x20d406f84c30e92 0x34943f0882d0262) (w 0x4bc06f800506ee 0x32e21bbc4f10f8a 0xf0c6a6859f0646 0x191c3df836b12f2)) (q (w 0x37c09884c3094e 0xddc27887c5025e 0x35944e68df48e93 0x32fc02e47b58c82) (w 0x1d943bf882f1066 0x98416787b51306 0x31a40c48cb90596 0x4c441a80df0896))) (q (q (w 0x1ba440b47b5905a 0xc9c10b822106c2 0x271c2728d4d07a2 0xb3c418851d18d2) (w 0x9c01082cd0596 0xdac25287b5088e 0x1d2441a882d0f7e 0x4c432084c306ee)) (q (w 0x13c43e2812f01be 0x1d2c3a383ba86ef 0x98447487350ea6 0xd8410482c70d62) (w 0xe741e185c10442 0x54c64281291a9a 0x2d3c1eb883502b6 0x5a41bb87bf094a)))) (q (q (q (w 0xf9c0988183195a 0x13c43e28b5f136e 0x4bc261800501be 0x179c0e2885e8777) (w 0x8143a58617100a 0x1b8c357873310fa 0x1704110835b0dbe 0xf5c320839d0786)) (q (w 0x32144a987988dd3 0x1ba46a6812902a2 0xdac2528ce70896 0xeec40b82eb0986) (w 0x11843d98b4f106a 0x1efc252836b19ce 0x60c656816906ee 0x1427887c516be))) (q (q (w 0x4bc09884c301be 0x16240b343bb8fc2 0xd9c1b082f719c6 0x1ba41968dd28dd3) (w 0x20da374c0df0656 0x15a441788330a86 0xc440da81af0b82 0xb34165826104f2)) (q (w 0x12945a783d70c82 0x7cc2e04749906a 0xc423a5cd7f0b12 0x60c656874b0546) (w 0x4c41dd86e90e92 0xf5c41684f10f8a 0xdac2528ce708c2 0x130c09780df0f7e))))) (q (q (q (q (w 0x130c1bb8c4306ee 0x165467682ca8623 0xffc27a85190a2a 0x63c5928b6506f2) (w 0x4bc06f84c30622 0xffc07287be8623 0xbac441820886ef 0x112c0a988170f22)) (q (w 0x111c28e8c850f66 0x20d43f0816917d6 0x3c5c0a8882d1062 0x26bc072812916be) (w 0x1432084c30f7e 0x37c18883770262 0x160c51e4129825e 0xbdc19381670777))) (q (q (w 0x160e16582cd05e6 0xb1c6bf83270775 0x7541dd46e981be 0x60c69686e88777) (w 0xe941dd89af0b06 0xc4409780df06ee 0x29cc22588ca8b07 0xc9c1678a3d0ad2)) (q (w 0x190426182cd0596 0x1d261518166864f 0x8c419381830dd2 0x14741dd8583102e) (w 0x20b441888350fc2 0x4a43df89af074a 0x37c18883770262 0x76c6414129825e)))) (q (q (q (w 0x6242cd87bf16be 0xddc27980050252 0x4a609780df0622 0x4a4193c593134d) (w 0x364414741298622 0x33b40b181610592 0x32f422e88dd0a8a 0x4a40c78b6506f2)) (q (w 0x4bc06f831106ee 0x131c09880050986 0x4c60028b048253 0xdb2188c1d90651) (w 0x18ac54b43779a32 0x124450289c5094e 0xffc2618bb5137e 0x128c1bb83d28777))) (q (q (w 0x4842468225094a 0xaf400483bb00aa 0x2e642f18a0f186e 0x8961ff81290986) (w 0x33f41678959102d 0x3ae21bbc4c31a32 0x183453681650b36 0x368c2ef85e506ee)) (q (w 0xdb441b8dc30932 0xeac24684a70946 0x27140948bb70012 0xffc11284f101ca) (w 0x5021bbc12f0986 0xc6c40243bb990a 0x1cac335829f0202 0xaf4314883514ea)))))))))) (q (q (q (q (q (w 0x139c1bb82610baa 0x20b46e1871d06de 0x1234251836d1062 0x4a45db80090756) (w 0x3944e2844310e2 0x130c1ff822509e2 0x3324548429f825e 0xdde0a98cfd1bae)) (q (w 0x131a1e9c5fb14d1 0x4a4004429f853e 0x18a606e8c388b07 0x4bc09484c30b06) (w 0xf9c5334583898e 0x29d462b861306de 0x1de4391877f10fa 0x13a432084c30ee6))) (q (q (w 0x2e7458646e98a3a 0x129c261843d138a 0xfd42c689788e97 0x2c1a2c6c4a719be) (w 0x1d2c272858d06d6 0x5723dac4a70986 0x33f45bb8b851c2a 0xa3c6eb815c8f8b)) (q (w 0x18146a681270242 0x2bec5348a91074e 0x26a41ec87c50726 0x36c3da8c8d0d72) (w 0x4bc2c184a7000e 0xcfc0ae428f853e 0x8440d58167011a 0x269c3a6845502fe)))) (q (q (q (w 0x49c02681210252 0x29cc1e38d4d08c2 0xd9c1d3858b079a 0xfd4253858d12f2) (w 0x4a4261828f186e 0x486097829f0b06 0x32344d48561088d 0x130c253828f0242)) (q (w 0xe6a090c12f0252 0x39a01ac53f006a 0xe9c24641ab8dd2 0x130c21e89c50423) (w 0x28c42748832851f 0x15ac2d387450e66 0xf9c62b453f8c82 0xe743a2848d0efe))) (q (q (w 0x14742f3853f0b4e 0x20bc2b586410986 0x2bbc5c8453f9066 0xf4429f88350722) (w 0x20c441684c309ca 0x4bc1478561906e 0x1ba614f81210b06 0x117c41a85e712c9)) (q (w 0xf9c2b087458896 0x4a426186e9186e 0x48441b8831025e 0x20b4417829f1066) (w 0x6ae2f381aa8dd3 0x1904317866d18ad 0x1940e780588cdb 0x5746ed807902ce))))) (q (q (q (q (w 0x19b42f28d290c4e 0x325424280db18d2 0x3434633853d07ce 0x12a42b584c308e2) (w 0x160c252836d138a 0x12640d588350946 0x20bc14f88330dd2 0x20b44188121106e)) (q (w 0x24cc3a74059825e 0x321441a851d0b4e 0xf441ec83930f8a 0xdb405d80db09ca) (w 0x15fc3f0874d138a 0x14c51e8d890ad2 0x12346a683f50202 0x190426184a7165a))) (q (q (w 0xeac14f84f30252 0x160c02c8831105a 0x324c4a64065825e 0x36243a6828f09ca) (w 0x12346a68053147a 0x13cc09484c3165a 0x164032829f0756 0x90a090c12f0b06)) (q (w 0x1c8c43e8615059e 0x130c31787730ef2 0x73e28e829f0c82 0x256201ac96f0069) (w 0x10fc01a424385d6 0x14c40b849702b6 0x15a451e81d70486 0x1264418882d039e)))) (q (q (q (w 0x12941b689c50952 0x314c06d87b30946 0x166c00384c308a6 0x13cc1d581210962) (w 0x20cc41a85e70252 0x1640328837053e 0x1a2a01ac12f0b06 0xf646428c891dca)) (q (w 0x20d428e803507a2 0x128c418882d0c82 0x314c05d87e10952 0x166c00384c308a6) (w 0x160c1d581210962 0x16414f84f300ca 0xbec78640358252 0x97e12f808c839f))) (q (q (w 0x13e025804f03ae 0x34c43a782cf0a05 0xa642b481650b52 0x574118804f147a) (w 0xe6436e81cf102e 0x11c41c8851b0a7a 0x114c62980db006a 0x27141b6859b0fc2)) (q (w 0x129425184a90962 0xeac41880650242 0x4a432084c300b2 0x1c097829f09e6) (w 0x1ac4c70b06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,130868802688602808906743815),(23,62870636635062723996123271),(26,131956831871071),(45,9150584965792367902814),(46,13651113095330943262770),(59,1697181528371671154694),(63,11678122127),(64,117659959230615),(66,76171477220687430374391902),(67,109412029908191688335450154),(68,673512227933573674498984607752),(69,82209907541635740163252238),(78,127242468005662085500534803),(79,134700644655253),(80,534855084556336815274632355976),(88,1094492919300546707),(89,5679582271037008922094170879959050),(91,9335146994218279608473),(114,129207314825421),(115,114852565094406983399596124),(117,8191340775807120760979),(118,42041764584036814272331208955467849884),(119,594281947880267333963476230187),(126,67103315980378056556748938),(130,86446239720617425618026543),(141,102814874558598),(142,549711876443407393187007512634),(148,12282028127),(150,119859250954395),(151,1753183),(152,73148203422956718444896391),(167,71939720181063231424790694),(170,12953198616),(175,222104838832168),(183,13208413748962376736809),(188,14462490573459618586630),(190,747804643539490373091471999016),(200,71939609680754869359984774),(207,891425031574052344718489616454),(213,4361027586369179789662458217226332),(240,9335137998015013798062),(241,1076485117055426698),(246,98967926169768),(264,8191345281055680209035),(274,73450730061796555496022111),(277,73148498426729669506482344),(287,11142698173774585741350),(289,4612231017760148693017),(290,33851841631294956146851856),(303,39881059090166605439738300584648867976),(314,282266651374322594358569009170),(315,34456525915544701768908806),(322,8966153571994233585811),(327,66499000730108216166408287),(340,1094495120471548039),(353,828762947891413043),(370,5111781311226268831380319266767016),(374,65893578449965043096993839),(375,1824019977129828369),(376,36269877760486248263516184),(380,8929061902373466005673),(391,9150449853405433594033),(392,842270998598467723),(394,7505387856700126030729720984199195),(403,16175161439),(414,9298276039463033086162),(419,16979919005),(421,864793395117564060),(434,3173218324833016274950),(443,41875732781496899508458642452124197042),(453,7416487435122425118868),(456,1135044011537080521),(465,3911088087781599674378),(473,275403362341466700853890314268722080336439429663416360),(477,1288108661419491350),(485,8154384215269987958920),(489,75264598469620857803808968),(490,3173164278885084381190),(492,14228791441),(496,132505379938449),(504,309521584070648513798452412464),(521,921139219441970303187357696050),(525,126034796753829742013726740),(529,121510733488343),(530,8486331036855090684078),(532,1080983767806246939),(533,576512433309761562),(540,9187577560622870315190),(550,76171477315288311585497263),(551,73450729886136376067539078),(554,8929174493463661822102),(556,136903762043084),(562,119311441690777),(565,136903761952921),(568,9298280542513307295960),(580,1085496717980573866),(586,990912328102002771),(591,1062978719843737770),(592,9335146978823103701131),(598,121510733349021),(600,76171182144862937690120394),(605,14832697501),(607,4611978784841981575194),(610,34760233285634986286137366),(611,1785951),(612,1288079524361379857),(622,1139543212916678865),(629,3911169165217732329512),(645,128106460790951),(656,85222285721734),(669,1085495616791281836),(671,40213893501100770232641605244830867536),(673,316950433453550346711553859634),(676,63145347830456800377844449370605707290),(680,1058470171944280203),(682,9298240007917839073450),(684,9335052420824926757018),(686,1058470172212813997),(688,41875590804630883204635691627377778783),(694,599232500440088165882096926854),(698,33853944816841031007174696),(710,626472622208523650351339593932),(711,75264635363083714307678375),(727,222652312666118),(729,9187577559523492823249),(740,702631916922953750),(752,111829881547431942942285874),(756,299616854830424242736373227526),(761,4908922549542408554641803662852134),(762,297140974715081595626671513649),(763,120960977617050),(771,1121515068766748853),(773,9298262511619103187123),(776,106115422912680),(788,69521425968616432762773638),(801,28992077918),(810,14757976291497346990144),(811,213856219643910),(812,86447125308448151752818735),(813,213308745809960),(814,34456525915544702910005266),(815,224851335921670),(816,216057524879400),(817,224853617901608),(818,3449143),(819,4612194984014522097681),(820,3514655),(821,3547451),(822,2535588437306175303799484397092946),(823,218256548134952),(825,1117027411990945979),(826,8043483048054287196174),(827,3481873),(828,12618662867560842321942),(829,3547409),(830,220455571390504),(831,2269453),(832,3449113),(833,3547417),(835,3416349),(836,3547421),(841,626472622171621152805172674760),(842,3547423),(843,3187043),(844,3187015),(845,3186987),(846,218258695880776),(847,3318099),(848,1949915),(849,9003105614086855344295),(851,8486484144393913065499),(852,222656742391880),(855,3383599),(858,3468199578132176617486),(859,91580853747288713860874288),(860,9335174029561080512725),(861,1139543212648317101),(862,3186995),(864,1085468127255675049),(865,136355885244595),(866,3383607),(868,15532703475857474396182),(871,3547447),(872,869297544836341940),(873,37783101309053561691562010),(874,8486502191235465887944),(875,35063091929836598069747738),(877,1711436585998639196),(883,38689094508318756312367118),(885,157236001693722),(886,3099395317538511470598),(887,1824024375511933004),(888,76171477315281164759916679),(889,157783878418458),(890,224306009833544),(891,5111781311226268831380321414504648),(892,16980123816),(894,3187019),(895,999917878961037335),(896,1414180314733232157),(897,1878071421747232876),(898,3383639),(900,3449175),(902,3514711),(904,3383643),(905,2842911),(907,3514715),(909,563016481660305502),(910,8670969634171383144587),(911,9003105606939157643476),(912,4206317070396749398031),(913,3383655),(914,9298212923639857995875),(915,3449191),(916,31133455732197912253612054),(921,3383659),(922,3416427),(924,3481963),(928,492749472607348385689250130003689879191592),(929,1085489568872742976),(930,537330961424863320138484342866),(931,13651153631026661179442),(932,12416549032),(933,626472622208429065413047017567),(936,1670905838888190044),(937,3416435),(938,3449203),(944,116010826260627),(945,1053958323832209555),(947,11806425166163170754577),(948,1441247547934900289),(951,3468402267056395993102),(952,11806461178466844139537),(954,4722929494952654913628),(955,4908939883424443857905881843908742),(958,27717009502),(959,3383667),(960,4722929496601989464156),(961,28186771550),(962,28455207006),(963,4722848419710780194863),(964,172627285393437),(965,1085473625149415596),(968,1080969473349263407),(973,133605830647955),(982,1116992773347090489),(991,8080642290364921733215),(994,76473745614127875744792720),(999,106114751733806),(1007,9335174031760506552529),(1056,15385719596536963268700),(1080,1094495120471548102),(1081,3383583),(1082,2629919),(1083,176477924704278),(1084,157236270161942),(1085,3547457),(1086,3449209),(1087,544999332492353592),(1088,1094503917638443206),(1090,13872496542763753201752),(1091,28723642462),(1092,23287824478),(1093,981886981938855958),(1094,70375052591118),(1096,113643749955257344492838937),(1097,3099395317540793450536),(1098,4722911482202540408888),(1099,3481959),(1100,38689869460746878073749542),(1102,100617260703894),(1103,4464634545523806421080),(1104,74962256325246109491986630),(1105,8966117539901095993546),(1106,119311240405195),(1107,1292580925569687590),(1108,1058448728514674830),(1109,11142297321521979711530),(1110,309519165923712734181814820878),(1111,1441214007528063023),(1112,1292559484488859662),(1115,8523395679932774555783),(1116,4612109406824502353967),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,11437526296992653131814),(1121,842273747645841542),(1123,16645005533),(1124,999917328803635350),(1125,316949224232551299505336025136),(1126,3468204084480851525646),(1127,837771247731761298),(1128,76171292834334579537576138),(1129,1139543212648366288),(1130,38688024556625686398550030),(1131,3468204084480583057422),(1132,1044962122311065775),(1133,9187519002281499877529),(1134,16175161566),(1135,4722789856971967348750),(1136,864759302471499804),(1137,1121530463808848073),(1138,1292603470189002844),(1139,3121473),(1140,3416379),(1141,2580767),(1142,4612208486017445404701),(1143,1121522765482574024),(1144,16980353224),(1145,3481903),(1146,1396217599444312102),(1147,38688024552122086167093270),(1148,1292563883072208918),(1149,2810143),(1150,1035929630799093894),(1152,4722875441308947120175),(1153,70375052943408),(1154,4722789847075960176654),(1155,38689426680315922522431502),(1156,3547439),(1157,1697883450952171534),(1158,139103053766856),(1159,3416445),(1160,9187573042176412975271),(1161,8892402627796627202221),(1162,106114953126063),(1163,616566079210716153310124294297),(1164,1139547611231617208),(1165,1949911),(1166,842267148361449518),(1168,1062978718233223343),(1169,34758794281953105021190166),(1170,1139547611231699122),(1171,1094504467595583658),(1172,3416411),(1173,36574249208860685067567129),(1174,136352327803005),(1175,9335174030110299455672),(1176,15503966383),(1178,139104395960529),(1179,1139547611231748312),(1180,136352327802993),(1181,9187528005075795230806),(1182,1085494517078286505),(1184,1044962120432017583),(1185,13208413754460270542886),(1186,8892402622846677098663),(1187,74962293218737005958398120),(1188,1035930179346415643),(1189,3481969),(1191,1414189110826229786),(1192,4722789856972504424465),(1194,76171219038350535755694252),(1195,1035929631336022183),(1197,5050894460773731803735194545209366),(1198,8633918497494601515146),(1199,16040878255),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1203,11142315338119445266446),(1204,9150639008432972570679),(1205,8633341966365030137870),(1206,1116998270905163831),(1208,138550948733084),(1209,9150639005139001606187),(1210,17833685210871661313736710),(1211,13208332681418425950255),(1212,9335169527061367455956),(1213,1071985919098314891),(1214,1400683263504826418),(1215,1071985919098216587),(1216,13651113095329869389874),(1217,113643491664804369251631160),(1218,1139543212648317098),(1219,139104060407925),(1220,1139544862318485724),(1221,9335052420824927125704),(1222,8191345281055680061587),(1223,139104060407989),(1224,130853629173902),(1225,1414193508872806426),(1226,2434173912501107104681488659439663),(1228,164378196393990),(1229,1085497268072218825),(1230,138546586230899),(1231,13873000952519625211960),(1232,136355549028417),(1233,1711436585461702748),(1234,1085496717980688557),(1235,1949791),(1236,136903963369680),(1237,13577366650333239574576),(1238,1094495120403939478),(1239,129207314784410),(1240,1121528814138884313),(1241,1950141655537868850),(1242,8929066404873044705419),(1244,8191349782456284315798),(1245,8191327264455261339783),(1246,999917328870744214),(1247,999919527894032538),(1248,74962293218737005958660296),(1249,134704738697353),(1250,14564384972),(1252,8191340776356541169818),(1253,16711885004),(1255,100615380688935),(1256,1116998273120706712),(1257,316950433453550335714759475250),(1258,121510196502728),(1259,9298280542513307254996),(1260,14832853192),(1261,8634112159971199967296),(1262,8356969316130658788217708012601392),(1263,136903694032953),(1264,7084382990303103352984),(1265,9187577558973267247304),(1266,542282724054192829381028741255),(1267,1288079527045947421),(1268,138555110105300),(1269,1080985970856861853),(1270,16174973137),(1271,69955552220664109067963232467118645286),(1272,1094477526070509718),(1273,1094477526070542490),(1275,1085497268139327537),(1276,1139543212648243404),(1277,238048227246106),(1278,95667175825457),(1279,8966117539351138853014),(1280,626468692609219500911581560987),(1281,133605831188693),(1283,136905573990569),(1284,819734300642893839),(1285,98416760938634),(1286,157236001456153),(1287,1094498968359362743),(1290,4722789871818260496410),(1291,1071983718934585510),(1292,1099011915513651410),(1293,157783878352922),(1294,391845605993062425),(1295,1121518367436062870),(1296,8634076146574324023500),(1297,3468240117676453863438),(1298,15906275496),(1299,175930249584696),(1302,1135037413930541228),(1303,8892402629997260972201),(1304,13356005721448725102666),(1305,9187564047074940551344),(1306,7626978365444732941555844298317849),(1307,76171219038350535756062928),(1308,1288081174434127894),(1309,3911052058430999183366),(1310,1090000867967975594),(1311,1099011914909311159),(1312,133604756594739),(1313,70375052623894),(1314,1292563883072307222),(1315,5111707005503254189253835098546201),(1316,8966176068551893532811),(1317,5111756551216299013700069774164103),(1318,1085494518957400233),(1319,27918336094),(1320,576512433309696026),(1321,563016481593081948),(1322,576512435457318934),(1324,74962256293718160435437736),(1325,837765199746654355),(1326,4722789853673566847002),(1327,238052656554040),(1328,4722789852024635015190),(1329,999917878962176135),(1330,8486502191785355919560),(1332,9187577558973267239112),(1333,133605831123122),(1334,623996742240588306150480822446),(1335,8486331036855090659496),(1336,16175128798),(1337,130307027828941),(1338,13208413754460270772294),(1339,824256049930616982),(1340,869295345343209638),(1342,9187550532427432263849),(1343,1121529913046130869),(1344,15772475614),(1345,1396163716999209010),(1346,8966176093294126874824),(1347,8781695141208057888968),(1348,139100771745960),(1349,1121530463808970968),(1350,1121523865061335251),(1351,1139547611231781084),(1353,5111783787408652625982233968566452),(1354,1121529911972389045),(1355,9298276039463033012434),(1356,136905574047928),(1357,1121530461929537689),(1358,74962293209729256948105416),(1359,8781713157805590659276),(1360,101167352135719),(1361,9335147007963584700620),(1362,139104530301141),(1363,1121528814205984976),(1365,11806425149669825175577),(1366,101167352135815),(1367,1121530462130938039),(1368,76171219038350535755956428),(1369,1842129483595890698),(1370,9187573055923462799573),(1371,544987236320862256),(1372,119861331779735),(1373,1661898639633449068),(1374,1949913),(1375,8458366497383761163935109322858522),(1376,1071984270166769703),(1377,1288079527045734425),(1378,76171514199766513923891408),(1383,8191345281055680241869),(1384,1121529912576630989),(1385,8523395679382683172999),(1386,1121529914053157077),(1387,576529479565557852),(1388,606654394809750490895824412698),(1389,136902151184556),(1390,70375052943416),(1391,157788509052984),(1392,32038452888361113923944458),(1393,8966180598543021744346),(1395,1666466560019808338),(1396,16175194158),(1397,1544798451580813394),(1398,8892330561406966055112),(1399,69521425968616984666611912),(1401,1666430276203339874),(1402,1950108670390321181),(1404,9335151511563212128460),(1405,76473745650166570851860680),(1406,1139547610761887957),(1407,7018263433530847710261102024286234),(1408,1558314196654506013),(1413,37480832969660159670714408),(1414,9335169527061367455961),(1415,114852675792886373922201692),(1416,73148203422957272563351750),(1417,76473450479736795956920521),(1418,1085498367919333552),(1419,76171477315286115515269330),(1420,55012618834602977764950150),(1421,1094504467595583690),(1422,1139544311555875029),(1423,8191327264457341984921),(1424,15906463915),(1425,1085496717980950733),(1426,8523395679382683443335),(1427,1630361895557636173),(1428,15973703895),(1429,76473487400253688167137481),(1430,8670969634721742938251),(1431,8670960626972128403595),(1432,1071983720075436198),(1433,74962367014719950362837190),(1434,8523395679932774531207),(1435,133053122240658),(1436,8929066404872709161106),(1438,8892402627796627038377),(1439,1855553419583356976),(1440,73148203431966121018425546),(1441,73148646126798443791212718),(1442,8929224050653896777929),(1443,1135039612953878729),(1447,9335169527061703000269),(1448,599233709365912283561411625098),(1449,599233709365916789913845137612),(1450,68725785501744),(1451,1094477526137757862),(1452,175934276632641),(1453,71939646596776408078729384),(1454,1139544862318362829),(1455,8929061901822569136274),(1456,1121528814004502732),(1457,1099011913835569335),(1458,8523395679932774801543),(1459,8781695141208057913558),(1460,9298280542513911234761),(1461,69521425977624183921279176),(1462,1085496718383546573),(1464,1121523865061171353),(1465,10552519480648845975574),(1466,4706091024657837519533771406647470),(1467,1139547610493149365),(1468,162179173138438),(1469,76473487373224943644418235),(1470,9335174016363987919017),(1471,4722888963654916227154),(1472,1121529912375042229),(1473,138554908754132),(1474,1121523865061089449),(1475,1121523315305275561),(1476,1121523865061040297),(1477,9187564047075276161193),(1478,9335174030111171870889),(1479,136903627743435),(1480,623997044361407791259610415304),(1481,1139543212648366292),(1483,1121530462131069129),(1485,1288081174165667865),(1486,1067475172176052429),(1487,9335174031209609765079),(1488,76473745663681218024734920),(1489,1080992568866226350),(1491,71939757254709658328088714),(1492,9335174027361386070216),(1493,9335174027361318961352),(1495,9335169527061300281544),(1496,1842034374364004401),(1497,157236001693710),(1499,8966117537701804040339),(1500,1121529913046376658),(1501,1121529913046393045),(1502,616567590404861637347895853268),(1503,102266796662930),(1504,1094477525197996179),(1505,130304208887976),(1506,74962256325246109492125894),(1508,1666466560019677234),(1509,1121523315305160857),(1510,12618090910408166268950),(1511,86747216783386328040857614),(1512,9335174027911947329752),(1513,1139547609419407541),(1514,1121530463204679852),(1515,1139544861915709645),(1516,1121523865061171377),(1517,626472924403076050965243756749),(1518,1950121864529895450),(1519,1121523865061171369),(1520,1135041812513890484),(1521,76171514204269013099806900),(1522,104575551798932480008347677),(1523,4612109392530448465962),(1524,116009685147786),(1525,118210788794518),(1526,1139547609419391129),(1527,1058448728716075162),(1528,1094503917571096746),(1529,1071953480081825807),(1532,1441220608355999797),(1533,14020966716625669070901),(1534,1747432393037717551),(1535,222657211752454),(1536,1441222253865246745),(1537,1819489987075645487),(1538,102816485294234),(1539,133605831155925),(1540,8781442908838572466311),(1541,1094503917571219669),(1542,981904030141407378),(1543,8781695141208057569449),(1544,8670987650769452613770),(1545,1049465169229701263),(1546,1121529913046163637),(1547,4827792911429812183138106617438374),(1548,106115422847144),(1549,12953542824),(1550,1085498367919390893),(1551,11142342353119804006414),(1552,157236269916174),(1553,9335052420824927109274),(1555,1121523865061097589),(1556,1099011915781652655),(1557,9335169526511208620205),(1558,1135012671227527324),(1559,1135012671227568284),(1560,98416425255046),(1561,8966135548799832473746),(1562,8486502191235264069775),(1563,8486502191235264069766),(1565,1094498968963571890),(1566,1094498968963571893),(1567,73450582456316567458594962),(1568,9298276039463032750258),(1569,16175055023),(1570,579423041886100376784995565706),(1571,1040432681274704047),(1572,3947868970543292301326),(1573,1135039063399309484),(1574,2176941007070529142798),(1575,765696606766293043),(1576,1040449725651321031),(1577,599232499111764944048062873734),(1578,31131758528153741401669642),(1579,13651113095330943262802),(1580,4503239691824098032424754027577386),(1581,8855274904080005603375),(1582,111829918476942290041921591),(1583,75263602093181567148851248),(1584,1878064824006098994),(1585,4722789847626051567654),(1586,11437499272096421175334),(1587,1049460773398061206),(1589,1121530462130847896),(1590,16443654365),(1593,1071983720074961031),(1594,16175128671),(1595,1139547611231699154),(1597,9187564047074940698790),(1598,8634058074443668545626),(1600,9187564047075276095689),(1601,1071985919098724522),(1602,9664061455),(1603,1121530463204548777),(1604,12483526683),(1605,1080966175620202523),(1607,105560699969583),(1608,1540279456911474743),(1610,133055739748507),(1611,824256600088977543),(1612,5111781311830768621140243849298070),(1613,1085464278964977830),(1614,8781690634858845749382),(1615,8966189605742276296870),(1616,995415378779332754),(1617,139104597278893),(1618,9335110971469245931693),(1619,1139539913509036205),(1620,15772401839),(1623,1085498367650988208),(1624,616567590146589204267715207318),(1625,1139543212648366256),(1626,55919534564749182701256838),(1627,8634076146023963771018),(1628,968374537145409671),(1629,8670987648018593210506),(1630,1058473471284658342),(1631,138554706436213),(1634,16175194339),(1635,8486321992267675230262),(1636,1135028616763613340),(1637,67103352950441142543122578),(1638,623997044361407791257462661287),(1639,8228076619823022727334),(1640,1085496717980590253),(1644,115462009700447),(1645,1139543212648267957),(1646,1121528814205984944),(1647,1053963273782313164),(1649,74962293209714411527602344),(1650,1139516271391604880),(1651,1085489570752692436),(1652,8892375599602330140848),(1653,4908912643605202259445476209877192),(1655,13355929156955920621615),(1656,1094503917571219657),(1657,8043744303020015943879),(1658,56221839824645732097507474),(1659,596759038692839543301761269936),(1661,9150548930945954291766),(1662,1121523865061171383),(1664,9039854957905986379926),(1665,131955691233424),(1666,8855437075458637340816),(1667,623997044361407792359524728976),(1668,1103483076057931942),(1669,38690238436167346920636466),(1670,8597218688323234226386),(1671,1071953480082833547),(1672,8929061902373466046630),(1673,132505177284623),(1674,1071984816164249742),(1675,76171514199768713148104873),(1676,9187478466036227449016),(1677,1040430481714544807),(1678,8634098642579275219111),(1679,819740898048262171),(1680,175930249584688),(1681,70374582861849),(1682,73146875099735434166681735),(1683,13208386729564038815782),(1685,12282405014),(1688,599232499111769452597506064552),(1690,74962293209700666021634215),(1691,101167351849095),(1692,1949905),(1693,75264635363083714307678358),(1694,74962256325246109491724454),(1696,1080985970655518864),(1697,76171514204269011489185942),(1700,132507124990128),(1701,128103306305670),(1702,120960977551514),(1703,968375087236792473),(1704,16175161553),(1706,139104932995265),(1708,623996742166819330510323900585),(1709,16175128791),(1710,37783396492986990186438681),(1712,842273747646120104),(1713,1135041812513841332),(1716,12618090910408166268953),(1717,5111783788315420822729688700616904),(1720,1099011914909573335),(1721,9298280542513239957673),(1722,224852074258438),(1724,6899906535768945041547),(1725,842270998262898835),(1726,1094477526137757831),(1727,6899911046515666509959),(1728,103367622207080622914215958),(1729,136903225057464),(1730,1121515614361501830),(1731,8781474434036232470663),(1733,8670987630975357599883),(1735,1040432681274720431),(1736,8523238036351483216022),(1737,601692661014597149105536589850),(1738,76171514204269011489185972),(1739,9187568552321285021865),(1740,9298280542513306992820),(1741,75264524651099022461124785),(1742,62476251402708055010567876863376916520),(1743,11437499272096421175318),(1744,136901614297260),(1745,1094495120404078731),(1747,126456051392551),(1748,119857236893723),(1749,10552519480648845975566),(1750,579421830598534487744113401870),(1751,1139547611231748280),(1752,117659959230487),(1753,8633913996085943459883),(1754,589330187723269991831885373575),(1755,837755298705260571),(1756,963872585039691799),(1757,3948013091778749390865),(1758,128655813328920),(1760,9150620988537844391975),(1762,1094495120404390089),(1763,124809268355247),(1764,233104854622302),(1765,1396163716999208998),(1766,10551960980966120595481),(1767,1441222257086570543),(1768,1441222253865263129),(1770,11437247068317056942099),(1771,1121502422369714342),(1772,1121523315305357481),(1774,1292601818639646749),(1775,222654258888719),(1776,109412398870107956040917039),(1777,837769598330101899),(1778,136901614207129),(1779,8191327264458147258515),(1781,10552519497144876122159),(1782,747805852612901954708832616486),(1784,824257699600760999),(1785,16980074664),(1787,1914089222441812010),(1788,8523413698179507732623),(1789,213858971246598),(1790,1121530463808970936),(1791,136905573728409),(1792,963872585308356635),(1793,1085466478122492072),(1794,15503581279),(1796,8892402629446632841386),(1797,8966135553199758000274),(1798,1396207697397170198),(1799,1121529914053157073),(1800,792729753094307879),(1801,213858702778378),(1803,1949917),(1804,1085498367919423664),(1805,1139547611097571545),(1806,1121528814339956912),(1807,4722884448507799199770),(1808,13872496542763753201720),(1809,563012082137047087),(1810,891425031574052344718489354278),(1811,2176950012070290743302),(1812,963876428901113871),(1813,2176963526717933445159),(1814,128452980529038364334481425),(1815,9187577554022981533865),(1816,11142099159290017587238),(1817,950361788171845811),(1818,1139525066746101866),(1819,1918673077040220094479),(1820,1089998668676251814),(1821,73451025250240728497700998),(1822,75264524673627467636146349),(1823,1414189110826254383),(1824,132503232192657),(1825,626472924366146514227314466984),(1826,62128715735087),(1827,1010267275345448851108805279782),(1828,12282405030),(1829,2398310943704054120463),(1830,1085495617529675945),(1832,8929061902373466046503),(1835,9150404801458388541468),(1836,76169411027718040785748122),(1837,19646963250823611354791942),(1838,1099011912292032595),(1839,4722929484506220609565),(1840,1071953479478657070),(1841,95664424280103),(1843,391843957598208026),(1844,4722789856971900239889),(1845,14314966166514163875880),(1846,9187573052623585460403),(1847,1121515067961442473),(1848,626472924366146531820909822121),(1849,136905372786861),(1851,12214525975),(1853,16443080872),(1854,106114953125934),(1855,1824007880018452495),(1856,136343804387383),(1857,9298262516566905512115),(1858,1121529362955043000),(1859,100059920670745),(1860,76473745663672971553325268),(1862,9335174031209408135340),(1863,9150404794861318774800),(1864,96723215973965199523192879),(1865,200662080110598),(1866,190771374563342),(1868,837755301188583446),(1870,806214708352213018),(1872,8929264565456276480169),(1873,100616455241785),(1874,1121528813870317752),(1875,235851351302158),(1876,75264118642582117221253288),(1877,119857237680263),(1878,120409073868934),(1879,5050775606442694630595751628365863),(1880,134702188298408),(1881,1139547609419653304),(1883,4464621024277013389359),(1885,1040455773703315625),(1886,1121529912375050421),(1887,1121529912375025817),(1888,131957099831405),(1889,136351656190009),(1890,111829881506892948957519927),(1891,8707921672963121168558),(1892,9003105606937009897652),(1893,74962367014719950362878150),(1894,9335174030110903369933),(1895,128105185681579),(1896,108203104088588605979025455),(1897,139101174399144),(1899,11437814554856864014358),(1900,708172432675303137889026293807),(1901,15975916295805546651662),(1902,133605830860978),(1903,16309305525),(1905,8855491099955487432747),(1906,131951059410991),(1907,157240632500238),(1912,1288131758479573079),(1917,10469728283),(1918,138554573144173),(1919,1089973376754573478),(1920,14020660535082456449116),(1923,69521425950599285541626006),(1925,9298276039463033053394),(1927,623995230861970862932915314838),(1930,9298212957725321977899),(1937,14631256091),(1938,38690090848697360352739384),(1939,76473745663672971553079447),(1940,76171219038350535688724649),(1943,981886983817609243),(1944,1035937327380496551),(1948,38690238436166247341867100),(1950,34155622603691405556719630),(1951,114856808282398597606768730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e25381f91619 0x1661b583c31681 0x18aa032c39107c9 0x49c2494121857e) (w 0x271462981cf874e 0x18a400484e5051e 0x8942cb81290986 0x4bc2638035198a)) (q (w 0x506475814083af 0x32144028c89129e 0x1ecc121881702b6 0x18a43bb80bb01b6) (w 0x165c3f081290986 0x20dc2f38593105e 0xd466282251066 0x172121c12f098e))) (q (q (w 0x190419482610ea2 0x1dfc3b986da851f 0x15c24b83e718ae 0x179c1218127051e) (w 0x27141b68b69106a 0x129425184a9106e 0x20cc0eb8499094e 0x164c662882f044a)) (q (w 0x18a4004882d006a 0x4a4261812f098e 0x271457741d7934e 0x4bc26184c713da) (w 0xd40eb83d707ba 0x2c40768c98806b 0x2406e81250152 0xffc248848d00aa)))) (q (q (q (w 0x4bc01a81290986 0x3b9462488048163 0x3b6642882f1912 0x240ebc4011319) (w 0x3b2112c4c3039e 0x1f842cc815302b6 0x271411280350b3a 0x4a409784c309ca)) (q (w 0x34ac0c281668487 0x162c21e83ff08aa 0x89401a863f173a 0x4bc26184e5138a) (w 0x474058428f8252 0x17c441983b307fe 0x149c14788370bce 0x185c30c85e50a52))) (q (q (w 0x1abc399887d1296 0xd6c36f86e30dca 0x90c40b823105d6 0x139422584610f66) (w 0x4a415586410986 0x20c423a812f09ee 0x20bc2ce87e1106a 0x82a058c0350b32)) (q (w 0xca40dd835d1542 0x4760ad8c8501da 0x47440b82eb115d 0x24243bf874704c2) (w 0x39c3bd877310f6 0x20cc1f38c950f66 0x111c438844101b6 0x130c26f836d06ea))))) (q (q (q (q (w 0x20bc418812f006a 0x12a425184a50932 0x228208ec4a7106e 0x90e1ff843b09ea) (w 0x2882058c0b1134d 0x4743f042118422 0x269c01a859d0b32 0x11c2058c8350162)) (q (w 0xdb41ba853310e2 0x26a425384a50946 0x4bc01a80b108be 0x31d401a40b1898e) (w 0x2012058c0b1023b 0x1232147c7cd0f12 0x145214cca210756 0xf940b483750726))) (q (q (w 0x201448481cf0412 0x8cc2d588ad0e9e 0xfd41ec8799190a 0x20bc27a82110ad6) (w 0x24c400485990fc2 0x130c27180eb0c8e 0x2c41e880350c82 0x20c409484c7025e)) (q (w 0x1f1214fc837023a 0x146c2b4897911b6 0xf4432085ad0b56 0xfd41ec87990466) (w 0x138c07580090422 0x20c409480b11502 0xa7c49887e1023a 0xd4261812f098e)))) (q (q (q (w 0x16345c38df2857f 0x242445d8805039e 0x321411982bf0e9e 0x8441fa83d90f32) (w 0x2c427180eb0012 0x20bc08e88310252 0xa7c49887e11502 0xd4261812f098e)) (q (w 0x27141e38b0c853f 0x271407542bf88be 0x123402a83bf0012 0x130c14f83ff0922) (w 0x4a4263812f0162 0xfc4540882e81d7 0x20cc41a87e10466 0x37141c883931282))) (q (q (w 0xf641b6879906ea 0x129c25284a3106e 0x131c41880eb0932 0xf4401a84c3025e) (w 0x1fcc01ac11d0162 0x1c0518c448163 0x3ac1df848e81d7 0x130c2218ccb0146)) (q (w 0xa3a075c12f006a 0x17443ad811d8cd6 0x54c0ac80eb07ce 0x13a440280b104da) (w 0x29a2075c4e3105e 0x1e6441a85e507be 0x205c33385431a16 0x9b4097864101d6)))))) (q (q (q (q (q (w 0x15ac1e888050162 0x20bc41684e91062 0x20140608d9e81d7 0x11744508379044a) (w 0x185c3b686cf138a 0x4bc23087b305be 0x179c320844b0162 0x5a428a4129906a)) (q (w 0x8241bc829f8a36 0x3b411982250b52 0x54c0ad8799190a 0x16743f08aab102e) (w 0x21ec484894b0252 0x15ac30b876d0ed6 0x112c32088370bce 0x11843d982df138a))) (q (q (w 0x20bc0588835025e 0x30449141299062 0x97a1ccc0b1038a 0x14540c3801f0032) (w 0x57411888cb0a36 0x8940918331102e 0x16743f08399100a 0x124c21d82430202)) (q (w 0x15a41e18b9d079a 0x20c4094804f12f2 0x190441784f518ea 0x117422b844b1066) (w 0x11843d982df138a 0x26a441a84c309ca 0x2f1200cc0b1025e 0x1dfc2e584e71646)))) (q (q (q (w 0x10ec2f386170eca 0x2ebc072883707ce 0x20cc32080190b32 0x271422e84570896) (w 0x139423087b305be 0x4bc4d488350986 0x258c3f040198162 0x1bdc00585530b2e)) (q (w 0x20142468225073a 0x994136826f07ce 0x1dfc0b7805d18ae 0x185c3b287230e66) (w 0x19045a788370bce 0xb7c4e2845d0896 0x130c27284610f66 0x2c409789a9106a))) (q (q (w 0x20b4419882f09d2 0xe0c2088364809f 0x10b429f81ab0e8a 0x29d400a89c50762) (w 0x260c3b2872309fe 0x11843d982df0896 0x13a428e80b1025e 0x17a2094c833105e)) (q (w 0xf9c2d38c570706 0x1d2c4bc8cd90ad2 0xdbc00a8129106e 0x1dfc4a58a7509fe) (w 0x260c3b2876b0e46 0x13a402788310a3a 0x10b44198641105e 0x27141d884570896))))) (q (q (q (q (w 0x139423087b305be 0x4bc4d488350986 0x13e00c882d0162 0x1f840b980c1056d) (w 0x1db436786470b36 0x13c59188311306 0xb7c00c882d09e6 0x112c23089c50f66)) (q (w 0x20d405884c309ca 0x228200cc12f1352 0x4bc1b3822506f2 0xf9c4e98836809f) (w 0xf1c16f848d161a 0x271441a87b3114a 0x112c22f846108ae 0x20cc09786410986))) (q (q (w 0x2b3c66f41298162 0x24c43f041878986 0x199c40b815301da 0x20bc1e884c301d6) (w 0xf643cc89ed1062 0xc4c097818707ea 0x25e4539858c81d7 0x8cc62640ed8986)) (q (w 0x9b43cc81c5190a 0x4044c942438162 0x97e26183bf0926 0x23246c180bb1dad) (w 0x1b3c335825f06da 0x20b427485d10eb6 0x3b412187e11c0a 0x9b409480eb106e)))) (q (q (q (w 0x20bc05888330986 0x27b441883d907ce 0x64097818707ea 0x1f84716876a81d7) (w 0x179c16f859d0c2e 0x20d43d9882d178a 0x117c23087450876 0x2c409786410896)) (q (w 0x1442121c83107ce 0x13c1b683750726 0x26aa027c9ed025e 0x16743f082331576) (w 0x190441a85e7009e 0x15ac1ec879907a2 0x1f82027c9ed1062 0x1d3c2ce86950776))) (q (q (w 0x169c08080bb0a32 0x124c59a83790046 0x341c1df82250a36 0x90c2b0804f00ca) (w 0x1904261862d0ad6 0x13d441783d11066 0xf643cc89ed1062 0x64097818707ea)) (q (w 0x2cd2027c0eb100a 0x894249833113ca 0x90e261812f077e 0xdd41c98b751b05) (w 0x269c2ce824306da 0x90e1ec812f0986 0x364185803301fd 0xce404f815d02ce))))))) (q (q (q (q (q (q (w 0x29a424983310676 0x27b41b383bf044a 0x4bc00c82bf07b2 0x205a019c3350986) (w 0x21ec3b3809f8662 0xb3c2f28c570eb6 0xdb41c98d830c46 0x3b4121882d0066)) (q (w 0x20140278837057e 0x13d4417883301d6 0x1e644f6883107ce 0x4bc0c383f507b2) (w 0x321460f40338032 0x76c3b687e11212 0x28f440286170376 0x179c16f88310f32))) (q (q (w 0x27b41ec83c704da 0x4a445288350f66 0x117c2308457138a 0x20cc09786410896) (w 0x13e01980190162 0x3ae24882990a41 0x27b41fa8a630886 0x3b609784c307ae)) (q (w 0x298c22180e501d5 0x28f2075c12f0986 0xefc5398c590376 0x56440b40ff8986) (w 0x2c416f82db0f66 0x1d6c4d988c88253 0x9b407f874706da 0x20b2112c5e70986)))) (q (q (q (w 0x8cc2cc82070d6e 0x6ec3f08647190a 0xefc5398a3d1242 0x1e641e886410986) (w 0x5cc48586148487 0x20b464282330a3a 0x744548cbd0fc2 0x1efc1c9838917d2)) (q (w 0x2cb4004824306da 0x179c0948225100a 0x2c44198641106a 0xf9c07688310986) (w 0xfd41ec87990802 0x4bc019804f01d6 0x2a045c842258032 0x3ac1fa82250722))) (q (q (w 0x4bc261804f01da 0x13e31680330032 0x8e428e85eb09d5 0x169c2e785d10346) (w 0x1b1c4a587530b56 0x232405d8d9f0d96 0x25e45d781290ad2 0x151c1e88641106a)) (q (w 0xf643cc84c3025e 0x89641980b104da 0x130c539898701fd 0x367c2f2897c81ff) (w 0x360c05d8623059e 0x3fc1b688c90726 0x20cc261826d044a 0xf9c07688310162))))) (q (q (q (q (w 0x20dc15f80eb07ea 0x4bc0198019009e 0x5cc47b809e81ff 0x1ecc3f0882d0466) (w 0x7406c88a9197a 0xe4c1c480bb17d2 0x2dec004836d0f7e 0x1e6407f8805165a)) (q (w 0x20c420083f507b2 0x20dc15f80ed01d6 0x130c00c8033009e 0x66058812f0c82) (w 0x124422180a31995 0x2a02019c0350986 0x64263404f8986 0x2405d8ad28033))) (q (q (w 0x177c13080a9056a 0x1b3c43e86170bca 0x1904261873b0e6e 0x11843d982df0896) (w 0x31d4418409f8162 0x1541ce809f1462 0x641ff8491091a 0x354004409f8986)) (q (w 0x27c15480330886 0xdac54b84e709e2 0x20bc41a88371442 0xffc248848d00aa) (w 0xce09784c30032 0x20143f081c50aa5 0x1ccc1988dc709ce 0x282c3b288171876)))) (q (q (q (w 0x179409d861710fe 0x139431f844b0252 0x20d45108187173a 0xe740198641105e) (w 0xffc248848d00aa 0xce09784c30032 0x4bc1ff81871351 0x3aa019c0190066)) (q (w 0x641ff80e5138a 0x66263812f0066 0x14cc2b5866d1059 0x18ac41883e70bca) (w 0x20d45b48d190c4e 0x6424c84c30252 0xce16788371066 0x21f415b829f0c29))) (q (q (w 0x2ec3bd87790d9e 0xdd4418844701ce 0x126432084c3168e 0x179c41780b10032) (w 0x165c731409f906e 0x2ec1b78ab10e52 0x130c4dc84411a1a 0x12944e280b1094e)) (q (w 0x321206cc82d0032 0x82440b80e582b6 0x8843f0835b02e6 0x146c55885c10b2e) (w 0x21ec48487650c2a 0x19b43ad877f0ad2 0x20c406c83e718ae 0x2c424c86410356)))))) (q (q (q (q (q (w 0x129c41b85e7094a 0x20bc41684e90032 0x128c1b684a7013e 0x27e00c84a5138a) (w 0x179431380f918d5 0x15ac41683e70cda 0x20c42998d0d18ce 0x27c41a8b6913ae)) (q (w 0x20cc24c80350986 0x20bc01984f5106e 0x12944e284a306da 0x189a019c019094e) (w 0x129c09488351706 0x6425184a5138a 0x1bfc4a1409f859e 0x166c3f08173056e))) (q (q (w 0x1d943678723134e 0x20c428e86150eda 0x130c027882d064e 0x12944e280b10c82) (w 0x20dc2f3809f0066 0x13e4198019094e 0x82c06cc0e5047d 0x2772073c0b102e6)) (q (w 0x56c2b487990466 0x22bc0dd88170aca 0x1b1447986df01ce 0x1f840b982b70d96) (w 0x121405d84b10b36 0x3434633882d09e6 0x2da44eb88310a66 0x1264261804f106a)))) (q (q (q (w 0x271425388370162 0x6425184a506da 0x332a019c09f0066 0x2a5c0528d1901f2) (w 0x27144dc80351876 0x128c252836d094e 0xd6261801907fe 0xcc01a8cc51651)) (q (w 0xad45208614809f 0x1cac39186cf0eca 0x1904094851d14ea 0x371c3f0409f8162) (w 0x3464167872902e6 0x13c418809f106a 0x26e405d803509ce 0x20b41b780b10986))) (q (q (w 0xdb44e2887106ea 0xffc00c84a3094a 0x4bc00c84e10066 0xce6b589e28033) (w 0x53407c89191991 0x6600c84c6806b 0x1772027cc5110e1 0x27e3138a0713c2)) (q (w 0x2c63fd894f0fdd 0x23ba073c52d16cd 0x3ae22f8ab507ee 0x1102076c5f918d5) (w 0xefc1d740ff8712 0x4be4b687f08253 0x4ee327864910d1 0x2dca0c3cf3f1091))))) (q (q (q (q (w 0x6ae00c8da91436 0x896324864b10cd 0x222a11cc64b1061 0x46423f423f8032) (w 0x21e438982438032 0x2ec496823e84bf 0x28dc25d8c670a6e 0x97a14cc4e102a6)) (q (w 0x214422080bb07ce 0xa6425d838d18ce 0x12dc24c89ed146e 0xa7e00c88868533) (w 0xafe00c8e9d1b25 0x13bc1e48a030981 0x43c15f430b95c6 0x190c16d8a5e864f))) (q (q (w 0x110c05d81aa86cb 0x1b6438b8be507ce 0x310c3f0894f038a 0x20ac3e68da9105e) (w 0x237424c8019099a 0x27f425f41ab899a 0x20bc40b8119038a 0x5443f088371056)) (q (w 0xc4c14c859702a6 0x30443b4299899a 0xa621ccc0191ba2 0x6ae0d584cd11ba) (w 0x2a2a14cc01916a9 0x222412143ab8bfa 0xeee00c88b88767 0xf3600c81731209)))) (q (q (q (w 0x2a721f8cb590c4d 0x59a21fc3c50792 0x114e12a83611d7a 0xafa23ac5391709) (w 0x89415fc4990232 0x20ba242c82b0356 0xfc2247c8310da6 0x278a258c6330bca)) (q (w 0x332408c88ef15b2 0x1eca25bc0190932 0xc046a7414b8296 0x192c32688208977) (w 0xafe0d582bf097f 0x1264498848f0fc1 0x6ac1858119099a 0x176a247c2bf02a6))) (q (q (w 0x1f1a261c6230a0e 0x123c25b44c78182 0xafc0a981ab090a 0xece00c83b2857f) (w 0x6ae0d58239057d 0x107c21384c30881 0x6ac41542bf899a 0x4ee09d886e8357)) (q (w 0x6ae26f81ab106d 0x293c05d892915fd 0xc4c4158da9047e 0x6ac25e84990032) (w 0x123e3288834890b 0x268441044b7902e 0x12dc24244eb9272 0x140e00c877c890b)))))))) (q (q (q (q (q (q (q (w 0x141e18e822117e5 0x145600c88f90289 0x1a4a242c4cd0909 0xb8c32d45218b26) (w 0x177415e809e8a4f 0x14cc63384f1006a 0x17e4311891911e2 0x28e2294c1ab090a)) (q (w 0x1f44425865315be 0x319c05d825f1036 0x188c24c88f10a6e 0x6448c82cf0bf2) (w 0x2a0468684bd07ce 0x12142fc86230a52 0xc7a12fc4cd0356 0x1a543358ed9038a))) (q (q (w 0xc4c08c847f0e32 0x23ac18f44858032 0x21240e28da91b56 0xf9c0ad8c85090a) (w 0x13c42ee85db04c2 0x126462187e114e2 0xa22242c01904be 0x14a622185df01aa)) (q (w 0x14fe41a864f1061 0x177c29480a501c1 0x20aa070c44314c6 0x3841f3853f0766) (w 0x16a070c33f0626 0x126424280e10a7e 0x38600c825f0356 0x38607084bd0355)))) (q (q (q (w 0x6464281190edd 0x121606086b48767 0x3a62070c8c701c1 0x9542e045298032) (w 0x6418982ec8a87 0x111c011819085db 0x166427783751662 0x216432788548047)) (q (w 0x1f8429f82ec8ac3 0x97c07088dd1952 0x38626681ab097a 0xbb62fc8a070df1) (w 0x3860d5825f01c2 0x38412fc45d11e1 0x38bc27840e18356 0x6448141ab82ce))) (q (q (w 0x15fe3b4881688bb 0x1724263c4c70f55 0x293c494847f0212 0x194441345838032) (w 0x29b22c5c92d10de 0x160c2c6ca3f0506 0x13c44e083e70b2e 0x162c24c8a7114ca)) (q (w 0x130440283c9078a 0x160e0708cc9099a 0x64321887b0afd 0x55c53889c10b2e) (w 0x13041e283c90b06 0xf162c584cd1992 0x33241e2841f15d9 0x2b721e2c4df099a))))) (q (q (q (q (w 0x1eb456e457f8032 0x1dd440f45838032 0x162c2c188271042 0x1b822c1c4990032) (w 0x10a41758a27157e 0x16ae00c88670f7a 0x8c41ac88410dc1 0x20dc2c588170b56)) (q (w 0x24c43f085830506 0x133424c80e1100a 0x3bec23f4583878a 0x16ae00c8a4f1252) (w 0x1136323844d0b19 0x2a5c2d5c3e70b55 0x12642c5858309e2 0x17a622e88168b07))) (q (q (w 0x24c43f087910b16 0x29922f8c157099a 0x133466485f10b56 0xf142c184610b16) (w 0x143448d43c58932 0x280c22b844114ca 0x133466483c5083e 0x10fc4e28b6a878b)) (q (w 0xf9c72f443f899a 0x133466484df14ca 0x3843e488150616 0x107c36a44578032) (w 0x115a2d5c4cd0b07 0x113a22bc3c50b16 0xd5a2f8c9f11376 0x185e2c588170f5a)))) (q (q (q (w 0x6ec2b285d90651 0x55c6428791040e 0x242423f81010c2e 0x293c321892910f6) (w 0xf041f3858b0932 0x285230bc0190792 0x16342ad89f30202 0x133424c86170c8e)) (q (w 0xf0449087e10b16 0x641f384c10792 0x10fc26684df14ca 0xf1418585ab08ae) (w 0xd943fb43c59992 0x29c427885ab089a 0x21442c584cd1992 0x206c42780e11012))) (q (q (w 0x293a1b2c019078a 0x61c48780190b16 0xf14428849906ca 0xd9600c8e44830f) (w 0xf04490844d8fc2 0x16ac42584c10792 0x206c0c3830b087e 0x332407083c51012)) (q (w 0xf1658087cc830f 0x115e00c8a4f1252 0x19243ed8e951601 0x56c41b8c8508ae) (w 0x1f842d58a9707ce 0x33246218a71198a 0x162e26681870c8e 0xcf6220850d0679)))))) (q (q (q (q (q (w 0x89419e83e708ad 0xcf626684df106e 0x191a09dc2250275 0x20da112c4cd067a) (w 0x2a5c19ec3e708ae 0x4ec11284f10b56 0x8964158cc90b16 0xf9c3d7846114c9)) (q (w 0x24a434a847f1736 0x1fbc0848a4f0c86 0x133409d80850f92 0xb7c79244578032) (w 0x20d43d9882d0fe6 0x3084263450d8032 0x56c0ac8c85111a 0x6409d86430d2a))) (q (q (w 0xf041e489210fc2 0x133409d80850982 0x38424c84570032 0x61c664843f0b56) (w 0x21641582250616 0x1eda0c3c33d11dd 0x1e74513815705b2 0x240c3be822f0dbe)) (q (w 0x61c428881b0fee 0x642668c430fc2 0xf2c6a585c0830f 0x574095804d1c82) (w 0x12ec72c85f101be 0x13041e481870506 0x100c4028c43182a 0x27b456284f111de)))) (q (q (q (w 0x214070845f01d6 0x205a0c3ccc9099a 0x206a112c8370c9a 0x61a19ec8510c9a) (w 0x37740824187844a 0x41640488150f92 0x115e67e85391d51 0x1a5461084c70291)) (q (w 0x6441b83c50e32 0x170429c86108977 0x5cc06088d70442 0x12ec42387f70f6e) (w 0x32140828c1508ae 0x310c0ad81590fc2 0x23bc27883e7030e 0x27b42608ac50792))) (q (q (w 0x133466480e101d6 0x3ae00c808508be 0x12fc76088e51dcd 0xe620c3c837190a) (w 0x1f343d987f30212 0xe6641b84bf102e 0x59c02681f30795 0x2d9472c80390256)) (q (w 0x2e1c5c08283176e 0x20140c381570732 0x38424c89310fc2 0x130407584cd1992) (w 0xe6042845f057e 0x268c3f088e71b9d 0x2124425833d1262 0x126401c88511036))))) (q (q (q (q (w 0x2c6201cc0eb099a 0x58410b85410242 0x14c223834f03e6 0x3aac095837f009a) (w 0x117c26688051cb2 0x175c2fe84cd1746 0x23bc201845f13c6 0x21466480e10072)) (q (w 0x243c2a4403981d6 0x424466868d1252 0x1f344178ee51dce 0x20c43258019190a) (w 0x24c43f0882b106e 0x18ba026c15b099a 0x1dcc76088310c96 0x14e41b83c50e22))) (q (q (w 0x212c2b5864b0f01 0xf9c02988511092 0x1344f188ef0bca 0x332424c80eb0072) (w 0xe600c808508be 0x1e4a026c4cd11ba 0x3962029c79f02e6 0x2052075c1df0256)) (q (w 0x20243e4880311da 0x2b5a075c0e101d6 0x3abc24241218032 0x4ae00c87bd0ffa) (w 0x3cf2090c64b0241 0x21443ee87a90212 0x18ac0db812b0242 0x7540b38adb06be)))) (q (q (q (w 0x5641bb8c85020a 0x6ec3f080eb02b6 0x174c2af85650b36 0x278c2f285fd0bae) (w 0x275426083c9009a 0x23bc2d583e70806 0x21422f80390616 0x6407084991992)) (q (w 0x1366f38cca8073 0x2572042c18d1811 0x165c48d40eb917a 0x3860708804820b) (w 0x28fa01cc13d0071 0x3b042a74121918e 0x27ba095c837105e 0x1b8c457418785b6))) (q (q (w 0x6448041b7830e 0x107c2138b62857f 0x21540b987fc8617 0x8e6788022867b) (w 0xadc1bbc0c10f65 0x190c3cc86cf02ae 0x1f845388da712a2 0x643f984cd020a)) (q (w 0x24c475b87e08733 0xe7c37643cb8032 0x11fc23e810d0216 0x179420b85db07ce) (w 0x14740c3861502ee 0xf2c278882d1e4a 0x1e0c527887d1252 0x23c41c083991062))))))) (q (q (q (q (q (q (w 0x20bc25b8ec30fe6 0x20ac40b88350f9a 0x6401c84cd0932 0x43600c87828217) (w 0xdb20bbc019156d 0x133425c89310046 0x8e01c84ef163a 0xcd419c853b1725)) (q (w 0x61e01c84b5087e 0x14743f98da7036d 0x20d47618831105a 0x32a43f084eb102e) (w 0x8c0708187099a 0x8e01c84bd0216 0xe4011833101c1 0x319c01a8c6a8047))) (q (q (w 0x17e422f88f10c46 0x8e26680390046 0x1e4400c86e7102d 0x6cc1cd83d9190a) (w 0xb3c4e8833502ce 0x2d5c3f080bb01b6 0x143c28284eb088e 0x3314478825f06ea)) (q (w 0xe409084f112be 0x38401186470616 0x21d46e74035899a 0x6440b8831028a) (w 0x40405d810b8fc2 0x156c12f89f30be2 0x48448d8a811952 0xd401c88dd09d6)))) (q (q (q (w 0xd6266802301c2 0xd407083310071 0x246455c82c6806b 0xa0c5b183391b42) (w 0x8c01a80e10bf2 0x160c67540238072 0x20d201ac02314ca 0x640a24039997e)) (q (w 0x48600c814881c3 0x50a0a2c019028d 0x6424041438032 0x52600c8434828f) (w 0x10ca0c3c019086d 0x6424141b78032 0xc2e00c88de84bf 0x235a1c0c0191119))) (q (q (w 0x6451c43998032 0xe7e00c8a608737 0x1c6a1e5c0191129 0x6432144178032) (w 0x10ce00c8a4e884f 0x297221ac0190f09 0x6452144378032 0x115e00c8be6887f)) (q (w 0x2dfa23ec0191131 0x6444f447f8032 0x120e00c8b9a8903 0x36aa242c0190f01) (w 0x6452944bb8032 0x10ae00c842a897f 0x3722260c0191b99 0x646d644eb8032))))) (q (q (q (q (w 0x152600c87868a77 0x2afa2adc0191c45 0x64631458b8032 0x16ae00c89068b1b) (w 0x39a22f8c01914a1 0x6451146178032 0x18ce00c8e1e8c5f 0x3ce2320c0191199)) (q (w 0x646f546438032 0x1a2e00c86b48cdb 0x2dca33ac0190ce9 0x6402d46938032) (w 0x17ce00c85f280b7 0x172235ac01914a9 0x746c340198032 0x1ade753829e8b93))) (q (q (w 0xd2362c1730731 0x14e45ef46cb93b2 0x181e18186068da7 0x14e41838be30da5) (w 0x2dc236acd5502c6 0x386c2e046db88de 0x278236ec9ed19d2 0x16fc5ea8da1035e)) (q (w 0x15ec278852d1bfa 0x20da370ccc50b12 0x2e8411246e78c9a 0x12c2b146e988da) (w 0xa400483a9079e 0x9fc0c9807f0102 0x95401d816704f6 0xdec374825d04a6)))) (q (q (q (w 0x2a9c2dc84f10a72 0x272c66286e10b7a 0x117c2ef85db13da 0x1c3a025c46f08da) (w 0xf3e64281b71db6 0xf3c3fa86c51275 0x366c3f08c851b62 0x112c2d0825d04a6)) (q (w 0xf3e110846f08be 0x158e422864d1031 0x15ec2de83cf0449 0x27b466284f11362) (w 0x2f5411243cf9396 0xf3c553852d0b12 0x2e842ec89ed1396 0xf3e02583e708da))) (q (q (w 0x39e22f859501cd 0x117c1e786a10e3d 0x2b6c2c485c08d8b 0x1a5409046e186c2) (w 0xa438780690dd3 0x6cc6d88081036e 0x243708563061a 0x255c4f689cb039e)) (q (w 0x112c310829b119e 0x117c1bd84cb08de 0x19343f841b388da 0xcb4144429b9002) (w 0x14e4112829d02ce 0x6ce2cb81b30c4a 0x36e4165816912d5 0x47438781b70176)))))) (q (q (q (q (q (w 0x38fc4758144823b 0x474403883d1c02 0xbec0ad8153190a 0x1f840d98a3f044a) (w 0x39c36285930b2e 0x177438f8261015a 0x112c02583e7079e 0x11b45d0846f08be)) (q (w 0x59c12c88168097 0x2e844aa85fd01cf 0x1654025861b08da 0x31416488008367) (w 0x1cdc38481490176 0x139c2ea836f0a9e 0x1f842898517038a 0x20540b38251034e))) (q (q (w 0x19342b188630f86 0x117c22581b306a2 0x255430f85fd08de 0x16e42b4846d1742) (w 0x1654025861b13da 0xb2604789628367 0x524387887b06a5 0xdbc14d80c505b2)) (q (w 0x59c0d3851716ae 0xd4432685630f86 0xa6e2ca89550442 0xad401582950591) (w 0xe8207ac0f701ea 0x1aa41f5841b0936 0xac078802d0b5e 0xae410180888057)))) (q (q (q (w 0xb6057808f00c6 0x258c0378171002d 0x19c401580f3005a 0x196c337815f0dfa) (w 0x19ec38380f505a6 0x153438786cf0d06 0x1ce42a781bf038e 0x15a406281490e16)) (q (w 0x1fc42ca89ed0b72 0x207c3cb84e706de 0x2d5c2b188270f62 0x96c3f085130a2e) (w 0x66c12881a704b2 0x6cc14d81670b2a 0x117c22589cb0762 0x187c2fe85e508de))) (q (q (w 0x2e84025861b12aa 0x272c489859508da 0x12c30d859513da 0x162437380e6802f) (w 0x27b44e58caf0b72 0x113c14280e28057 0xb601b81b90332 0x35f43f98da70571)) (q (w 0x16242a14063851e 0x23a433280628113 0x36c4090868d0d1e 0x9644b8802d1afa) (w 0x3214278826102ce 0x3c3c6d8402d8112 0x1a3c38481b70176 0x382c2498101028a))))) (q (q (q (q (w 0x17041e1834d0ec6 0xf9c04485970c8a 0x17f401685e30f16 0x224642859709e2) (w 0x1f840ad81531052 0x27b44e582250b2e 0x117c22580170056 0x17f42368ba108de)) (q (w 0x26c4025861f0c36 0x2f6200bc04b0c36 0x16f2015ce1d0a6e 0xac1b6857b08a6) (w 0xae36985931aa2 0x59a016c2551c79 0x59a025c71f0bfa 0x12c27880638756))) (q (q (w 0x339c4d484cb005a 0x5c01586d313da 0xac3228ce68057 0x238c5d0402b802e) (w 0x6bc0b3402d8bf2 0x7d4311862b0bfa 0x22670e8c810a6e 0x5c015802d0449)) (q (w 0xae1518e8c802f 0x892016ca8f0b0e 0x17ec313802d06ba 0x5e419801708d2) (w 0x222016c8fb030d 0x33144f688f11396 0x12d425c84a70e3e 0x14dc47840898bf2)))) (q (q (q (w 0x17e4044845f0c46 0x14dc1ae862a8113 0x20cc00b8089044a 0x39e70b8016811f) (w 0xc741d981c51091 0x1a342f188e907ce 0x14ec6d484bb04c2 0x56c1968c85100a)) (q (w 0x2764011804b02a6 0x33142cb8a030fc2 0x1b4c04780e70b26 0x5c04482250932) (w 0x5e00b84df1066 0x355426f8b6913b1 0x2882047c0170b86 0x13941b585b1151a))) (q (q (w 0x39e265859319ce 0x472078c35f0b81 0x10c47548a6f04c2 0x2012079c7e11b62) (w 0xa475680b11326 0x282c53781930102 0x6dc1f389bf0202 0x1a3434788e90e12)) (q (w 0x170c36a80f30242 0x1ba438740298fc2 0x3aa411540818292 0x36c401480808163) (w 0x20a42e186d50162 0x1fc64280f10c42 0xf5c0ad803b02a6 0xdec5a983c3074e))))))))) (q (q (q (q (q (q (q (q (w 0x11a422f846d1682 0x1f8404780e70896 0x16542cb86d502b2 0x132c00b85c30b26) (w 0x7c0cb40298d42 0x29bc1508d308077 0x2a1c0038cca8103 0x86c27a818d00fa)) (q (w 0x10842be84db1936 0x2a2c5b881671786 0x32bc1f189cb0c0e 0x35cc66e85bf078e) (w 0x23e70e8d550a5a 0x36d2058c1f11a91 0x7c10d80b11836 0x355468b808f032e))) (q (q (w 0x2c460d81e481cf 0x345c0738d0f0432 0x2a6446e40b19aaa 0x35540a9834d054e) (w 0x5c2e180b103b6 0x25c44bf8cba81cf 0x326c10d801f032e 0x355456d80e702a6)) (q (w 0xa4058808f09e6 0x86a00fc0170b86 0x7442dd8c9b1826 0x23c058801f0afa) (w 0xf1200fc0170b86 0x23e41b882b07de 0x1a3449480b19052 0x321448d8db10242)))) (q (q (q (w 0x5c0a9815902b6 0x7c3f080291aaa 0x39e74284e4803f 0x36da078c0291055) (w 0x23a079c0e110f2 0x3554079868d1252 0x23e0a980170052 0x2c041308af50e31)) (q (w 0xbec3d587c3058e 0x2ec6d88db90186 0x10b407883ef011e 0x355400b815902a6) (w 0x2aba078c829011f 0x339a07ac2fb1a02 0x14b42108035806a 0x2da4266862b0c4e))) (q (q (w 0xd207bc45f1aaa 0x16c400f4035899a 0x188c01a841f1352 0xc0c1b08d631516) (w 0x110c5b480f501ee 0x355407884cd08be 0x3c600b85c30052 0x188c2d885b7003d)) (q (w 0x107c21089a9155e 0x2ae4053840f081a 0x3c400b85c30052 0x2da4538837e803f) (w 0x35542668a630882 0x23c41480170b86 0xa422f88288053 0x306200fc01f011e))))) (q (q (q (q (w 0x23e19680299b2e 0x5c2e186d51835 0x5a4712401f803e 0x3d611c883681e3) (w 0x189423689310a81 0x476038812081ef 0xc32098c01d0261 0xf5c7664193854a)) (q (w 0xbd46848626832f 0x32740e884f48333 0x167412480850432 0x6ce6338540810b) (w 0x18a20f2c1070289 0x22c4090422b899e 0xc00380e28493 0x104404c86ec852b))) (q (q (w 0xb260ce82048537 0x30721afc5951465 0x180c54543618b0e 0x2a9c0fa835e86f7) (w 0xd7e43d835883eb 0x50a1d0c66901c1 0x1a5421343a78202 0xec671582b68757)) (q (w 0x11721d9ce2b0411 0x71421b43c58442 0xfae328857e879f 0x32da207c2811af5) (w 0x209a092c125014e 0x179472e441b8bce 0x30bc0b08b18883f 0x2e7c48c4437985a)))) (q (q (q (w 0xb40a144539e4e 0x14e464385be805b 0x41c733449b8c8a 0x9b4733453b84da) (w 0x2db429885208a87 0x14861b3836b07ae 0x23822a6ce4d1725 0x189a2b1c1190212)) (q (w 0x6da2bec6050546 0x136431545898e12 0x205c32988308b63 0x126c26b8a068b6f) (w 0x16ec26b8b888937 0x135e32285390b72 0x181e3e081570f4d 0x15f2310c4e910c1))) (q (q (w 0x18e424d81671396 0x205c24781f90b0a 0x18a64c781668937 0x18a4268857d02cd) (w 0xf5c1ee8ba88afb 0x135c2be836109a6 0x126c40b848f0c8a 0x89440b86531062)) (q (w 0xf76749857687af 0x59a247c3c10759 0x272c25b4305860a 0x4ba269c36b0937) (w 0x129c5a9412f8f5a 0xd4e16c835289af 0x15f640e87b90ff2 0x1d0c3dd83530ff5)))))) (q (q (q (q (q (w 0x984212857d09d2 0x21ec3a985cb0b9e 0x8841eb870f0e0e 0x31416587f286a7) (w 0x2ec0b387b3034e 0x165c1f783530cf2 0x26fc41543539052 0x69c77f8b430646)) (q (w 0x15f60f9842502ce 0x2012314cce50449 0x96c16c8629132a 0x20bc0b387b30fe6) (w 0x7cc3f085a1102e 0x7cc1a9860f0afa 0x20cc0cb85e50c3e 0x2d7430d86dd0896))) (q (q (w 0x16144c78bdb0b2e 0x126c25c84e307ae 0x12dc22f846f044a 0x126c0cb882d09a6) (w 0x26221a9c4b7044a 0xd4c469861b11e2 0x12dc23684e3044a 0x170c00b84b686a7)) (q (w 0x1414278435386a6 0xd4e1a985b68937 0x101a25ccd0d0c45 0x27b4553440799d6) (w 0x18dc4cd88f089a7 0x138459544e389ca 0x1702282c4a711e2 0x2f44640457d97a2)))) (q (q (q (w 0x2e3427a46298b2e 0x14e449b859514fa 0x19be57e8ce68c9b 0x19ba1bdc37b09a5) (w 0x12dc1a9822507ae 0x339c30185b30b6e 0xd4c2db84b709ca 0x18a2269c3d7044a)) (q (w 0x134c478853709c2 0x16dc25b822506a6 0x18a619c88048b67 0x6bc302899502ce) (w 0x1f844978623059e 0x194c32887f30b66 0x14dc270857d102e 0x134c282882f11e2))) (q (q (w 0xd4c25b80170b86 0x20b411285b707ae 0xc0412b815c802f 0x11d45bb862b02ce) (w 0x13842be84bd002e 0x12dc26988f10a6e 0x5e11283530b6e 0x138400b84e31515)) (q (w 0xd4c25b85b709a6 0xdea00bc3d7044a 0x181432681670b0e 0x140c59f42259516) (w 0xdee038814486a7 0x20221ebc0170701 0x2a7a079c69301e6 0x15fa25bc55f077e))))) (q (q (q (q (w 0x1632269c627059e 0xedc585822902da 0x1cd40e28cef0aa6 0x3c4667416d8866) (w 0x4343f087271886 0x7cc19c880502da 0x1cc435d882f09d2 0xb3c17382e10cc6)) (q (w 0x1684316860f0afe 0x13cc41981e7105a 0x5c40b84d30bf2 0x89423a8bd302ce) (w 0x1c9c72884fe82db 0xb9e41984e9021a 0x13862e687550219 0x1aec417833905cd))) (q (q (w 0x1ecc180862b0a36 0x2f4c0b3882d02da 0x134c2fc84f308ea 0x5b600b8225102e) (w 0x2ec21884451051 0xb3c27e839f06de 0x1c9c31186270a36 0x17442f283e7021a)) (q (w 0x1d54416826d0b9a 0x8940b687f3021a 0x2e2c0b342e7802e 0x27dc22e44318672) (w 0x12345108539077e 0x10c419c864502ce 0xb9c40285470c72 0x179423f83e70c0a)))) (q (q (q (w 0x134e4198817002e 0x1f841b78da708f9 0x20b432285971622 0x18e421844e39066) (w 0x20ac1f7882909c6 0x1814173880509a6 0x5c2f2847f0c06 0xb9e0b68833044a)) (q (w 0x1112218c1051051 0x146c1b7862b11ea 0x1f846d384ff08fa 0x199441688290862) (w 0x11fc1f3810d0e4e 0x1fcc11280170bca 0x20aa218c83302da 0x11fc21883ef094e))) (q (q (w 0xb9c41980170bca 0x205c28186df07e2 0xce414442e7802e 0x17745f68de5015a) (w 0x24642fc809f0bb6 0x13a4173409f82da 0x151c278809f1066 0x123a04fc225105a)) (q (w 0x157c02b8989094e 0x20bc4c285930af2 0xf1465942e7813e 0x18140f781670a72) (w 0x5c40b898505ce 0x246204fc09f105e 0x1b7c04f84f316b2 0x5c11288170a06))))))) (q (q (q (q (q (q (w 0xbfc0bf8cce813f 0xb9e4a58434844b 0x2b0c1e2c1510f99 0x133441484cb1056) (w 0x1eca1f8c29f0cd2 0x1fca1f8c3f102ae 0x10c60b4818b1b96 0x205a1f8c53f07e1)) (q (w 0x2b046e544459d86 0x11443f9850d05be 0x6da247c8350f66 0xa7a269c4510186) (w 0x90422e44e38e1a 0x1e640ac88170a0b 0x15f60a687b28a1b 0x1eca193c49d064d))) (q (q (w 0x20c429f83f10a1a 0x14360a687cc87e3 0x179427788851059 0x348a2d9cb63141e) (w 0x3c022dbc82b0212 0x20d441885b30676 0xb7c4cf45b38a7e 0xdbc2d987f3091e)) (q (w 0x5241f384791066 0x199448784d31b02 0x10cc21f870d10fa 0x16dc3e6829f021a) (w 0x3a422880c3047e 0x20ac418864507e2 0x133441a88290996 0x3b7c68d41498a7e)))) (q (q (q (w 0x30440288d8b1322 0x132c32284ef17e2 0x4641d0423f83b6 0x139c6fc821e8743) (w 0xc7c2e881690376 0x1b3436c87590572 0x19141f7826d0742 0x344265882b0232)) (q (w 0x1d6a1f8c4cd1052 0x123e08c85d113f6 0xa5410f85c900f9 0x368418081d1010a) (w 0x13d432282cd1b1e 0x21413687f2810b 0xfbc273848f04c2 0x1fca042c8291066))) (q (q (w 0x140128b5f07e2 0x19140428519193a 0x201426581491056 0xe8a042c4cd1066) (w 0x10541c283b50a96 0x97c18f8ec50086 0x50c64881870486 0x1c3438b88e90ea6)) (q (w 0xae436686c70cd2 0x62c3f980d104da 0x201408c808502d2 0x1334414883307de) (w 0xe8a042c4cb1056 0x10541c283b509d2 0x97c18f8ec50086 0x50c64881870486))))) (q (q (q (q (w 0x1c3438b88e90ea6 0xae436686c70cd2 0xfbc08c80d104da 0xbd4153858e8487) (w 0x19142af85671786 0xbec54c431f82fe 0x10cc2e780170bca 0xe8e38a89290eaa)) (q (w 0x5c28d82fb0b61 0x1d4c44b843309fe 0x20bc27485d10eae 0xe8c12f839d063e) (w 0x1fcc1f781190292 0x20a440281690486 0x97e265882b099a 0xc0400b8d230f65))) (q (q (w 0x1be441b431f85f6 0xe8414f80170c96 0x98418f82c70176 0x90c3f9817f04be) (w 0x201408c814902d2 0x133441484cb1056 0x150212fc82d1062 0x6641d1c62508da)) (q (w 0xb1417c8d110542 0xe8e1d18626876b 0x201462e83a10eb1 0x133441484cb1056) (w 0x1a427d802c8743 0xe8c2258d15098a 0xe842f286270c4a 0xfbc08c81490c8a)))) (q (q (q (w 0x2014416824304da 0x132c41584cd1052 0x20a41da87f301a2 0x13cc12f8149099a) (w 0x1fca016c833010a 0x216167831f0a86 0x201408c8149005a 0x20a441984cb1056)) (q (w 0x369c121402d899a 0xe8a121c82d0fe6 0x13645be40818102 0xc7c04081631526) (w 0x201408c81490486 0x20a441984cb1056 0xb601687e1099a 0x201426586b51055))) (q (q (w 0x192c1a188368103 0x37fa121c831002e 0xb1c3d982611792 0x2043aa80bb0186) (w 0x20cc1f78149021a 0x132c41584cd1052 0x59c26c8bd28103 0x2043258243106e)) (q (w 0xb40a488311d42 0xe842f28a98805b 0x20a401687f301a2 0x2144198149099a) (w 0x52426688291066 0x132c41588050232 0xc0c7698836805b 0x20c400b864b060e)))))) (q (q (q (q (q (w 0x12742c540818292 0x1a341308837010b 0x1bac73380ed0f9a 0xc243f984d902a6) (w 0x524266882905f6 0x132c41588050232 0x3b60168081059e 0x28343f983010f65)) (q (w 0xb3c56f82438dd6 0x133441480ed102e 0x20ac40281190292 0x2a62076c0810996) (w 0x9842c5425f8bf2 0x201408c88e9051e 0x3bc2181c7cd093a 0x20dc0a983030d1a))) (q (q (w 0x20a441580e904be 0xb42658149099a 0x97c41b430381da 0x5643d983030c96) (w 0x3b401681491062 0x1334691882884bf 0x132c41588050232 0x1432181c25f002e)) (q (w 0x37fc2fc8837064e 0x20140a483030f66 0x3b401684cb1056 0x18aa016c25f002e) (w 0x28343d9846f0486 0x3b634a84cd1052 0xccc112899102cd 0x1fcc03482210fc2)))) (q (q (q (w 0x3744090845d06ca 0x1f340a687b30186 0x20ac32280ed0212 0x109c34a887b0996) (w 0x1f32076c4cd1052 0x132c4158ac302a6 0x1eca112c4cd1052 0x90e0a482250db6)) (q (w 0x205a12fc1cd0fc1 0x109c34a824301da 0x3b6418802d0292 0x192c0408daf106d) (w 0x3b60a4883101da 0x5c3258331106d 0xdc412080768607 0x22bc1ad81170226))) (q (q (w 0x30c50681870242 0x1ecc19c8de48227 0x132c41582cf0226 0x1c34213869510f6) (w 0x1334414882d053e 0xc9e06187b2863f 0xdc6225846f179a 0xc7c089857d0161)) (q (w 0x205c1b8862b059e 0x1a54494870d0486 0x109c219829f10f6 0x3b441983ef0606) (w 0x132c4158831105a 0xb40a484cd1052 0x139c0b4895a81db 0x44e32285111c72))))) (q (q (q (q (w 0x172c0b484e70a25 0x1c1c36787531b96 0x44c1b781870e1e 0x188c3f985e501a2) (w 0xb3c322846f0602 0x1334414883307de 0x61a089c4cb1056 0x1914288836f09c6)) (q (w 0x139c23f431f9052 0xc7e41985e5063e 0x188c1d0c4e306e1 0x44c3d980c3063e) (w 0x20c4419830307de 0x133441484cb1056 0x44e076802d0292 0x1cd4518847b1419))) (q (q (w 0x109c21986430d2a 0x20a4265882b1062 0x188c2f28081099a 0x52426c8937106e) (w 0x3b4277882f09ce 0x1dec31843038226 0x61a18fc8371d82 0x28c41b784770e1a)) (q (w 0x190c0b487350a2e 0x3446e58433053e 0xc0c3d983010fe6 0x13bc417831f0d9e) (w 0x20ac418864509ce 0x3b426688290996 0x188c2f28081059e 0x44c26c8937106e)))) (q (q (q (w 0x1b3c21341878292 0x133441489170862 0x13640408149059e 0x3b432281870a26) (w 0xeac121830c8607 0x61c75d80810556 0x136431185fd01da 0x20618181130292)) (q (w 0x283c705855d0ec5 0x2043f9828311b2 0x17f40c38ebb02ce 0x132c08984d90c46) (w 0x3b40168149099a 0x38c05180ea8103 0x35f46c782c7052a 0xdc2051ca850baa))) (q (q (w 0x3242075c3ef15d6 0x1cd43868a3108ee 0x192c3218433053e 0x28c41b882f0fe6) (w 0x3ac4198daf150a 0x11b45b385e509ce 0x18ac312844b08de 0x20c432280ed0102)) (q (w 0x133441484cb1056 0x10ca040c02d0292 0x3ae76080a38e06 0x3b641888370c96) (w 0x22a45f78069074d 0x1fcc6d380d10fc2 0x1c9c27f816916ae 0x20b4213810d0d2a)))))))) (q (q (q (q (q (w 0x20dc32580ed09de 0x189c48c85e50baa 0x146c0a4883109b2 0x20a4016808109ce) (w 0x11a45de4113899a 0x3620c3c4cd0996 0x1fcc6d383cd1212 0x14d45ab882d084e)) (q (w 0x76c02589110fc2 0x133426581bb03aa 0x20dc32586270bf6 0x19142aa81871232) (w 0x61c48c802d1062 0x12e0a480810226 0x3663f980d1087d 0x20dc325804b01d5))) (q (q (w 0x61c31389190bca 0x2040a488310226 0x189c2f286308097 0xa7c487870d06e2) (w 0x20dc3258ec10866 0x12c41981491062 0x132c41584cd1052 0x44e29a8a8881d7)) (q (w 0x61e040802d0292 0x11fc0eac331002d 0x18140c3882d09d2 0xfbc01681490bca) (w 0x1334414804b1066 0x3ac41784cb1056 0x90e00b829e830f 0x189c1b883310e1a)))) (q (q (q (w 0xb40a480eb030e 0x12c41984cb1056 0x272a075c4cd1052 0x61e31384d117ae) (w 0x320c40b81db0899 0x59c29e836d0662 0x32940c386030c0a 0xdac5c143038c8a)) (q (w 0xc0c3228a9f061b 0xb4265804b01d6 0xc7e0a480811062 0x12c07583030619) (w 0x5240408831005a 0xc342ae8590861b 0x2040758303063e 0xc364188149005a))) (q (q (w 0xc3418fc3a10c4d 0x20c418188370c96 0x20ac040802d0292 0x20a402588330996) (w 0x522181c0eb099a 0x20cc265882b063e 0xc3626688290096 0x192c18685e508fd)) (q (w 0x20cc1f78831106e 0x132c41584cd1052 0xc36181804b09ce 0xc340c386051511) (w 0x3ac18184f30a6a 0x20401681490096 0x3ae19c87488097 0x52418482250f65))))) (q (w 0xd5c40b41498096 0x109c334887b0292 0x20dc32582cf053e 0x12c0da883101d6) (w 0x16c02d0102 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(11,1572993),(12,85770497646614),(15,136905372475521),(17,133605495619799),(20,75264561580615967167668396),(21,9335174031209408176300),(22,1966303),(23,62870636635062723996123271),(25,623997044361407791259945992392),(26,72846267115958794622501064),(28,138555110080629),(29,1035927981128999055),(38,67103352950441142543343768),(39,73450766923757856256327884),(41,8486322008206566809616),(44,73148756843296081651089613),(45,1117014766332076160),(46,13651113095330943262770),(49,75264598474125007253766312),(50,76171514204273410609610896),(59,1697181528371671154694),(63,11678122127),(66,1032515441575166157706720682010),(67,109412029908191688335450154),(68,1139547611231822045),(69,82209907541635740163252238),(71,9187568552321285054647),(78,127242468005662085500534803),(79,1139547611097399488),(80,534855084556336815274632355976),(81,70377133736044),(88,12766281925974237085811),(89,5679582271037008922094170879959050),(91,9335146994218279608473),(108,100064148774938),(112,19193348118),(114,12952395791),(115,9187568541877468266680),(118,138554573144180),(119,594281947880267333963476230187),(120,891425033308082321392344514600),(121,1288149352678916118),(122,16913399937),(123,616567892894552943086643044520),(126,67103315980378056556748938),(127,8191327264458147504329),(130,16174997679),(133,8855301942175141675030),(134,3440768),(137,9335174025712856686772),(141,102814874558598),(142,157233317068817),(144,19193315342),(146,70730351788215666627207306),(148,128656887865482),(149,13356577748428912345130),(150,119859250954395),(151,1116998272919207993),(152,8929224050653896237191),(157,138555110064257),(160,173174826385422),(161,157231907782670),(162,19193348110),(163,1558296054712582170),(165,10537279512),(167,71939720181063231424790694),(170,12953198616),(175,222104838832168),(182,9335174030109896605879),(183,13208413748962376736809),(187,66524816007216),(188,14462490573459618586630),(190,747804643539490373091471999016),(200,71939609680754869359984774),(201,9039769388963176186008),(203,1139547611097522381),(204,1121515066753458342),(207,891425031574052344718489616454),(213,75264635336085756714582188),(217,72544146395566073649102998),(219,1540279456911474710),(231,8191345281055344517259),(234,16980074625),(235,8191345281056015605907),(240,9335137998015013798062),(241,1076485117055426698),(242,157234122432526),(246,98967926169768),(250,1121528813870252205),(264,8634076146574324023435),(277,8486488680434569994374),(284,16107184253),(287,8966176092743833968815),(289,3506368),(290,33851841631294956146851856),(292,216198623455789070),(303,102815948431406),(314,282266651374322594358569009170),(315,34456525915544701768908806),(322,8966153571994233585811),(327,172635809087538),(330,117657945956491),(332,8389140528),(333,28110587807869520008265734),(335,3506304),(340,1094495120471548039),(351,576522879072927791),(353,828762947891413043),(356,11142090152090762821673),(370,5111781311226268831380319266767016),(371,3022976),(374,1139547611231617217),(375,1824019977129828369),(376,36269877760486248263516184),(380,8929061902373466005673),(386,1121498023584923801),(389,576496489652731918),(391,9150449853405433594033),(392,842270998598467723),(394,7505387856700126030729720984199195),(403,10201260055),(414,8855473083357954695207),(419,16979919005),(421,864793395117564060),(425,70373106712624),(431,238052857880624),(432,1139543212849496237),(434,7583834159),(443,10200997911),(445,157233317101585),(448,8590114830),(453,7416487435122425118868),(456,1135044011537080521),(460,216198623187353614),(461,157234122432534),(463,576491542320398358),(472,767540658079058148493460070422),(473,747733617413580559899878055950),(477,562999985562935343),(482,1187868),(485,576527280542253112),(486,4722830383870988599310),(487,4722848400468722704410),(489,75264598469620857803808968),(490,3173164278885084381190),(491,12885082126),(492,14228791441),(494,307042983687456023622700843014),(496,132505379938449),(501,8120705080),(515,599232500440088166436014022856),(519,842273747041968275),(521,921139219441970303187357696050),(523,68727597858924),(525,9298023770806375309376),(527,1094477526070108243),(529,121510733488343),(530,8486331036855090684078),(531,3539072),(532,1080983767806246939),(533,70372704010266),(537,3408000),(538,3473536),(539,5111642644108036047927687804731526),(540,9187577560622870315190),(543,8590147606),(546,136352328237113),(551,73450729886136376067539078),(553,76473745663672971351752855),(554,8929174493463661822102),(555,562985691509047338),(556,136903762043084),(558,8590467120),(562,119311441690777),(565,136903761952921),(568,9298280542513307295960),(570,1121528812863414441),(574,4722884455657577693222),(575,576524531696156754),(576,544999334170386520),(577,157233853972505),(578,576529479565672540),(580,1085496717980573866),(586,990912328102002771),(589,131407344902371),(591,1062978719843737770),(592,9335146978823103701131),(598,121510733349021),(600,940931153109909575861313175617),(603,8781713157805590659281),(604,75264635318068610969821394),(605,1288149350664855566),(607,68727597850716),(608,1288061932712206361),(609,75264635376620353927921863),(611,819740904289173527),(612,1288079524361379857),(617,1540297598853333017),(619,626470808524565250188259262668),(622,1139543212916678865),(624,576524531696156722),(629,28455182449),(641,3383424),(642,70376328011793),(643,94909458278089849632407567),(645,128106460790951),(646,1253404),(650,252231818252861462),(656,9335169526511544410281),(659,14315218372491477352488),(660,102265051414550),(669,4243142982560129671197),(671,16644964481),(676,576519580135342127),(678,9335137998014074421417),(680,1058470171944280203),(682,9298240007917839073450),(684,9335052420824926757018),(685,68727060570159),(688,1117024664419311718),(689,864759304283488283),(694,599232500440088165882096926854),(698,33853944816841031007174696),(702,1286168),(703,8590467128),(705,8486502194534135013576),(708,1896063827473743894),(709,1032515441575166157706788298778),(710,576487143736950822),(711,75264635363083714307678375),(725,4722830383871055749134),(727,222652312666118),(752,111829881547431942942285874),(756,12885950512),(760,70372703944730),(761,599233709660938544266187636774),(762,297140974715081595626671513649),(763,120960977617050),(771,136347495104528),(773,9298262511619103187123),(776,106115422912680),(779,576496489585623057),(784,9150638968851158327395),(788,16979959866),(791,252231819058159630),(793,576523978181894170),(800,216198623455821838),(801,4722929496602325114972),(806,9335174030110903435433),(810,14757976291497346990144),(811,213856219643910),(812,86447125308448151752818735),(813,213308745809960),(814,34456525915544702910005266),(815,224851335921670),(816,216057524879400),(817,224853617901608),(818,3449143),(819,4612194984014522097681),(820,3514655),(821,3547451),(822,1288149352678817839),(825,1117027411990945979),(826,981870489264152590),(827,3481873),(830,220455571390504),(831,2269453),(832,3449113),(835,3416349),(836,3547421),(837,211692274780913678),(842,3547423),(843,3187043),(844,3187015),(845,3186987),(846,218258695880776),(847,3318099),(849,9003105614086855344295),(851,8486484144393913065499),(852,222656742391880),(855,3383599),(859,70374851321870),(860,9335174029561080512725),(862,3186995),(864,1085468127255675049),(865,136355885244595),(868,15532703475857474396182),(869,8486502194534202138824),(871,3547447),(872,869297544836341940),(875,35063091929836598069747738),(885,157236001693722),(887,1824024375511933004),(888,76171477315281164759916679),(889,157783878418458),(890,224306009833544),(892,16980123816),(896,1414180314733232157),(898,3383639),(900,3449175),(902,3514711),(907,3514715),(910,8670969634171383144587),(911,9003105606939157643476),(912,4206317070396749398031),(914,9298212923639857995875),(915,3449191),(922,3416427),(924,3481963),(928,492749472607348385689250130003689879191592),(929,1085489568872742976),(931,13651153631026661179442),(932,12416549032),(937,3416435),(938,3449203),(944,116010826260627),(952,11806461178466844139537),(964,172627285393437),(968,1080969473349263407),(973,133605830647955),(999,106114751733806),(1007,9335174031760506552529),(1081,3383583),(1085,3547457),(1086,3449209),(1087,544999332492353592),(1088,1094503917638443206),(1090,13872496542763753201752),(1096,113643749955257344492838937),(1097,3099395317540793450536),(1099,3481959),(1102,100617260703894),(1104,74962256325246109491986630),(1105,8966117539901095993546),(1107,1292580925569687590),(1108,1058448728514674830),(1109,11142297321521979711530),(1115,8523395679932774555783),(1117,11142315338119512449038),(1118,1094477525801844870),(1119,11437526296992653131814),(1121,842273747645841542),(1124,999917328803635350),(1128,76171292834334579537576138),(1130,38688024556625686398550030),(1134,16175161566),(1140,3416379),(1141,2580767),(1142,4612208486017445404701),(1143,1121522765482574024),(1144,16980353224),(1145,3481903),(1150,1035929630799093894),(1156,3547439),(1158,139103053766856),(1159,3416445),(1160,9187573042176412975271),(1162,106114953126063),(1164,1139547611231617208),(1165,1949911),(1166,842267148361449518),(1170,1139547611231699122),(1171,1094504467595583658),(1172,3416411),(1173,36574249208860685067567129),(1175,9335174030110299455672),(1176,15503966383),(1178,139104395960529),(1179,1139547611231748312),(1182,1085494517078286505),(1185,13208413754460270542886),(1186,8892402622846677098663),(1187,74962293218737005958398120),(1188,1035930179346415643),(1189,3481969),(1191,1414189110826229786),(1194,76171219038350535755694252),(1199,16040878255),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1203,11142315338119445266446),(1204,9150639008432972570679),(1209,9150639005139001606187),(1210,17833685210871661313736710),(1211,13208332681418425950255),(1212,9335169527061367455956),(1213,1071985919098314891),(1215,1071985919098216587),(1216,13651113095329869389874),(1218,1139543212648317098),(1220,1139544862318485724),(1221,9335052420824927125704),(1222,8191345281055680061587),(1223,139104060407989),(1224,130853629173902),(1225,1414193508872806426),(1228,164378196393990),(1229,1085497268072218825),(1230,138546586230899),(1233,1711436585461702748),(1234,1085496717980688557),(1236,136903963369680),(1238,1094495120403939478),(1239,129207314784410),(1242,8929066404873044705419),(1246,999917328870744214),(1247,999919527894032538),(1248,74962293218737005958660296),(1249,134704738697353),(1252,8191340776356541169818),(1253,16711885004),(1255,100615380688935),(1259,9298280542513307254996),(1260,14832853192),(1261,8634112159971199967296),(1263,136903694032953),(1265,9187577558973267247304),(1267,1288079527045947421),(1268,138555110105300),(1269,1080985970856861853),(1270,16174973137),(1272,1094477526070509718),(1273,1094477526070542490),(1276,1139543212648243404),(1279,8966117539351138853014),(1280,626468692609219500911581560987),(1281,133605831188693),(1283,136905573990569),(1284,819734300642893839),(1285,98416760938634),(1286,157236001456153),(1287,1094498968359362743),(1291,1071983718934585510),(1292,1099011915513651410),(1293,157783878352922),(1294,391845605993062425),(1295,1121518367436062870),(1296,8634076146574324023500),(1298,15906275496),(1299,175930249584696),(1302,1135037413930541228),(1303,8892402629997260972201),(1306,7626978365444732941555844298317849),(1309,3911052058430999183366),(1310,1090000867967975594),(1311,1099011914909311159),(1314,1292563883072307222),(1315,5111707005503254189253835098546201),(1316,8966176068551893532811),(1317,5111756551216299013700069774164103),(1318,1085494518957400233),(1324,74962256293718160435437736),(1325,837765199746654355),(1329,999917878962176135),(1330,8486502191785355919560),(1332,9187577558973267239112),(1333,133605831123122),(1335,8486331036855090659496),(1336,16175128798),(1337,130307027828941),(1338,13208413754460270772294),(1339,824256049930616982),(1340,869295345343209638),(1342,9187550532427432263849),(1343,1121529913046130869),(1344,15772475614),(1345,1396163716999209010),(1346,8966176093294126874824),(1351,1139547611231781084),(1354,1121529911972389045),(1355,9298276039463033012434),(1356,136905574047928),(1357,1121530461929537689),(1359,8781713157805590659276),(1361,9335147007963584700620),(1362,139104530301141),(1366,101167352135815),(1369,1842129483595890698),(1374,1949913),(1377,1288079527045734425),(1384,1121529912576630989),(1386,1121529914053157077),(1392,32038452888361113923944458),(1393,8966180598543021744346),(1395,1666466560019808338),(1396,16175194158),(1401,1666430276203339874),(1404,9335151511563212128460),(1405,76473745650166570851860680),(1408,1558314196654506013),(1413,37480832969660159670714408),(1414,9335169527061367455961),(1415,114852675792886373922201692),(1416,73148203422957272563351750),(1417,76473450479736795956920521),(1418,1085498367919333552),(1419,76171477315286115515269330),(1420,55012618834602977764950150),(1421,1094504467595583690),(1423,8191327264457341984921),(1424,15906463915),(1425,1085496717980950733),(1426,8523395679382683443335),(1427,1630361895557636173),(1428,15973703895),(1431,8670960626972128403595),(1432,1071983720075436198),(1433,74962367014719950362837190),(1435,133053122240658),(1436,8929066404872709161106),(1438,8892402627796627038377),(1441,73148646126798443791212718),(1442,8929224050653896777929),(1448,599233709365912283561411625098),(1451,1094477526137757862),(1453,71939646596776408078729384),(1454,1139544862318362829),(1456,1121528814004502732),(1460,9298280542513911234761),(1468,162179173138438),(1475,1121523315305275561),(1479,136903627743435),(1480,623997044361407791259610415304),(1483,1121530462131069129),(1486,1067475172176052429),(1491,71939757254709658328088714),(1493,9335174027361318961352),(1496,1842034374364004401),(1497,157236001693710),(1500,1121529913046376658),(1501,1121529913046393045),(1503,102266796662930),(1504,1094477525197996179),(1505,130304208887976),(1509,1121523315305160857),(1510,12618090910408166268950),(1511,86747216783386328040857614),(1518,1950121864529895450),(1520,1135041812513890484),(1525,118210788794518),(1527,1058448728716075162),(1528,1094503917571096746),(1529,1071953480081825807),(1532,1441220608355999797),(1533,14020966716625669070901),(1534,1747432393037717551),(1535,222657211752454),(1536,1441222253865246745),(1537,1819489987075645487),(1538,102816485294234),(1539,133605831155925),(1541,1094503917571219669),(1542,981904030141407378),(1543,8781695141208057569449),(1544,8670987650769452613770),(1546,1121529913046163637),(1547,4827792911429812183138106617438374),(1548,106115422847144),(1549,12953542824),(1550,1085498367919390893),(1552,157236269916174),(1553,9335052420824927109274),(1555,1121523865061097589),(1556,1099011915781652655),(1557,9335169526511208620205),(1559,1135012671227568284),(1560,98416425255046),(1561,8966135548799832473746),(1562,8486502191235264069775),(1563,8486502191235264069766),(1565,1094498968963571890),(1566,1094498968963571893),(1567,73450582456316567458594962),(1568,9298276039463032750258),(1569,16175055023),(1571,1040432681274704047),(1573,1135039063399309484),(1575,765696606766293043),(1578,31131758528153741401669642),(1581,8855274904080005603375),(1583,75263602093181567148851248),(1584,1878064824006098994),(1586,11437499272096421175334),(1589,1121530462130847896),(1590,16443654365),(1593,1071983720074961031),(1595,1139547611231699154),(1597,9187564047074940698790),(1598,8634058074443668545626),(1601,1071985919098724522),(1602,9664061455),(1604,12483526683),(1605,1080966175620202523),(1607,105560699969583),(1608,1540279456911474743),(1611,824256600088977543),(1613,1085464278964977830),(1615,8966189605742276296870),(1616,995415378779332754),(1617,139104597278893),(1619,1139539913509036205),(1620,15772401839),(1623,1085498367650988208),(1624,616567590146589204267715207318),(1626,55919534564749182701256838),(1627,8634076146023963771018),(1628,968374537145409671),(1629,8670987648018593210506),(1634,16175194339),(1635,8486321992267675230262),(1636,1135028616763613340),(1638,623997044361407791257462661287),(1639,8228076619823022727334),(1640,1085496717980590253),(1645,1139543212648267957),(1647,1053963273782313164),(1649,74962293209714411527602344),(1651,1085489570752692436),(1655,13355929156955920621615),(1656,1094503917571219657),(1657,8043744303020015943879),(1658,56221839824645732097507474),(1659,596759038692839543301761269936),(1661,9150548930945954291766),(1662,1121523865061171383),(1665,131955691233424),(1666,8855437075458637340816),(1670,8597218688323234226386),(1673,132505177284623),(1675,76171514199768713148104873),(1676,9187478466036227449016),(1678,8634098642579275219111),(1679,819740898048262171),(1680,175930249584688),(1682,73146875099735434166681735),(1683,13208386729564038815782),(1690,74962293209700666021634215),(1691,101167351849095),(1692,1949905),(1693,75264635363083714307678358),(1694,74962256325246109491724454),(1696,1080985970655518864),(1697,76171514204269011489185942),(1702,120960977551514),(1703,968375087236792473),(1706,139104932995265),(1708,623996742166819330510323900585),(1709,16175128791),(1710,37783396492986990186438681),(1712,842273747646120104),(1713,1135041812513841332),(1716,12618090910408166268953),(1720,1099011914909573335),(1722,224852074258438),(1724,6899906535768945041547),(1726,1094477526137757831),(1727,6899911046515666509959),(1729,136903225057464),(1730,1121515614361501830),(1736,8523238036351483216022),(1738,76171514204269011489185972),(1739,9187568552321285021865),(1740,9298280542513306992820),(1742,62476251402708055010567876863376916520),(1743,11437499272096421175318),(1745,1094495120404078731),(1747,126456051392551),(1748,119857236893723),(1751,1139547611231748280),(1752,117659959230487),(1753,8633913996085943459883),(1757,3948013091778749390865),(1758,128655813328920),(1760,9150620988537844391975),(1765,1396163716999208998),(1767,1441222257086570543),(1768,1441222253865263129),(1770,11437247068317056942099),(1771,1121502422369714342),(1772,1121523315305357481),(1775,222654258888719),(1776,109412398870107956040917039),(1777,837769598330101899),(1778,136901614207129),(1782,747805852612901954708832616486),(1784,824257699600760999),(1785,16980074664),(1787,1914089222441812010),(1789,213858971246598),(1790,1121530463808970936),(1791,136905573728409),(1793,1085466478122492072),(1796,8892402629446632841386),(1797,8966135553199758000274),(1798,1396207697397170198),(1799,1121529914053157073),(1800,792729753094307879),(1801,213858702778378),(1804,1085498367919423664),(1808,13872496542763753201720),(1810,891425031574052344718489354278),(1811,2176950012070290743302),(1812,963876428901113871),(1813,2176963526717933445159),(1816,11142099159290017587238),(1817,950361788171845811),(1818,1139525066746101866),(1819,1918673077040220094479),(1820,1089998668676251814),(1821,73451025250240728497700998),(1825,626472924366146514227314466984),(1827,1010267275345448851108805279782),(1828,12282405030),(1829,2398310943704054120463),(1830,1085495617529675945),(1835,9150404801458388541468),(1836,76169411027718040785748122),(1837,19646963250823611354791942),(1840,1071953479478657070),(1845,14314966166514163875880),(1846,9187573052623585460403),(1847,1121515067961442473),(1848,626472924366146531820909822121),(1849,136905372786861),(1851,12214525975),(1853,16443080872),(1854,106114953125934),(1855,1824007880018452495),(1856,136343804387383),(1857,9298262516566905512115),(1859,100059920670745),(1860,76473745663672971553325268),(1863,9150404794861318774800),(1864,96723215973965199523192879),(1873,100616455241785),(1874,1121528813870317752),(1876,75264118642582117221253288),(1877,119857237680263),(1878,120409073868934),(1880,134702188298408),(1881,1139547609419653304),(1887,1121529912375025817),(1888,131957099831405),(1889,136351656190009),(1891,8707921672963121168558),(1892,9003105606937009897652),(1893,74962367014719950362878150),(1895,128105185681579),(1896,108203104088588605979025455),(1902,133605830860978),(1903,16309305525),(1905,8855491099955487432747),(1906,131951059410991),(1912,1288131758479573079),(1918,138554573144173),(1919,1089973376754573478),(1923,69521425950599285541626006),(1925,9298276039463033053394),(1930,9298212957725321977899),(1937,14631256091),(1940,76171219038350535688724649),(1943,981886983817609243),(1944,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd32025cc610865 0x1d84071408182a6 0x2ab42668159152a 0x16fa075c27b058e) (w 0xdf20a4c5310b2a 0x64c31540218042 0x1ce421a41878c46 0x15ac32580a28327)) (q (w 0x862112c5e50147 0x1f8a01dc21b0076 0x2b414642199c52 0xafe32982be851b) (w 0x23c425a852f195d 0xc261568e248607 0x3a92186c2df0795 0x170218fcdfd17c2))) (q (q (w 0x331476e437187c2 0x285c01043a184fa 0x59c68e893d043a 0x340e089608043) (w 0x10fc0a2831d0086 0x10cc474829f0cd2 0x1b7c3b28a348747 0xeae5e687f6874f)) (q (w 0xa620f6c1af03d9 0x179c24243b58482 0x8d411d852687e3 0x191a11dc35906ae) (w 0x13bc6084431805a 0x11de7378166889b 0x13344d4845f0d95 0x12163688cce88f7)))) (q (q (q (w 0x154a247c0170865 0xb6c40141938326 0xef42ba44b59026 0x5842c38946898b) (w 0x816118820489a3 0x5063c481070281 0xc6a271c9f9013d 0x37ec73544e7827e)) (q (w 0x25d4273843f073e 0xd4400b84270cd6 0x13ee27981e089cf 0x1902262c1eb0989) (w 0x69c454451180e2 0x86e0ed859b0436 0x10aa289c0710731 0x38a28bc2c704c2))) (q (q (w 0x341228cc45f1bfe 0x1fa242c48500f2 0x2e44618848502b6 0x6c429e83310066) (w 0x9e41418d97170e 0x184467e801d0582 0x2f8428c403384f2 0xaf413c833100ff)) (q (w 0xa0c140801d0066 0x1a405d8380803b 0x326a00ec01d002e 0xce13c86c11c06) (w 0x3aa2242c4e909c1 0x23c01644e19b2e 0x20cc4c088288a4f 0x1d4c54c85e51056))))) (q (q (q (q (w 0x20a2297c4cb091e 0x20cc417882d0bc2 0x149c29745419056 0x230c06f828304c2) (w 0x10743134527857a 0x206a297cd630816 0xc8410b45438ac6 0x2f343ce454b922a)) (q (w 0x1c2403882190cb2 0x109c08683810d2a 0x291c3e142198fc2 0x86411c886d108a) (w 0x8660ad844b0fc2 0x8645c88d0301cd 0x124210cc15b065e 0x14d429e821913b2))) (q (q (w 0x59c6ca852f0646 0x23c05d832d0662 0x34dc2a580d701be 0x149c1408279057a) (w 0x23e14182c11186 0x5c2b5845d103d 0x8e600b82e68433 0x86600b82190b51)) (q (w 0x154e2ce8cb70a81 0x4042a98c8f0fc1 0x5c2478753087e 0x20c441b82390432) (w 0x23c29380bb04c2 0xa0446180df0a5e 0xaf41418d990a36 0x866293864704f2)))) (q (q (q (w 0x150a089c1131c71 0x32dc110843f08ba 0x102c1908323042e 0x8e6316801706d6) (w 0x1ae41b68d8301cd 0x44c2cf82391396 0xa0414182190c8e 0x34dc16080bb04f2)) (q (w 0xaf4293802501be 0x20c2073c8c3011e 0x205c22e81138462 0x22a43f08219802e) (w 0x34dc04780e70582 0x205a073c2bd1186 0xb9c2d641138226 0x15040808b508473))) (q (q (w 0x123c3a98017087e 0xa041418261063e 0xaf406f80bb04f2 0x39c46e88c3011e) (w 0x96c0ae42e78a4e 0x186c0b3833b0b82 0x23c42c28b5d0672 0x191c23689cb09ba)) (q (w 0x23c07382e7125e 0x9e446180d70a4e 0x5846f9408f857a 0x1e94242879e81cf) (w 0x96c1eb80710f42 0x170212dcd55002e 0x270c01b858507b6 0xde0dc839701f6)))))) (q (q (q (q (q (w 0xdc128825b0fc1 0x14e423a86250bca 0xa0c13080e702ce 0xc16080bb04f2) (w 0xca01bc2bd011e 0x165463d403383b2 0xb0414184f5006e 0xea44fc8ea4806f)) (q (w 0x26142bc8a3d09e6 0x23c141803703be 0xc03f4037857a 0xa0c01b8281011e) (w 0x20aa073c279057a 0x2ec00b8cdf0032 0x35e4279848909c2 0x358c741860b06d6))) (q (q (w 0x59c0e980e70c4e 0xdc18f8d990a72 0xaf4019828304f2 0x1e7a00cc2c1011e) (w 0xce00b881d0c2e 0x9e42a580170bd1 0x23c0ec82170442 0x763f0801d0582)) (q (w 0xde4188c5f106d 0x4247608b2f1055 0x39e07087cd106e 0x1b7c4188dcf102d) (w 0x2ec01b80e710e6 0x1fc3138d630226 0x1944d440378006 0x1464313406581c6)))) (q (q (q (w 0x39e0018c6d01c7 0xda07dc3a91479 0xb44f54037802e 0xc03f80370227) (w 0xc03f86270c16 0x6400e80e704f2 0xa0c14082bd011e 0x5640ad8064806f)) (q (w 0x189c305836b006e 0x39c001827900fe 0xa0415e808f0032 0x11a475940378506) (w 0x3ec2cf843080cb 0x18ac5c3853d06da 0x19407186391b0a 0x7ec19080371be6))) (q (q (w 0xaf41408283003a 0x6600c808f0006 0x7617f85391b31 0x333201bc08d02b9) (w 0xbfc00e82cb1b22 0x6413c828302ce 0x1fe2f58962803b 0x37c2047c1db093d)) (q (w 0xbdc66740e38656 0x1f62073c24d02fe 0x3ee130827b0e02 0x74e40a81e50fb9) (w 0xe620efc0bb0a2d 0x5a405d8251990a 0x9e60c28b5684b7 0x1d22173ce0f03e9))))) (q (q (q (q (w 0xe1c2d3431f8352 0x5fc6b043838706 0xe5e16582c7065a 0x59c1a18ca901d9) (w 0x34ec0bf85e50542 0x16c17d82cb058e 0x85c03481408753 0x50605d82610582)) (q (w 0x5046eb82250b1d 0x1f340f78ca9105e 0x91c1a18341106e 0x20141d4805b05f6) (w 0x39ec2c741419062 0x50402d82fb02fe 0x66415080f6844b 0x375c17d824d122a))) (q (q (w 0x162408640f780b6 0x20a422585db07ce 0x20422989190bf2 0x392477f8ca909e2) (w 0x50411280f7188e 0xea405d805b05f6 0x1a34474828e81ef 0x54c3e68c8503ca)) (q (w 0x3dc3f08141900a 0x9840a0419984c2 0x96c6eb41418fc2 0xbec7728199058e) (w 0x56c07b87e100b6 0xb1c0bf814081ef 0x50617b815b0596 0x1f840cccee504a1)))) (q (q (q (w 0x2ec0ad816902fe 0x1bcc1cd42258282 0xd1440287cd1912 0x2ec1128dd704c2) (w 0x58c04041418282 0x3dc29f814102c2 0x20607b80f50df2 0x20ba07bc1070a21)) (q (w 0x1a344748c89129e 0x20140a987cd03ca 0x23743f0815b190a 0x192441a41418102) (w 0x10fa12dc05b044b 0x310c0a041df83be 0x162c41940818102 0x3bc4324892b0d1a))) (q (q (w 0x56424e88350f66 0xa9c41b87cd1532 0xbcc19f8153053a 0x20ac08c84cd1052) (w 0x50604088050996 0x16f2147c4db0101 0x204322828f03f2 0xd345e78e34851f)) (q (w 0x136c0a98ef1190a 0xbdc0ac815b0fc2 0x504147816701ce 0x133441488050b42) (w 0x135466d40e78102 0x3ac112858a8283 0x2c424e883301f6 0x23a44948141106e))))))) (q (q (q (q (q (q (w 0x7946dd868d105e 0x321417981530f9a 0x9643f0879902ce 0x884129825504ba) (w 0x2014415811901ce 0xb404084cb099a 0x38c16240818102 0xbec19683970032)) (q (w 0x16e29f805a81c7 0x38e016808101c6 0xb2a02dc02d00b5 0xbec6eb80e78032) (w 0x33342848d4281d7 0x10c400c833105f6 0x66040805b01d6 0x3ee16380bb0331))) (q (q (w 0xbec07187e10032 0x16c075816902b6 0xa0c07d40198102 0x56c07581690032) (w 0x38c3f0805b05f6 0xa146c240198102 0x35fc2cb8cc50b2a 0x24446aa801d058e)) (q (w 0x20400c832d01d6 0xbec4888abd05f6 0xa4040832d01d6 0x7600c8081065a) (w 0x204198883704b6 0x16e19880808053 0x1eca071cc190101 0x54c0ac87cd1aba)))) (q (q (q (w 0x20cc322891b1052 0x132c415801d106a 0xa6014805b106e 0x191412c894514f1) (w 0x16c19680e280b7 0x20401482830032 0x1774535867280b7 0xa0c02d8647198a)) (q (w 0x20400c801d0052 0x170430e8c408033 0x29bc0fc833903e6 0x7614185dd02c2) (w 0x6d462086390b81 0xa62ee81af05fe 0x28b46ac8d8519cd 0x10940d685c10c72))) (q (q (w 0xa46be8b57058e 0xe8446e801d02ce 0x17746218a71050a 0xa0c6628a6b13da) (w 0x944f8401d8c8e 0x7bc2074029804e 0x206228887e80b7 0x3846d18bff1055)) (q (w 0xc7a071c0bb052a 0x283a075c9f303de 0x103c053805b03c6 0x3ac166405b800e) (w 0x113a075c283058e 0x3ac3cd895f0a1e 0xa0c002805b059a 0x1ecc07e882880b7))))) (q (q (q (q (w 0x407080bd0192 0x8146f680430d56 0x79c36f88730d5e 0x8c40b388d506aa) (w 0x151c41888170546 0x13c479880030016 0x257c28787e111fa 0x741898019002e)) (q (w 0x6a416781690c8e 0x40414182cd058e 0x15942cf400181d6 0x111c705848b0017) (w 0xce40fc86f10c3e 0x283c075805b064a 0xa940b3818f0052 0xb3416381a90bba))) (q (q (w 0x1f32014c6470506 0x20ac40b883711da 0x59c08f81270672 0x7400c80290012) (w 0x6a4075864700b6 0x179450783e7059a 0xb1c00085dd054a 0x23b441b40298506)) (q (w 0x3ab43e683391056 0x62440b81670236 0xf9c2f282a50052 0x6a40008a0f0bba) (w 0x6416682c701d6 0xb3c6be40018506 0x1b7c41583571d5a 0x3843468873010a)))) (q (q (q (w 0x5c40b87cd106e 0xa0c19b8e590202 0x2ec00c81650672 0x30a435181948053) (w 0x2160b182a71c92 0x3ee00b895f0215 0x177431c84a10015 0x47c02a834f01f6)) (q (w 0x7401480bb0032 0x4041418647010a 0x16c0048001064a 0x7642cf400b8c8e) (w 0x2c4f980091492 0x2e323801d00b6 0x6ec07186a502f9 0x38403a810113e6))) (q (q (w 0x1b7c43986af0616 0x2d5c16782fd06aa 0x24118819b030a 0x1f84418881702ce) (w 0x21400584f70b3a 0xa0c00c80170556 0x401480bb00b6 0x134a005c01d0c8e)) (q (w 0x1144382887f083e 0xbfc1aa88350dbe 0x59c3d988290462 0x6400b8831102e) (w 0x1566be87e1059e 0x179417f80811069 0x205c0b387b31052 0xb3c15180551852)))))) (q (q (q (q (q (w 0x2c6be80d701be 0x7414180190052 0x206a000c0010c8e 0x207440c88230bc2) (w 0x1214411400b903e 0x7600b881f103a 0xb12014ce4d195d 0xdc43d0405581ce)) (q (w 0x206118822f10ba 0x2160c182ff00a9 0x27a071c4cf1145 0x7c00b409f9aaa) (w 0x39e26781d6803f 0x3ca207dc36b1545 0x1411540fd8b2a 0x46e3298dce8217))) (q (q (w 0x303a08fc5931c11 0xf2402c41418b3a 0x3be18980ee80b3 0x23a092c0070249) (w 0xe94500417d83f2 0x6561b483d28307 0xc0a0d4c3690b05 0x355427141b58b2a)) (q (w 0x78e325864283af 0xd62040c2210101 0x5a115c351002e 0x5c2f942559836) (w 0x96e32483f084b3 0x1f8212ec2f51c85 0x132c26b425384a6 0xa3e23082a8850b)))) (q (q (q (w 0x13c214ac4670551 0x49c18842a58a6a 0x7940838a1a85e7 0x1f6c083881285ef) (w 0x1e8a17dcc8b0c9e 0x1e9a17ec7a70c9e 0x2052181c7a90c92 0x1f5a185c8130c92)) (q (w 0x204a188c7db0c9e 0x1f821a0c80f0c9e 0x17ec261434d82fe 0x59c298814086ab) (w 0x378c620414199a2 0x7440be8ca7089a 0x13bc0a0816714b2 0xdc62c88a9e8283))) (q (q (w 0x12dc2de8ecf0b71 0x1fda1cbcc830af6 0x204a1d0c7b70182 0x12ea1d4c7af05d6) (w 0x11321e9cda91436 0x2140b341d183a2 0x100c14385e2810b 0xf6e0d38a7687af)) (q (w 0xadc13bc29304ed 0x289454743f18572 0x103e25a87ee8817 0x289a20fc1f9151d) (w 0x6c42dc442585b6 0x305a0d8c6450b7a 0x58432284f11a3a 0x1a64396424d849a))))) (q (q (q (q (w 0x157c5e185668863 0x113e4e5862a889b 0x114e2fe8a7f0871 0x32443f94475889a) (w 0x122e0f48ae0890b 0x127e18d8319008e 0x3cba250c4e91059 0x161c4cd44b59b52)) (q (w 0x130e29988f08977 0x21ec33a850706b1 0x20ba1acc4270cd6 0x15e418e87e1038a) (w 0x2014016881706b2 0x5c32284270cd6 0x77a1acc4cb096a 0x313c1ab87f3059e))) (q (q (w 0x17c421581bb1066 0x4b4213887b100a 0x4b626584b5002e 0x205a26bc46f1d49) (w 0xd2c70c412d825a 0xb41ac898f154a 0x4b626a8645025a 0x17c21a5c451074d)) (q (w 0x27b40d84359838a 0x13762df802c874f 0x18e40b383a70059 0x4b419f85ff0686) (w 0x71450e87b289c3 0x93441781590fc2 0x1f3401688050af2 0x18fc6518ec902ce)))) (q (q (q (w 0x20a426a833f09c2 0x9360968019099a 0x355429d82df1069 0x201441987f30f66) (w 0x133441487cd005a 0x936126812d0032 0x138634688e91325 0x4b609681590499)) (q (w 0x4b414f8153002d 0x132c791424d8cd2 0x20a4193824d01c2 0x2a942a6424d899a) (w 0x53412643278af2 0x22743f9412d825a 0xb2126c0bb01a2 0x136c26e44e38a72))) (q (q (w 0x138c31581af0c8a 0x1364096833502ce 0x936126843e835f 0x206c42788910f6d) (w 0x150226ec0171072 0x9343f98261149a 0x20ac3e6810913ce 0x19a400b84f51052)) (q (w 0x123c3a98017053e 0xcec0b384cd0996 0xb409683350662 0x59c26d81b0849b) (w 0xb4126857919b6 0x28fc76141b189aa 0x8841ab80290bfe 0x5c213845d10f6)))))))) (q (q (q (q (q (q (q (w 0x6c419a81670c8a 0x205c0968331035e 0x3a42126c12d0662 0xf8c01087e104f2) (w 0x8841ab8149059e 0x13c4213845d10f6 0x1914193824d102e 0x59c0d881af099a)) (q (w 0x4b41988017066a 0xdac2c283a68043 0x4b419a81670042 0x860968339005a) (w 0xbac3e380190f95 0x2da2096c7ab05be 0x38c432d41498b86 0x6be16882d717fa))) (q (q (w 0x13fa065c0cb1ba9 0x24620d8c1a5033a 0x116c221402b8056 0xe5a126c4cd07ee) (w 0x13a440542799646 0x331c3fd4397901a 0xf8e0e288aa874f 0x327a22dc7310a55)) (q (w 0x1ab40e544d58b32 0x13d645e8bee89c7 0xdb2015c41f0055 0x87227bcc0b19e2) (w 0xd7a283c5971a6a 0x5343dc4509845e 0x213c6b487c08a1f 0x109a288c84310d6)))) (q (q (q (w 0x1c340db45178a12 0x14660028d24836f 0x382c05580a701d5 0x298a053c283141e) (w 0x55c3c740eb9e16 0x22ec45587208a4f 0xf34276452b838a 0x196c0af86971bbe)) (q (w 0x37842958227045a 0x2e3c5104227838a 0x26a2116c4cb091a 0x90440f448d87a2) (w 0x2cf431544ed8f42 0x3fc532452b8a72 0xdb41aa844081ff 0x382a1aac4cd08b2))) (q (q (w 0x1b46fd444184f6 0x389a036c12101c2 0x166c2aa452f9802 0xb7c522453b83b6) (w 0x144a241c0c10906 0xecc07b45138182 0x3de0f2869111e6 0x191a1d9c0211951)) (q (w 0xa5c2bf454b8042 0x15fa2a6cbb10146 0x205a2a9c351002e 0x166471d455d8032) (w 0x158e08787ca8abf 0x174218ac39d0629 0x195c34e826907da 0x15dc585873d0e7e))))) (q (q (q (q (w 0x440f581a30b4a 0x82c2c68387008a 0x225c21389091a4e 0xedc2198753086a) (w 0x28a134c4e90326 0xfdc07f43ed8bce 0x159626684e519ce 0x130e01584c3126d)) (q (w 0x89a26ac4d51065 0x1ce4136826304d6 0x109c21a85491212 0x98e61d8832844f) (w 0x1fca228c4511069 0x56c3d045678032 0xec4241457780e2 0x50a1d8c10705be))) (q (q (w 0x6f432d8dfb0de6 0x38ac0b8816b0406 0x643f083131b66 0x7c42e4143802e) (w 0x1a3c33283b0837b 0x54c3ea84c10182 0x36f400b80190ff6 0x5c40681bd12e6)) (q (w 0x7c43041bd83f6 0x6f40ea88630c92 0xb4c0a141bd90ba 0x30407b83990c5e) (w 0x1f543d080ef0aee 0x5640a9815b0f76 0x203400c87fb03f6 0x168432588630662)))) (q (q (q (w 0x20da077c017037a 0x192c3d140f7844a 0x9944b141438f52 0x5ac0b881bd84de) (w 0x3d2101c2b7056a 0x193c3ff422583aa 0xec600b80190ffa 0x1044177808b0d51)) (q (w 0x27409a813700be 0x57c4b180af0206 0x1a3c0df862f05a6 0x1a1c1cc817102d6) (w 0x48434886770d1a 0x272a045c0710182 0x20cc176844b0166 0x199404582ad0406))) (q (q (w 0x4841cc868f0d02 0x316c78a80c100e2 0x192c3d787c90f2a 0xd040ac815302b6) (w 0x641128db31dc6 0x3bc0e381c5002e 0x5cc538880a8117 0x4843478665056e)) (q (w 0xc2c03882df0042 0x7c3d7879512e6 0x7ec00b815902b6 0x27604580ef038a) (w 0x3f46e0864910b5 0x5cc198801f04aa 0x2740458019056e 0x4843478665002e)))))) (q (q (q (q (q (w 0x98462040af80e2 0x3f42788dc10572 0x199400c832b02ce 0xcb403881210d1e) (w 0x2ce00b808b013a 0x370442c84e91c49 0x952081c0170032 0x2cc419810301fa)) (q (w 0x48434787270b42 0x22c04e82df00e2 0xb4c3318731002e 0x2bc16e80ef037e) (w 0x2cc31686548167 0x22c16f85a106a2 0x6fc169867d002e 0x7c05782dd01de))) (q (q (w 0x5643d940af8116 0x2be00b80af0167 0x7540ad801f0605 0x22c00b809d015e) (w 0x19241988800813b 0x5c00c801f0ffe 0x2be00b80190fde 0x274059c0c10165)) (q (w 0x3bc0e2808b015e 0x6c1be408b802e 0xa9463b401b8372 0x23ac1bd409d9b5e) (w 0xd0417d82fd0632 0x22c0ad835d013a 0xa74145834504c2 0x641988bbf015a)))) (q (q (q (w 0x3d41a18167002e 0x922057c29d002e 0x5c00c80711b62 0x3f6084851481df) (w 0x2be07b801f015d 0x2012081c4a70bed 0x2a4081808b07a6 0xcc45df80ad068a)) (q (w 0x2a600b80af0032 0x2a605480e5002d 0x3da057c07105ed 0x178c4194135803e) (w 0x1a2c5388da682d7 0x56c3d98c850182 0x22c00c87f302b2 0x4d609a8021002e))) (q (q (w 0x5a0b8c4e101c1 0x4d407a41b98df2 0x249424d8dae83ab 0x88400d8e388407) (w 0x6e105820702d2 0xc7418c826d1a3d 0x89641980170032 0x6c35888e9100a)) (q (w 0x3764101845f08da 0xcc4054808b060e 0x59c00b81d5068a 0x5c0ea833f0686) (w 0x14c119833c8037 0x64101c20b040e 0x81e09a808b002e 0x202c2a785a31da1))))) (q (q (q (q (w 0x203c40687ef072e 0x23a439a8727044a 0x56c10386b10d66 0x6c27889251066) (w 0x4d4054808b0032 0x5c0ea83450662 0x4d40fd859e8037 0x2a429a81668153)) (q (w 0x75419f83430036 0x2bc17e401b802e 0x4d4045801702b6 0xd1400d83410622) (w 0x4d400b81d50662 0x191c00dc01701ca 0x17e40d540a98042 0x8cc41840af924a))) (q (q (w 0x6c045891b01de 0x5c0ac815b0286 0x2a0400dc1350152 0x137c31d8c6a8117) (w 0x662054c0170032 0x646d8882d02e6 0x56c00f808b002e 0x60c4d740ef802e)) (q (w 0x3fc20383e509e6 0x26a422f8d8305da 0xd7403280a901de 0x22c07a801b0686) (w 0x22e00b815b003e 0xc6a077c567002d 0x22c077413584ce 0x3da045c01f005a)))) (q (q (q (w 0x3da077c08b0042 0x193c3de41438116 0x6661f381b68307 0x23720d5cae31065) (w 0x2a020eac01b01de 0x4ea077c01b01de 0x4ee04581b903aa 0x219a0c1c1830f81)) (q (w 0x484119868f0d92 0xbf403885130182 0xec42b0817302b6 0x756077808b002e) (w 0x1484193833109f5 0x81c0ea8182840f 0x22c09d814301de 0x56400d81fb002e))) (q (q (w 0x1164738401b802e 0x12d427084c08117 0x1fdc3e888090f6e 0x1f82077c0170032) (w 0x3ba09dc01b0766 0xcc41a28da90dae 0x32240b840ef802e 0xcc41a280191b62)) (q (w 0x50e419801702b2 0x124c3ad810117b9 0x22c1f383bf0b9e 0x4ec0a1822d1352) (w 0x2a42ce83071aaa 0x6e401081590a96 0x179400b801b0fc2 0x22e2fc883304da))))))) (q (q (q (q (q (q (w 0x26a407f8d83080d 0x22c077882908be 0x16742f285f91066 0x1f8401081590152) (w 0xc1c2a580650036 0x5c2032c0170372 0xd1441980591b52 0x18fc6aa813b15f2)) (q (w 0x281c22f8db10152 0x6e40ac801900ca 0x2efa02cc0170042 0x16404e80af015a) (w 0xd0c00c81b9060e 0x4ec00b8331067e 0x164621853e80b3 0x6e00d87e10042))) (q (q (w 0x1fca02cc1070fb5 0x201400b80190036 0x20ca00bc0170662 0x5c07b401b9882) (w 0x22e2ee883280cb 0x5c07a801f00c9 0x20ca00fc427002f 0x5c1c040659782)) (q (w 0x207c1f68820813b 0x117441040a9904e 0x7d403140af802e 0x2d433f806080c7) (w 0xfa40f5803f0106 0x4e409b863517f6 0x1b7c24e8b0108ba 0x24a428187730d0a)))) (q (q (q (w 0x19a45618c210866 0x42421f80c9053e 0xee40a3403f802e 0xfc34289290272) (w 0x127408485030866 0x20ac2668829002e 0x20dc3e684cb102e 0x16d458c403f8042)) (q (w 0x7744bf88a1153e 0x1c7c004836906d6 0x19140a082a104fe 0x157c285818109de) (w 0x3b2c1b84061899a 0x59a041c4ef0c8a 0x13bc76f89a50a62 0xcdc196803e816b))) (q (q (w 0x3d600b823881df 0x3de58b86011431 0x68413682d1093d 0x4ee4938832826f) (w 0x20ca0a0c4ef08a5 0x9ec419414387fe 0x60613e883282e3 0x20ca0c1c27f1065)) (q (w 0x177c41941b98bb6 0x776277883283ab 0x20ca0fac5c30c11 0x17644194207917a) (w 0x8b62e98832844b 0x103211cc01706b5 0x17e441942498b86 0x9ee2ff883284ab))))) (q (q (q (q (w 0x184a13ec0170c31 0x5c30a427f802e 0xa961fb88328517 0x20ca169c3fb1065) (w 0x100c41942dd880a 0xbbe2eb883285db 0x18c217bc0170b4d 0xa0c41942fb802e)) (q (w 0xbf62fd88328507 0xd5a143c2871065 0x170c2794303802e 0xc462e189d68617) (w 0xe7a193ca971065 0x2a94419433d802e 0x3ee07d8832867f 0x20ca1a0cad11065))) (q (q (w 0x170c4bc4345962e 0xd6e2e18b1086af 0x20ca1aecad51065 0x5c28143719102) (w 0xe7e00b83ca8703 0x43205bc0b71065 0x5c219410d802e 0xa7e00b829e8763)) (q (w 0x20ca1d9c0170869 0x29ac41943b99406 0xf4e00b843e8797 0x20ca1f4cbbb1065) (w 0x170c1c843f79636 0xfee2e18b448723 0x2c321ffc71f1065 0x2ccc41944038b86)))) (q (q (q (w 0x10366038832880b 0x20ca213c0171801 0x30f44194433987e 0x10e621c8832886b) (w 0x2e4221fc8d11065 0x305441944838b86 0x12762e189b48937 0x31b2238c5c308e1)) (q (w 0x32c441944b58b86 0x11f600b847c8983 0x20ca23fc01708fd 0x30a441944df924a) (w 0x13be542883289c3 0x20ca154c2a91065 0x30cc41944f39ae2 0x10ae00b842a89f7))) (q (q (w 0x20ca281c0171ba1 0x5c2a4450b935a 0x117600b845c8a27 0x20ca28aca7f1065) (w 0x170c66645219c16 0x14d65f888328a63 0x16aa29fc0170b19 0x5c2f84549802e)) (q (w 0x158600b86328abf 0xbe2294c0170a51 0x170c12c42f98b86 0x6560ca883284b3) (w 0x1152098c5c30261 0x170c2b644558b86 0x15b637888328acf 0x20ca2bbc79b1065)))))) (q (q (q (q (q (w 0x5c1e640238046 0x38e0718832879b 0x20ca2bdc5c3166d 0x39b4419404f809e) (w 0xe62e180388aff 0xd7a2c1c5c31685 0x27cc419435f802e 0x16262e18b508b0b)) (q (w 0xd4a142c5c30509 0x170c2034353802e 0x162e7448832880f 0x20ca2c6cc771065) (w 0x8fc41940898112 0xe8e00b83a2847f 0x1ada11dc0170475 0x5c0c9458f802e))) (q (q (w 0x600088328327 0x77a005c5c30015 0x170c2a041df802e 0x762e1801c8a83) (w 0xe0a173c2e71065 0x170c59c4383802e 0xa5614a88328b3b 0x12a02dc05b1065)) (q (w 0x2ee4419404b802e 0x107e20f88328b3f 0x3620e8c1d11065 0x114c41940d9802e) (w 0x102e205883288a7 0xf3a282c0170a09 0x5c58743cf802e 0xc3600b830c8b47)))) (q (q (q (w 0x20ca1ebc3d71065 0x5c28b447588ea 0x110622088328a2f 0x20ca1acc01706b1) (w 0xd5441944f789ee 0x14462e1851086ab 0x20ca28cc5c30a31 0xac419428f851e)) (q (w 0x13d627a88328057 0x20ca2d3c9ff1065 0x5c284424d849a 0x14be00b852e8a13) (w 0x20ca146c5c30519 0x29c41940eb81d6 0x153600b854c814f 0x20ca134c01704d1))) (q (q (w 0x130c41945658aca 0x12c600b84b08987 0x20ca00bc017044d 0x3afc419406380c6) (w 0x1860308832844f 0x20ca041c0831065 0x3dc41940b5816a 0x5060a0883281ef)) (q (w 0x8aa2d4ce8f0f2d 0xabc32d831703d2 0x19ac43d82d705a2 0x16ae1208352862f) (w 0x1dca2d6cd410491 0xb642a945b18702 0x16de16d85528b67 0x16e61d984e91bed))))) (q (q (q (q (w 0x202a2dec5c505f5 0x349a2dfc80d08fa 0x58c12e45c38a3a 0x202c76887ee82c7) (w 0x9b400e425d901a 0x3b443f845c58fe2 0x4322e4c81d103e 0x174e5e685cb8e12)) (q (w 0x752113c46f044d 0xe9407141d584c2 0x175e29d8b5a8bab 0xeca2ecc5170f25) (w 0xb6c40b45db912e 0x205c74083028bbb 0x177e1a1801f10f6 0x2eac29b87df0b81))) (q (q (w 0x107c12a84af03e6 0x1582257c5870bbe 0xab42e645df820e 0x20341cb8d270aa6) (w 0x1d54393880b1006 0x40424a45e1821a 0x178413685610b9e 0x1d542f28361077e)) (q (w 0x2eac28d8343021a 0x7bc18589850a6e 0x12bc19c85871ce6 0x308a1b0c4a71946) (w 0x15842e7810107ce 0x165c3f0825d04da 0x146c29b83610c8a 0x1d5439385e50556)))) (q (q (q (w 0x7bc1858985021a 0x129c19c8ca31ce6 0x144c040425d895e 0xaac13685c50456) (w 0x200c28b87948103 0xf842cb87e10102 0x21ec12e85c10b76 0x180c1858985003e)) (q (w 0x39cc0f981ef0bca 0x161c25383391946 0x154a040c4af0686 0x395a12ec803081e) (w 0xaac2b08553020e 0xd8625780810692 0x1f2a1f0c2db0605 0xd241a183610bbe))) (q (q (w 0xd0c155825d095e 0x2072040c0810672 0x15221b0c17707c6 0x5dc40b449580e2) (w 0x104a257c221106a 0x198c3af87310612 0xc2616882d70cfa 0x5842cb81cd0075)) (q (w 0x73619c825c8077 0xc2212ec6a70ac1 0x43c0dd898518fa 0xc0c4c9831905b6) (w 0xc2c0f3862d0b42 0x7c335887b04da 0x97408687550e4e 0x14de04083490c52))))))))) (q (q (q (q (q (q (q (q (w 0x14dc40d810f0ac1 0x43e31480810686 0xb6c18484e90fa9 0x1f2c0f78553130a) (w 0x1c9c3aa825d021e 0x16841858629021a 0xd0c1a481e70c5a 0x158c40d410f8102)) (q (w 0x179414582db03df 0x146c02c88f11946 0x7cc4c985bb162a 0x16541a485871ce6) (w 0x21f400f866b021e 0x1661a18081021a 0xa2c2f281b50c7d 0x200c18186e310fa))) (q (q (w 0x16ec28d8813081e 0xce40f980590b2a 0x161c155810f1ce6 0x25a42a940598686) (w 0x19142c983590e86 0xd0c61584d10fc2 0x976110845c821f 0x43a044c089083d)) (q (w 0xd2404081b51b52 0x28ea087c0590112 0x70c02f826b00de 0x4e418d81470a92) (w 0x20743cb83611156 0x206c3e5882503de 0x2424344866b1252 0x20400f83b108ba)))) (q (q (q (w 0x126402c80890692 0x92c3f082570442 0x23c202fc343021e 0x17e49a805f0976) (w 0x339c67183950b81 0x58402f81f313da 0x2242c3833f0042 0x16404481cd00b2)) (q (w 0x142a02cc3430556 0x10cc1318577014a 0x1be05d83d280bf 0x1e4a040c5e503a9) (w 0x19340c3408982ae 0x2a60548824821f 0x16e209cc5b11345 0x23c3f041478ad6))) (q (q (w 0x61e1e882f6811f 0x9fa0dac2cf03bd 0xb3c2a941c38896 0x75606f8518839b) (w 0x2720efc2330929 0x7dc04641ef80e2 0x7ce16782c4811b 0x9e20fbc2490045)) (q (w 0x10642fa42338b26 0x28c09c855308ba 0xbd46bf805484af 0xac41a9416582ca) (w 0x289c09b8d2084f3 0xac62558afa826f 0xa22042c1650109 0x5961508eb101de))))) (q (q (q (q (w 0x10141d680b5174d 0x5941ff836906d6 0x166432384cd0a42 0x63c1b881ad03ba) (w 0xc00284d5031a 0x13940b28520831b 0xdb41df8b8f0782 0x14cc23a82fd0c36)) (q (w 0x7742cc818d0872 0x63c0028371035a 0x84540416589aa 0x7744988190831b) (w 0x13340c7c1650b32 0x14842bf80608513 0x20a030c1dd09f6 0x60c0a083cb19ee))) (q (q (w 0x7446088167041a 0x8411f8061000e 0x644144818f09b6 0xdc40d681dd0b32) (w 0x3b1a030c16509aa 0x29c5d38c110aae 0x12242aa4083899a 0x1104226816700ae)) (q (w 0x13340108083000e 0xdc40d681dd0b32 0x2a0426a80610316 0x113c2c0834480c3) (w 0x4ec0c282bb1d62 0x1664641836d1662 0x18dc272408383ba 0x18c2eb41418042)))) (q (q (q (w 0x13ec0a0834514fa 0x1c29084090106 0xe341ba83ad07fe 0x14d409d836d0712) (w 0x7742cc8c8309ee 0x130c2aa406380c2 0x166464184f706ba 0x13ba041c1dd00c6)) (q (w 0x5062c881610a8a 0xa941d6800306f9 0x1842cc8c830a6a 0x5960ee806306d2) (w 0x12245258d5b06f9 0x1842cc8c830276 0x3dc0ee806306d2 0x13ea07bc08302ca))) (q (q (w 0x34f42a282c10bae 0x5040b084cd0886 0x13dc09d80f70b22 0xf2c1b485991906) (w 0x59404181dd00c6 0x18c00383ac80c7 0x7742cc8c830a6a 0x10ec6794007831a)) (q (w 0x26a430d84ee80c7 0x77403181b9068a 0x33d2031c18d00c2 0x1401380250c3a) (w 0xdf427780ef02d6 0x13940b383ff19e6 0x16642298a7d1352 0x96031806103ba)))))) (q (q (q (q (q (w 0x33cc1bc82ed0011 0x6ac1b38025068a 0x7742cc84b7153e 0xfdc02b818d00c2) (w 0xdac54f4057800e 0x15e0ee859900ae 0x16d405a821d174d 0x13bc0018c73004e)) (q (w 0x166427284cd06fa 0xdac21f836900c2 0x1c02b8557031a 0x34e40ee840d0772) (w 0x133427240838b32 0x18c012834519e6 0x1841b683c9078e 0x960418057031a))) (q (q (w 0x2d6c29080a714b5 0xffc0d3820d1d62 0xe341ba843f195e 0x7742cc83671662) (w 0x7c42ab818d00c2 0x94041800700ae 0x961ec89a8800f 0x15e3d98a0d1051)) (q (w 0x1861fa81a90921 0x59a031c1550f31 0x76c10d8991180a 0x10413b40838b36) (w 0x1bac5d982b91b96 0xfa053c6950d9e 0x53c3f0403f829a 0x1364295802c816b)))) (q (q (q (w 0x8e2077c4db0c8a 0xafa07bc23d05ae 0x4ba09dc831088a 0xd4409d414182ae) (w 0x1d410080a6829f 0x34404e801f06a6 0x48473f80e082ab 0x13f41c2827e82c3)) (q (w 0x2c841ab41658a46 0x6160da85528307 0x19a40c5c1ff03c9 0x203c14f80af0abe) (w 0x392c29f40af8fae 0x6361d988f312ce 0x191a0c7c4e910b9 0x1bc163405b80b6))) (q (q (w 0x64606a844280df 0x2061cf80810679 0x169a0d3c4cd143d 0x640b641a9899e) (w 0x6ae0fb8ca082db 0x1820e8c4cd0981 0x145c3c74061899e 0x7c6083855e83bb)) (q (w 0x12420fbc26f0571 0xf5c02f420d8286 0x13c41128b248437 0x176c6934225899a) (w 0xa7c2e381b68473 0xb7c062830d067a 0x8fe0a88c84836f 0x1f3213bcc850139))))) (q (q (q (q (w 0x322c057428983ca 0x144c05d89ce815f 0xc64023831a8543 0x10ac15783d2854b) (w 0xaee0218ae0855f 0x200a160c2690b71 0x1752162c81b0232 0x7b410f42f5895a)) (q (w 0x26f41b641ed843a 0x2ac124421d899a 0x87e233802a8157 0x1f8217bc4cd163d) (w 0xda40274217842e 0x11f2186c45906aa 0x64a008c00f0022 0x1eca024c0470092))) (q (q (w 0x9b415c431b8a1a 0xd0e2668828867f 0x189a164c1a10591 0xd0a151c2a3054e) (w 0x7e460e42a788a2 0x191401682a302ce 0xa9c077c0ef09b6 0xeaa0fcc7b30896)) (q (w 0x1c342888db1036e 0x66404041b7853e 0x1f82040c2df053e 0x179c26e40838106) (w 0xe0400c88510eca 0x20d401081b70ba6 0x13340fc84cb0686 0xb2010c3430186)))) (q (q (q (w 0x136c32283810696 0x20d43f98019102e 0x20441a402d8686 0xd0c01680c50042) (w 0x167a010c7b303f2 0x1364077402d85a6 0x2de40bd40218042 0x316068833e8103)) (q (w 0xea077ce770139 0x1b7c09b403b8496 0x4de1d888e90702 0x13b20bdc1590041) (w 0x9042d441998146 0x2eca0dbc22b0606 0xfc01041f9914e 0xfe538802182f6))) (q (q (w 0x310a0bdc0211951 0x55c3ca424b8042 0xa9e12587e08547 0x237219fc14d0f95) (w 0x8454043438042 0x8ee32b823a868b 0x1e620bdc17b0fc1 0x26640e4434982ae)) (q (w 0xd2e01086468393 0xf3a1a8c4bf106d 0x262c080839d010e 0x841f381c51846) (w 0xd560108930810f 0x1b7c08382af0605 0xd9441842af8702 0xfc1aa835d8fc2))))))) (q (q (q (q (q (q (w 0xd561aa87e086c3 0x1a468985070fc1 0xdd66fd8bfc86e3 0x128c2528423009d) (w 0xd861b08816809f 0xe6c14980930745 0x395c0d081070f12 0xa7c334855308ba)) (q (w 0x7821bcc01f0cd6 0x841b0830b1952 0xc561f3831486fb 0x20a21c2ce110fc1) (w 0x15bc2a743959a9e 0x31540c6439d8382 0x144c08a811104ce 0x21843f0897306b2))) (q (q (w 0xeae2088892873f 0xeb60e081eb0a9d 0x14bc2d7806b0289 0x91403680bf017a) (w 0x122a036c15f0cb6 0x74c0f881ff0086 0xba43e1814d0fba 0x154c22e82e305d6)) (q (w 0xdf440a829f0cd2 0xc6a05ec8350a8e 0x7143a040bf85d6 0x74e3ea87d309d2) (w 0x792122c2710745 0x165c3e681f117e6 0xc6e110829f0cd2 0x88c0e9818b03e1)))) (q (q (q (w 0x19a42d0831b0fc2 0xba4171845d053e 0x4cc05f418b8aa6 0x1cd440285530316) (w 0x2f441a8361091e 0xea412082a2817b 0x2f4407855308ba 0x7c415d81e48267)) (q (w 0x61a0c5c29f0cd2 0x54409641878ad2 0x8c411b878d0316 0xbac17187bd0482) (w 0x904293412d85d2 0x9c40e441d38fae 0x7fc0f48043001a 0x7c41cd81e50f12))) (q (q (w 0x7c335829f0cd2 0x7240a681d28393 0x151c2a9845d025a 0x4b609980bd106a) (w 0x198453a801502f1 0x13a42e183ad0462 0x563dd87bd0f72 0x41c3c482450391)) (q (w 0xb8c00f866b03a6 0x53422e855305d2 0xb8c17582e9002a 0x4b42a9845d07c2) (w 0x1b7c05e88350266 0x1cd408687270702 0x139200ac361091e 0x1794225863f030e))))) (q (q (q (q (w 0x21f44a58e2104fa 0x147418186e30dca 0x7a403640bd8042 0x19a408c83bb063a) (w 0x68400f866b053e 0x1b7c2138a270532 0x8d403641198702 0x109c0a887a70a2e)) (q (w 0x7243ed814d0f82 0x204c14c8a270342 0x19a41c086df0b42 0x684262412d853e) (w 0xa6451384bf05f6 0x1dcc09685e717f2 0x168400a83810dbe 0xb84036412d8a8e))) (q (q (w 0x4d4178406d8342 0xde43ed82ab020e 0x7ec03687c1029a 0x19ac39a83ad073e) (w 0x154c0d086690dbe 0xe04274801f091e 0x204c4308299053e 0x168400a836110b2)) (q (w 0x15bc33e406d825a 0xba413986bf05f6 0x173404d855305b6 0x1b7c3b9875517f2) (w 0xe5c1c0810d08fe 0x70a04dc5e7101a 0x842e084e50a36 0xde41b882888267)))) (q (q (q (w 0x20a209ac29f0cd2 0x53409a417988c2 0x7ac3d985750266 0x126417d8569077a) (w 0x8840d082e305d6 0x154c25f87650ee6 0x179c2d083810532 0xd84096806d0136)) (q (w 0x7241e2406d802a 0xa641da87a70a8e 0x13f204dc8671026 0x17b437a851f0706) (w 0x4e4051854d164e 0x26c430856b09d2 0xa644a588970e72 0x26e42c886709d6))) (q (q (w 0x250c3a381690585 0xbdc221836f07ce 0x57c377882901b6 0xea417485710ae6) (w 0x105c5fc82cf081e 0x1d9439387550516 0x43428e844b0dbe 0x202c40784810702)) (q (w 0xe52051c0210bce 0x127c13f82610dde 0x21542ad85a502be 0x36741ca412d83d6) (w 0x221424f841504c2 0x1fcc09685750ab6 0x68400f866b0eca 0x154c17182db059e)))))) (q (q (q (q (q (w 0xbec0f584bf077a 0x26c2f383810ee6 0x5941d5412d8532 0x15ac42a84e908fe) (w 0xef40f587b3025a 0x68417182eb05f6 0x12fc3b287730e4e 0xe0408682990aa6)) (q (w 0x1b404d80a30bce 0x5640b801506c2 0x8408084930589 0x1f2c2598559062a) (w 0x200c08082c5020e 0x123c39a810d0eaa 0xf843f9406d8042 0x1eac0ab81dc8137))) (q (q (w 0x53428b878c8147 0x134c15380a302a2 0x40c1f381431052 0x1c340838101002a) (w 0x134c41440a3853e 0x1f0c2fb820d07ce 0x20da096c14d0952 0x3c8c40288350146)) (q (w 0x1eac0e9845c8147 0x20a4269857d020e 0x40c1f380150286 0x20d414f870d0202) (w 0x28e0518f23100a 0x1c34051812d0fb9 0x20140838835053e 0x8408080151e46)))) (q (q (q (w 0x4b61e18af88147 0x4ce4c4822d03c1 0x32e4165817103d9 0x37e06f859b0312) (w 0x16ac0358e13062d 0x270209ac3d3003e 0x2624589827b13da 0x310c2c985790266)) (q (w 0x20ba099c0210046 0x55c02b413986b2 0xa7c334866d02e3 0x310c3f081390266) (w 0x55c3cf41338042 0x36441441398f72 0xd8400a8132830f 0x1ae035823a8267))) (q (q (w 0x2f20e1c11b1061 0x8c418882d036a 0x201441a813306c2 0xd2205ec0150146) (w 0x1ae0a2805700d6 0x1b7c33480cf0192 0x20a41c0829f07a6 0x2f60518835017a)) (q (w 0x2f41c086df0135 0x4d409c40bd906a 0x5141e987f90182 0x20da067c29f0cd2) (w 0x3a8c1f540bd817a 0x50c61b8449004e 0x51464281710042 0xf4c33480bb106a))))) (q (q (q (q (w 0x8462187e1053e 0x1a406f835c804f 0x30dc14f8669028a 0x841e980bb0286) (w 0x98c130842a8267 0x20d2099c13309e2 0x341c086df00d6 0x32414f8669028a)) (q (w 0xf4c01381331052 0x28c00a8361100a 0x26c409400d817a 0x8741d284f0804f) (w 0x2dc0a1805f01c6 0x1f6c41487c10966 0x1ffc15780d10182 0x2f4013809b0176))) (q (q (w 0xf4c1c086df002a 0x9e0518361001a 0x26f427882f508c9 0x1f0c0a1805f0352) (w 0x34406087dd1052 0x9c40a8801055e 0xd8400683d30176 0x8405e80a3002a)) (q (w 0x9e03d87e0801b 0x2fe46ef8c0308b9 0x20d202fc3810dbe 0x20140838553017e) (w 0xb8c049827480d7 0xf4c215855f0342 0xaac41a82990aa6 0x3400a880500d6)))) (q (q (q (w 0x20d421287f2802b 0x3400a83810dbe 0x8c10f400d902e 0x4540888c54802b) (w 0x5fc21e82ca80d7 0xac205858d05fe 0x28e12b883680f7 0x18422c814906d9)) (q (w 0xbe205bc30b1646 0xa844b340bd85fe 0x242440281e1105e 0x1aa05fc7e1003e) (w 0x20bc289896704ce 0x88c08080bf016e 0xc2c04e845d028a 0x242414f8669100a))) (q (q (w 0x20b412587e1003e 0x21c573406b801a 0x20bc4868b5d09d2 0x27c0f0846308b2) (w 0xdd2043c7e1100a 0x7fc22b855f04ce 0x1d404388370532 0xc2c12587e100d6)) (q (w 0x4343aa8805105a 0x1ae006848f0e6a 0x2ec39880f10595 0xa7c334809d1566) (w 0x3222043c10d0e4e 0x2740a280c30296 0x145c3cc829f0cd2 0x9840e682c6813f)))))))) (q (q (q (q (q (q (q (w 0x2ec61b83e70ba2 0x840868755013a 0x6141a38c88816f 0x2fe00680bd100a) (w 0xed40c2811100ed 0x2dc00880bf106e 0xf42a8882f09d2 0xc2c0fd81d50012)) (q (w 0x42c4188805105a 0x1de09b8862807b 0x278c05bc3e715cd 0x18fa05fc02114ca) (w 0x17941f38af9173a 0x202064c5cd0ba2 0xd041864081833a 0x20415c40e38286))) (q (q (w 0x2061368d9f0222 0xf52078c2fd1535 0x42e06880cd018e 0x27415c80750379) (w 0xfc2088c10d0cca 0x106020817300ea 0x11c0f485af09c5 0x33409f83cd0a92)) (q (w 0x1040904133818e 0x10634a86cf01c2 0x6429480b30fe5 0x3440bc40e182a6) (w 0x9a44bb413586ee 0x842008190826f 0x52e01088b68293 0x20b441a899d00b9)))) (q (q (q (w 0x5c601084b880bb 0x32209bc13719dd 0x38cc2c640c98042 0x84223417989be) (w 0x64601084e482ff 0x125a0cec0211191 0x8422141a18042 0x6f601089be836b)) (q (w 0xd6a0e4c02114c5 0x841fd41dd8042 0x7960108a7283c3 0x30d20f6c0211319) (w 0x844e4421d8042 0x8b60108c36843f 0x339a11ac0211a19 0x8465b423b8042))) (q (q (w 0x92e010871c848b 0x3c1a133c0211a31 0x8409842698042 0x9c601085668263) (w 0x73a108c0210421 0x8402641cf8042 0x9d60108588809b 0x101a0d9c0210365)) (q (w 0x84092427b8042 0x60108000824b 0x3aa07fc02101fd 0x842d640eb8042) (w 0x16e010805a84fb 0x1f82010c0210419 0x76c3f0420d8b36 0x6260c487e083b7))))) (q (q (q (q (w 0x1f820ecc1d90fc1 0x84c3f04215842a 0x1e603c87e08427 0x1f82127c24f0fc1) (w 0x91c3f0420f841e 0xa264af87e0848f 0x1f82145c49d0fc1 0x32ec3f042a1996a)) (q (w 0xaee64b87e08547 0x1f82161c4e10fc1 0x4143f042c59972 0x7ee0fd8582820b) (w 0x1f82163c4370fc1 0x5f43f042e197de 0xbce17987e082fb 0x1f8217ac4f50fc1))) (q (q (w 0xec3f042f78a76 0x2f605e87e08077 0x1f8203dc07b0fc1 0xf43f041d583aa) (w 0x37e06f87e0807b 0x205a006c0e10019 0xc361b282f981c2 0xc5e0bd83159062)) (q (w 0x3844018365101d 0x12c28d8c268637 0x6d41b783e70a02 0x1b3c15c80bb02fe) (w 0xc760868727003e 0xd1e039807509cd 0xc5a1acc4670639 0x2d8431543178686)))) (q (q (q (w 0x1f0a078c46b01e2 0xd6e1c086df0a06 0x11ac7528bcb0609 0xb7616e816a860b) (w 0x1baa158c3690561 0x38440f89db00da 0x1b618b801f0d2a 0x104a1aec4670291)) (q (w 0x1d7427384e9073a 0x37ec08a808105a2 0x3445d986eb1506 0x1cd400f86cf0d2a) (w 0x4343aa826d0762 0x252416c850e8103 0x20bc2748553019e 0xc5c07089db0556))) (q (q (w 0x4560c78854819f 0x1d5425380c9019e 0x20141368317021a 0x33e2d987b28193) (w 0x2ecc062800f0101 0x33c23781711052 0x1a541c086df01ee 0x17441f3801f0d9e)) (q (w 0x1dc25085cd0bca 0x9b40868755102e 0x38400688310c1e 0x3e0648805062e) (w 0x150203bc45f02e1 0x1dc086875504da 0x17341f385e5001a 0x9b441784a10ba2)))))) (q (q (q (q (q (w 0x3c402810d0eaa 0x1de18d800f862e 0x17241f185a519dd 0x2074410881f13b6) (w 0xd9442e40818556 0x1cd400780770102 0x242408687270762 0x2060708317003e)) (q (w 0x202062c26d0a25 0x3c03b826d0a26 0x1de0708360801f 0xa740bc400f801e) (w 0x3c155808189be 0x324144834a8193 0x183c12b40c9801a 0x20540708803001a))) (q (q (w 0x3c18b880d101e 0xd9440140cf8192 0x33e40780cf01c2 0x63207bc3150191) (w 0x1f5a0b8c26b055a 0x5e63ee87d504ae 0x33c00782af029a 0x324006860f05f2)) (q (w 0x95c3de418d862e 0x63e1ad85b30f76 0x324006860f031a 0x32618b800f05f2) (w 0x208440f8017104d 0x5e40a6818e802f 0x38407b8017055e 0xc5c06480cf001e)))) (q (q (q (w 0x2d2007c00d0c1e 0x3a00bc1690442 0x88c45540b5854e 0xc242a940c9837e) (w 0x18b400785a1072e 0x4343aa87270c1e 0x3400f89090192 0x203407088031016)) (q (w 0x5c1a940cf862e 0x1b3c02c831718ca 0x5e0078ae9003e 0x276c0e28173026d) (w 0x1cd4393881f103a 0x195a07bc10d0762 0x20a406980cb054a 0xae43dd81af06b2))) (q (q (w 0x1b3c4848173018a 0xb3c136801f0cd6 0x33c05a40c585b2 0xf9c09a81b48197) (w 0x276c03685d11052 0x4343aa831701c2 0x1b3c6cf80bb04da 0x32c00b80cb003e)) (q (w 0x5c2a980f6802f 0x32c316831701c2 0x19f40e08318802f 0xa5c20981b10ebe) (w 0x207c00e881d13b6 0x1d54393801f0cd6 0x144c429406d821a 0x5c03680b5018a))))) (q (q (q (q (w 0xc5c07080cb04da 0x204006860f0c5a 0x3418b82ab09e2 0x272c182810e802f) (w 0x38400b852d032e 0x3400780590556 0x209420d801c802f 0x324114834680db)) (q (w 0x3c5442d88ab079a 0x5c00f890910c6 0xbe405a8805062e 0x7140b88512802f) (w 0x289c16880b5105e 0xc5c1c086df002e 0x3a00bc2f9100a 0xa62007c017007e))) (q (q (w 0xac200bc86309da 0xa4c0c5408186d6 0x10ac2a981e9047a 0x2d608381f108ba) (w 0x3166068ca10055 0x3d2007c00f0fe5 0x32e11882bf13be 0x74406f82250589)) (q (w 0x50c134822d043a 0xf6070803c819f 0x2be205ac0b50fa9 0x6441c880ff016e) (w 0x1d5422f80bf06ce 0xf417c40b7821a 0x12f405a403d801e 0x26a412c85bf08fa)))) (q (q (q (w 0xdbc1c4816902f6 0x11541fc827b0622 0x69c0d9827102fe 0x75422f80bd01c2) (w 0x2d601e800d001e 0x44c13e82350621 0x2f622f80f302a2 0x3fc4d484bd01e5)) (q (w 0x37405e86b90492 0x7c34a80b50176 0xf4006845f001e 0x55c778403d905a) (w 0x2d600f869502a2 0xbe405a85050f31 0xf601e80b59052 0x2f60a88da90309))) (q (q (w 0x113a01ec03d1061 0xd041318235057a 0xa2422f80cf0286 0x11bc01540bf8696) (w 0x3405f80b4819f 0x2d6418803d001e 0x960ca80230049 0xbe43cc8667105d)) (q (w 0x9403d848d106e 0x5ec27885150046 0x9600780b5007a 0x1ee00780b50179) (w 0x201205ec0fb0b15 0x5a03dc2f900f6 0xbe405e807b0146 0x183c05a80e1004a))))))) (q (q (q (q (q (w 0xf4006817b09e2 0x1e4422e40179062 0x9600b80e102a2 0xbe40128365015d) (w 0x26a200bc01701c2 0x9622f814301fe 0x20c41868355002d 0x35c0c482ca802f)) (q (w 0x1ee1538016807b 0xd22051c0230ac9 0x1ec17c845d045e 0x20ac0358564815f) (w 0x20dc25881190932 0x1684070880502da 0x1dcc36f845f002e 0x1ecc17c800f0702))) (q (q (w 0x27a006c00d015e 0x19a417c8ef1047e 0x1ec05780e10486 0x3603b800d1052) (w 0x32007c0c50b19 0x18f40f640178626 0x1ae006857b015a 0xecc39c84e90255)) (q (w 0x6ec03bc82f105a 0x27e198800c80f7 0xca4145828d0489 0x32057c00d180a) (w 0xcac00640b58302 0x31619a800c817f 0x32069c3330019 0x81c00640d783b6)))) (q (q (q (w 0x37e093800c81bb 0x32070c1230019 0xcec00640f38646 0x3de194800c81eb) (w 0x9ca083c0170395 0xa0c006410f802e 0x46612f800c8227 0x32091c1d90019)) (q (w 0xa1c0064127865a 0x4d6140800c8257 0x3209bc3210019 0xc940064171866e) (w 0x60619c800c82f3 0x320c2c1ed0019 0x126c006406580ca 0x62e145800c8313))) (q (q (w 0x320c6c2a30019 0x92c006418f9ac2 0x65e60d800c832b 0x320d7c56d0019) (w 0x396400641b3839e 0x7160fd800c8383 0x320e5c5850019 0x5f400641cf85c2)) (q (w 0x496092800c82fb 0x320e8c32f0019 0x39c006408f811e 0x6000800c81cf) (w 0x320eac2f30019 0x1674006405580aa 0x76e00b865c83b3 0x320f4c9a50019))))) (q (q (q (w 0xbd400641ed87ae 0x7ee17b800c83e3 0x32103cc050019 0xec006421d923a) (w 0x896461800c8077 0x32042c0850019 0x5c05340838106 0x55600b8154814f)) (q (w 0x4ca006c05b0019 0x5c020405b802e 0x1ff42828792802f 0xe9c2e840418fe2) (w 0x4ce0638093012a 0x8c610e80dd05b9 0x2211ac13709bd 0x3ae0a1821b01d6))) (w 0x84210dc0690709 0x50c075860d0772 0x75c43509e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1499250),(3,129208120197234),(5,7505070978810781986962331767668786),(6,12282126450),(7,76473745587107379572523122),(8,517972787932028935),(10,9335174017465445458034),(11,15975393834818532139030),(12,1581239),(13,9298276030114096889970),(14,70730646814484620961644594),(15,432),(16,990912328974418034),(17,121510666362994),(18,9187514497582629576818),(19,79724190687278),(20,8892402616801242251433),(21,1139547609688113266),(22,1121520566727778418),(23,62870636635062723996123271),(25,8486367044206531567638),(26,72846267115958794622501064),(27,515041091276016255618467856520),(28,138555109056627),(29,1085493966248714286),(30,828762947018874926),(31,1974503),(32,1080969475900178486),(36,58830448975883),(37,63779392602162),(38,7969961829223347151000),(39,1040453024656056434),(41,8486322008206566809616),(42,136901547188390),(43,157244525314074),(44,139104395567159),(45,3911173644627768205335),(46,111834936590385507417808946),(47,4612230989719581900815),(48,1035948325248606362),(49,12952207376),(50,93468824330354),(53,9335119974817458446451),(54,623996741834759925529190072370),(55,101167352135706),(59,9298240005718479364138),(60,79724190720046),(61,9298240005718479822963),(63,2454461274771610029127131088437254),(64,9335174029561348972757),(65,129202952192046),(66,136901479989383),(67,30575955881149996484386300105205071882),(68,100065826226192),(69,134155586650226),(70,7674638263315078430856),(71,129758144512046),(77,175934075248705),(78,180238),(79,2072769),(80,534855084556336815274632355976),(81,8892366591303563796594),(83,130870426222775820641026054),(84,76171477301774764259303488),(85,981901281160552563),(87,70730240941108692509417518),(88,12766281925974237085811),(89,12952461335),(90,12148170866),(91,616566683747408430021320007778),(94,626472924366164551717917212786),(95,1581237),(98,2072757),(100,91277847448042775972798509),(101,9187451388354644942895),(103,1139547609687597170),(105,1482909),(107,15771983918),(108,12214525978),(110,98415552807026),(111,14698111115),(112,14698127515),(113,1121523315506864242),(114,12952395791),(115,120960977658003),(117,623996741834741925980799418482),(118,138554573144180),(119,12214525966),(120,9187564028380088311922),(121,1466523),(122,2072733),(123,11946770586),(125,1139542662825287794),(126,3357559653233391280150),(127,1035946675981140177),(129,139102919475354),(130,16174997550),(131,1342130966025822218),(133,324298209524637706),(134,420),(135,1378131176279400466),(136,284758549830665695489943715862),(137,12282388594),(138,8855491124144945102947),(140,11611234350),(141,175929444278319),(142,157233317068817),(143,1085496717511073962),(144,19193315342),(145,11476754478),(146,128657558528147),(147,1581229),(148,128656887865482),(149,12013690994),(150,76473561182727483963441355),(151,1116998272919207993),(152,981902925864427635),(153,111834272426507672301527059),(154,12282388627),(155,1466539),(156,126450682494992),(157,9150666030035837132847),(160,1116998272919150649),(161,120410953375858),(162,19193348110),(163,4612203994514123972650),(164,986407080079597715),(165,1040450275608043655),(167,1117024661197561903),(170,4206249497711245451311),(175,222104838832168),(176,1824115085355114518),(177,9335174029561080242357),(178,113652235457531251960594505),(181,124258908258418),(182,1139547611097399479),(183,13208413748962376736809),(184,1417373),(187,66524816007216),(188,1400987),(189,1925166),(190,129207784284206),(191,118761685827734),(192,2072749),(193,76473708666594335116320883),(194,120960977617043),(195,14362787866),(196,136904365744242),(197,819739803905843246),(198,1058470171876868142),(199,100617327837352),(200,14765719760),(201,58830449360938),(202,129207314825355),(203,1581224),(204,70729244645767184791773233),(206,118211527385238),(207,891425031574052344718489616454),(208,120410617757850),(211,136903627784342),(212,986407080079573106),(213,995415378645115026),(215,9298276030114297864306),(216,1612345298024603689),(217,120960977576075),(218,118761685926038),(219,96723216019022087591960641),(220,134155586912370),(222,120410617782426),(224,9298023803246062305434),(225,175937967104047),(226,8634040113378720899119),(228,118761685926023),(229,100616723710066),(230,1515585),(231,129204562903086),(232,1581213),(233,8855139801039456575516),(234,120408469757998),(235,1139547611097555148),(236,819748601005752435),(237,4206091864026900660242),(238,8043753311868605218931),(239,508963386433069073),(240,981902930294153331),(241,563013732679901276),(242,15906570445),(244,132506923581613),(246,124259243548786),(247,3154296849),(248,8670663344861400154158),(249,100617260679225),(250,1117027411990839411),(251,11437499269896189689875),(252,391843957598109710),(253,1135039063265132590),(257,747788327763868571996120236046),(258,11142342363015744405542),(259,12148097178),(262,16040943662),(263,131403519189038),(265,131403518959662),(266,131403116306478),(267,792727004046802990),(268,16107700271),(269,792726995992895503),(270,94018043166766),(271,986407629500252314),(274,100617327558790),(275,136901345615986),(277,21475369008),(278,1035946125889290374),(280,68312389252322244730699822),(281,1085496717980836020),(282,1139547610090397810),(284,517972787999858726),(285,132505916866772),(289,3506368),(290,1053962723422060682),(291,106114751766574),(294,968391028141899890),(295,97318121644078),(296,648544737774845974),(297,132504104607790),(298,139104933027954),(301,563016481593196636),(302,1450049),(305,1017933926738837618),(307,1121514518809747640),(312,69521278376613707965841523),(314,70730241085215083955568755),(315,9664061462),(316,292764215570391063),(317,69521278381151396816289907),(319,1693419988130267224),(322,76473192153257771737383027),(324,16040878126),(326,950359589014364275),(327,986406526162886770),(330,9187464955233519591538),(333,28110587807869520008265734),(335,428),(336,55919534564746432043073582),(339,1974318),(340,986407080079450226),(349,824256598612434990),(351,62126769504303),(352,307043890308155370335036063782),(353,1099009712664231982),(354,968374537145081902),(355,5111642644108036025401992146894894),(356,1360118426701742121),(361,120410819158130),(370,5111781311226268831380319266767016),(371,1121528813869965426),(374,118211661160562),(375,134704335839346),(376,36269877760486248263516184),(381,208915598835820),(382,136905641074802),(385,21475369016),(388,4126125166683064173642484422395012804478689324),(389,15436898419),(391,9150449853405433594033),(398,5050854846392788943917650935169062),(399,12416549031),(403,9298276030116244635762),(414,30790016974870),(415,105563384447004),(417,1974507),(418,1925351),(421,238),(422,100616656707630),(424,138546586214492),(425,4362534960),(426,1892398),(427,9335169523761758765171),(430,1121516718168154259),(431,29058670640),(434,7583834159),(443,10200997911),(445,157233317101585),(448,413),(453,7416487435122425118868),(456,1135044009322422387),(460,216198623187353614),(464,981884784526180375),(473,424),(476,124259646742642),(485,124259109585010),(486,463901001343385614),(489,213014),(492,14228791441),(493,100617193595030),(494,307042983687456023622700843014),(496,175929981149239),(500,1121520566459342962),(502,563016481593237611),(511,9003029041347177382002),(513,9335169523761758806131),(529,121510733488343),(532,1080983767806246939),(536,2957639),(556,136903762043084),(557,15053083657681976754216),(558,532528),(568,9298280537015010918515),(571,9187451436740136829100),(573,1121522765482557640),(574,517972787932479526),(575,63779392733266),(577,623997044287575771271648575603),(578,1540331134025130066),(583,3408064),(599,136352328196151),(602,16443482227),(607,68727597850716),(609,1139547610426310770),(611,819740904289173527),(612,1288079524361379857),(619,1121528813870055577),(623,1139547610090455154),(630,8633940996796946661425),(644,238048629874705),(645,986406526230118514),(651,4362461201),(664,623997044287575753677247668339),(671,26391433527334),(672,111834272426527470155358258),(673,981890280205058075),(676,463901001410535438),(677,2072814),(681,532536),(686,1499200),(690,8892366592403075424370),(698,33853944816841031007174696),(710,1139547610090717298),(711,6107144206),(721,14020088509751939129436),(724,9150449851753615007760),(727,222652312666118),(729,4362526745),(731,8120705079),(732,517973337956999210),(734,14020088509201847705651),(740,7261682063566002567025611843829807),(741,343),(748,819734301381148719),(750,105561236906039),(763,120960977617050),(771,136347495104528),(784,9150638968851158327395),(811,213856219643910),(815,224851335921670),(818,3449143),(820,3514655),(837,211692274780913678),(842,3547423),(845,3186987),(847,3318099),(860,9335174029561080512725),(862,3186995),(865,136355885244595),(871,3547447),(885,157236001693722),(902,3514711),(907,3514715),(914,9298212923639857995875),(915,3449191),(931,13651153631026661179442),(937,3416435),(938,3449203),(944,116010826260627),(952,11806461178466844139537),(968,1080969473349263407),(999,106114751733806),(1085,3547457),(1099,3481959),(1109,11142297321521979711530),(1119,11437526296992653131814),(1143,1121522765482574024),(1144,16980353224),(1145,3481903),(1156,3547439),(1159,3416445),(1165,1949911),(1172,3416411),(1194,76171219038350535755694252),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1211,13208332681418425950255),(1213,1071985919098314891),(1236,136903963369680),(1253,16711885004),(1260,14832853192),(1261,8634112159971199967296),(1265,9187577558973267247304),(1267,1288079527045947421),(1268,138555110105300),(1283,136905573990569),(1284,819734300642893839),(1285,98416760938634),(1303,8892402629997260972201),(1332,9187577558973267239112),(1345,1396163716999209010),(1396,16175194158),(1401,1666430276203339874),(1404,9335151511563212128460),(1408,1558314196654506013),(1424,15906463915),(1428,15973703895),(1454,1139544862318362829),(1483,1121530462131069129),(1497,157236001693710),(1509,1121523315305160857),(1525,118210788794518),(1532,1441220608355999797),(1534,1747432393037717551),(1537,1819489987075645487),(1559,1135012671227568284),(1573,1135039063399309484),(1578,31131758528153741401669642),(1601,1071985919098724522),(1602,9664061455),(1636,1135028616763613340),(1661,9150548930945954291766),(1665,131955691233424),(1675,76171514199768713148104873),(1683,13208386729564038815782),(1702,120960977551514),(1703,968375087236792473),(1709,16175128791),(1722,224852074258438),(1747,126456051392551),(1752,117659959230487),(1760,9150620988537844391975),(1765,1396163716999208998),(1772,1121523315305357481),(1775,222654258888719),(1778,136901614207129),(1798,1396207697397170198),(1801,213858702778378),(1810,891425031574052344718489354278),(1819,1918673077040220094479),(1827,1010267275345448851108805279782),(1837,19646963250823611354791942),(1840,1071953479478657070),(1854,106114953125934),(1859,100059920670745),(1877,119857237680263),(1896,108203104088588605979025455),(1918,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3445d9821b0571 0x1fcc108c6cf0d2a 0x8f608081868437 0x8fe17f834d00a9) (w 0x216202ac53100a9 0x1c9442d42498c42 0x2002124c2490bce 0xb0a125c7f9028e)) (q (w 0x205a12bc13713d2 0x25ec0c642598b6e 0x344020425f841a 0x62c0c64269813a) (w 0x1ae4055418d84be 0x1cb40cf40ab836a 0x6320cfce130216 0x345c0cb418d8616))) (q (q (w 0x1cc212fcae904a6 0x2ec055426b9aea 0x21410e40ab87a6 0x9842a040858232) (w 0x34c0b8816684db 0x874200824481a7 0x93c014417181ae 0x1f408184a31896)) (q (w 0x5f420080e702ce 0x8340418c83011e 0x5c405781d9040e 0x7941ab40298316) (w 0x1da03ec4a7050a 0x1214225807d054e 0xa7c1f383fd0e1a 0x6ec06b821d048a)))) (q (q (q (w 0xc2c01488290316 0xa40bd80ae8053 0x129c0c18d4c8053 0x1f4082807680fb) (w 0x35c122827507ea 0xa400281d90376 0xb4c2fb40298316 0x6540f840838946)) (q (w 0x108c0e4832709e2 0x20c0a180210206 0x5f6091823081cf 0x6cc3618ae915f1) (w 0x60e25381030a96 0x1c341088cfb0909 0x564414829f003e 0x39c0e4ce7d0367))) (q (q (w 0x3dc1f38261040e 0xa40bd84f102fa 0x4bc6d8833c83cb 0x79416387f3029a) (w 0x240c1826101ce 0x13c40be80f700ca 0x9a2097c02902f6 0x1a410980790366)) (q (w 0xf9c1a58ae9025e 0x2413080e71052 0x13c40be80f700ca 0x27a40dc802902f6) (w 0x19407b80090306 0x5ec278808302fa 0x1c34242412f8052 0xefc0c8829f0896))))) (q (q (q (q (w 0xf9c2538d4d075e 0x4a40c84183848a 0x27a404541299a9a 0x1fcc2ee8a828367) (w 0x20d4414801f0d9e 0x60c12b834a8373 0xc07388290106 0x20e014817b025e)) (q (w 0xa9c31f812d1a99 0x81c0e4412d894e 0x9840dc80f704c2 0x9141f3808301ee) (w 0x39c0bd812f0006 0x50418140298052 0x27c40b8083836e 0x4be41883810dbe))) (q (q (w 0x163c1d04141854e 0x60e14f86690242 0x211c42881471091 0xb940d68e60836f) (w 0x212a0d6cae912aa 0x63403d41b7836e 0x4840c184c680f7 0x1a40c1c29f0cd2)) (q (w 0x94c0ac8153035a 0x205c04d88348373 0xe0436f807b0372 0xa40c681190282) (w 0x5640a9818280f7 0x1fcc05982b88137 0x85c0b480f704c2 0x59a0c1c01f0d9e)))) (q (q (q (w 0x60c12387cf040e 0x60c034809a8307 0xa6014807b0137 0x205c1c086df0105) (w 0xa9c014807b9062 0x27c09b801a8053 0x35c2788029017e 0xa607788288037)) (q (w 0x6ca00dc01b00f5 0xa9c00d4083826e 0x2cc16f833c8037 0x9840ac87b30fe6) (w 0x20d43f9825901ee 0x92c3fe401b8036 0x12bc3f940d78ff6 0x51403481ad04a6))) (q (q (w 0x6a077c29f0cd2 0x564054417982f2 0x60e1bb883507c2 0x1fec40083ed0ff9) (w 0x4041e981830ffe 0x5040bd83810dbe 0xec07741838036 0x4040bd81410306)) (q (w 0x282c131403b8036 0x13c411e80df01c2 0x38600d803b02f6 0xa82077c105025d) (w 0x2e41bf838b061e 0x6cc05a814d1d56 0x2cc1bb8beb049a 0x2ec03480ef0fe6)))))) (q (q (q (q (q (w 0xa7c33483d3028a 0x3840bc801b0202 0xec0bd84f103da 0x6e00d8101030e) (w 0x6ec04f825f00ed 0x5ec057817b0036 0x1f4c0a387d48077 0xf4c21481090fba)) (q (w 0x97c0db80d70166 0x6c0dd809f02a6 0xee0bd803b0136 0x4dc04585e501d9) (w 0xd2c144817b054e 0x1fcc70682168117 0x7c367809d00d2 0x50c13388ee8137))) (q (q (w 0x1fcc1bb809a8167 0x22c07b82611cfa 0xec05f809f02b2 0xf4c1bb87f28077) (w 0xec08081590117 0x26e07984de8077 0x7ea05ac45f0551 0x1ae0e7808f00d6)) (q (w 0x112c22f84851051 0x6ec2538076811f 0xf9c0478129015e 0x62c14f870d048a) (w 0xa9c00d830b00d6 0x8ac27484ec80d7 0xf6408a89db105a 0x21ec11e89a9016e)))) (q (q (q (w 0x5ec2538081003e 0x20600d803b00d6 0xfd44d483910905 0x117c05d81b5090e) (w 0x204080818707a6 0x61a040c06b0036 0x4040408ae91652 0x9ec07f406b80d6)) (q (w 0x379401b408183c2 0xe3c25e862b00ce 0x11ec4d48367071a 0x85410781dd0102) (w 0x60422f834b0d72 0x55c4f3879c806f 0x10a43d981d30482 0x61c07a85b308ba))) (q (q (w 0x1fcc40b80371052 0xec14f86690036 0x86a01bc18b00d6 0x20a4005845d0442) (w 0x98405280ad034e 0x6c01b81d901ee 0x5ec2478753003e 0x29a201bc06b0076)) (q (w 0x78407f80810842 0xe340ee408188be 0x11ec4d4836908e2 0x842040c45f0102) (w 0x7c07b826104ba 0x205c3f980770376 0x6c01b80811052 0xde035803b02f6))))) (q (q (q (q (w 0x61c080845f0155 0xdc080806b0036 0x2ac04081868157 0x1ac00d80370202) (w 0x26c0964037854e 0xd2c144820d04aa 0x2cc07c804c80d7 0x117c0a1850b04c6)) (q (w 0xf941778b96809b 0x353409483bf03aa 0xd2c10682a70bee 0x48c02882c68103) (w 0xbbc0d082450006 0x27640e083930c46 0x8341ec80810952 0xd2c144802d0312))) (q (q (w 0x19c017400380d6 0x48c0be820f02ce 0x232016c2890232 0xb1c1a78c2f0062) (w 0x372016c1c1005a 0x7040168079004e 0x4646f28476804f 0x7c1088040805b)) (q (w 0x5740168c2f04c2 0x12944ec81c1004e 0xec00181910952 0x20a40358189054e) (w 0xdc1a58289009a 0x172c04740038036 0xc4e581bd07ce 0x940c340038036)))) (q (q (q (w 0x37405a8186804b 0x404012848702d6 0xc06f834b0512 0x6aa001c01b006e) (w 0x163407d802b00ca 0xa2410682a7046a 0x16cc40b40258696 0x9e0e0814d0f66)) (q (w 0x1fca015cb9714d1 0x3fc01582ef004e 0x278a013c0231352 0xae1ec83df05fa) (w 0x205c41b819908b9 0x340c1ff85e51062 0x9401381910056 0xa240c48003041a))) (q (q (w 0xec01b82a70696 0x168c3ea402b8036 0x179409e84290fba 0xac24c83b907fe) (w 0x19a43f9882b13ce 0x61c247829f121e 0xa9c01d80271052 0xd2c10682890312)) (q (w 0x6c01b8003004a 0x78c16c87ba804b 0x20ac1308479056a 0x20dc0b581870fe6) (w 0x1b3c04783e71062 0x7c2f288170e1a 0x2f41ff8db1053e 0x9e22f846908de))))))) (q (q (q (q (q (q (w 0x6740a68eab06fd 0x8c05d89a902fe 0x4040c3808b07a6 0xa240018027004a) (w 0xdc153834b041a 0x11fa001c01b0076 0x20ac41784e907de 0x353c3d9401b905a)) (q (w 0x2a42a982cf05d6 0x63c07b40258032 0x1744124804a804f 0x91416283e704c2) (w 0x184091817100fa 0xc073810d0eaa 0xe3c06980a08057 0x2fac165837f069a))) (q (q (w 0x1ecc01e80db08c2 0x1b42a982cf05d6 0x3dc0fa8261025a 0x1840158835040e) (w 0xae001801901ce 0x4dc0be82bb08e5 0xebc20e840306ce 0x129c6a681291642)) (q (w 0x91401584f10006 0xfb43d0402d8246 0x3a40ab82f10f52 0x1d8418f82cc805f) (w 0xc10e8225024a 0x5ec09182450232 0x1413a81ae8063 0xc091802d0062)))) (q (q (q (w 0xae0bd802b09e2 0xb608186c30259 0xbc3e183ed0f75 0xbac17182370482) (w 0x2a42a9845d05d2 0x72c41a80f7005a 0x5ec00c82ab0056 0x154a015c0031062)) (q (w 0x59c1a6881703e6 0xc00c8137018a 0x5ec03b402d8232 0x20a017c02d0376) (w 0xc01781130796 0xb6016817b09e2 0x85c110845d0a85 0x2ec09083d300d2))) (q (q (w 0x85a018c019005f 0xc413883db0262 0xbc1654031869a 0x1a5400c8553059e) (w 0xd34018800b003e 0x3dc1308135031e 0xac00c862d0302 0x4343aa801f0d2a)) (q (w 0x5ec001802d0396 0xf406d82708017 0x154c16782eb0f66 0x205c41a8025026a) (w 0x3da012c0190396 0x1d54005802504da 0xac01681cb021a 0x1da005c00302f6))))) (q (q (q (q (w 0x2140b3800d02c6 0x8fc0bd81bb0232 0x604013400d8006 0x3dc0e68054804b) (w 0x340e58025102e 0xc00c800b047e 0xb3c037400b854e 0x40400f887b0606)) (q (w 0xc00c88170016 0xc079800a8007 0xb6c0fc400386aa 0x23cc64282028017) (w 0xc0dd815b0766 0x20d424c8350801b 0xa7c38b80b1030a 0x1414680a5045a))) (q (q (w 0x27c0e881d901ee 0x14f410f4025801a 0x61425a8625140e 0xa7c38b80b0804f) (w 0x294183822d004e 0x3dc0b38005051a 0x27c09381d103b2 0x812002c00d004a)) (q (w 0x16c0a2400d9b4e 0x1440b4025813a 0x16418800306ca 0x361d988f30019) (w 0x9e13282d10565 0x72015c3430009 0x3344b182650bd6 0x11f416081110266)))) (q (q (q (w 0x207c2e481730a4a 0x225c40e88250fe2 0x7608687550766 0x80404e80c10271) (w 0x37040b9877102ee 0xb600183810dbe 0x300c45f826f1bbd 0xb0423e402f90c2)) (q (w 0xf34455802f0063 0x199401383b311e6 0x8a44b1402f821a 0x15240128133019a) (w 0x1d5414f8669013a 0xde0868665004e 0xbc01b81ff08b9 0x258c6ef820a805f))) (q (q (w 0xadc1378c03019a 0xb6c45f81770336 0xbc42c885302ce 0x18b402c802d004e) (w 0x43433283b311e6 0xac00e87f30006 0xc002809f0c5a 0x9e11981d6803b)) (q (w 0x71c7128e130e59 0x59c160819b0222 0x276c0b9805912ee 0x168440e87f1103e) (w 0xb61d988970c5a 0xbe0b98031105d 0xd4c27480c90611 0xbc01b81ff105e)))))) (q (q (q (q (q (w 0x23cc30785a102e6 0x4343aa83b3112e 0xf72017c62d105a 0x16e40c98175076e) (w 0xde1d988f30416 0x9c016802f0fe5 0xc04f801d0c1e 0x9200ec0050616)) (q (w 0xaca012c29f0cd2 0x57a013c26505aa 0x6fc27485af02de 0x9409980cd038e) (w 0xecc44b809d079a 0x19940b980270eaa 0x7ac71b402d821a 0x5bc4b185b90a7e))) (q (q (w 0x20bc02e84e904de 0x225c013802d00ea 0x4343aa86650766 0x391a013c00302e6) (w 0x3340d181c70cbe 0x2742a483cd0266 0x5cc27f810d0eaa 0x20d2016c3b3112e)) (q (w 0x2582013c82d004e 0x64c008856f008a 0xa6a008c3cd0b72 0xbe25f82fb077a) (w 0xbc0ba801308f9 0x19a404e81450092 0x225c0b28773053e 0xbe1c087650766)))) (q (q (q (w 0x7401580270fe5 0x38942b485bc8057 0x59c1648539145e 0x377c07b872f0376) (w 0x372c15c809704c2 0x246c41480d10dd6 0x19a40b9860f0b42 0x23cc1c08773053e)) (q (w 0x43433283b3112e 0x20a422c831c8077 0xacc15c82cf01a2 0xc086866502e6) (w 0xdcc0d28dca807b 0x25dc27f8e25070e 0x2ff422e404182e6 0x164c01d8657102e))) (q (q (w 0x9441b807300ea 0xf4132826f0a8e 0x7a400e882d0006 0xc2c002802b0466) (w 0x94274802c8077 0x6c44b18010804b 0xadc15c80970526 0x11f41c3819f07a6)) (q (w 0x20bc41b84e91da2 0x5cc012807500e6 0xecc44b860f0b42 0x20b4001810d0cca) (w 0x14015801d0076 0x68c32f845a800b 0x8e41048013070e 0x143f9401188fa))))) (q (q (q (q (w 0x205a00ec0bf000b 0x81c0dd8831001a 0x3600e8003000a 0x14fa00ec3870215) (w 0xd0c006402b82e6 0xee06381f6805b 0x13a405f822b103d 0x197c37d87310082)) (q (w 0x5cc2d0803b00ea 0xac2a480430c1e 0x225c1c086df000a 0x20b408686650766) (w 0x3401680270006 0x1cc72d88168057 0xa4401d802500ea 0x5cc08686650b42))) (q (q (w 0x9c307802b017e 0x20b4016800d000a 0x1fcc00280c50006 0xf4c0608062800b) (w 0x40414f866906f6 0x363f98003000a 0x1b7c00681c3102d 0x3600183430702)) (q (w 0x20bc768801d08f9 0x514039882d02e6 0x7c34a810107a6 0x14001810d0e4e) (w 0xa002c7f3001a 0x3601f809f0432 0x1200ec2790411 0xd14002400d801a)))) (q (q (q (w 0x205c6ec8196804b 0x20c43d9836508ce 0x2745d980c11052 0x14001829f0cd2) (w 0xd940ad8816804f 0xc0138c851062 0x3bf401c82fa804f 0x9c1c08773106e)) (q (w 0x1401f8025001a 0x362ae80058fe6 0x7c43d811b0005 0x142ae80259062) (w 0xae1718302804f 0x9a016c02f08fd 0x179400d402f807e 0x23c45ae81010206))) (q (q (w 0x272c4148057038a 0x117c236846f08d2 0xd0c14f866902da 0xbc0018027000a) (w 0xe1c21883728037 0x80423e8d271c4a 0x2bca01dc4e900ea 0x5a462a82cd0bde)) (q (w 0x2ec04880490022 0x8a401d809d028a 0xa7c33484e90446 0x1d54393801f1212) (w 0xc040434011821a 0x51406180490f66 0xa7c334860f013a 0x389413580568077)))))))) (q (q (q (q (q (q (w 0xec03a820102ae 0x8a400887cd085a 0x1c9c3cc845d02a2 0x43428b84e90cd2) (w 0x205c4178837053e 0xd0c017801b105a 0x1400c80030c1e 0x82a008c0270b42)) (q (w 0xd0c013401b820e 0x26404b87468077 0x1d541e9809d00be 0x254025403d821a) (w 0x1fc2e640418126 0x3dc23e82610026 0x8a401b81bb03fa 0x40404880490446))) (q (q (w 0x7c04e814506be 0x4343aa829f0cd2 0x804018401389d2 0x20bc009845d03fe) (w 0x168401d882d106a 0x440178003004e 0x15d412d4013801a 0x1d1c1f983630822)) (q (w 0x2ff434f86bd021e 0xd7c11182291806 0x6a018c87b17f2 0x88c5fe8c550d36) (w 0x9fa00dc90906be 0x1d1c2e6842f09f2 0x1af4018820b021e 0x6c5fe8117008e)))) (q (q (q (w 0xa7c334814506be 0x1d541c087651212 0x7c43d8bf9021a 0xb200dc03d0082) (w 0x6e2f3801b09d2 0x6c01e804100bd 0x18b441688350072 0x44017800d0026)) (q (w 0x168400282ab0006 0x60008005804e 0x7a006ce870f65 0x5543f94011802e) (w 0x4e0068003000a 0x356c00bc0111059 0x341bb82bf1062 0x205c00180050fe6))) (q (q (w 0x20a40098816801b 0x82006c001001a 0x28a009c005009e 0x5a00dc00508be) (w 0x27200bc003000a 0x3400180c101ca 0x3400c87f30f66 0x140088002801b)) (q (w 0x660ca80088023 0x3414a814306ba 0x34400b4021800a 0x14243c940179052) (w 0x20740688010804f 0xcc001402d8fe2 0x942017c00d02ae 0x340ab80030f22))))) (q (q (q (q (w 0x6ec08f80f08063 0x32140fc868b059e 0x34401781730062 0x55c1a280050006) (w 0x8441487f3001a 0x6e00d80248043 0x55c0194025868a 0x9441480d10022)) (q (w 0x8400683450006 0x1ec010c7f3102e 0x52400c4025807e 0x1414784610286) (w 0x8bc3034019801a 0xcc0b9800b0732 0x3a40688157190a 0x20a43f98003001a))) (q (q (w 0x8401288170032 0x8c2b2814e8017 0x34002800308c2 0x140058007002e) (w 0x1e3f988170042 0x14c2d480fd0f1d 0x3540da400b8f3a 0x5e002800d05da)) (q (w 0x1a00cc1570019 0x37c00440078002 0x4ac00a800e8013 0x3e006800509be) (w 0x34002846f0985 0x860a6800c802b 0x11840a180ff0321 0x33a012c00d000a)))) (q (q (q (w 0x132018c00d000a 0x3440f7403381be 0xde41487f10f2e 0x540018d5b0275) (w 0x16a40aa4039902e 0x20a4068809d00e2 0x55c00280030072 0x176440b8015001a)) (q (w 0x340ab8003102e 0xc4253800e802b 0x55408e85a8801f 0x90c334800501a2) (w 0x20a401b80270006 0x92018c01f0006 0x132440d4025894e 0x76a01cc7970f96))) (q (q (w 0x32406388bf0452 0x14c3d081770056 0x143d3879f0016 0x43433283810dbe) (w 0x19a401c83b311e6 0x472005c0030486 0x2c038822f003a 0x19a401c83b311e6)) (q (w 0x9c005c0030486 0x19a401880250072 0x13c40078243003e 0x55c0038003002a) (w 0xa007c021001a 0x344006815704ee 0x1407188290fe6 0xb3c26b8830802b)))))) (q (q (q (q (w 0x11bc00185530196 0x8c4d483d1001a 0x7600a8817000a 0xb443ce816102bd) (w 0x19a4038813f05ae 0xa43f9835301b2 0x79c17387910486 0x6400e882902ce)) (q (w 0x89c5e58015102e 0x14006800308de 0x5c0048012802b 0x2600684610296) (w 0x24009c0190061 0x93411d4009802a 0x5404e813b0176 0x140048023102e))) (q (q (w 0x11840018019190a 0x2600a8013001a 0x6a40a68cc90069 0xfa405d88210476) (w 0xdc3cb801103be 0x13c400787f1103a 0x11bc00380030012 0x5600c8005001a)) (q (w 0xa54131803301b9 0xba00bc005001a 0x20a42ec80d10022 0xc00484f1002e) (w 0x5e00a8019000e 0x2400b801b0029 0x14c06880a6802b 0xa40388a0900ea)))) (q (q (w 0x6400f80151052 0x560018009000a 0x3c00280eb0025 0x2400a800709e2) (w 0xf9c580833e800b 0x20a405d8461036a 0x209c016881b0022 0x4600687f1103a)) (q (w 0x340a681570015 0x2400a8007000a 0x1c28b8088800f 0x24a40028011001a) (w 0x3c0048003091e 0x681590002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h94 h95 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4049,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,Z2103,Z3001⟩,⟨(R (R Z351 u79 79) u103 103),Z1273,(R Z2300 u61 61),Z3434⟩,⟨Z618,Z1430,(R (R Z2619 u55 55) u59 59),Z3704⟩,⟨Z950,Z1799,Z2788,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u98 Z2151 98),Z3117⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2349,Z3496⟩,⟨Z653,(R u94 Z1478 94),Z2654,Z3773⟩,⟨(R u18 Z981 18),(R (R Z1874 u33 33) u39 39),Z2859,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1202,(R Z2217 u123 123),(R u63 Z3235 63)⟩,⟨(R u15 Z518 15),Z1381,Z2380,Z3560⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u94 Z1540 94),(R Z2696 u114 114),Z3817⟩,⟨Z1032,(R u98 Z1936 98),(R Z2911 u128 128),Z3938⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4160,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1235,(R u112 Z2256 112),Z3327⟩,⟨(R Z559 u79 79),Z1406,(R u112 (R u80 Z2476 80) 112),Z3615⟩,⟨(R u82 Z906 82),(R u80 Z1649 80),(R Z2748 u125 125),Z3849⟩,⟨(R Z1070 u81 81),Z2056,(R Z2962 u123 123),(R (R Z4022 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4055,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),(R Z3015 u114 114)⟩,⟨(R Z375 u16 16),(R Z1282 u81 81),Z2313,Z3458⟩,⟨(R u15 Z622 15),Z1439,Z2627,Z3719⟩,⟨Z960,(R u98 Z1826 98),Z2795,Z3886⟩⟩,⟨⟨⟨Z139,(R (R Z4103 u39 39) u103 103),Z139,Z139⟩,Z1187,(R u98 Z2163 98),(R Z3121 u123 123)⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R u112 Z2359 112),Z3517⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),Z2665,Z3789⟩,⟨(R u82 Z998 82),Z1888,(R Z2881 u55 55),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4128,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,(R Z2222 u123 123),(R u63 Z3265 63)⟩,⟨(R u15 Z525 15),(R Z1391 u123 123),(R u63 (R u15 Z2401 15) 63),Z3575⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u94 Z1546 94),Z2710,Z3828⟩,⟨(R Z1046 u17 17),(R u98 Z1948 98),Z2932,Z3945⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,Z1245,(R u112 Z2261 112),Z3337⟩,⟨Z565,Z1412,Z2499,Z3619⟩,⟨Z917,(R u98 Z1736 98),Z2753,Z3861⟩,⟨(R u18 Z1077 18),Z2065,Z2968,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1162,(R u34 Z2122 34),Z3085⟩,⟨(R u1 Z417 1),Z1288,(R Z2325 u125 125),Z3464⟩,⟨(R u15 Z630 15),Z1446,(R Z2641 u123 123),Z3733⟩,⟨(R Z964 u81 81),(R u98 Z1836 98),(R Z2805 u114 114),Z3900⟩⟩,⟨⟨⟨Z174,(R (R Z4110 u39 39) u103 103),Z174,Z174⟩,Z1191,Z2185,(R (R Z3199 u30 30) u61 61)⟩,⟨Z471,Z1349,Z2364,Z3538⟩,⟨(R Z670 u79 79),(R u94 Z1530 94),Z2680,Z3800⟩,⟨(R u82 Z1009 82),Z1905,Z2891,Z3925⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4132,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2233,(R u63 Z3271 63)⟩,⟨(R u15 Z531 15),Z1395,(R u112 Z2462 112),Z3582⟩,⟨(R u112 (R u80 Z818 80) 112),Z1606,(R (R Z2724 u55 55) u61 61),Z3833⟩,⟨Z1053,Z2011,(R (R Z2938 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R u15 Z308 15),Z1254,Z2269,Z3375⟩,⟨Z579,Z1418,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3635⟩,⟨Z934,Z1766,Z2767,Z3868⟩,⟨(R u82 Z1109 82),Z2080,Z2977,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1177 u95 95),(R u34 Z2134 34),(R Z3096 u59 59)⟩,⟨(R u1 Z424 1),(R Z1311 u30 30),Z2329,Z3489⟩,⟨(R u15 Z634 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2646 u123 123),Z3741⟩,⟨(R Z969 u81 81),(R u98 Z1841 98),(R u127 Z2843 127),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4114,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1198,Z2197,(R u94 Z3221 94)⟩,⟨(R Z510 u66 66),(R (R Z1367 u31 31) u59 59),(R u112 Z2369 112),Z3546⟩,⟨(R (R Z695 u16 16) u30 30),(R u94 Z1535 94),Z2691,Z3806⟩,⟨Z1021,(R u34 Z1912 34),(R Z2906 u128 128),Z3934⟩⟩,⟨⟨⟨Z244,Z4156,Z244,Z244⟩,Z1226,Z2252,Z3318⟩,⟨Z547,Z1400,(R u112 (R u80 Z2468 80) 112),Z3595⟩,⟨(R u112 (R u80 Z822 80) 112),(R (R (R Z1630 u16 16) u30 30) u31 31),Z2738,Z3840⟩,⟨Z1063,(R u112 Z2052 112),Z2958,Z3958⟩⟩,⟨⟨Z329,Z1262,Z2283,Z3397⟩,⟨(R u80 Z597 80),Z1426,Z2598,Z3644⟩,⟨(R Z938 u17 17),Z1792,Z2781,Z3876⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2094,Z2992,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2106,Z3003⟩,⟨Z356,Z1274,(R Z2302 u61 61),Z3439⟩,⟨(R u15 Z619 15),Z1433,(R (R Z2620 u55 55) u59 59),Z3708⟩,⟨Z951,(R u34 Z1800 34),Z2789,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1184,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R u94 (R u82 Z1325 82) 94),(R u112 Z2356 112),Z3500⟩,⟨Z654,(R u94 Z1479 94),Z2655,Z3784⟩,⟨(R u18 Z983 18),(R (R Z1875 u33 33) u39 39),Z2870,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1203,(R Z2219 u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z519 15),(R Z1388 u95 95),Z2382,Z3570⟩,⟨(R (R u15 Z746 15) u16 16),(R u94 Z1541 94),(R Z2697 u114 114),Z3823⟩,⟨Z1037,(R u98 Z1937 98),Z2912,Z3939⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4161,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1236,Z2257,Z3328⟩,⟨(R Z560 u79 79),Z1407,(R u112 (R u80 Z2479 80) 112),Z3616⟩,⟨(R u82 Z907 82),(R u34 Z1723 34),(R Z2750 u125 125),Z3854⟩,⟨(R Z1072 u81 81),(R u112 Z2057 112),(R (R Z2964 u123 123) u125 125),Z4023⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),(R Z3016 u114 114)⟩,⟨(R Z378 u16 16),(R Z1283 u81 81),Z2320,Z3460⟩,⟨Z625,Z1440,Z2630,Z3721⟩,⟨Z961,(R u98 Z1827 98),Z2799,Z3890⟩⟩,⟨⟨⟨Z146,(R (R Z4104 u39 39) u103 103),Z146,Z146⟩,Z1188,Z2166,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1341,Z2361,Z3521⟩,⟨(R Z666 u79 79),(R u94 Z1527 94),(R Z2673 u50 50),Z3792⟩,⟨(R u82 Z999 82),Z1898,(R Z2883 u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1212,Z2223,(R u63 Z3266 63)⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),(R u127 (R u112 Z2411 112) 127),Z3577⟩,⟨(R u80 Z814 80),(R u94 Z1547 94),Z2719,Z3829⟩,⟨(R Z1048 u17 17),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4165,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1247,Z2265,Z3339⟩,⟨Z569,Z1413,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3620⟩,⟨Z922,(R u98 Z1739 98),Z2755,Z3862⟩,⟨(R u18 Z1089 18),Z2068,Z2969,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1165,(R u34 Z2125 34),(R Z3092 u59 59)⟩,⟨(R u1 Z420 1),(R u18 Z1290 18),(R Z2326 u125 125),Z3465⟩,⟨(R u15 Z631 15),Z1447,(R Z2642 u123 123),Z3735⟩,⟨(R Z965 u81 81),(R u98 Z1837 98),(R u127 Z2834 127),Z3901⟩⟩,⟨⟨⟨Z175,(R (R Z4111 u39 39) u103 103),Z175,Z175⟩,Z1192,(R Z2193 u59 59),(R (R Z3200 u30 30) u61 61)⟩,⟨Z472,(R (R Z1363 u31 31) u59 59),Z2365,Z3539⟩,⟨Z671,(R u94 Z1532 94),Z2681,Z3801⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),Z2897,(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1217,Z2239,(R u63 Z3273 63)⟩,⟨Z532,Z1397,(R u112 Z2463 112),Z3589⟩,⟨(R u112 (R u80 Z819 80) 112),(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨Z1057,Z2027,Z2946,Z3955⟩⟩,⟨⟨(R u15 Z314 15),(R Z1256 u17 17),Z2273,Z3385⟩,⟨(R Z587 u16 16),Z1421,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3639⟩,⟨Z935,(R (R Z1768 u33 33) u39 39),Z2768,Z3873⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2086 u33 33),Z2978,(R (R Z4038 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1179 u95 95),Z2140,Z3111⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2335,Z3491⟩,⟨Z650,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2647,Z3756⟩,⟨Z970,Z1850,(R u127 Z2847 127),Z3907⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4118,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1199,Z2198,(R u94 Z3222 94)⟩,⟨Z512,Z1369,(R u112 Z2370 112),Z3547⟩,⟨(R u94 (R u80 Z700 80) 94),(R u94 Z1536 94),Z2692,Z3809⟩,⟨Z1023,(R u34 Z1916 34),(R Z2907 u128 128),Z3935⟩⟩,⟨⟨⟨Z249,Z4157,Z249,Z249⟩,Z1227,Z2253,Z3321⟩,⟨Z548,Z1401,(R u112 (R u80 Z2470 80) 112),Z3596⟩,⟨(R u112 (R u80 Z823 80) 112),(R (R Z1631 u16 16) u31 31),Z2739,Z3841⟩,⟨Z1064,Z2053,(R (R Z2959 u123 123) u125 125),Z3959⟩⟩,⟨⟨Z332,Z1265,Z2285,Z3399⟩,⟨Z600,Z1427,Z2610,Z3651⟩,⟨(R Z940 u17 17),(R (R Z1793 u97 97) u103 103),Z2782,Z3879⟩,⟨Z1129,Z2096,Z2994,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4053 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2109,Z3004⟩,⟨Z363,Z1277,Z2307,Z3451⟩,⟨(R u15 Z620 15),Z1436,Z2621,Z3716⟩,⟨Z952,(R u34 Z1801 34),Z2793,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1185,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R u112 Z2357 112),Z3505⟩,⟨Z663,(R u94 Z1481 94),Z2656,Z3786⟩,⟨(R u18 Z985 18),Z1886,Z2872,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1205,(R Z2220 u123 123),(R u127 Z3260 127)⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3572⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u94 Z1542 94),(R Z2699 u114 114),Z3826⟩,⟨Z1038,(R u98 Z1942 98),Z2921,Z3943⟩⟩,⟨⟨⟨Z276,Z4162,Z276,Z276⟩,Z1239,Z2258,Z3333⟩,⟨(R Z561 u79 79),Z1410,(R (R u112 Z2482 112) u128 128),Z3617⟩,⟨(R u82 Z910 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2751 u125 125),Z3858⟩,⟨(R Z1074 u81 81),(R Z2060 u103 103),Z2965,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R Z2115 u97 97),(R Z3017 u114 114)⟩,⟨Z402,(R Z1285 u81 81),(R Z2323 u125 125),Z3462⟩,⟨Z627,Z1441,Z2632,Z3722⟩,⟨Z962,(R u98 Z1828 98),(R Z2802 u114 114),Z3895⟩⟩,⟨⟨⟨Z159,(R (R Z4108 u39 39) u103 103),Z159,Z159⟩,Z1189,Z2170,Z3177⟩,⟨(R u65 Z452 65),Z1343,Z2362,Z3524⟩,⟨(R Z667 u79 79),(R u94 Z1528 94),Z2678,Z3793⟩,⟨(R u82 Z1000 82),(R (R Z1900 u97 97) u103 103),(R Z2884 u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4130,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1213,Z2226,(R u63 Z3268 63)⟩,⟨(R u15 Z529 15),(R (R Z1393 u95 95) u123 123),(R u127 (R u112 Z2414 112) 127),Z3578⟩,⟨(R u112 (R u80 Z816 80) 112),(R u94 Z1551 94),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z1051,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),(R (R Z3949 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4166,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1248,(R u112 Z2266 112),Z3341⟩,⟨Z573,Z1414,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3632⟩,⟨Z924,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2761,Z3864⟩,⟨(R u82 Z1103 82),Z2074,Z2971,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4064,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1171,(R u34 Z2128 34),(R Z3093 u59 59)⟩,⟨(R u1 Z421 1),(R u18 Z1296 18),(R Z2327 u125 125),Z3467⟩,⟨(R u15 Z632 15),Z1464,(R Z2644 u123 123),Z3737⟩,⟨(R Z966 u81 81),(R u98 Z1839 98),(R u127 Z2837 127),Z3902⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4112 u39 39) u103 103),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1196,(R Z2195 u59 59),(R (R Z3201 u30 30) u61 61)⟩,⟨(R Z483 u2 2),(R (R Z1364 u31 31) u59 59),(R u112 Z2367 112),Z3540⟩,⟨(R (R Z692 u16 16) u30 30),(R u94 Z1533 94),Z2682,Z3803⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2898,Z3929⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4154,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1223,Z2243,(R Z3290 u48 48)⟩,⟨Z542,Z1398,(R u112 (R u80 Z2465 80) 112),Z3591⟩,⟨(R u80 Z820 80),(R (R Z1628 u30 30) u31 31),Z2729,Z3837⟩,⟨Z1058,Z2030,Z2947,Z3956⟩⟩,⟨⟨(R u15 Z317 15),(R Z1259 u17 17),Z2276,Z3392⟩,⟨(R Z588 u16 16),Z1424,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3641⟩,⟨Z936,Z1780,(R Z2776 u50 50),Z3874⟩,⟨(R u82 Z1115 82),Z2091,(R Z2989 u50 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4073,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1180 u95 95),(R u98 Z2145 98),Z3112⟩,⟨Z429,(R u94 (R u82 Z1319 82) 94),Z2339,Z3493⟩,⟨Z651,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2652,Z3763⟩,⟨(R u18 Z972 18),Z1852,(R u127 Z2850 127),Z3908⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,Z1200,Z2200,(R u94 Z3223 94)⟩,⟨(R u15 Z513 15),Z1370,(R u112 Z2371 112),Z3553⟩,⟨(R u94 (R u80 Z713 80) 94),(R u94 Z1538 94),Z2693,Z3810⟩,⟨Z1025,(R u34 Z1922 34),(R Z2909 u128 128),Z3936⟩⟩,⟨⟨⟨Z261,Z4158,Z261,Z261⟩,Z1228,(R u112 Z2254 112),Z3324⟩,⟨Z554,Z1402,(R u112 Z2472 112),Z3613⟩,⟨(R u80 (R Z824 u79 79) 80),(R u94 (R u80 Z1644 80) 94),Z2742,Z3842⟩,⟨Z1065,(R u112 Z2054 112),(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1268,(R Z2297 u61 61),Z3405⟩,⟨(R u80 Z610 80),Z1428,(R (R Z2615 u55 55) u59 59),Z3661⟩,⟨(R Z941 u17 17),(R (R Z1794 u97 97) u103 103),Z2783,Z3880⟩,⟨Z1130,Z2097,Z2995,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z3007⟩,⟨(R Z374 u16 16),Z1280,Z2309,Z3452⟩,⟨(R u15 Z621 15),Z1438,Z2623,Z3718⟩,⟨Z953,(R u34 Z1802 34),Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z447 65),(R u94 (R u82 Z1332 82) 94),(R u112 Z2358 112),Z3506⟩,⟨Z664,Z1490,Z2664,Z3787⟩,⟨(R u82 Z997 82),Z1887,(R Z2880 u55 55),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,(R Z2221 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z524 15),(R (R Z1390 u95 95) u123 123),(R u63 (R u15 Z2398 15) 63),Z3574⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u94 Z1545 94),Z2700,Z3827⟩,⟨Z1039,(R u98 Z1943 98),Z2922,Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4163,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1242,Z2259,Z3335⟩,⟨(R Z563 u79 79),Z1411,Z2488,Z3618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1735 98),(R Z2752 u125 125),Z3860⟩,⟨Z1076,Z2064,Z2966,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1159,(R Z2116 u97 97),Z3071⟩,⟨(R u1 Z414 1),(R Z1286 u81 81),Z2324,Z3463⟩,⟨Z628,Z1442,Z2633,Z3724⟩,⟨Z963,(R u98 Z1829 98),(R Z2804 u114 114),Z3896⟩⟩,⟨⟨⟨Z173,(R (R Z4109 u39 39) u103 103),Z173,Z173⟩,Z1190,Z2174,(R Z3198 u61 61)⟩,⟨Z460,Z1344,Z2363,Z3536⟩,⟨(R Z668 u79 79),(R u94 Z1529 94),Z2679,Z3799⟩,⟨(R u82 Z1007 82),(R (R Z1901 u97 97) u103 103),Z2888,Z3924⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4131,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,Z2231,(R u63 Z3269 63)⟩,⟨(R u15 Z530 15),Z1394,(R u127 Z2420 127),Z3579⟩,⟨(R u80 Z817 80),(R u94 Z1552 94),(R (R Z2722 u55 55) u61 61),Z3832⟩,⟨Z1052,Z1955,(R (R Z2935 u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z306,Z4167,Z306,Z306⟩,Z1251,(R u112 Z2268 112),Z3349⟩,⟨Z574,Z1415,Z2525,Z3633⟩,⟨Z926,Z1746,Z2762,Z3866⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2076,Z2972,Z4034⟩⟩⟩,⟨⟨⟨⟨Z113,(R (R Z4067 u39 39) u103 103),Z113,Z113⟩,(R Z1176 u95 95),(R u34 Z2131 34),(R Z3094 u59 59)⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),(R Z2328 u125 125),Z3488⟩,⟨(R u15 Z633 15),(R (R Z1468 u30 30) u31 31),(R Z2645 u123 123),Z3739⟩,⟨(R Z967 u81 81),(R u98 Z1840 98),(R u127 Z2841 127),Z3903⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4113 u39 39) u103 103),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1197,(R Z2196 u59 59),Z3220⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),(R u112 Z2368 112),Z3543⟩,⟨(R (R Z694 u16 16) u30 30),(R u94 Z1534 94),Z2690,Z3805⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2904,Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R u112 Z2250 112),Z3317⟩,⟨Z546,Z1399,(R u112 Z2466 112),Z3593⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R (R Z1629 u16 16) u30 30) u31 31),Z2736,Z3839⟩,⟨Z1059,(R u112 Z2051 112),Z2948,Z3957⟩⟩,⟨⟨(R Z323 u39 39),(R Z1260 u17 17),Z2281,Z3395⟩,⟨(R Z590 u16 16),Z1425,Z2594,Z3642⟩,⟨Z937,Z1781,(R Z2779 u50 50),Z3875⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2093,(R Z2991 u50 50),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1181 u95 95),(R u98 Z2148 98),Z3113⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2348,Z3495⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),Z2653,Z3765⟩,⟨(R u18 Z974 18),Z1860,(R Z2855 u103 103),Z3912⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1201,Z2211,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1375,Z2374,Z3559⟩,⟨(R u15 Z735 15),(R u94 Z1539 94),(R Z2695 u114 114),Z3813⟩,⟨Z1027,(R u98 Z1932 98),(R Z2910 u128 128),Z3937⟩⟩,⟨⟨⟨Z262,Z4159,Z262,Z262⟩,Z1230,(R u112 Z2255 112),Z3325⟩,⟨Z558,Z1404,(R u112 (R u80 Z2474 80) 112),Z3614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u94 (R u80 Z1646 80) 94),(R Z2747 u125 125),Z3847⟩,⟨Z1069,(R u112 Z2055 112),(R (R Z2961 u123 123) u125 125),Z4019⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1271,(R Z2299 u61 61),Z3415⟩,⟨Z615,Z1429,(R (R Z2616 u55 55) u59 59),Z3670⟩,⟨Z948,(R (R Z1795 u97 97) u103 103),Z2787,Z3881⟩,⟨Z1132,Z2102,Z2997,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
