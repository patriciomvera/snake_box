import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16242221170) (lf 90119) (lf 90119)) (lf 9150449853405433594024) (lf 6376054863) (lf 3195205)) (node (lf 50029725442059) (lf 12953559217) (lf 1630362445917274154) (lf 3391859)) (node (lf 58827831861259) (lf 14027432139) (lf 139104933028021) (lf 10201415704)) (node (lf 3825639445) (lf 47834326425623) (lf 3293443) (lf 12483076154))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 1548349) (lf 860261) (lf 3359063)) (node (lf 1581213) (lf 56630151028807) (lf 1135037413527748780) (lf 3539321)) (node (lf 15906218155) (lf 62127843434513) (lf 136905574121688) (lf 131951865233436)) (node (lf 34638441930791) (lf 8120901717) (lf 3522841) (lf 131954281152576))) (node (node (lf 12013707411) (lf 68723570745373) (lf 127558852821190) (lf 3490145)) (node (lf 1482921) (lf 7047094345) (lf 1085497268139327664) (lf 10200743952)) (node (lf 62126769446953) (lf 63228026183699) (lf 68727329235005) (lf 1876003)) (node (lf 35737953558581) (lf 1794139) (lf 3162411) (lf 827470))) (node (node (lf 10256632912558071889926) (lf 9298023808194401632412) (lf 136905372803303) (lf 3441003)) (node (lf 1384489) (lf 43435877294091) (lf 2007157) (lf 16241278992)) (node (lf 63225610002451) (lf 7852466261) (lf 210015311609918) (lf 12214452278)) (node (lf 106115288719541) (lf 68725718605853) (lf 3359035) (lf 138552827412566)))) (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 33539064487979) (lf 1585337443887579224) (lf 3342661)) (node (lf 10404224881745549475850) (lf 614467) (lf 62129722712109) (lf 3178869)) (node (lf 12550774955) (lf 15906611405) (lf 66528306077785) (lf 138548666662936)) (node (lf 12685058227) (lf 12617996332616565440534) (lf 3482023) (lf 131953878499386))) (node (node (lf 24740957921293) (lf 68723839311931) (lf 1908965) (lf 3211609)) (node (lf 319523) (lf 47834057990151) (lf 62129454063665) (lf 3391869)) (node (lf 15906218125) (lf 7583965257) (lf 136904768684216) (lf 12214255651)) (node (lf 11437260579666835947558) (lf 8120901657) (lf 3293467) (lf 639043))) (node (node (lf 15944596496403) (lf 106115557187741) (lf 1908841) (lf 3342691)) (node (lf 1876149) (lf 14027399367) (lf 64329148424243) (lf 12214255632)) (node (lf 12953460909) (lf 118211795902611) (lf 14020102025498824769596) (lf 1335402)) (node (lf 35737953558553) (lf 12765570287955625001034) (lf 3211569) (lf 16107044942))) (node (node (lf 10330573011789929414664) (lf 4362592311) (lf 136904835915945) (lf 3178861)) (node (lf 7046832169) (lf 58829174300683) (lf 68727329415253) (lf 10200834072)) (node (lf 100617462112403) (lf 14564368595) (lf 8658067521) (lf 15369420854)) (node (lf 106115288719513) (lf 6241755165) (lf 3522875) (lf 14630600794)))) (node (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 11584834534455804051482) (lf 1859683) (lf 3342667)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 68727060930605) (lf 3342709)) (node (lf 4094009387) (lf 1504253957890457670) (lf 13872528070710125199448) (lf 105563585773596)) (node (lf 12416622741) (lf 14497276102) (lf 3424519) (lf 12885450816))) (node (node (lf 1225023082331250696) (lf 68723570860077) (lf 57731273482311) (lf 3473755)) (node (lf 1368227) (lf 127008023060679) (lf 13577380161131920359472) (lf 3539325)) (node (lf 1450151) (lf 1728595) (lf 2072763) (lf 12885426211)) (node (lf 101717107957927) (lf 136903762043081) (lf 3178789) (lf 15435874371))) (node (node (lf 954862087519248530) (lf 106115557138589) (lf 66527500755017) (lf 3457383)) (node (lf 56628540137479) (lf 14564335817) (lf 1666395090623021106) (lf 638992)) (node (lf 16174817457) (lf 1089990970954121427) (lf 16980549821) (lf 16241680498)) (node (lf 35737953542169) (lf 120960977617098) (lf 3359031) (lf 119861129461846))) (node (node (lf 12416393365) (lf 35738356260921) (lf 9150634525732254580904) (lf 3285391)) (node (lf 11342766217) (lf 1679437) (lf 68727329169461) (lf 105563317338136)) (node (lf 133602945163411) (lf 14832836821) (lf 1056881) (lf 133053121708086)) (node (lf 136901614297241) (lf 121510733389981) (lf 3375425) (lf 138553095848026)))) (node (node (node (node (lf 22541666230281) (lf 16643981418) (lf 22541666230281) (lf 22541666230281)) (lf 12685107379) (lf 126459139874978) (lf 3457359)) (node (lf 10478164998020038557708) (lf 1745101) (lf 139104396091597) (lf 3424633)) (node (lf 7315267629) (lf 5436465225) (lf 136905641238745) (lf 119857237147676)) (node (lf 9002857885867424759956) (lf 5973401673) (lf 3490065) (lf 12885729344))) (node (node (lf 5570224147) (lf 35738221912093) (lf 1612345848116068390) (lf 3375457)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 132506990739664) (lf 3441023)) (node (lf 35737416605713) (lf 50033483997203) (lf 138554707230906) (lf 14362001443)) (node (lf 101167352135846) (lf 136903761928345) (lf 3309861) (lf 16643981379))) (node (node (lf 30238247673863) (lf 139101174472861) (lf 62129453998121) (lf 3309929)) (node (lf 15503532199) (lf 15638012041) (lf 134706483585203) (lf 1875984)) (node (lf 32439284441139) (lf 6241820755) (lf 1139544861982818492) (lf 16912769148)) (node (lf 66524816023577) (lf 8389369947) (lf 3506487) (lf 14362165334))) (node (node (lf 972878684850651272) (lf 11806492703664705601584) (lf 59930564976683) (lf 3457393)) (node (lf 15637881001) (lf 6241787981) (lf 139104933028083) (lf 119856968712216)) (node (lf 3825639475) (lf 1761367) (lf 3187075) (lf 12482797626)) (node (lf 136902151184553) (lf 778327) (lf 3506497) (lf 1876074))))) (node (node (node (node (node (lf 155655) (lf 16643981413) (lf 155655) (lf 155655)) (lf 9150418326558640242840) (lf 8657805393) (lf 3227973)) (node (lf 50031738724379) (lf 12953526449) (lf 1630361895557480490) (lf 3424627)) (node (lf 10994520700901422022666) (lf 15906480331) (lf 9150688575524852891828) (lf 131951596797976)) (node (lf 7852204085) (lf 12617996333166656897094) (lf 3326211) (lf 15369453626))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 35738222026805) (lf 893029) (lf 3424599)) (node (lf 1581209) (lf 43435608825863) (lf 1974385) (lf 3187075)) (node (lf 12685025453) (lf 7583965261) (lf 136905574121656) (lf 133051376877596)) (node (lf 34638441930775) (lf 5973385241) (lf 3162395) (lf 133053792796736))) (node (node (lf 14161191059) (lf 95509714816837451367415836) (lf 127558852821158) (lf 3514795)) (node (lf 1876137) (lf 7047159881) (lf 1990771) (lf 10469212176)) (node (lf 62125695639569) (lf 102157552558725185994768402) (lf 68726792364093) (lf 15435874339)) (node (lf 31339772813337) (lf 51133398278219) (lf 3244331) (lf 1876046))) (node (node (lf 1253401) (lf 9298010295745849426076) (lf 132506789404873) (lf 3457387)) (node (lf 3288670247) (lf 58829979623499) (lf 68727597867123) (lf 16643981328)) (node (lf 63225878437907) (lf 5973385237) (lf 8658067577) (lf 117659958689846)) (node (lf 101717107974297) (lf 8389369941) (lf 3391803) (lf 14630559834)))) (node (node (node (node (lf 1335443) (lf 15435907174) (lf 1335443) (lf 1335443)) (lf 33539064422427) (lf 1585337443887579216) (lf 3211591)) (node (lf 10404368996933625331722) (lf 680003) (lf 68726792478797) (lf 3228021)) (node (lf 102266125508770) (lf 12322848423588720623686) (lf 66528306077753) (lf 10940022812)) (node (lf 12148170901) (lf 119311441748167) (lf 3514795) (lf 133053390143546))) (node (node (lf 112711552966797) (lf 33539064504349) (lf 1941733) (lf 3359067)) (node (lf 352291) (lf 56630151012359) (lf 13577380161132188991568) (lf 3416479)) (node (lf 8707709976289488486540) (lf 5436416017) (lf 1121530463204868280) (lf 12215148598)) (node (lf 11437260579666835947542) (lf 103972048106303450790821912) (lf 3375389) (lf 14362001475))) (node (node (lf 29139004497941) (lf 139101174472891) (lf 66528037642343) (lf 3359079)) (node (lf 1026919682631073954) (lf 14564270279) (lf 1666395641519816786) (lf 12482723856)) (node (lf 16174686381) (lf 120410953375891) (lf 14020102025498287898684) (lf 16107044899)) (node (lf 66524816023607) (lf 12765570287955625000986) (lf 3162419) (lf 16241279054))) (node (node (lf 10330573028832560988180) (lf 4228341815) (lf 136905372803273) (lf 3244397)) (node (lf 7046897705) (lf 58829979607051) (lf 68727329415221) (lf 10939990040)) (node (lf 133602945179827) (lf 14832804051) (lf 8658034801) (lf 126456051843126)) (node (lf 136902151184567) (lf 8389369885) (lf 3277117) (lf 131956025983066)))) (node (node (node (node (lf 4765048839) (lf 138553901154406) (lf 4765048839) (lf 4765048839)) (lf 11584834534455803985946) (lf 63229100089443) (lf 3359055)) (node (lf 51131384569869) (lf 1679561) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 7315234859) (lf 1712209) (lf 13872528070710125199416) (lf 10469531676)) (node (lf 16443187381) (lf 14430126278) (lf 3358987) (lf 12885540928))) (node (node (lf 10035389090457605734408) (lf 68723570860061) (lf 57731273482279) (lf 3490139)) (node (lf 1400995) (lf 14362935495) (lf 132507057856721) (lf 3359103)) (node (lf 1400999) (lf 50033618231379) (lf 1990875) (lf 12886237248)) (node (lf 101167352135846) (lf 119311441666201) (lf 3195173) (lf 868419))) (node (node (lf 954862087519273109) (lf 139101174472885) (lf 66527500754985) (lf 3506535)) (node (lf 10846928731713944436742) (lf 15638077641) (lf 16443662563) (lf 14362001424)) (node (lf 132504104607917) (lf 1089990970819895442) (lf 16980484317) (lf 16643981347)) (node (lf 66524816023605) (lf 1810525) (lf 3408183) (lf 14362124374))) (node (node (lf 14563877013) (lf 35738222010417) (lf 9150666052578913616040) (lf 3375473)) (node (lf 15637749927) (lf 5436448843) (lf 112434528969722038816768052) (lf 10201096216)) (node (lf 8929043885775664726162) (lf 16443449557) (lf 8657969217) (lf 136351656640566)) (node (lf 106115288703129) (lf 139103053717661) (lf 3408193) (lf 15435874405)))) (node (node (node (node (lf 40133852274697) (lf 16912449642) (lf 40133852274697) (lf 40133852274697)) (lf 12685107371) (lf 133056209641634) (lf 3490127)) (node (lf 12684861589) (lf 125358554317000) (lf 139104396091565) (lf 3449251)) (node (lf 7315365933) (lf 62127843434569) (lf 136905641238713) (lf 15369207836)) (node (lf 1499191) (lf 8120901719) (lf 3522833) (lf 15369502784))) (node (node (lf 3422773267) (lf 68723839311917) (lf 1612345298024710182) (lf 3408225)) (node (lf 1417379) (lf 5973286983) (lf 132506990739632) (lf 3473791)) (node (lf 62126769446957) (lf 63227623530515) (lf 2072701) (lf 14362632278)) (node (lf 12349530278) (lf 1117012018962530504) (lf 3326245) (lf 16912449603))) (node (node (lf 47830433718279) (lf 139100905906333) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 127005875314855) (lf 1663051) (lf 16309313715) (lf 15435874320)) (node (lf 63225610018867) (lf 7852433491) (lf 1056863) (lf 102266795671606)) (node (lf 66524279021593) (lf 6241869853) (lf 3522871) (lf 131955757547606))) (node (node (lf 32437539397651) (lf 11806492703664705568816) (lf 58830516477995) (lf 3482023)) (node (lf 15637749897) (lf 7315529805) (lf 136905641320661) (lf 10201374744)) (node (lf 4094074931) (lf 48934106587207) (lf 3195139) (lf 12482887738)) (node (lf 136902151184537) (lf 778319) (lf 3522881) (lf 16107044965))))) (node (node (node (node (node (lf 286727) (lf 16644874360) (lf 286727) (lf 286727)) (lf 9150449853405299277976) (lf 12987084340327049003088) (lf 3260741)) (node (lf 50031738707987) (lf 106115490054320) (lf 1941613) (lf 3473779)) (node (lf 10994736881380184383522) (lf 14832771277) (lf 9298262528114529304756) (lf 133051108442136)) (node (lf 7852236853) (lf 12617996333166656897046) (lf 3350935) (lf 126456320278586))) (node (node (node (lf 9814001136677395988491) (lf 138554706460786) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 35738222026797) (lf 958565) (lf 3473751)) (node (lf 12953297049) (lf 56630687899719) (lf 62129722695729) (lf 3219847)) (node (lf 15906250925) (lf 5436448785) (lf 136905573990584) (lf 136349911810076)) (node (lf 31339772698647) (lf 8120901705) (lf 3244315) (lf 136352327729216))) (node (node (lf 14161436819) (lf 106115557187765) (lf 127558852591782) (lf 3539297)) (node (lf 1482925) (lf 7047028745) (lf 64329148555347) (lf 286736)) (node (lf 62126769446929) (lf 102158438002440724053245970) (lf 14020102025498824900700) (lf 15436374118)) (node (lf 66524279136309) (lf 51133398278171) (lf 3309867) (lf 15435874382))) (node (node (lf 48929945346057) (lf 9298023808193998979228) (lf 132506789404841) (lf 3506539)) (node (lf 3825541159) (lf 58829979639883) (lf 66528306159701) (lf 16912449552)) (node (lf 92484965266054652776169490) (lf 7852499029) (lf 8658067569) (lf 119858981978166)) (node (lf 136901614297269) (lf 6241820701) (lf 3440955) (lf 15369715802)))) (node (node (node (node (lf 1327250) (lf 131956831289446) (lf 1327250) (lf 1327250)) (lf 32439015923739) (lf 1585337443887546448) (lf 3424585)) (node (lf 1286173) (lf 811075) (lf 68726792478765) (lf 3277173)) (node (lf 1417261) (lf 1504253957957607498) (lf 66528305946681) (lf 100066027552796)) (node (lf 16443154611) (lf 118761685926086) (lf 3547567) (lf 136351925076026))) (node (node (lf 13691486349) (lf 68723570860085) (lf 2007269) (lf 3391835)) (node (lf 417827) (lf 98530627489893313900199942) (lf 13577380161132188991536) (lf 3441021)) (node (lf 11879669927) (lf 7583965201) (lf 2072819) (lf 12482723875)) (node (lf 11437233557518980268054) (lf 136903762043093) (lf 3490077) (lf 14630469699))) (node (node (lf 46731190542357) (lf 103916399665309) (lf 62129454243913) (lf 3408231)) (node (lf 1368103) (lf 15638012103) (lf 1666395641519816754) (lf 12885426192)) (node (lf 12953460905) (lf 133605092909203) (lf 16980549869) (lf 16107462768)) (node (lf 31339772715033) (lf 12765570287955624935450) (lf 3309875) (lf 16643981390))) (node (node (lf 10330573028832560988168) (lf 1432179870104240182) (lf 136905372803241) (lf 3309933)) (node (lf 11879653543) (lf 99739700883462732043010058) (lf 68727597867093) (lf 100065759117336)) (node (lf 102816485367955) (lf 16443416787) (lf 1056889) (lf 12214681654)) (node (lf 101717107875993) (lf 105181121517887267174711324) (lf 3162431) (lf 133055537627226)))) (node (node (node (node (lf 9666409167489918369799) (lf 16107044970) (lf 9666409167489918369799) (lf 9666409167489918369799)) (lf 11584834533905444192282) (lf 106993846205060452603936802) (lf 3408207)) (node (lf 10478164998020038606868) (lf 1745097) (lf 110016824868412175078228012) (lf 3375481)) (node (lf 4094042157) (lf 5436465229) (lf 13872528070710125068344) (lf 10469621788)) (node (lf 12685058197) (lf 1777753) (lf 3375377) (lf 117660629778496))) (node (node (lf 1204243) (lf 35738221977629) (lf 1612345848116297798) (lf 3244381)) (node (lf 1466531) (lf 15436677319) (lf 132507057856689) (lf 3383707)) (node (lf 11812552870) (lf 63227757764691) (lf 1990843) (lf 639011)) (node (lf 101167352135846) (lf 136903762043033) (lf 3227941) (lf 16107044931))) (node (node (lf 30238247673875) (lf 106115557073053) (lf 66528037642313) (lf 3539303)) (node (lf 10847144904496058220550) (lf 14027399305) (lf 16443662515) (lf 14630469648)) (node (lf 132504104607913) (lf 1744981) (lf 16980484285) (lf 16644333688)) (node (lf 66524279119897) (lf 6241869909) (lf 3424567) (lf 15369683030))) (node (node (lf 119309428007061) (lf 96718788228421268288241712) (lf 59930565173323) (lf 3408241)) (node (lf 12416589993) (lf 6241755211) (lf 112434676543674628493180980) (lf 10201186328)) (node (lf 8929061900174174208146) (lf 14564368533) (lf 1056833) (lf 138550679928886)) (node (lf 136902151184565) (lf 139103053652125) (lf 3440961) (lf 15436914790)))) (node (node (node (node (lf 13423149193) (lf 133057014022256) (lf 13423149193) (lf 13423149193)) (lf 12550824107) (lf 1876069) (lf 3162451)) (node (lf 990895282651824268) (lf 1630279) (lf 132507057627309) (lf 3473785)) (node (lf 12684992683) (lf 7583965263) (lf 136905641107641) (lf 126454307012636)) (node (lf 34638441930803) (lf 5973401625) (lf 3162391) (lf 126456722931776))) (node (node (lf 5570256915) (lf 68723839311901) (lf 128108608643239) (lf 3440993)) (node (lf 1482915) (lf 7047028807) (lf 132506990543024) (lf 3506559)) (node (lf 62125695672337) (lf 63228026216531) (lf 68727329366109) (lf 14630469667)) (node (lf 12282380454) (lf 977398781112287384) (lf 3162407) (lf 14362001486))) (node (node (lf 47832447000599) (lf 9298023808194401697964) (lf 108807751456828358694338600) (lf 3359083)) (node (lf 15503646887) (lf 50033081294923) (lf 16309182643) (lf 868368)) (node (lf 63225878454323) (lf 5704933397) (lf 1056831) (lf 105565330604086)) (node (lf 94298575369917379513745432) (lf 68725718605909) (lf 3211577) (lf 133055269191766))) (node (node (lf 50029725442067) (lf 11806492703664571351088) (lf 1630362445917470794) (lf 3506545)) (node (lf 1400875) (lf 5436448781) (lf 136905641320629) (lf 15369175064)) (node (lf 7852171315) (lf 48934106587159) (lf 3227907) (lf 117660227125306)) (node (lf 136901614182553) (lf 6376087639) (lf 3547567) (lf 16108003440))))) (node (node (node (node (node (lf 548871) (lf 16912449637) (lf 548871) (lf 548871)) (lf 1531963) (lf 1585318752055656528) (lf 3293509)) (node (lf 50031738707979) (lf 581699) (lf 68727060930667) (lf 3506547)) (node (lf 10994736873683535806474) (lf 15906513101) (lf 2039929) (lf 136349643374616)) (node (lf 12416622771) (lf 12617996333166656798742) (lf 3449251) (lf 12483117114))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 35738222026781) (lf 1876195) (lf 3490135)) (node (lf 12886179992) (lf 56630687948871) (lf 62129722499121) (lf 3375485)) (node (lf 15906349229) (lf 62127843418129) (lf 1121530463204868280) (lf 138548935098396)) (node (lf 34638307680279) (lf 5973286937) (lf 3277083) (lf 138551351017536))) (node (node (lf 115460667506835) (lf 106115557187757) (lf 127008761233574) (lf 3162467)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 64329148555315) (lf 1335312)) (node (lf 11216124826914660876304) (lf 120410953392339) (lf 14020102025498824900668) (lf 868387)) (node (lf 35737953558569) (lf 50033349713947) (lf 3326251) (lf 868430))) (node (node (lf 48932092846103) (lf 4362592315) (lf 136904835915977) (lf 3539307)) (node (lf 3825606697) (lf 50033081278475) (lf 66528306159669) (lf 85772107743256)) (node (lf 102816619602099) (lf 102762974726248130400632852) (lf 1056893) (lf 12214640694)) (node (lf 106115288719529) (lf 8389369933) (lf 3506491) (lf 126458467762266)))) (node (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 11584834534455804051498) (lf 1585337443753328720) (lf 3244363)) (node (lf 33537051025429) (lf 630857) (lf 68727060930637) (lf 3309941)) (node (lf 3288703019) (lf 1504253957957607494) (lf 66527500640313) (lf 102265050841116)) (node (lf 12685090997) (lf 14497276114) (lf 3383707) (lf 138550948364346))) (node (node (lf 26939175837705) (lf 33539064438813) (lf 1892455) (lf 3440987)) (node (lf 811043) (lf 98531217821732469624815622) (lf 13577380161132188794928) (lf 3506557)) (node (lf 1450155) (lf 14027423944) (lf 2072795) (lf 12483584058)) (node (lf 11437260579116744491030) (lf 119311441764505) (lf 3522845) (lf 1876035))) (node (node (lf 99516071190675) (lf 103916399599773) (lf 62129454243881) (lf 3424615)) (node (lf 56628540153895) (lf 13490512009) (lf 1666395641519685682) (lf 548880)) (node (lf 16174686377) (lf 133605361344659) (lf 16980549853) (lf 16241279011)) (node (lf 66524279136281) (lf 12765570287405265141786) (lf 3326259) (lf 16912449614))) (node (node (lf 10330573028832560971784) (lf 1581121) (lf 8855486620552901755048) (lf 3342701)) (node (lf 12416524455) (lf 1671371) (lf 68727597867061) (lf 102264782405656)) (node (lf 102816619585683) (lf 14295916693) (lf 8658034753) (lf 131953610063926)) (node (lf 136901614297257) (lf 121510733455517) (lf 3350935) (lf 136354072559706)))) (node (node (node (node (lf 13745036271623) (lf 16241279082) (lf 13745036271623) (lf 13745036271623)) (lf 103916399648939) (lf 106994141370980030466244642) (lf 3440975)) (node (lf 10478164998020038606860) (lf 1876169) (lf 110016824881924623227781164) (lf 3408249)) (node (lf 3288702989) (lf 62127843434573) (lf 13872528070709319761976) (lf 117658213859356)) (node (lf 16443220149) (lf 5973401685) (lf 3457297) (lf 119859653066816))) (node (node (lf 1812127763) (lf 68723839311925) (lf 1612345848116297766) (lf 3318163)) (node (lf 1859747) (lf 1646665) (lf 132506789224625) (lf 3408255)) (node (lf 1450033) (lf 63228026200147) (lf 1794235) (lf 1335374)) (node (lf 12349530290) (lf 136903762026649) (lf 3260709) (lf 16241279043))) (node (node (lf 47830433718291) (lf 139101174472877) (lf 66528037642281) (lf 3211625)) (node (lf 12282306727) (lf 15638143177) (lf 134706483716307) (lf 827408)) (node (lf 1466419) (lf 5973385299) (lf 139104664527037) (lf 16912449571)) (node (lf 66524816023593) (lf 6241869901) (lf 3473719) (lf 126458199326806))) (node (node (lf 14564139161) (lf 11806492703664705601592) (lf 59930565173291) (lf 3441009)) (node (lf 15637815465) (lf 7315497035) (lf 112434676557187076642734132) (lf 117657945423896)) (node (lf 1482805) (lf 16443416725) (lf 3162371) (lf 105565599039546)) (node (lf 136901614280857) (lf 778331) (lf 3473729) (lf 868453)))) (node (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 103366643826858) (lf 827491) (lf 3391829)) (node (lf 1286297) (lf 47834058006599) (lf 1135039063399366828) (lf 3506553)) (node (lf 11611234445) (lf 5436465169) (lf 136904835801273) (lf 10469851164)) (node (lf 31339772796967) (lf 66526426882073) (lf 3490073) (lf 12885770304))) (node (node (lf 5570453523) (lf 68723570810909) (lf 128108608413863) (lf 3473761)) (node (lf 1417385) (lf 5973352521) (lf 132506722107568) (lf 3539327)) (node (lf 35737416572945) (lf 50033618214931) (lf 68727329366077) (lf 14631067738)) (node (lf 1515577) (lf 1117012018828214424) (lf 3211559) (lf 14630469710))) (node (node (lf 47832446984199) (lf 9298023808194401697948) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 1035927981128999074) (lf 58829174317131) (lf 1099011914909499570) (lf 16107044880)) (node (lf 63225878470707) (lf 6241853525) (lf 778303) (lf 12214362166)) (node (lf 94300641436780481642561560) (lf 68725718605901) (lf 3277113) (lf 136353804124246))) (node (node (lf 32437539397643) (lf 12953559225) (lf 1630362445917470762) (lf 3359091)) (node (lf 58827831877675) (lf 7315628109) (lf 139104933028053) (lf 126454038577176)) (node (lf 4094107701) (lf 48934106488855) (lf 3260675) (lf 119859250413626)) (node (lf 7084382990303170461848) (lf 6376087631) (lf 3178821) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a414c4230929 0xa3421a482b87f6 0x2bc21b482d850e 0xb4414d482f8152) (w 0x20ce14e838c9063 0x1bfa41ac6b50c95 0x20e622588378752 0x1c0a41dc6b50be1)) (q (w 0x17ea41ec81f0752 0x20dc40845fb8b1a 0x20fe34d8698906f 0x9ec28988418bea) (w 0x1a6434d86769087 0xefa423c4b1108b 0xecc14d484985a2 0x213634d863c9097))) (q (q (w 0x213e20686998d32 0x112c28848518a2a 0x163c359856090a7 0x215e35a869490ab) (w 0x18e442cc6b50d65 0x2176206885b8ac2 0x1b6a2f0c6b50bc1 0x16e242fc80d065a)) (q (w 0x218605c86070c6e 0x162432848638522 0x1a52432c43b0ca3 0x219e2b0885990b2) (w 0x1a54289486990a6 0x215e42b85d090d7 0x1acc436c6b50ce5 0x21c60b881b690df)))) (q (q (q (w 0x125430186930cd5 0x190c2cc44958522 0xcb442388528b33 0x1c82423c44b028a) (w 0x1582439c7eb07b6 0x163435f48758d7a 0xcb420648778ac2 0x99c134875a90f3)) (q (w 0xfdc1fc87d090f7 0xf6c04f871690fb 0xe6c1d487d10dee 0x12c243fc40d0816) (w 0x9ec20688818a1e 0x220e2f886390ce6 0x6a22e5c6a30b95 0x10fc23848858396))) (q (q (w 0x8a413a4887859a 0x12fc18384ba84eb 0xb2416883909113 0x12ac436864a9117) (w 0x223616482b48c97 0x110a447c4610975 0xed4294489181ba 0x1aa4355863a9127)) (q (w 0x225e39d800c912b 0x32395c72b0019 0x163c35348998eb2 0x226e13382788b1f) (w 0x186244ec6430c81 0x190c30d46198cf6 0x161e2c385d48c37 0x175635486ab0be5))))) (q (q (q (q (w 0x18e4315c6b50c55 0x178e35585e2913f 0x1e5a450c5750eed 0x1cfc00648a38aea) (w 0x1cce399800c8e7f 0x1582397c72f0019 0x21dc2ed46b98d72 0x212e1d7884a90ef)) (q (w 0x1742452c3f90f79 0x210428a45d18d6a 0x229e34d86229083 0x185a310c6b50c41) (w 0x72c3ef48a9914e 0x6f2455c7950ec6 0xe6c3b948ad81ba 0x188431c48af8ec6))) (q (q (w 0x22ce35586a89163 0x16ca45ac3b50a49 0x177605c85dd0d4a 0x162e2c586410815) (w 0x20243ac81490195 0x1cec06548b7829a 0x17fc148473b8faa 0x20243ac80ca9173)) (q (w 0x2e42c285ba8eb3 0xa440c088608b0b 0x16ee27c85248303 0x6f2430c34b071d) (w 0x1d8245dc0b1016a 0xa1245ec79304d2 0x225420748bf82a2 0x230e35a86129183)))) (q (q (q (w 0x231e18788c58c72 0x1482316c6ab0c59 0x11843eb48c989f2 0x15b43d248cb8fb6) (w 0x15b43b948cd8aea 0x234634d8616919f 0x1f9a469c0dd0889 0x1c9a46ac80f067a)) (q (w 0x1aca46bc229044e 0x1ace2b082791076 0x89c38e483b847a 0xcf43d148d98f0a) (w 0x236e29b85350f2e 0x3246ec44b0871 0x1cdc00648bb9176 0x1460c580508e6f))) (q (q (w 0x2720c5c88d097d 0xe3a46fc3f504b6 0x11c21d7c3af0692 0x238625e84bb05a6) (w 0x207a35ec6430d79 0x148a471c5710ada 0x6da472c429085a 0xb5c25f48e782de)) (q (w 0x162433c48e985a2 0x197635a865c91d7 0x80a422c8450a2d 0x1a0a476c0bf018a) (w 0x1ad433f48ef8d36 0x23ce24284ba91e3 0x12fc25d83070941 0x80247ac0c301f2)))))) (q (q (q (q (q (w 0x9da47bc0bf018a 0x8f447cc5490baa 0x23ee2af855b07d6 0x19fa47ec8f10ce5) (w 0x1a64207458f8b1e 0x23fe05182028cff 0x1a5a250c42b0941 0x17c413b49019166)) (q (w 0x241635185769207 0x241e05c80090b62 0x1452484c4e50a29 0x1aac340490b8752) (w 0x13344788694921b 0x2446066843a921f 0x1932452c3fb1149 0x1bda340c6810d56))) (q (q (w 0x15dc00449138146 0x22cc33a45778af2 0x19d627184ce8af3 0x1c1a42bc8570a2d) (w 0xa1248ac1c90396 0x2fc060815504c6 0x1c540e588fa84c7 0x23ee27183fb0f26)) (q (w 0x1d8248bc3fb0f95 0xfec3e6491987f6 0x24761fd87ce9237 0x247e1fb83fb0f7d) (w 0x15222c6c58d0bd1 0x8cc2a445e989c6 0x242a490c55b07d6 0x2843cb490b839e)))) (q (q (q (w 0x19fc48549238e32 0x28c3cb467f8752 0xfac2a249258df2 0x24a634c8516924f) (w 0x21b4309492b881e 0x19e42c485f68c27 0x17de42284b08b13 0x249233cc09f0e31)) (q (w 0x21b60e58845839e 0x140a492c15f09a1 0x19ec331492d86e6 0x24c60af8210925f) (w 0x1cda32fc6ab0cbd 0x73c489493387f6 0xa12489c19b1156 0x1a6c330493583ce))) (q (q (w 0x1a0e265847d0d06 0x12e249bc58d041d 0x4dc25f4939890a 0x1876351861c9277) (w 0x112c495493d8bfe 0x138c3e7492b865a 0x2506243854a927f 0x14a4a1c1cf0f49)) (q (w 0x2516023819106ea 0xe4c1c782cb0569 0x252624384ae928f 0x1c424a5c69b0c9d) (w 0xfec3c9494d8466 0x12f407b8470929f 0x55c0de49518972 0x14a40c9850492a7))))) (q (q (q (q (w 0x104c3cf49558a42 0x14824acc79d12af 0x1124294495b89c2 0x149407c846e92bb) (w 0x24bc240495f8a42 0x1bae375800c92c3 0xa4400489050bfd 0x12400d8017120b)) (q (w 0x258e035806d009a 0x2596290842d12a9 0x259e3e880830e2d 0x1f1a20cc4270831) (w 0x15d43d3496987f6 0x190c33e496b8ace 0x148407c852492db 0x25c60b481b692df))) (q (q (w 0x21662b088590a29 0x216c204497389c6 0xf2431686b692eb 0x159c1ec89778ac2) (w 0xb9c482497987ee 0x210413b497b85ba 0x83426848418ade 0x55425d497d8906)) (q (w 0xc34462840492ff 0x121c23e4981863a 0x261623084be9307 0x261e1c388b10819) (w 0xcce19f83331209 0x4dc19fc449097d 0x26260ec827b0a2e 0xf24331867b0c61)))) (q (q (q (w 0x262e17286638906 0x23a425d849d0535 0xea44278516931b 0xf324c7c44b109f) (w 0x227c204499187b2 0x1a1a4cac3cb1327 0x265e31984cb0c86 0x12aa4b6c96d0c81)) (q (w 0x6aa4ccc44d0652 0x1aec2b0499b90ee 0x188c42684088d77 0x213618e84aa8c47) (w 0x267606d84650885 0x10224cfc3190819 0x1af431349a18752 0x1adc2b046bd8ac2))) (q (q (w 0x26961f589749347 0x1ada4d3c3d912e9 0x1ade2b086a90d56 0x182414849a98a8a) (w 0x1aac31d84088c13 0x17542a546a98d52 0x102a4d5c22904ee 0x192c21a49ad8626)) (q (w 0x12ce25985208c97 0x1afa313c6430c4d 0x158410a89af8b1a 0x176e2fe85da842b) (w 0x8424d8c1f10a49 0x1abc2a549b38466 0xe32320c6410c86 0x7bc29449b5856a))))))) (q (q (q (q (q (q (w 0x26e644f840a936f 0x21bc2b049bb8796 0x191c35185fe90df 0x112c21a45ff8522) (w 0x18f44538384937b 0x110c0778528937f 0x36c22149c188d2 0x180e30182909387)) (q (w 0x15e625585790a89 0x14824e2c2b30881 0x231c20249c788c2 0x272618e82a707f2) (w 0x14a44e5c0f308dd 0x273e2708548939b 0x27461c388b10809 0x1252303c6070521))) (q (q (w 0x1a6428844958232 0xc34462840a93a7 0x24f649e829093ab 0x1492463c8c70819) (w 0x190c31949d7876e 0x8444d785608c67 0x193e468864e935f 0xa1242dc85b0815)) (q (w 0xa9c18548d181f2 0x276e23084b893b3 0xc3a4eec0cd086d 0x7ac29249df853a) (w 0x146020805093c3 0x5d220cc0b70831 0x10b42814175816a 0x141621685048a07)))) (q (q (q (w 0x5ca20dc0b70835 0x2cc0854173816a 0x37e05880de8217 0x11ba443c429110d) (w 0x10a4239446f8852 0x127e215849e88e7 0x24b2238c42908e1 0x2ac083492d885a)) (q (w 0x4160558104820f 0x116a429c56b10a5 0x109427a445b8842 0xabe14382ae89eb) (w 0x1172176c28905d9 0x108422f445d8842 0x13de21284f688bf 0x592279c42509e5))) (q (q (w 0x2a40694165815a 0x125e211849681a7 0xd0a249c4230925 0xa2c1a243438516) (w 0x40e0558102868b 0xab206ac0a901a9 0x2bc20a42ad850e 0x105e0578416882b)) (q (w 0x242a015c02b11bd 0xfdc4c848df8ada 0x21e62b888789217 0x221213ac26704e9) (w 0x244c3ef488584d2 0x211e2b788469227 0x21fa4c0c5711301 0x15b433f487d90fa))))) (q (q (q (q (w 0x21fe1fc89868cff 0x269a4bdc28912f5 0xa2c199498787ee 0x26461fc89d08667) (w 0x20ea4cac3f71329 0x15b44c7483b8ad2 0x269e13389aa931f 0x24aa441c56f1105)) (q (w 0x1604004492b8ae2 0x160e2c180088b03 0x222bdc57b0011 0x15fc004457d8afa) (w 0x562c880148013 0x2e2012c5930049 0x16cc05c457f8b62 0x164e2da80b88b23))) (q (q (w 0x2e22d8c5b70171 0x17b413640b98b72 0x16ce300829084db 0xb1a148c6050521) (w 0x187c1b342c78c1a 0x158635f856086cf 0x521b3c6ab06cd 0x1a6c16340158d36)) (q (w 0x165e33d8596858f 0x167a012c6b50049 0x190c2d6459f8c86 0x166e2fe859a8b5b) (w 0x16ba2d0c5fd0b41 0x1a8c32345af8bfa 0x1676351859c8b6b 0x16f22d1c6a30b45)))) (q (q (q (w 0x1a8c2e045b78d46 0x9b6351826c8b73 0x16422bdc6a50af5 0x1a942d945918d4a) (w 0x16f6349868a8b67 0x164a2bec6930af9 0x1a4c30145938d26 0x2633880088b83)) (q (w 0xa422d8c6710b61 0x18dc2d442918ce2 0x160631b85808b53 0x171a2f6c6370c0d) (w 0x17bc2e745c78bde 0x160e2f785828b9f 0x32058c0b10019 0x2dc00640bd817a))) (q (q (w 0x2ce059800c816f 0x3205ac0b50019 0x1d1400640bb8176 0x17f63a8800c8bdf) (w 0x32300c74d0019 0x1d5400646038e16 0x181e3a4800c8c0b 0x32a006c6c70019)) (q (w 0xa3420a400b8016 0x105614684168197 0x1052065c41f0195 0x109c20d4415883e) (w 0x106e0798886882f 0x260213ac56904e9 0x15b443e460d87f6 0x18de2b389868c3f)))))) (q (q (q (q (q (w 0x1852321c2e513b1 0x11c425f46478c5a 0x19c62508125017e 0x144a33dc0831365) (w 0x1a54256854704e6 0x268c42a88eb1166 0x89c13b468b8d76 0x1a6e31689a28d27)) (q (w 0x12f2351c2e512ed 0xafc43146a58612 0x1ad624c89508d57 0x1afe228845310c5) (w 0x12ba363c8550be1 0x16042e6470b90de 0x1d1645483108b9b 0x12e425f81250941))) (q (q (w 0x1d3611d85848e93 0x226a3a8c4fb138d 0x12aa3aac2290b12 0x1b1c13d486f90de) (w 0x221e2f8889a90fb 0x21c24bbc0ff10c5 0x197c23e498183d6 0x1c2e243870a930f)) (q (w 0x185a4d5c8b30a91 0xc3a4d9c4cb11de 0x22cc32649d18556 0xf24319865293b3) (w 0x278e17282a7086a 0x15124d5c9ab1345 0x22cc1e484cb08ea 0x1ac42fd827c88eb)))) (q (q (q (w 0x279e02e838493cb 0x19b24f4c4e10995 0x124e08d84930bda 0x116e2c8865708b5) (w 0xe0c23e892f0c49 0xcf417282a70826 0x1244247886293d7 0x27be24384aa93db)) (q (w 0x14924f8c4611389 0x27ce2a481bf09c2 0x18ba4fac2290d65 0x265c1e4462f91de) (w 0x27de14e8392932f 0xaba4fcc4490971 0xe32157c5b30c16 0x12e24fdc29d0662))) (q (q (w 0x24f41a249fd8626 0xfcc1fa829a868b 0xfd6243854487e7 0xac449ec4630881) (w 0x24e6224893893ff 0x280616682c90971 0x280e25e82d30975 0x144428b818309e9)) (q (w 0xbe417a830a940b 0x170431a83ec940f 0x18d618e885c87db 0x1334265803f0685) (w 0x282618e840c807f 0x12ac25882ff0929 0xa741c844958896 0xbfc17a847c9417))))) (q (q (q (q (w 0x28362c2865a85ff 0xfd2507c6a90a91 0xb342214a1189c6 0x26fc2044a13888e) (w 0x27e64fc8434937f 0xe0a50ac4850981 0x14342a44a17854e 0x286e24784aa9433)) (q (w 0x285250ec2c90721 0x118c3a44a158892 0xfbc14d4a1f8526 0x138429143ef87e2) (w 0x164c2e1810687e3 0x28860f58284820f 0xfac11986410815 0x6ec0c381749447))) (q (q (w 0xe542924a25837a 0x25d4514c1bf144f 0x277c1c84a2b84ee 0x28b6235829a93bf) (w 0x28be1d883ad0535 0x28c622082cb1389 0xede1dc83b70535 0xee61b883051061)) (q (w 0x20c614a846b12a9 0x226a519c22904ed 0x55c0dc4a358452 0x148a51bc1bf0373) (w 0x182251cc50103ca 0xb4c4aa4a3b86b2 0x16e40814955852a 0x23bc26545b98afe)))) (q (q (q (w 0x28fe2098a3d8d72 0x6f2520c4490881 0x65c2824a4382de 0x291e18e840a948b) (w 0x18da3aac7550961 0xc4c25f4a49872a 0x293619e8a169497 0xc4c25e46bd8d7a)) (q (w 0x287e1688a1e949f 0x26d24f7c31d13dd 0x8dc13b4a518662 0x10562ff841494a7) (w 0x10d22ffc2470509 0x172252ac29d0826 0xa6a0a3c1470b22 0x5f427b45c986da))) (q (q (w 0xf2252bc4cb09a2 0xe744f349939326 0x2966196840a93cf 0x149e27081bf0a4d) (w 0x12ba295c4e10a55 0x18841c14a5b92da 0x1a6634c840894bb 0x182a52fc3310725)) (q (w 0x5042c2460b8b66 0x33c21b4a618276 0x2274204445388a6 0x112409b84ac94c7) (w 0x13ca532c523050a 0xe3a533c5ed0d1e 0xc0c25c4a69869a 0x19c6181867094d7)))))))) (q (q (q (q (q (q (q (w 0x2542535ca6b0e91 0x219c28b46718ce2 0x25462f6868e90cf 0x29b6255896d0819) (w 0x120a537c2c10869 0xda41a94a718202 0x274e4e9840c94e7 0x9ea53ac01700d1)) (q (w 0x17c420685170952 0x1ae442a889d107e 0xc4c42e4a7790ea 0x29ee4b684b094f3) (w 0xe1253ec32d10f2 0x212c1c84385867a 0x29fe19e83829097 0x1822420c4e31081))) (q (q (w 0x14922e7c1650b9e 0x16341094a818a02 0x2a160fc85289507 0xa12543c5810d1d) (w 0x1022544c221026e 0x1412320c3eb0c82 0x296c43c4a8b86e6 0xfac5074a5b865a)) (q (w 0xcec0ce8164941f 0x172c06584cb099a 0x27b42c2857f0c92 0x13bc27689ec8677) (w 0x115c22a833a8c93 0x214c120823f0466 0x28442a285150a22 0x23c42ae84e30a92)))) (q (q (q (w 0x20fc31d88b30c72 0x76c28b433b8c7a 0xf2a0edc55d08ae 0xd8c0c04a8d8106) (w 0x254073811705fa 0x7643b94097812e 0x6063638274822f 0x27b217ec2330a95)) (q (w 0x25221b1c45508ae 0x74c52944578b12 0x88c0e882768b13 0x2154113888694a7) (w 0x1da4005872a910f 0x2a4627184ca951f 0x4d2549c31f0d91 0xf6c4ca4a9582a2))) (q (q (w 0x10161ec8404952f 0x293a54cc10b0269 0x22742a2840f090a 0x1a5e34b869f1166) (w 0x1d1615387451499 0x281254dc8c50619 0xb1c31e495192a2 0x37a163c01b081a)) (q (w 0x36409a4a0581e6 0x2a7e09184bc953b 0x27e2550ca930ec1 0x23044a049f98ca2) (w 0x1a0426548c1865a 0xfac46046818876 0x52c4704aa38466 0x22241974aa5817e))))) (q (q (q (q (w 0x2aa60a88aa7897e 0xd2c1c783930596 0x2296452891f1266 0x251a555c301065d) (w 0x23044b44aad8696 0xfac2ad81510f92 0x2abe1fd80a10e2a 0x29c47d83b51235)) (q (w 0x23ee1fc83fb0f7a 0x1f2419681450ea9 0x246c22189db0892 0xc041818841082e) (w 0x1bd41e881c905de 0x8a447d809f07de 0x245c2af855b0f26 0x14bc48e83950da2))) (q (q (w 0xc061fd87c3123e 0x1f2448d84611149 0x103c490832d09c6 0x179c2f0889d0d4e) (w 0x2abc09a80fd041e 0x28438a823307d6 0xad4297891d0602 0xe4c1c783950596)) (q (w 0x57c49986d10696 0xfec3de855f0ab6 0xc0648b891f07f2 0xfec18085370ef5) (w 0xc0648f8533123e 0xc0e0a284571469 0x253c0508aa30e29 0xfec2ad832d0606)))) (q (q (q (w 0xc0c55387c88607 0x247429b877b12d2 0x1b4415a852f087e 0xe3c09883950596) (w 0x1ef4058834b0726 0xc0448f83f907f6 0xdc417783d08603 0x110c28f83bf0532)) (q (w 0xb2c15a80dd0376 0x22ec1a58393071e 0xfec3de83011232 0x247c299841707f2) (w 0xfbe06e81ba8607 0xe3c1658077056a 0xc0c45d834b0726 0x1ef448f83011232))) (q (q (w 0x1fba180c3fb07f2 0x25b420743038896 0x57c267440f9292 0x156e472880488af) (w 0xab6143860b0559 0x6a2305c90d099d 0x107c483475582be 0x54c2ff48a5851a)) (q (w 0xb5c166839091f7 0x24661ca8a0a922f 0x134248dc4e30a25 0x24042a3491d921a) (w 0x247e23084429203 0x138c1d486970a29 0x6fc14181eb0fbe 0x2486189833e8d2f)))))) (q (q (q (q (q (w 0x9ac0ac822d041d 0x8b6066895282b3 0x241a499c4870a8d 0x252013c0270052) (w 0x1332014c07d0092 0xa9c18740958826 0x253e18e86d0920f 0x29b24b4c3210961)) (q (w 0x1e5a536c571063a 0x2a6c2064aa38c6e 0x282254dc571063a 0xfac2044a098ae2) (w 0x2abe2b284aa954f 0x2132558c31d0619 0x24dc2b0484d8ae2 0x26e41e649378452))) (q (q (w 0x26e62af855d07b6 0x171608185810b89 0x2c4559c0b30269 0x1cac135872e956b) (w 0x1dfc1358764956f 0x2aee323830c9573 0x1cba55ec33d1329 0x14d40b94abf8016)) (q (w 0x2c55a4173843e 0x2524309830c956b 0x2502560c32105ca 0x279611e83e113ca) (w 0x144a487c90f0a25 0x1cca480c55d1202 0x1e6c0848ac38016 0x2b0e3cd8ac2958b)))) (q (q (q (w 0x2b062af855d1581 0x2406243844b1201 0x2b0c091811d0269 0x2b2604f825e958f) (w 0x12ec25f83070941 0x2b3610d81349597 0x80447b80f504ba 0x7b456348f7831e)) (q (w 0x63c29d80a311ee 0x1e8c29a8ac891ef 0x23843d0890109c6 0x3bc5618123024e) (w 0x1e6c0df87a511ee 0x884051879d0a76 0x37c09a48f7831e 0x2b0c08e8123158f))) (q (q (w 0x63c47b81f103fa 0x14dc3cb48f78146 0x1b343d08ac11593 0x4d409b814b117a) (w 0x9ac3bb8ac3158a 0x13b44824ac58eba 0x144c16f82e90542 0x20fc558830f13a2)) (q (w 0x213433986771186 0x157c2ae84870896 0x2b2c3d04677863e 0x2cc36680350cee) (w 0x1e440df8135117a 0x2fc29d87310f32 0x7f43d280f901ea 0xb943cb4acf8146))))) (q (q (q (q (w 0x28c567879c95a3 0xb9418f89b8959f 0x2b3c05e8ac495a7 0xf644c540bd8146) (w 0x1e8c3cb88bd0826 0xcc407e85350a6e 0x64405e8047043e 0x1ddc5678ac5030e)) (q (w 0x1e742af875d04d6 0x238205ec8f70146 0x1e840a581350242 0x23c434a85130896) (w 0x1e8c2718413099a 0x6fc2ae815702e2 0x78c561879d0f36 0x2f40f887a503da))) (q (q (w 0x2f605e81bd0146 0x1cca559c14b1565 0x10e205ec0bd0146 0x142432887951416) (w 0xf2c4ca86310736 0x1dc38883e10106 0xcc43bb8797013e 0x6c426f85350a66)) (q (w 0x1384066855f0aba 0x2b1605184e30f46 0x1d7413585350eed 0x1e7427187a3158a) (w 0x106605e84190146 0x2f4562c0ef01bd 0xa9c19e8680959f 0x157c1ec89968d03)))) (q (q (q (w 0x2b54198894695ab 0x1e7420986810f2a 0x2b4a340c2e5019a 0x1c443668ad38106) (w 0x14d43bb8ad5813e 0x106405e86810f46 0x1a6428a46818146 0x28c340879295af)) (q (w 0x2b661cd87948d03 0x11c119834b141e 0x27c03887770e22 0x1e5c0998733043e) (w 0x106456781b10d02 0x23dc051855f0aba 0x7c406f4071817a 0x2f407780710f4a))) (q (q (w 0xb9456440718146 0x102c31c88c3061a 0x1b341f588bd063e 0x9ac04f87770e22) (w 0x28c2af855d0eba 0xc7c17289d4817b 0x1a062af855d0833 0x2f603880dd0179)) (q (w 0x111c0de8171082d 0x23de135875d0e66 0xa7447b85370eed 0x230c340830f0f2e) (w 0x1e4c18f840b0c72 0x27c38886cd07d6 0x1c4051855f0aba 0x284c1594071817a))))))) (q (q (q (q (q (q (w 0x1e741538794817b 0x28c038879e93ab 0x3d4077813480e3 0x17b40a180b8959f) (w 0x1e7405e88f695b7 0x1e5c56a879295bb 0x1e9c298852f0eee 0x1c6051879f00e2)) (q (w 0x1dda56ac6811179 0x234c3c24adf8a62 0x145c14e82a70892 0x18f4461883f061e) (w 0x1df41cd840d0c72 0x1b2c1c7877b063e 0x6fc2af855d00ee 0x1c413381f10f1a))) (q (q (w 0x6f40b7804511a7 0x51418f87c895c3 0x17ec44e827d0816 0x15742a486b10d5e) (w 0xf6438c46b18abe 0x1ac627186b107d6 0x206c571c3db0d01 0x2b963f887270f9e)) (q (w 0x205c40e86770f95 0x1edc3ff874f101e 0x51456046778d62 0x20643e6881f0fde) (w 0x240233bcae50cee 0x1b7c36d86dd09c6 0x19dc37286e10dc6 0x9940638127154a)))) (q (q (q (w 0x27c099821f0442 0xd429885370a6a 0x1df41cd8a168cef 0x22cc2f4878b069a) (w 0x102c31c863b0c42 0x157c2ae823d07d6 0x2972358c33104ce 0x1df431c839b054e)) (q (w 0x157c1a7834d0c3e 0x126c552434f8662 0x285e20987868c3f 0x12c43398835086e) (w 0x187c3c4844b028a 0x1ac43c7834f0f16 0x1e343c1855d063e 0x27c38782670f0a))) (q (q (w 0x2c3bd86cb11a6 0x6c406e86770f06 0x28c0df8ae1019a 0x7c40f1807104ce) (w 0x1db20f6c8bb03da 0x9a405183db15aa 0x14dc3b2434f80e2 0x27c38686c9069e)) (q (w 0x99c13481ed0eb6 0x14c43ba407180e2 0xc7c19687c883db 0xf641ed8726869f) (w 0x21e44a7840c8cef 0x251a358c55f0aba 0x157454b48d381ba 0x29762258a6c929f))))) (q (q (q (q (w 0x1c9438e87210e2a 0x1fac52e87e6952f 0x2a5c4a787ef0f7e 0xc743e64a5d8abe) (w 0x18e421c840b0896 0xf2c318862b0ca2 0x1b9a560c55f0aba 0x2b0256ac7250752)) (q (w 0xea437c4ac187b6 0xc844c74ae18fde 0xf6c340878695cf 0x1dfc38786cb0ef6) (w 0x22ec4a3834b15d3 0x2bb648b847095d7 0x231a577c4170885 0x231e2af855d063e))) (q (q (w 0xe3c1c98395053a 0x3740de804515e3 0x2652579c6cb0ef6 0x241ea85a70112) (w 0x230c18682e712f6 0x231c31c82ab0542 0xc7c2af855d081a 0x252c50b843a8013)) (q (w 0xe444ef829d0c2e 0x33418f8009072a 0x2343bf878b037a 0xcc41a5834d008a) (w 0x2bcc4a3878515d6 0x1e04396877b0d96 0x22ec01a855f0ef2 0x255e4ab843a8b4f)))) (q (q (q (w 0x285e05087a30f3a 0x20f41ed83030871 0x7ac25f8ad5106e 0x18e42058a17014e) (w 0x277c30b88c31296 0x157c2ae831f118e 0xa741a58a6900e2 0x1140de80cd0722)) (q (w 0x263c3e44303871e 0x7ac25f834f0f9a 0xc0c3c986f50f8a 0xc0e03881bf0abe) (w 0x1b0c36f80831581 0x1b6c05081eb097e 0x245c18186cd0daa 0x37409882b5143a))) (q (q (w 0x11414e81bd019a 0xe3c1c883310696 0x253a181c2671176 0xcc41a586d50106) (w 0x28761e88538942f 0x2b062ac82ef85de 0x48414c837306e2 0x6f409a83bf02e2)) (q (w 0x285c1c988d30596 0xa0c13f86c30016 0x2840f581e103ce 0x22ec03886cd0db2) (w 0x169c181839504ce 0xdc40908ac0942f 0xefc00581350532 0x79c141827f125a)))))) (q (q (q (q (q (w 0x231c3c987c303d6 0x1141c9829d0596 0x3740de818702e2 0x1be2560c39500e2) (w 0x1efc3f587e715ce 0x297454b80830fde 0xb4005812b090a 0x2840f0827f097e)) (q (w 0xb603881bf0abe 0x1e9457388e90f41 0xb437887930f3a 0x2bb44248293052e) (w 0x1c40df855f077e 0xd2c198839504ce 0x1140de80ef0692 0xac29c402d928e))) (q (q (w 0x29c3cd8ac30536 0xb40f581e50762 0x6f407781330262 0xd341a480450086) (w 0x1c456089470696 0xcbc25e402b84ce 0x285a095c299005b 0x169c45d83030056)) (q (w 0x3d40858a9c8057 0x6f40c38205017e 0xea4463430381ba 0x1bbc3bd86cb0f1a) (w 0x2126196898e8b4f 0x21ec3bb826b0eb9 0x29760158ab6942f 0x2a5e397826b151d)))) (q (q (q (w 0x14c20b84db008d 0x251c1d6851f0886 0x1a0436443ad871e 0x1b2a560c76d0ec2) (w 0x9ac3bd87870d02 0xf6c3874ae79582 0x9ac1ed870c95d7 0xd2c55c8ae715d6)) (q (w 0x7d403880a1075a 0xeb652e802b142e 0x2c547826b0f05 0x20c1ed89ba94bb) (w 0x2bc4198834b1572 0x1574050870d1542 0x9ac3b08a170abe 0x2adc13586c91377))) (q (q (w 0x134257ac02b15e7 0x11044b18411034e 0x147c1c582e705ba 0x23c44ef830d072a) (w 0x191431c85a11186 0x2ae43c583db0816 0x2bc4198834b069a 0x2adc06f877b063e)) (q (w 0x1574050870f0d96 0x285c0fc81bf0abe 0x1cb43c08779075a 0x2bd43ad80710dde) (w 0x26ec39541a78056 0x2b1409a438b8d92 0x104602c8962875b 0x1c3c17382dd12f6))))) (q (q (q (q (w 0xadc4848aeb0792 0x2842d0862b107e 0x18f41df878b1572 0xd341a586450c72) (w 0xe4420683310692 0xd414e831f15e2 0x157455b85a70ef6 0x1de450b81bf0abe)) (q (w 0xac3ad872d0f02 0x1bbc0d3878d0752 0xc2a0d3c07115ea 0xb9418645a785ca) (w 0x2b161a689469377 0x69e57a81a70d95 0x63c053824f0015 0x3bc099821f04fe))) (q (q (w 0xc4257ac16f037a 0xf841728409118a 0x1b7436a829d072a 0x14dc1c9838f0dca) (w 0x157410f80450a62 0x25141c74af78abe 0x111c14e8310928b 0x104c31886db0c32)) (q (w 0x251419886630792 0x1b8420b83e105ca 0x14d410e86e50daa 0x1c42af85310a6e) (w 0x4cc36e80fd0d86 0x28413f86c315ee 0x2bd436482690d9a 0x1c400686d90da2)))) (q (q (q (w 0x2b8c3e54631834e 0x11fa331c7ed0e46 0x212432e87eb11e6 0x102c37c87ef0c72) (w 0x6fc2af855d0d02 0x2512479c31f00e2 0x69c0598071043a 0x1c044248814928b)) (q (w 0x207a57bc80b1032 0x11fc265848709c6 0x2bee1f0868095f3 0x104c3f387c50e3a) (w 0x18e432e88f115f2 0x1574572834f081a 0x2bdc3318af98abe 0x157c1ca83bf11d2))) (q (q (w 0x1f3257ec071037e 0x121c479864b1072 0x2b5441e841307d6 0x2b941a78af9106e) (w 0xa740c58af70cc6 0x3e42218afd0722 0x6fc2af855d0406 0x192e0d3853100e2)) (q (w 0x1f0c3f28afb0e35 0x2b9405381f90016 0x1fe400548f380e2 0x192c05381f911e6) (w 0x192e0d3853100e2 0x23ce3cf82690ed9 0x2bde03881f5014d 0x1d943ba83eb1581))))))))) (q (q (q (q (q (q (q (q (w 0x138c56b4af98e1a 0x1a0437a87cd0752 0x6fc2af855d07b2 0x138c33f4afb80e2) (w 0x1fbc33fc3eb063e 0x2bec38c87bf0df2 0x205a331c66300e2 0x1c7c40c87010cfe)) (q (w 0x2be457286630f8e 0x1c4298864b15ee 0x14dc08480fd0c62 0x6f4099812f034e) (w 0xd2402283310266 0x2cc4a2834d082e 0x1e9c1ec86808c97 0xf643ba46638f2e))) (q (q (w 0x9a44a2c7651582 0x14c452188bd0cc6 0x4cc0598a4311e6 0x14dc318864b0142) (w 0x9a4395464b834e 0x1c52331c8bb0e66 0x5ca479c7bf129e 0x9fc45d821f030e)) (q (w 0x5ce0d3864b0cc6 0xe3c1ca8af111e5 0x15fc02c85768cc7 0x50c11f81ad11e7) (w 0x103c46085db05d6 0xd3c3e486451372 0xf6c444810d0812 0x1c543e38a2f0016)))) (q (q (q (w 0x1cd43e187c10dea 0x1574331828b15e2 0x55c01a81bf0abe 0x14dc2988af915ca) (w 0xe5406686310142 0x1141c9843f071e 0xeb454e8203026a 0x5bc03881870506)) (q (w 0x69c325827f043e 0x23cc4b141ad82e6 0x23042d08143047e 0xd3c3e48645081e) (w 0xbc4444810d0812 0x28bc00583db0102 0x1f0437a87150f8e 0x157439a87c30f52))) (q (q (w 0x2b9401a81bf0abe 0x28429b853115f2 0x10fc1c783950c62 0x80c09a80450726) (w 0x61c14183ad153a 0x9fc10f816f00e2 0x6b40b981a70c96 0x87c022863115e2)) (q (w 0x5cc0d3864b04fe 0x6b457887be835b 0x9fc10f8537008a 0x5cc0d3864b0c62) (w 0x2bd41348764835b 0x103e03887e50f2e 0x290a331caf11179 0x69c318866311a6))))) (q (q (q (q (w 0x22331c1ad02e6 0x994290808d072a 0x1d043d787c30fea 0x374063841d0852) (w 0x7fc1028a4315ea 0x14c40c78505159e 0x1141a4834d043e 0x14dc20786630662)) (q (w 0x192c0b98035035a 0x69c10380710c62 0x1c641f587f08013 0x24fc3e541738cee) (w 0x1d5c35f8812834f 0x6b621084e309ce 0x20743708849101d 0x145c28a81ad0e0a))) (q (q (w 0x1c40df855f0aba 0x103e271881684cb 0x18c637284e30dc1 0x192e2af855d15ad) (w 0x1daa311c6230709 0x15744df46638826 0xaf425848c18abe 0x1664461867d061e)) (q (w 0x157400d80310b2a 0xcca2cac3210abe 0x231a199c2e705ba 0x9a43884599854e) (w 0x10a44e2493f8e1a 0x2b0621389bf852e 0x2b963b282690f2d 0x2bc63d382690ee9)))) (q (q (q (w 0x2bd636482690d99 0x272a577c53515dd 0x272e291852505ae 0x14141b982951399) (w 0xbe435549cd9396 0x12ac08a80e702fe 0x159425685470a8a 0x2bde14c832e8d57)) (q (w 0x2b3e05f810b159d 0xc2a57cc44b0959 0x4d2185c3831152 0x186c186443d887a) (w 0x22a61ff82e510ea 0x14042ac818f0a45 0x2bf617283cc95f7 0x21ba57fc2b50721))) (q (q (w 0x110a437c565090e 0x172c2bf4b0188d2 0x6c00c88628b97 0x97c06282608037) (w 0x159c2b6882684bf 0xfcc12d855884c3 0x15d40e4887c9607 0x104c43286ba960b)) (q (w 0x1e341cf86ee90cb 0xe745798762960f 0x9ac376826b040e 0x2c260f5852895e7) (w 0x1c1a585c0b10375 0x1bda586c39b073a 0x1140ba4b0f8752 0x13660c684d91623)))))) (q (q (q (q (q (w 0x157c19e89b30c85 0xe743ca49b38826 0x1e92589c2670de2 0x6dc26c85250752) (w 0x1bc4589802b071e 0x2bcc1338207072a 0x2c3458787de8057 0x206a589c1eb161f)) (q (w 0xe743de4b1585ca 0x163c2a34b178dea 0xe3416689b48b1f 0x1a1432884369633) (w 0x1414235812a9637 0x4ae4f08b09139a 0x1c024ecc9d9086d 0xe743824b09873a))) (q (q (w 0x2c4e0048b12963b 0xe3c0db80451175 0x1354093812a963f 0x6341428ab50aa2) (w 0x6dc09880d701ba 0x4ae4f088e50376 0xac5898b1f161e 0xa12015c39515e6)) (q (w 0x1e524f0c14904ae 0x14a43d2839b1096 0x7414982d9059e 0x1e6c1ca81bb01ae) (w 0x149456c87a4859f 0x1441b78377071e 0xe5404f82cf00f2 0x28c0388a17036e)))) (q (q (q (w 0xae0158267040e 0x21fa028c46d1595 0x9a43ca42cf854e 0xc743b0484b8ec6) (w 0xa641de4ad98ede 0x28d62b48a34877b 0x2d24a4c5651291 0x158c2f44af38016)) (q (w 0x25062b289408bd3 0x187a1c2c3fd0709 0x297454b461f818e 0x190e1ff864294bb) (w 0x20c2526c3ff1499 0x158c2c44831852e 0x294e1338a528b13 0x2292536c3fb14d9))) (q (q (w 0x15c452348a5815e 0x2a5e2ba8276948f 0xd124d3c567134d 0x109453343458516) (w 0x27be2b889ee94cf 0x171235ec3ff0d79 0x23944e545c58156 0x2c0e0638b029397)) (q (w 0x21a2028c0bf00a1 0x158c4b948698ad6 0x262e1ff898a92e7 0x15e24c6c0c71319) (w 0x15a447c45798aca 0x27b621189ec91f3 0xd8a52dc57114b5 0x159c50743638842))))) (q (q (q (q (w 0x192621186489627 0x27d2163c32b058d 0x99c49b49f584ce 0x1afe21086be926f) (w 0xc2a4f2c57313c9 0x15b44e9430b8802 0x2c161348b0493a7 0x25d20d6c4e50359)) (q (w 0x10044f14b218aea 0x1a2e2b1868a93c7 0x2622504c3fb1411 0x159c34b49898ade) (w 0x26662b889988d2f 0x29fa4f3c3f913cd 0xfec5584a7f87fa 0x291e1fd8a469563))) (q (q (w 0x2a6a508c56b1421 0x31c5524a9b87f6 0x1a8e1ff86a2954b 0x1d12511c5671445) (w 0xe9c16347458802 0x2c8e2b489f4858f 0x279249bc569126d 0x10044f549e5828a)) (q (w 0x12562b5849493d7 0x17324e4c5711391 0x16c0be81650042 0x132c1e583c9006e) (w 0x104c19e838509a2 0x1e0c55f45cd8abe 0x157c2ae840c957f 0x147c25d4b258056)))) (q (q (q (w 0x2ca631c8b24964f 0xaa62af82a9061d 0x2843868ad30ed9 0x9ac1038a170d92) (w 0xcd424588b89657 0x14cc3ba87711446 0x1d9c3af876d0a5e 0xcd41748576866b)) (q (w 0xcd6394875f0eda 0x14cc3ba84e90ee1 0xf9402683670a5e 0x1c3405186ed0056) (w 0x285c592863b0142 0x1db21b3c26b040e 0x1d7c2bb88b905be 0xc3413587670e52))) (q (q (w 0x2c9659488c30abe 0xd9c59282e90ed9 0x231c14f830d066a 0x157c01a8b2b1572) (w 0xaa4050870d0056 0x9ac1038a170d92 0xf3219acb291186 0xcd455b43338666)) (q (w 0x81c1c54335840e 0x9ac19a876304d6 0xd9e08d8862866b 0xac2ae80831579) (w 0x2ade20984368717 0xcd613583350ec1 0x281255ec8ed0509 0x2a8419a443f887e))))))) (q (q (q (q (q (q (w 0x49c55a426b84d6 0xcd625f84bd0852 0x19062af855d0c81 0x2a62550c01301a5) (w 0x94c1424b2581ae 0x2c9455a8b2983c2 0xc7c3724b2b8936 0xc7c38a4b2d8f9e)) (q (w 0x8cc3204b2f8d86 0xac5968b2f1663 0x2cd6090810a9667 0x2cca59bc33107a1) (w 0x12f421484851656 0x9ac10380a1097e 0xac5984b338626 0x2ce659a81349663))) (q (q (w 0x2ad259dc1e10509 0x128259ec1e703c2 0xc7c3664b3f8526 0x2ccc1338b418f26) (w 0x1d1617287449667 0x2ce425d4b438f26 0x10ec21a80cd0892 0x185c4a5879f0826)) (q (w 0x1e4c1538b33061e 0x2d162af8267040e 0x14cc3d384050f2d 0x18e45a287a30a5a) (w 0x1e74153830f1186 0x2ccc015855f0aba 0x284a202c2670f26 0x6f41598171082e)))) (q (q (q (w 0xde420280dd11ee 0x234a202c26b04ce 0x240db81bb008a 0x9ac13384050f2a) (w 0x2b2a202c2670e66 0x2b4c3f348f78892 0x2b4e40586db0e3a 0xcca5a2c189036d)) (q (w 0xcce2af808307b6 0x2d1e38b8a230fc1 0x6dc45d8045128d 0x10ac25d4b498012) (w 0x2d141424b4b8852 0x2d16202826b03c2 0xcbc5a483bd0255 0x37423881eb0146))) (q (q (w 0x49c09a84bb1406 0x2ad41358335023a 0xcd62028b4b168a 0x6f422384db082d) (w 0x280c55282b301ba 0x2a962388aa8877b 0x2aa63e782a71025 0x2cc438e82a70e29)) (q (w 0x18e431083831552 0xac2af855d081a 0x2c402980470662 0x3740d88aa5052a) (w 0x12145958b471672 0x28400481eb077a 0x2ad419a82850146 0x9ac103855f168a))))) (q (q (q (q (w 0xcd62028b4b1666 0x79c1dec0d70375 0x10141358335154b 0x101659f8470866b) (w 0x11c62af855d141d 0x97c4c08b131131 0xac103855f011a 0x13e4270822104d6)) (q (w 0x2604050860284bf 0x123c1ac84149303 0x15742a38549090e 0x10e421d844d0f4e) (w 0x22cc453894b0706 0xa9c18786150c2e 0xc84004879d0f2a 0x1b3443880cd01ba))) (q (q (w 0x47439981350f26 0x1e443d0879904ba 0x13e40cb825f1302 0xac103855f09c2) (w 0x130c19a826b04ce 0x7bc005425d8442 0x6ec399811d03ca 0x97e3cd80dd026a)) (q (w 0x1e5a20ac3d91391 0x99c01584150a66 0x26064388732882b 0x2726133826b0012) (w 0x27243ca84150f25 0x97c3ce852d0f4e 0x9ac19a82670f42 0x6ec06e89ca84bf)))) (q (q (q (w 0x97412f81eb082b 0x21e212ec26b066a 0xc8418788c30c72 0x1e4c366825f854e) (w 0xac2af80dd0f3a 0x260400487950f42 0x9ac19a825d1442 0x5c40de498184ce)) (q (w 0x2604507c7331393 0x99c135825d1442 0x185c4a5895684bb 0x1e743ca82a7061e) (w 0x6dc06680dd0012 0xc84135855f037a 0x255e13387930d9a 0x197c3d3848708fd))) (q (q (w 0xc3c3cb86150a5e 0x157c15384131686 0x1e4c36683210056 0x105c56e898184ce) (w 0x1e5409a80fd0f3e 0x9ac20a80090362 0x1e8412e87a312ae 0x1e7a595c267066a)) (q (w 0x14bc3ca87971366 0x6c43ce89cd11a6 0x1b34190879b01ba 0x11413581690f26) (w 0x1ccc3d087a312ae 0x26043ce495784ce 0x1e543cf84170886 0x6ec07e80090a36)))))) (q (q (q (q (q (w 0x9743d1826b026a 0x2cac13383350f42 0xcd459584e112ae 0x1544545495784ba) (w 0x288420a812b032e 0xcd412e895703d6 0xf6c1c5412b84d6 0x6ec038830284bb)) (q (w 0xc0e103812b04d6 0x1e745a485990f29 0x99c3c9826b0056 0xe2c06e83028717) (w 0xc0e13582670d9a 0xe2e2218a1308e5 0xe2c20b81710165 0xcd40dd81bd03ce))) (q (q (w 0x4d413583030256 0x4d44e480b288e7 0xac358455184d6 0x112c28b869f113a) (w 0x1ac60df802b0aba 0x1394297883f04c9 0x2144569863d05be 0xc84050840d1536)) (q (w 0x1b6c405880f0f8a 0x157c2ae86b10f62 0x6fc18183350056 0x1f7c12f86e284cb) (w 0x157c13287cd1022 0x97e004812b0056 0x1f243ed85991019 0x434004825f0dbe)))) (q (q (q (w 0x154423983350056 0x201442486d884bf 0x2cf437e87fd0fea 0x157c0df807104be) (w 0xc0c095833504d6 0x97e13581bb08e6 0xb3a132c5990dc5 0xb7e18e82cf8aba)) (q (w 0x11ce409844b104d 0x157c3e489070fb5 0x16661ed86d48aa3 0x1ac618e832d0da1) (w 0xd3e358834f0dbd 0x2d242a84957866a 0x9ac12f80dd101a 0xcd420686391186))) (q (q (w 0x255c2af855d0056 0x1b6c46387c4866b 0x103431c883511ba 0x2c4a2a8c55f0aba) (w 0x157c119898189c6 0x14bc40949b38056 0x203c12e87e71366 0x1f2c20987c684bb)) (q (w 0x97422582a7086e 0x103431c88350aa2 0x15462af855d0056 0x2044132c2650f99) (w 0x9ac06e83350aa2 0xac095825f019a 0x14cc3f7455192ae 0x10e422683331367))))) (q (q (q (q (w 0x1f3415389d10706 0x157c3a988031022 0xccc4a74a218056 0xaa429987e70106) (w 0x112c22a87430f8a 0x6fc51085170842 0x1884461855110e2 0x20fc31c88350c56)) (q (w 0x37419a840d0c7a 0x4ac12f80cd04d6 0x255c2af855d0056 0xc3417088288553) (w 0x16143ee866f0826 0x4643248871114a 0x12c425581bf03aa 0x263c15089d1086e))) (q (q (w 0x76c429844b11ba 0x1bdc3eb87bd0fbe 0xaa439c87ab0fa6 0x230c41a88eb107e) (w 0x103431c863f0c7a 0x157c2ae80351692 0x374066812b0056 0xc0c051826b04be)) (q (w 0x2d22154c33512ae 0x9ac44b82e181ba 0x1cda199c2a904be 0x18e441a88dd054e) (w 0x157c2ae840d04ba 0x9ac06e80cd0056 0x97c09583330c0a 0x976154833512ae)))) (q (q (q (w 0x39c324852d0f9d 0x12ac28b82a5054e 0x214c416882f0962 0xa962ae844b11ba) (w 0x8cc58986491661 0xac2af852d1026 0xb1a199c7430f62 0x76c1998455053e)) (q (w 0xa9437f87c50db6 0x18f441a88eb107e 0x157420686390c7e 0x255c066802b0abe) (w 0xc0c051825d066a 0x76e135825f01ba 0x188431588351441 0x76c20686391186))) (q (q (w 0x4ac015855f0aba 0x9ac12f80dd019a 0x76e12e833512ae 0xaa40ed8b49112d) (w 0x76e135825f01ba 0x237415382e10e2d 0x1c542068639106a 0xcd40ed87250e3a)) (q (w 0x157c2ae80a112ae 0x334181812b0056 0x4ae135825f01ba 0xbe037802f0131) (w 0x117204cc5bf01a5 0x118429140d3941a 0x9760f081b283b7 0x97e407844b1045)))))))) (q (q (q (q (q (q (q (w 0x17ba0eac1d51091 0x5340a4829f8016 0xac2ae85f6854b 0xaa6358812b026e) (w 0x1fd43ce81e10549 0x20140058604858f 0x5240f081eb05c3 0x99c399430381ea)) (q (w 0x19cc4a487a68667 0xc3c3cb88c30a5e 0xac2af82a71686 0x1e4c358812b026e) (w 0x105c56e82670f3e 0xae13387a30f2a 0xaa05ec0bd088d 0xccc0de81710012))) (q (q (w 0x9ac181813104d6 0x4c40dd402b8256 0xcd6135812b0667 0x109c579402b8056) (w 0xb1c06e81bd0886 0x6fc15484490896 0x524015826b04ce 0x9ac199812b029a)) (q (w 0x25c458542c78256 0xb1e13582c703c2 0x1e72199c2e5079d 0x61c22581bd01ba) (w 0x1c407a82050552 0x99c1638335037e 0xac283812b04d6 0x1f7427187e08057)))) (q (q (q (w 0xb1e17284828553 0x6f219ac009036d 0x9ac399813102d2 0x1e840a7814b1586) (w 0x99e133812b0056 0x97222ac3d90f4d 0x4c4300800b02d2 0x1ff40a6814904d6)) (q (w 0xac095826702a2 0x4ae1d4864a8057 0xe3a12ec6990a2d 0xc7c427426786da) (w 0x2ad2135c55f0aba 0x24d22a8c247048a 0xcf426545f782aa 0xea41f5864a8c93))) (q (q (w 0x104c4ec85468d33 0x2022358c55d090e 0x20a6402880109c6 0x181444c84e30bf9) (w 0x2da414c8290016 0xe2a427c4270016 0x59c57948a581ba 0x255e00580b0926b)) (q (w 0x14122ffc1490bfd 0x138c40e450586da 0xf843f7498f9042 0x23f425649d98e4a) (w 0x1574209844b099a 0x8c08885b891fb 0x16c42f541118156 0x288627187728bd7))))) (q (q (q (q (w 0x2a6e0fc814d0509 0x2962569c44b0a25 0x252252cc55f0aba 0x25b44a44add91d6) (w 0x2cc653086089657 0x2682487c55d121d 0x14a22afc55f0aba 0x87a169c2d305a2)) (q (w 0x112c35849a182de 0x164404c46b189c6 0x10162028aca8133 0x1ade2b186b70bd1) (w 0x225620488950bd1 0x14a2599c39b12e9 0x37405e4b3f9516 0x6aa5a2c4171687))) (q (q (w 0x163c2664b4782be 0x7940f7884e8b1f 0x9e42ea85e8969b 0x1bf400586ea8bab) (w 0x1fe40058606969f 0x2d4e00580b296a3 0x2d563e1800b0e6d 0x2a5605880b31529)) (q (w 0x2a5400582811695 0x2d5e45f825304ae 0x11b4291855712fd 0x1df22abcb57117e) (w 0x1e2c3c2877f0e8a 0x155425d47458f0e 0x2d5e20987e68aab 0x10ac24d800b1529)))) (q (q (q (w 0x2a562ab81f903ea 0x7d40a88b4b1569 0x101a5acc55703f2 0x1741ce83851162) (w 0x1564182832e96b7 0x12ec50184bd0a36 0x2d6412b81530aae 0x54425d4557952a)) (q (w 0x2d662b6885a952b 0x1bbc2b683a912e9 0xf6c39f4b5d8602 0x15b442e4b5f8c06) (w 0xf6c050872496c3 0x6a42ec889d080e 0x1e343b9802b02be 0x1d525b1c8230fde))) (q (q (w 0xac42e47558056 0x1df45758b5a96cb 0x1dfc42e80090142 0xc045b286ef0eb6) (w 0x2d943c54b678ada 0x6fc5b1856d16ce 0x21dc3aa4b638602 0x1bbc38286ed0056)) (q (w 0x1f3243bc56d0752 0x37c220829d0b4e 0x1dcc3aa85d70c32 0x208c3f7878d1032) (w 0x6fc20b8b6310ee 0x2ad40f980cd0602 0x10ac59e8acf1672 0x1db44dd876090ef)))))) (q (q (q (q (q (w 0x12fc18988769377 0x155c54a849b0506 0x21de296852f0a62 0xa1214fc7f5053d) (w 0x17f22aac8770aaa 0x5442aa48778016 0xac2b286ba952b 0x26be01589ae967b)) (q (w 0x2e222bc33d08ad 0x13845134b6389d6 0x10b42148520944f 0xa9c172880a96cb) (w 0x6025b3c30f061a 0x72c43e41818ad2 0x2da64738b0a90fb 0x2dae2b283210e15))) (q (q (w 0x22742f683250815 0x15240e986af0172 0x2db61d283a111f2 0x2a5a5b7c3e30bd9) (w 0x8dc3a64b7183b2 0x12b419183668e9b 0xc8c50d43678962 0x2dce53086909437)) (q (w 0x144c1d0818509ea 0x18220c2c2770a2e 0x13ca27ac3e707c6 0x151a5b9c18316e6) (w 0xe944cf4b758e9a 0x2dbe1f38b6e933f 0x14425bbc00f01a9 0xd9e1b383a109ca)))) (q (q (q (w 0x5921a2c03d0689 0x2a8421b41658b96 0x11fa272c44b137a 0x2d622e5c209094a) (w 0x24bc23f4aa187b6 0x2dee1ec840a96f3 0x25045bec3eb0e2d 0x25d2124c2210492)) (q (w 0x286642a86a71432 0x9dc4cf858509ea 0x2dfe42a86390b12 0x286642a8a191205) (w 0x2dfe42a85f116fd 0x2c025c0c071036d 0x2de459e4b0181b2 0x2a0c2b04b83890e))) (q (q (w 0x53c0a5873a9507 0x2e1e35f8436970b 0x216a5c4c14512d1 0x27c38b83eb063e) (w 0x2e2e3de86d30602 0xac5c6c30110a9 0x18dc5138548971f 0x9dc0df88ab07b2)) (q (w 0x17c435387950ad2 0x8a42b4802b171e 0x2e4629987d10f2a 0x9dc5c9cb8d0be1) (w 0x152c23c83cc972b 0x2e465c8877c88f3 0x4d409b83010301 0x1d5410780cd01fa))))) (q (q (q (q (w 0x9dc2f885d10bc2 0x57c11485690056 0x2e2c37b41818fba 0x15a401581810392) (w 0x1df45c887630f2a 0x174606681348303 0xc0419683eb10b5 0x2e2e4758b3c8bc3)) (q (w 0x2e4627e81f50a49 0x2dee2b2832d16f5 0x1ef22f0c5650bc1 0x159c1f5885b063e) (w 0x28418086d30e2e 0x6060c0877d0056 0x2e5e0c48187117d 0x12fa5ccc02b10a9))) (q (q (w 0x2a3216ac2d905aa 0xd6c27b4a8d87b6 0x2e762db857e9737 0x1f825cfc49b0e75) (w 0xc042b04ba18a5a 0x1bdc0e48b949747 0xac3ca8763013e 0x6045d04ba58efa)) (q (w 0x1e542ba8ba49743 0x2e4e5c9827a974b 0x7242ba802b026e 0x841864ba78dee) (w 0x3f43de8215063e 0x15fc0668577026a 0x15402c813f0eaa 0x266c58285db0c36)))) (q (q (q (w 0xc04369856110ea 0xac39c87d30f56 0x2e843ee815f0392 0x1d8c04f86f7174e) (w 0x2e9411182250aea 0x1f725d2c77d0f2a 0x14bc4b34ba78a5a 0x1f740af821112cf)) (q (w 0x24c25d4c02b0a5a 0x259c4d749318056 0x2e843ee815f12cf 0x6043f087630602) (w 0x1df45d28717044e 0x15d43ca4ba18f2a 0x1f425d0cba1174b 0x28438b852f1542))) (q (q (w 0x1b4c19683010fbe 0x5443ed802b1543 0x2e840c087e10efa 0x26b64d684bc9757) (w 0x1d525cfcacf173d 0x1f74066844910ae 0x1f6c2968b390aaa 0x64c5508b0f0ab2)) (q (w 0x94c14280a31226 0x1f7c2b6877d0056 0x179c1ed8a628aab 0x2c3c2978ba90fa2) (w 0x88412c87170146 0x1f7c2b683010efa 0x1d8c0c087e11742 0x28c56782028bcf))))))) (q (q (q (q (q (q (w 0x1d8c2aa85e7050a 0x2eac5d081810fc2 0x28c58789748aab 0x1df401583010ada) (w 0x15541e987df1742 0x179e1808a5a8aab 0x15642428525072a 0x1cec129850103ea)) (q (w 0x4dc0a681490da6 0x216a42bc5570fb6 0x6ba489c02b07b6 0x2a7402c87d701a2) (w 0x1fc03d80fd0b06 0x1f740af8931041e 0xe8c1f485bb0c12 0x178c2c38395074e))) (q (q (w 0x268c35c885d10b6 0xac39c87d30f56 0x7e437b86d3065a 0x96439d87170146) (w 0x15c4110825304ae 0xca03dc5570fb6 0xfa4049822b15b6 0x1942cb83a70746)) (q (w 0x1aec42e885b12ce 0x1ce43e987ab1336 0xcb438b85710056 0x1f740af85570fb6) (w 0x1cec37b810d0a5a 0x28c0df81f50da6 0x1ec1428a9b0142 0x155442b87630602)))) (q (q (q (w 0x1df40c087e11742 0x1b4c196885a8067 0x1f6c01583010ae2 0x155401983d30aae) (w 0x1df40c087e11742 0x13841ca89c68067 0x1ee1b9898c80cb 0x232c0ed8acb0a52)) (q (w 0x28aa049c7d70fb6 0x117a0c0c5610bf6 0xdce21b843b057a 0x15562668b9b09a1) (w 0xac3e883d91431 0x1df411485750602 0x15863f087df0a66 0x1df4114802b11f1))) (q (q (w 0x1f7c58788408b2f 0x215e04f8b7c8b77 0x1f7415485bb0b2e 0x1f84114802b0ac2) (w 0x2db22cbc7df0efa 0x17543698b130272 0x1eac04f871710ae 0xc0401587390fa6)) (q (w 0xaa43be82290aea 0x75c37b85610fba 0x1f843ef859703b2 0x7940f7873a8ac3) (w 0x16cc31483aa8b2f 0x12fc24e8a2c8757 0x12144d6449d897a 0x52c2fc89a7113a))))) (q (q (q (q (w 0xac0df859704ee 0x8a42ba83010066 0x16ce2b0877d0fc2 0x16cc2ddc8711615) (w 0xcc29987d107b2 0x25043ec45b38fc2 0x16ea2eac5f31166 0xac2ea8277037e)) (q (w 0x1f6c3be82290aea 0x14cc3e883d90b66 0x6022d9c7e10066 0x19620c0c575139e) (w 0x10dc1b982bd16de 0x226a2ddc41310ca 0xc0401581370d8e 0x1f842eac2290aea))) (q (q (w 0x1b1c13b46298efa 0x15d4180802b037e 0x215e3be87e10452 0x9dc0c080e70b75) (w 0x1ae42f886a71296 0x24c0668b2310aa 0x1f6431488570376 0xac3e987ab0946)) (q (w 0x1f8411485750602 0xcc2b085070efa 0x27d2049c5b30fba 0x1df40c0c5750602) (w 0x51436945618fc2 0x24c3ed85610b67 0x6344e640938f2a 0x29e44c445619396)))) (q (q (q (w 0x17c43ef86f7161e 0xc042ba88550d2a 0x18a620984d08b77 0x78c5a2861f0e75) (w 0x2b3c015852d0b76 0x292a2ddc77d0066 0x142413d885d026e 0x10dc26684490a16)) (q (w 0x55c06687d70826 0x252c0db81bb07de 0x268c35c85f1121a 0x1f6429687dd10aa) (w 0x15d4180877d0056 0x1e542dd87df0066 0x1f42285c7db0126 0x227420583db0a5e))) (q (q (w 0x1c5c11382770bf2 0x280c28d83131606 0x2e145cf84bb097a 0xac0df81e50b2e) (w 0x16ee01985750efa 0x17e61e982210ab1 0x14941ca89750d66 0x2e1451c8501096a)) (q (w 0x1f6c2ba802b026e 0x1cea25ac77d0066 0x28e4294852300f6 0x1ae44a584370892) (w 0x33406b87dd0826 0xfbc0dd87d70a5a 0x142c2dd87d9096a 0xcc3be802b0fb6)))))) (q (q (q (q (w 0x24c3ca85750602 0x1a540c2827a80f7 0x105a0c2c5750be2 0x3741c584b58a5a) (w 0x1392285c033159e 0x50409d8223173a 0x252c13d82770826 0x215435c85f1030a)) (q (w 0x1ce43e987d70896 0x15d4019819b0056 0x142c0c2c77d0fbe 0xc043ca81bf0fb2) (w 0x1ec25180930a76 0xca41b38ba689cb 0x1a542d986b31106 0x21540eb81d30ce6))) (q (q (w 0x1eac3eb81850896 0xc0401587390fa6 0x1df43ef853b0aea 0x6141f78032830b) (w 0x24c3ca84e50fb2 0x4c2c0418580f6 0x12941758437086a 0x58c104847f0906)) (q (w 0x298405c86910aaa 0x9ec13b8a530282 0x17c432f890d1296 0x104c42a89a30d72) (w 0x14b429787dd0fa2 0x1ce43e987ab0fae 0x141c29d85750056 0x1bdc0df87d90efa)))) (q (q (q (w 0xcc2cb810d03e2 0xd9e20b80bc85d7 0xcc17580dd0a5a 0x11bc16b852485d7) (w 0x28ea272ca390a02 0x161442e89750646 0x28f4294815d072a 0x1134227810d099a)) (q (w 0x10dc39d84e10892 0x6ec06680d71396 0x128c39c87d30f56 0x268c48687dd0066) (w 0xac3eb86b91296 0x304272450b8efa 0x14b43ee84130a16 0x128c18080330fae))) (w 0x6143ec82eb07de 0x15d4180803300f6 0x3dc0930f2a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14429921343),(5,1026919682631073939),(6,1196048),(10,15532473782929555783687),(13,16617053857904990317674203731435069449),(18,15237343894348004163595),(19,16616688715103144019930474951534026758),(20,85837127803408787347546131),(21,516155),(22,1085497266260213936),(23,386607293668238145668766643469147292467217),(25,117660227911766),(31,916177787583101432530488442964),(40,1135044011469701289),(50,1121528813869506649),(56,12416393279),(61,117660630597718),(74,13651113095330943262770),(75,25942769225122153660684405521167855167062856146970),(76,247604330274300416515931127814),(88,1368210),(89,1400978),(90,1466514),(91,1859730),(92,14905419600110310195234),(93,1417362),(94,127008761364646),(101,194620672491619),(105,2434149150677748454006948261855266),(106,1324114368224616454),(111,126456052383911),(129,1342104577746755594),(130,1342130966965354539),(131,262473513392650549699564290058),(133,12483657899),(136,30225912776728252397215784),(139,9150404751430072582169),(149,4464634533976249663513),(163,277328793864097631546246447120),(172,11585118260682304167978),(178,2028384577732141402395546015252498),(185,138553096110173),(186,1089973376486105234),(192,68723839295536),(197,1085495068981780656),(211,1135040155125456974),(214,5111736709112615321188628100038700),(220,101167352037427),(234,36574175471425633116168209),(237,1121530463808970936),(246,102816552026166),(266,38689094494809606832078874),(278,12281339943),(292,7707845546062093411765189583134806),(302,38690090808160015769862200),(303,9150675058121249792105),(304,16913465473),(305,76171218835662161023672476),(306,9150125549145977184319),(307,134704671678677),(309,36573843321928873058443281),(310,1751935443647545398),(314,11806479192865622130736),(328,14794739153262386675778),(335,1035926881885814886),(338,8486529200736387342438),(340,9298249001915302977622),(342,247614002861602096447494873094),(343,2069053393575331976329668780900358),(355,13355924648408021327914),(359,31133086873890827478229014),(361,136903225057464),(362,132504641470601),(367,34155954829757059619610646),(368,1116991675178483832),(374,12175256455500821782538),(375,9298249005219811262650),(382,114852675792881974466011165),(383,1630361895557636173),(384,95),(385,869296445190447224),(389,26599578134329822517215302),(409,104576031423285595711594522),(410,118209782366271),(413,3936251688831021646868733900778557884997058589),(415,132505111232617),(417,12470404365078758055954),(418,282280555275775397087943393307),(423,1966161),(433,2535600816102142132265419658395682),(435,133056410861734),(441,891425031574052344718489354278),(450,12618090910408166268950),(453,9150666051479267508390),(469,2434136767347830231678982132613144),(470,1035929631336038570),(471,118211795427475),(475,1121521666105114777),(476,125359158403281),(478,12349530281),(502,2515266406971510306941989988876316),(503,15503655095),(504,136904768422005),(505,1139536064882999453),(506,114852675792886373922201692),(514,623996742093045888653330841768),(519,1089939837421527146),(520,25577393810342749760629556947743772732714110763015),(522,1121530463741477047),(523,1982691),(524,38689574254288856049901585),(525,136355079839911),(542,1049465722005487786),(543,128106460790951),(553,13208413748962376736809),(554,1135012665455501376),(555,111829918476942290041921591),(557,2271889873848535090615370251567138),(558,13282196222757367775272),(559,13282196226605859799080),(567,1080992019110232232),(568,4612208484366902853661),(569,9298276032309361516649),(570,4650209049288385189583074884517069763633700946),(572,517286689427102108695301729244003095109658),(585,2271899778577775247328590166507581),(586,4103505916690493054526937070523963172245274690),(587,13429788193594314162220),(590,75264524628591471362441389),(591,138554573168812),(592,138554371571884),(601,9187577559523492823249),(602,2072803),(620,134704335896755),(626,626472924366146514227314466984),(633,13724918087124272185396),(634,15053106169082238533698),(635,13724936103172250435636),(641,1117027414004367540),(642,1135041812513841332),(659,1121523865060548665),(661,1121523865061097589),(680,8412584596256037666984),(682,921139219441970303187357696050),(683,139104932995265),(685,15369437304),(687,1585333595462426649),(688,5111783787408652626005323712716967),(699,14351864145614343323654),(700,37783212016548400826384464),(701,14499438098204019736582),(702,14647012050793696149510),(703,14315123789751604543522),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,3449143),(708,11806479223652350410805),(709,1932114615195107408),(710,3547451),(711,316950433269082905973854011442),(712,14499591230488700059682),(713,14647165183078376472610),(714,34155069318474330930356241),(716,119853008789520),(717,3547409),(718,3186967),(719,3514649),(720,3547417),(721,3186971),(723,100949253964441708053258310),(724,3318043),(726,3514653),(727,3547421),(728,14794739135668052885538),(729,963832448436150321),(730,3187043),(731,3186983),(732,247605539200120032794440384522),(734,3252597),(736,14647165200672710262850),(738,19949416044135956002979846),(739,3350827),(740,1103507267192979656),(741,7342512083313423121744144143638577),(742,18582342366498421890572724843370519975576434993427417890308121),(743,16617053857906804222975521130776256530),(744,11812552743),(746,97315168198715),(749,3547447),(750,11548112178695171801122),(752,563012079989268497),(753,3416379),(755,508966137426739217),(756,14020088512500852293692),(757,11695686131284848214050),(758,14942313105852063088706),(759,15436234854),(763,1085473625686335657),(764,1139544861981777981),(765,3547457),(766,16241541234),(767,106115422945453),(768,16107323504),(769,10470178844),(770,16644194424),(771,1196138),(772,15052993570294320398402),(773,1878064824006098994),(774,508957341333971018),(777,3023183),(780,3481935),(781,3514703),(782,3187027),(783,1139547061341700269),(784,3383639),(785,316947410142773538019747749910),(787,3514711),(788,13651108587333000773682),(789,3383643),(790,3416411),(791,3039579),(792,1135040155125456912),(793,3514715),(794,4722875441310490812478),(795,68725584363582),(800,4612172455569883889693),(801,100949254004974105169363023),(803,2842959),(804,13651113095330339184727),(805,4464634533977927442488),(807,2941263),(808,3481959),(814,3383659),(815,3416427),(817,8486321992267675230262),(824,623996742093014362358575358152),(826,13651153631026661179442),(827,138548934844507),(828,119857035821084),(829,94905288935628472513347613),(831,309521584070495362819591184401),(832,3948017612972643311633),(833,35063092006408789468790858),(837,2535600817008984084450777093382206),(841,96718788228421268221132829),(843,40047334286576546864083219272323219481),(844,37783396497475194570645529),(845,190773858123838),(849,38689574245281106435366974),(850,1085489020191482032),(852,1715941833081323608),(853,34714767393885933500583382057903757640672481845282),(856,2535600816706752625042968336105510),(857,4722789856972907184176),(858,626472622171585122908373622984),(859,37783396492988639789695036),(860,230906032537662),(861,233105055793214),(862,316947410474810426097557692478),(863,2454431560583041301546289728946210),(867,176480206962750),(885,10201743384),(901,316950433158366405036788400176),(917,12215009334),(919,12483444794),(921,12886097984),(923,1196110),(925,963869287847886934),(927,14630928474),(930,599232500292496182946831130682),(932,1135039612819472588),(934,123617277192009961460531234),(936,9187573055923462799573),(938,11437499272096421175334),(940,1135006073687965820),(1044,76171477310752275358351477),(1045,1504246261309063238),(1046,196819561537603),(1047,196819561537571),(1048,9298280542513911234761),(1049,118761685925959),(1050,3383655),(1051,1117019161626460249),(1052,8486186887577791701081),(1053,4612109392530649776157),(1054,1117024659184681049),(1055,3449209),(1056,309521584070535900716010537016),(1057,316949224343213728106862280752),(1058,8043325401174595018807),(1059,36574286196931021798645777),(1060,36574175471425633317494801),(1061,963875885588070463),(1062,1657386792527921231),(1063,124806650757288),(1064,38690090862203211029807160),(1065,13872496542763753201752),(1066,227057741840446),(1068,38690090862203211029659704),(1069,576512435524599870),(1070,576512435256164414),(1071,131956831207505),(1072,120411020517523),(1073,2028448957264014187371642338213922),(1074,316947410622438425180156444710),(1075,38690090808160015501213752),(1076,36574286196931022201487422),(1077,15200693644017212915768),(1078,981851245260513335),(1079,37783101309060161110409278),(1080,133603012305043),(1081,1080983767806247005),(1082,235304079048766),(1083,8929251051358054056050),(1084,1585329197550338065),(1085,102266795728959),(1086,38690090763108074564018224),(1087,4722762847470978908182),(1088,911162559004888571988586995760),(1089,1020099166546584232057572409392),(1090,11437526296992653131814),(1091,38689094508322055585660957),(1092,132506722082992),(1093,14430118089),(1094,15436751047),(1095,1121528814205984944),(1096,127558852821175),(1097,1121523864993988761),(1098,316950433453550339013965709372),(1099,14362493014),(1100,16912629884),(1101,11806492703664571375664),(1102,3514721),(1103,2892123),(1104,105565599572026),(1105,119859653386330),(1106,9150666051479267631272),(1107,3449175),(1108,4722848418062922276926),(1109,9150548936445525671993),(1110,15503646898),(1111,1117010367546597430),(1112,2892119),(1113,3416445),(1114,1121530462063755417),(1115,1135013221050491004),(1116,14315123807345938333762),(1117,1499282),(1118,105565330718783),(1119,132504104698040),(1120,3394597274164025352214),(1121,3383631),(1122,2892111),(1123,396360202616037393),(1124,1139547611231748312),(1126,16644571265),(1127,136351656714294),(1128,1049444828667314345),(1129,118211594346663),(1130,8929260079443331440723),(1131,1134992872366907451),(1132,8486340029205837258813),(1133,864793938631483456),(1134,13208413754460270542886),(1135,1693419988129865753),(1136,74962293209726508034556072),(1137,16644964481),(1138,16711983288),(1139,102816686727315),(1140,132505715417264),(1141,3481969),(1142,1116994424628682904),(1143,3449203),(1144,3383667),(1145,136123914015001898205888760669593382567946),(1146,9298244482376448442537),(1147,1135039609061081193),(1148,37783211921949166332772408),(1149,1085473625619234989),(1150,20106926480521241346459497879342301232),(1151,9150454357005060964520),(1152,2535600817008984079946625629782072),(1153,15200693613227263098936),(1154,2028448957264014187361744988487686),(1155,12322888963682485272655),(1156,113643749955256794804297784),(1157,1558314196654440474),(1158,3416435),(1159,299616552599050415966396022834),(1160,1612380482732572742),(1161,4722789871267766296605),(1162,1116976274834137143),(1163,15638126793),(1164,14429134919),(1165,113643749973274493660758072),(1166,1878064273109434418),(1167,1121528813870399654),(1168,132502963167313),(1169,119852807749660),(1170,13651108582383788974135),(1171,14020102025498824900637),(1172,13023977843318680387640),(1173,36574175471424535953604625),(1174,1117027414004408500),(1175,3481963),(1176,11585073225236054728730),(1177,114852675792886373922201660),(1178,8412557571359201657000),(1179,4612109392530448465962),(1180,132505110683753),(1181,132506722107441),(1182,1085494518957547718),(1183,864791194482761756),(1184,14020088508102268911676),(1185,9150449786876590481433),(1186,1135026965079121974),(1187,15436800210),(1188,13577366650333239574576),(1189,3449191),(1190,7084252354570109820987),(1191,3357703783266551832602),(1192,4192714342501109059612010883309064809450373186),(1193,12282282035),(1194,76171514204266814009647305),(1195,1026919682631073959),(1196,1035933475129811008),(1197,136904768684149),(1198,136903694680169),(1199,75264635363109006095352008),(1200,1914089222441615402),(1201,3122240455364105195389349438561857214248787978),(1202,9298280542513307254996),(1204,111225898279992691517685777),(1205,16913006721),(1206,3023201),(1207,136905573990569),(1208,101167352160403),(1209,37783396492988639521259576),(1210,576512435524665406),(1211,145657470096019569166547312004427082432546),(1212,562999986703908926),(1213,2028466290842674116885172300431366),(1214,7505387856700126030729720984199195),(1215,1085497268139204777),(1216,37783396492988639521243165),(1217,13356005721448725102666),(1218,1121528813870252208),(1219,1878060425422848074),(1220,7626978365443625745080110658600985),(1221,32342381650910976496230442),(1222,8892375597952793968813),(1223,9298249016208954138736),(1224,38689020824942297481789462),(1225,38689094629935190389702730),(1226,4722780864069048614938),(1227,287236849347507371761057022026),(1228,1657386792527913033),(1229,38689094494807957900247062),(1230,1085494518957400233),(1231,12987084355170590122057),(1232,846779546565165203),(1233,228707009282110),(1234,4722929484506019119133),(1236,38690238436163497690366014),(1237,38690238436155800974508092),(1239,4722789854223926706202),(1240,1121530462130856089),(1241,136355750281306),(1242,1035946675981140168),(1243,1121523865061089449),(1244,3357667750071486357530),(1245,12323244748053315977270),(1246,13208413754460270772294),(1247,127008962789590),(1248,1121523315976634537),(1249,1044962122311065769),(1250,1044962122311319752),(1251,1121530463808970968),(1252,133602945056915),(1254,5111783787408652626005323712725159),(1256,12322888963682015502343),(1257,4464634540575400067152),(1258,8486466149785069477952),(1259,1121530461929537689),(1260,9150566931049000927325),(1261,1121528814205984976),(1262,1612380482799722594),(1263,12323397936961301381199),(1264,139101174431917),(1265,2170475350252355925755882562535503),(1266,309519165923762277076787503121),(1267,1540278906819895321),(1268,1666466560019808338),(1269,284758853980834210783664201807),(1270,2535581007851665260734022372622370),(1271,13577366650333239771215),(1272,9187564043226314358984),(1273,940909693458729988909940834361),(1275,14430126151),(1276,128457260727661745998151750),(1277,118761684885575),(1278,132506990739537),(1279,1085494518957662409),(1280,132506990485703),(1281,132506990485680),(1282,128108541165735),(1283,12322848430735546228806),(1284,193521630511183),(1285,14497275975),(1286,13318999609771288756258),(1287,1094480274849579072),(1288,114852565094406983399596124),(1289,127008761258150),(1290,1085481871217631337),(1291,105565600006207),(1293,13577380167729594302541),(1294,9298249005219811246266),(1295,1135039612752437449),(1296,9150404784419448447030),(1297,4612172458869559615517),(1298,1089973376687325330),(1299,136901546647641),(1300,136905572950073),(1303,1121521666105204940),(1304,1044962122311344342),(1305,96718788498638895332155448),(1306,1441220604597854256),(1307,100616454479923),(1308,1139547610493149365),(1310,38689906390261073732845630),(1311,316947713149059253364725530686),(1312,127008761233513),(1313,102816619479187),(1314,1135041812513849533),(1315,193521630543951),(1316,119305400967230),(1318,103367400792108542938767439),(1319,132506990280785),(1320,1035946675981058131),(1321,11806492703664504217625),(1322,13208765036330985783399),(1323,921139219441970303187357958226),(1324,1585329197415915537),(1325,4169450601101067157521),(1326,6863008549519725232191),(1327,14430027859),(1328,123616834470152191827386402),(1330,7464543302034975121872213387386988),(1331,297140974714950986839901093940),(1332,133605160050835),(1333,1135039612819472587),(1334,508966138500808783),(1335,13208332681419164295238),(1336,13355924648406880313355),(1337,1089990971155439762),(1338,84628054112583101765001223),(1339,316949224232488240312916361272),(1341,13023977838920633810992),(1342,38689795660254836148273169),(1343,12618090910408166268998),(1344,1139547609419415733),(1345,38689094494810157191872538),(1346,1121523865061171369),(1347,13761568335255637671942),(1348,106115220611121),(1349,1135041812513890484),(1350,12765570287405265018909),(1351,819754099772031030),(1352,13651153631026661310546),(1353,100060994592822),(1354,139104396050625),(1355,1441187619047702584),(1356,102266393952422),(1357,136902151209129),(1358,127005405561001),(1359,1085497266528559277),(1361,8043645175991202480190),(1362,12953510057),(1363,12987084357369613451293),(1364,1135033558256771143),(1365,14027415752),(1366,126458535796883),(1367,13577366650333306880080),(1368,183626025787466),(1369,132502762340498),(1370,1026919682899542184),(1371,13208386729564038815782),(1372,981886985562701887),(1373,1562800753113423946),(1374,74960522106096258035064984),(1375,837768498281513018),(1376,15504023766),(1377,864790096045736000),(1378,133606099574931),(1379,1035927981665894568),(1380,105565666361408),(1381,1135039612819210412),(1382,103916399624358),(1383,12483764393),(1384,8043645166094993940544),(1385,113643749955257346237980728),(1386,1116978479696125980),(1387,38690090862203211298308152),(1388,131953609809974),(1390,15680295474736128458800),(1391,139101106339898),(1392,1117012564556595289),(1393,3948013102774872154129),(1394,981890284097585215),(1395,837769592423800895),(1396,981886983817650234),(1397,837755298839748666),(1398,1117020816129319080),(1399,127558852501670),(1400,1135012671428460607),(1401,1026919683100868776),(1402,105565330595856),(1403,14295900360),(1404,111225898316026438285582384),(1405,9335174027362191507637),(1406,104576031423286146071388186),(1407,126458334470344),(1408,136904701657257),(1409,9335151509361906786461),(1410,423374102792110105),(1411,9150422813659485626426),(1412,83569997979735),(1413,12349530258),(1414,136349643120727),(1415,136353804386393),(1416,1089987120784113843),(1418,1134975281925840971),(1419,117657945448526),(1420,1049465171511795922),(1421,1670892643272114214),(1422,1089954680358510679),(1423,118761685713079),(1424,423388948413816894),(1425,563001634830377008),(1426,837770147817423017),(1427,9187564045974489211056),(1428,1139516820879220912),(1429,13023964328121953026096),(1430,16912449617),(1431,10469646364),(1432,18777373889419200718953653516160606242),(1433,4722911470107778277438),(1434,15906324651),(1435,120960977551443),(1436,130304611582118),(1437,869298094457921712),(1438,1909594969065898043),(1439,76171514217785310546690228),(1440,12885565504),(1441,127008761364663),(1442,133056410861751),(1443,93695994050526330485137430),(1444,126458267099199),(1445,16175112368),(1446,1121521114201645228),(1447,810742502202212376),(1448,98967590600810),(1449,1026919682631098536),(1450,98967590600782),(1451,8486484121854260568154),(1452,544987238133006398),(1453,284754622187009191975177347097),(1454,6862873409089941520442),(1455,119857237606493),(1456,544987237864570942),(1457,1000293334991506301463919132706),(1458,16711983320),(1459,100953791863483841072726095),(1460,12550865079),(1461,309519165923775795572653817873),(1463,14942425704639981224002),(1464,11806461178467314008089),(1465,19940793260981850140194676532354359330),(1466,67964488917103644906019612288522453026),(1467,1324114368224616471),(1468,1914089222441812010),(1469,12987070839973661597713),(1471,11693407059935414355999469627945401826675408568354),(1472,100617260572735),(1473,37783101309056862575353898),(1475,487304456093550977346198510397108112375842),(1476,111225898279992691517825041),(1477,1661896989560520763),(1478,27717009470),(1479,27717009467),(1480,1121529912375124149),(1481,576496490592534576),(1482,576496490592567352),(1483,132504104640691),(1484,227057741840443),(1486,10884029392041627942946),(1489,28992077886),(1490,117660630130774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125a049c0f91385 0x1a442aa418585ee 0x268c32f848285d7 0x2a8c3d3450b8826) (w 0x16ee1ec87ee8b2f 0x52c40e4857904e 0x47e08f809c9197 0xe26143828b0711)) (q (w 0x9ea4b3c46d097d 0x26b60e389a7827e 0x1522121c5eb0485 0x48c44745eb87b2) (w 0xb6400e49c3824e 0x273e18f86da9397 0x1024196839b103d 0xcec52c49f58816))) (q (q (w 0x11a4222433b87d6 0x286618f87be888b 0x28ae204840d07b2 0x1bb24d5c3d91355) (w 0x1bc208bc915022e 0x1b524a1c9151286 0x200443b4a2d863e 0x291c4b6884c90ef)) (q (w 0xc7453d8a469477 0x20841ec87ea9497 0x1b941ec86d494c7 0x29ee2bb866894f3) (w 0xf961f483e50c11 0x1c52550c1d70e99 0x6ea551c7bf0106 0x108428840db81b6)))) (q (q (q (w 0x11842944adb884a 0x152417d84929627 0xbcc1e644938a8a 0xf5c4d1885b0c5a) (w 0x2df63a684f496db 0x27f25c2c0f30375 0x5ac0db49fd8892 0x299a5cfc1e31737)) (q (w 0x57c4d74a678582 0x15f42d280889743 0x7dc27e85248113 0x1696153843a8afb) (w 0x2e9e3e384870f91 0x2ea63b081cb0f99 0x2eae54781cb05c1 0x18025d6c00b0c05))) (q (q (w 0xcf42684baf8016 0x15d44434bb182be 0x1cf43d68862910f 0x1ed44314bb38fc6) (w 0x2b2a5dac74b0ff6 0x1fa25dbc4bb024e 0x16025dcc81b07b2 0x77a5ddc085010e)) (q (w 0x13f429141df8bba 0x2ef61ed87108bbb 0x206c40a85571031 0x20545698818977f) (w 0x2b4c3c64bc19016 0xb82569c7850f12 0x20825e1c25704a6 0xa125e2c5710ace))))) (q (q (q (q (w 0x2c39f415382a6 0x2f26196885c978f 0x20325d7c7fd175d 0xea43e64bcb854e) (w 0x1f945e34bcd8dea 0x2f3e1d4878c978f 0xc7c37183a90d81 0x2f46204840b179a)) (q (w 0x209a5e9c1e51501 0x1bba5eac7090752 0xfac3924bcf979e 0x1c541f587ce97af) (w 0x10241ec8b2c97b3 0xfac3904bdb881a 0xf645ea4bdd9042 0xe743f04bdf97a2))) (q (q (w 0x2f5c4134be18e12 0x2f6e5ef8bda97af 0x21da5efc39d0dfd 0x2e9c2a54be392e6) (w 0xaa42a44be58f9e 0x2bca5f3c7e10fbe 0xd944a84be98ab6 0x1fc45708a2a92a3)) (q (w 0x2fae5e88bdb14f2 0x2f8e3ac8be305c1 0x2fb63e5831f0dc1 0xefc1b8829905dd) (w 0x1141c9838f0596 0x2072177ca25037a 0x297a1b8c82112e6 0x18c44294a5f853a)))) (q (q (q (w 0x2fbe371885f0dbe 0x54a5f8c1e701b5 0xb2c1df415384ae 0x219a165c38f0726) (w 0x212436543bf8896 0x21263c687850f12 0x140a5f9caeb0efd 0x2b2a133c92d04ce)) (q (w 0x2fc0aa846588ca 0xc8c194895097eb 0x2d844ba88690d2a 0xe3a4a8c44b10aa) (w 0x6ea26ec1b709ba 0x26624e6c8e5139a 0x177c2d882910922 0x219c27684ef03ba))) (q (q (w 0x112c50d869510a6 0x2520eec8550ce6 0x13b640e8815131e 0x24ca207c487081d) (w 0x204c407880b09c6 0xcb44a445df901a 0x2fde24389a89267 0x2eb25fcc0f70885)) (q (w 0xcb45ee4bad8e36 0x1a544ba885d17de 0x17843f04bdd90aa 0xe6c36987db0e2e) (w 0x1e22f0c50717ba 0xfac597436f86de 0xe743ed4bfb965a 0xcb43904bfd8e06)))))) (q (q (q (q (q (w 0x25043f54bff8d86 0x2c2658487d89803 0x300e377839d0ef9 0x2f263728bc91041) (w 0x3016373839d0e2d 0x25d442e83eb17fd 0x138c4344bc99792 0x212642486ee980f)) (q (w 0x2f5c189833f0a2d 0x21544ba885d0d2a 0x1c3c2718698867f 0x1bbc3c7878b0f1a) (w 0x20a409546998056 0x842095cb4f05c2 0xac10942118056 0x83e015820e8427))) (q (q (w 0x19ea136c02b04d9 0x1fd4152467b8056 0x10062008906854b 0x2e222d3c3ff0b4d) (w 0xfdc54645738ae6 0x286e2b28a1a920f 0x249a1fdc3fb133d 0x15ac57c49278ace)) (q (w 0x2a361fb8b7a933f 0x23824d6c2691359 0xa5c4aa48e19696 0x34e21080d2852f) (w 0x8522dcc0ab0b71 0x15b442842158056 0x25562b88a7c90a3 0x2d6a1fec3fd16cd)))) (q (q (q (w 0x9a443e4a7d87f2 0x1276063849c90fb 0x2a0a4d5c5671355 0xfe44fa4a838056) (w 0x188e1fb862287f3 0x17322b0c8e50ac1 0xac5a345cd8056 0xfee2b683fa93eb)) (q (w 0x2bf22f5c5670bd5 0xb4414b43ff87fe 0x292e2b88a4a852f 0x1c2a43ec56f10f9) (w 0xfdc4d5470b8aca 0x18144c0889887ef 0xc324c0c5fd0c06 0xc7c20049ab863e))) (q (q (w 0x2bde14a8af695f3 0x20a45d68487124d 0x2bf65a88baf0eb2 0x13b640f84ed1019) (w 0x1b725a3c32d17dd 0x12c4256832d090e 0x1edc53f87aa96b7 0xf6c3614b67850e)) (q (w 0x4845a94b7b8daa 0x2ffc19685989713 0x16664ba885d10e6 0x2fbe3c48a5b0d95) (w 0x17324aac44b12a9 0x18e4310862b11e2 0x1bbc3bf8bf30abe 0x1e143c5872d0f1a))))) (q (q (q (q (w 0xac3c3877d0ef2 0x126c25e45cd961e 0x2bb40f38b849813 0x6dc5888946970b) (w 0x18b448684749623 0x302e153877a88eb 0x1c9a583cb070ef9 0x23ac4cf4c0d8106)) (q (w 0x1dfc1f0870e981f 0x2d3c1cf873a9823 0x6fc0f082e117c6 0x2d3e15387e6873f) (w 0x267a5f1c387070a 0xe243d54c13890e 0x2c05880bc8713 0x1c7404187e6982b))) (q (q (w 0x3340dc858e982f 0x1ac427184870826 0x6ce10b81b28373 0x1cfc39b86810c0d) (w 0x173409789a1001a 0x2f7405180a10336 0x28c58780a102e6 0x2d60b780b4842f)) (q (w 0xe7a2c7c109043e 0x2f72095c1bf0256 0xa14095858f0b9a 0x2a940cd82171676) (w 0x28c58780a102e6 0xfe41968b2a8257 0x209c40f88190dc6 0x121c3c442178fbe)))) (q (q (q (w 0xe7e5f787870f1e 0x24ac40984e3101d 0xfe63258631131e 0x145c23984e304bd) (w 0xcb431e8851107e 0x29e4531851790f2 0x14dc1cf43f987f2 0x4dc2f0802b073f)) (q (w 0xe7a2e6cb0f0142 0x15e21cfc285026e 0x121c22583eb065a 0x1f643eb87170da6) (w 0xe6c15487e10fb6 0x17821cfc0a5073e 0x1734052839f0056 0x2c321cfc2850256))) (q (q (w 0x121c5eb8a5b014a 0x207c40c86e3042e 0x4dc1cf87df104e 0x14dc4244217850a) (w 0x1a545a3439f8056 0x215442e83710af3 0x2c3c0df839f06e3 0x15e442e439f83d2)) (q (w 0x14dc3c6802b1732 0x7a4587839f103e 0x105c452812b042e 0x2554365412b954a) (w 0x85e01587890f0a 0x85c1cfc39b0ef9 0x11c42f045798056 0x91c5d688290eb2))))))) (q (q (q (q (q (q (w 0x11c65878221048a 0x1cb4365833b0e1d 0x1e2c3c487810ef2 0x11c42f0802b0f1e) (w 0x121c320433b961e 0x207c40c872517ba 0x28c587833b104e 0x144a19dc2210142)) (q (w 0xfbc19d44718d56 0x4ae095827f154a 0x48409a81b1043d 0x7844708b4b156a) (w 0x4ac2fb88bf02a2 0x28434c833e8677 0x22fc0a881bf161e 0x2d1409580a30676))) (q (q (w 0x35c0d981348677 0xa0413f8b4b0aa2 0x23820d9c33b0256 0x19043874405880a) (w 0x10122e6c02b0f1e 0xa042f0c8e1024e 0xcec13f81b304c6 0x9fc1f780a10256)) (q (w 0xb5400e412b8676 0xb5642f885c8367 0x1e3c2438a6d0ef5 0x112c01587870f12) (w 0x1e343c48785160e 0xcee09585350056 0xcec58780a11791 0x17de1cd87e08677)))) (q (q (q (w 0x6f219dc0a30675 0xfbc0f388a509b6 0x4ac19d84db81ba 0x1a664a888128677) (w 0x1ac631b85330fd5 0x54445f82630bc1 0x1df60158ae88bc3 0x5443be8b0f067d)) (q (w 0x2a6219fc5e1037e 0x2b2c202877d81e6 0x14cc050833e9257 0xcfe095833b0a6a) (w 0x1e324aac9c91565 0x2554085425d84ba 0x14d40a880dd026a 0xcfe095833b067e))) (q (q (w 0x22fc2f082551255 0x7a41f7853502a2 0x4ae095833b067e 0x20d419dc9dd0369) (w 0xab219fc67302ae 0x2c2a156c4370026 0x178619a800902de 0x6ec0b380d715f9)) (q (w 0x2bf20b3c5ff036e 0x7840f3827f0b1e 0x215435380a102ce 0x2eba0b3c12b0bc2) (w 0x4dc1528b511826 0x59a13fc149029a 0x2e2c13f41678a6a 0x53455f88b7175e))))) (q (q (q (q (w 0xcfc4cf427f8292 0x104c225848711fa 0x1e243c3878509c6 0xcfe015878f0f16) (w 0x2d6a16ac83705a9 0x215433982d50896 0x204c2398ab68b1f 0x3342c788251036)) (q (w 0x55c0b484ed144a 0x268c486827f026e 0x6dc0b386b91296 0xcfe0b38137067e) (w 0x14e430783c105d9 0x3fc080844f0b26 0x24bc256847d064e 0x2dac0bb8b830ce6))) (q (q (w 0xac59e84870e16 0xb8437184131732 0x207c408878d1032 0x208c3a98803104e) (w 0x4dc0a68149067e 0x6e43c2432782ce 0xac3c587890f0e 0x1144fb84388373)) (q (w 0x6240dd8175019a 0x252c22581b7067f 0x163e11081b90d72 0x6d41ac80cd170d) (w 0x104c0ab815d147a 0x1adc2a3848b091a 0x263c40a84ed0f12 0x163c40e874b0f6a)))) (q (q (q (w 0x1a9c486894b0bbe 0x6e442a89a30d72 0xcfc19d41b98442 0x104c01586b91296) (w 0x206c40984730f1e 0x218a19dc8251042 0x33421b844f089a 0x13a417f80ff0376)) (q (w 0x151c2a5847f09d6 0x104c3538651125e 0x20645cc8b3d090e 0x200c40f88110f1a) (w 0x6e441187530f72 0x59c14282210676 0x28c19341b98256 0x59c13f41b98372))) (q (q (w 0x6e418181b903c2 0x38c01185b88607 0x10dc23e847f133e 0x5ec41a865d11d6) (w 0x2b4c48786950d3a 0x121c2098901021a 0x1e1455f84e30896 0x1e2c3c487810f0e)) (q (w 0x1c12011c02b0f1e 0x144c1b884e30752 0x26f20bdc8550d2a 0x209440d84131416) (w 0x7a4095844b02f6 0xdc41ca86b91296 0x59c0f081e70046 0x20dc41e81b9037e)))))) (q (q (q (q (q (w 0x6fc0b3802306e2 0x6e40f381e903c2 0x1874275803e8047 0xbfc5b788b90172) (w 0x2a3419683a310b6 0x113c22686e310f2 0x104c40187b90ea6 0x24bc5cc8639021a)) (q (w 0xac4d1890d167a 0x5ec2e8843682f7 0x1944497847f01fa 0xb8459e84870826) (w 0x2044383878d1032 0x8c4118827103e 0x7840f481e70606 0x59c09583790372))) (q (q (w 0x1bbc1d485cc8047 0x14cc608417b8056 0x9540bd41b98a96 0xa1411083bd157e) (w 0x1e3c3c3848704fe 0xcd20bdc1670056 0x4ac011817b02d6 0xfac196858a82d7)) (q (w 0x1c3c0dc86cb0d5e 0x9fc14280a50442 0x1e1c243816b173e 0x8c0b3802b0f1e) (w 0x8840b9894082d7 0x6e61968a7882f7 0xa1429980a102f5 0x5ee243899f026e)))) (q (q (q (w 0x28c4038bd512a1 0x112c35c894b105a 0xea44d241e78986 0x9fc051870084ff) (w 0x1b741d4887884ff 0x9fc38f80a50e02 0x19cc35381e702f6 0x8c0b588550c72)) (q (w 0x5ee5cd82a482d7 0x250429983d90fcd 0x1a9c0bd82850442 0x1e14405802b10aa) (w 0x8c0b3816b1026 0x26941ca84dc82d7 0x1e2401588210256 0x20f4358417b8e42))) (q (q (w 0xac0bd80a503cf 0x59c0b588210f12 0x6fc424416b8046 0x59c0b581e902f7) (w 0x5cc17e8ad484ff 0x1a9c29984870142 0x9fc0158855077e 0x5ac0f481bf0046)) (q (w 0xac1d483be84ff 0x59c13f87870e02 0x9fe0b581e9037e 0x1e3c0158bd5077d) (w 0x7a40df816704fe 0xac16a427f82d6 0x7a40b3827f0f0a 0x79c410427f82d6))))) (q (q (q (q (w 0x7a413f87890056 0x5ae011816702d6 0x1b8c4138a8d1365 0x1e3401588550c72) (w 0x59c011816b103e 0xea419689d28047 0x1bbc36584e30896 0xa120b3c78b0f0a)) (q (w 0x22920b5c2550292 0x8c0f3c41717e2 0xcba011c02309b6 0x2e1425f88891116) (w 0x956095802302a2 0x2ad4084895505dd 0x2fc41f781e103d2 0x2d2c12a80dd026a))) (q (q (w 0x8e095802302a2 0x15e43c6412b8a62 0x14bc2cc41e18056 0x2afc09b8b2884ab) (w 0x2c3c12a802b03c2 0x8c05089e10146 0x15fa13fc12b154a 0x1b2c09e814303aa)) (q (w 0x1e0439687850dde 0x9b40f0878d0f12 0x95401141d58056 0x75458781e18142) (w 0x9bc095827f03d2 0x53459241d58336 0x1cec1cd82e084ab 0x207c1cd87da84db)))) (q (q (q (w 0xa9646386ca84ff 0x85a16ac39f0f19 0x5ec4f042ef826e 0x7a44f0417b957e) (w 0xbbc5948abf02f6 0x2a94011802b0f1a 0xf6c3f7417b8256 0x5ee0bd81e085df)) (q (w 0xcc40668b1b09a1 0x6dc1c781bb02ae 0x1bbc209844b03d2 0x7863c587850f0e) (w 0xe443828a550e01 0x33446e43038146 0x112c1814327853a 0x1ae44a583a9072a))) (q (q (w 0x14bc3f343038056 0x29442f871d1226 0xea40f08303106e 0x8c0ea817b072a) (w 0xfa414841e18256 0xe9c52b885b0d1a 0x1c1c198832d0746 0x28c1c786e30e4a)) (q (w 0x200c3dc83950142 0x10ea181c9a3121a 0xcc414e84d1045a 0xc0a116c38f0722) (w 0x20643c684130056 0x14ec0f088111046 0x5ec01181d50256 0x291c44f83fe83c3)))))))) (q (q (q (q (q (q (q (w 0x782181c08307b6 0x20720f0c0230a5a 0xa7406688650a5a 0xac0f483910376) (w 0x203440a8789107a 0x4ac0bd81e1072a 0x2ada095c02303aa 0x2a9455a417b819a)) (q (w 0x54430f8b4b1652 0x79a095c0230256 0x756011812b0a5a 0x6f40228af70595) (w 0x302405d81e90566 0x2ca455a84470376 0x10a4231815101ba 0x14b454a8bf1082e))) (q (q (w 0x8e011812b03aa 0x1e22095c4130459 0x1e340b3c78f02ce 0x1e14603878a83ab) (w 0x246a0f0c78f0f12 0x20f434a87050896 0x21541d4883717aa 0xc7420041e786e2)) (q (w 0x1ccc0ec86ea83d3 0x1e9c60387a28567 0x1c12165c79d0f42 0x1c0c38486ff180e) (w 0xfe219dc2cb03b2 0x14dc58780230566 0x1c242f48704867f 0x263a1cfc1d904e2)))) (q (q (q (w 0xd3c42886310a2e 0x2c3c19f88e7037e 0x18041598516867f 0xace0118b0f001a) (w 0xfe647381bf06e1 0xace19f8b0f0566 0x1bfc38284e310a5 0xcfe34a87030e12)) (q (w 0x756159802b03a9 0x79c42a81d9067d 0x2c3c0ea82cb161e 0xace29a81d58046) (w 0xf6419fc5330efd 0x1bbc0ec844b04ba 0x1ddc3c787890f0a 0x1a6212ec0230056))) (q (q (w 0x8a45b844638f76 0x25d429981b888e7 0x754159825d16c2 0x11cc38141b9961e) (w 0x11ce3d088210f12 0x97442a85f10372 0x75458780230566 0xcec0f341b98bc2)) (q (w 0x1c0424386aa83ab 0x20f4416882f0df6 0xea41d0883717aa 0x1a9c4a5850f0a1a) (w 0x1ae40f381d50ce6 0x8c0dc81d590aa 0xac0b341b98a6a 0x9720b3c02303aa))))) (q (q (q (q (w 0xefa0eac02b179e 0x1f9c3cb86f903b2 0x79c1ec846283cf 0x1a542398adb0a66) (w 0x130c42a89750be2 0x6e40b381d50046 0x2c8c2c48a6083cf 0x23ac2f88a1b0c12)) (q (w 0x1bcc3788b3d10aa 0x20f441c86fb0dd2 0xe841d28bcf17aa 0x59c0ea81e70752) (w 0x2da20b3c0230372 0x7560b381b980e2 0x17f42f78c071131 0x13e027807883cf))) (q (q (w 0x79e0ea83f903cd 0x208431b85370fd5 0x27b20f3c1d503ce 0x11c212ec7470f66) (w 0x1e7c22584e3090e 0x1cc43ce87a70f46 0x267a159c7910f32 0x1d3c3db880f1662)) (q (w 0x1424271840f1436 0xcee1d283a1084a 0x112c1fcc4870d15 0x205a207c7d70fb2) (w 0x284212fc25f07f2 0x9ec5e08a6109ea 0x107c0ab81b7037e 0x132c26780af051a)))) (q (q (q (w 0x103c1c7833104be 0xe6c1ca85890676 0x1a5433985f1074a 0x268c48688550d4e) (w 0x17dc095881a84bf 0xacc12f8813104a 0x19cc1d083950046 0x243442a86a70d2a)) (q (w 0x4ae35c894b1346 0xe3c40a8331147d 0x20344c7881d04fe 0x7540f383950256) (w 0x33451b412b8a6a 0x237427184cf0a26 0x1e743d387a30896 0x15e41ca8b1e83ab))) (q (q (w 0x138c3658145108e 0x1e3c3c487850f16 0x79e01580710eee 0x2c8c27184a70a8d) (w 0xace409880f0452 0x2e453082250d65 0x21a41b285ed0c12 0xacc225882d105e)) (q (w 0x74c191832915b6 0x1a54353894b03ae 0x1ae41b88b6112ea 0x79c16581e110aa) (w 0xace01181670256 0x151c35f81190d65 0x74c1f383e30a22 0xdc435b86950d4e)))))) (q (q (q (q (q (w 0x20343da874b10aa 0x2084114881d131e 0x17aa165c0230596 0xb2a19dc3d90d52) (w 0x4ac0f381e10566 0x28920f0c02302ce 0x204a159c1bd008a 0x252c0ea88dd04be)) (q (w 0x268c35c8695121a 0xe4414e833110aa 0xe541c782b3019a 0x79c011839b00f6) (w 0x4ac01181e102ce 0x2074432881483ab 0xacc06681d5101a 0x1ec1c78391053a))) (q (q (w 0x79c0f083950736 0x75609581670046 0x7863658145042d 0x79e01587770f12) (w 0x2cf424380e7181d 0x1ddc3cf81dd077e 0x1e64398879d0f4e 0x18dc19f41dd8f22)) (q (w 0x16242998bb2842f 0xf8c19481410276 0x18dc59185f107ce 0x85c42a897516c2) (w 0x1eec4038698842f 0x18c0cd81dd042e 0x4ac0ea81e70986 0x2082031c02302ce)))) (q (q (q (w 0x8c0f380630d62 0x169a031c1d50256 0x29a445d4167863a 0x18c1ca839b00f6) (w 0x18e011812b03aa 0x239c44b412b8a62 0x17841cd8b0f00e2 0xea45c086f083ab)) (q (w 0x4ac0f0877683bb 0x2c7a0f0c0230056 0xe545e782d500e2 0x4ae09581e10056) (w 0xac09585310f11 0xe3c03d412b80c6 0x267a0f0c3950736 0x29842c286b30236))) (q (q (w 0x75c0e983650c12 0x20b441783bf10d2 0x1ae44a586730896 0xca442a869515b6) (w 0x74e5b089750646 0xaca0f3c6350f25 0x29a40f08391064e 0xe541cd807b042f)) (q (w 0x1ae44a5873303ce 0x1ec10b88ba83cf 0x79c0e983950736 0x2d820e9c6b91296) (w 0x51436d41e790be 0x6dc2f881bf04f6 0x79c0f0804510aa 0x14c40e9879d0bde))))) (q (q (q (q (w 0x18e09580630046 0x1e4a0e9cbbd0f2d 0x79e3cf87970666 0x186c1ca89df04fd) (w 0x1f241a7887516c2 0x1002031c0630256 0x89435f412b918a 0x7645b88a5310ce)) (q (w 0x1fba10bc8550be2 0x2c3c132425f8a6e 0x178447387df00e2 0x209c54686e284cb) (w 0x215431c881f0a62 0x2044302826504be 0x5e4598427f80c6 0x2db44d7832906ae))) (q (q (w 0x244c483827712ea 0x89c1ed88870106 0x21d431988550be2 0x7a43e641798056) (w 0xac43a861b0fbe 0x207c408827f0f1a 0x1d410242cb80c6 0x6f402380d70322)) (q (w 0x5c41a6887114d2 0x18d41ca89de80eb 0x21d430d87cd063a 0x9fc3c6802b0596) (w 0x2bfa031c063103e 0x9fe1a9829506d2 0xa5605680af09a1 0x13341a082fb0b9d)))) (q (q (q (w 0xaa411b84751352 0x23bc4d18be70bee 0x1eac42a86a70d72 0x18ea165c7dd0fa6) (w 0xcf4271840908ea 0x1e543cf87a703ba 0x2ccc44b41dd8f46 0x139c2e7432396be)) (q (w 0xd451e84d10572 0x2264209833d0706 0x2ee43f088251026 0x2d9c56d83d507ae) (w 0x189c4ba8b610c6e 0x1ae4477883f10ea 0x104c165885a864f 0xcf431442cb87b2))) (q (q (w 0x180c11e89808667 0x1c447388990e66 0x77219fc023014e 0x1ccc3d3816f07b2) (w 0x18c418f83fc83bb 0xe7c32582a9034e 0x18e431d88c31166 0x2aa4463434d8812)) (q (w 0xf643f08a790f9e 0x77419f809f069a 0x178429881d50046 0x1f7416587d883bb) (w 0xe942fb87950fae 0x14c4193839b0742 0x8c0ee819b040e 0x1e8c4b987a68597))))))) (q (q (q (q (q (q (w 0x9ec08a8276864f 0xf5c41287bb035a 0x18dc43388590be2 0x6b6193885512ea) (w 0x1e743d188650f3d 0x9ec09b818a864f 0xa740c5c3270d8e 0x3340d683950722)) (q (w 0x14c447381bf1486 0x22ec52180d715da 0x18c01181dd0596 0x231c36a41ad8a6a) (w 0x7543e887bf054e 0x11442e741d58bc2 0x16241f18511099a 0x14c43f841dd89c6))) (q (q (w 0x66c4ba82ff03ba 0xd43f187ad040e 0x1ae4477883f0826 0x268c32f88550be2) (w 0x8b43e841dd8fce 0x23bc0ee83950736 0x1fa420986b91296 0x1cfc3f381d50fda)) (q (w 0x14d40d680230f2e 0x75613f8946835b 0xa6a0eec1d7134d 0xac31b427f8d6a) (w 0xc9e04f87088597 0xf541eb8173042e 0x1e9c3ab87bb12ea 0x192a165c2cb1026)))) (q (q (q (w 0xf6419d827184e2 0x1ddc3c5878f09c6 0x1d143bd433f8056 0x27c375434d8056) (w 0x17c439983231312 0x217418988550d2a 0x26243c943238736 0x1af401a819b00c2)) (q (w 0xd5e1c28a7f0022 0xd5c3ce898900c1 0x4415c88b90b3a 0xc4c0cd838514fe) (w 0x1c12030c03515b6 0x1c8c4c48357813e 0x2d9c19180610f46 0xf541ed83d70626))) (q (q (w 0x21742f886950c4e 0x18c42a887512ea 0x6b403d839b069a 0x18dc3c740618046) (w 0xc8e011833f0596 0x1bbc1d783b304fd 0x23bc189822d1312 0x21742f886951296)) (q (w 0x104c5a488550d72 0x1e0c3c2878b0f0e 0x18c01188bb0eee 0xb944be81e684ff) (w 0x104c4a387930662 0x21d431980230f3e 0x268c32f86b911de 0x24ec13d41e78056))))) (q (q (q (q (w 0x6dc06b81bf15da 0xac4a380450566 0x1e740f387a2867f 0x21742f88313067e) (w 0xc8c13f802b10aa 0x18403180231176 0x21943c341e7835a 0xa743c2878b1692)) (q (w 0x9fc015818a84ff 0x6dc066841b037e 0xe4402282b3053a 0x22ec0f3839503c2) (w 0x18c0d6802300c2 0x62e15382a480c3 0x1d403d86370ef6 0x8c3c2872f0f1e))) (q (q (w 0xac16541e78a5a 0x1840f3852d0046 0x1d445d41e7835a 0x1ec1cd81e680eb) (w 0x6b4011806100ea 0x151c08c86be80c3 0x8a459185890a22 0x1a542f883e309c6)) (q (w 0x25d417c88550d4e 0x4d203ac02b10ba 0x6da0f3c14f01ae 0x2c13fc16903c6) (w 0x262408586f903ce 0x1a5418987f10c3e 0x215442e80750be2 0x1f9439e87ad0f2e)))) (q (q (q (w 0x1fb43bf802b0fce 0x1cfc011807b0736 0xa960d6806100c6 0xe941f381d71765) (w 0x9dc2a381190742 0x2c8c03a85890d6e 0x1cf43d684e30452 0xac42a86a70be2)) (q (w 0x242410b86f880eb 0x25d40df81e305fe 0x8b40b48395036e 0x1fa40f38413178e) (w 0x197c3f8861f0216 0x1d434a894b11de 0x1e5c42a86b91346 0x1f9c39e87ad0046))) (q (q (w 0xa940ea877f0056 0x6b403080630fda 0x6fc438873e80eb 0xac42a85f104ee) (w 0x1e5c29687f10452 0x6b403080750efe 0x24440dd40618046 0x28f434280710ca2)) (q (w 0x1e743cf84130996 0x1edc3a78b7e80eb 0x151a0d6c4e3034e 0x22ea0f1c511142a) (w 0x14dc03041e790c2 0x112453583d0842f 0xc4c51e85110662 0x2174209869507a6)))))) (q (q (q (q (q (w 0x1e743cf885512ea 0x1e9c27187770056 0xcc414e8074845b 0x1ec37881e10722) (w 0x8b41ca839b0752 0x1d63d187a709c6 0x78627182711129 0x1ec2248c0b0869)) (q (w 0x55c1e8833514d6 0x23c426584cd0662 0x214434a8313106a 0x27c37781d90a2a) (w 0x104c1e983eb0e1e 0x1e3c3c384e303c2 0x1d401587850f16 0x13d42428b7483b3))) (q (q (w 0x1124160828d0972 0x144451e81d7015a 0x1a9c27189730cea 0x2b6c18986b911de) (w 0x6b20f0c8550d2a 0x75c49581e3021a 0x8a45918277026e 0xf4419881e10f16)) (q (w 0x25d41e986a70be2 0x1a5456d885d0626 0x3fc2c241ad90aa 0x1d3c40b84f50902) (w 0x138c15b878b0f6e 0x144433881d70a7a 0x29ac224842910ce 0x162456d81ad05b6)))) (q (q (q (w 0x17c434a865f0626 0x21544d1897510ba 0x75e02281b6835b 0x85c0ec81ad00e9) (w 0x1d6011806300c2 0x76403a8b2d10b9 0x8c0318061042e 0xe6c0f3807a80eb)) (q (w 0x8c03a8395042e 0x14cc030852f00c2 0x286436a406180c2 0x1e4c20982c680eb) (w 0x7660308604835b 0x21d4172861b1355 0x25ea0f0c2651032 0x26ac4e8830f0576))) (q (q (w 0x216c42e861b07aa 0x7843c6802b10ea 0x204401a88030ea6 0x1f34371831f00c2) (w 0x78603087ef03b2 0xe54200886100f5 0xac43a885d0c36 0x78401185370f1a)) (q (w 0x1f34371831f1022 0x14820ecc06103b2 0xb3415a41e18a9e 0xc242a9874883c7) (w 0x24e04980da83cf 0x36e037804d0c11 0x104210bc48704b9 0x14c4019422d8002))))) (q (q (q (q (w 0x8f427188f884bb 0x6fc27088f884cb 0x6a138c5290a42 0x6e035806d0096) (w 0x32406181ff11c9 0xa962308a3080db 0x142165c5310fc1 0x105c4e040ed81da)) (q (w 0xc260a286ca859b 0x1fc2191c9430eb9 0xcfe40d87cf07fe 0x1fa21a6cc0d0fe1) (w 0x159440f43719802 0xac51943838ac6 0xebe180869a873f 0x26da182c3050d49))) (q (q (w 0x7c40db43b388da 0xfe65b2895e87a3 0x1faa207c30110b5 0x240a208c7bf063a) (w 0x15d43d0441b844e 0x15ac40a44518ae2 0x15b43e644639032 0x11ce2b682e088e3)) (q (w 0x25d223ac56d0fdd 0x15942a244818602 0x119226dcba70f92 0xc0420c4465817e) (w 0x13762b387ce8833 0x1112274c31d1029 0xb94274444581b2 0x13a61808311061e)))) (q (q (q (w 0x18e2284c0a50405 0x2aec1e4450f971a 0x1f3228bc30105ca 0xc0456b4579834e) (w 0x1036180840c8b17 0x21e2204c3010811 0xc041e6458f8602 0xf2e18083ca879b)) (q (w 0x102a1e4c3010791 0xc04203440b8602 0xe1e1808386880f 0x220a1e7c301079d) (w 0xc0418645998602 0xc3e180830e861b 0x20ea188c3010621 0xc044b9459d8602))) (q (q (w 0x1736180899a8b73 0x1ae22e7c30110b1 0xc044d145d18602 0x17a618088748bbf) (w 0x265a2f7c3010d75 0xc0410a45f78602 0x17f618089d0842b 0x277a307c301140d)) (q (w 0xc0451146298602 0x192e180885c8c63 0x21ba338c301126d 0xc0443246858602) (w 0x1a661808a3c8d17 0x2c8234dc30110a1 0xc04582469d8602 0x1aa618089ba8d4b))))))))) (q (q (q (q (q (q (q (q (w 0x1ada355c3011351 0xc0443e46b18602 0x1ade1808b608d6b 0x2cf235cc30116b1) (w 0xc045c146bb8602 0x11e618084788d8f 0x1aca375c3010e15 0xc0448946b38602)) (q (w 0x142e180850a8df7 0x2a0a385c3011455 0xc045e847458602 0x20ee1808bda9073) (w 0x2e8241ec301110d 0xc041df48478602 0x21261808bf6877f 0x26aa428c30117c5))) (q (q (w 0xc0455348538602 0x21661808bea90ab 0x269242dc30110cd 0xc041c4485d8602) (w 0x8e18080228713 0x18242fc3011129 0xc0419d40618602 0x18e18080628677)) (q (w 0x29da31ac3010c69 0xc040bc48638602 0x2196180899282f3 0x2cfa0ecc30103b1) (w 0x223c0ed84610936 0x20742ab88248603 0x2a12433c5710ace 0x7d455a486988da)))) (q (q (q (w 0x281409a486f83f2 0xb941fe87d890eb 0xe8c1d3860887fb 0x7fe0c981fe90f3) (w 0x3b623080ed15dd 0x14a4292846b0b91 0xc541eb840a8b93 0x220e48b846e90fb)) (q (w 0x241204ec1290139 0x2a7a094c359007a 0x13fc4e348878936 0x276c0928984912b) (w 0x225e07580d2824b 0x208a44fc8b30bbd 0x1e9a433c56d10ce 0xc3245bc3d90a62))) (q (q (w 0x18bc1e746478c8e 0x138c3d3462f89a2 0x237629a87a2918f 0x1344265817d02c9) (w 0x231442941658056 0x15740bec31f0816 0xac5648776918b 0x23f606e844691f3)) (q (w 0x1ddc3cf88b70a2d 0x1b3418f88f90056 0x237447c833d0f26 0x1e7a28bc02b0eee) (w 0x14dc3cb83d90d02 0xac3bb88bd0d9a 0x145c3ca85e10f4e 0x2b7a28bc02b0eee))))) (q (q (q (q (w 0x278a28bc5170056 0x29ec24b48b78826 0xec15585c4917b 0x20b44be801f0226) (w 0xb1c23e84d1086a 0x197c486894b079e 0x104c30a86170c5a 0x15d4561403b85ca)) (q (w 0x228230bc14b0c2b 0x31c30a48dd8a62 0x25aa47cc0c90186 0x15d43ce49018a62) (w 0x126c08e85589207 0x7f40fb8b52920b 0x24262ba879e83fb 0x25ac443818f0c29))) (q (q (w 0x243e2ba87a2910f 0x25aa488c52f12d5 0x15d43c949138a5a 0x12144fc8624922f) (w 0x104c15389eb149a 0x83420183fe8c4b 0x16f430a81770aaa 0x3fc24b866b0296)) (q (w 0x197c48685a7058e 0x194c326861b0c66 0x141c4b5853b086a 0x245c22884a3119a) (w 0xd041e744038826 0x19a433685771776 0x2ac08080ff092e 0x1934319865f058e)))) (q (q (q (w 0x18ba24bc2e50ca6 0x22f20b1c34102c6 0xffa2dec10101fe 0x18cc1ffc2130bf2) (w 0xb1c33386650b1a 0xb9429d81630b7a 0x23bc1b284ca8bf3 0xb1c19b86611316)) (q (w 0x2142bb85bd1172 0x125c41785f9010e 0x100c14382a10556 0x128c4b5853b0846) (w 0x125e209891708a2 0xf1452b83650d05 0xf1623e866111de 0xffa2dec5750f31))) (q (q (w 0x58a043c0870202 0xf141e44085810a 0x1a443048337079e 0xa8404380850b06) (w 0x20bc21b84350026 0x16344a58633105a 0x11f433386610cca 0x112428c846d092e)) (q (w 0xbc424c84bd0972 0x104c3128ba5145e 0x11441ca896b0a76 0x16f4466850711f2) (w 0x243a042c91705ca 0x228c04280878a5a 0x25ac484852f12d6 0x2164b588dd1206)))))) (q (q (q (q (q (w 0x126451784b51461 0x25ac042846113b6 0x21647c8451119a 0x223c5808afb0c2d) (w 0x1144466896b08c2 0x53c57d861482c7 0x23344b584b70296 0x193c21b43c588a2)) (q (w 0xffe09a80cd061a 0x42c1ff4497920a 0x104c45182e5092e 0x146448089090a5e) (w 0x240c1e284bb0892 0xc1c487841702c6 0xee4168832f0a5a 0x23e448b80850626))) (q (q (w 0x2164b588cd08a2 0xb1c332861b0619 0xffa24bc2e50826 0xb94209849701fa) (w 0x1bc402e875c87ff 0x45e08b8322892f 0x2242191c29d0621 0x20343b783ef0a3e)) (q (w 0x16f658c8520896b 0x58c4da45f9938e 0x17e42a6854f1402 0x2334042838d12d6) (w 0x25ac298807b082e 0xcf4261833108a2 0x17e42a7896a82c7 0x21c4b5454f810a)))) (q (q (q (w 0x228a0b1c163010f 0x58e4b581630a5e 0x12e41e2c3c50975 0x233404281e08c4b) (w 0x786228862512d6 0xffa312caff06a1 0x15644438313096e 0x189414c84ff0b92)) (q (w 0x228c47c80851212 0x11b423584491222 0x11440f084611206 0x25ac466852d121e) (w 0xdac296862487ff 0x784235846107fe 0x2334228808512d6 0xaac5dd41e19222))) (q (q (w 0x10d4417882d079e 0x13dc4a586330d1e 0x11f434186610cca 0x2284489890f0826) (w 0x240c1aa81770a62 0x11b4230829b0c2a 0x25ac29d844908d6 0x233428388f908a2)) (q (w 0x1a0a1aac90905ca 0x243c172841312b6 0x25ac46680851192 0xa6c158835086d7) (w 0xdac48188950882 0x24241aa88c9082e 0x784242849b0932 0x58c228808512d6))))) (q (q (q (q (w 0x244445188f9119a 0xd562a689c683c3 0x118429480f50c2d 0xd5444789c70a02) (w 0x1144042896b119a 0x100c4c3864c81eb 0xa9c4f182f9086a 0x2c6401d8ba50c86)) (q (w 0x12e425e88a10892 0x58c042896b0a62 0x242420988a305ca 0x78404380f51206) (w 0x2e921aac4511222 0x112458c803b0c86 0x11441e28903010a 0x228c0b183550626))) (q (q (w 0x78404380f51212 0x2b3c294403b9222 0x2334042896b0a62 0x1144466803b08da) (w 0x22dc22485208077 0x153c2fb8ba509c2 0xb94209803b07a6 0x228c0b180851212)) (q (w 0x78404380f51206 0xee2288911119a 0x10d415385f91749 0x112427086611296) (w 0x104c1b5868308fa 0xec242890905ca 0x78404380f51206 0x21446689111146)))) (q (q (q (w 0xb3201dc16308a2 0x245a042c46d1192 0x52c447403b8076 0x2145aa849b010f) (w 0x12f207ac9c70a02 0xe3c3de41638296 0x106a0f0c331067a 0x14c43bd802b171e)) (q (w 0x11ac0df8b030e2a 0x2d5424d85210a4a 0x1742166c3b317a6 0x1a621aac4cd11de) (w 0x1efc015841303c2 0x14c4297877b0f8e 0xb3427084f90f96 0x3d43e287930076))) (q (q (w 0xcc42fc87bc83c3 0x13342688bb109c2 0x57c20985d111de 0x1dec3e387bf0f96) (w 0x1f14298852f0a5a 0x7843b0879304d2 0x110207ac03b01ea 0x22020f0c9c50592)) (q (w 0xb362f78b9311d6 0xc321b5c89f0a8d 0x182c2ef43b387fa 0xff625b843c878b) (w 0x10221ffc9610bdd 0x7d42ee440387b2 0x914123873a8837 0x14840ff8528887b))))))) (q (q (q (q (q (q (w 0x114649785ee83ff 0xdae243856506d5 0x126606c8bf91539 0x1f7225bc32d0815) (w 0x2e3227bc0330a6a 0x2dba27cc84b0076 0x12bc25680b90582 0x21242a382730476)) (q (w 0x1f64243852509c2 0xec3d587390fa6 0x71c45581bf1096 0x19cc3ca87630382) (w 0x8ee3f084f90d4e 0xe5420185370fa1 0xec01987e10476 0xcc29884f90c72))) (q (q (w 0x13e61ed83cc8477 0x1e5411d85b31725 0x12da11dc03b1096 0x1f841f5894912da) (w 0x1c5c3ec81370a62 0x153e369832d0142 0x4242908a310759 0x1f7c54d81f50e76)) (q (w 0x249c508844909c2 0x18ec47588b30956 0x121c1f584b70c7e 0xcc142832d0ae2) (w 0x1c5c20b87d90596 0x15c42a786d30142 0x12da165c0330986 0x9241f586af113a)))) (q (q (q (w 0x1b4c165824b0fc2 0xcc2b880a10e2e 0x8ee27b87d90476 0x116a124c1451265) (w 0x28c44e342cb81d2 0x27c21d6c7df08c2 0x116e3ef851d1062 0xeb422d8a311625)) (q (w 0x1f6c3ef846104ba 0x55c10f43ad8476 0x9dc0d4822108b7 0x144c35085fb0bb6) (w 0xcc42587951156 0x9de2b185070ec6 0x4d4066845b0351 0x116c038883a88b7))) (q (q (w 0x1a8434f85db113a 0x10f445f81bf0a26 0x158c283876304ee 0xcc09a80cd0fc2) (w 0x12fa13bc23b0fb6 0x2a7413b844903c2 0x1e5213bc23b0fb6 0x9dc09b81510d6a)) (q (w 0x1f6c3b185370fa2 0x2bba13bc0330476 0x17d441f85130892 0x212c3ca88ab04f6) (w 0xcc09b8151025a 0x158c283823b0fb6 0x2c3c1ec858a825b 0x141c05288bf037e))))) (q (q (q (q (w 0x2e34435445b8ac6 0x12ae283884b1156 0x1a7c5c6889d0abd 0x144c37b83e10d2a) (w 0x116c0df81f30e2e 0x14dc10d87d1117e 0x1cec22484ab0ac6 0x42409684651596)) (q (w 0xeb42b182a904ee 0x1f8411d87db0066 0x2b34142412d84ba 0x101456580f901e6) (w 0x7ce0a885070212 0x2b1c43a80bf1595 0x7cc154c15104ef 0x7ce11d87db0066))) (q (q (w 0x42456584490955 0x158c11d87db0066 0x8ec3ed82770fc2 0xeb409b86b4875b) (w 0x9743b181f30f2a 0x67c1b941f3825a 0x1d34266865b033f 0x1acc32888ef038e)) (q (w 0x104c2f785d11726 0x1f5c39c87d30fb2 0x186c2f443ad826e 0x11960288ac688b7) (w 0x1ef2255c23b0fb6 0x58405c858105d2 0x133400980cf091a 0x10d40bb843708fe)))) (q (q (q (w 0x1cec328892f11de 0x142c2f785d10892 0x1f6456580510826 0xeb425580fd0212) (w 0x1f4c01d884b0f2a 0x1f743b187ab0e72 0x1f8411d87db0066 0x1f7c09687d704ba)) (q (w 0x10f4142416183e6 0x1f54084805110de 0x584154c2a902a2 0x1f6c01981f30fbe) (w 0x586096825d0476 0x8ec3ed82a90065 0x12f4189840e83e7 0x24bc23f84850a7a))) (q (q (w 0x3f43ec84130bde 0x1f5c11d87db0956 0x1f7c0f9884b0076 0x11fa11dc7e109c6) (w 0x71c29f847d0222 0x17bc5c986b3125e 0x8ec09b87d90826 0x7cc01d884b0f2a)) (q (w 0x58427184eb0fbe 0x9743f0812d0fae 0xcc10387630fa6 0x210a088c4170fba) (w 0x12f425c81370892 0x58617283fe825b 0x4420f9c92910a9 0x103a019c0330a6a)))))) (q (q (q (q (q (w 0x93455a411187b2 0x227c2a5423b849e 0xe5c1cc860884bb 0xe5e22d86428553) (w 0xc5e18d83170c11 0xe7420688b10709 0x159c1f5840e8637 0xffe04184f8875b)) (q (w 0x97221ec1450d65 0x9042bf425d8452 0xf8438f44ab847e 0x114424144b79036) (w 0x1e340e5877688a3 0x2fc24d88e089ef 0x8560af821489f3 0x1bbc3c5805d0635))) (q (q (w 0xd94279450b8efe 0x1a9c114825d0a8e 0x2ac43e7451d971a 0x153e0a58af28a7f) (w 0x1ef21aac41306a9 0x1f2c3e387c50666 0x2543f4455f8f7e 0x133c19e87ed012b)) (q (w 0x16ce1ed840e8b17 0x29cc292836d06a5 0x17760a88b4a8b93 0x13722fac96d0815) (w 0xc3a238c4710aae 0xb0444b43218642 0xe7402e838689bb 0x2f642fa8948870f)))) (q (q (q (w 0x4dc29885f58f9e 0x13ca2fbc7c70f92 0x14dc1ad87bf14fa 0x24346803313ce) (w 0x88411f82850b62 0x18844598be509b6 0x50c09e86390c76 0x1f3c5ec85f50816)) (q (w 0x15743e385f70a62 0x1cd4015877b0f82 0x1bd405087150da2 0x66c1a787c90146) (w 0x4f613485170a0e 0x1a6c29a8531034d 0x4f43e68bcd039e 0x1bd4015877b069e))) (q (q (w 0x4f613485170146 0x1f3c565844903e5 0x15741258247034f 0x69a26dc02b0ef6) (w 0x22fc47685310aba 0x1f345e681cf09b6 0x28c37a80a10e2a 0x9a428b81510336)) (q (w 0x69e09e802b0ef6 0x14dc02e86230f7d 0x14d40198b170f96 0x1442a888bf0012) (w 0x15740d3855717b2 0x28c37a80a10f86 0x9a428b81510336 0x4f609e802b0ef6))))) (q (q (q (q (w 0x4fc0b241a78ec2 0x19342fd890d04fa 0x12ec22484370caa 0x49c4f2833d0f92) (w 0x2d543e787bf021a 0x14dc20987150a2e 0x8ec2a8818f0a62 0x14d410f87cb0442)) (q (w 0x33406b81310266 0x1f0c3e0813d0aba 0x69c2f087bd0e6a 0x1dec3e381bf0da2) (w 0x22b43e281bd0056 0x1cdc01a816f11ce 0x4f60d3802b0ef6 0x6dc2ff80d71269))) (q (q (w 0x13542b041658376 0x35c0c68be913c2 0x6ec0db841507de 0x8a06bc1eb0a0e) (w 0x23940b2418d84c2 0xccc3cb416583d6 0x1e7c3ce87950f46 0x1e741aa87a2834f)) (q (w 0x102213ec03b0f3e 0x10ac5c443338736 0x1056433803a86ab 0xea07ac55701e9) (w 0x15a41cf447188e2 0x100e2b38402873f 0x4f226acae30279 0x15b4030426b84d6)))) (q (q (q (w 0xcee2b3833a80c3 0x3b212ac0bf04a9 0x231409e40ed8a62 0x1586015869289b7) (w 0x4f20eec56f03b9 0x1a0409e45958b2a 0xb3e167813c8beb 0x20f22fbc5670e15)) (q (w 0xb7c09e45f98056 0x41e055810685bf 0x972165c4210595 0x1594424425d8056) (w 0x182e2b3885c8acb 0x4a22b1c56310bd 0x15b40f941298516 0x9f628b827c83e7))) (q (q (w 0x8b230ac57510c5 0x15bc0964005800a 0x8b634b8032825b 0x9be137803b04f1) (w 0xefa030c50700c1 0x31418042798ad6 0x9762b4825c8603 0x2f021dfc1e509c9)) (q (w 0x15c431a446388c6 0x16003800489cb 0x2b2a003c57502f1 0x135c1c6417988c2) (w 0x2d0c1338558871b 0xb2133c61f0936 0x238c0a883051406 0xb60c685530046)))))))) (q (q (q (q (q (q (w 0xb942b688530dc5 0x2ca41338ab489af 0x9540a8802d1786 0x2a5420b84290ada) (w 0x634296853111c6 0x2d3c3e840238046 0xf32016c3b3061e 0x255c0da418d8c8e)) (q (w 0x7ac283855b17d2 0x2b743c341b58046 0x35e06b802284ab 0x3012133c4870c61) (w 0xece3258be1075a 0x5e20b2c1650045 0x5c450e41799386 0xcbc18280b103ae))) (q (q (w 0x49c25e8a031556 0x6dc0dd8b97036a 0x54445f80a104c6 0x35c2ab81eb02ca) (w 0x2fec24040238046 0x162c46a40d78c96 0x1be20b2c3c5121a 0x102c1ce8be107b2)) (q (w 0x1dd20b8c379081a 0x6d6413870911be 0x14fc0f5cb150fe1 0xb3229fc7cf1042) (w 0x13dc3ad42cd828a 0x1e840e5881e89ef 0x72c1cf45538ede 0x15ae1ec87ce8ad3)))) (q (q (q (w 0x235c387823d0f1d 0x15ae2b587be847b 0x153a22ac4550f2d 0x2f2c3e4454f829e) (w 0x1ec01180328adf 0x1e8418e879280f7 0x162e18e87888aeb 0x1e230bc14f12cd)) (q (w 0xc6427a42d985b2 0x41a317c409081a 0x844107801f021e 0x43e0df81b6820f) (w 0x12e204bc2bf012d 0x186418841b783ce 0xb9418641e78bde 0x18d62438aae8c63))) (q (q (w 0x190e37c81c90f2d 0x1d12156c2ad0869 0x1d2323c083044e 0x12043258b2f07b6) (w 0x1936261883080eb 0x186c36988330621 0x12042f48395073a 0xfac2b383c90662)) (q (w 0x159c1d786c105ca 0x193e4618630875f 0xd3c52386538c72 0xeba32ac3eb0dbe) (w 0x230c18643af8146 0x1986172840b0c72 0x151426285350dc1 0x197445983c908fa))))) (q (q (q (q (w 0xb9431c863b0c56 0x199e00488be8ccb 0x185c1ce85510da6 0x1214332883b0812) (w 0x1b043308313097a 0xac36581510146 0x159c29d86d9075e 0x11f21d7c65507d6)) (q (w 0x10da179c2f305f6 0x2612075c0eb01ca 0x2a5a17dc88f060e 0x1aaa32ac7a51286) (w 0x104c3c246618ace 0x198c3b646658f0e 0x19a61cd864a8cc7 0x186c1e48a5f0621))) (q (q (w 0x177c2f483d90c5a 0x14c43cf87a705ca 0x1e5c3c985170076 0x27540f3466b8a6e) (w 0x1e7c17285170076 0x3ec4e541e78f2e 0x14cc296845481f7 0x19b618f864a88ab)) (q (w 0x1f8c3ff86490fa5 0x177a324c425083e 0x159c5df416582ca 0x42a340c03b0ada) (w 0x1445638683823a 0x972349c8bf02a2 0x129e0c0840f094e 0x3e622180f90715)))) (q (q (q (w 0x1e7a2f5c4e10bd5 0x27fa34bc6dd028a 0x1d2414d82c9071a 0x28bc3a889c71192) (w 0xb262308b4b05f6 0xe364ab884f123d 0xfba34fc1450dc9 0x37405e86a18012)) (q (w 0x1b6626186af882e 0x2bd41ec84190ed9 0x145c134813d0aba 0x272405b8b428def) (w 0x2de35080dd0d5e 0x15c02d82e70111 0xcf43118865132a 0x16e05b86f680af))) (q (q (w 0xf6418f812b0815 0x1ec044c13d0aba 0x16c3c286cb1692 0x2de28b887b0056) (w 0x1b3c02bc39d00ad 0x22437086c10d8a 0xf6409e855d0056 0x1f642fa86d28113)) (q (w 0x23429a83d90112 0x22605b809f0bc2 0xf6402b8535101d 0x1ec43a1809f0dfe) (w 0x1bdc2f080890fae 0x1574015808d016e 0x29a02bc05b027a 0x2bd202dc0570372)))))) (q (q (q (q (q (w 0x145c134876d09aa 0x15e02b805b127e 0x2e202dc3131271 0x1134227860909e2) (w 0x15e02b80b68113 0x2de1ce805d1181 0x25a2095c2810aa1 0x270c43a44f18c26)) (q (w 0x8c57345f5823a 0x36a309c05707b2 0x21e40e6801908b2 0x10842e185c70b26) (w 0x6600c803081b7 0x9222cc595042d 0x160401382e70102 0x1164026806b00aa))) (q (q (w 0x108400280190172 0x36c082859b0c72 0x5340a48b5102ee 0x1c7c36e80a30e02) (w 0x123c3b687470f66 0x124452586450b42 0x23ac4a4802b095e 0x2840b9840b0c7e)) (q (w 0xd3c09b855d0782 0x14ec011813d0946 0x113410b402580ae 0x133426780cb066e) (w 0x106c40b852309c2 0x73c2bf88190b6a 0x1084141819d039a 0x18e44788a4b0892)))) (q (q (q (w 0x1d1c3b684af0922 0x2d440bb80a30e02 0x102c31f88eb1292 0x15741e080a102e6) (w 0x4f4251834f026e 0x5340a4853b0046 0x14a440c402780ae 0x941ca83a9009b)) (q (w 0x23ac4a48701004e 0x292c20584490c7e 0x28c2ae81370506 0xd3c1e080a102e6) (w 0x15c29d813d0946 0xea4004804c804b 0x194a013c3951612 0x13609e84a3069e))) (q (q (w 0x112401380cb948e 0x2840b980a3027a 0x36e1e080570a76 0x2840b984871475) (w 0x15c29d813d0782 0x8fc2f58524820b 0x18ec40c82171166 0xe9c51d81430012)) (q (w 0x296452583a90746 0x41438f86dd1612 0x2840b980a3027a 0xe541e080570a76) (w 0x13420540db81b6 0x5cc051855d0e02 0x128c1a783c10142 0x29d2026c0570a76))))) (q (q (q (q (w 0x4f202cc57700b2 0x14ec05081730196 0x4f2065c3c100ae 0xaf4274419d8c1a) (w 0x1084251835b0c12 0x1f40478058842f 0xb741738217129e 0x3a42bf8585033a)) (q (w 0x179c2a28241047e 0x36c09e855d0c82 0x1d1c3b68421009a 0x230c32285a10f66) (w 0x296431d88b30c72 0x5cc06586dd0e3e 0x15c29d80230142 0x5c01840598782))) (q (q (w 0x13bc162845c8063 0x12c19d806f0112 0x195c2bf84ab0386 0x15ec2bb85810b06) (w 0xb144f6406f8842 0xf2c11f80690672 0x1f4014804900aa 0x1d1c3b6804d01b6)) (q (w 0x19142d785a10f66 0x1c7c52c86390c56 0x2840b980cb0dba 0xf0402b853b0046) (w 0x2044dc404980b2 0x1ba034c13d05ce 0x1d1c3b680db0092 0x123c24885a10f66)))) (q (q (q (w 0x166c02c84a50062 0xf040b98a590c8a 0x1c7c034804d0dba 0x128c1a780a10196) (w 0x6402b80230a76 0x19142cd8059094a 0x5cc06586dd14b2 0x128c1a783c10142)) (q (w 0x6602680570a76 0x15fc255804b005d 0x144b180550aee 0x202c14e8444800b) (w 0x15dc00b85fd002a 0x8841228b510052 0x15fc40c82850bfe 0x6840d181c3039e))) (q (q (w 0x16bc4618005037e 0x124424781430b42 0x292c32286390c7a 0x1b7452c8a6d00d2) (w 0x1d1c3d987f70e3e 0x36c00c81050eda 0x128c1a78025009a 0x184c0508173027a)) (w 0xf0402b853b0046 0xb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,68727060783167),(3,279804675381591002585202180125),(4,14429921343),(5,1026919682631073939),(6,1196048),(13,25577393810344079191474197003519500690074068238353),(17,1581239),(19,8559973855624681742361),(21,516155),(22,12323460989013405073487),(25,14362787926),(29,1572993),(31,916177787583101432530488442964),(39,7969822201690033643656),(40,1135044011469701289),(43,105561505620031),(45,132498466873425),(48,15436537977),(49,1117024664419754112),(50,1121528813869506649),(52,409871550783922187),(54,1121522214183026840),(56,12416393279),(58,981870489264390206),(61,14362820694),(66,9335174030110903435433),(67,1121528814205984941),(73,127008761110697),(74,111833681617250121631350834),(75,3166841946426044148030950735741819418986127386),(76,247604330274300416515931127814),(78,8744747586222053105812),(88,1368210),(89,1400978),(90,12550856883),(91,3394592767814343778329),(92,14905419600110310195234),(93,1417362),(94,127008761364646),(105,297137347494716228791800496162),(106,1324114368224616454),(107,1134992876594987070),(111,126456052383911),(117,1612345298024603689),(118,1121528813870080169),(122,1139547611097399374),(124,9150666051479267647654),(125,1908873),(129,1342104577746755594),(131,6368939089060312379133258705018920),(133,12483657899),(135,12282380345),(136,576529477887721534),(139,1116998272919207993),(143,8117414164281381068948),(146,1121528813870252205),(148,2028471242300489109506482273075206),(149,1026926830597660840),(150,596758433233301089616807837752),(158,639039),(163,277328793864097631546246447120),(169,1139543209829400749),(172,11585118260682304167978),(176,38689611206323248063561770),(177,132506990543021),(178,4908912642392955575482632607612978),(179,12322934006825852985414),(181,106115221528733),(184,106394770266968807229284432),(185,138553096110173),(186,1089973376486105234),(188,9298280541963484111024),(189,13208620921142909927527),(190,576511335140507665),(192,68723839295536),(194,13429788193594314154028),(197,56218851037724042057998394),(198,3394610781114415530010),(207,59822521210098784730594229708680224808),(211,916148777569752264776211759154),(214,896326621125189899971633610794),(217,132502963683465),(218,113648325319781065383968884),(219,132506722214096),(220,102816619372607),(233,981890282352779328),(234,1089997568292348050),(235,116010826260627),(236,136354878382208),(237,1121530463808970936),(238,11806461178467313852433),(239,2434136759790973803798492227059736),(240,1044962122311319761),(241,15638249671),(243,8486484176285790232640),(244,1504264404861640783),(245,1135026961186938955),(246,102816552026166),(249,4612231011162810417181),(254,9187505471138766872729),(255,75264192533143952200892568),(263,1414163272303001642),(264,1414163272303001626),(265,1414163272302936090),(266,4722884429266077171738),(278,4888590611154363369655256113397785),(285,8412566580757278294173),(286,1135009371148263485),(289,2515266397298923014271456770277404),(292,13577366650333239451665),(298,128455231085861850963198000),(302,563009333223759931),(303,136351992184922),(304,16913465473),(305,76171218835662161023672476),(306,309521584070553915114519986205),(307,4612194984014522048541),(309,4464580474837332598801),(310,9150548929847785488473),(311,1441187619047702576),(312,616564265231213465769741893692),(314,11806479192865622130736),(315,9298244507115862753450),(316,4464621029226359275576),(318,8929260065150619615282),(319,100617461899411),(328,14794739153262386675778),(330,203417369329699),(331,1135044011537080521),(335,1035926881885814886),(338,9187564043226314383574),(340,15052993573043837698114),(342,59485062437019639940397353020015870024),(343,2069053393575331976329668780900358),(345,1089987120784138406),(355,13355924648408021327914),(356,9187573055923462791344),(357,277330306866150144393750085666),(358,316949224232465717916732997649),(359,3800425643785501270038),(361,136903225057464),(362,1117010367815032890),(364,8597155626381430956180),(367,4169428079804328435734),(368,1116991675178483832),(373,1010270902270517682980094640178),(374,12175256455500821782538),(375,1117012562409136157),(377,1630361895557537869),(381,1121528813870227632),(382,114852675792881974466011165),(383,1630361895557636173),(384,75264561580636857687212205),(385,4169446095851568455709),(386,132505983885488),(388,837731657460432945),(389,26599578134329822517215302),(390,183623811194954),(391,183623811194950),(392,183623744045126),(395,123314603015258981840576578),(397,38689869388680487002906646),(400,1504264403250888721),(401,183631797149770),(403,138549002207256),(409,1585337445699518551),(410,118209782366271),(415,12766281925968196763674),(417,12470404365078758055954),(418,282280555275775397087943393307),(422,9298140883638609731611),(423,1966161),(426,130304208887976),(427,133051443986456),(433,2535600816102142132265419658395682),(435,133056410861734),(437,4612208498113751007292),(439,7969952822573982228616),(440,114856808282398596600119356),(441,891425031574052344718489354278),(449,136355549028477),(450,12618090910408166268950),(451,1540278906014588953),(452,188030850195478),(453,9150666051479267508390),(454,75264524642111064458494120),(459,316944992623171196288982704190),(463,1441220604597854264),(469,2434136767347830231678982132613144),(470,68724845953053),(471,58335282964359478277021712),(473,76170222544830299038679102),(475,1121521666105114777),(476,125359158403281),(478,12349530281),(479,76473745650164369345388712),(482,4722888963653842223154),(484,1558296054712647754),(485,1558296054712647706),(486,1558296054712582170),(487,1558295504352788506),(488,136901480038553),(498,15052993575241854238749),(502,2515266406971510306941989988876316),(503,15503655095),(504,136904768422005),(505,1139536064882999453),(506,114852675792886373922201692),(507,563013731203137596),(508,9187577558973267247304),(509,193522167308361),(510,8892380109250009637034),(511,1558295503815794717),(512,1504258906229702735),(513,193522435842136),(514,76171477306276163790143656),(515,193520221225040),(516,193522637176920),(517,193522637176912),(518,193522637144144),(519,70374918848574),(520,131956025802833),(522,16241401970),(523,1982691),(524,4722848418613416288273),(542,4722875425365827223569),(543,128106460790951),(552,4722848421910810181674),(553,13208413748962376736809),(554,133603548438592),(555,111829918476942290041921591),(557,22482518078),(558,13282196222757367775272),(559,13282196226605859799080),(561,113648177709826064551591992),(562,76171514199764311611932842),(567,1080992019110232232),(568,16174293070),(569,1116991675178483841),(570,136354072633434),(572,63145347830456800377835441619514777626),(576,70374918914110),(585,4237315833064222388369022851401518292576829506),(586,4103505916690493054526937070523963172245274690),(587,7084369463005371957271),(588,127008761004201),(590,9187564032779745624237),(591,138554573168812),(592,138554371571884),(595,38690238422643900768829499),(601,9187577559523492823249),(602,75264487726098867024609334),(603,1134992875118633051),(618,481935192135802897),(619,12323542004871249748047),(620,134704335896755),(621,50582501449745),(622,297137347494756763937762803746),(626,62128313196606),(630,916151800548492188689950965810),(632,101252260268172000826359825),(633,13724918087124272185396),(634,15053106169082238533698),(635,9150449853955188408377),(636,9335169526511208628397),(641,1117027414004367540),(642,1135041812513841332),(644,74960522092585459421347997),(645,4908882922161491667182341585322039),(647,23690477630),(651,12885426239),(654,61811698261949137306118874455045791796),(659,1121523865060548665),(661,1121523865061097589),(671,1504340830114758780),(679,1085492866602918065),(680,8412584596256037666984),(681,9150666030035837517881),(682,921139219441970303187357696050),(683,139104932995265),(685,15369437304),(687,111834567574432649507881010),(688,11806492703664504242205),(689,4612231017210393067580),(690,4612208498113751253054),(692,11806479223652350386231),(693,138553095594062),(695,1080990361923018823),(697,13577312602188029632529),(698,131954280898624),(699,14351864145614343323654),(700,1135043461780512846),(702,1121529912375025817),(703,14315123789751604543522),(704,14942159955973048975366),(706,15089887040847405711394),(707,3449143),(708,11806479223652350410805),(709,1080966170586767418),(710,3547451),(711,193521630511121),(712,14499591230488700059682),(715,9298140903427403153470),(716,124523824041323385426788400),(718,562985691710357533),(719,3514649),(720,3547417),(721,3186971),(722,13208332681419566997542),(723,12322906976431257542726),(724,3318043),(726,3514653),(728,14794739135668052885538),(729,576510785451704349),(731,3186983),(732,4612231017210124419128),(733,1117012562744901725),(734,9187577553474769576146),(736,14647165200672710262850),(738,19949416044135956002979846),(740,9187568539678109270162),(741,7342512083313423121744144143638577),(742,4722645736836559159318),(743,4722911482202137542712),(744,28186771518),(746,97315168198715),(749,3547447),(750,16175112385),(751,27918336062),(752,118210050842687),(753,3416379),(756,28723642430),(758,14942313105852063088706),(759,28455206974),(762,75264524651096823370743981),(763,1585386923991171089),(764,35738087718941),(765,3547457),(766,1504258905759932423),(767,106115422945453),(768,16107323504),(769,10470178844),(770,16644194424),(771,1196138),(772,15052993570294320398402),(773,68725382823965),(775,1504253408134668358),(777,102262970736703),(778,4464621020978478563384),(779,136905372598441),(780,3481935),(781,3514703),(782,3187027),(783,1139547061341700269),(784,3383639),(786,73148498570862451714842824),(787,3514711),(788,1504321037226606671),(789,3383643),(790,3416411),(791,1010265462251925879489613652034),(792,1504261105521393743),(793,3514715),(794,13577366650333239771216),(795,68725584363582),(801,8043645190834743615543),(803,4722776346173823598621),(804,1666464917665529957),(805,70374650413118),(806,9298280541962477576307),(807,1860045476083662927),(808,3481959),(810,792356585627693820366958329911),(814,3383659),(815,3416427),(816,563013732344234046),(817,1035927977571672118),(818,1035930176594927674),(819,1085485720649826367),(820,576527278596030526),(821,118210386419776),(822,576509136117153809),(824,562985691509047338),(826,13651153631026661179442),(827,138548934844507),(828,119857035821084),(829,11585118278274758623261),(831,309521584070495362819591184401),(832,8657961066),(833,12685099179),(834,4612194984016132833342),(837,38689869460746876463071270),(841,623997044324469246772938997942),(843,105560700436529),(844,4722888963654916128830),(845,544999332492476472),(846,50583440990270),(847,1134975283402121265),(849,38689574245281106435366974),(850,35737819283481),(852,1504302337207435318),(853,4722929496601989447742),(856,4612231017210392854588),(857,576496490592567344),(858,66524816007216),(859,66526359715902),(860,66526628151358),(861,233104854622267),(862,316947410474810426097557692478),(863,2454431560583041301546289728946210),(867,4612194984015730008106),(876,127005874872383),(885,4612194984014522073136),(893,576510785451679773),(917,12215009334),(919,12483444794),(921,12886097984),(923,1196110),(925,963869287847886934),(927,14630928474),(930,576493741612023834),(934,123617277192009961460531234),(938,11437499272096421175334),(940,1135006073687965820),(958,1049440979571277993),(1044,76171477310752275358351477),(1045,1504246261309063238),(1047,196819561537571),(1048,9298280542513911234761),(1050,3383655),(1051,1117019161626460249),(1052,1585403418477854812),(1053,12987642871347265142875),(1055,3449209),(1056,309521584070535900716010537016),(1058,8043325401174595018807),(1059,4722884429816101527578),(1062,1657386792527921231),(1063,124806650757288),(1064,846820508149126327687409426454),(1065,183623744045073),(1067,1135043460169924701),(1068,12987642871351694524544),(1069,4722911475605067776056),(1072,120411020517523),(1076,1121528812863496361),(1078,981851245260513335),(1079,9187505475537685840044),(1080,133603012305043),(1081,1080983767806247005),(1082,1049465169229775018),(1083,1089970077414260850),(1084,15052993573043099418649),(1086,1585337443686146125),(1087,4722762847470978908182),(1089,1080992019110355112),(1090,11437526296992653131814),(1092,132506722082992),(1093,14430118089),(1094,15436751047),(1095,1121528814205984944),(1096,127558852821175),(1097,1121523864993988761),(1099,297137347494716231541116469282),(1100,16912629884),(1101,11806492703664571375664),(1102,3514721),(1106,9150666051479267631272),(1107,3449175),(1108,4722848418062922276926),(1110,15503646898),(1111,1117010367546597430),(1112,2892119),(1113,3416445),(1114,1121530462063755417),(1116,14315123807345938333762),(1117,1499282),(1119,132504104698040),(1121,3383631),(1123,9298023770806375309376),(1125,1089968428213485680),(1127,136351656714294),(1128,1049444828667314345),(1129,118211594346663),(1132,8486340029205837258813),(1133,864793938631483456),(1135,1693419988129865753),(1137,16644964481),(1138,16711983288),(1139,102816686727315),(1140,132505715417264),(1141,3481969),(1142,1116994424628682904),(1143,3449203),(1144,3383667),(1145,136123914015001898205888760669593382567946),(1146,9298244482376448442537),(1147,1135039609061081193),(1149,1085473625619234989),(1150,127008761233591),(1151,9150454357005060964520),(1155,1558295504352665629),(1157,1558314196654440474),(1158,3416435),(1162,1116976274834137143),(1164,14429134919),(1166,1878064273109434418),(1167,1121528813870399654),(1168,132502963167313),(1169,119852807749660),(1170,13651108582383788974135),(1174,1117027414004408500),(1175,3481963),(1176,11585073225236054728730),(1182,1085494518957547718),(1184,14020088508102268911676),(1186,1135026965079121974),(1187,15436800210),(1188,13577366650333239574576),(1189,3449191),(1190,7084252354570109820987),(1193,12282282035),(1195,1026919682631073959),(1196,1035933475129811008),(1198,136903694680169),(1201,3122240455364105195389349438561857214248787978),(1202,9298280542513307254996),(1204,111225898279992691517685777),(1207,136905573990569),(1208,101167352160403),(1211,145657470096019569166547312004427082432546),(1212,562999986703908926),(1215,1085497268139204777),(1217,13356005721448725102666),(1218,1121528813870252208),(1222,8892375597952793968813),(1224,38689020824942297481789462),(1228,1657386792527913033),(1230,1085494518957400233),(1238,11806492703664235683857),(1240,1121530462130856089),(1242,1035946675981140168),(1246,13208413754460270772294),(1247,127008962789590),(1251,1121530463808970968),(1252,133602945056915),(1254,623997044361407791257462694068),(1255,126450682961999),(1259,1121530461929537689),(1260,9150566931049000927325),(1264,139101174431917),(1267,1540278906819895321),(1268,1666466560019808338),(1271,13577366650333239771215),(1272,9187564043226314358984),(1273,940909693458729988909940834361),(1274,11437499272096421175318),(1277,118761684885575),(1278,132506989699153),(1280,132506990485703),(1281,132506990485680),(1282,128108541165735),(1284,193521630511183),(1286,13318999609771288756258),(1287,1094480274849579072),(1289,127008761258150),(1291,105565600006207),(1295,1135039612752437449),(1296,9150404784419448447030),(1298,1089973376687325330),(1299,136901546647641),(1300,136905572950073),(1302,119852807888975),(1303,1121521666105204940),(1306,1441220604597854256),(1308,1139547610493149365),(1312,127008761233513),(1313,102816619479187),(1314,1135041812513849533),(1315,193521630543951),(1316,119305400967230),(1319,132506990280785),(1320,1035946675981058131),(1321,11806492703664504217625),(1323,921139219441970303187357958226),(1326,6863008549519725232191),(1328,123616834470152191827386402),(1330,7464543302034975121872213387386988),(1331,2434178864865653283477311055216692),(1332,133605160050835),(1335,13208332681419164295238),(1336,13355924648406880313355),(1340,138553095594000),(1342,34760011924705551545983001),(1344,1139547609419415733),(1347,13761568335255637671942),(1348,106115220611121),(1349,1135041812513890484),(1350,1585335795895197713),(1351,819754099772031030),(1352,13651153631026661310546),(1353,100060994592822),(1354,139104396050625),(1355,1441187619047702584),(1356,102266393952422),(1357,136902151209129),(1360,1012672735531866483567863734306),(1361,981870485908709403),(1366,126458535796883),(1369,132502762340498),(1370,1026919682899542184),(1371,13208386729564038815782),(1372,981886985562701887),(1374,74960522106096258035064984),(1375,837768498281513018),(1376,15504023766),(1377,864790096045736000),(1378,133606099574931),(1379,1035927981665894568),(1381,1135039612819210412),(1382,103916399624358),(1383,12483764393),(1384,8043645166094993940544),(1386,1116978479696125980),(1388,131953609809974),(1392,1117012564556595289),(1394,981890284097585215),(1397,837755298839748666),(1399,127558852501670),(1400,1135012671428460607),(1403,1745105),(1404,1504258906229694481),(1407,126458334470344),(1408,136904701657257),(1409,9335151509361906786461),(1412,117657945587801),(1413,12349530258),(1416,73148498557335158279037108),(1417,1121528813870317752),(1419,117657945448526),(1422,1089954680358510679),(1427,9187564045974489211056),(1430,16912449617),(1431,10469646364),(1434,15906324651),(1435,120960977551443),(1436,130304611582118),(1440,12885565504),(1441,127008761364663),(1445,16175112368),(1446,1121521114201645228),(1448,98967590600810),(1449,1026919682631098536),(1451,8486484121854260568154),(1454,6862873409089941520442),(1457,1000293334991506301463919132706),(1458,16711983320),(1460,12550865079),(1463,14942425704639981224002),(1465,19940793260981850140194676532354359330),(1467,1324114368224616471),(1468,1914089222441812010),(1469,119857237172240),(1470,2535548816574497813508442351271970),(1472,100617260572735),(1478,27717009470),(1479,27717009467),(1480,1121529912375124149),(1481,576496490592534576),(1482,576496490592567352),(1483,132504104640691),(1486,10884029392041627942946),(1489,28992077886),(1492,1116992768381034553),(1493,74960116241692341310070841),(1495,1080962878159519856),(1498,594245071879327059109264850984),(1499,1135039612819316912),(1500,138553095700573),(1503,869262905857409130),(1506,16913399937),(1507,981883686357368922),(1511,1116994972370542650),(1513,1139547609419407541),(1514,1135043455740772441),(1516,138548934844494),(1519,1035911484024758359),(1520,1135024764043100249),(1526,16241279057),(1529,981886983817895994),(1530,1135039612752240809),(1534,1080981568514555993),(1535,131951864979484),(1537,963872585039945786),(1538,963856092365529116),(1546,69823878815973622005727400),(1547,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc40c80510255 0x5443fc81bf039e 0xcc0958666802b 0x258c40c805d00a2) (w 0x20540a8801504d6 0x8c3fb87f90dba 0x14ec09e80690c62 0x230c32285a1000a)) (q (w 0x15c30984030c72 0x4f41d786dc802b 0x54354401780ae 0xc7c20186391186) (w 0x15c011813d002e 0x169c4fd83c8802b 0x4ac45f401985ca 0x9c40a881908da))) (q (q (w 0xcc00480190ff2 0x4f41ca83a9073a 0x18e431588c30146 0x66011855d0816) (w 0x6400a82dd09b5 0x1409e8017063e 0x184c1e080a102e6 0x1d1a00ac53b00ae)) (q (w 0x6605580af058e 0x5414385a70f65 0x18e4461865d0032 0x157400b831f0816) (w 0x14ec0508173027a 0x1c7a00ac3c100ae 0x54012c6c30832 0x2840b9813d0aba)))) (q (q (q (w 0x561e080570a76 0x1b9a013c0f31599 0x5438086c109aa 0x5602b80a30142) (w 0x80c27082d10965 0x2fc2ff8545065e 0x2b2c2428307018a 0x8c29d84bb097e)) (q (w 0x1426a88148053 0x2840b98025002e 0x15c2ae83c10a76 0x5440144005827a) (w 0x102c31d88b3000a 0x15740128017063e 0x2840b980a3027a 0xf0402b853b0c26))) (q (q (w 0xcba002c0150892 0x23b200ac535052e 0xc1c2ff80150146 0x8c25d84bf1596) (w 0x14ec287883a802f 0x28c29d8261000a 0x22fc084886e804b 0x144230812b158e)) (q (w 0x5c5a58023004a 0x1a0c43a40178a76 0xf040b9840e804b 0x5ac09384bd0626) (w 0x1429d88bf04c2 0x1b0c56a866c8053 0xbe1e080831546 0x13241fe84df102d))))) (q (q (q (q (w 0xf2c07e84790662 0x12f401782110426 0x22cc2a4854b090a 0x18e431d858d0c56) (w 0x98400288590c8a 0xbe1e0853b02e6 0x2f3c37781cf03e5 0xbc3ad878d0e1e)) (q (w 0x2e5c12881970146 0x945fa8029156a 0x88400b8b4b0046 0x14ec45f8bb70892) (w 0x17d40858ac6804b 0x2edc012805108c2 0x5c011853b117e 0x14ec2b383b2804b))) (q (q (w 0x159c0884029800a 0x78c1c88028805f 0x48425e83130142 0x7ec437851f10ea) (w 0x945a5802308c2 0xa6348851c804b 0x11fc3388a61098e 0x1aec497848702b2)) (q (w 0x8a41b58ba30b1a 0x298401440318056 0x299c25640298056 0x11fc3388031098e) (w 0x1aec49788eb02b2 0xdac1b28ba30b1a 0x97417c802b0452 0xb044bb4049890e)))) (q (q (q (w 0x12b40e382f90092 0x1aec47582750dd6 0xdac1b28ba30bf6 0x121c12e802b0452) (w 0x11ec41587cc8093 0xc3c176404b8c36 0x12c26889830786 0x200c3dc8609057a)) (q (w 0x1aec49785e90c36 0x128c1c185df121a 0xac114836b06ca 0x1e34080848704ba) (w 0x104c069404b8c22 0x12a4025828f05fe 0x298412e86bb125e 0x128c1c184870052))) (q (q (w 0x5043a9813b0f1a 0xc5c3e6404b9006 0xa40af804b0d0a 0x1d4c024803114c2) (w 0x128c1c188030f72 0xac114836b06ca 0x1e3440c848704ba 0xa40e0839e8053)) (q (w 0x128c1c18ba30bf6 0x1ea014c78d0056 0x208c469868b054e 0x6fc0878871008a) (w 0x3744088605172a 0xec3d28135019a 0x82c40c802b0046 0x3f409b87cd0f1a)))))) (q (q (q (q (q (w 0x12618f830e8063 0x70405c85810022 0x1dcc40187b90ea6 0x1c1c033866c8023) (w 0xdc00887a50146 0x3340d481af01ce 0x1dcc09b87cd026a 0x17bc30c8ba30bb6)) (q (w 0x1fba008c78d0056 0x2e8c13084d70a5e 0xac2eb85db0c32 0x12e3e688190f1a) (w 0x1c1c0e181cd11e5 0x12c0d481af0146 0x40440187b90ea6 0x1dcc106881901fe))) (q (q (w 0xd4066878d0056 0x8c07e81350c0a 0x99c29788268097 0x12c0a8881f065a) (w 0x28439280830fde 0x12e37188190f1a 0x42026c02b0d65 0x1e94371804d0062)) (q (w 0x40407e804b0076 0x82c106881901fe 0x2bc23f40118f1a 0xd7403540318156) (w 0x14412401b8036 0x1e2c29b85310fda 0xc64304404b8056 0x21e4240864b07aa)))) (q (q (q (w 0x1362f4889d10fa 0xeb200bc151002d 0x7dc0cc4055863a 0x16608e8ac680af) (w 0x19e41183a906ad 0x1fb2034c0bf0ef9 0xdfc187406b8a5e 0x782037c4e5063a)) (q (w 0x22b203ec12508c2 0x18a43ee4081830e 0xe5404f87cb163a 0x17bc30c83db0e46) (w 0x1054025864b081e 0x60c5ca406b80d6 0x226530874d06d6 0x21dc110811f158d))) (q (q (w 0x64c0fc837706d6 0x1484294896509c2 0xe54283845d085e 0x11241d6872307a6) (w 0x1e8c0118b6f0cb2 0x192c16184f50112 0x1a1407487b7081e 0x20945c686731292)) (q (w 0x12c20a881700d6 0x1c8c033874f0ffe 0x192c0358825075a 0x1c8a035c4150096) (w 0x14bc3f683db013e 0x192c41183a90e0a 0x23e20a804b081e 0x3d429786310fd9))))) (q (q (q (q (w 0xe542f78619011e 0x207420a804b0c96 0x1f2a047c81700d6 0xe443ee40cb854e) (w 0x203c1ca829d0196 0x32c18787ca8197 0x12c32585ef0c32 0xddc04e40cb882a)) (q (w 0x271c14d8bb71596 0x32c17d8461111e 0xf4c1ca88011062 0x1c8c035881d0c96) (w 0x103c0478825075a 0x1c8c03384150096 0x192c0478825075a 0xd8a033c4150096))) (q (q (w 0x21dc25884af02ee 0x5440a4814d103a 0x1ae09b87b70e9e 0x1e8c3598aa11725) (w 0x1edc3a784f500d6 0xd7c5c686730ffe 0xe940338137081e 0x1ae20a804b0c96)) (q (w 0x1dc40df83ef00c1 0x19c09b86b51726 0x1e2a030c4150096 0x14c439187ed0df6) (w 0x1843d180a50a5e 0xea4382806b104a 0x1054025864b1046 0x12c40fa895c80c3)))) (q (q (q (w 0x5240a6881d10ee 0xe545c6867302a2 0x4dc20a804b0c96 0x21da035c06100ce) (w 0x112407b84b11196 0x23e09b8a810a52 0x28d43f685370f15 0x6fc047882507b2)) (q (w 0x18403587a31726 0x103c1ca8067026e 0x2e3433985f10c96 0x12e5f6804b082a) (w 0x19aa030c2c10595 0x293c18740678046 0x3e43c985ef0c32 0xa7406e85170076))) (q (q (w 0x8c1f7841711fa 0xc444308ad080d7 0x1e7c06e8793017a 0x186401188fd053a) (w 0xec035851f0bde 0xfbc20b88910a2e 0x2ce408580bb0046 0x22b410e80dd025e)) (q (w 0x23e278832080d7 0x153c3d086cd0f26 0x4dc1f788ad030e 0x112414e806b026a) (w 0xec20b889111fa 0x1ae01180dd0f36 0x3740358023141d 0x1c2400286f880d7))))))) (q (q (q (q (q (q (w 0x32e299804a813b 0x12a069c2330d61 0x2af456540db8a6a 0x3ce0118151176e) (w 0xe7a082c45b0b4d 0x1c0a087c22913e6 0x15b42b887070aae 0x1dba088c5670e12)) (q (w 0x15c43f5411f8ae2 0x1fac4398a7c824f 0x1743b741438ede 0xc7c43f41498e06) (w 0x15b4206414d854e 0x163c5bd840882b3 0x6762b8868082d7 0x204a0d0c5670eb1))) (q (q (w 0x159c3dd41a38ace 0x201a0f9c03b0aae 0x159c37241fb8ace 0x91c12281a08417) (w 0x44401d420d8076 0x8c2b387748223 0xe0401942178076 0x90626c838e847f)) (q (w 0x1e3a123c56d0f19 0x159c39342518ace 0x2fc284815284bb 0x99e2ab8023018a) (w 0xea135c25308e5 0x95c13542758146 0x14b4025426b8076 0x5544688a948507)))) (q (q (q (w 0x15c43c441558076 0xa9e2b88720851f 0x2032160c571175d 0x15c43e442c58ae2) (w 0x20c297812685bb 0xbb60fa82c085cf 0x1fc218bc5670fe1 0x7d40d0431994fa)) (q (w 0xbb219cc03b03f2 0xa6a176c03b03f2 0x64c2ac830515ee 0x280c25e8b4b117e) (w 0xc1601d88e302a2 0x55418282750405 0xec47188bf0046 0x11c430c84d682ab))) (q (q (w 0x11d406687550bae 0x14bc1238b390096 0x8c46785310a5a 0x22fc0a8819d037e) (w 0x556471803b02aa 0xea101c1f51501 0xf6c0c643058142 0xd3c16e818d85ca)) (q (w 0xec2ab8305054e 0x14bc173812702aa 0xc14153819d051e 0x14c401d81550aae) (w 0x55601d8281024f 0x238c16ec0691529 0x9ac0aa803b0496 0x1a4291426b824e))))) (q (q (q (q (w 0x23bc26684e10496 0xb14209815f0bca 0x24c40ce84171602 0xbb4110852d0096) (w 0x95c13585570582 0x55401d812704a6 0x9ac2ab82a705ce 0x55601d812704b2)) (q (w 0x8c4678557023d 0xa3a08fc1550076 0x49c125811f0aae 0x92c08f82470076) (w 0x98408fc03b024e 0x5560a88bc4824f 0x2f12123c11f0076 0x134c03e424b823e))) (q (q (w 0xb4c44585210672 0x2614197829711d2 0x49c08f846105f6 0x8c123824b08ca) (w 0x1f6093811f0076 0x149443481970341 0x49c08f8339050a 0x68601d824b02a2)) (q (w 0x54408f80510419 0x682106c1270076 0x6a0d0c07d023a 0x11fc268837b05ee) (w 0x243441784350906 0x174c328892f0b3e 0x1740d585d70bb2 0x4440fd81f301fa)))) (q (q (q (w 0x82c050825d04ea 0x12ec224810d037e 0x85c084825102be 0xd5444781a30826) (w 0x6740a88a9b03ea 0xec0d088bf0672 0x92c03e855d023e 0x2bfc01941a3824e)) (q (w 0x223c50180230346 0x1f454d81f506aa 0x92c0d088bf02a2 0x2ea0d1c1270076) (w 0xce40d1804b14d2 0xec0d088bf023e 0x6a05dc1270496 0x18ac4f383ff05c6))) (q (q (w 0x191431c85a10c42 0xcc5f0805d080e 0x5cc01287570176 0x68c0258533062e) (w 0x12ec128819d0626 0xd540868109097a 0x2a6c0df81f50672 0x97410581a1117e)) (q (w 0x85c13a80a10222 0x92c0a881f303f6 0x49c08f803b0046 0x2c9c45f401b80fa) (w 0x49c01d811d0242 0x1a4a00dc01b00fa 0xa14106802302f2 0x47c01d801b0672)))))) (q (q (q (q (q (w 0xec0aa824b024e 0x22a43f7401b823e 0x1a6201dc01b1032 0x24bc23e86a30a7a) (w 0x6c17280050bde 0x1704537810480fb 0x40c2e285c30556 0x17444a582e508a2)) (q (w 0x7c48540bb8036 0x1f41a083370176 0x24bc23e848b091a 0x17a42f784510c66) (w 0x209c3f7800505ca 0x206429885370826 0x1ee440885350096 0x6c3e682071006))) (q (q (w 0xc4415c82ae80fb 0x200c3dc80010076 0xc4205dc7ef05ca 0x17142e185c10546) (w 0x1ee424580bb0206 0x44c2f4861b1006 0x24bc16382e508fa 0x2ee00d87ef0bde)) (q (w 0x2764127824d05c1 0x44600d82210a92 0x153c25e83130075 0xfd4355881f090a) (w 0x2e3435388050b76 0x5b430241138036 0x1314088821f0226 0x126429888270176)))) (q (q (q (w 0x130c3e68207082e 0xcdc1a08b8d0d4e 0x1f421787ef067a 0xae418840bb8036) (w 0x40c2e185c10076 0xf1429e8161003e 0xf3c127821f02ae 0x18cc1ee89d907be)) (q (w 0xb942f486a30c36 0x14d402588190176 0x1f3410388030f72 0x1fbc00282e1021a) (w 0x135412f40bb8036 0x40e40c80a10e4a 0x1dcc0b788ad00f9 0x1b8c08187a504d2))) (q (q (w 0xc7c01d407d8c0a 0x1b8c3e6807d0a6e 0x1f6562804a8077 0x2ae4081c6130f1d) (w 0x6c2f441118056 0x57c0e081068227 0x130c0ba410781ce 0x47e27e804a823b)) (q (w 0x105a093c4c30a05 0x6c13d41558986 0x676261835282eb 0x10220d0c01b0819) (w 0x6c28a41a38036 0x7d600d851083e7 0xd420fdc01b0a25 0x6c25742078986))))) (q (q (q (q (w 0x83600d85448417 0x12b210bc01b0a95 0x6c2a342478036 0x94600d840a8497) (w 0x14e212bc01b0a91 0x13ec025425d8986 0x98600d84b084bf 0x24b2135c01b1135)) (q (w 0x6c43f42758986 0xa3e261896484f7 0x1732151c01b0901 0x6c4c842a78036) (w 0xabe00d8b8c8557 0x2e8a15cc01b0b9d 0x6c2e842c18036 0xb4e00d85de858b))) (q (q (w 0x1a8a170c01b0bdd 0x21c402542e38036 0xa5e261829685cf 0x2e3a176c01b0d79) (w 0x6c52942f78036 0xc5e2618a24860b 0x291219bc01b0c95 0x6c34543398986)) (q (w 0xd0600d86988677 0x103a1a8c01b12d1 0x130c41443538036 0xd762618a8a86af) (w 0x1aca1b1c01b08f1 0x6c37d43778036 0xebe00d84928707 0x26b21e0c01b0e89)))) (q (q (q (w 0x6c41c43c38036 0xf2e00d88468793 0x2c421e7c4c31399 0x6c42c43dd8986) (w 0xfd626184ec87bf 0xbf21fec01b10b5 0x6c03142fd8036 0xace26182b280c7)) (q (w 0x7620eac4c303a9 0x130c2bc41d98036 0xc06261830087ff 0x2e4a203c01b10f9) (w 0x130c31244098036 0x10365c8804a8817 0x852207c4c30a09 0x130c28542158036))) (q (q (w 0x6c2b044158036 0xc6e00d831a882f 0x58220cc01b08a1 0x6c53241618036) (w 0xe5e00d83968837 0x5c2199c01b0665 0x130c0d341718036 0x111626185c8834f)) (q (w 0x9f2228c4c30abd 0x6c1d9427d8986 0x35e00d80d68767 0x1d21e2c01b0789) (w 0x6c32340758036 0x10f600d843c88b3 0xb3222dc01b1729 0x6c31742cd8036)))))))) (q (q (q (q (q (q (q (w 0x11b600d84a688bb 0x12a0bec01b02f9 0x6c0b2445588aa 0x130c32441658986) (w 0x13600d804c88e3 0x19b2164c2c90095 0x130c1b344738036 0x11d64e4804a86cf)) (q (w 0x22223cc01b0b65 0x6c04740898036 0x11ee00d8668811f 0x43a082c01b0209) (w 0x6c0a6410f8036 0x6e00d816a829b 0x72025c57d0095 0x6c4020807901e2))) (q (q (w 0xf441da8240803b 0xb62078c1f1116a 0x14a408e801d0082 0x116a00ec1f117a6) (w 0x5e445f411d844e 0x2bc20b5c55702a2 0x145a0bccae5000a 0x6b43cb424184d2)) (q (w 0x9c5db41ad8f3a 0x9e0a88b4b0aa2 0xcba134c0bf11e9 0x12ec0798307052e) (w 0xb660a880a3097e 0x1184437810910e9 0xc1e0a88b4b0046 0x5cc15786390791)))) (q (q (q (w 0x36c16c83070a6e 0x28c01388bf0012 0xd4a013c5310142 0x2a244a442d982e6) (w 0x14fc00287eb06e2 0x23ac31c88c30012 0x94431d88b30c7e 0x28429b817305b2)) (q (w 0xdc60138531069e 0x12063f480051035 0x28429b82d906e2 0x9e0138531069e) (w 0x3216cc2af0d4d 0x44c30d873710a6 0x1cdc17280270482 0x3429b873e801b))) (q (q (w 0x654029400d8c0e 0x11c03983750136 0x72c4204073871e 0xe5405383b50176) (w 0x2ea04dc79f0482 0xe4421f82710d62 0x2d4409181350136 0x1e7c06d82410336)) (q (w 0x86c110881b004e 0x14c429b87e9096e 0x2ee0e582648137 0x2ec40c88b5014d) (w 0x12dc38f809b031e 0x1e7c29b87e90482 0xd2419c881b004e 0x1264298821900e6))))) (q (q (q (q (w 0x1ce10d80db02aa 0x1cc126824f16a1 0x86c06d81550932 0x2b1c028881480e7) (w 0x72c09b86971032 0x86c039845b06ee 0x34120819b0442 0x1ce013879f0a62)) (q (w 0x25bc40a83951411 0x23dc0fd409b80a2 0xec0e584e308c6 0x103c04d40bb9036) (w 0x10c4190409b8182 0x48e36e869706a2 0x2b2c0f185190721 0x13841a08123102a))) (q (q (w 0xabc339880b0f8e 0x132091c1130c36 0x6fc380845b0e9a 0x2d4c091819900ae) (w 0x42409780bb0136 0x18e434a821f0786 0xcc402180450be2 0x1fa41208947055e)) (q (w 0x1fe436e80270f3e 0x1f1c3a387b30fee 0x138c0fd40579036 0x205448f803b0396) (w 0x1b7457784490ae6 0x14c440d80db02aa 0x206204dc6950ce6 0x10fc442835d0a46)))) (q (q (q (w 0x6a41c9838f037e 0x87c0ab816d008a 0x161c04d80cd0266 0x9040cd82af058a) (w 0x15c3e380270f3e 0x1cc29b80db0a62 0x18c43f54045801a 0xd3c29f86850f92)) (q (w 0x1ce0e4845a80af 0x186c298853700ad 0x1b9202bc2410226 0x26e3e781eb10a6) (w 0xa8c19b831f14f1 0x2ec2fb86d08177 0x78c1c883950136 0x18e430d805708c2))) (q (q (w 0x14dc12082af0226 0x7ea02bc4490a62 0x2ee3c98ba907fe 0xe540f583230721) (w 0x1a540fd83fd09c6 0x48e089861b055e 0x2ec0ccc2af0d29 0x15c01d81cb0246)) (q (w 0x36c29b82410892 0x9c0cd866b0a62 0x9c120819880af 0x8dc20982ca8333) (w 0x116c1a08139028a 0xb0c1c783310d6a 0x66405d81f3072a 0x1cd436887cf07fe)))))) (q (q (q (q (q (w 0x19ac29880db0482 0x2ee28380270336 0xc4425f82e50fd5 0x18a414e83130952) (w 0x26a0ccc1370722 0x186c0cc83950b72 0x2ec09181130d6a 0x14c406d85370482)) (q (w 0x2ee02b80270cd6 0x28bc444834f066d 0x66c1ca83b500da 0xd24147406d8482) (w 0x4dc0364123871e 0x2ec01d81230812 0x19ac29880db0482 0x1c22036c057004e))) (q (q (w 0x224c1ca86430c6e 0x72c0e4803b0246 0x19ac02b806d037e 0x90429b80db0a62) (w 0x360068045004e 0x7b2013c8bb0e55 0xb94364817d07b2 0x1db429b87650ec2)) (q (w 0x87c110845a808b 0x5bc52181bf0266 0x11447380670bc2 0x84a006c00d004e) (w 0x20c1f0823306c6 0x15e18f8352808b 0x122033c3d90d9a 0xd2c1c986cd053a)))) (q (q (q (w 0x186c39980670f2e 0x1e9c50b87930226 0x15c3c94049801a 0x19e189825080af) (w 0x1d6a036c15f054d 0xd9a05dc02b0a62 0x104c5bc412381ba 0x1f143e3816f85c2)) (q (w 0x2d5c23f417d827a 0x586170892f02c2 0x28c45f819100a5 0x2cc0bc80470142) (w 0x341038133037a 0x874250849f0532 0x58459a85310436 0x14e09080fd090a))) (q (q (w 0x48402985370215 0x14e24280fd02fa 0xe540b0c40b1369 0x120440d87e90c6e) (w 0xa6414980530a6e 0x64609085310942 0x206427081fd0a49 0x2c245dc839b0cc2)) (q (w 0x6443ec82ed072a 0x14dc240881b0fd2 0x5f4090842b0a62 0x14c405848501fa) (w 0x2f2029c1210216 0x14c0aa800d0266 0x1dfa029c1210216 0x1ea081c02b0206))))) (q (q (q (q (w 0x36c085417d8722 0x1e12029c12100a6 0x2a62085c7870676 0x21b415341218a62) (w 0xa0c3f7876502be 0x14bc298877f0056 0xdfc26889530323 0xa741c8807b06f6)) (q (w 0x104c13c89bd072a 0x1fa40aa80f90fce 0x243417086510fd6 0xac14187ef05a6) (w 0x6fc29785310efe 0x6662258ab681f3 0x1d543b288a50fce 0x6fc07c80cd01de))) (q (q (w 0x176c3f587e902aa 0x1fbc17086510582 0x14c43bf802b0506 0x221442240f98a5e) (w 0x3743b2815f0eaa 0x1fa406681990fce 0x194416085db0fd6 0xac14187ef05c2)) (q (w 0x78e29785310efe 0x110c05f80f70241 0x5540cc87e70716 0xb8432887eb0fd2) (w 0xa0c0f1802b0fde 0x66629785310efe 0xdf40bec29d02f9 0x9e44de84d1072a)))) (q (q (q (w 0x7ae14185310826 0x110c034c0f700d1 0x6940f587e70716 0x1d940c8815f0332) (w 0x243407c81e30376 0x1fbc17082d30ca2 0x1fac3f4828302aa 0x14bc298877f0056)) (q (w 0x88c115892281ef 0x3f42df820f0b22 0x48409a80d5021a 0x1f8c39e813701c6) (w 0xa0c160858d02be 0x1dfc01580cd085e 0x1b5207cc52f0a62 0x1fac14e87bf011e))) (q (q (w 0x111c22480f90a5e 0x6ac066800f0886 0x176c0af81550eaa 0x1dfc01582830582) (w 0x2a1a047c52f0a62 0x3e626885550072 0x48610584dd048d 0x1a2402f861d0685)) (q (w 0x3e41ad803900bf 0x11dc26684d10aaa 0x40407f817f0242 0x23ac0af82150796) (w 0xac169890d05c2 0x3e41ad805e8323 0x11dc26684d10aaa 0x27843cb405f8242))))))) (q (q (q (q (q (q (w 0x6fc0bb81c1178e 0x40407f805e81f3 0x243417088eb02be 0x64401b802b05a6) (w 0x119c1f9801a806f 0x80c2918559072a 0x1f944f08bc70a02 0xa0c0aa8b010a5e)) (q (w 0x190c11386788037 0x153420d405f8f2e 0x88402f801b090a 0x1eb429d8037041e) (w 0x57c28387e90e7a 0x44c44e82c10b1a 0x1dfc01582e111d6 0x3e40df842f0a62))) (q (q (w 0x14bc14181551602 0xa141298bc6806f 0x1b5202fc52f13c2 0x4dc02f8797028a) (w 0xa0c0aa8b01006e 0x83a01bc1bf0a5e 0x4d43cb80fd04e6 0x14c43bf813700be)) (q (w 0x85202fc1bf0a5e 0x6c3cb82270116 0x423b820f0442 0x1a4406a85550006) (w 0x15fc2c285a30b6e 0x17c12384850912 0x110c224846901f2 0xdc0d780cd01ca)))) (q (q (q (w 0x14ec217808f037e 0x1fa43f1873d02aa 0x57c07b85070fd6 0x2274160858d0bb6) (w 0x243417088eb0226 0x1dfc015828305a6 0x11ba000c52f0a62 0x148c29282d700d2)) (q (w 0x1f9c04a84e101ee 0xb4c486815f0002 0x14bc298877f0056 0xe0403d40038506) (w 0x6e2248883086a 0x14841ca858f0da9 0x6fc0d58acf0036 0x25426884e10006))) (q (q (w 0x243400087e70826 0xb4c2ed889d0ca2 0x57c160811305c2 0xac3f587e90506) (w 0x3dc29785310efe 0xc1453082ea8003 0x7c437c802b02ea 0x2542708523037e)) (q (w 0x1dfc3f1873d0a76 0x8c3cb85070a62 0x14bc3f482830826 0x5d42e5845a8007) (w 0x6e01582e1125e 0xbe41ac83e507d9 0x4342c2869d066e 0x13841a083bd178e))))) (q (q (q (q (w 0x6fc2948523072a 0x28e4001815d0036 0x14ec224844f089a 0x1fac3f1873d0f5a) (w 0x1d94011879701ee 0x17c43f484130002 0xa0c169890d05ee 0x14bc298877f0056)) (q (w 0x6e06083be8007 0xc140ba80e30131 0x7c45e386f9021a 0x6c0dd81bf03de) (w 0x2adc21a80cd0026 0xb842f886510006 0xa0c21782f70826 0xac3f487e30e7a))) (q (q (w 0x1e5c07b85310efe 0x14bc00087650046 0x2ce458187188007 0x102422d8137044e) (w 0x14bc298877f0056 0x2f1c50984430a36 0x6fc04980f703ca 0x43b280230f2e)) (q (w 0xc3f3828302aa 0x43b280dd0a5e 0x6e29780030fce 0x1f9c00080dd0ec9) (w 0x6c0dd852f0006 0x629780010eca 0xa8a001c3b90ab1 0x9f200dc55907a6)))) (q (q (q (w 0xa8a01bc75d02be 0x13943bd405f97e6 0x72403640698f12 0x1b63d087030ede) (w 0x1d6c05d85371289 0xfac069408f8056 0xe1445382c4812b 0x30630c82e08133)) (q (w 0x34e2f988b30495 0x83a06acbf306a5 0x52c26040e58022 0x156207bc46b0936) (w 0x96c16b82d1036e 0x31413a849b1606 0x14640a5898c81f3 0x43624d855909fe))) (q (q (w 0x1e12090c88b02c1 0x57c3c3877f072e 0x66c090803302ca 0x3d404381630626) (w 0x156427084ff021a 0xa0c2ab82410a62 0x436297825b0936 0x43406380f707e5)) (q (w 0xc4c1e9835281ef 0x4342ab824101ee 0x24f207cc0f901ef 0x31c1f9410d9402) (w 0x43624d8155021a 0x4b418982d50d35 0x7d2090c77709ee 0x22741cd815913fa)))))) (q (q (q (q (q (w 0x115c47886950d0e 0x904298819b0242 0x156407b84e104ce 0xde424d825b021a) (w 0xc4c1cd869a8243 0x4843cb81cb025a 0x138413382410a5e 0x126c12d810d0ab2)) (q (w 0x4841c780328243 0x49c1b680f90336 0x4342ac80f7018a 0xf12090c49b04b6) (w 0xe3c019812d867a 0x4843f7878d02be 0x1564270812706da 0x14bc062819b021a))) (q (q (w 0x99c120849b0a62 0x187c07c80f704b6 0x54a07bc28301ee 0x3140cd855711fe) (w 0xdbc1c740f9817e 0x3ec03c410d81f6 0xe3c086819d0086 0x10c1ca83368087)) (q (w 0x52c25e84bb0626 0x31410082830936 0x66c120852f017e 0xbbc392404381f2) (w 0x12f4189835308f6 0x66c02180330296 0x90407b852f0936 0x4743bd404381f2)))) (q (q (q (w 0xc3a07dc7930e2a 0x18640668447053a 0x1d5406a410d85c2 0x66c08b8155021a) (w 0xc4c12082c10bb6 0x52c27c84bd01f6 0x90407b852f0936 0x10c08b82830a62)) (q (w 0xf2a021c0f90336 0x1e7c3c38083044e 0x3dc29787e90e3e 0x3ee141853101f2) (w 0x104c11382c70e31 0x24bc60b820f035a 0xb0417082150b1a 0xa086c15f0482))) (q (q (w 0x3f408680f50a32 0x31c05f8ac70bea 0x21c07c80f70a5e 0x3ec0cd82830086) (w 0x52c24d84bb097a 0x196c0cf85548007 0x71c2d885850d1a 0xc4c23c40438382)) (q (w 0x1c3c3bf814b097a 0x14bc24d85310006 0xe07c824101ee 0x21e05f8109158d) (w 0x3d60d58b770351 0x1d841ca8a93066d 0xac29b875a81ef 0x3dc05d894481f7))))) (q (q (q (q (w 0x2ec07d80f68177 0x3de22486348177 0x121c22483f10495 0x22cc31f88eb13de) (w 0xda410340fb8c76 0x1b2c33f86ee821b 0x1e343c7870f0ef6 0x1dec02a8788822f)) (q (w 0xb1208ec78f0e1e 0xbec14d412191de 0x64c1c641278776 0x53c0a58b13138e) (w 0x56644e81a282a7 0x30520b0c33d13cd 0x2b040f781e5169a 0x5960e58a9682c7))) (q (q (w 0x26fa0c8c0d906cd 0x9140c88ab5109e 0x61c14241918502 0x4cc0988957043e) (w 0x55456080bd01b2 0x5b405840bd8322 0x2c20b6c133043e 0x654292810d008e)) (q (w 0x63c0cb81890a6e 0x1c441f086b0808f 0x1ac2086c7a70f2e 0x5943ba418782e6) (w 0x5e416085fb030e 0x5e4023803b021a 0x5b4110823b0a6e 0x3740988ac112ae)))) (q (q (q (w 0x2f4298836701b2 0x27c4152864c808f 0x4f418f81a0817b 0x1e9a06cc02b0d96) (w 0x2502086c23d129a 0x121c0b7416d85b2 0xea405286fc82f3 0xac29b8782830f)) (q (w 0x1429888088313 0xac3c181890fca 0x12e4189802e8313 0x1d640c4842b0852) (w 0x1f9406480c70186 0x17545a5418f8a6e 0x31c06187591586 0x63e0c787830192))) (q (q (w 0x2b0c5a5813706ed 0x62406380c90186 0x6dc18983528323 0x644110855907a6) (w 0x6242158429085a 0xe6c30a418f831e 0x224403141918396 0x6560c78429084e)) (q (w 0x63c3fe8a470f85 0x66617b863907a6 0x6fc47281951755 0x6642ac8221152e) (w 0x10ac21682f70be2 0x31c06480c31586 0x13d20cac7830312 0x107424380891332))))))))) (q (q (q (q (q (q (q (q (w 0x5040c487af0e82 0x31c06480c31586 0x28d43fc818f0ffa 0x1ff43c18ac308da) (w 0x30c0ca8759031e 0x19cc0c480c9018e 0xa7c3c182f70be2 0x22606480c70186)) (q (w 0x6a40df85231755 0x2b0c21682c10bb6 0x32406380c30312 0x109c2148443019a) (w 0x22443b4815f0ed2 0x2243c18429084e 0xf6406587e48113 0x63c3fe818902da))) (q (q (w 0x2b0c0ca87590452 0x1e0c06380c90186 0x34044c7f90112 0x6562988088831f) (w 0x1d641ec85370fc9 0x3240638089032a 0x2d9413640898186 0x31c06180c9072a)) (q (w 0x2240c482a3031e 0x1bf4052871a8113 0x18b44f389070313 0xb14169833d114e) (w 0x1cec54a80010506 0x29743c187690852 0x22401180c70a62 0x59a0c7c0c30192)))) (q (q (q (w 0x1fd422087c3053a 0x20120b3c429084e 0xe445b2829d137a 0x10ac216801a832b) (w 0x59c2098195072a 0x43fc82e10c32 0x14c452e82c51296 0x30c0648023018e)) (q (w 0xa0c2148a950ffa 0x1c6a00dc089031e 0x88412c83cb0106 0x2a5400082830036) (w 0x1e0c01187690852 0x1f9200dc0890a62 0x8c52e80cb0c6e 0x30c00d87590112))) (q (q (w 0x20120b3c0c9018e 0x59c1ca8b65030e 0xabc35380450e36 0x16343c182d30c5a) (w 0x297406587e50582 0x1d643fc80890046 0x32406380c30036 0x61e2ee808882cf)) (q (w 0x156c0e780950311 0x1da400d8759037e 0x31c52e81670f06 0x30c06480890046) (w 0x13345b78b62812b 0x5e4209899901fe 0x1d0420e87f9090e 0x57c00d87590f5e))))) (q (q (q (q (w 0x59c3c182f70ce6 0x33c52e82c511de 0x10a40668443053e 0x32406180c7084e) (w 0x62604480230ed2 0x134405c80390b01 0x104c27582310202 0x10742b2816d02f2)) (q (w 0x1da40af87af0e82 0xb1447780890046 0x5e65248b648203 0x33c0c481010ff1) (w 0x10a40668443053e 0x27d43aa800f084e 0xb042ed8769012a 0x1e0c0118a5d02ce))) (q (q (w 0x31c061801b0eb2 0x1ff2007c0890192 0xd5a007c00f030e 0x61c3fe856502f2) (w 0x1f943fc800507b2 0x1d64007853701b6 0x32406380c30036 0x6e23d87a4801f)) (q (w 0x226086823d0eed 0xa6a04aca7904a1 0x3c00540c3801e 0x31e0078a2e8017) (w 0x1542064c00f076d 0x3c5a94101801e 0x59e00781fc821b 0x8ea0bcc00f10dd)))) (q (q (q (w 0x3c1c64187801e 0x4ae007812a8313 0x54a093c00f024d 0x9a4202400f801e) (w 0xddc1b28b7282a7 0x5b61b5816d08b6 0x63e145828d1521 0x14dc24281730419)) (q (w 0x112425d80f3014a 0x1a5435381bf03f6 0x23c40a88101117e 0x1eec5fa84e3031e) (w 0x29628380db0a62 0x1eec29b80170f59 0x29605287b90aae 0x406089861b0621))) (q (q (w 0x2943bc802b0f52 0x402052c289050e 0x904080c289050e 0x2492052c7a9014a) (w 0xe220c7c28b051a 0x10d40d284491126 0x1bcc162894b0876 0xa1c0e581c90f72)) (q (w 0x6fc05287b1051a 0x1c4c1f580b6832b 0x2843d587bb0de6 0xa2c00685310146) (w 0x4020ccc101016f 0x4060cc87790056 0x10d4415805b08f9 0xb844a58619125e)))))) (q (q (q (q (q (w 0xa341448287058a 0x2943d881010482 0x6540ba405b8f66 0x4dc16085fb114e) (w 0x252c21a84490976 0x11f42428287058a 0xa3409e82e1125e 0xa2405287b10f66)) (q (w 0x5443c8410180b6 0x112424284bb0202 0x252c497843508fa 0x16c09e82c505c2) (w 0x1ecc1468289050e 0xb1202dc0a50f62 0x4840c740a59296 0x2dc12041018056))) (q (q (w 0x1eea05bc02b0ef2 0xb8449789830a62 0x1ed414682890f66 0x1de2090c0b700b6) (w 0x1eea080c1210202 0xb8449789830506 0xa3414481010f66 0x16e05b805b0f6a)) (q (w 0x14145828912f1 0x32c3d682830f76 0x4061ca810e816f 0x1bca090c91d05a5) (w 0xac3bc839d0372 0x1b3a0c7c05b0ebe 0x1eac0c7830b063e 0xac09e87790bc2)))) (q (q (q (w 0x1d7c1458289050e 0xa34090418f80b6 0x63c0ab80b70516 0xa1c052843a816f) (w 0x22b43d840a5851a 0x2dc0de80cd014a 0x16e02d875f031e 0x1062052c4e11451)) (q (w 0x44205bc51712b2 0x2ae2090c0cb0506 0xcc02e83850a5e 0x28c5e7875b0dde) (w 0x29720c7c02b0aae 0x2445f825305ba 0x1d6c07c8151031e 0x36207cc1210056))) (q (q (w 0x28c5e780f91162 0x366011802b0aae 0x5343c281550179 0x241168c0300ba) (w 0x1c3c1f580cb022e 0x1d6c37786cb0f1e 0x40c050813d0046 0x2f601580a301b2)) (q (w 0x2f445f830100b1 0x1d6c065811702a2 0x36408180a10046 0x2a6202cc02b0146) (w 0x12ec224878702f6 0x76c10b8785090a 0x297445f81970442 0x20d40a8805902f2))))) (q (q (q (q (w 0x32c08b863b1166 0x1c3c1f582510c72 0x1d6c365831f0f1e 0x40c050813d0046) (w 0x16601580a301b2 0x45c02c81f904c5 0x36408180a10196 0x28c011802b0eb6)) (q (w 0x14c40a8805080b3 0x86c43a40bd80b2 0x544011804701e6 0x36c05f8531001a) (w 0x16405188bf017a 0x164298815104d2 0x54c02380da817b 0x5206cc00d11da))) (q (q (w 0xc1c04384bf05f6 0x4ac45f80d902f2 0x28c02c8531017a 0x94200ac02302a2) (w 0x1c3c18e80fb07d6 0x543c4813d0142 0x884297878f0012 0x166015800d0f0e)) (q (w 0x92c356883f11bd 0x121c02c878d09c6 0x543c482210f0e 0x14bc3c780230eb6) (w 0xac00680a30dde 0x291c12a863e80b3 0x4dc1a7870f07d6 0x4f402c82850142)))) (q (q (q (w 0x1e3c00480150f12 0x166006802b0a5e 0x18e41a7864f0f0d 0x2ae40508aeb148e) (w 0x16400a8789027a 0x166006802b0046 0x541a7852f0829 0xac298875b0066)) (q (w 0x2f605180590046 0x1e1c0aa8a4113dd 0x18fc3c2829d11d6 0x300c0d082df04f6) (w 0x543c4813d069e 0x1bbc02e80bd0f1e 0xac3ad80590066 0x36629b80a30046))) (q (q (w 0x55424080f70881 0xaac3f3867d053a 0x50c0ac8319059e 0x5cc02e839d0636) (w 0xd3c06c8945013a 0xcc05e80a30142 0x5600a802300b2 0x32c088405981b6)) (q (w 0x1660118059002a 0x5602c80150505 0xac3ad86d90505 0x1e1202cc0150482) (w 0x27609e802b0316 0x241ee8169004d 0x904015875b066a 0xac16a4009802a))))))) (q (q (q (q (q (q (w 0x740d983ce817b 0x1040dd80790262 0x300c5c081f104fe 0x27405e83950e5e) (w 0xac3ad800900f6 0x6ea004c0150482 0x32c0814041803a 0x40a004c0090506)) (q (w 0x1b6400480cb00b2 0x904015875b0012 0x7bc1de4009802a 0x1d6c1de800880b3) (w 0xae01580150482 0x260158acf0011 0x2da4004402b8a6e 0x2264002873e80f3))) (q (q (w 0x2401585311486 0x87c0c380a6800b 0x1c400a81330262 0x1e400281b101de) (w 0x90404740058012 0x304002c005002a 0x2bc2d287428013 0x2f7c3eb40158152)) (q (w 0x1c600281128057 0x68203cc0050581 0x27618f808f873a 0x208205ec0050759) (w 0xd3c05e80c18a5e 0x229206cc09f0e42 0x10bc0aa8093096a 0x32c0cd8aad10c2)))) (q (q (q (w 0x1ce002807281df 0x23a079cbfd08e5 0x18e407787db069e 0x1c0c29b878905ee) (w 0xe5431440ef81b2 0x52423987db01ef 0x28403686df069e 0x14089861b0f92)) (q (w 0x14dc3c480ef01b2 0xeb4060406d8196 0x140368721069e 0x21cc1a7825080db) (w 0xaba036c09f00da 0x1b431c80c1800a 0x36600282a280db 0x3ca077c0dd08e9))) (q (q (w 0x1f2403686df000a 0xd3c07b833680db 0x1f24089861b00da 0x140ba406d800a) (w 0x3de002826e81e7 0x166207cc005152d 0x140d440fb800a 0x44600281ae8207)) (q (w 0x25e2089c0050b39 0x142dc4117800a 0x4ae00286368243 0xb1209ec0050571) (w 0x141694143800a 0x53600282e08293 0x16020a9c00505c5 0x16c24a415980b6))))) (q (q (q (q (w 0x5d602d829082d3 0x22e20bcc05b0bd9 0x16c304418780b6 0x63e02d85768317) (w 0x16220cac00505d9 0x1419b4197800a 0x67602d86be8333 0xcea0cfc0050d09)) (q (w 0x141a041a5800a 0x6ae00283528353 0x2d720d6c05b16dd 0x1435841af800a) (w 0x6de00286b68363 0xdda0dcc0050d71 0x141fb41bd800a 0x7ae02d83e483c7))) (q (q (w 0x15920f6c05b075d 0x141fe41ef800a 0x7d6002860a83e7 0x18520fcc00509c9) (w 0x16c00341fd800a 0x8060028596800f 0x1022101c05b10f1 0x140ee4207800a)) (q (w 0x84e02d83aa83bb 0xaa210bc00506d5 0x1420c421980b6 0x87600283968437) (w 0x35a115c0050765 0x141e240d7800a 0x1d60028074845b 0x116a118c0050879)))) (q (q (q (w 0x14166423b800a 0x25e02d8096847b 0x11b2120c05b08b9 0x140264245800a) (w 0x1432a404d80b6 0x9360028472848f 0x11e202ac00500a9 0x16c5be4253800a)) (q (w 0x416002810480b7 0x11ea037c00500dd 0x1400d4255800a 0x64600281908037) (w 0x4720b2c00502c9 0x1402b411d800a 0x266002809880af 0x1a202fc00500bd))) (q (q (w 0x140174069800a 0x5be002816e805f 0x3d2085c0050215 0x1406a40f5800a) (w 0x5b6002816c81ab 0x122002c0050259 0xf2c3ae40498336 0x9a4131412d8eee)) (q (w 0x6ec224817a84b3 0x19440a6417b8a52 0x24200425b956e 0x29c2004c7e1063e) (w 0x7c108426385d2 0x23bc0214211841e 0x81c20982250ca2 0x6040de814d0286)))))) (q (q (q (q (q (w 0x1d2c3fd88150d6a 0x99e0c7857e84cb 0x5fc134c2c3112d 0x18e407b80f31412) (w 0x10cc26640f78be2 0xbec06389c682ff 0x11841808aca84db 0xbec0638b1284df)) (q (w 0x9c40c9826c84e3 0x20604083ee8327 0x9c60df80cd0205 0x984105811b01ed) (w 0x89407181468237 0x59435a88850446 0x82e1ec81b0828f 0x2e213ac2b10185))) (q (q (w 0xa441341ad835a 0x9e62c2818a8053 0x1fa213dc2530fd1 0x14c429b881b002e) (w 0x2c244308606802f 0x1b7213fc0a3072a 0x9fe13f87c7049a 0xa060cc892103e5)) (q (w 0x1db40958bbf039e 0x1fa405187010046 0xcb440a8151102a 0x73e13f81990dba) (w 0x103425d8355158d 0x2efc12e80250592 0x5442ab8051002e 0x20643f480230946)))) (q (q (q (w 0x9ec050871e802f 0x5c40a87c7063a 0x28c58487010752 0x5e13f81cf072a) (w 0x7e00f80210435 0x1ca010c14b0939 0x6543b540258452 0x9aa0e7c7610eca)) (q (w 0x4dc4c2425d844a 0x7e4410426b8626 0x26442887be84f7 0x73c0a1805d114e) (w 0x266139810680bb 0x2292083c06b0eb9 0x65451640938126 0x21e0a58086832b))) (q (q (w 0x73e3e281f91019 0xe7a139c3290331 0x3042f881810132 0x5b213fc1490bc6) (w 0xd3419f42858452 0x206418e821c850f 0x1f343f7881f1022 0xa2e0f883ee8513)) (q (w 0xa3652383330f99 0x8ea07acb9d01e9 0xfbc14181bf0112 0x57c0a3428f80d6) (w 0x13dc090878e828f 0xcb407d41218f1a 0x13dc0fe40fb828a 0x3dc13042918f1a))))) (q (q (q (q (w 0x27ec2d340f7863a 0xc541f3825084c3 0x161410182408527 0x6c20e8c29303a2) (w 0x1e3c387808907d6 0x60435a87748363 0x3de33980f68533 0x894111814101e9)) (q (w 0x17c412e80f68537 0xccc146881e81ef 0x1d5c403814684bb 0x55404941478eea) (w 0x1084211884c8127 0xa6e14d8164851b 0xfec0c583a10481 0x3fc107429f8526))) (q (q (w 0x154c0e580288547 0xfec1d08168854b 0xa3418e81f9148e 0x1ad40e5829a82d3) (w 0x1fcc3a1876b02be 0x161c06085f1101a 0x24372428d8286 0xe841d281ec8013)) (q (w 0x1a9c1ec802f0256 0x123423f41ed8182 0x3ec372429b81fe 0xa9e06088271042) (w 0x82423f81850435 0x161433786910aaa 0x50c4778223044a 0x3fc08c847e830b)))) (q (q (q (w 0x3a4071825a8233 0x104c11d8207030a 0x82615d818a81d3 0x34e24280d301f1) (w 0x86e21284230495 0x2242154c4ff0185 0x50407942ab82aa 0x1dfc017878e81e7)) (q (w 0xabe2c5877a8283 0x25c2079c1c701e5 0x112429342b183ca 0x8a40cf8217073e) (w 0x14e02984bc842f 0x9b4063840f071d 0xec432640c785f6 0xa6c07381d084db))) (q (q (w 0x7462098181073e 0xe5410c810f100d 0x30435385f101b2 0x223c24d8a8e8573) (w 0x2c4c00781ff03ee 0x21623080bb010a 0x6fc27080d3111d 0x2c4c4e3800f0452)) (q (w 0x10a069c0bb0eea 0x7de20980e90232 0x7fe3fb827f1035 0x304339811b0379) (w 0xfe419889e88237 0x7dc132427f936a 0x1d1c363875683ef 0x1c52055c0ab015e)))))))) (q (q (q (q (q (q (w 0x1042057c7c7008a 0x9d20d0c1a10806 0x9d61c78391068e 0x2ba15dc25f13ad) (w 0x2be459862d0bc6 0x9ca094c2f50251 0x2bc3e74273874a 0x138c0f640af8f7e)) (q (w 0x1e3c546878883db 0x6aa160c77f0d96 0xe6c0fc42c5869e 0xe6c0d0827a858f) (w 0x68612e856b10ae 0x180439b80550c05 0x9cc156425d9132 0x104c22583d707aa))) (q (q (w 0x1f043df87c90f9a 0x9ce0a1894b0f8a 0xcc4224819f14ad 0x9ee28385bd0a42) (w 0x13840d48261007d 0x5d430e868d04f6 0xbfc13f82b7030e 0xabc523839506be)) (q (w 0x1e043c4866500d2 0x23bc038889d0c36 0xde40a4865f0286 0x1e140f48788807f) (w 0xcca0bac0710c36 0xba0c3c7cd0ad6 0x1143904261869e 0x291c15784111042)))) (q (q (q (w 0x227431981730356 0x1a9c03c858d00e2 0x2bc3bd427b8182 0x1b9433d86d4815f) (w 0x208433d87ea84ff 0xb040af827f065a 0x6ac44e858d17fe 0x9fe0b9807100f2)) (q (w 0xab624383eb05f9 0x2160c32d0dca 0xe0c00042cb8606 0xd3c050877b0e2a) (w 0xb3e19885bc859b 0x3561a7852f01a9 0x1c430d86310e31 0x28406a852f0596))) (q (q (w 0x356166834f002e 0x28406a852f10e5 0x97206ac34f0356 0x354115827f10c2) (w 0x2840518199072a 0x289c12b40d5869e 0x1a9c1f5823303ea 0x354141422b8182)) (q (w 0x2a34065871884bb 0x1fc213fc7270d86 0xb041c182ad0196 0x227413f80c10d4e) (w 0x32c3f5427f80e2 0x9fc3908821008a 0x163435380a1023a 0x1c403c80c10c66))))) (q (q (q (q (w 0x35600b80d504ba 0x47638481610fe1 0x1b9436180450da9 0x1dec5e7824c808b) (w 0x7140ce41618d96 0x3fc008825b07d2 0x83c41b8ad506be 0x88401881990796)) (q (w 0x12fc45f84850626 0x28143aa8acf12fe 0x54454c80cd01be 0xc05080170046) (w 0x197c03c858d0bb6 0x1c444e83c90292 0x3542ab816102be 0x93438a40118146))) (q (q (w 0xa0a018c6c315aa 0xc7c05e40118022 0x1e3c365870f0ef6 0x2f541f583c882c3) (w 0x13420e2c0d70062 0x3014209826d14a2 0x6aa12dc3950e3a 0x83c1198091165a)) (q (w 0x57c03c858d042a 0x8c12c8ac68123 0x96a0a8c0fd02a2 0x23bc06b815f0122) (w 0xc7c0d540918286 0x5240b98045015e 0x30435380790b1a 0x244065804582c2)))) (q (q (q (w 0x22740b081c502a2 0x28400880710c66 0x4600b80d50146 0x1d2048c52f15c1) (w 0xf241ed80910a5e 0x155c038889d0062 0xc606a80a10146 0x57c48f827102d5)) (q (w 0x22740e2409182aa 0x24406540af80e2 0x58431985db008a 0x5c057807100f2) (w 0x28c00880d50062 0x5fc0fd40118142 0x5e0af84e30eaa 0x1492018c46b0185))) (q (q (w 0x1db2022c4670552 0x1dd2048c0230022 0x284386852f017a 0x443648761063e) (w 0x20c0c640af8046 0x1d8418f80af0eca 0x28438686c90122 0x4601180110eb6)) (q (w 0x304048c0fb0d95 0x443bb878d0f12 0x6dc04f8bd48143 0x17c40cd8147063e) (w 0x2be03c85db0182 0x36409c832b0359 0x1c9206ac1810332 0x5460fa8147813e)))))) (q (q (q (q (q (w 0x13320b5c09f0de1 0x81a0bfc425083e 0x1124295418d8612 0xa741988439045a) (w 0x50c4a58391071e 0xbc3cb41c5876a 0x4aa0fac7a70aea 0x1a9c2f883d90202)) (q (w 0xc429441018182 0x582018c0c90576 0x15c3664161813e 0x894067858480af) (w 0x72403983050eaa 0x176c06085f1009a 0x50c477817f00f2 0x27c38a404d82be))) (q (q (w 0x604352870880e7 0xa4411e86ca83f7 0x1e2400887770f1a 0x5ac3884233855e) (w 0x1e5c0fc83830752 0x1e943d085750f26 0x1e84163879282d7 0x2a407a423d8f4a)) (q (w 0x1d54112822301c6 0x1e42ed823b040e 0x57c0a188ef02fe 0x324022852881c7) (w 0xe540078984808b 0x1e3c0a0812b0626 0x26640d640c98efe 0x5d401f803281eb)))) (q (q (q (w 0x2843c3819b0ef6 0x28612486ca807f 0x20643e381691015 0x3043398639102a) (w 0x5a614688108283 0x13442708395059d 0x256401b81a71412 0x18e40b587a10f26)) (q (w 0xde0a188ef0182 0xe409d822304cd 0x81c11d80a901a2 0x1e42ed875513ea) (w 0x50c477815f02fe 0x5ae06085f101e6 0x1fbc10982a10209 0x98c0b5850d0392))) (q (q (w 0x18e41398a09063a 0x13441ad817f0182 0x57c0a188ef099a 0x104c0a4865f05fe) (w 0xa220bac19b02d2 0x2ed20bac1750322 0x114c27383fb0232 0x5d440f82650f92)) (q (w 0x30431c82c505fe 0xd6c0a4865f1296 0x5a420984cd09a2 0x57c0a188ef0336) (w 0x27c38f41418282 0x134003870102eb 0x20543e3880b0fd2 0x23bc0af817f0e8e))))) (w 0x1918286 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,139104395567159),(2,522480784801194034),(3,34155844162791320274092061),(4,1135024762163880015),(5,98967590600851),(6,1761467),(7,1121528813870317745),(8,1581242),(10,1612415116274950179),(11,62481221061005004897964556338986418231),(12,199017712181283),(13,1116998266543276096),(14,5132066189152294008878099034480755),(15,58830448975883),(16,1121528812595183789),(17,1581239),(18,562985691509088281),(19,1196086),(20,76171477058517706916503607),(21,1035945572240769113),(22,12323460989013405073487),(23,8389353552),(24,9187564028380088311922),(25,14362787926),(27,4868347823188013715113746790572082),(29,16644530296),(31,8855473085557179367479),(32,5132066189152294013383898490413171),(33,276899572657911084732245871725231149004965029429477410),(34,9335174024611533095065),(35,1040449174217523315),(36,1135025316482777143),(37,1121515066619011186),(38,2332732147574012161653438014570521),(39,7969822201690033643656),(40,1135044011469701289),(41,132505111232683),(42,68727060684829),(43,12885655616),(44,16711606441),(45,309515236398254127075517857826),(46,69521278227975674916429849),(47,981886983817855034),(48,277330306866190676790396420130),(49,136355549855927),(50,1121528813869506649),(51,23624032348),(52,131953878302778),(53,15503646784),(54,16107331696),(55,1504264403787833367),(56,428),(57,10268295196),(58,14631010392),(60,432),(61,14362820694),(62,126458266804338),(64,15503646901),(66,76473745654668519332560950),(67,1085493966584332461),(68,1135012671697158205),(71,193519885615129),(72,15200954852795398758458),(73,1117024664486862963),(74,1585405621929902096),(75,386577386038335467288713041540026365878298),(76,6368961373795884011951493940174897),(77,183635355058300),(78,1585314902892027921),(80,111228038156353387035631674),(82,136897050124345),(85,138546048884771),(87,343045835108820657040445952104063551627319),(88,1368210),(89,1400978),(90,12550856883),(91,69520318695538267999698986),(92,14905419600110310195234),(93,14564114486),(94,8389263389),(96,413),(97,14228750536),(99,623997044324473762466791555187),(100,76171514199764863783747642),(101,1794162),(105,623997044324473744317131218998),(106,2535548815063082253040778322657297),(107,16912711768),(108,753752),(109,1532018),(111,126456052383911),(113,4243210539853276446775),(114,777501304934764180010028122139),(116,4036603680928788265304912242890047220538081314),(117,1612345298024603689),(118,1121528813870080169),(119,127005875134578),(120,1121514517198987417),(121,1441214007528054825),(122,500916415587235268923255566925096053702690),(123,8356649896469834601656662903619618),(124,175926223011896),(125,1855549574513958929),(128,1121465032799428667),(129,1396146674501828646),(130,481935193277063238),(131,127006478434358),(133,8486340006663701348390),(134,98967590625448),(135,940931153109909574209830920251),(136,1396146124410372118),(137,68723839205405),(139,68725584314442),(140,13355924648405873598509),(141,297139765346391501691985199138),(142,846827157241300861127171432503),(143,136905640812658),(144,623996740285035259456425492538),(145,127007955804275),(146,1121528813870252205),(147,72846304004942242701181104),(148,2028471242300452216018334853971974),(149,8389353560),(150,58035302350015978734583834),(158,66528238829624),(160,5030631862445749214437764883767351),(161,420),(163,136349710483484),(164,416),(166,424),(168,1116976828616999000),(169,481935743771099215),(170,1859699),(172,1823976541990764550),(176,138550948601914),(177,9187518997881440100524),(178,1441218405574606903),(179,1121498023584948377),(180,614090803521047486367787393083),(181,2332756910001722902055413264867338),(182,2535598340524442599377112110956578),(183,517973337956999210),(184,12987642854854590390352),(185,138553096110173),(186,10268524572),(188,1824012830304206920),(189,886440331730425490280893210727),(190,118759738753095),(191,203417369485362),(192,68723839295536),(194,33067857354168633469377840186987115144480955891746),(195,12987642871351693992014),(196,9187564043223227007144),(197,1837523629186318408),(198,837731657460432952),(199,1751918947952836614),(200,594280740134908761502116175927),(201,9187564043225575891120),(202,65890700384053389188276303),(203,1441220608355999797),(204,720976),(206,299613227610234533879222730786),(207,563012083009781840),(208,12987642871353171460183),(209,23623073880),(210,517972787932479526),(212,63779392733266),(213,753744),(215,837753101695549498),(216,76169411023201243193303098),(217,132502963683465),(218,113648325319781065383968884),(219,8120893520),(220,8120926288),(222,4362567728),(226,616559126116014596314838220838),(231,131956831207512),(232,33070399911348821093008706892134238773634836742169),(233,981890282352779328),(234,1035947775492243571),(235,116010826260627),(236,16644882615),(237,1121530463808970936),(238,1441218405574451217),(239,2434136759790973803798492227059736),(240,1044962122311319761),(241,68727262109756),(243,8486484176285790232640),(244,1504264404861640783),(245,1837523629790265373),(246,37783396492998536334180443),(247,563013732679901276),(249,66527433523256),(250,1135039062124003392),(251,2268364313744760362743596359005211923970820071963140481058),(252,7584022607),(253,9297843596031062106160),(254,544997683224911928),(255,9297676985385240453175),(256,1135026965750415424),(257,1837523629521862681),(259,4362534960),(260,15052993573043636371527),(261,563016481593057340),(262,1711436585663037532),(263,1414163272303001642),(264,1414163272303001611),(266,517946396431958042),(267,6490987632594705109214010131619899),(268,1837523629521952844),(269,208915598712892),(270,3948067152569081397327),(277,1121497470674100253),(278,63779392602162),(280,62126769537041),(281,1117024661466955834),(285,4362567736),(286,1117024661868830784),(287,963870381386031127),(288,15054128499942016876623),(289,2515266397298923014271456770277404),(290,563012082002829371),(291,96723216019005593306497079),(292,13577366650333239451665),(293,1711436585663037500),(294,5906227217),(296,23623073872),(297,6107562013),(298,8120885328),(299,1711436585662906428),(303,136905641074802),(304,16107151451),(305,13355924648407215857675),(306,594245979606831031550998929456),(307,247603725516224686323537100806),(308,297137347494792792734781767714),(309,1121528813869211697),(311,76171514199764861501964403),(314,1040451924943102156),(315,9298244507115862753450),(316,247613398103517349159771635746),(317,76171182054764002409275471),(318,8486367028814241333298),(320,1085464275340427320),(321,2072690),(322,2535598340524442599377112110948386),(323,104581381537549062222086203),(325,136904701304985),(327,8523260555449131565170),(329,193522435743821),(330,203417369329699),(331,1135044009322422387),(332,9297978734806611484720),(333,13356005718149585920045),(335,15054128499943426261071),(337,11585037196439035723821),(338,5111781310922340059822702851465271),(339,1135043461646352449),(341,127558852468851),(342,14020088508102268641309),(343,131953878245434),(344,136901480063123),(345,950361788238839923),(348,1010235243570398953662623260731),(356,9187564043225575850098),(371,101167351881842),(377,1630361895557537869),(379,3383355),(381,1121528813870227632),(383,1630361895557636173),(386,1441187618846318617),(390,183623811194954),(395,837770147146121331),(403,138549002207256),(418,282280555275775397087943393307),(422,9298140883638609731611),(423,1966161),(435,127007955665011),(441,891425031574052344718489354278),(449,50033148256285),(451,1540278906014588953),(463,1441220604597854264),(480,32989308600346),(481,1441187618577784849),(485,517946946456313882),(486,1558296054712582170),(488,136901480038553),(495,1585405623944298648),(503,15503655095),(506,916151800548483175985420566578),(515,193520154042445),(523,1441187618846343197),(546,9187460449436949430387),(552,111834124798529479283163186),(553,13208413748962376736809),(554,105560767438912),(555,111829918476942290041921591),(556,409863304178384925),(559,13282196226605859799080),(562,76171514199764311611932842),(568,1666451723256750181),(587,7084369463005371957271),(633,13724918087124272185396),(635,9150449853955188408377),(682,921139219441970303187357696050),(689,4612231017210393067580),(692,11806479223652350386231),(693,138553095594062),(695,1080990361923018823),(698,131954280898624),(703,14315123789751604543522),(706,15089887040847405711394),(710,3547451),(712,14499591230488700059682),(721,3186971),(724,3318043),(726,3514653),(728,14794739135668052885538),(734,9187577553474769576146),(749,3547447),(764,35738087718941),(765,3547457),(766,1504258905759932423),(768,16107323504),(775,1504253408134668358),(779,136905372598441),(780,3481935),(781,3514703),(787,3514711),(788,1504321037226606671),(793,3514715),(808,3481959),(815,3416427),(817,1035927977571672118),(818,1035930176594927674),(824,562985691509047338),(826,13651153631026661179442),(827,138548934844507),(847,1134975283402121265),(850,35737819283481),(858,66524816007216),(934,123617277192009961460531234),(938,11437499272096421175334),(940,1135006073687965820),(1072,120411020517523),(1082,1049465169229775018),(1089,1080992019110355112),(1090,11437526296992653131814),(1092,132506722082992),(1093,14430118089),(1094,15436751047),(1095,1121528814205984944),(1096,127558852821175),(1097,1121523864993988761),(1102,3514721),(1107,3449175),(1111,1117010367546597430),(1117,1499282),(1123,9298023770806375309376),(1132,8486340029205837258813),(1133,864793938631483456),(1139,102816686727315),(1143,3449203),(1149,1085473625619234989),(1151,9150454357005060964520),(1162,1116976274834137143),(1164,14429134919),(1167,1121528813870399654),(1175,3481963),(1176,11585073225236054728730),(1187,15436800210),(1189,3449191),(1196,1035933475129811008),(1217,13356005721448725102666),(1218,1121528813870252208),(1230,1085494518957400233),(1240,1121530462130856089),(1251,1121530463808970968),(1255,126450682961999),(1271,13577366650333239771215),(1272,9187564043226314358984),(1274,11437499272096421175318),(1284,193521630511183),(1286,13318999609771288756258),(1295,1135039612752437449),(1296,9150404784419448447030),(1315,193521630543951),(1323,921139219441970303187357958226),(1328,123616834470152191827386402),(1340,138553095594000),(1356,102266393952422),(1366,126458535796883),(1369,132502762340498),(1371,13208386729564038815782),(1375,837768498281513018),(1377,864790096045736000),(1379,1035927981665894568),(1388,131953609809974),(1404,1504258906229694481),(1408,136904701657257),(1412,117657945587801),(1413,12349530258),(1417,1121528813870317752),(1419,117657945448526),(1430,16912449617),(1431,10469646364),(1435,120960977551443),(1440,12885565504),(1441,127008761364663),(1498,594245071879327059109264850984),(1511,1116994972370542650),(1514,1135043455740772441),(1516,138548934844494),(1519,1035911484024758359),(1520,1135024764043100249),(1547,8486484144393913065499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x69e1ca834f0331 0x50c47784510b7a 0xe640bc868e835b 0x16f40e080330aaa) (w 0x98c1ca82ff02d6 0x13840d68a09148e 0x1344266833106b6 0x30431c819b0826)) (q (w 0x57c0bf81490cbe 0x6b6283814311de 0x101c08283d50411 0x70418e8a4714c2) (w 0x73c3e280f70fce 0x18e40d6874301c6 0x23bc0af817f0182 0x6b60c885070286))) (q (q (w 0x252c3a581f71019 0x57c0bf81490cbe 0x6440d6814311de 0x14bc01b81410a0e) (w 0x57c0cd80110a76 0xf4c59b4037807e 0x260c52384d105b6 0x1e843c9879f12b2)) (q (w 0x23bc06086390f4e 0x5060a4865f0286 0xa9c0b480170051 0x66c00883f5054a) (w 0x1e42ed80c10d2a 0x5e0af814311de 0xe540b581bf0a49 0x30431c8a0904c6)))) (q (q (q (w 0x138426881490cbe 0x50c4778413099a 0x13ac07a416982be 0x1f3c14d8487048a) (w 0x19cc20984cd02d2 0x57c0bf81490cbe 0x17c4079814311de 0x4ec13440f58182)) (q (w 0x204c07b81c113de 0x3d407181cf0f8a 0x7fc06086730156 0xafc2fe40f58a0e) (w 0xf45da818f0482 0x71c2bf858506b6 0x133413183cb0382 0xe7c08c829309a2))) (q (q (w 0x9943e484130452 0x3d43a5880d1042 0x30431c85f1002e 0x52432f80710c36) (w 0x7fc0a188ef02fe 0xdc008815f0282 0x1341934017807e 0x204c3e787f104f6)) (q (w 0x29e4122404d83fe 0x19cc055804d0492 0x5c0fa81ff0182 0xfe01f80370022) (w 0xfc41082610fd5 0xf2a00bc037002e 0x3042f8816501ca 0xde0af80790b1a))))) (q (q (q (q (w 0xfe18682e50001 0x1c430d87930aea 0x39614e8104809b 0x136008804d0f3d) (w 0x41207ac19b0465 0x1a43bd82af1232 0x46a08cc7870002 0x1dec157821914c2)) (q (w 0x1bbc02282f100d2 0x6340df81c10392 0x10bc0cd81190066 0x1e04396804d002e) (w 0x11607a85070f12 0xdc48a8227028d 0x1a621780e30396 0x1cd437a800700e5))) (q (q (w 0x2640728390800f 0xc7450480f7072a 0x64039c1cb0c72 0x1e42c680c1000e) (w 0x57c0bf81490cbe 0x38c0e4814311de 0x11141da838e800f 0x6fc003806d0e06)) (q (w 0x1e21780e30392 0x115c27081a70a49 0x429780070066 0x6fc0a188ef0336) (w 0x114034842f01c6 0x282000c017009a 0x1ddc3c380c10ce6 0x43c787890022)))) (q (q (q (w 0x27c04786f0800f 0xcc15687110aea 0x1e9c3d080490f3e 0x1a7c07b40198336) (w 0x1cc04540458f9e 0x16a4368803500aa 0x3f409a80b90162 0x84409b813b028a)) (q (w 0x8a40c086710796 0x163406080ab008a 0x23bc0af817f00f2 0x71c0e081cb0286) (w 0x1b4300403581c6 0xd62178035008b 0xe6453081eb0e4d 0x282452380f7013e))) (q (q (w 0x13631c87cf0e12 0x334368806f0221 0x4dc0a280fd026a 0x2ac02681810ce2) (w 0x186c03c85db0182 0x23bc0af817f00e2 0x7240e081cb0286 0xd4019804501c6)) (q (w 0x10bc0cd80110032 0x1a9c31c8001002e 0x1e32000c0070182 0x30400887770122) (w 0x5e0008282800f 0x36400cc36109e5 0xb0c0cf403583de 0xd402d83290332)))))) (q (q (q (q (q (w 0x5b411b874d0d22 0x1e0439680070a0e 0x17c407980110eee 0x443bb80010182) (w 0x1e1c3c480170f1e 0xbe41b2819c800f 0x1b041d481fc806b 0x124019404d813e)) (q (w 0x22202ac19b047a 0x81c11d8145009a 0x11402a82a50052 0xa600880170336) (w 0x5c00080cb03e9 0x1a7c0fd40458022 0x4065827b013e 0x208440d8045000e))) (q (q (w 0x1b72026c0170f9e 0x141c0558231050a 0x8a406086a70436 0x32c01787ea80ab) (w 0x5c0008055069e 0x114003804d0052 0x3fc117820e8003 0x6ac29781d2800f)) (q (w 0x1b340088793063e 0x9343c940178022 0x5c04f86f10752 0x5e00887a50d9a) (w 0x7ac0c583250355 0x1b2c38781dd0b0a 0xe94442809f02b6 0xa040668bcf0742)))) (q (q (q (w 0x176c09b81151532 0x1e435a823b0be2 0x400b80030182 0x13dc3c687810e5a) (w 0x2a62014c0110336 0x1ad4022c0cd026e 0x10c074404d910a 0x20643a988110826)) (q (w 0x128c01b8225009a 0x176c00b80030a76 0x52432f894b00f2 0x57c0a188ef02fe) (w 0x5c03480010052 0x90a00bc2830052 0x37c08180e102b6 0x4dc08a8a99019a))) (q (q (w 0x14ec0cd823b040e 0x1ddc3c0872d0006 0x1e42ed80010022 0x27c37781c90506) (w 0xa604680110eee 0xa740c983870065 0x110409b8627157e 0x55435280711602)) (q (w 0x118404f82830dde 0x5c001819b0052 0xa600080110eee 0x38415e8a0d08bd) (w 0x33406f810b156e 0x8e411a81371532 0xc251823b040e 0x1e1c3c0872d0a0e))))) (q (q (q (q (w 0x252c3c280110eee 0x400b82830286 0x4e4365404d8336 0x1340218239037a) (w 0x252c47782830cca 0x14ec25187850286 0x1e0439680170a0e 0x1c3c00080110eee)) (q (w 0x14044e3404d8052 0x17c5808395157e 0x134141852f02aa 0x5c00080030052) (w 0x66413582068053 0x125c4a38032809b 0x4404f819b13ea 0x7c01e808a80ab))) (q (q (w 0x3fc05b8215078e 0x1a2434685a30b62 0x1540e181cd0aaa 0x14ec046809f0de2) (w 0x5fc03c85db0a0e 0x1344198879f0e62 0x23bc0af801112b2 0x155200fc0170286)) (q (w 0x98c0bb818f0d12 0x2a640a787931586 0x27d406680d10072 0x141c001853b0eaa) (w 0x52432f80790bb6 0x1344008879f0e62 0x40a188ef02be 0x1c2d84055802e)))) (q (q (q (w 0x60c07585550d1a 0x256400f871100aa 0x1cc43cf827d0f3a 0x1634283853b0022) (w 0x57c0bf894b00f2 0xa400b814311de 0x7e1518042800f 0xc3aa8045040d)) (q (w 0x10e00080790bb6 0x26438085f902e9 0x57c0bf80790b1a 0x1160e4814311de) (w 0x16342098185003d 0x52432f894b00f2 0x50c477815f02fe 0x14bc60b401f838e))) (q (q (w 0x1bfc04f88d91262 0x141c29d84a3003e 0x400b80790b1a 0x8fa02ac0430392) (w 0x1ba40d28111038a 0x15405482950e86 0x10c0df81c9008a 0x176c0cd815f000e)) (q (w 0xa40a188ef00f2 0x76a003c283002e 0x3342808755037e 0x55458084430312) (w 0x1c14184610006 0x401480790bb6 0x27c0d84003802e 0x443c68121179e))))))) (q (q (q (q (q (q (w 0x9f2003c0030336 0x1f3a00bc7a5118e 0x8a40448827015e 0x1c0af8017006e) (w 0xc00880010946 0x150c03384bc800f 0x2b1c07e816f090a 0x3e4103813700a2)) (q (w 0x5e06086390be2 0x5c0e481610ddd 0x1e1c3bb87850f1e 0x1c001819b0022) (w 0x7c40940178002 0x3f4232401f8eae 0x7c0c08671026e 0xe41318266803f))) (q (q (w 0x27d43c980d1019e 0x1e9c14d87310eaa 0xa600180110f3e 0x4b4108803d02b1) (w 0x44398815f0336 0x9441798202806f 0x34401b854101b2 0x16442c2865706e6)) (q (w 0xa407581df0172 0x1e9c275829b09a2 0x1e7c13e879d12b2 0x30431c84a30e62) (w 0x252c03c858d0bb6 0x5fc28381490cbe 0x5c0a188ef02be 0x440008003000e)))) (q (q (q (w 0x38c3ab80e88053 0x197c06085f1073e 0x23bc0af817f0292 0xa40ff801f0286) (w 0x128c0cd801702be 0x1c28380030002 0x6bc2a0813c800f 0x594044809f179e)) (q (w 0x17c40cd878d09ee 0x1e3c00887770182 0x14c56340178006 0x12c377401f8c2e) (w 0x4dc0a586a5157e 0xc4c1ca8617003e 0x32c3bf802f0256 0x1ddc003819b002e))) (q (q (w 0x4001878f0022 0xde22a80568053 0x36201cc0070022 0x6d40f981b7006a) (w 0x224111809f17aa 0x209c0e58165044a 0x66c00887571026 0xc06086950be2)) (q (w 0x1fba01ac0390052 0x1a3400c81e30196 0x54437181390b62 0x1d4c12381c1038e) (w 0x86c2b48181073e 0x4401a80198452 0x30435385f1000e 0x1b9201ac0390052))))) (q (q (q (q (w 0xf5c10185850786 0x1c2418981ab0332 0x88c09b809f003e 0x3e410382250112) (w 0x3042f8819b0022 0x201c3ab80390052 0x1c01a80cb0fe2 0x36201ec0030002)) (q (w 0xd340de8383012e 0x27c04487270cee 0x1fc401e81c90e12 0x16ac0088757100e) (w 0xe401480030182 0xae201ec0070196 0x1f401680330ad6 0x4e454c85851566))) (q (q (w 0xc404a82f101be 0x32c038861b0c72 0x7040df86a70436 0x3042f8839f038e) (w 0x2b4003801f0626 0x14456380fd0ce2 0x60409b8001006a 0xf411480030336)) (q (w 0x1be200fc0390052 0xf4012801f0202 0x1c01c80350196 0x4043df40078052) (w 0xcc5a0801a803f 0x66c00180110092 0x6dc03081f28037 0x224111809f17aa)))) (q (q (q (w 0x72c0b28299044a 0x66c0088757104e 0x17c4003842f0946 0x6c00180010182) (w 0x17c40088019002e 0x5c03480c10d4e 0x9ba00bc0070036 0x1d5400cc1bf0262)) (q (w 0x176c0aa891f019a 0x194125401b80f2 0x223c18984850332 0x9606086a7130a) (w 0x3c1ca80cb0401 0x122007c7a7004a 0x802012c0110006 0x32c014c6f1073a))) (q (q (w 0x2240128033013e 0x5c0cd801b001e 0xc0008777000e 0x9d40f0400f8022) (w 0xe5409b898505f6 0x1184007804d040e 0x5c003800102aa 0x1b2c195805a8037)) (q (w 0x4dc0cc80d9037a 0x71c589826f072a 0x1e3c064801b037e 0x3c001872d0f02) (w 0x6e00380170002 0xc00d801901c5 0x55448f800f085e 0x6600b80070002)))))) (q (q (q (q (q (w 0x8341cc83c300b5 0x138401986cb090a 0x4dc4e382c9111e 0x13411d8207072a) (w 0x5c00380010336 0x30435385f1001e 0xc3c787810e5a 0x52c0a78abe8037)) (q (w 0x97c08f8893024e 0x2c4c0ed86ef143e 0xc00d81bf0392 0x4003801708c2) (w 0x2f8200dc019001e 0x4dc02682c9013e 0x8ec1cf82070112 0x5c00380010022))) (q (q (w 0x3042f88019001e 0x1d62012c01b0006 0x4dc0a5814f0302 0x97c08f80c305f6) (w 0x6fc58981db143e 0x5c001801b004a 0x6400780070002 0x1d941ec82448003)) (q (w 0x1d743ad876f0eea 0x32c14180010022 0x94c04b81a28007 0x17e420b83db0106) (w 0x1c444e85ad044e 0x1e4a003c0c10be2 0x44038861b0c52 0x3c0f4807a801f)))) (q (q (q (w 0x1c40fc861b072a 0x1d742ba806b0f3a 0x400887a10f26 0x30407d86c8802f) (w 0x5c000876f0ee6 0x6404980628033 0x85c01f87748033 0xbdc03885f10c36)) (q (w 0x1d8405d875b0032 0x5c3b78ad90eda 0x27c5ec401b8002 0x244094025962e) (w 0x1c7404f8bde8013 0x9400480bd03d2 0x1c430d81990356 0x62c30786d0805b))) (q (q (w 0x107c0ae814514c2 0x8b4103810b056e 0x6fc14e82b50352 0x1484294839109c2) (w 0x23bc1ca835f052a 0x50c0cc81ab0c36 0xc64a3833100e2 0xc201acaad0161)) (q (w 0x220c15980cd069e 0x6402c8017128e 0x147c1c740318036 0x3741f788910566) (w 0x55400c801b0062 0x7c402083d08063 0xe5458b80250073 0x6c1a781990356))))) (q (q (q (q (w 0x1be2012c0190062 0x2c24015821d0a5e 0x1ec0aa8b430072 0x23c0168395063a) (w 0x18e4012831d03f2 0xc403d8b430182 0x6600d801902aa 0xc5c06e803503a9)) (q (w 0x6940668316804b 0x1ec406856f102a 0x6c00c806d004a 0x6403680250246) (w 0xe00180198036 0x64001807d1175 0xae07788ba8037 0xe00c80030036))) (q (q (w 0x1ca414282830ee9 0x2b643b682550ece 0x5c00c80010eb6 0xb200bc00300f6) (w 0xc141807b069e 0x6400b802b0032 0x1dbc03688ba8007 0x92001c0010006)) (q (w 0x440834017955a 0xaac04240198002 0xc23080010022 0x4069875a8037) (w 0xaac00d80190006 0x1ea00dc00308c2 0x186412a802b8c52 0x2ec364814d063e)))) (q (q (q (w 0xb600087610ee6 0xb2018c63907bd 0x6544e7403583b2 0xf8c1d282788073) (w 0x4fc09c83e7032e 0x1dd40db81b90bf6 0x14bc18f80790532 0x1d9c3b087730d92)) (q (w 0xf6000875b0e52 0x218401fc0770409 0x2d0c01283ef0102 0x4401e8155133a) (w 0x6600180350032 0x1db4082825502f9 0x2ec3648765063e 0xf600087610ee6))) (q (q (w 0xacc1c78081007d 0x5544ce8b4307de 0x4400c803d01ba 0xaa00cc003006a) (w 0xc7c04f86ed011e 0x18e405d87610d92 0x1864000875b05ee 0x274366402b829a)) (q (w 0xf600887930de2 0x1bd43608af90dfd 0xe7c07380d4807f 0x1f0436883050302) (w 0x3042f8877b0e6a 0x1b6c0e886dc8083 0x5412686cb0dae 0xe740478b2d0082)))))))) (q (q (q (q (q (q (w 0x18642f8801b007e 0xf40a6892f0ca2 0x1ec00c80c10c72 0x27c00d852f002e) (w 0x1ea00ac0190056 0x18e40478395001e 0x1b3417b831f049a 0x443bb87930de2)) (q (w 0xe4428f8888801f 0x84446888b065e 0xd24159800b0262 0x944a382b103ae) (w 0xc01580590036 0x104c52b400b8032 0xf540bc87c70d1e 0x1043df832b067a))) (q (q (w 0xe417c87c50da2 0xfc1ce808f01b2 0x1ec04f800f0a0e 0x53430c80c10c72) (w 0x540a188ef08e2 0x2e00580190036 0x43c00982a10251 0x10dc26584350906)) (q (w 0x14bc331876d0eea 0x11641e0876500fe 0x1384224887501fa 0x24bc47785250a52) (w 0x6fc2f886a70ca2 0x3040a68143026e 0x89c3b581bd0476 0x1d8405d870d0036)))) (q (q (q (w 0x1d743ad87290ece 0x1efa007c0010022 0x8ac00387cf0a5e 0x1e4c3e087350ef6) (w 0x1c7a003c7150022 0x8ac1ca871d02f6 0x14bc0b0800901ae 0x53432881f1000e)) (q (w 0x2c007828b01e2 0x95c00440138032 0x7427081730112 0x4c03a83951362) (w 0x6ec00880c10d4e 0xa2c07883d1000e 0x64005800f03e2 0x2c00880a6800f))) (q (q (w 0x2e0658007800e 0xa0c060809f0061 0xa3a007c0070016 0xb401a80070022) (w 0x4043ba400f801e 0x1d74003800f0506 0x2c3b2875b0022 0x1c01b40138002)) (q (w 0xc541a240158022 0xf341d383a3073a 0x4ac01781170c66 0x1c417286ef07b2) (w 0x1dfc04f87870f1e 0xa0c00587810ef6 0x40134017800e 0x4077807c8003))))) (q (q (q (q (w 0x1f3a000c013000e 0xa0c0044019803e 0x6fc1738b0a8013 0x4c0038015073e) (w 0x2400dc0c10be2 0x2c00a800f0032 0x400b80070506 0x37455981628013)) (q (w 0x400483ef01de 0x4c00780070006 0x8ec05281e28003 0x3c3bf805f0f1e) (w 0x4044800b002a 0x18cc14340038022 0x40b980710036 0x1c14180030016))) (q (q (w 0x2001c5370003 0x87c00040078a62 0x2e06d80008013 0x2007c1090001) (w 0x236c0004011849e 0x5647d80008027 0x200bc8e70001 0xec000401981da)) (q (w 0x7604380008037 0x2006c00d0001 0x2d4000401f808e 0x1dd451084ca8003) (w 0x114c3a640218cc6 0x1fc40b28413053e 0x1cf43f187e70fd2 0x17ec3b287bf0fde)))) (q (q (q (w 0x1944060863900f2 0x7940dd4025829a 0x1640078133021a 0xae05183de804f) (w 0x206a012c0250f2d 0x472016c81903da 0x54c08b8173013e 0xcf4010802d05ca)) (q (w 0x684251802b004a 0x229c0198007030e 0x23bc23880c10c72 0x2c001800d0286) (w 0xe7402e402183b2 0x4340d9804e804b 0xae059812f02ce 0x4dc08981e70f25))) (q (q (w 0x7430b802b04ee 0x6ac189834f165e 0x27c06b8173072a 0x8404d803f0146) (w 0xc01280710c36 0x2c003800d0066 0x5e00b8b0a803b 0x7c411d80290f29)) (q (w 0x241108017037e 0xc011800d0002 0x8400e8007004e 0x22bc1f585628003) (w 0x5e3b987750e1a 0x763d3820b0f2d 0x7600e81cb0475 0x4e3d380130ce9)))))) (q (q (q (w 0x52c14b80c713e1 0x55400c8189024a 0x6600080070016 0x22741a7809f02e1) (w 0xc006803300e2 0xd3c0b981aa8043 0x8600380030042 0x6405f88ff0029)) (q (w 0x5a00ac021018a 0x461108011003a 0x4c00288850ec9 0x138c008800902ae) (w 0x1e42ed80070136 0x50c47780710c36 0x33400d80030066 0x7c007814b026a))) (q (w 0x31400c8015001a 0x840068001003e 0x341b340038016 0x2c000800301ba) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h71 h79 h80 h87 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u87 (R u79 (R u71 Z334 71) 79) 87)
  have u69 := (R u87 (R u79 (R u71 Z340 71) 79) 87)
  have u67 := (R u87 (R u79 (R u71 Z343 71) 79) 87)
  have u103 := (R u87 (R u79 (R u71 Z346 71) 79) 87)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u71 Z752 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z755 71) 79) 80)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4148,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1442,(R u63 Z2399 63),Z3633⟩,⟨Z627,(R u80 Z1646 80),(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z1043,(R u98 Z1932 98),Z3004,(R Z3935 u117 117)⟩,⟨(R u18 Z1302 18),Z2185,Z3325,Z4057⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1500,(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u80 (R u79 Z806 79) 80),Z1752,(R Z2804 u117 117),Z3864⟩,⟨(R u82 Z1109 82),Z2021,(R (R Z3118 u123 123) u128 128),Z3957⟩,⟨Z1346,(R u48 Z2235 48),Z3439,Z4075⟩⟩,⟨⟨(R u65 Z440 65),Z1520,(R (R Z2641 u119 119) u123 123),Z3762⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2911 u128 128),(R Z3895 u72 72)⟩,⟨Z1200,Z2083,Z3196,Z4002⟩,⟨Z1395,Z2276,Z3517,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z533 u15 15),Z1550,Z2678,Z3805⟩,⟨Z970,Z1856,Z2965,(R Z3915 u72 72)⟩,⟨Z1251,(R u34 Z2131 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4038 u103 103)⟩,⟨Z1421,Z2339,Z3589,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1452,(R u48 (R Z2458 u16 16) 48),Z3641⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1666 1) 34),Z2757,Z3842⟩,⟨(R u87 Z1051 87),(R u98 Z1948 98),Z3085,Z3939⟩,⟨(R u82 Z1319 82),(R Z2196 u59 59),Z3335,Z4061⟩⟩,⟨⟨Z261,Z1504,(R u98 (R u82 Z2583 82) 98),Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,Z2878,Z3874⟩,⟨(R u82 Z1121 82),(R u48 Z2028 48),(R (R Z3122 u123 123) u128 128),Z3983⟩,⟨(R Z1363 u59 59),(R u48 Z2242 48),Z3447,(R Z4079 u103 103)⟩⟩,⟨⟨Z460,Z1529,Z2647,Z3774⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2922,(R Z3901 u72 72)⟩,⟨(R u87 Z1210 87),Z2094,(R Z3200 u61 61),(R Z4008 u117 117)⟩,⟨Z1400,(R Z2297 u61 61),Z3546,(R Z4110 u103 103)⟩⟩,⟨⟨(R Z587 u16 16),(R u63 Z1560 63),Z2682,Z3810⟩,⟨(R u18 Z983 18),Z1868,Z2971,Z3920⟩,⟨Z1264,(R u98 Z2145 98),(R u63 Z3268 63),Z4043⟩,⟨Z1426,(R u48 Z2344 48),Z3596,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1470 u61 61),Z2488,Z3670⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),Z2768,Z3849⟩,⟨(R u18 Z1081 18),(R (R Z1984 u7 7) u55 55),(R Z3092 u59 59),Z3946⟩,⟨(R u82 Z1328 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3343,Z4065⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1509,Z2597,Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R Z2884 u55 55),Z3879⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2064,(R u127 (R u125 Z3154 125) 127),Z3987⟩,⟨Z1369,Z2257,Z3488,Z4091⟩⟩,⟨⟨(R Z510 u66 66),Z1538,Z2655,Z3789⟩,⟨Z937,(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),(R (R Z3906 u72 72) u103 103)⟩,⟨(R u87 Z1217 87),(R Z2111 u97 97),(R u125 Z3210 125),Z4012⟩,⟨Z1406,(R (R Z2324 u77 77) u111 111),Z3572,Z4114⟩⟩,⟨⟨(R u80 Z603 80),Z1607,Z2697,Z3823⟩,⟨(R u82 Z999 82),Z1905,Z2984,Z3925⟩,⟨Z1277,(R u98 Z2154 98),(R u63 (R u48 Z3272 48) 63),Z4047⟩,⟨Z1430,Z2364,Z3614,Z4132⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4160 u117 117),Z158,Z158⟩,(R u125 Z1480 125),(R (R Z2537 u97 97) u117 117),Z3684⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),Z2793,Z3860⟩,⟨(R u18 Z1089 18),(R u48 Z2016 48),Z3111,Z3951⟩,⟨Z1337,(R u48 Z2228 48),Z3397,Z4071⟩⟩,⟨⟨(R u1 Z421 1),Z1514,(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R (R Z2906 u119 119) u128 128),Z3883⟩,⟨Z1196,Z2071,(R u125 (R Z3175 u117 117) 125),Z3995⟩,⟨(R (R Z1391 u75 75) u123 123),Z2269,Z3495,Z4099⟩⟩,⟨⟨Z520,Z1542,Z2666,Z3799⟩,⟨(R u87 Z950 87),(R u98 Z1841 98),Z2948,(R Z3911 u72 72)⟩,⟨Z1236,(R u34 Z2122 34),(R Z3229 u128 128),Z4016⟩,⟨Z1413,(R u48 Z2332 48),Z3578,(R Z4119 u117 117)⟩⟩,⟨⟨(R Z615 u75 75),(R Z1630 u16 16),Z2710,Z3829⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2992,Z3930⟩,⟨(R u18 Z1290 18),Z2170,Z3318,Z4051⟩,⟨Z1438,(R u63 (R u48 Z2388 48) 63),Z3618,(R Z4144 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4149,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1444,(R u48 Z2449 48),Z3635⟩,⟨Z628,(R u80 Z1649 80),(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨(R Z1044 u23 23),(R u98 Z1937 98),Z3015,Z3936⟩,⟨(R u18 Z1303 18),(R Z2191 u59 59),Z3327,Z4058⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1501,(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R u80 (R u79 Z809 79) 80),Z1753,Z2859,Z3866⟩,⟨(R u82 Z1113 82),(R u48 Z2025 48),(R (R Z3119 u123 123) u128 128),Z3958⟩,⟨Z1347,(R u48 Z2236 48),Z3441,Z4076⟩⟩,⟨⟨(R u65 Z441 65),Z1525,(R (R Z2642 u119 119) u123 123),Z3763⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2912,(R Z3896 u72 72)⟩,⟨Z1201,Z2086,Z3197,Z4005⟩,⟨Z1397,Z2281,Z3521,(R Z4107 u103 103)⟩⟩,⟨⟨Z565,Z1551,Z2679,Z3806⟩,⟨(R u18 Z971 18),Z1860,Z2966,(R Z3916 u72 72)⟩,⟨Z1254,(R u34 Z2132 34),(R u63 Z3265 63),Z4039⟩,⟨Z1423,(R u48 Z2341 48),Z3591,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1455,(R u48 (R Z2459 u16 16) 48),Z3644⟩,⟨(R Z640 u15 15),(R u34 (R u1 Z1668 1) 34),Z2761,Z3845⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z1979 u55 55),Z3086,Z3942⟩,⟨(R u82 Z1322 82),Z2198,Z3337,Z4062⟩⟩,⟨⟨Z293,Z1506,(R u98 (R u82 Z2586 82) 98),Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R Z2880 u55 55),Z3875⟩,⟨Z1126,(R u48 Z2029 48),(R Z3123 u128 128),Z3984⟩,⟨(R Z1364 u59 59),Z2247,Z3451,Z4081⟩⟩,⟨⟨Z471,Z1530,Z2652,Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),(R Z3902 u72 72)⟩,⟨(R u87 Z1212 87),Z2103,(R Z3201 u61 61),Z4009⟩,⟨Z1401,(R Z2299 u61 61),Z3553,(R Z4111 u103 103)⟩⟩,⟨⟨(R Z588 u16 16),(R u63 Z1566 63),Z2690,Z3813⟩,⟨(R u18 Z985 18),Z1872,Z2972,Z3921⟩,⟨Z1265,(R u98 Z2148 98),(R u63 Z3269 63),Z4044⟩,⟨Z1427,(R u48 Z2345 48),Z3602,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1471 u61 61),Z2499,Z3680⟩,⟨Z691,(R u98 Z1735 98),Z2776,Z3854⟩,⟨(R u18 Z1083 18),Z2011,(R Z3093 u59 59),Z3947⟩,⟨(R u82 Z1329 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3361,(R Z4067 u103 103)⟩⟩,⟨⟨(R Z379 u16 16),Z1510,Z2598,Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1794 u67 67) u97 97) u103 103),Z2897,Z3880⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2065,(R u127 (R u125 Z3162 125) 127),Z3988⟩,⟨(R (R Z1388 u75 75) u95 95),Z2258,Z3489,(R Z4093 u117 117)⟩⟩,⟨⟨(R Z511 u66 66),Z1539,Z2656,Z3791⟩,⟨(R Z938 u23 23),(R u98 Z1837 98),(R u125 Z2943 125),(R Z3907 u72 72)⟩,⟨Z1223,(R Z2115 u97 97),(R u125 Z3211 125),Z4013⟩,⟨Z1407,Z2329,Z3574,Z4116⟩⟩,⟨⟨(R u80 Z604 80),Z1617,Z2699,Z3826⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2989,Z3926⟩,⟨Z1285,(R u98 Z2157 98),(R u63 Z3273 63),Z4048⟩,⟨Z1432,Z2374,Z3615,Z4141⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4161 u117 117),Z159,Z159⟩,(R u125 Z1482 125),(R (R Z2539 u97 97) u117 117),Z3686⟩,⟨(R u80 Z709 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2794,Z3861⟩,⟨(R u18 Z1094 18),Z2017,Z3112,Z3954⟩,⟨Z1341,(R u48 Z2229 48),Z3399,Z4072⟩⟩,⟨⟨(R u1 Z423 1),Z1515,(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),(R (R Z2907 u119 119) u128 128),Z3884⟩,⟨Z1197,Z2074,Z3177,Z3996⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2270 u112 112),Z3496,Z4101⟩⟩,⟨⟨Z521,Z1546,Z2670,Z3800⟩,⟨Z952,Z1852,(R u125 Z2956 125),(R Z3912 u72 72)⟩,⟨Z1239,(R u34 Z2125 34),(R u63 Z3235 63),Z4034⟩,⟨Z1414,(R u48 Z2333 48),Z3579,Z4120⟩⟩,⟨⟨Z624,(R Z1631 u16 16),Z2719,Z3830⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),Z2994,Z3932⟩,⟨(R u18 Z1293 18),Z2172,Z3319,(R Z4053 u103 103)⟩,⟨Z1439,(R u63 (R u48 Z2390 48) 63),Z3619,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4150,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1446,(R u48 Z2456 48),Z3637⟩,⟨Z637,(R (R Z1654 u95 95) u128 128),Z2753,Z3839⟩,⟨(R Z1045 u23 23),(R u98 Z1942 98),Z3016,Z3937⟩,⟨(R u18 Z1306 18),(R Z2193 u59 59),Z3328,Z4059⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4166,(R Z218 u7 7),(R Z218 u7 7)⟩,Z1502,(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R u80 Z815 80),Z1754,Z2872,Z3868⟩,⟨(R u82 Z1115 82),(R u48 Z2026 48),(R (R Z3120 u123 123) u128 128),Z3959⟩,⟨Z1349,(R u48 Z2240 48),Z3445,Z4077⟩⟩,⟨⟨(R u65 Z452 65),Z1527,(R (R Z2645 u119 119) u123 123),Z3764⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z2920,(R Z3898 u72 72)⟩,⟨Z1202,Z2088,(R Z3198 u61 61),Z4006⟩,⟨Z1398,Z2283,Z3524,(R Z4108 u103 103)⟩⟩,⟨⟨Z574,Z1552,Z2680,Z3808⟩,⟨(R u18 Z972 18),Z1866,Z2968,(R Z3917 u72 72)⟩,⟨Z1256,(R u34 Z2134 34),(R u63 Z3266 63),Z4040⟩,⟨Z1424,(R u48 Z2342 48),Z3593,Z4126⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4154,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1464,(R u48 (R Z2460 u16 16) 48),Z3654⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2762,Z3847⟩,⟨Z1076,(R (R Z1982 u7 7) u55 55),Z3087,Z3944⟩,⟨(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3339,Z4063⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z1507,(R u98 (R u82 Z2587 82) 98),Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R Z2881 u55 55),Z3876⟩,⟨(R u87 Z1156 87),(R u48 Z2031 48),(R u127 (R u125 Z3151 125) 127),Z3985⟩,⟨(R Z1365 u59 59),Z2252,Z3456,Z4083⟩⟩,⟨⟨Z472,Z1532,Z2653,Z3786⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z3903 u72 72)⟩,⟨(R u87 Z1213 87),Z2106,(R u125 Z3208 125),Z4010⟩,⟨Z1402,(R Z2300 u61 61),Z3560,(R Z4112 u103 103)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z1574 u15 15) u23 23),Z2691,Z3816⟩,⟨(R u82 Z997 82),Z1874,Z2977,Z3923⟩,⟨Z1267,(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63),(R Z4045 u117 117)⟩,⟨Z1428,Z2354,Z3606,Z4130⟩⟩⟩,⟨⟨⟨⟨(R Z113 u7 7),(R Z4158 u117 117),(R Z113 u7 7),(R Z113 u7 7)⟩,(R Z1473 u61 61),Z2511,Z3682⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2778,Z3858⟩,⟨(R u18 Z1087 18),(R u48 Z2013 48),(R Z3094 u59 59),(R Z3949 u103 103)⟩,⟨(R u82 Z1331 82),Z2223,Z3392,Z4068⟩⟩,⟨⟨Z406,Z1512,(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z1795 u67 67) u97 97) u103 103),Z2898,Z3881⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2067,(R u127 (R u125 Z3163 125) 127),(R Z3993 u103 103)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2259,Z3491,Z4095⟩⟩,⟨⟨Z515,Z1540,Z2664,Z3792⟩,⟨(R Z940 u23 23),(R u98 Z1838 98),(R u125 Z2945 125),(R Z3908 u72 72)⟩,⟨Z1226,Z2117,(R u125 Z3212 125),Z4014⟩,⟨Z1410,(R u48 Z2330 48),Z3575,Z4117⟩⟩,⟨⟨Z607,Z1628,Z2706,Z3827⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2990,(R Z3928 u103 103)⟩,⟨Z1286,(R u98 Z2158 98),(R u63 (R u48 Z3274 48) 63),Z4049⟩,⟨Z1433,Z2375,Z3616,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4162,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u125 Z1491 125),Z2541,Z3697⟩,⟨(R Z722 u77 77),Z1746,Z2795,Z3862⟩,⟨(R u82 Z1107 82),(R u48 Z2019 48),Z3113,Z3955⟩,⟨Z1342,(R u48 Z2230 48),Z3422,Z4073⟩⟩,⟨⟨(R u1 Z424 1),Z1516,Z2624,Z3760⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R (R Z2909 u119 119) u128 128),Z3885⟩,⟨Z1198,Z2076,Z3194,Z3997⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2271 u112 112),Z3498,(R Z4103 u103 103)⟩⟩,⟨⟨Z522,Z1548,Z2671,Z3801⟩,⟨(R u87 Z961 87),Z1854,(R u125 Z2957 125),(R (R Z3913 u72 72) u117 117)⟩,⟨Z1242,(R u34 Z2126 34),(R u63 Z3236 63),Z4035⟩,⟨Z1415,Z2335,Z3582,Z4121⟩⟩,⟨⟨Z625,(R Z1632 u16 16),(R (R Z2721 u55 55) u61 61),Z3831⟩,⟨Z1023,(R u34 Z1918 34),Z2995,Z3933⟩,⟨(R u18 Z1297 18),Z2174,Z3321,Z4054⟩,⟨Z1440,(R u63 Z2394 63),Z3620,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4151,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1447,(R u48 (R Z2457 u16 16) 48),Z3639⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),Z2755,Z3840⟩,⟨(R Z1046 u23 23),(R u98 Z1943 98),Z3071,Z3938⟩,⟨(R u82 Z1316 82),(R Z2195 u59 59),Z3333,(R Z4060 u117 117)⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,Z1503,(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z1763,Z2875,Z3873⟩,⟨(R u82 Z1120 82),Z2027,(R Z3121 u123 123),Z3960⟩,⟨Z1353,(R u48 Z2241 48),Z3446,Z4078⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z1528,(R (R Z2646 u119 119) u123 123),Z3765⟩,⟨(R u82 Z912 82),Z1824,Z2921,(R Z3899 u72 72)⟩,⟨(R Z1205 u23 23),Z2091,(R Z3199 u61 61),(R Z4007 u117 117)⟩,⟨Z1399,Z2294,Z3525,(R (R Z4109 u103 103) u117 117)⟩⟩,⟨⟨Z575,(R u63 Z1557 63),Z2681,Z3809⟩,⟨(R u18 Z981 18),Z1867,Z2969,Z3918⟩,⟨Z1262,Z2140,(R u63 (R u48 Z3267 48) 63),Z4042⟩,⟨Z1425,(R u48 Z2343 48),Z3595,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1469 u61 61),(R u48 (R Z2461 u16 16) 48),Z3665⟩,⟨Z677,(R u34 Z1719 34),Z2767,Z3848⟩,⟨(R u18 Z1077 18),(R (R Z1983 u7 7) u55 55),Z3091,Z3945⟩,⟨(R u82 Z1325 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3341,Z4064⟩⟩,⟨⟨Z365,Z1508,Z2594,Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,(R Z2883 u55 55),Z3878⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z2059 u72 72) u103 103) u112 112),(R u127 (R u125 Z3153 125) 127),Z3986⟩,⟨(R Z1367 u59 59),Z2253,Z3458,Z4088⟩⟩,⟨⟨Z488,Z1534,Z2654,Z3787⟩,⟨Z926,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),(R Z3904 u72 72)⟩,⟨(R u87 Z1215 87),Z2109,(R u125 Z3209 125),Z4011⟩,⟨Z1404,(R Z2302 u61 61),Z3561,(R Z4113 u103 103)⟩⟩,⟨⟨(R Z591 u16 16),Z1606,Z2696,Z3817⟩,⟨(R u82 Z998 82),(R (R (R (R Z1901 u69 69) u97 97) u103 103) u117 117),Z2978,Z3924⟩,⟨Z1273,(R u98 Z2152 98),(R u63 Z3271 63),Z4046⟩,⟨Z1429,Z2362,Z3613,Z4131⟩⟩⟩,⟨⟨⟨⟨Z146,(R Z4159 u117 117),Z146,Z146⟩,Z1478,Z2513,Z3683⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),Z2779,Z3859⟩,⟨(R u18 Z1088 18),Z2014,(R Z3096 u59 59),Z3950⟩,⟨(R u82 Z1332 82),(R u48 Z2224 48),Z3395,Z4069⟩⟩,⟨⟨(R u1 Z417 1),Z1513,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2904,Z3882⟩,⟨Z1182,Z2070,(R u127 (R u125 Z3166 125) 127),(R Z3994 u103 103)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2265,Z3493,Z4097⟩⟩,⟨⟨Z516,Z1541,Z2665,Z3794⟩,⟨(R u87 Z948 87),(R u98 Z1839 98),Z2946,(R Z3910 u72 72)⟩,⟨Z1235,(R u34 Z2119 34),Z3221,Z4015⟩,⟨Z1412,(R u48 Z2331 48),Z3577,Z4118⟩⟩,⟨⟨(R u80 Z610 80),(R Z1629 u16 16),Z2707,Z3828⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2991,Z3929⟩,⟨Z1288,(R u98 Z2163 98),Z3317,Z4050⟩,⟨Z1436,(R u63 (R u48 Z2385 48) 63),Z3617,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1494 u77 77) u95 95),(R u34 (R u18 Z2551 18) 34),Z3708⟩,⟨(R u80 (R u79 Z804 79) 80),Z1751,(R Z2801 u117 117),Z3863⟩,⟨(R u82 Z1108 82),(R u48 Z2020 48),Z3117,(R Z3956 u117 117)⟩,⟨Z1343,Z2233,Z3437,(R Z4074 u117 117)⟩⟩,⟨⟨(R u1 Z426 1),Z1519,Z2630,Z3761⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2910 u119 119) u128 128),Z3886⟩,⟨Z1199,Z2077,Z3195,Z3998⟩,⟨Z1394,(R Z2275 u112 112),Z3500,(R Z4104 u103 103)⟩⟩,⟨⟨Z532,Z1549,Z2673,Z3803⟩,⟨(R Z967 u67 67),Z1855,(R Z2962 u123 123),(R Z3914 u72 72)⟩,⟨Z1248,(R u34 Z2128 34),(R u63 Z3246 63),Z4036⟩,⟨Z1420,Z2337,Z3585,Z4122⟩⟩,⟨⟨Z626,(R u80 Z1644 80),(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨Z1032,(R u34 Z1922 34),Z3003,Z3934⟩,⟨(R u18 Z1299 18),Z2179,Z3323,Z4055⟩,⟨Z1441,(R u63 Z2396 63),Z3632,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
