import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404182 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1126003273486385306) (lf 1117020816129196200) (lf 136351925076026)) (node (lf 12013723795) (lf 129206509461643) (lf 13872528070710125199448) (lf 12013723795)) (node (lf 1368103) (lf 14363025554) (lf 3391797) (lf 1368103)) (node (lf 96768768655502) (lf 53332555702301) (lf 3424627) (lf 96768768655502))) (node (node (lf 22541666230281) (lf 1548445) (lf 1941613) (lf 131957099724906)) (node (lf 100615582834823) (lf 15906611405) (lf 16846332125) (lf 100615582834823)) (node (lf 3825541159) (lf 12617996333166656798742) (lf 3293509) (lf 3825541159)) (node (lf 16174686353) (lf 123160269340878) (lf 3408255) (lf 16174686353))) (node (node (lf 13624500363) (lf 47834057990151) (lf 70926084153393) (lf 13624500363)) (node (lf 1269787) (lf 1712209) (lf 2048222) (lf 1269787)) (node (lf 129204361732267) (lf 66526426882073) (lf 3359067) (lf 129204361732267)) (node (lf 7852204085) (lf 1013431976714698912) (lf 102264782405656) (lf 7852204085))) (node (node (lf 1187857) (lf 4899528713) (lf 203417436569682) (lf 1187857)) (node (lf 53328528777241) (lf 123709085556881) (lf 3490065) (lf 53328528777241)) (node (lf 12685025453) (lf 136904298930329) (lf 3506535) (lf 12685025453)) (node (lf 12282380438) (lf 1044962122311188646) (lf 1753174) (lf 12282380438)))) (node (node (node (lf 9799024774) (lf 33539064438813) (lf 58830516477995) (lf 136353267253326)) (node (lf 14161436819) (lf 5436448843) (lf 13872528070709319761976) (lf 14161436819)) (node (lf 56628003266567) (lf 14832804051) (lf 3473719) (lf 56628003266567)) (node (lf 62125695688749) (lf 14832803997) (lf 3342709) (lf 62125695688749))) (node (node (lf 900812294652502150) (lf 1540256) (lf 1639371844329504812) (lf 900812294652502150)) (node (lf 819738705199775878) (lf 12322848423588720623686) (lf 16443613405) (lf 819738705199775878)) (node (lf 11879653543) (lf 119311441649815) (lf 3359055) (lf 11879653543)) (node (lf 3557187603) (lf 106390194929471084095537184) (lf 3539327) (lf 3557187603))) (node (node (lf 9887797121271134789642) (lf 127007486189767) (lf 13577380161131920359472) (lf 9887797121271134789642)) (node (lf 85772310036618) (lf 53331750412305) (lf 3162371) (lf 85772310036618)) (node (lf 129205167055019) (lf 66526963769369) (lf 3539291) (lf 129205167055019)) (node (lf 16443154611) (lf 7181492323) (lf 128653061865496) (lf 16443154611))) (node (node (lf 82209907429036952849072136) (lf 14564335817) (lf 2007157) (lf 82209907429036952849072136)) (node (lf 10805813393) (lf 8265082710607389065360) (lf 3178789) (lf 10805813393)) (node (lf 8707709976289488486540) (lf 9150562459341049888920) (lf 3457387) (lf 8707709976289488486540)) (node (lf 66524279119897) (lf 66528037642343) (lf 1966192) (lf 66524279119897)))) (node (node (node (lf 4765048839) (lf 1548475) (lf 1630361895557480490) (lf 131955757547606)) (node (lf 954862087250813074) (lf 6241787981) (lf 16712106200) (lf 954862087250813074)) (node (lf 100616656707719) (lf 16443449557) (lf 3440955) (lf 100616656707719)) (node (lf 132503030849709) (lf 794719) (lf 3449251) (lf 132503030849709))) (node (node (lf 10403029131) (lf 1679561) (lf 15906726061) (lf 10403029131)) (node (lf 84628054252200188107210760) (lf 114912858300559) (lf 137455329968348) (lf 84628054252200188107210760)) (node (lf 1400875) (lf 999917878962176150) (lf 3490127) (lf 1400875)) (node (lf 100617462112403) (lf 123710025212065) (lf 113259361976336) (lf 100617462112403))) (node (node (lf 1171471) (lf 118211393151111) (lf 132506789224625) (lf 1171471)) (node (lf 51131384569877) (lf 62127843385361) (lf 3350935) (lf 51131384569877)) (node (lf 1053944578930204810) (lf 136904298930391) (lf 3473761) (lf 1053944578930204810)) (node (lf 1499191) (lf 1612345848116297798) (lf 126454307012636) (lf 1499191))) (node (node (lf 114910844690577) (lf 8560262142083443769480) (lf 1675405039931916340) (lf 114910844690577)) (node (lf 15100813465) (lf 5839167571) (lf 3326245) (lf 15100813465)) (node (lf 1360113478899384334) (lf 1558297154291384346) (lf 3244397) (lf 1360113478899384334)) (node (lf 1414163272302936090) (lf 132506789404841) (lf 126455514972206) (lf 1414163272302936090)))) (node (node (node (lf 13355835527) (lf 12685058205) (lf 1126029664987136202) (lf 131956428636256)) (node (lf 47830433718279) (lf 14832738507) (lf 2056427) (lf 47830433718279)) (node (lf 127005338427527) (lf 1761367) (lf 3547567) (lf 127005338427527)) (node (lf 11879686289) (lf 6376054863) (lf 3219847) (lf 11879686289))) (node (node (lf 11476787339) (lf 1630279) (lf 1080994218401956012) (lf 11476787339)) (node (lf 972865490711134356) (lf 936862535504150670) (lf 134156258083004) (lf 972865490711134356)) (node (lf 58827831861259) (lf 1777753) (lf 3424599) (lf 58827831861259)) (node (lf 100067639189650) (lf 123709890896033) (lf 131951059927056) (lf 100067639189650))) (node (node (lf 113811198697611) (lf 1035945575462789254) (lf 132506722107568) (lf 113811198697611)) (node (lf 8117414157133615939724) (lf 132506252353743) (lf 3514795) (lf 8117414157133615939724)) (node (lf 7315365933) (lf 123709622493337) (lf 3359079) (lf 7315365933)) (node (lf 1396146124410372118) (lf 128108608413863) (lf 1425454) (lf 1396146124410372118))) (node (node (lf 82814444134824463330082835) (lf 58829174300683) (lf 136355885252788) (lf 82814444134824463330082835)) (node (lf 1417385) (lf 679955) (lf 3440943) (lf 1417385)) (node (lf 97318524477583) (lf 6510321749) (lf 3457393) (lf 97318524477583)) (node (lf 102816351084699) (lf 136905372803241) (lf 131953610063926) (lf 102816351084699))))) (node (node (node (node (lf 1138823) (lf 1126002723126591642) (lf 1117024664621220008) (lf 117661569302606)) (node (lf 14161207443) (lf 113263389532298) (lf 13872528070710125199416) (lf 14161207443)) (node (lf 56628003282983) (lf 7852433491) (lf 3359031) (lf 56628003282983)) (node (lf 96218677297294) (lf 15101305045) (lf 3473779) (lf 96218677297294))) (node (node (lf 110512261243017) (lf 12684992669) (lf 62129722712141) (lf 136355146301546)) (node (lf 118209782161559) (lf 15906480269) (lf 16846332093) (lf 118209782161559)) (node (lf 2751782921) (lf 12617996332616565440534) (lf 3342661) (lf 2751782921)) (node (lf 8855234388183685070992) (lf 1843297) (lf 3441023) (lf 8855234388183685070992))) (node (node (lf 15944059559947) (lf 12027664488512367419398) (lf 13577380161132188991568) (lf 15944059559947)) (node (lf 32437539397651) (lf 44535523155985) (lf 8658034801) (lf 32437539397651)) (node (lf 102815948431499) (lf 66526963769429) (lf 3391835) (lf 102815948431499)) (node (lf 93091568025198314593337364) (lf 1013431976446263456) (lf 117657945423896) (lf 93091568025198314593337364))) (node (node (lf 44531361898505) (lf 14027399367) (lf 203417436569650) (lf 44531361898505)) (node (lf 53328528777233) (lf 132506252353737) (lf 3522833) (lf 53328528777233)) (node (lf 11879686285) (lf 136903761928345) (lf 3539303) (lf 11879686285)) (node (lf 12282282134) (lf 127558852591782) (lf 1835104) (lf 12282282134)))) (node (node (node (lf 2617368583) (lf 12685107381) (lf 1630362445917470794) (lf 123159664394326)) (node (lf 15944596496403) (lf 6241755211) (lf 136905641238745) (lf 15944596496403)) (node (lf 56628540137479) (lf 16443416787) (lf 3506487) (lf 56628540137479)) (node (lf 26941189333009) (lf 14832738461) (lf 3252619) (lf 26941189333009))) (node (node (lf 5033287691) (lf 12617908384) (lf 16175177963) (lf 5033287691)) (node (lf 963853893275631750) (lf 12322848423588720623630) (lf 16443613373) (lf 963853893275631750)) (node (lf 15637749927) (lf 118211661586583) (lf 3408207) (lf 15637749927)) (node (lf 3959873587) (lf 106390194929471084095471648) (lf 85771570872336) (lf 3959873587))) (node (node (lf 774704907479523466) (lf 113812943986823) (lf 132507057856721) (lf 774704907479523466)) (node (lf 1286173) (lf 62127843434513) (lf 3187075) (lf 1286173)) (node (lf 129204361715851) (lf 123709622509781) (lf 3318163) (lf 129204361715851)) (node (lf 16443220149) (lf 1884387) (lf 131951596797976) (lf 16443220149))) (node (node (lf 97317584773263) (lf 15638077641) (lf 8121131093) (lf 97317584773263)) (node (lf 15100813469) (lf 8855378520966094717072) (lf 3195173) (lf 15100813469)) (node (lf 1433647) (lf 9150593986187843141784) (lf 3506539) (lf 1433647)) (node (lf 66524279021593) (lf 66527500754985) (lf 2031736) (lf 66524279021593)))) (node (node (node (lf 11208302727) (lf 12685107381) (lf 130307900334283) (lf 136353804124246)) (node (lf 954862087519248530) (lf 7315529805) (lf 136905574121688) (lf 954862087519248530)) (node (lf 127005875314855) (lf 14564368533) (lf 3473723) (lf 127005875314855)) (node (lf 11879702697) (lf 6510338127) (lf 3473785) (lf 11879702697))) (node (node (lf 11476770955) (lf 1745097) (lf 16175177933) (lf 11476770955)) (node (lf 88520954929301) (lf 114912858267791) (lf 137455329968316) (lf 88520954929301)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3539279) (lf 32438747504683)) (node (lf 102816485367955) (lf 123710025179297) (lf 117657408552976) (lf 102816485367955))) (node (node (lf 25839664226315) (lf 127008023044231) (lf 132506990739664) (lf 25839664226315)) (node (lf 121506840682651) (lf 62128917192721) (lf 3416479) (lf 121506840682651)) (node (lf 3288703019) (lf 136903762043081) (lf 3490145) (lf 3288703019)) (node (lf 1396146674501828646) (lf 1612345848116297766) (lf 128653330300956) (lf 1396146674501828646))) (node (node (lf 7674638247921714299016) (lf 1663051) (lf 16712114389) (lf 7674638247921714299016)) (node (lf 15100813457) (lf 5704933395) (lf 3522857) (lf 15100813457)) (node (lf 1360112928808026126) (lf 1558297154291318810) (lf 3342701) (lf 1360112928808026126)) (node (lf 1414162721943142426) (lf 136904835915977) (lf 131953073193006) (lf 1414162721943142426)))) (node (node (node (lf 11208417415) (lf 1548469) (lf 1126029664987136170) (lf 136354475212896)) (node (lf 47832447000599) (lf 15906480331) (lf 2056379) (lf 47832447000599)) (node (lf 819750800968704134) (lf 47834326425623) (lf 3178821) (lf 819750800968704134)) (node (lf 16174686381) (lf 15101321431) (lf 3416479) (lf 16174686381))) (node (node (lf 13624270987) (lf 47834058006599) (lf 1974385) (lf 13624270987)) (node (lf 972861642219094152) (lf 999913480378728590) (lf 1056863) (lf 972861642219094152)) (node (lf 10994736874783114616842) (lf 53332287348809) (lf 3473751) (lf 10994736874783114616842)) (node (lf 102266662445202) (lf 123709622460577) (lf 136349106503696) (lf 102266662445202))) (node (node (lf 113811198697607) (lf 5436416071) (lf 1085497268139327664) (lf 113811198697607)) (node (lf 8117414155484147122316) (lf 123709085573265) (lf 3547567) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 136903762026649) (lf 3408231) (lf 11879686315)) (node (lf 100617327796375) (lf 127008828350631) (lf 1490998) (lf 100617327796375))) (node (node (lf 10134659219) (lf 7181262859) (lf 70926621122617) (lf 10134659219)) (node (lf 1482921) (lf 118211795902611) (lf 3457327) (lf 1482921)) (node (lf 792729753094504590) (lf 6510321741) (lf 3482023) (lf 792729753094504590)) (node (lf 846779546229620890) (lf 132506789159081) (lf 136351656640566) (lf 846779546229620890))))) (node (node (node (node (lf 1204359) (lf 1548349) (lf 1925227) (lf 123159127523406)) (node (lf 12013756563) (lf 128656552321162) (lf 13872528070710125068344) (lf 12013756563)) (node (lf 56628540153895) (lf 6241853525) (lf 3408183) (lf 56628540153895)) (node (lf 1450033) (lf 15101305037) (lf 3506547) (lf 1450033))) (node (node (lf 756688309946753158) (lf 12685025441) (lf 62129722712109) (lf 136355548954736)) (node (lf 118209782145171) (lf 8707854109071898132620) (lf 16846266589) (lf 118209782145171)) (node (lf 7046832169) (lf 119311441748119) (lf 3162439) (lf 7046832169)) (node (lf 1466419) (lf 53332555800657) (lf 3473791) (lf 1466419))) (node (node (lf 24740957921293) (lf 12027736550504451858438) (lf 13577380161132188991536) (lf 24740957921293)) (node (lf 3959660571) (lf 53331750412361) (lf 8658034785) (lf 3959660571)) (node (lf 129205167038635) (lf 66526963769417) (lf 3440987) (lf 129205167038635)) (node (lf 12685058227) (lf 1013430876934635680) (lf 123155503644696) (lf 12685058227))) (node (node (lf 44533509398537) (lf 14564270279) (lf 203417436438578) (lf 44533509398537)) (node (lf 53328528744465) (lf 123709085524113) (lf 3391763) (lf 53328528744465)) (node (lf 15906250925) (lf 8265118743802991411352) (lf 3359083) (lf 15906250925)) (node (lf 100617260679318) (lf 127008761233574) (lf 1884262) (lf 100617260679318)))) (node (node (node (lf 4764852231) (lf 12685107373) (lf 1630362445917470762) (lf 126458199326806)) (node (lf 29139004497941) (lf 7315497035) (lf 136905574121688) (lf 29139004497941)) (node (lf 100617059377319) (lf 14295916693) (lf 3522871) (lf 100617059377319)) (node (lf 62125695688721) (lf 1008927826794610844) (lf 3375481) (lf 62125695688721))) (node (node (lf 2885902347) (lf 1441952) (lf 132507057873101) (lf 2885902347)) (node (lf 1253401) (lf 12322848423588720590862) (lf 16443482301) (lf 1253401)) (node (lf 11879653513) (lf 122609976533143) (lf 3440975) (lf 11879653513)) (node (lf 3959840787) (lf 106390194929471083827036192) (lf 1179664) (lf 3959840787))) (node (node (lf 918828891648401546) (lf 127008023060679) (lf 132507057856689) (lf 918828891648401546)) (node (lf 33537319477275) (lf 62127843418129) (lf 3293443) (lf 33537319477275)) (node (lf 129205167022219) (lf 136903762043093) (lf 3375457) (lf 129205167022219)) (node (lf 16443154581) (lf 1917155) (lf 136349643374616) (lf 16443154581))) (node (node (lf 114909770817679) (lf 15638143177) (lf 8121131061) (lf 114909770817679)) (node (lf 10805780625) (lf 8855446076609772716176) (lf 3227941) (lf 10805780625)) (node (lf 1360113478899417126) (lf 5570650139) (lf 3539307) (lf 1360113478899417126)) (node (lf 1414163272303001642) (lf 136905372803303) (lf 117659421818926) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 103916399599773) (lf 130307900334251) (lf 126458870415456)) (node (lf 1237015) (lf 7315628109) (lf 16712007896) (lf 1237015)) (node (lf 100617059360903) (lf 16443482325) (lf 3522875) (lf 100617059360903)) (node (lf 11879702673) (lf 778327) (lf 3539321) (lf 11879702673))) (node (node (lf 13624254603) (lf 1745101) (lf 16175177901) (lf 13624254603)) (node (lf 119307817394327) (lf 113813078204559) (lf 137455329837244) (lf 119307817394327)) (node (lf 58827831877675) (lf 999917878962077846) (lf 3359063) (lf 58827831877675)) (node (lf 102816619585683) (lf 123710025113761) (lf 123154966773776) (lf 102816619585683))) (node (node (lf 43433863553039) (lf 963883583378350214) (lf 132506990739632) (lf 43433863553039)) (node (lf 121506840682645) (lf 123709085573325) (lf 3449251) (lf 121506840682645)) (node (lf 3020251149) (lf 136903762043033) (lf 3514795) (lf 3020251149)) (node (lf 1396146674501828630) (lf 1612345848116068390) (lf 131951865233436) (lf 1396146674501828630))) (node (node (lf 5570224147) (lf 7181279307) (lf 16712114357) (lf 5570224147)) (node (lf 1008894837687255184) (lf 712787) (lf 3244331) (lf 1008894837687255184)) (node (lf 97318524510375) (lf 1558297153620230170) (lf 3375473) (lf 97318524510375)) (node (lf 103916399648939) (lf 136904835915945) (lf 136351119769646) (lf 103916399648939)))) (node (node (node (lf 13355901063) (lf 12684992669) (lf 1126029664986939562) (lf 131956831289446)) (node (lf 100615582834835) (lf 14832771277) (lf 16846250171) (lf 100615582834835)) (node (lf 1035923583082487942) (lf 12617996333166656897094) (lf 3195205) (lf 1035923583082487942)) (node (lf 11879653521) (lf 15101321423) (lf 3359103) (lf 11879653521))) (node (node (lf 11476885643) (lf 56630687899719) (lf 62129722695729) (lf 11476885643)) (node (lf 972865490711134344) (lf 999913480378695822) (lf 25636634718) (lf 972865490711134344)) (node (lf 102816082665643) (lf 66526963769431) (lf 3490135) (lf 102816082665643)) (node (lf 102266796662930) (lf 1013431976714764496) (lf 85772107743256) (lf 102266796662930))) (node (node (lf 783705509597364358) (lf 5973286983) (lf 7852548179) (lf 783705509597364358)) (node (lf 8117414157133615890572) (lf 132505178595473) (lf 3383707) (lf 8117414157133615890572)) (node (lf 12684992683) (lf 136904298930377) (lf 3424615) (lf 12684992683)) (node (lf 100617260679318) (lf 127558852821190) (lf 1523770) (lf 100617260679318))) (node (node (lf 12013707411) (lf 129206509478091) (lf 66528306077753) (lf 12013707411)) (node (lf 1482925) (lf 117661972979858) (lf 3506479) (lf 1482925)) (node (lf 96768768688294) (lf 6510321693) (lf 3506545) (lf 96768768688294)) (node (lf 1126003273486450858) (lf 136904835670185) (lf 123157785346106) (lf 1126003273486450858))))) (node (node (node (node (lf 1204363) (lf 33539064504349) (lf 59930564976683) (lf 131955220676686)) (node (lf 14161240211) (lf 1679437) (lf 13872496542763149099064) (lf 14161240211)) (node (lf 56628540203047) (lf 14564368595) (lf 3424567) (lf 56628540203047)) (node (lf 26941189365777) (lf 15101304989) (lf 3539315) (lf 26941189365777))) (node (node (lf 900812294115631238) (lf 1540272) (lf 1639370194860736556) (lf 900812294115631238)) (node (lf 118209782145159) (lf 1695823) (lf 16846266557) (lf 118209782145159)) (node (lf 89464347826477860678582280) (lf 122610110881943) (lf 3211591) (lf 89464347826477860678582280)) (node (lf 3959857203) (lf 106389051217826615441096736) (lf 3506559) (lf 3959857203))) (node (node (lf 42333143965709) (lf 118211393167559) (lf 13577380161132188794928) (lf 42333143965709)) (node (lf 102814874558603) (lf 62128917192783) (lf 8657969249) (lf 102814874558603)) (node (lf 102816082649227) (lf 53332287234073) (lf 3490139) (lf 102816082649227)) (node (lf 12148170901) (lf 1859683) (lf 126454038577176) (lf 12148170901))) (node (node (lf 82209907429036952849072140) (lf 15638012103) (lf 203416228479026) (lf 82209907429036952849072140)) (node (lf 10805813401) (lf 132506252353681) (lf 3490073) (lf 10805813401)) (node (lf 15906349229) (lf 9150593986187843240088) (lf 3391851) (lf 15906349229)) (node (lf 66524279136281) (lf 1908841) (lf 1917034) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 12685107357) (lf 1630362445917274154) (lf 128657222615126)) (node (lf 954848893111279762) (lf 5167996941) (lf 16712106216) (lf 954848893111279762)) (node (lf 127005338443943) (lf 14832836821) (lf 3391803) (lf 127005338443943)) (node (lf 11879702701) (lf 1826911) (lf 3424633) (lf 11879702701))) (node (node (lf 5033517067) (lf 178126521466952) (lf 15906726093) (lf 5033517067)) (node (lf 84628054252200188107210772) (lf 12322848423038629232654) (lf 15906611389) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 999917878962176198) (lf 3457359) (lf 15637815465)) (node (lf 102816619602099) (lf 123710025212121) (lf 102264245534736) (lf 102816619602099))) (node (node (lf 918828892453707914) (lf 127008023109831) (lf 132507057660081) (lf 918828892453707914)) (node (lf 51129237069845) (lf 62128917192777) (lf 3326211) (lf 51129237069845)) (node (lf 1053937981860438154) (lf 123709622509769) (lf 3440993) (lf 1053937981860438154)) (node (lf 1098981675319574676) (lf 1892455) (lf 1277980) (lf 1098981675319574676))) (node (node (lf 114910844559503) (lf 14564270217) (lf 7852433461) (lf 114910844559503)) (node (lf 123705863905425) (lf 1728595) (lf 3309861) (lf 123705863905425)) (node (lf 1360113478899417102) (lf 1558297154291384394) (lf 3178861) (lf 1360113478899417102)) (node (lf 1414163272303001626) (lf 132506789404873) (lf 123156980039726) (lf 1414163272303001626)))) (node (node (node (lf 11208351879) (lf 12685107373) (lf 138004481728683) (lf 128657893703776)) (node (lf 47830433718291) (lf 14027432139) (lf 136905574121688) (lf 47830433718291)) (node (lf 127005875364007) (lf 16443416725) (lf 3350935) (lf 127005875364007)) (node (lf 16174686383) (lf 778319) (lf 3187075) (lf 16174686383))) (node (node (lf 10403045515) (lf 14228750536) (lf 15906480301) (lf 10403045515)) (node (lf 119307817394325) (lf 999913480378728646) (lf 137454792966332) (lf 119307817394325)) (node (lf 58827831894059) (lf 999917328870719638) (lf 3408215) (lf 58827831894059)) (node (lf 102266796671155) (lf 123709890961569) (lf 126453501706256) (lf 102266796671155))) (node (node (lf 113811198713999) (lf 1035941177416278150) (lf 132506990543024) (lf 113811198713999)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 3482023) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 136904298930389) (lf 3539297) (lf 7315267629)) (node (lf 1396146674501730326) (lf 1612345298024710182) (lf 136349911810076) (lf 1396146674501730326))) (node (node (lf 5570256915) (lf 7181295691) (lf 16443416757) (lf 5570256915)) (node (lf 160532187676712) (lf 5839151123) (lf 3408175) (lf 160532187676712)) (node (lf 97318524510351) (lf 1810525) (lf 3441009) (lf 97318524510351)) (node (lf 138001394393267) (lf 136905372803273) (lf 123157516910646) (lf 138001394393267)))) (node (node (node (lf 13356032135) (lf 1548461) (lf 1126029114627145898) (lf 136354877866086)) (node (lf 118207768879251) (lf 15906513101) (lf 16846332141) (lf 118207768879251)) (node (lf 1384489) (lf 12617996333166656897046) (lf 3227973) (lf 1384489)) (node (lf 16174686377) (lf 14967038159) (lf 3383707) (lf 16174686377))) (node (node (lf 13624369291) (lf 56630687948871) (lf 70926084153425) (lf 13624369291)) (node (lf 972865490711117960) (lf 999912930287337614) (lf 2056415) (lf 972865490711117960)) (node (lf 96218878664843) (lf 53332287348761) (lf 3539287) (lf 96218878664843)) (node (lf 1482805) (lf 1013431976714764448) (lf 1245208) (lf 1482805))) (node (node (lf 927820697673220230) (lf 7047028807) (lf 6644457523) (lf 927820697673220230)) (node (lf 1318945) (lf 132506252353741) (lf 3293453) (lf 1318945)) (node (lf 15906218155) (lf 123709622395033) (lf 3457383) (lf 15906218155)) (node (lf 12282380454) (lf 127558852821158) (lf 1687630) (lf 12282380454))) (node (node (lf 10403111059) (lf 113813212455051) (lf 70926621024313) (lf 10403111059)) (node (lf 12081004712) (lf 14228807826) (lf 3522863) (lf 12081004712)) (node (lf 96768768688270) (lf 6241820701) (lf 3391859) (lf 96768768688270)) (node (lf 1126003273486450842) (lf 1080992019110232232) (lf 128655343566906) (lf 1126003273486450842))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189e2da818d0bdd 0xaea314c269046d 0x1562315c2bf04c6 0x164427c462d8b3e) (w 0x186a318c55d0c5f 0x171a319c61507d2 0xd242e546358692 0x17231bc6250c32)) (q (w 0x18d430a46398072 0x16442c746358c3e 0x163c2c885768c77 0x153e2c8854e8aef) (w 0x12f22c7c3e90901 0x163226ec4dd0b3a 0x167c2ce463d8b3e 0x190625e854d0c7f))) (q (q (w 0x18b42c64643875a 0x19161f4858f07a2 0x191e30e82d30b6d 0x17a4324c2d30b59) (w 0x193626b855e8c97 0x18fc2c6464f87ae 0x140a328c4bd0c7f 0x4ac20145038c7a)) (q (w 0xaf414b86288c7b 0x19562cf85748ca7 0x167625e84490b3a 0x109c28f858b0ae1) (w 0x15542704427845e 0x195e0a4818289c3 0x78a32cc10702d9 0x12f232dc0a1022a)))) (q (q (q (w 0x3941d645a78b4e 0x194c15f465d85a6 0x197e1c885e28ca7 0x1774330c13702dd) (w 0x9fc15b46638bb2 0x156632a855884ff 0x114a13fc4bf04fd 0xd5424a46658856)) (q (w 0x19a62aa85528ccf 0x8b2297c57b0a5d 0xb8c1e1466b833e 0x19be2aa85308cdb) (w 0x1354283467189fa 0x15342cf854089ab 0x19ce2cd850e8a83 0x13c411784d10a45))) (q (q (w 0xe0c16b82368ceb 0x19de1df83c3070a 0x12f233cc24f056d 0xb541e045a38b46) (w 0xd7c1ac8237070a 0x8da33dc39d0cee 0x179a33ec3850706 0x594115467f826e)) (q (w 0x13ea340c21f096e 0xb5411b468389ae 0x1a1e1cb85de8d0b 0x14e2344c4d90a15) (w 0x167c29a468b8b22 0x1692346c58d0a6b 0x13ee25e84fb0af6 0x136c27f468f82e2))))) (q (q (q (q (w 0x1a4609f817e89ff 0x1a4e10f818f0455 0x123a34ac3550921 0x64c07f4697825e) (w 0x1a6e0c780fe8d33 0x13c234ec51b045d 0x1192268c0f709a2 0x1302269c4d30afe)) (q (w 0x64c34d44f18936 0x89c0ad81fc8d37 0xf40fe469f841a 0x126c10046a183fe) (w 0x65c11346a38422 0x1a9e33985048d4b 0x7ba354c1d903de 0xe7426046ab8356))) (q (q (w 0x14a62cf85288d5b 0x150a357c2e30cf9 0x1ace29b86b18b36 0xdc235ac24f0579) (w 0xab42ef46b785ea 0x131c1f685e88d73 0x17aa35dc5e30bca 0x1afe2f186bd898a)) (q (w 0x1b0626184c70c35 0x17ee2fb84c50bf5 0x3fa283c62f0a0d 0x124424a81cb025e) (w 0x66c115462f82c2 0x18ba362c21f0d87 0x3c4114822d06c2 0x136429886b88c5f)))) (q (q (q (w 0xec02e44d989fa 0x77a298c2bd056e 0x45c34d86b9838a 0x1b261ca85e08d8f) (w 0xf52365c1170305 0xf242f346cd87d2 0x1b460e380928d9f 0x1b4e30a84c50c3d)) (q (w 0x115c22a826b0801 0x4340c981808dab 0x186426286248daf 0x6bc0fe46c18d82) (w 0x9b422c46d98416 0xa5c17646db84d2 0x1b7615e82bf04d2 0x17d22bcc4d70af1))) (q (q (w 0x107236fc5ed067a 0x15920aec15d02ce 0x4dc0f8459f8b3e 0x16062c885808dc3) (w 0xaf415f82970509 0x159632a85648dc7 0x161a32ac42108a9 0x166c28246e589b6)) (q (w 0x1ba62c684888dcf 0x13a4375c5970991 0x1212274c0f70002 0x166c2bf46ed8692) (w 0x1bc609b81728ddf 0x132626584c90001 0x1222265c15b044d 0x542379c1d70a06)))))) (q (q (q (q (q (w 0x166c27b46f582b6 0x752287c50f0def 0x4dc2fa46f98356 0x136c28a46fb8c02) (w 0x14560f386ec89b7 0x1422376c10707ad 0xfc20f44d789ae 0x9ac17446fd807a)) (q (w 0x107a37fc45508ae 0x1122380c0390076 0x1222381c2d3031a 0x81425a470587d2) (w 0xb4c224470788d2 0x1a9c0e9470987d2 0x1c2e21584b08d4f 0x15fa386c31108f1))) (q (q (w 0x11a425a457f8dee 0x15ec2b4470f86ee 0x157a2bdc5130ad3 0x135e1eb81d309ae) (w 0x12dc25881cb08f1 0x1c4609b840e8abf 0x15ee207857b03e1 0x1414389c59b0acd)) (q (w 0x113e22784388e2b 0x114a38bc4db03d9 0x1bdc2b3471987de 0x1bde18a84b68acf) (w 0x60238dc2d90779 0x84425a471d830a 0x1c1625d87048e3f 0x1c861a782470669)))) (q (q (q (w 0x8da2aec5910ab9 0x1b942334591861e 0x4bc20046e58a1a 0xa12391c45308ae) (w 0xd3c11b4725807e 0x94419b47278696 0x1cae16c84568e53 0x150a396c35d046d)) (q (w 0x6940f245438dce 0x1b9e38e844883cb 0x60a38ec12f0929 0xb5c342472f8296) (w 0x1cc616c82b68d0b 0x111a399c49d0831 0x1bac28d47358aea 0x8da28dc22f0002))) (q (q (w 0x83410046eb85c6 0x19d633a80f68e6f 0x1ce611681610451 0x95239dc3110961) (w 0xb4c1d6473d84ca 0x15f62aa857c8e7f 0xf023a0c1b103c1 0x12123a1c0f305c2)) (q (w 0xea231fc4bd0c7e 0x1ac42d047458c82 0xdc42a181d48e8f 0x11522a1c2f50356) (w 0xe743984749833e 0x1d2e07382288e63 0xbc617b82f10a35 0xbde1af8359046d))))) (q (q (q (q (w 0x1cb228dc3e708b1 0xb7c375472d86ae 0x7240e581fc8dd7 0xaf400b85308e9b) (w 0xdc42a083a88e9f 0x154e2be85528ea3 0x7542bec6890a79 0x14e42a783a88d13)) (q (w 0x153e16384428a73 0xeb23a9c37d0e89 0x67411642c5858a 0x1d5e094811c8eab) (w 0x12f23acc2210451 0x83c3a545a18b42 0x148e291822e841f 0x19ea3adc2210e95))) (q (q (w 0x15641e8467b81e2 0x155429e45598886 0x1d7626d85a88a7b 0x14323afc4bd03e6) (w 0x7542d4850d8a32 0x26c0f38761897a 0xcbc00e83308ec7 0xaec00c82b68ecb)) (q (w 0x1da607882288ecf 0x1dae3b28257065d 0x1d9e15b876704b1 0x9661cf82590571) (w 0x163a3b6c3510779 0x6c08e46518ca2 0xf423b7c1df03c2 0x9cc20f477187d2)))) (q (q (q (w 0x1dd61fa84948ee7 0xf9228fc51f045d 0x107231ec3dd0c7a 0xffa3bbc13104e6) (w 0x148411747798256 0x109e0ab84268a43 0x151a3bdc3b30451 0x1d7425e45478aaa)) (q (w 0x106402082828ebb 0x1d740f7477d8836 0x12f43a383708ebb 0x1dfe11f82a88e8f) (w 0xcba38dc39d0e35 0x6c0ef4781849e 0x1f4368478383c2 0x19e61cf867880fb))) (q (q (w 0x163a368c39b0ed9 0x1aec35f458f8986 0x1ca61cf87288d77 0x1452390c39b0e41) (w 0x131c32e4515898a 0x191626186448cbb 0x1cfa33bc39d0ced 0xe443a8473f898e)) (q (w 0x133626680008ea3 0x1e2000c4cf0001 0x13ac07b407989ca 0x139627680f6899f) (w 0x49a07bc4ef01ed 0x14040e1412789e6 0x8be28e822e8387 0x12f2275c5a90979))))))) (q (q (q (q (q (q (w 0x166c03c44bd8b4a 0x70e2cd81c280f3 0x138a273c55509cd 0x146409344e38a32) (w 0x13b62cb8524824f 0x8ba267c599099d 0x162c272422f8b32 0x13be2c5851e89cb)) (q (w 0x133226fc54b09bd 0x152c29044cd8a96 0x628b800089e7 0x150a227c29f089d) (w 0x73c07f4501872a 0x146613b877e8a2f 0x53a28ec2a108ad 0x1a3418f451f807a))) (q (q (w 0x10cc3914485890a 0x149635983748a43 0xadc2a1c03b0509 0x15a425e454b857a) (w 0x12d40b384388aab 0xbf604182fc82cf 0x12da2c5c19b01fd 0x29c00445978422)) (q (w 0x4a40ef4599814a 0x1696102822a8b37 0x1582242c09b0909 0x8fc1e8836f0a8e) (w 0x694232456184ee 0x1a3600b80088b53 0x1df2242c1e70909 0x614224476d8856)))) (q (q (q (w 0x68a3bfc47d045a 0x1e16116822902c2 0x15d42c6877f0911 0x8a23bfc58d0902) (w 0x8341154787840a 0x59c25847898336 0x1e2e0e584b682cf 0x1e3606081a503fd)) (q (w 0x10623c7c5810a89 0x3412247918532 0xe241c58236848b 0x15ce26885728713) (w 0xcba39dc30f0e75 0xbfa3c9c23905de 0x1e5619a832f0106 0x8aa3cbc49d0981))) (q (q (w 0x98c22947998342 0x9ac22a479b84ce 0x914154479d88ae 0x86407f42458556) (w 0x1e860d0822c8f3f 0x110c2248295084d 0xa2c205442787d2 0x99c1ef428b852a)) (q (w 0x9b4332429587ca 0x31c10047a384d2 0x1bac1e0414d829a 0x1e9e11f831c8f4b) (w 0x1ea60ff815b0a3d 0xe6c3d2834b077d 0x8cc13187948f4b 0x8cc126879484c7))))) (q (q (q (q (w 0x1df41f783ca8f57 0x1eb624c842b0cca 0x2f405f807b0125 0x2f60c286548127) (w 0x2fe27284f50275 0x46a09dc6410755 0x10cc258401f803e 0xf7c00f83dc89cb)) (q (w 0x13d619c8490803f 0x19061a9834d046d 0x8da32ac3f307b9 0x18a21adc36306b6) (w 0x114a1b1c30f053a 0x57425b4629885a 0x10bc11b415d8862 0xcd41ec81e28f5f))) (q (q (w 0x123a3d8c0a3092a 0x85c25b47b388ea 0x84c25a47b58862 0x2140dc47b788ea) (w 0x11823dcc1fd0402 0x1302230c5a30b02 0xfe424a47bb8932 0x1efe37586648f7b)) (q (w 0x1e9a3e0c39b0f29 0x1bac31447a785ea 0x1f0e21084b28c53 0x89a3e2c4350965) (w 0x93c1ee47c7841a 0xadc13287668f93 0x8e41e483d08ecf 0x1f3623984908f97)))) (q (q (q (w 0x12ca3e7c473046d 0xcfc3a247d18862 0x1f5604081fe8fa7 0x157a3ebc553088d) (w 0x1f6624c8237085e 0x1f6e11982470f29 0x3fa117c22f0a4d 0x1f7e10f87dd8436)) (q (w 0xf4a3f0c2330719 0x12d21f5c3eb020a 0x9cc15d47e38442 0x1f9e00b811a8fcb) (w 0x16423f4c0e90451 0x84411445918532 0x169c2a383728fd7 0x9f613e82b68fdb))) (q (q (w 0x93c33c85430579 0x1d261f887488a87 0x1e023f7c1390821 0x93c1cf83350106) (w 0xf74136863c8fe3 0x1fd629e85848fe7 0x157e11a84330abd 0x46a32ac2490ca9)) (q (w 0x8d421c47f78252 0x154e2a984488ff3 0xc7a3fdc2d30e7e 0xbd418e47fd85ea) (w 0xdbc35983228fff 0x19f43ec436f85ea 0x20060d281de8fb3 0x8c413287a30a95)))))) (q (q (q (q (q (w 0x20163ef82289007 0x12d2403c4750921 0xd7433e480988ea 0x12c2405c3c30782) (w 0x19bc2b5480d885e 0x203e26d81f08ad7 0x1cb2408c09b0a01 0x594259481385aa)) (q (w 0xb4c3eb873e902b 0x20660628370902f 0x206e00d80830011 0x194a3a8c2f50ea1) (w 0x1ca41288335060e 0x5c0bc87f6903b 0x12740a482008fef 0x208602c82be903f))) (q (q (w 0x60a411c1c50969 0x12da37ac1810dea 0xc1c17e48258936 0xbd429287a685fb) (w 0xdd4359831c8a4b 0x106c14d82828d67 0x8cc1b54283883e 0xb6c1e0436786ce)) (q (w 0x1e9e10c822886d7 0x1e7a413c0570301 0x43c0be479f843a 0x83410580fe9053) (w 0x80404281fc9057 0x20b61e683e4810b 0x1302071c0e30b9d 0x7240dc482f871e)))) (q (q (q (w 0xcbc40d83349063 0x3e40c886d49037 0x20ce27f816e8323 0x2241ac29705d1) (w 0x45c0f148378102 0xf94095811a9073 0x6ac0e9411b87ba 0x143e28781f09077)) (q (w 0x94439483070669 0x1a9e35381ee84a3 0x5bc2b3c567081d 0x20fe12783e4907b) (w 0x78208dc24f0235 0x78c08e80fb0376 0x42408184e89083 0x426150838c8207))) (q (q (w 0x90a421c1ab08c9 0x13fc0b6422f845e 0x9b41338334908b 0x212602a8170908f) (w 0x212e00b801907c9 0x7b4400c1011001 0x213627f84db02da 0x12c228dc2c10a35)) (q (w 0x10dc25b484f8936 0x214e409880a90a3 0x6ea0f2c10103c9 0x1142744855838a) (w 0x126435640458086 0x106c14d841e90af 0x216e1f283fe90b3 0x177c42ec0550b59))))) (q (q (q (q (w 0x218611f82ac90bf 0x153a431c2cb0891 0x1c5c275454f898e 0x165e24d85968e2f) (w 0x1a32432c42106ee 0x2140bf817d006e 0xc5423c468d8402 0x952433c4b70966)) (q (w 0x8e41f24255852a 0x21ae10b87b890d3 0x1bd237bc6f708f1 0x6420a0c1830282) (w 0xb4c3034191886a 0x211c20046078592 0x211e37584588803 0xaa2436c42b08a9))) (q (q (w 0x1274141486f84ee 0x182416485ba8507 0x21c624e814e8c13 0x8a229cc5390ff9) (w 0xa8421c48738416 0xa0e0a482828543 0xf8243ac149083d 0xa8425a43e1879a)) (q (w 0x2a243bc4b30543 0x8da054c3310eca 0x602170c2e105ca 0x1d9641b80150036) (w 0xe3243cc1e303be 0xc541c4829d0cfa 0x1244136877890f7 0xf40ff487d891e)))) (q (q (q (w 0x12fc0e481cb0e9a 0x21fe16383aa807b 0x22060c0803902a1 0x89a441c3e90889) (w 0x4a407f48858422 0x10ac3c5870a910f 0x12cc43d84b68e17 0x10d40cd879c8f17)) (q (w 0x169c33782aa90f7 0xeaa444c39704ee 0x222e2d3866906fa 0x10d443d821f0f15) (w 0x2236187849090f7 0xef224bc473092d 0x13640b8488f8dd6 0x224617a846689b3))) (q (q (w 0x3fa449c42b0965 0x12e23dec7bd100e 0x19f421988958436 0x129c11348978e5a) (w 0x226410d84b49133 0x22562458895089a 0x1d9c17a85610bbd 0x8a407a83550bc2)) (q (w 0x115c2f386cf0342 0x179425984bf0932 0x10cc14c821b0cbe 0xe241b1830f046e) (w 0x3fc44b889506ee 0xfe41fb83ed0916 0x11621c4c7bd07ce 0x11cc24743f9833e)))))))) (q (q (q (q (q (q (q (w 0x67c22a8433046e 0x1ef407f83f904d2 0xe261c487b30712 0xdca1fcc6cf0bc9) (w 0xc2c342476784ee 0x225609b840c8f7b 0x12da242c3410909 0x21ec22b489786ee)) (q (w 0x22661f9823690f7 0x1c6a44dc0570575 0x193c25e489d8cfa 0x3143f6464f8792) (w 0x1b7e36f85ee8fdb 0x100a44fc2f51031 0xd042e248a184d6 0xcfc30d48a3867a))) (q (q (w 0x170a452c8a30b9a 0x16fa453c60b0692 0x64c11648a98692 0x8cc11a82ea9157) (w 0x22944538612915b 0x22960e481de8c27 0x1daa457c0a50011 0x89a3b5c32f04ce)) (q (w 0x22ce0c788b1843e 0xbfa01cc03902f9 0x2040dd48b58616 0x12e245bc1e303be) (w 0x8d41c188b98872 0xef422784b89177 0x1e4e3c98374917b 0x13201cc0390301)))) (q (q (q (w 0x12dc018804d8546 0x179a06bc0d701ba 0x198c0b782ab0eee 0x16b42ef885f0592) (w 0x3761d1865f0bb2 0x217a151c19f0b15 0x77a173c2d905ce 0x119a0fbc8b703ee)) (q (w 0x162e17a87fd0fea 0x1dde097812b0301 0xa1611882850c55 0x1fd619c84950c25) (w 0x7fc1008147106d 0x6640ce80fe828f 0x230639383c2917f 0x113a461c3190d91))) (q (q (w 0xc9417e444f82ca 0x1ede24d87b685fb 0x1d52462c0e70f4d 0x228c45348c781da) (w 0x1e061cf87809147 0x1ed20a6c49d0299 0xe7c12847b58932 0x229e1ca87fc84a3)) (q (w 0x1462385c4990e15 0x9a41314519872e 0x1f6e1cf87da84c7 0x200a0aec49902b9) (w 0x131c43f426984d2 0x150e1cf85429007 0x1492328c4c30ca1 0xe543594525872e))))) (q (q (q (q (w 0x205e26388168d67 0x1dfa2b0c3990ac1 0xe543ff477f8986 0xd4e1a987da8fff) (w 0x1eb2401c3931005 0xe7c40e47ad8462 0xdbe1ca836e903b 0x10e2213c4c3084d)) (q (w 0xf241e9487f82be 0x232e10d82269193 0x57c0a848cd81fe 0x4720a8c17d0072) (w 0x7dc0afc1bb000a 0x43436a48cf838a 0x21540ee48d1822e 0x21f2469c005002a))) (q (q (w 0x20442a48d5822e 0x78a42ac1e303be 0x105c1e648d791aa 0xf7c14a8402882f) (w 0x178c07985ac852b 0x236616382cb0807 0x8d418482eb0779 0xdf42e742338466)) (q (w 0x236e235852285d7 0x22da46ec113116d 0x72c24748df8252 0x16d4165860491c3) (w 0x239602c800891c7 0x14d445348e780b6 0x126425a45358a9a 0xeec1dc83b5117a)))) (q (q (q (w 0xf9245ec21b0452 0x9dc208425584aa 0x23ae159805e91d3 0x32243dc43510f5) (w 0xb6407a48ed800a 0x15c03948ef85ba 0x115c158841880af 0x7ec43881fe80e7)) (q (w 0x7fa0fdc00700fe 0x82c07e86d90a3e 0x1b6621585968563 0x782438c19f044d) (w 0x126c43348f18146 0x10d437b87c490cf 0x23ce07982288f8b 0x3fa47ac01d0155))) (q (q (w 0x63c3e348f7835e 0x23ee0c9822691f3 0x214100803f0191 0x23f61f48482807f) (w 0x23da1b6c36d08cd 0x80e1018201042a 0x8560cc819d11ed 0x6c08888f703c1)) (q (w 0x23fe13b85e68223 0x2aa480c49b0965 0x1b3c23149038652 0x241e37b8900920b) (w 0x229a1b3c3b706cd 0xa8448049098682 0x1fe423c42a18936 0xa86150849b120e)))))) (q (q (q (q (q (w 0x78a446c4731119 0x2aa485c017002a 0x243e1a8890d86c2 0x241a488c1150305) (w 0x16b2489c2a102ca 0xbd42b0418d831a 0x245629e88a68ac3 0x77a48bc0a503c1)) (q (w 0x7d41134919822e 0x1b3c1f483d29237 0x1cae0cf872a923b 0x177a414c1931051) (w 0x524414491f847e 0x2486078822c9053 0x79c1a0809b0de5 0x248e036805e8de7))) (q (q (w 0x249624d821303fd 0x77a493c2090205 0xf242b049298362 0x89c0cd83888ac3) (w 0x4dc2b386609257 0x24b624d81fc8acf 0x15fe231857f02d9 0x24ae495821f0711)) (q (w 0x18122bdc1370af5 0x1c540e9460584ee 0x6ac1e48107112a 0x24b6108892c8e2b) (w 0x5f2497c2111201 0x4ea498c1010262 0x17ec2aa4933898a 0xf2432f8715112a)))) (q (q (q (w 0x17ee26286428aab 0x17f430b85550c29 0x24d606285ce8aab 0x20ea49bc4a708a9) (w 0x141e083816d0a0e 0x17f430b8615026e 0x2f62aa80bd0bee 0xf4a2aac937044d)) (q (w 0x1a0c2ae84bd08fe 0x2f40b6893789f2 0x197c30a83c9020e 0x185c09b861b0bee) (w 0xf340b5801f0bfa 0x108438a40bd8bb2 0xb642df845303ce 0x179c2ee85db0cf6))) (q (q (w 0x24ac2f286870bd6 0x176424c83cd003e 0x126c2aa819f032e 0x24e610d82288e2b) (w 0x24f607f893b81e2 0x24dc0b681370b82 0x7ca49bc10703ce 0x8a433980eb126a)) (q (w 0x6ac0b6821b09ee 0x24dc30086fb01fe 0x1722300c1070792 0x86c0f3822901e2) (w 0x8a22e4c0ff0c46 0x24f42e346fb8fba 0x1724300861f03ce 0x4dc28385e48b8f))))) (q (q (q (q (w 0x19c415545078bba 0x171c28345c982de 0x67c0cd81970bb2 0x126424d8555030a) (w 0x1c542ed85e71256 0x126c495801f017a 0x67c0c28499079a 0x103a05ec555032e)) (q (w 0x114c15d842104e6 0x198402882e710be 0x7cc28986830ad2 0x12fc2f38137126a) (w 0x17640d081850932 0x3ac2ee8555032e 0x1dbc0d288cf0452 0x126c2aa819f032e))) (q (q (w 0x171e33f81f28a0f 0x18060b884f70ce6 0x7cc09b87ff0c1d 0x13dc27c86730d16) (w 0x19c633f816c8c3f 0x92444e83390c3e 0x24d4300885f049e 0x17741ee823901d6)) (q (w 0x12641e683df0202 0x6140d081970bb2 0x66c37d849b0aaa 0x1f72300c555033e) (w 0x155430fc19f0336 0xb9c34384d88cff 0x145a26cc2c105b2 0x99419483690626)))) (q (q (q (w 0x114c252849f077a 0x19fc11480f109b2 0x8e430081a503c2 0x141c1ef83dd0202) (w 0x12641e684bf1256 0x65c2ec819b030a 0x2f42f18555033e 0x127e42284ea817b)) (q (w 0x40c3af807708cd 0x21340ef8159034a 0x41c1e485db112a 0xa8c1ef81bf0bca) (w 0x19840b680530202 0x168c2c08185026e 0x13ac27f85a10e26 0x16b41d1865f0bce))) (q (q (w 0xf342f584c50342 0x65c05e85d90bba 0x24ac24c849b0aaa 0x2f616e845880ef) (w 0x13d2081c2f51085 0x204198415988d2 0xb76188836882db 0xb1226cc1990455)) (q (w 0x1443f242c5868a 0x141e02c817e89eb 0x13aa28bc3610921 0xb6c1e14555901e) (w 0x1c242d94601873a 0x1c26073822c8cff 0x1c2638488c50d35 0xef238ac1c50d49))))))) (q (q (q (q (q (q (w 0xd6417047dd8d0a 0x1d72170c3bf0782 0x1264227475d8356 0x1f961e084b50972) (w 0x1c5a05ec1a10179 0x10ac22b4717826e 0xdae079836a901f 0xefa421c2d908b1)) (q (w 0x59420e489d8cfa 0x4dc0f648cf82b6 0x77c01c8764926f 0x21e23b2c1171072) (w 0xf2423348798072 0x24fe1bb8744927b 0x11d41ff826d0921 0xddc25a49418f66))) (q (q (w 0x15cc2144943840a 0xc5e18b84788ae7 0x10422cec3e90b39 0x25161e485a10e26) (w 0x8da4a3c10d116d 0xf9c3e5494987f6 0x252e07e88b68f97 0x19f2388c2770e21)) (q (w 0x3bc170494d85ca 0x4dc287866085c3 0x8b40ce87de8a1f 0x13406d494f8452) (w 0x254608a8878809b 0x80a4a9c095114d 0x16c0c14203818e 0x16c416385b880b7)))) (q (q (q (w 0x56c39b45b18c0e 0x1a822dcc4bf0f8e 0x9b41b24607897e 0xc3e248848f061e) (w 0x12da350c09b0b7d 0x1d4c2e74737927e 0x25561fe8236927f 0x7a347c1070d1d)) (q (w 0x72448349578252 0xcf43a949019202 0x212483c5eb0b9e 0x25660dc8007029e) (w 0x12fc0fe8607029d 0x2576163864292b7 0x155a4afc3390bd2 0x6e2422c101108a))) (q (q (w 0x12fc3dc49618e9a 0xb1c2a9880292c7 0x21c12b83328aa7 0x21e0648005013e) (w 0x20d204fc3770755 0x10ac20e880f0f3a 0xc4764257897e 0x3fc47b8924906b)) (q (w 0x25960e480fe91db 0x88c25f838b10a1 0x259e09588b68447 0x20040b94969892a) (w 0x13ac27f81370e2e 0x181630286169003 0x1792480c4bf1201 0x6ac448496b820e))))) (q (q (q (q (w 0x25b638885e69123 0x21a24b7c15b01fd 0x4bc4b748698202 0x25ce08388c892e3) (w 0x24ac4bac4c70bd1 0x87c3e246bd8d7a 0x1fb24bcc0ff12ef 0x1d6c2e785dd06fa)) (q (w 0x25ee2f385df04ee 0x3b40c2885f0cc1 0x1c5c1028229044e 0x13fc2ee85d90356) (w 0x25f62f385db09d6 0xaac4bfc2c90b59 0x12f429785e704ee 0x25f43f580ed10be))) (q (q (w 0x25f62f185df0bb2 0x2606310892b0c45 0x1af62f186bd12f9 0x187e114861f0459) (w 0x1b0e3ef86c301fd 0x8b4097812907bd 0x3f410d887692fb 0x6360c685e89307)) (q (w 0x8b449c88df1009 0x176440085dc900b 0x217c49585e70d7e 0x8142ec880501da) (w 0x198a400c6bd044e 0x61435f84bd0d06 0x217c49585e71002 0x176435e880501da)))) (q (q (q (w 0x3ec07e81a29003 0x27e04f84b6930b 0x2006400897512f5 0x16b23d0c0ed0f41) (w 0x28c1d040e381c6 0xa8c0d7895a92f7 0x1af410888850336 0x200c2f4495b9002)) (q (w 0x19a42cb83770bbe 0x5c447b84fd02ca 0x7840f181010252 0x37c076885f12f6) (w 0x8444428229030a 0x256c40086bd0bb2 0x222c2e746bd8bc6 0x38c4adc5b11003))) (q (q (w 0x187c4a789750eb6 0x1a3c30e497b8bc6 0x107421084470bf2 0x9cc11c813107c6) (w 0x15e415582ad02de 0x13ac25e866f09fe 0x15524c3c4bf0b4e 0x81435f85dd126a)) (q (w 0x24ac12b82270262 0x177c4bf83aa84af 0x5bc27e86690d7e 0xe3414c841d0262) (w 0x12cc07f837708ee 0x8940cf819b096e 0x24ac2158257030a 0x176442f80df097e)))))) (q (q (q (q (q (w 0x25ec07680e70d7a 0x39c06f880084af 0x25ec07682570b62 0x95e2f1825712ea) (w 0x20062f186c112b5 0x1e26439878901fd 0x7fa4adc0ed0eaa 0xf41f683f7010e)) (q (w 0x199c1aa820b0392 0x12fc1d080ff0d2a 0x22140cf819b041e 0xe9c2628608810f) (w 0xce441985570752 0x8c40fd80270176 0x7fc41a838d0192 0x7340e480df0262))) (q (q (w 0x178c3a6803d08ee 0x12cc11480ff06ee 0x12fc108842b096e 0x67c0cd885f030a) (w 0x21c107895b110a 0x9e35e85d904ae 0x68c0a2803f119d 0x20ac114822701da)) (q (w 0x95c35e84bf041e 0x84412b403d804e 0x16c44c385de810f 0x199c2f186c110be) (w 0x4a411381850742 0x231c0438227025e 0x1af42ec8027007a 0x21e0b080fe804f)))) (q (q (q (w 0x37c073886d1001 0x4a4095822d0cce 0x1af41d080a303c6 0x9e013803d118e) (w 0x3b401ec6490275 0x2ee2f4822901be 0x38c2e7837d0079 0xf6463875b0bd2)) (q (w 0x241a064c2d30c85 0x1d6c3d080e31256 0xe7c2f0892b0d7e 0xddc05d4027804e) (w 0x25d425f87df096e 0x9c11381a302ca 0xf43ef822901da 0x178c0138975004e))) (q (q (w 0xf60cd8226804f 0x11d405dc30f0969 0x32606485ac828b 0x25423485a903c1) (w 0xddc377831f096a 0x169c3a285a10a7a 0x17842df833f05ea 0xe8c0b58027097e)) (q (w 0x8a2107c221073e 0x884107825781be 0x16fc17587d2841f 0xe7c0b580270bc2) (w 0x173a1c6c3a3041e 0xe34070c5bf01c2 0xe8c0b58027041e 0xe362158748841f))))) (q (q (q (q (w 0x8a411381a101e9 0x8444b38458874f 0x4221f6c19f0436 0x124425a84b3069a) (w 0x6640ce80ff08ea 0x12fc114822701ea 0x111c21087368213 0xd241d685510af2)) (q (w 0xe8c01385bf097e 0x17ac0848144869b 0x6640ce80ff069a 0x17a407a818511b2) (w 0x12fc1d38229044e 0x17ea084c3a3004e 0x17ac2ef85e9058e 0xfb416085fa828b))) (q (q (w 0x177c08487df028a 0x9c2df85eb0692 0x25a20a2c3a302d6 0x1f7c0a2892b12be) (w 0x177c08482110436 0x5ac01380e102d6 0x3a426c41098746 0x10d40cd86fe828b)) (q (w 0x88e1108223028a 0x5942dc80d3096d 0x89c11484bf01fe 0x16c404f434d8442) (w 0x12fc1d1822302ca 0x14a406e409f8442 0x27c2ab854d09fe 0x12fc07f834d02ca)))) (q (q (q (w 0x89c0c2822901d2 0xfa43fd409f8442 0xf8c2f585e50692 0x78c193832d092a) (w 0x27c094812f0742 0x9c2df82a30bd2 0x16b411381850746 0x27e110822901d2)) (q (w 0xa3c02484df01ed 0xaac01781550246 0x5c40b7806900ce 0x153427f84e30a52) (w 0x17ac1a483ad0aae 0x27c0df89851256 0x61442f85ad0592 0x32c114822701d2))) (q (q (w 0x9c2df81090442 0x95c2ef83a302d6 0xbe10781090442 0x1262f0833f0b7d) (w 0x8b204fc8ef08ad 0x16fa06ec19d01d2 0x4262d680e581ca 0x25da091c2210fd1)) (q (w 0x8740a2415581fa 0x3d410c8226828b 0x83e07e87850346 0x18f210ec137093d) (w 0x88e12787f30f56 0xac2147c0fb11b9 0x7dc26042b1835e 0x67c11380fb0226))))))))) (q (q (q (q (q (q (q (q (w 0xd361ec8794865b 0x93c3c0830b0f29 0xfb61278334874f 0x1ba201ec21f0079) (w 0x113403b447789ba 0x89c0e484b50972 0x205443b44df8436 0x14a610f87d089c7)) (q (w 0x89a2a8c3e908ed 0x155e0ef876f0252 0x180a2d4c24f0ca5 0x22e2301c61112ba) (w 0x14a2304c0fd0436 0x126410f84310dee 0x1dbc00281ba8863 0x11d445b812b023a))) (q (q (w 0x23da294c4950922 0x22140f081e30252 0x8a406e879e8c93 0x37c07080e50b5a) (w 0x115c14d854a81bb 0x20fa070c24f0cf2 0x217c33140e58e9e 0x22da329c16b031a)) (q (w 0x16b4107865d108a 0x2b41d1816b031a 0x48c49f420f8bd2 0x4dc49580dd041e) (w 0xa3c2ee87bb0bce 0x22da32ec02f015a 0x178423a8473069a 0xce419f84950922)))) (q (q (q (w 0xbaa1a6c02f0cba 0xb4c2d682eb8246 0x14a419c86430e8a 0x24ac06e85e9069a) (w 0x12e21a6c0ad02d6 0x89c240844d08d2 0x1dc07f83e70436 0x83a32ec4c1007a)) (q (w 0x1d141bb865d05d6 0x16342ee81370692 0x179c1a685eb09ba 0x374147802f0f76) (w 0x137c3b7420f815a 0x115a175c03d01fe 0x225421082eb033e 0x5ac3dd85e70d9e))) (q (q (w 0x2132175c5e50bba 0x173c09981890412 0x7ac279812301ee 0x11dc235846d0b5a) (w 0xfa4328873f059e 0xddc14882eb0bd2 0xbc2fd87450582 0x13742a684eb0692)) (q (w 0x17942ee85a10e26 0x3741a685eb041e 0xbc26040ad815a 0x1cf2056c0ad0936) (w 0x68a099c01d0652 0x2134275418982ca 0x2743a0420f826e 0x26140e58226813b))))) (q (q (q (q (w 0x2e4186807c8523 0x1f605188f10662 0x22da05cc3e90e05 0x1ec20afc76f02be) (w 0x1d2c2df42eb86aa 0xd36056830d8442 0x1ada056c0ad0b7d 0x169c2a3837d126a)) (q (w 0x177405682eb0bc2 0xbae017834d0b9e 0xbd42ef86790bc1 0xdc4228876704e6) (w 0x89c1be89350fda 0x130407f80770436 0xd342e785dd007a 0x1eec2f385a70a8e))) (q (q (w 0x1f42f04355805e 0x3b42fd8339067a 0x17a42ef8653058e 0x5cc16084f480fb) (w 0x4041be888b0fda 0x13fc1aa807d052a 0x17ac14783cd09d6 0x1eec2f3813705d6)) (q (w 0x173c2ee80ad005e 0xce43a9407d869a 0x81c49342eb8a52 0xf9c0f882f907a6) (w 0xdf449a837104f6 0x4dc2e784c100ee 0x179c36781370822 0x136c2d385470f76)))) (q (q (q (w 0x15742d0871309d6 0x1f42f285dd0b46 0x253a17cc02f069a 0x2e42f5435581da) (w 0x17a426e82eb0aea 0x38c03e82f90bca 0x2b42e783550b5a 0xbc278816b069a)) (q (w 0x125405a8648805f 0x175203ec2110452 0x1c92056c5ab05a6 0xe3c01340b98532) (w 0xa661cc8860804f 0xdaa175c39710dd 0x24ac0aa42f9873a 0xd3607e843082ab))) (q (q (w 0x7ea00bc01711a5 0xe4c16241fb8102 0xd562618882858b 0x1f121b5c39f0b51) (w 0xc1c119439381fa 0xc1e1cf83a68467 0x14e21ccc0fd1179 0x126c48943918722)) (q (w 0x88e1cf8222874f 0x1d9a162c4c50589 0x131c2a94397872e 0xe561ca858a8863) (w 0x1d14321837d0159 0x137e21a8456815b 0x13d610d8985044d 0x1922294c15b029d)))))) (q (q (q (q (q (w 0xe4e108849b0726 0x100620080fb12cd 0xe4c20080770981 0x185c21280f68727) (w 0x7ac23587bb09e6 0x120416682d103d2 0x18ec222844908ee 0x100625e85790b46)) (q (w 0x61416083e708b5 0x8fc330829907a2 0xbc2f1444580aa 0x14e61a085be8903) (w 0x247c2f245538bc2 0x16a648a85a68b17 0x63404f84450bbd 0x236a04fc5ad030a))) (q (q (w 0xbd43ff8461047a 0x27c0b780530002 0x251444a8421051a 0x16fc1a085ad0d9e) (w 0x169c29e866f0bc2 0x15a432684eb09fe 0x14e2f38137097a 0x9840c581eb024d)) (q (w 0x148c07b83e70202 0xf741f284cd0002 0x9d41bf8209040e 0x155411c85e504f6) (w 0x4dc02983751032 0x177417a89350ffe 0x25c04c84c10936 0x13ac29e85470b52)))) (q (q (q (w 0x173c1e685e70b4e 0xd0407985ad01d6 0xbc2f180f10b7e 0x14e3dd85e10bd6) (w 0x14bc41984070555 0x12f42758575088e 0x179c2ef84dd11b2 0x1ab40c2885f0bd2)) (q (w 0x1204079849b110a 0x26602987bb1256 0x6342f3821d0bb9 0x1eec04c88b70202) (w 0x3cc029892b09ea 0x83a029c16b0902 0x2662f385dd031a 0xf0a04fc66b0f11))) (q (q (w 0x1c343f2412785ee 0x221c45b420f877e 0x8b4108821f043b 0x14c11ec9390452) (w 0x228c319847680a7 0xd542bb858e84c3 0x9ee0da800884eb 0x178a14ac1170529)) (q (w 0x65c116437f81c6 0xb4427944078bb2 0xf4c008822e888b 0x8be11982fe8023) (w 0x8ce2f4891d0bc9 0x43407f44cd8202 0x120624085d889e7 0x155645b812902bd))))) (q (q (q (q (w 0x3de07b82cd0889 0x251a166c9850aa9 0x51407f444581f6 0xb9c35a885e828b) (w 0xb64072457780a2 0x212c02f40e5849e 0xa841d387c680bf 0x16a6108849b0562)) (q (w 0xb342d5c0f30bc5 0x179a166c5d9005e 0x24e42aa45d58cc6 0x89c166c4f1059a) (w 0x185c31988c88aab 0x26232ec6190c2a 0x4042ae865d01e6 0x155410288550b46))) (q (q (w 0x8b427885d9005e 0x1dba04cc7bb059a 0x1f0c1aa42cd8b36 0x5f22aac185044a) (w 0x1986086859b9102 0x109407b46638326 0x7ac224846b01ef 0x16d4319865106aa)) (q (w 0x186c30b85c504c2 0x12f42bc80c90c2a 0x89c0c285e90c26 0x3fc0df80f50442) (w 0x26406f88b30cc6 0x654113426189e2 0x198c07f82610436 0x98627880991166)))) (q (q (q (w 0x3da168c2d10ce9 0xd54224846b0242 0x15e431986510aa2 0x186430d8615097a) (w 0x2b430b865d0b6a 0x6fc10d8227030a 0x198c2d1855d01fe 0x3de27880991166)) (q (w 0x184419e867f0c19 0x6142f185eb067a 0x3dc07f821b044e 0x37c13080ed01ce) (w 0x22cc33184bd0af2 0x1ff207bc4f10132 0x13340f141218a7a 0xb42090c121012a))) (q (q (w 0x183c2d9846b084a 0x7042f481eb0242 0x227c2e041218526 0xddc09085c30b7a) (w 0xd5422484210972 0x3cc2a38185044a 0x3ac2f485e507d2 0x163c2a8846901e2)) (q (w 0x89c2d1855d0c76 0x17a445986630fbe 0x169c2f284bd0af2 0x3dc07885eb0aa6) (w 0xa6207bc4f10132 0x182a090c5df11b2 0x1442f281210c06 0x43436b866f104e))))))) (q (q (q (q (q (q (w 0x184c06f80ff0b4e 0x86c2f480f5032a 0xd3407a8195044e 0x1552090c09901ee) (w 0x185430d865108d2 0x15e430980df0192 0x88411385e9097a 0x3dc24c81210246)) (q (w 0x39c05685e28243 0x2b606f812101da 0x16cc16984271265 0xd0c1a2833d0c1a) (w 0x178c25e85790bd6 0xcf430c426181be 0x2b413086250c22 0x3dc202812101da))) (q (q (w 0x6944a981dc815b 0x5f409885dd03da 0x89c10287df021a 0x17942c784690aaa) (w 0x136c31d85790bd6 0x13ac2d184bd0a7a 0x17a42f084990b4e 0x3de07b809909e2)) (q (w 0x3c407b85530bd5 0x22ac07f40ad815a 0x24e404c869301ef 0x24e407b40ad815a) (w 0x22cc07f40f78d26 0x3a41be85d68243 0x186c3a2873f0b76 0x9862d3866901be)))) (q (q (q (w 0x1002168c1010cb9 0x3242e285b50c66 0x4844658195030a 0x37c278844504c2) (w 0x32416842618132 0x65413080a303c6 0x13c422281211196 0x2b406f85a30aba)) (q (w 0x3dc3dd85e90132 0x40436640c98132 0x28c19a81e30472 0x15741a483390b7e) (w 0x222c2e842618b46 0x18d407680e70c8e 0x2b406f80c904c2 0x7941eb42618bc6))) (q (q (w 0xcd4177823908ce 0x9842f541e58662 0x200c2a0839684c3 0x193a168c0c506fa) (w 0xcd40f182390202 0x187431086370146 0x98407b43438672 0x2b43dd80c90686)) (q (w 0x1b3c1e840c98132 0xedc3ca426187d2 0x108413084b90472 0x232c45d818506aa) (w 0x11a445980ff0436 0x12f4328855d0af2 0x17943dd84450b46 0x13c404c80ad0192))))) (q (q (q (q (w 0x13c42ee42618bd6 0xafc02081828687 0x29411c800911ce 0x7940808771014e) (w 0x168437782330d9e 0x1dc20f2c5a30aba 0x177c49a82770f26 0x15740f285e70d9e)) (q (w 0xd0c2d385a30a8e 0x98419c80c901d6 0x17ac04c80ad0f76 0x17a404c80f70bca) (w 0x2b649c86c28133 0x1dc29887cb0bcd 0x3cc3dd84c105b2 0x7a404681c28193))) (q (q (w 0x15cc23681a7040e 0x4dc44a8411051a 0x16b436781870316 0x17542e785e70b7e) (w 0x176421d80c910be 0x1eec07980f101d6 0x17742f285eb0e26 0x168c05384ff0aba)) (q (w 0x14c1c984eb0b42 0x120427880990bb2 0x248a046c0990c3e 0x5c215880f00e6) (w 0x1b5c33181f70072 0x101c35283cb021a 0x65c0c888cb01fe 0x13c404c808d02d6)))) (q (q (q (w 0x8441d3822a802f 0x1eec2d4408d9272 0x176427d86528133 0xf3411180c98bce) (w 0x120407980170f76 0x26604c85d900a6 0xe1c110820f0455 0x32410f84d88387)) (q (w 0xf34147822301fe 0x2342ec80531272 0x23600b87bb0132 0xf04115844f096d) (w 0xa5204cc3870442 0x23427883cd088a 0x1c42046c0170f76 0x61c0d387130ae6))) (q (q (w 0x1d7c2d082c30316 0x31444484eb1066 0x4dc2e785df0b5a 0x3942f385dd0876) (w 0x120407580f30aee 0x176402987bb079a 0x2b400b808d09e2 0x14e00b808d065a)) (q (w 0x137c00c806d11d5 0xf9401c81810d8a 0x65c08b88cb01fe 0x23419683cd00a6) (w 0x51a00bc0170f76 0x7f200cc0ab00fe 0x23dc029c1df02ea 0x2b61638298811b)))))) (q (q (q (q (q (w 0x126c100821711d9 0x51e1be83908193 0x326064814311d9 0x24f20c3c499083d) (w 0x1c420418b85ea 0x7a6290823683cb 0x6ec0e481c50971 0x83e0e48822840f)) (q (w 0x8ce2f383970bbd 0x1ca204cc0eb0131 0x1a1c128800505fe 0x3fa002c6c9014e) (w 0x143a128c69b0d22 0x179c2ee818d126a 0x19f41de42618bb2 0xcb632f838f0587))) (q (q (w 0xcb21a1c34f0fb5 0xd5632f87cd0d0a 0xbf417f808903c1 0xcda17ec65f0696) (w 0x141c7827f115e 0x177213fc6870d92 0x8940bf85d9026e 0xad420884b90262)) (q (w 0xad634382730536 0x6c402e84450241 0x79217fc1e10012 0xad415d82ff00b2) (w 0x11a42ad871305f2 0x8e419486450ee2 0x1c9c34283c104fe 0xce43438005071e)))) (q (q (q (w 0xf2417e865f0696 0x179424d84990bce 0x24d437041e58d92 0xf4c2b185dd09b6) (w 0x22dc2ab8101040a 0x17642f285e70792 0x102c2b2844284ff 0x5fc13f42b58976)) (q (w 0x182407581bb044a 0x20bc24c849b0cbe 0x10415a84210972 0xb041f482730076) (w 0x179c1e483bf05aa 0xcbc18585e50932 0x197c34383bd0d0a 0xcd400280a50012))) (q (q (w 0x20bc1c785e903ca 0x22542ee41bb8d92 0x108422185750b3e 0x12ec13082050972) (w 0x3ac2ec85e70bd2 0x6ec41082bf00a2 0xcbc052830b0012 0xb041f486c9066a)) (q (w 0x1a1c1de868505b6 0x17a40f283bf000a 0xf2424d838f0cbe 0x179441784990bce) (w 0xcac10381e08377 0x2332103c6c905f6 0xe40bf810d027e 0x294004818d0bb2))))) (q (q (q (q (w 0x11240c282070662 0x156431684210aea 0x6ec11c82b30ee2 0x126c24c85e70792) (w 0x17941f486c90976 0xef434282db0582 0x17a40f280050d0e 0x19f41c7865f105e)) (q (w 0x197c36486870686 0x17ac1a88354814b 0x1b243438343014a 0xd3c0f440a58cbe) (w 0x4fe16c83510696 0xb6409f87db0659 0x1a1c36480a50cbe 0x6ee3f88008814b))) (q (q (w 0x45c070806b01c9 0xf3431e87a5107e 0xd3c393859104fa 0xaf401d81bb06a2) (w 0x197c1c78679049e 0x1a1c36480a5000a 0x197c16c8686800b 0x124411140e1800a)) (q (w 0x3943dd83cc81cb 0x2941c78727060e 0x1434382d501c2 0x115a002c6c90cbe) (w 0xdac2a1829b0fee 0x176a052c679107e 0x3c42df40e1800a 0x396070865f03ce)))) (q (q (q (w 0x2961e680a50445 0x133a0ddc13f0cbd 0x64c29380ff037e 0x112412d8243031e) (w 0x1094098817d030a 0xadc139840b0822 0x41c08582390bb2 0xf4c3b883eb0202)) (q (w 0x164c316859f0af2 0x17a438283e90b1a 0x2942f283c90376 0xf0419c834b01ca) (w 0x1425d838f077a 0x1a1c15386c91186 0x17ac2f3865f01c2 0x16364865f0da2))) (q (q (w 0x41c2ba86e70bb1 0x1dc426b862d0202 0x38425d82390566 0xb642f483e90582) (w 0x752052c6870cbe 0xcbc04a82ef0dca 0x17740d580a5066a 0x394070838f0936)) (q (w 0x1b2416a87270cee 0xcba052c6870cbe 0x163431687710472 0x59c234830b0906) (w 0x1a1425d838f014a 0xb54393867701ca 0x17941f485e70792 0x17ac1e686c90446)))))))) (q (q (q (q (q (q (q (w 0x197c00282d90bd2 0xb5439383550d0e 0x1a1c364800505ae 0xe3c3dd40058cbe) (w 0x4dc2084005800a 0x38635085e0814b 0x1432f83430cf9 0x92002c6870d92)) (q (w 0x9622c8271025a 0x178a072c00509b9 0xa7428e41098212 0x59e38e822c8217) (w 0xf0a0ddc2e50785 0x1e72077c2e501de 0x8c43f041e58856 0x177c16385e8840f))) (q (q (w 0x188c26186208487 0x17ac26185e884b7 0x9fe0cd845a84c3 0x7ba0ddc0f30375) (w 0xd3c33e429d926a 0x9fe21a827e8567 0xf92054c16d0151 0x1f1a08cc2530232)) (q (w 0x5b6108887709c6 0xc72129c0050e8d 0x141d642b5800a 0xb5e00283a8858f) (w 0xdc2172c00506e5 0x141d542fb800a 0xbfe002832085fb 0xc7a183c0050645)))) (q (q (q (w 0x141ba430b800a 0xaae00282aa863b 0xaa2156c0050559 0x1415742a9800a) (w 0xc7e0028744855f 0x1d82190c0050e7d 0x143b14323800a 0xcc6002863e865b)) (q (w 0x168a1a1c00509d5 0x142d04355800a 0xdce00285a686e3 0x9121bac0050979) (w 0x142424245800a 0xe4e002875e871f 0x190a1cbc005102d 0x1440c43a7800a))) (q (q (w 0xeae002864e8753 0x4ea1d6c00508c1 0x14328413b800a 0xf4e00285c88787) (w 0x24ca200c0050bf5 0x1438b4427800a 0x1206002888a88c3 0x1a3a241c005093d)) (q (w 0x143ae4485800a 0xbe002802e893f 0x11da25dc0050aa1 0x1400b4477800a) (w 0x12f6002895c802f 0x2442002c0050b39 0x14f417f44cd802a 0x38607085da899f))))) (q (q (q (q (w 0x177a185c6890615 0xbfc29d852f055e 0x135e3968494855f 0xc1a26cc3b30921) (w 0x126c43544dd85ea 0x9dc09b83d289d7 0x13ee452849087a7 0x3d228ec1b1122d)) (q (w 0x1c055452191e2 0xe7c1f645278006 0x14ee24a801687db 0x10842a0c0e50e69) (w 0x71c05b80908a87 0xcc06d80d90626 0x31c003820103fe 0xa613780288067))) (q (q (w 0x2392048c1370725 0x1334055405b80b6 0x31e17a8252816f 0x1a2c0ec8869060d) (w 0xfc40f440d989aa 0x8c411a82df0c52 0x7a64a487be838f 0x17aa137c2f50639)) (q (w 0x31435942df8712 0x6ac2bf439385ea 0x6ac18544cd820e 0x12363b5848c8617) (w 0x19f22a8c66d1139 0x154e1de84a90e32 0x155633e83b90f59 0xa5e20c82970ef9)))) (q (q (q (w 0x106622480e50ae9 0x2422224c10d10f1 0x177a2acc3730a7a 0x1a6c0c0455b873a) (w 0x15de3bd84948acb 0x1cb22bcc21710a1 0x12fc24883af101a 0xe1c07586808aff)) (q (w 0x594113458f897e 0x12fc11483b1096e 0x134c1b84593842e 0x23ec046822689a7) (w 0x23610588f9097e 0x1ce2105c0eb0f4d 0xdd22cec3a101e2 0xfc422c452f8a5e))) (q (q (w 0x17a416885e68b3f 0x173c2ef85dd0bc6 0x8340c7868c85a3 0x9c1b245a1827a) (w 0x169e2b483748b47 0x6e22d4c0f1004d 0xb4c17e40898112 0x19f41af80ee8b7b)) (q (w 0x11cc34240ef85c2 0xb92170c3bd096a 0x117c18e45c186fa 0x8143b445c391d2) (w 0x16f443284468b93 0x11d443b42d385a6 0x16f42d945d181fa 0x16e02d81828b67)))))) (q (q (q (q (q (w 0x19f41c183ef108d 0xcc60f383308307 0xe9a1f7c74901fd 0x1fdc15e45fb8582) (w 0x7fc28f81fc8c07 0xbd413b831c8a3f 0x1462304c5df0bce 0x14d416345198a5e)) (q (w 0x3142e04535867e 0x19f41db82708b83 0x133c1b942718772 0x1642306c23f099f) (w 0x180415d82bd04ca 0x169e2d384108c03 0x5c430dc4ff0685 0x13fc0c6816e8c3b))) (q (q (w 0xbfc2be86f88c43 0x107a2bec3410136 0x1f520a5c2810296 0x4a432b428180fe) (w 0x258a0bfc14902fe 0x1f6220fc4b50e9a 0xbf21acc35906be 0x145c055435f8fae)) (q (w 0xbc2f1451786a2 0x1a8a312c5d90c47 0x85401bc05d006e 0x3fc3e388f902b6) (w 0xda314c015035e 0x5444282150c72 0x23ec0fa817c802b 0x76c31480150326)))) (q (q (q (w 0xc9c48685a2802b 0x76c0d78564806f 0x178a0bec27b1216 0x9ee2f481f5898e) (w 0x159649585d90c46 0x62407a80d31049 0x24ac2dc88850f0a 0x5f42b24217842e)) (q (w 0x2214097857682fb 0x164c2bbc0ff0422 0x218c2d645b9835e 0x85411646298bd2) (w 0x5f2316c0df0212 0xe54305417d8b72 0x1a6c48d817a8b73 0x182e4ba802e82f7))) (q (q (w 0x19da0bec17d09e1 0x126c2bc463390a6 0x10642f44579870a 0x19041ad80aa8c6b) (w 0xaf41dd86dc86b7 0x18e61cd84f08c6f 0x6bc00a817b0bb1 0xe2c019463d83b6)) (q (w 0x8d401b84c08067 0x126c001835b0462 0xe2e0978884806f 0x12540d7843701fe) (w 0x10e40b287c6886f 0x18f40b58037086e 0x10de0da817d1256 0x1ed4217895501fd))))) (q (q (q (q (w 0x11cc24a8825086e 0x5ac0d780370922 0x10de0da817d0c7a 0x178a31fc38b0929) (w 0x6142ef85e90862 0xc431f80ff02d2 0x12541f382570402 0xdc24884a906ee)) (q (w 0x24ac31e816b086e 0x5f424d81b5035e 0x7e41c580c88063 0x6d401b84950062) (w 0xc631e816b02fa 0xff407f85930981 0x10dc33e835d092a 0x8440d780310936))) (q (q (w 0xde1ab87cc8063 0x18ca064c5170921 0x16a42784169873a 0x25bc10180f503f3) (w 0x84411488850936 0xd6c01980f48403 0x3e4097849500fa 0x221424d80030402)) (q (w 0x19f2019c2110452 0x18bc17080ab06a6 0x854019839d121e 0x5ec24d8211110a) (w 0x76c0d781b5002a 0x56018817d0006 0x85c433403183c6 0x6bc3e38165042a)))) (q (q (q (w 0x23e4013820d01f2 0x17cc13a85f08067 0x1fd41f186230bea 0x11a441b80a7003a) (w 0xe4203ec6c1004e 0x17bc2cc85ed0dbe 0x1f438f83770c46 0xa843608421029a)) (q (w 0x25400a80f51202 0x614094812f042a 0x18b411482270c92 0x3fc47d8871004e) (w 0xcc0d784bf0422 0x1f643880fe8067 0x22046c08d09e5 0x234108860703f6))) (q (q (w 0x77c34f81e10f06 0x1842019c033097e 0xcf42a6839f0b66 0x109c18f80e50b62) (w 0x232c06f86a5032a 0x12dc1bb84c51272 0x12fc25986f7097e 0x5360c98448811b)) (q (w 0x87c10d817b81fe 0x111407f408d811a 0xc7a0bec21f0436 0x131405080a70c26) (w 0xddc49c81e301be 0x28625f81df041e 0x1640d7c5b106bd 0x131405080090e5e))))))) (q (q (q (q (q (q (w 0x6540c280df0842 0x260c49c89291196 0x2340be86a50392 0x77c10783770066) (w 0x5f435285e9097e 0x12a402640a18066 0x3d403f807b039e 0x240d8809d03c2)) (q (w 0x9642d88540809b 0x1314118829f0536 0x45c08a8195030a 0x1a9446580a102f2) (w 0x5f421088fb01fe 0x148203fc08d0066 0x52c1d0803501b6 0x7341e581870dfa))) (q (q (w 0x3d201ac4bf096a 0x12a40e780d50166 0x6ba01ac1e1006a 0x83c1e583770296) (w 0x12fc03f8439006a 0x45c0c280df098a 0x4543528175009a 0x24e446581950142)) (q (w 0x5f421088fb01fe 0x1a942f4808d0066 0x17ac459803302fa 0x90a026c5d9006b) (w 0xe8203fc2c108ae 0x115c19380b511de 0x21f42488407032e 0xf3414a408d82d6)))) (q (q (q (w 0x27608b84fb0e5e 0x1c540e488d70069 0x178a050c5e303c2 0x2d405d40b3806a) (w 0x12fc4038475064e 0x2ee05082250166 0x2341d0844b00ad 0x149c11a804f10fa)) (q (w 0x2d4014836501ea 0x238443e849107ee 0x28407d88b30166 0x72c35c821912a2) (w 0x132014c0bb044e 0x72c01483270922 0x178c0b580bb044e 0x1641d040298142))) (q (q (w 0x28c05a8009013a 0x24a405080fb0cb6 0xa408b8765032e 0xf9420a84b28013) (w 0x2dc485801d0dea 0xcc25f80ab0a4e 0x24640e489290d8e 0x45c3b280a10012)) (q (w 0x13ec01a40098052 0xa408b8009064e 0x2ca004c5e30142 0x1ae40e586c710fa) (w 0x24203822d0452 0x22cc0bd400982d6 0xa62b280098012 0xd62f186bf005d))))) (q (q (q (q (w 0x13600485d90052 0xd62ec892b0069 0x212c0a0404f8012 0xe08b82550006) (w 0x18da02bc23906dd 0x130202cc0b51206 0xfa046c6ad0012 0x24b4351820f01a6)) (q (w 0x1e2a01fc2110936 0x27631582bb089e 0x2e42cb829b10fd 0x1a6c0e481ff013a) (w 0x16840a488770302 0x23da04ec49b0422 0x78c0f088f9021a 0x4340e481208143))) (q (q (w 0x5c0f181e111ae 0x2ce33080fe8147 0x89c42a84a311a9 0x16205cc08d002e) (w 0x23d200ec637003a 0x9b41ff83e5107e 0x8a427d87b3016a 0x77c42a88b70102)) (q (w 0x23424c83cd002e 0x235423a869a80b3 0x2e40c9801700b2 0x18da02cc0a30bbe) (w 0x5c248848f07b2 0x8e426785e08103 0xce4188863706d6 0xb0431a408d812a)))) (q (q (q (w 0x14ec1f383d9057a 0x6641148081011a 0xb3409480ff02c2 0x3fa046c1db030a) (w 0x28e04681131162 0x28c05cc4a310f9 0x130400b808d044e 0xa440408784811b)) (q (w 0xb0420c408181f6 0x6141f383d9057a 0x5c114822d11c2 0xbe2051c02f0b56) (w 0x186407982db0c02 0x3ec08e80810146 0x6c2ec802f011a 0x23609b84828103))) (q (q (w 0x28e0ed80b90aad 0x149c33c87bd0f01 0x178c317890f0192 0x6c02e80070076) (w 0xee2ec802f0146 0x1ae113806b0451 0x28e030802f0805 0xadc2c883c10bc5)) (q (w 0xf64051822d00de 0x72c470849104da 0x176401780fb023a 0x130401d806b0036) (w 0x8b2037c0170102 0x1bc0518755010e 0x1304040803b00d6 0x8a201dc5d9002e)))))) (q (q (q (q (q (w 0xbc030840310aa 0x89c4c288b680d7 0x21542ec803b00d6 0x24dc2f3403b8076) (w 0x63433884f70ce6 0x1be075875880d7 0x89c0c2861b0ce1 0x4042ec806b040a)) (q (w 0xec0f181e1034a 0x1ae079894e8077 0x20611681290f09 0x215c035803b0bb9) (w 0x236080808c8077 0x8b43aa81c5010d 0xec2f140878452 0x1642ef85d9005e))) (q (q (w 0x16604088548077 0x73c189807b011d 0x1ee23a821b100e 0x4342ec860b0805) (w 0x22fc113821f01fe 0x48c4a780ed00f6 0x1ee03081df03c2 0x89a047c06b0d81)) (q (w 0x100a051c21f0332 0x1ec04385e9098e 0x1ee01d8061011e 0x89c43e84a30981) (w 0x21e0f181290226 0x17942f386cf0149 0x19c2047c4f70e26 0xa94139808f031a)))) (q (q (q (w 0x149c2ee804b0e5a 0x2d407c83510776 0x12ac05a87bb01ea 0x21f424a8221095a) (w 0x4ac2ec8081044e 0x40408681290226 0x3ec45b808700f6 0x70a025c03b04c2)) (q (w 0xea040c0eb0f4e 0x5dc05b408784c2 0x24a41ff801d107e 0x235c46a826d016a) (w 0x11d43d988cb100e 0x1eec1e684f51272 0x16441b182b6803b 0x178a047c48b0972))) (q (q (w 0x124425084730fba 0x22dc26083d9011e 0x1eec1e6865509ea 0x178422f82b4811f) (w 0x4dc208893503e6 0x19cc389868b0bce 0xa9427b84f904e6 0x1bc40985dd0ce2)) (q (w 0x8e411b85e30672 0x1f241ee84a108e6 0x58c047848f092a 0x87c11381850312) (w 0xf34080865501fe 0x1eec26088b702be 0x1ec2ef84f50bb2 0x17a426380870096))))) (q (q (q (q (w 0xf3442d403b8076 0x235c46a826d0266 0x3fc23a87b3100e 0x7445b408f9166) (w 0x250407f401d822e 0x22cc047801d014b 0x12c03d803b0f76 0xca4298401d810e)) (q (w 0x1afc00b403b8156 0x19f2025c01d1256 0xb6433b83c104d2 0x1474053803a80f7) (w 0x1c340e4836903c2 0x1dc22684b90622 0xee49582250982 0x89c22b84a70981))) (q (q (w 0x19ec33e871b0076 0xee03d80f305b2 0xbea043c4ff0ba9 0xbd404389350a92) (w 0x144043c5dd0bc2 0x29e2b385e6811f 0xb942a484db0b8d 0xaec13985dd126a)) (q (w 0x2ac0ee81a5011e 0xa12047c2d90bb2 0x614047800700ba 0x92c12384590eae) (w 0xddc2a582670492 0xec11882690e36 0x20433d807b01e6 0x24ac3dd804b05b2)))) (q (w 0x233201dc5df003a 0x1ca025c1971166 0x2cc1e581f70856 0x3ec07c810d0dae) (w 0x65c3b286a50096 0x7600e803b0bbe 0x13c49c83b10e15 0x77))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,571996610354788220889556443309),(2,4722911480553876881456),(4,123160269086895),(8,59485062437019035034756677438475403335),(10,1121499123834839191),(11,136354341511296),(12,619034704110857561172987797638),(14,122058274431054),(15,8560329705972183711912),(18,4888635183947949998675866315522182),(19,123160269013145),(20,136904231870647),(23,100613904670767),(24,1121499123834839206),(25,123160269119671),(26,132506185031854),(27,16711950549),(28,96768768655499),(29,1085496717779329205),(30,1974445),(31,914333540841504929),(34,15717511525130361974661126),(36,117657945514073),(38,15034212535),(39,132506185359543),(41,75564800543959785789595823),(43,896266909220683798),(44,72542522883907760375988368),(45,932341341542989970),(47,8523413688828961087626),(53,1843345),(55,1843357),(57,619042866131243591819385503887),(59,16846299368),(60,126033542186047456325828627),(61,1085491220154278048),(62,132503769088172),(63,1062962773569052753),(66,1126003273486385299),(67,579420622779879858836833959950),(68,116010692018355),(70,6161789040199125565487),(72,4722848400468722704410),(73,65289816489413132611166344),(76,1126028564804386973),(78,594278321877765459735592878222),(79,16174768288),(80,102816619552918),(81,1417361),(82,1121528264047034536),(83,70726145277474539223506958),(84,67103352950441142543343768),(86,100949475365906288218857486),(89,70729023460508926341406892),(94,132506722099345),(95,32038452888361113923944458),(99,70374918905882),(107,619036517499519420876337610896),(108,1042415336882693115867868577814),(110,10201341985),(112,117659959230487),(113,85771571437601),(114,3383424),(119,123709957546129),(123,1433760),(129,1666395639640449079),(132,123155504037921),(133,132505983885488),(136,842273747176317063),(140,1040455773166362759),(141,69823804979453883109982342),(145,1286289),(147,8302034746649475285145),(153,119310837670039),(157,576514084792041504),(159,8892366595151921602767),(162,98967322075281),(163,38689205292383031355744278),(166,12282355881),(168,8744810635517526139046),(170,16779190445),(172,16711065689),(174,129207381868717),(175,8486340044054479618216),(179,136903694557344),(180,136904298848416),(182,1126034063369257147),(191,1058448728514699406),(193,1085494518890602672),(196,8855504605810728960144),(197,1666390692912095282),(198,131951059410991),(200,1117025214175502509),(221,1013431976446206097),(225,9150598492533967552669),(227,9150670557277851328681),(242,132506923376816),(244,8892389113149722820777),(250,15033442417),(252,102816015458457),(259,123160135016604),(261,15100977309),(263,137453718905011),(270,837770148085899436),(273,9150666051479267893455),(279,72543851211626049359200400),(281,1558374127755821082),(286,1499296),(289,131955220553809),(290,827042477460455760500823244872),(296,810744151469572235),(297,70374918864922),(299,1540129),(301,1117024664687747178),(304,16644964481),(305,122060220801225),(311,190221350682650),(312,8560302681626714054792),(317,16107962497),(318,8670969628123868012742),(319,132506722107565),(320,1126003273486229651),(321,8670987641421523443850),(325,1630361895557636173),(327,127006076756137),(328,1103513862249234576),(331,9224435015574619824334),(332,12322888959833724805134),(334,1414216048928317490),(336,74962256307208068865097900),(337,16174710961),(340,1504246261309063238),(341,1504246261309063182),(342,1504246261309030414),(343,62262926728964229587714062),(344,9224425981984200106158),(345,123709890961623),(353,1013431976446263496),(354,12987052816778052313120),(355,12987084341976047943712),(360,72544183262023825264705568),(361,7464798300453476566152988447735825),(363,12987084341976316444704),(366,9150688561780017922200),(367,16174645368),(371,1085491219280551951),(373,1504261104783188038),(376,3210107309380807507974),(379,123709622419609),(380,123709823770769),(382,12987084341976316379168),(383,1540279456911376406),(387,1540278906820018198),(389,26599578134318276101464086),(390,1286168),(391,9187577550176570228888),(395,136355884990613),(398,190221015138330),(399,576514084792107040),(400,12987016787981636993041),(401,576491542320398358),(406,4722911466257004249113),(408,4722911482202137485337),(417,3539072),(422,16644923565),(426,3440768),(428,1117021915305418905),(435,9150580475388960710808),(438,1666385743230418971),(440,3408000),(441,3506304),(442,3473536),(447,123155772473377),(452,16712081580),(454,132506923622569),(455,38690090862199362336251929),(456,38689205310397983312052246),(457,3247018810827090649117),(458,441401147832811542),(459,34156139337730741036646417),(460,1099002018163761329),(467,576514084523606048),(468,1558296054108479517),(469,576519583088295974),(470,70376529608786),(481,544999334170386520),(489,32341717509559933328547854),(496,1053969871657287846),(501,13208413748962376736809),(502,1040450275608486038),(503,1085497268071989420),(508,15705358435),(512,544988887132012576),(513,10805313552),(523,16846184619),(527,75566091964666482544525482),(546,102266863739049),(560,4722848401019082522671),(571,576527279736946744),(576,576514083986341917),(577,576487143736950822),(578,4722830383871055749134),(582,616567892525618061064776859854),(587,136904768684245),(591,576493741612130330),(605,4722911480553876947000),(606,4722875442959758254112),(612,213856219643910),(613,12617883819),(614,287233222569890881542723854378),(616,224853617901608),(617,70376529477682),(618,3449143),(619,136904768757964),(620,1121530462735163553),(621,3547451),(622,188022327394326),(623,132505111232685),(624,3514641),(625,9224471047120954556593),(626,1126034063436251341),(627,3514649),(628,1918659564040838266886),(629,842273197957423274),(630,3187015),(631,218258695880776),(632,1818811),(634,131953543463056),(639,3547439),(640,27808503850348464511860758),(641,3088695),(643,932341891634380939),(646,3547447),(647,32340979549718945017839630),(650,13872496542762679066649),(652,4722848424660461813839),(653,132502963167313),(655,75566497648920365718945964),(657,224306009833544),(658,3800425643785434251290),(660,1053939631262097546),(663,2744448),(666,38689205287875583437643798),(668,83571004612695),(670,3514711),(672,576522881958805552),(673,1067423488014942256),(675,3514715),(677,8634076139976448901318),(679,13577312604388730871887),(680,1085491220154351776),(681,74055598822494788835279056),(682,8892389113150326816929),(684,576527278595579926),(685,15101321294),(686,3449191),(687,1126036262459506893),(688,3948071662766114136143),(691,32644945066125572801159182),(692,3481963),(693,2974031),(697,4132561606655254822952),(699,9187491981231612395692),(700,123708816973997),(701,32644945066126123295170586),(702,36573216092095771264344089),(703,1121530463406268639),(704,3449203),(709,126457662332999),(711,123710024818845),(713,123710024933549),(715,15839494331),(717,8633913992795529773222),(718,1004420378473635993),(719,1085494517749383337),(721,67708074123674889355853998),(722,11812470845),(723,576519582752784426),(725,10805715040),(732,67707741546288327418069014),(734,106390195001530327400448017),(736,1558298802350678045),(737,896373164473971041280337461274),(740,15100747837),(744,9224493565119091409077),(765,941322697374892064),(769,67103057766500569101770919),(770,1053965471932219467),(772,1558374127755780122),(774,4722830402015615115286),(777,1117015867252736089),(782,576487143736918030),(783,1974432),(784,15975961310911032279054),(786,123157584658560),(787,8264925050529462878257),(788,111230030490289986723242032),(791,16711950489),(792,2941231),(796,15101255867),(797,3449209),(804,102816619528342),(805,131951059804241),(806,3481959),(812,11142297321521979711530),(818,132506923630800),(820,3514721),(821,16174620832),(823,3514703),(825,3416379),(826,3099395317540793450536),(827,123709555335328),(829,15101190297),(830,15101305032),(832,137453718839456),(833,3481903),(834,123709286916303),(843,136905573671081),(844,98967926202540),(846,213310893555784),(849,12550750362),(850,16174776495),(851,18136064262251954405949466),(852,18136064257745605194104854),(853,1414163272303042586),(854,16779059407),(855,132506252452049),(856,3416411),(861,128108138078310),(863,16644833409),(864,136355549806721),(866,16174653600),(869,1040432130981970062),(871,15704318051),(873,1117019166458519654),(874,9150670557827942449320),(876,132506923532475),(877,132505715417264),(881,8634076139426088599690),(885,132506252378321),(886,13208332681418425950255),(887,3416435),(888,11142315338119445266446),(889,38690090808156164995727385),(892,1396148323836420118),(893,11544101024),(896,1126029114626662539),(899,137453718380605),(900,11745337497),(901,132506923532469),(903,137451570896989),(905,3416427),(909,1085491220020134095),(911,137455329837243),(912,1013428127551529110),(913,9150670557827942711496),(915,123709622509772),(917,1085497267669557417),(918,136904298930380),(920,1085491219147604166),(921,1062978719843958971),(924,1417376),(925,137454792941781),(929,1013431976714674321),(932,132506990731433),(934,1126034609567867050),(936,38689205310397983312052250),(938,11342708881),(939,1035925232752582790),(940,1310877),(948,15101034649),(950,9224457533572756652236),(952,13208413754460270772294),(953,1126029114626883659),(954,136904701575337),(955,128104850071694),(956,1080992019110232231),(959,124525262923408076350095440),(960,1040450275608510671),(962,1080959579356135568),(963,1310781),(965,1126029663242092732),(966,1126003273485410331),(967,3039579),(968,9224435015574619922637),(970,999917878962192582),(971,15772401851),(972,132503768924305),(973,132506990485703),(977,132506923507913),(978,1085491220020125856),(980,619040748739955635969806680235),(983,130307900211400),(985,16712007861),(987,136903963140277),(988,9224218816401273946282),(989,1925342),(992,1013428677844304070),(996,1044962122311327951),(998,16711876821),(999,136905641001160),(1004,1117021915305377992),(1006,8302034753247350784207),(1007,1548456),(1009,137455329837213),(1011,819750800968704143),(1013,1532064),(1015,13355924648406880313355),(1017,9150666051479267909830),(1020,1080994218402029740),(1025,12987016787981905813536),(1026,12483748000),(1027,16711876789),(1028,1126036810805772469),(1029,1121520017173250208),(1031,132506923434160),(1032,27808503850348464511860761),(1037,8191327264457341853834),(1038,968387729405624455),(1039,1058449279075868826),(1042,129757137567931),(1044,1058472918575866025),(1046,128658364219558),(1048,134702389682322),(1049,1950085030084952078),(1050,10470252679),(1052,127005875363990),(1053,1396148323836420134),(1054,32644945066119525420056590),(1055,1040455773166624934),(1057,1085495068646301872),(1059,1085495068646342832),(1060,11142189231282564939793),(1063,134156258083003),(1068,1126029114627170474),(1070,79170139185167),(1071,113259361722383),(1078,132506923630768),(1080,16174776489),(1081,12550840480),(1082,9224430507025579335855),(1083,9224471047120954556588),(1085,137455128150189),(1086,1121530463741853863),(1087,1080994218401956011),(1090,1532080),(1094,16711917781),(1095,8892344075504718643412),(1096,1666385744035799095),(1097,1126034063436374204),(1098,13355929156955920621615),(1099,137454792704093),(1100,1121524415823773900),(1101,8191291231262544879761),(1104,1117024664621293736),(1107,188022394642454),(1108,83571004678233),(1110,1080981022584717456),(1112,1441965),(1113,1433773),(1114,16443400338),(1115,102266863780006),(1120,8302034750498034778272),(1122,12147990681),(1123,11342651537),(1124,1612347497450889254),(1125,1482928),(1128,74962293209700666021634215),(1130,9187577558970112794791),(1131,9187577558970112794774),(1132,88518270001231),(1135,837770148085899433),(1137,8265069165717538734161),(1139,113811198722191),(1145,15101034641),(1147,842273747646120104),(1148,12550791341),(1149,12617900201),(1150,113643749955257346237980728),(1151,15704121419),(1154,1666460512773005362),(1156,1540297598852866070),(1159,9187491977930661314694),(1164,127005875388591),(1168,15100936345),(1169,7711666852854114631814),(1170,102816485359770),(1173,2040049),(1174,12550815914),(1175,16376496315),(1176,96768767647783),(1178,10469466139),(1180,1482912),(1181,15100977305),(1184,1121528264047108264),(1185,137455328796733),(1188,1085495617529675945),(1189,102266863722662),(1190,123709890896017),(1191,1310865),(1194,1121524414548639913),(1195,70126220951324129169359015),(1196,5071181813677716587880704436977836),(1200,75566903472783638989717650),(1202,134702188298408),(1205,126447528566823),(1206,13356496611057450049583),(1207,98967926169768),(1208,128105185681579),(1209,13208350699117684908079),(1212,1126036262459179176),(1214,127008760996000),(1216,128650914431082),(1218,1080963428250927248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404182,get4 s2404182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7600e855b0099 0x126c01987970561 0xce01984f08097 0x11d407f405d803a) (w 0x540ef810d11aa 0x1de200ac8f90142 0x156c278408187b2 0x77a00ec01d00ba)) (q (w 0x3f427540318062 0x23e4a4884680bb 0x28611b86db111d 0x2ae43f805d0871) (w 0x1c7a05ac33d05ad 0x126444940b78936 0x2ee24e88748173 0x125a064c4c70b79))) (q (q (w 0xe7403d40d586ae 0x36e24c876c80f7 0x15f2089c39b1181 0xd841ac411583ce) (w 0x162618004823b 0x70a090c49b02d9 0x130c25d414181d6 0x58e26384bc8297)) (q (w 0x1bca0b6c49b083d 0x2da0bdc10707d2 0x13c260417d88d2 0x5c0048624809f) (w 0x61c02786c0830f 0x5c01a86c0809f 0x248a01ac04f097e 0xc0c080390232)))) (q (q (q (w 0x2cc26f8191022e 0xf3401a81971196 0x13c436084990c3e 0xa9c02784bf002e) (w 0x16ac49c4003803a 0xf2c06d403589ea 0x2ce1fd845a809f 0x16542b981eb090d)) (q (w 0x143c41985670412 0x6fc2348055026e 0x65c15184b90bb2 0x10cc22b8185044a) (w 0xe8c2018237050e 0x17ac21d80f10b7e 0x12642f3827707ce 0x126c2ee80c5003a))) (q (q (w 0xeec19c80eb0b9e 0x466001807704da 0x45c2ec80550de1 0x8e427f83e50202) (w 0x14941c985490bca 0x4641a585e10c12 0xe8c20182a70672 0x12642f38277079a)) (q (w 0x126c2ee80c5003a 0x46600180eb0b9e 0x1ac438985c303e5 0xaac299852b09b6) (w 0x61e13b8055026e 0x1b5401c805f0301 0x61c2ec844511a2 0xef4160844b08a2))))) (q (q (q (q (w 0x179c2ee80c50232 0x126424d8077079a 0x100c079801d054e 0xc07585cf0746) (w 0xa8c40740398982 0xee00183b50076 0x17642ee80c50af5 0x21c40a68885040a)) (q (w 0x21ec22b80ff0842 0x7413b84bf1196 0x1542b385dc80bf 0x12dc2ec82b10842) (w 0x61411281970546 0xec2f3827700be 0x7401c84bf076a 0x3ac2e783a30806))) (q (q (w 0x29c2ee40398006 0xe41d884c08077 0x1e54043405f8006 0x129424c849b0f36) (w 0x65c2ec805500be 0x100c075801d030a 0x19f41db83770746 0xc01c83b10706)) (q (w 0x129404786d480bf 0x21e0c183850706 0x19f422d83fb12f1 0x17c04383b91196) (w 0x1f2043c0030072 0x232c04384af086a 0x150201cc03900be 0x3fc0a685d9031a)))) (q (q (q (w 0x232c2f484211162 0x1f614785e480bf 0x87c23480ff0786 0x17c2cb84b70962) (w 0x17a446c80f31196 0xd041d884bf003a 0x98400b839b0bc2 0x3c42df85eb0072)) (q (w 0x150c25b405f8006 0x236402f8185044a 0xec425f801d0bd2 0xc01c8261002e) (w 0x1bea02fc6c50073 0x17e01c805f0cd6 0x8a2043c0390fd5 0x21c02f803900b2))) (q (q (w 0x3fa02cc0390eaa 0x1ac41d4408f869a 0x1a041b882f506ee 0x96c2ff85d30c1e) (w 0xe449c808f01fe 0xe6c25f808700be 0x21e0b580590006 0xe0c115847909c5)) (q (w 0xe407f8681043e 0x101400184bf00be 0xe402c80871272 0x4c43b9405982d6) (w 0x16407b85d8810f 0xc5c06b40598072 0x8841c3858f096a 0x1641058039097e)))))) (q (q (q (q (q (w 0x1d540a2408f8006 0xc02c820b011e 0x17c13040038072 0xc2001c003002e) (w 0x6140b8815f0202 0x87c45982270bb2 0x13fc07c80fd0006 0xe601888b6802f)) (q (w 0xa6421f83d50202 0xf3c00b85330ac6 0xc07e801d047e 0x16646c801c802f) (w 0x44409480190345 0x2214108849b0c92 0xa00cc0030062 0x237a02fc3cf014a))) (q (q (w 0x11040b8408f81f6 0x40408683d50bb2 0x6402f80fb116e 0x14cc29684ff0aba) (w 0x18bc07980590532 0x7411f83190006 0x87202cc4c70bc6 0x1fac02fc22d1272)) (q (w 0x5e00b8059014b 0x3fa02cc10d0bb1 0xa3a03ec01900fa 0x1f2053c61509e2) (w 0x134053407d8632 0x131c001807d0c5e 0x2214147407d81fe 0x1f4079819d0c2a)))) (q (q (q (w 0x12e203ec4c701fe 0xc3c1b287bb0ff2 0xc07980ed009a 0x16e42bf87ba814f) (w 0x6941f283c7079a 0x235448c80950266 0xce405384f511ae 0x201c10d894107e6)) (q (w 0x1f407d84750f66 0x131c001801d054e 0x5e00b80a50632 0x1a8c03ec8350ead) (w 0x9cc20e8608814b 0x1ac433788d90556 0x3040b884f709fa 0xc424d86a30202))) (q (q (w 0x29e001801d054e 0x238c3dd86050555 0x131c00e82a7009a 0x69c2378464809b) (w 0x11c00080450a46 0x6b403c40018086 0x404b80c30116 0x84023804305e2)) (q (w 0x1a403382410476 0x16fc46c8403055a 0x19bc026862f0bba 0x13dc27e86ef09c2) (w 0x29c45b810102e2 0x17640c4818502b6 0x28c10f88b3044e 0x3e407e84c7003a))))) (q (q (q (q (w 0xc00b873901be 0x12541f9807c8003 0x56c39682370d46 0x22cc4428579006e) (w 0x5e00180310032 0x24b200cc2670101 0x206c07f81db0286 0xa440958019066a)) (q (w 0xd4400a8491092a 0x18407a80170736 0x5a00ac0030062 0x3fa00bc0f30c72) (w 0x28c0ce81950096 0x5400b85b5110a 0x18bc0194015898e 0x1e5200ac0150006))) (q (q (w 0x125440388b70032 0xc01b839b06a2 0x32c00080150bc2 0x232c45b400183ea) (w 0x6000823c802b 0x22cc051885d0bb1 0x217c02c4017803a 0x7415380f3002a)) (q (w 0x105c1f24019811e 0x1b2c1db820f0266 0x250446a89191072 0x3fc2ec8475100e) (w 0xa9c079801910be 0x178c0288003003a 0x662638805002e 0x14c403890f0095)))) (q (q (q (w 0x23dc08880ff0502 0x126c00b81290c92 0x6401888850422 0x62f480030002) (w 0x8f400080eb0b9d 0x62f484c70bc6 0x5e00180311295 0x20b200cc0390005)) (q (w 0x3ec40389410266 0xc0f1801d054e 0x12541d984c08043 0x3fc43e84a30256) (w 0x544658227043e 0x560018885045a 0x250407f88b302bd 0x29201bc003011e))) (q (q (w 0x11d407f896f1166 0xdc018887d0252 0x56001806f002a 0x62425b83b109e1) (w 0x126c094811701e6 0xc01887eb0422 0x217c30e4031802a 0x61400082a701e6)) (q (w 0x1e1201cc01d0bb2 0x23c0808039129e 0x1ac0d140398062 0xc40478039002e) (w 0x8426c87ba802f 0x45c02f80ff08ea 0xc404780171166 0x3fa00bc0150006))))))) (q (q (q (q (q (q (w 0x232c442821f051e 0x5600a8017044e 0x16ac2da86271091 0x40430c83750d06) (w 0x42ec8019005e 0x744658015045a 0x221410f80ff088a 0x3fa00bc2271196)) (q (w 0x45c00487bb0042 0xdc04780151166 0xbc01a4009802e 0x7600080090bb2) (w 0x1eec00c808d0c2d 0xbc2fe801d0052 0x400180090bb2 0xcc00b8185002a))) (q (q (w 0x6001892b002a 0x3fa001c70102fd 0xc1414009841e 0x115c4b884528007) (w 0x5642c842d052e 0x5e2f288fd0bd5 0xaaa00ac01501b5 0x23141bf40198ad6)) (q (w 0x8c049401d8212 0xb40a980be8043 0x1832011c1ef03da 0xa62f080e10682) (w 0xb61b985470c11 0x1402014c0290b7d 0x3c404f402f926a 0x17ac2ed81e70b7e)))) (q (q (q (w 0xce17a838e8063 0x3ec17b80210cf9 0x861c28383070e 0xd6135845107fd) (w 0x177c2ee83d30bcd 0xb540c785d910be 0xb0424c8825030a 0x12fc1de83bf00e2)) (q (w 0xde0b08165096e 0x3e413587cf1141 0x3e40c7801e8073 0xdc01c8499079a) (w 0x12dc25f83bd0972 0x179200fc16102ca 0x7c2f485eb000a 0xe406a82c1030a))) (q (q (w 0x12fc1de84b9006e 0x160b08165096e 0x3f400284d708f1 0x12fc1de80370072) (w 0x5840b284b9096e 0x2262002c19b0002 0x7e00283850706 0xe142ad854b0bbd)) (q (w 0x15842f24037800a 0x99c01a83e7006e 0x3e41bb801f0cfa 0x178200fc5e7000a) (w 0x19f4133801f0f82 0x106a00fc0050706 0x126433e83f30796 0x140b2815b003e))))) (q (q (q (q (w 0x3c43404005892a 0x167407f401f897e 0xe6c1ce893b0042 0xbc2ee40218762) (w 0x17ac11481e70422 0x16fc1bb80ff02ce 0x178449c80010bb6 0xe6c39c800101c2)) (q (w 0x841d783b1070e 0x10ac38583ee8043 0x3842e481ee805f 0x15242a280d909b6) (w 0xbc01ac609079a 0x8425f839d02aa 0x6ac1cd85e105ea 0xbe00085db0bba))) (q (q (w 0x178417a839d0069 0x176c2ee81ab0736 0x25f407f40358002 0x84078893b003e) (w 0x7cc043831c806f 0x38406c85110a8a 0xbd400084bf006e 0xde0d5839b0bc2)) (q (w 0x11d4396877501fd 0x12dc25a815d085e 0xc74130820504e6 0x136c2a3837103de) (w 0x22442c385850dde 0xbc01a8037078e 0x178417a8021097e 0x176c2ee81ab0736)))) (q (q (q (w 0x11a42bf402f8002 0x17ac29b86ef0206 0x16fc0708115060e 0x17741cd85e105ea) (w 0x22b404940358bb6 0x3fc4638921025a 0x3c449d801f078a 0x40108035023a)) (q (w 0x177449a802f0b16 0x7e1ce839b0bc2 0x179c304878f0315 0x7c49d8014806f) (w 0x17941e58037006a 0xe740d5802f0b16 0x176c1cd85e1097e 0x7e2ee89350002))) (q (q (w 0x40a017c19f0b3d 0x1bbc33986ab0e0e 0xde00085da806b 0x1f6200fc06f003d) (w 0x20c1804039915a 0x1163d7802c8087 0x7c01087b70aed 0xc41483ca808f)) (q (w 0x8440b64003897e 0x12e00f80210002 0x217c31082610685 0x84411485d901e6) (w 0x3fc001804b0262 0xe023801f073a 0x221411480f30345 0x84c0fe8149003e)))))) (q (q (q (q (q (w 0x8400180fb041e 0x112001c01f097e 0x83c49280c104c2 0x2ac1508231046a) (w 0x42cb82110bc2 0x12fc010839d0006 0xe1cd8047003e 0x12fc01088710011)) (q (w 0x114352851e808b 0x84425f8003003e 0x8400186d9003e 0xe00f8593003e) (w 0x1e34269401f89e2 0x17aa010c2f5018e 0x441e840458a72 0xa24149840a8023))) (q (q (w 0x12e19e83a6808f 0x1264215879101b5 0x14e2c48470809b 0x16617a83f908cd) (w 0x3ba02fc4c51301 0xbd418540618006 0x20fc228860280cf 0x2072034c24f0f92)) (q (w 0x20fc08d87e70036 0x1be06285d680d7 0x1c61df87430e59 0x2ec3dc803f10e5) (w 0x1d3201fc0010292 0x166a03cc149093a 0xc7a03ec0f90256 0x12fc404408186ee)))) (q (q (q (w 0xafc02086e2810f 0x2c403282c68083 0x4bc09483e280cb 0x23616a827c8117) (w 0xfa047c0f1024d 0x119a01fc4990422 0x132427781a905e6 0x10a42b9856f0ae2)) (q (w 0x340ab8125087a 0x5cc241825f0056 0x19341a184ff1192 0xa341b886ef06ea) (w 0x154a015c3c90b4e 0x14bc175409385b2 0x27e1c383be812f 0x10ac3d1873b06d1))) (q (q (w 0x407040a38932 0x20ec49881ec814b 0x29e0d5850d09b6 0x2ae1bc837b0d39) (w 0x131c2e6892b0b95 0x153416940bb898a 0x81c17640bf8aea 0x5e41ed82b90d5a)) (q (w 0x16e1e5814900b6 0x16c3cb80030741 0x34c042803f0826 0x21dc217881f0292) (w 0x84424d892f016e 0x64c07f8873032a 0x10042f1403f832e 0x984016405b8bd6))))) (q (q (q (q (w 0x11d403c81970bc2 0xfc0e481ff0182 0x126c108819301fe 0x17a405f85e2805b) (w 0xc36080e50b5a 0x5dc0ba802d013a 0x37c01f874d08ea 0x64c0ca80ff10e6)) (q (w 0x89c24d8185032e 0x4f402e402d8422 0x17da016c001005a 0x17201fc5f9098e) (w 0x17610880010996 0x126c2608003061d 0x1dd413285a280f3 0xc5407f88850116))) (q (q (w 0x1304001807908ea 0x174016849b0796 0x126c13d802080f3 0x9c2010c3770422) (w 0x1ccc139802100ae 0x1e41bb892b0bc2 0x4bc254846901c2 0x17407f8885025a)) (q (w 0x11d410880010452 0x53c00381b88043 0x11d43dc80210a3e 0xb4108849b0002) (w 0x1a5c442402180ba 0x15e02e802101fe 0x8a40c480f3061d 0xb402b80fb110a)))) (q (q (q (w 0x24ac1088021125e 0x17a419f83968043 0x178a02bc5ad0b7e 0x108402b8079803e) (w 0x84411480df0b2e 0x6740c285e11256 0x843db80ff110a 0x5ec2f2402180ba)) (q (w 0x176c2f485eb04c2 0xb42f085d90b7e 0x16b202bc0010042 0x131437983e7017a) (w 0x15c2ec810700f2 0x89a045c02d0bc2 0x2de108809d8342 0x2dc2dd808b0b6d))) (q (q (w 0x22e2ef80570042 0x139c334806502e1 0x75c284850b0d06 0x41c35f82df03ce) (w 0x2c403182c680cb 0x75c28584e70cd2 0x19435f82df03ce 0x17404585e5020e)) (q (w 0x1fac02b85d901be 0xb400f80210c26 0xb7a031c079014a 0x14340eb806583ce) (w 0x41c11f82ff0a7e 0x176402e80630bca 0x7c010861300ae 0x15e052802d0bc2)))))))) (q (q (q (q (q (q (q (w 0x16fa031c37702f9 0xb1a02bc03700ae 0x2040044079898a 0x178c0a385ce8103) (w 0x184c07080e90d82 0x178401080df01e6 0x22e108809d0002 0x178c01980630721)) (q (w 0x17842df86bf05be 0x184c06f803700ba 0x17ec01740338042 0x20428f40638176) (w 0x3043a840818936 0x2e41bb81c903fe 0x18c07f80810db2 0xcc04d85c50176))) (q (q (w 0x84424d85e10c26 0x15c010805d005a 0x1552019c0df006e 0x28c36c80b90126) (w 0xcc00180210422 0xc40ea406380ae 0x4c01240318a1a 0xf841dc867d04e2)) (q (w 0xc429f84dd0472 0x7241b3892f089a 0x178407d88850012 0x407080370116) (w 0x694010803300ae 0xb402e80630a3e 0x147c4ac849b0422 0x84424d800100c6)))) (q (q (q (w 0x1562004c05d005a 0x3842df85eb04c2 0x2400080210bc2 0x8a2004c2110452) (w 0x24016821103f2 0x4e263805e8013 0xc2a882b30f49 0x24b404289608043)) (q (w 0x4090849b0422 0x179c09b85dd0262 0x4dc00f85dc804b 0x9449586bf0bce) (w 0x4e0098616803f 0x9632c863112e5 0x9601283e7091d 0x217a016c92b0d7d))) (q (q (w 0xcd2018c051057a 0x75404a80e10e4e 0x17ac2df84d503ce 0xc40b784f90bb6) (w 0x24ac0d081850002 0xce1cc80f10006 0x1794393824d0585 0x74c0ea810701c2)) (q (w 0x42ed80f10006 0x93c00481bc80af 0x5bc32c885f0bca 0x79c02b85090d06) (w 0x42ed85eb0b7e 0x176078892b034a 0x141449a867303e5 0x1740d980570bba))))) (q (q (q (q (w 0x6140d083990066 0x3c42df81e701d6 0x6942ed892b0bd6 0x12e2019c2a30002) (w 0x8a202bc3850866 0xb400f80570066 0xce0cf819b12ca 0x40db88f31309)) (q (w 0x2a202bc03302d6 0x9843b483510112 0x126c00484e30392 0xc019800100ae) (w 0x20c4003852880af 0x126c27185d10f72 0x1aec24740078002 0x1c0db8475004a))) (q (q (w 0x15c360803f0026 0x61400f816b0002 0x6da003c2270066 0x1c0e280010422) (w 0x1e6c25284c0800f 0xc1c2867d0a96 0xea019c6af0bbe 0x994398803104e6)) (q (w 0x147c25a872705ba 0x61411284210866 0x1c6c421845304fe 0x1ec33d82d905f2) (w 0xc495800702d6 0xc601985df00ee 0x4fc1f883cd00d5 0x16fa01dc71b0002)))) (q (q (q (w 0x17742ed85eb022a 0x24ac000854b0472 0x17840048369046a 0xb6438d826d0076) (w 0xcc01885df0cf6 0xb4495816b0006 0x9dc00c840e8063 0xce28f85dc8033)) (q (w 0x5bc27b871312d9 0xc4153801f10be 0x89c0d081850842 0x9dc02a883c8077) (w 0x147c01d85ff0b5e 0x6140d0844d00ee 0x5ac2108435044e 0xee0188007003e))) (q (q (w 0x1c0b581550065 0xcc24d85dc8067 0xfe07987988067 0x1e2c03b8451044d) (w 0x15e016803b05c6 0x13dc35889350465 0x61402ec85f02de 0x12dc04c8377044e)) (q (w 0xc01882a7003e 0x17202fc02d007e 0xddc01882a7003e 0x61401f802d070e) (w 0x15c019802d08ae 0x79c243405d8076 0x13e431d80370bd6 0xce42df885f02de)))))) (q (q (q (q (q (w 0xf041de846901e2 0xf9c0c2805d0972 0x15c02f807708ae 0x7c01d803f0066) (w 0xc01882a71256 0x2ca019c7df005a 0xe0c257867d0dd6 0xee019819f005a)) (q (w 0x38447f858b055d 0xef419c834b0bc2 0xa9c000802f011e 0xb0400c85e6807f) (w 0x100c1e04019807e 0xfe1d1805505ce 0x7c01f80190141 0x67c01680030062))) (q (q (w 0x12c421084e50066 0x24d40f840198076 0x15627b86730bba 0x1540b9896b0bb5) (w 0x12ac3a4803f807e 0xc400f80010032 0x814019802d0006 0x6601d82210422)) (q (w 0x6403b83f1007d 0xc018801f0002 0x8441028033005a 0xcc438803b0442) (w 0x24b2016c27b0033 0x92018c49b0f52 0x961e484cd08d2 0x12e2019c95707bd)))) (q (q (q (w 0x142458229076e 0xcc1fa81890346 0x942f240058002 0xc40c2801f0bba) (w 0xf340168005000e 0xb4479816b0032 0x17940c68024800b 0x89a003c019003e)) (q (w 0x1c2002c5e7000a 0xc079880b129a 0x400285da803f 0x1304251848e800b) (w 0x3fc00383f5004b 0x86c10f85e70bba 0xc01b80050422 0x984016801f005a))) (q (q (w 0x1600187bb0032 0x9ea003c3770069 0x1afc00280199256 0x65c1304005800a) (w 0xb600285d9044e 0x22cc2ec40318032 0x10241374033800a 0x14dc26d86b103e6)) (q (w 0x6ac45383950a7e 0x177449a85e101c2 0x3ac24d833906a2 0x3fc11485d1100e) (w 0x23ec00085e70bb6 0xb401887691256 0xb601980050bb2 0xc401680030f75))))) (q (q (q (q (w 0xe14085827a805b 0x123c44689548063 0xe0c0f482608067 0x87c07f80330d7e) (w 0xb425680310436 0x1b043bb886c8063 0xb410d821f01fe 0xba2019c0050bb2)) (q (w 0x12642af83cb00e6 0x1b40f2842b101e 0x1b04407838d045a 0x87c01880ff0066) (w 0x13a018c02d0436 0x71c215838d0e56 0xb410d821f01fe 0x9ea018c2610062))) (q (q (w 0xc4260892b0006 0x64c3ef40318932 0xb400285d90062 0x1434c85d88063) (w 0xce016821b043e 0x9201ac7df0059 0xc4016821100fa 0x176401980350006)) (q (w 0x1943534025800a 0x54408085bf126a 0x6ac130807d08aa 0x176401280351242) (w 0x88410f8205000a 0xcc018802d0422 0x1d40e084e8804b 0x118c0078139026a)))) (q (q (q (w 0x16041eb840d08ce 0x144c288864d0ad2 0x81435586a70d52 0x6ac0808421023e) (w 0x43c36980130792 0x1b0403e845502a2 0x176401980310422 0x9401687df000a)) (q (w 0x232423f806e801f 0xd601682210c9a 0x11ec0e084d100a5 0x119c23181350606) (w 0xd4289858303da 0xd61e4802d040a 0x15b42c3836d0815 0xf240078035014e))) (q (q (w 0x47c00982050356 0x43c36981010842 0x1b0403e845502a2 0x176401980310422) (w 0x9401687df000a 0x140128018800b 0x8442ee80010bb6 0x3e1b98005805a)) (q (w 0xd24198870f063d 0x22a42f54013800a 0x9600284888033 0x110a016c005088d) (w 0x1417e4031800a 0xd6002831e8067 0xcb201dc0050645 0x14072403f800a))))))) (q (q (q (q (q (q (w 0x14e0028342809f 0xdc202ac00506a9 0x141ba4057800a 0x17e00283a680bb) (w 0xeb2031c0050755 0x1409d4065800a 0x1b6002846080d7 0x1212037c0050901)) (q (w 0x1424f4071800a 0x1d6002847680e7 0x31a03ec00504a5 0x1429a4081800a) (w 0x2260028518810b 0x18a2045c0050169 0x14269408f800a 0xa600280288127))) (q (q (w 0x5a048c0050121 0x140254017800a 0xae002802a8097 0xb2002c005012d) (w 0xb62f485e30c96 0x17942f386cf1129 0x2661f488c8812f 0x8e418d83370bc1)) (q (w 0x26e04a82ef097e 0x24204ec53d001d 0x13c2a640918356 0x27604e88a68143) (w 0x1eea051c22104ad 0x17aa052c043073e 0x108442740a78926 0x2a602b87130816)))) (q (q (q (w 0x75c1f3847d014d 0x239c2ec810712e6 0x17740548273057e 0xc2403284670356) (w 0xbbc3ca88b50d9e 0x14c28685e7073e 0x179402a85810aba 0xcac1928083012a)) (q (w 0x42ed80a50086 0x88c403825080cb 0x1a428340a7879a 0x46c4738041014e) (w 0xf7440d801b0256 0x20c03283cd107e 0xcac192839f0002 0x176200dc0a50086))) (q (q (w 0x3844844041832e 0x3c29e81d10b7e 0x178407080848087 0x10c2f040658b7e) (w 0x1e0400d83ec8087 0x1c9a042c35100d3 0x56404e408d811a 0xbbc19940938126)) (q (w 0x2761e884670472 0x1e2026c04d0e15 0x12c2f54079867a 0x2ac12e80048097) (w 0x13400a40a5874a 0x44c1c283c0802b 0xe743ee404d8006 0x2a60018140814f))))) (q (q (q (q (w 0x1fba00ac4990029 0x6842d640ab84f2 0x28401982c90486 0xe6c2f1839f0bbe) (w 0x48c151802c8143 0x178c1be85cf030a 0x225c02785750842 0xb61cd80a1097e)) (q (w 0x21c2f585150619 0x11a4027858d005a 0xdf42e78377096a 0x176c25f80a10bc6) (w 0x173c110839b0002 0xe6c2f180a106fa 0x173c3848026805b 0x1ac02f837d0032))) (q (q (w 0x4c2df40878bc6 0x8b410d80ed0027 0xf242f2802f01fe 0x10842f388ff0816) (w 0xb2403f880f0b5a 0x1742b480870582 0x42ed85e30bbe 0x12fc43d838905be)) (q (w 0x173c1108226805f 0xbc121806b06fa 0xe7c1cd802d0bc6 0xbe1cd85e2805b) (w 0x1760ca870901c5 0x9c02e80df0459 0x374016839b005e 0x1d0a016c02d005e)))) (q (q (q (w 0xb41a787270cfa 0xefc0dd867c805f 0x1a2017c02d005e 0x24d4039405d8672) (w 0x21e01687ba80ff 0x1c84123801b065d 0x1c42ec401b805a 0x2442f3405180a2)) (q (w 0x1d2038c5d90bba 0x2860f3805f0a36 0x2bc06780d10d55 0x142c28284e70ce6) (w 0x3403140af8df2 0xb4024400b8016 0x14f445380030bc6 0xb407085e1001e))) (q (q (w 0x140c41d400d8002 0x17a012c3e7004a 0xdf403e4049859e 0x17742e782f5126a) (w 0x1c2401685e10bc6 0xb4004800d004e 0x263dd80038006 0x92006c05d0bc1)) (q (w 0x20fc3e483390202 0xc260402580d2 0x1a4127808c804f 0xf2c00a402d8006) (w 0x11c2118030802b 0x19941338722808f 0x3ac116405d8856 0x63c00e80fe80bf)))))) (q (q (q (q (q (w 0x37c1168193032a 0x1261a28048803b 0x19a401a808b0019 0x1e1c039400d801e) (w 0x41c01586ec806b 0x15742f280970792 0x4dc02b871300aa 0xd43ac89348057)) (q (w 0x134201ac0370bba 0x153c291846d084a 0xfac1458463060a 0x58c40183e90092) (w 0x17a42f581ab0d9e 0x19a42ee85df0bca 0x15740278575001e 0x15c38980550b02))) (q (q (w 0x18e001848c806f 0x2b419d800b05e1 0x11a417780630bc2 0x2ac145846308ce) (w 0x58c40186cf0672 0x177c2f285e90356 0x3c334866f0bba 0x15c38980550b02)) (q (w 0x13b4122400b806e 0x3c33788ff014a 0x1b3c1f48010806f 0xce42f080690bca) (w 0xc8403c83050702 0x16b432585cf0192 0x19a415380ed01ce 0x12402a855d001e)))) (q (q (q (w 0x88c2f240118bd2 0x79c01f814b0bc2 0x17ac00885bf0032 0x17740d585e9079a) (w 0xb04139889a8023 0x24d403785c100e2 0x151c2ee80e90b9e 0x2412024c003001e)) (q (w 0x1a424885e508d2 0x39c03280550b02 0xc8403783390b9e 0x402485ad0c96) (w 0x19a42ee81ab0bd2 0x242f18011001e 0x39c1684011806a 0x1260088009006a))) (q (q (w 0x16fc19f8347006d 0x58c00583cf0092 0x90c03585df0bd2 0x242f380110bc6) (w 0x232423e883a8017 0x118c0cb859b0202 0xac36781ab0bb2 0x14c28685e50bba)) (q (w 0xb7c02a85810aba 0x8840094011807a 0x442f3401381ce 0xae00580090023) (w 0xcba024c0030669 0xc15e40638006 0x1a6001879480cb 0x98a035c00309e1))))) (q (q (q (q (w 0xc117406f8006 0xe001809e80e3 0x4c03a83e700ed 0x16fc0f3892b0032) (w 0xd401e82df01ce 0xdf400640138016 0xdc019400d85be 0x16b4164805b0096)) (q (w 0x177c0078669079e 0x16fc00c80a08067 0xb1401981a101da 0x3c334800d0bbe) (w 0xac00485e7006a 0x2c01e82df1256 0x2e2f180130b9e 0x16fc19c81e700e9))) (q (q (w 0xa72006c67b0cee 0x23c00181850b4a 0x17a41f48061023a 0x169401140138bd6) (w 0x11b40838105030a 0xbc00b883b011e 0x4c2df802903ce 0x15d42c6850d09b6)) (q (w 0x40d5804f00a6 0x342ef84050bba 0x17ac2f485e507d2 0x1fc4a183a8801b) (w 0x11a422e80138b9e 0x178404a8017013a 0x151c2ae85810672 0x52c01f803b0b1a)))) (q (q (q (w 0x6ac027800f00aa 0x17a42f283e90bba 0x16fc2f581e70932 0x3600680f101d6) (w 0x1dfc212825d0ce9 0x178402682c10062 0x118c02c846b08da 0x6ac0828771008e)) (q (w 0xfa42ee80990d9e 0x157402785750bce 0x15c38980550b02 0x25404e40178bca) (w 0x143436781ab0df2 0x1542c0855d00a6 0x52c19c80450bc2 0x5c07885bf03ce))) (q (q (w 0x17942f583e9001a 0x2c006c5dd0bd2 0x1f3433e80a6802f 0x20200cc3510036) (w 0x1b3c4484007800e 0x17942ee80190bc2 0x6600480550b02 0x124031808300e1)) (q (w 0xbac2f0823906a2 0x642ef82cb0112 0x17942f3801f0b5a 0x24007866f0bd2) (w 0x5e00580170033 0x1940c2819700a1 0x179416c805d101e 0x2c00b8011002a))))))))) (q (q (q (q (q (w 0x19a008c0171256 0xce42f080e103ce 0x19ec33b802d0b7e 0xe200ac5dd0002) (w 0x5e026802f00de 0x1c08e80031269 0x15c00b85e10086 0x17ac2ee8499002a)) (q (w 0x11405788108007 0x177400085e101c2 0x21c2f585bf03ce 0x3c407585cf126a) (w 0x1774008800b0006 0xd2c342804c800f 0x5633d86770086 0x8e41e687f300d1))) (q (q (w 0xbc16088ad000a 0x5e2ef85e7009a 0x24d42df88c50151 0x17ac0d58609007e) (w 0x6e2f0800f0a8e 0x17742f58015002e 0x10c1e68222802b 0x1fcc03140178bd6)) (q (w 0x10c11c82ef079a 0x23fc46c82a9063a 0x3ac49a80170bbe 0x19bc2a3801501e2) (w 0x17a42f58007001e 0x1e008800b0bba 0x176200bc59b0bb1 0xbd4049401d803a)))) (q (q (q (w 0x7600e800a8047 0x1b406680a30b9d 0x17742f381ab0122 0x176c0058009003a) (w 0xe1c3f1400b8002 0x3c2a384990026 0x178408182f508d2 0x1542c085dd005a)) (q (w 0x8a009c0110016 0x7604285e101c2 0x17ac0f380250085 0x16fc1e681ab003a) (w 0x4c2ee80010cf6 0x32009c00b0022 0x2c0b4807b0006 0x32001c01301be))) (q (q (w 0x2c0b4807b002a 0xe009800301be 0x37c30f800d0015 0x37c00a400d8022) (w 0x24006800b000e 0x2c010801a800f 0xc00485dd000e 0x4040208016801b)) (q (w 0x79c49a883b0122 0x3407580f10b7e 0x14342ee85e70bd6 0xf4005800900a6) (w 0x24d418e4007800e 0x7640c2809b00be 0xf941f38101011e 0x151c286823907ba))))) (q (q (w 0x3c0298575000a 0xf3402781ab11fe 0x17a42d682cb004e 0xc2ee85e70bbe) (w 0x7c00c800b0012 0x1c49580070016 0x3580010bb6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2404182 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1497 u95 95),(R Z2697 u114 114),Z4063⟩,⟨(R u65 Z446 65),Z1894,(R Z3092 u59 59),(R u65 Z446 65)⟩,⟨Z917,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3564,Z917⟩,⟨(R (R Z1180 u95 95) u119 119),Z2344,Z3837,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u126 (R u96 Z1542 96) 126),Z2753,Z4158⟩,⟨Z546,(R u98 Z1948 98),(R u126 Z3209 126),Z546⟩,⟨(R u18 Z972 18),(R Z2195 u59 59),Z3639,(R u18 Z972 18)⟩,⟨(R u96 Z1228 96),(R (R Z2430 u79 79) u109 109),Z3882,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1764,Z2877,(R u65 Z239 65)⟩,⟨Z618,Z2011,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z618⟩,⟨Z1053,Z2233,Z3733,Z1053⟩,⟨(R u18 Z1303 18),(R Z2485 u128 128),Z3924,(R u18 Z1303 18)⟩⟩,⟨⟨Z353,(R u34 Z1803 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z353⟩,⟨Z790,Z2052,Z3397,Z790⟩,⟨(R u82 Z1113 82),Z2268,Z3791,(R u82 Z1113 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2643 u119 119),(R (R Z3970 u15 15) u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1508,Z2719,Z4112⟩,⟨(R u65 Z452 65),(R u34 Z1906 34),(R Z3096 u59 59),(R u65 Z452 65)⟩,⟨Z936,(R u98 Z2148 98),Z3577,Z936⟩,⟨Z1186,(R u126 Z2374 126),Z3849,Z1186⟩⟩,⟨⟨(R Z191 u66 66),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R Z2779 u50 50) u62 62),(R Z191 u66 66)⟩,⟨(R Z559 u79 79),(R Z1979 u55 55),(R u126 Z3220 126),(R Z559 u79 79)⟩,⟨(R u82 Z997 82),Z2205,Z3680,(R u82 Z997 82)⟩,⟨(R u57 Z1245 57),Z2458,Z3886,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z272 u2 2),Z1778,(R Z2884 u55 55),(R Z272 u2 2)⟩,⟨(R (R Z666 u79 79) u109 109),Z2020,Z3317,(R (R Z666 u79 79) u109 109)⟩,⟨Z1064,Z2242,Z3741,Z1064⟩,⟨(R u82 Z1323 82),(R u57 Z2499 57),Z3935,(R u82 Z1323 82)⟩⟩,⟨⟨Z378,(R u98 Z1836 98),Z2965,Z378⟩,⟨(R u96 Z817 96),Z2059,Z3488,(R u96 Z817 96)⟩,⟨Z1126,Z2273,Z3806,Z1126⟩,⟨Z1410,Z2652,(R (R Z3977 u15 15) u79 79),Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u126 (R u96 Z1530 96) 126),(R (R Z2726 u55 55) u61 61),Z4120⟩,⟨(R Z509 u66 66),(R u34 Z1916 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z509 u66 66)⟩,⟨Z951,(R u98 Z2157 98),Z3593,Z951⟩,⟨Z1212,(R u63 (R u45 Z2385 45) 63),Z3861,Z1212⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),(R u126 Z2788 126),(R u65 Z225 65)⟩,⟨Z590,Z1988,(R (R u126 Z3224 126) u128 128),Z590⟩,⟨Z1023,(R Z2219 u123 123),Z3686,Z1023⟩,⟨Z1264,Z2465,Z3906,Z1264⟩⟩,⟨⟨Z300,Z1790,Z2904,Z300⟩,⟨Z690,Z2030,Z3328,Z690⟩,⟨(R Z1074 u81 81),Z2255,Z3761,(R Z1074 u81 81)⟩,⟨Z1341,(R (R Z2615 u55 55) u59 59),Z3955,Z1341⟩⟩,⟨⟨Z399,Z1850,(R (R Z2991 u50 50) u62 62),Z399⟩,⟨(R u96 Z822 96),(R u45 Z2065 45),Z3496,(R u96 Z822 96)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u45 Z2299 45) u61 61),Z3813,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2680,Z4028,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1538 96),(R Z2747 u119 119),Z4137⟩,⟨Z521,(R u98 Z1936 98),(R u127 (R u126 Z3152 126) 127),Z521⟩,⟨Z962,Z2170,Z3620,Z962⟩,⟨(R u96 Z1222 96),(R u63 Z2399 63),Z3868,(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1746,(R Z2802 u114 114),(R u65 Z232 65)⟩,⟨(R Z614 u92 92),(R Z2007 u119 119),(R (R u126 Z3229 126) u128 128),(R Z614 u92 92)⟩,⟨Z1043,Z2223,Z3719,Z1043⟩,⟨(R (R Z1285 u81 81) u121 121),Z2476,Z3914,(R (R Z1285 u81 81) u121 121)⟩⟩,⟨⟨Z342,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z342⟩,⟨Z721,Z2045,Z3337,Z721⟩,⟨(R u18 Z1094 18),Z2262,Z3784,(R u18 Z1094 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2630,(R (R Z3963 u15 15) u79 79),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z429,Z1868,(R (R Z3015 u114 114) u121 121),Z429⟩,⟨(R u82 Z906 82),(R u57 (R u45 Z2083 45) 57),Z3539,(R u82 Z906 82)⟩,⟨Z1161,(R u45 Z2330 45),Z3829,Z1161⟩,⟨Z1490,Z2691,Z4046,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1499 u95 95),(R Z2699 u114 114),Z4103⟩,⟨(R u65 Z447 65),(R (R Z1900 u97 97) u109 109),(R Z3093 u59 59),(R u65 Z447 65)⟩,⟨Z924,(R u34 Z2125 34),Z3572,Z924⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2367 126),Z3839,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z187,(R u126 Z1546 126),Z2756,Z4160⟩,⟨Z548,(R u98 Z1950 98),(R u126 Z3210 126),Z548⟩,⟨(R u18 Z973 18),(R Z2196 u59 59),Z3641,(R u18 Z973 18)⟩,⟨Z1231,Z2435,Z3883,Z1231⟩⟩,⟨⟨Z249,(R Z1768 u33 33),(R Z2880 u55 55),Z249⟩,⟨Z624,Z2015,(R u63 Z3269 63),Z624⟩,⟨Z1057,Z2235,Z3735,Z1057⟩,⟨Z1311,(R Z2486 u128 128),Z3929,Z1311⟩⟩,⟨⟨Z360,(R u98 Z1826 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z360⟩,⟨Z792,Z2054,Z3399,Z792⟩,⟨(R u82 Z1114 82),Z2269,Z3792,(R u82 Z1114 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R (R Z3972 u15 15) u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1527 96),(R (R Z2721 u55 55) u61 61),Z4115⟩,⟨Z460,(R u34 Z1910 34),Z3111,Z460⟩,⟨Z937,(R u98 Z2151 98),Z3578,Z937⟩,⟨Z1188,(R u126 Z2375 126),Z3854,Z1188⟩⟩,⟨⟨(R u1 Z207 1),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u126 Z2781 126),(R u1 Z207 1)⟩,⟨(R Z560 u79 79),(R Z1982 u55 55),(R u126 Z3221 126),(R Z560 u79 79)⟩,⟨(R u82 Z1000 82),Z2211,Z3682,(R u82 Z1000 82)⟩,⟨(R u57 Z1248 57),Z2459,Z3896,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z294 u66 66),Z1779,Z2897,(R Z294 u66 66)⟩,⟨Z671,Z2021,Z3318,Z671⟩,⟨Z1065,Z2250,Z3756,Z1065⟩,⟨(R u82 Z1332 82),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3936,(R u82 Z1332 82)⟩⟩,⟨⟨Z387,(R u98 Z1837 98),(R u57 Z2968 57),Z387⟩,⟨(R u96 Z819 96),Z2060,Z3489,(R u96 Z819 96)⟩,⟨Z1129,Z2274,Z3808,Z1129⟩,⟨Z1414,Z2656,(R (R Z3979 u15 15) u79 79),Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z1533 126),Z2732,Z4122⟩,⟨(R Z510 u66 66),(R u34 Z1917 34),(R (R Z3121 u92 92) u123 123),(R Z510 u66 66)⟩,⟨Z952,(R u98 Z2158 98),Z3594,Z952⟩,⟨(R u96 Z1213 96),(R u63 Z2390 63),Z3862,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),(R u126 Z2793 126),(R u65 Z226 65)⟩,⟨Z592,Z1991,(R (R u126 Z3225 126) u128 128),Z592⟩,⟨Z1025,(R Z2220 u123 123),Z3688,Z1025⟩,⟨Z1267,Z2468,Z3907,Z1267⟩⟩,⟨⟨Z303,Z1792,(R (R Z2906 u119 119) u128 128),Z303⟩,⟨Z701,Z2031,Z3331,Z701⟩,⟨(R u18 Z1077 18),Z2257,Z3762,(R u18 Z1077 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3956,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z402,Z1852,(R u126 Z3003 126),Z402⟩,⟨(R u96 Z823 96),(R u57 Z2074 57),Z3515,(R u96 Z823 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u45 Z2300 45) u61 61),Z3817,(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2681,Z4030,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u96 Z1539 96) 126),(R Z2748 u119 119),Z4139⟩,⟨Z522,(R u98 Z1937 98),(R u127 (R u126 Z3154 126) 127),Z522⟩,⟨(R Z964 u81 81),Z2185,Z3632,(R Z964 u81 81)⟩,⟨(R u96 Z1223 96),(R u127 Z2414 127),Z3875,(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1751,Z2859,(R u65 Z233 65)⟩,⟨(R Z615 u92 92),(R Z2008 u119 119),(R u63 Z3235 63),(R Z615 u92 92)⟩,⟨(R Z1046 u17 17),Z2228,Z3721,(R Z1046 u17 17)⟩,⟨(R (R Z1286 u81 81) u121 121),Z2479,Z3916,(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨Z345,(R u34 Z1800 34),(R Z2911 u128 128),Z345⟩,⟨Z722,Z2046,Z3339,Z722⟩,⟨(R u82 Z1103 82),Z2265,Z3786,(R u82 Z1103 82)⟩,⟨Z1381,Z2636,(R (R Z3964 u15 15) u79 79),Z1381⟩⟩,⟨⟨(R u65 Z434 65),(R u45 Z1872 45),Z3084,(R u65 Z434 65)⟩,⟨(R u82 Z907 82),Z2094,Z3540,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R u45 Z2331 45),Z3830,(R Z1176 u95 95)⟩,⟨(R Z1494 u95 95),Z2692,Z4048,(R Z1494 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1500,Z2700,Z4105⟩,⟨(R u65 Z449 65),(R (R Z1903 u97 97) u109 109),(R Z3094 u59 59),(R u65 Z449 65)⟩,⟨Z926,(R u34 Z2128 34),Z3574,Z926⟩,⟨Z1182,(R u126 Z2369 126),Z3840,Z1182⟩⟩,⟨⟨(R Z188 u66 66),(R u96 Z1646 96),Z2757,Z4163⟩,⟨Z554,Z1955,(R u126 Z3211 126),Z554⟩,⟨(R u18 Z983 18),Z2200,Z3642,(R u18 Z983 18)⟩,⟨Z1235,Z2446,Z3884,Z1235⟩⟩,⟨⟨Z261,(R Z1770 u33 33),(R Z2881 u55 55),Z261⟩,⟨(R u45 Z628 45),Z2016,(R u63 Z3270 63),(R u45 Z628 45)⟩,⟨Z1058,Z2240,Z3737,Z1058⟩,⟨(R u82 Z1319 82),(R Z2487 u128 128),Z3931,(R u82 Z1319 82)⟩⟩,⟨⟨Z372,(R u98 Z1827 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z372⟩,⟨Z795,Z2055,Z3403,Z795⟩,⟨(R u82 Z1115 82),Z2271,Z3801,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R (R Z3975 u15 15) u79 79),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1528 96),(R (R Z2722 u55 55) u61 61),Z4118⟩,⟨Z471,(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z471⟩,⟨Z948,(R u98 Z2152 98),Z3579,Z948⟩,⟨Z1192,(R Z2377 u109 109),Z3858,Z1192⟩⟩,⟨⟨(R u1 Z211 1),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2782,(R u1 Z211 1)⟩,⟨Z565,(R Z1983 u55 55),(R u126 Z3222 126),Z565⟩,⟨(R u82 Z1008 82),Z2214,Z3683,(R u82 Z1008 82)⟩,⟨(R u57 Z1254 57),Z2460,(R (R Z3897 u15 15) u79 79),(R u57 Z1254 57)⟩⟩,⟨⟨(R Z296 u66 66),Z1780,Z2898,(R Z296 u66 66)⟩,⟨Z674,Z2027,Z3325,Z674⟩,⟨Z1069,Z2252,Z3758,Z1069⟩,⟨(R u82 Z1334 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3938,(R u82 Z1334 82)⟩⟩,⟨⟨Z388,(R u98 Z1839 98),(R u57 Z2969 57),Z388⟩,⟨(R u96 Z820 96),Z2063,Z3491,(R u96 Z820 96)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u45 Z2294 45),Z3809,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2678,Z4023,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1534,Z2733,Z4135⟩,⟨Z512,(R u34 Z1922 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z512⟩,⟨Z960,(R u98 Z2160 98),Z3596,Z960⟩,⟨(R u96 Z1216 96),(R u63 (R u45 Z2394 45) 63),Z3864,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1739 98),(R u126 Z2794 126),(R u65 Z227 65)⟩,⟨Z598,Z1997,(R (R u126 Z3226 126) u128 128),Z598⟩,⟨Z1032,(R Z2221 u123 123),Z3716,Z1032⟩,⟨Z1273,Z2470,Z3909,Z1273⟩⟩,⟨⟨Z310,(R Z1794 u97 97),(R (R Z2907 u119 119) u128 128),Z310⟩,⟨Z710,Z2039,Z3333,Z710⟩,⟨(R u18 Z1082 18),Z2259,Z3763,(R u18 Z1082 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3957,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),(R u45 Z1860 45),(R u126 Z3004 126),(R u1 Z421 1)⟩,⟨(R Z825 u79 79),(R u57 (R u45 Z2076 45) 57),Z3521,(R Z825 u79 79)⟩,⟨Z1156,(R (R u45 Z2302 45) u61 61),Z3826,Z1156⟩,⟨Z1478,Z2682,Z4032,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1540 96),(R Z2750 u119 119),Z4154⟩,⟨Z541,(R u98 Z1942 98),(R u127 Z3165 127),Z541⟩,⟨(R Z966 u81 81),(R Z2191 u59 59),Z3633,(R Z966 u81 81)⟩,⟨(R u96 Z1225 96),(R u127 Z2416 127),Z3880,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1754,Z2872,(R u65 Z237 65)⟩,⟨(R Z616 u92 92),(R Z2009 u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z616 u92 92)⟩,⟨Z1051,Z2229,Z3722,Z1051⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z2482 u128 128),Z3918,(R (R Z1287 u81 81) u121 121)⟩⟩,⟨⟨(R Z347 u79 79),(R u34 Z1801 34),(R u57 Z2920 57),(R Z347 u79 79)⟩,⟨Z723,Z2047,Z3341,Z723⟩,⟨(R u82 Z1107 82),Z2266,Z3787,(R u82 Z1107 82)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z2641 u119 119) u123 123),(R (R Z3965 u15 15) u79 79),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1881,Z3086,(R u65 Z440 65)⟩,⟨(R u82 Z910 82),(R (R Z2112 u97 97) u109 109),Z3542,(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2333 45),Z3831,(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1495 u95 95),Z2693,Z4056,(R Z1495 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1506,Z2710,Z4110⟩,⟨(R u65 Z450 65),Z1905,(R Z3095 u59 59),(R u65 Z450 65)⟩,⟨Z935,(R u98 Z2145 98),Z3575,Z935⟩,⟨Z1185,(R u126 Z2371 126),Z3841,Z1185⟩⟩,⟨⟨(R Z190 u66 66),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R Z2778 u50 50) u62 62),(R Z190 u66 66)⟩,⟨Z558,Z1958,(R u126 Z3212 126),Z558⟩,⟨Z995,Z2203,Z3644,Z995⟩,⟨(R u57 Z1242 57),Z2457,Z3885,(R u57 Z1242 57)⟩⟩,⟨⟨Z262,Z1777,(R Z2883 u55 55),Z262⟩,⟨Z652,Z2019,(R u63 Z3272 63),Z652⟩,⟨Z1063,Z2241,Z3739,Z1063⟩,⟨(R u82 Z1322 82),Z2488,Z3934,(R u82 Z1322 82)⟩⟩,⟨⟨Z377,(R u98 Z1828 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z377⟩,⟨(R u96 Z815 96),Z2057,Z3437,(R u96 Z815 96)⟩,⟨(R u82 Z1120 82),Z2272,Z3803,(R u82 Z1120 82)⟩,⟨Z1404,Z2647,(R (R Z3976 u15 15) u79 79),Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1529 96),(R (R Z2724 u55 55) u61 61),Z4119⟩,⟨(R Z507 u66 66),(R u34 Z1912 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z507 u66 66)⟩,⟨Z950,(R u98 Z2154 98),Z3591,Z950⟩,⟨(R u96 Z1210 96),Z2382,Z3860,(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 Z2787 126),(R u1 Z213 1)⟩,⟨Z588,(R Z1984 u55 55),(R u126 Z3223 126),Z588⟩,⟨(R u82 Z1009 82),(R Z2217 u123 123),Z3684,(R u82 Z1009 82)⟩,⟨Z1262,Z2462,Z3902,Z1262⟩⟩,⟨⟨(R Z298 u66 66),Z1789,Z2901,(R Z298 u66 66)⟩,⟨Z678,Z2028,Z3327,Z678⟩,⟨(R Z1072 u81 81),Z2254,Z3760,(R Z1072 u81 81)⟩,⟨(R Z1337 u92 92),Z2594,(R (R Z3940 u15 15) u79 79),(R Z1337 u92 92)⟩⟩,⟨⟨Z389,(R u98 Z1840 98),(R u57 Z2975 57),Z389⟩,⟨Z821,Z2064,Z3495,Z821⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u45 Z2297 45) u61 61),Z3810,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2679,Z4025,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z1535 126),Z2744,Z4136⟩,⟨Z516,(R u98 Z1932 98),(R (R Z3123 u92 92) u128 128),Z516⟩,⟨Z961,(R u98 Z2163 98),Z3613,Z961⟩,⟨(R u96 Z1217 96),(R u63 (R u45 Z2396 45) 63),Z3866,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z2799 126),(R u65 Z231 65)⟩,⟨Z604,(R Z2005 u119 119),(R (R u126 Z3227 126) u128 128),Z604⟩,⟨Z1038,(R Z2222 u123 123),Z3718,Z1038⟩,⟨(R (R Z1283 u81 81) u121 121),Z2474,Z3912,(R (R Z1283 u81 81) u121 121)⟩⟩,⟨⟨Z336,(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z336⟩,⟨Z720,Z2042,Z3335,Z720⟩,⟨(R u18 Z1089 18),Z2261,Z3764,(R u18 Z1089 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3959,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u45 Z1866 45),(R u126 Z3010 126),(R u1 Z424 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u45 Z2077 45),Z3538,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1158,Z2329,Z3828,Z1158⟩,⟨Z1480,Z2690,Z4041,Z1480⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R u96 Z1541 96) 126),(R Z2752 u119 119),Z4156⟩,⟨Z542,(R u98 Z1943 98),(R u126 Z3208 126),Z542⟩,⟨Z970,(R Z2193 u59 59),Z3635,Z970⟩,⟨(R u96 Z1226 96),(R u127 Z2425 127),Z3881,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1763,Z2876,(R u65 Z238 65)⟩,⟨(R Z617 u92 92),(R Z2010 u119 119),(R u127 Z3255 127),(R Z617 u92 92)⟩,⟨Z1052,Z2230,Z3724,Z1052⟩,⟨Z1288,(R Z2484 u128 128),(R (R Z3919 u15 15) u79 79),Z1288⟩⟩,⟨⟨(R Z348 u79 79),(R u34 Z1802 34),(R u57 Z2932 57),(R Z348 u79 79)⟩,⟨Z777,Z2051,Z3378,Z777⟩,⟨(R u82 Z1109 82),Z2267,Z3789,(R u82 Z1109 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2642 u119 119) u123 123),(R (R Z3969 u15 15) u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1882,Z3089,(R u65 Z443 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3543,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2336 45),Z3835,(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1496 u95 95),(R Z2696 u114 114),Z4060,(R Z1496 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
