import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2520326 : Store4 := (node (node (node (node (node (lf 90119) (lf 7315365933) (lf 1080987069898653896) (lf 16846250171)) (node (lf 96216999387271) (lf 100067639189650) (lf 119311441666201) (lf 3359031)) (node (lf 48932092846089) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3359091)) (node (lf 10846928735012546469894) (lf 1646665) (lf 139104396091565) (lf 1490998))) (node (node (lf 13355786375) (lf 25841409253391) (lf 7852499029) (lf 1139544861982818492)) (node (lf 1812127763) (lf 12685058197) (lf 68725987057749) (lf 3440961)) (node (lf 102814874558611) (lf 1548349) (lf 66528037642313) (lf 3416479)) (node (lf 3288670247) (lf 15638012041) (lf 132506789224625) (lf 123159664394326))) (node (node (lf 1138699) (lf 62125695688745) (lf 12617996333166656897094) (lf 3187075)) (node (lf 7748434236364146507923) (lf 101167352135846) (lf 1826911) (lf 3162451)) (node (lf 14966546575) (lf 139100906021037) (lf 1925227) (lf 126453501706256)) (node (lf 1400875) (lf 13758980237) (lf 8121131061) (lf 138553498501216))) (node (node (lf 86321394720907) (lf 797232803100295312) (lf 53332287348809) (lf 3195173)) (node (lf 10268893331) (lf 94300641405253634983526424) (lf 123709890961617) (lf 3342691)) (node (lf 6509830169) (lf 1441222253261226016) (lf 1941613) (lf 100066027552796)) (node (lf 102816082649227) (lf 6510223433) (lf 13872528070710125199448) (lf 102816082649227)))) (node (node (node (lf 1204359) (lf 15906218155) (lf 5839167571) (lf 14020102025498824900700)) (node (lf 783705509597364358) (lf 7852171315) (lf 136903762026649) (lf 3522871)) (node (lf 119309428007049) (lf 103916399648923) (lf 127558852821190) (lf 3277173)) (node (lf 127005338443943) (lf 7047094345) (lf 1135037413930401964) (lf 131953610063926))) (node (node (lf 11208417415) (lf 1360112928808026126) (lf 14295916693) (lf 2048222)) (node (lf 5570256915) (lf 1499191) (lf 68725987057693) (lf 3547567)) (node (lf 837755303000948874) (lf 8389107771) (lf 13282196226605859799080) (lf 3441023)) (node (lf 7046832169) (lf 1486246156249423882) (lf 132506722107568) (lf 136353804124246))) (node (node (lf 2885902347) (lf 3288702993) (lf 119311441649815) (lf 3416479)) (node (lf 117110136316053) (lf 1515577) (lf 15101321431) (lf 3473751)) (node (lf 14899429526) (lf 851282596235411612) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 32438747488267) (lf 15906611405) (lf 139104933028053) (lf 138553901154406))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 48934106505241) (lf 3326245)) (node (lf 14429659287) (lf 136901614297257) (lf 123709958062288) (lf 3309929)) (node (lf 1417385) (lf 1679561) (lf 68726792478797) (lf 123155772080156)) (node (lf 837765199746654346) (lf 7583965201) (lf 136905641238745) (lf 837765199746654346)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 118211795902611) (lf 139105067245789)) (node (lf 114908697059465) (lf 7852236853) (lf 136903761928345) (lf 3326265)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 127558852591782) (lf 3375481)) (node (lf 127005875364007) (lf 14564270279) (lf 62129722499121) (lf 1523770))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 16443482325) (lf 1056893)) (node (lf 12013707411) (lf 1396146674501828630) (lf 139103322218701) (lf 3293509)) (node (lf 121506572230805) (lf 8389107765) (lf 136904835915977) (lf 83572547584016)) (node (lf 11342766217) (lf 7315497035) (lf 7852417075) (lf 1917034))) (node (node (lf 11476770955) (lf 7583703057) (lf 999917878962176150) (lf 3547567)) (node (lf 1237015) (lf 8120639543) (lf 53332555800657) (lf 3375457)) (node (lf 18143888220177) (lf 1135011022027194524) (lf 130307900334251) (lf 117657945423896)) (node (lf 10994520702001000833034) (lf 5033746447) (lf 138555110105300) (lf 136355548954736))) (node (node (lf 918828892453707914) (lf 32439284424723) (lf 66526963769369) (lf 3162411)) (node (lf 14429642899) (lf 833265998702641304) (lf 194620672491619) (lf 3178861)) (node (lf 1368103) (lf 1630279) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 1417261) (lf 62128917192721) (lf 136905574121688) (lf 1417261)))) (node (node (node (lf 4764917767) (lf 1433647) (lf 6241820755) (lf 1139548161054703836)) (node (lf 936845489248256140) (lf 16443154611) (lf 9150562459341049888920) (lf 3277117)) (node (lf 1270030489893355530) (lf 1126003273486450858) (lf 62129454243913) (lf 3187075)) (node (lf 1035923583082487942) (lf 15638077641) (lf 13577380161132188794928) (lf 131953878499386))) (node (node (lf 110511187435657) (lf 96218677297294) (lf 48934106587207) (lf 8657969249)) (node (lf 14161207443) (lf 101717107957911) (lf 139103053652125) (lf 3359055)) (node (lf 990895282651873420) (lf 95509714816837451367415836) (lf 136904835670185) (lf 102264245534736)) (node (lf 15637815465) (lf 7315628109) (lf 203416228479026) (lf 126458870415456))) (node (node (lf 13624270987) (lf 132503030849705) (lf 1777753) (lf 3162391)) (node (lf 47832447000599) (lf 8120639541) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 53328528777233) (lf 3825606689) (lf 1126029664987136170) (lf 128653061865496)) (node (lf 96218878664843) (lf 1504253957554880526) (lf 2039929) (lf 96218878664843))) (node (node (lf 3154239495) (lf 102816619602099) (lf 123709622509769) (lf 3440943)) (node (lf 14429905047) (lf 1116994424494424216) (lf 57731273482279) (lf 3375473)) (node (lf 30239724199943) (lf 127008023060679) (lf 132507057873069) (lf 131953073193006)) (node (lf 7315234859) (lf 132506252353737) (lf 136904768684216) (lf 7315234859))))) (node (node (node (node (lf 155655) (lf 11879686315) (lf 1008921229187940496) (lf 138555311341754)) (node (lf 11745239183) (lf 102266662445202) (lf 136903762043033) (lf 3408183)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3391859)) (node (lf 10847144907794660253702) (lf 5436416071) (lf 132507057627309) (lf 123157516910646))) (node (node (lf 10134610055) (lf 1360113478899417126) (lf 14564368595) (lf 1056863)) (node (lf 3422740499) (lf 16443220149) (lf 53332555767837) (lf 3473729)) (node (lf 102814874558603) (lf 4094124085) (lf 66528037642281) (lf 3359103)) (node (lf 3825541159) (lf 1663051) (lf 132506990739664) (lf 126458199326806))) (node (node (lf 1812062219) (lf 3288719377) (lf 12617996333166656897046) (lf 3293443)) (node (lf 86321931657363) (lf 101167352135830) (lf 6510338135) (lf 3277139)) (node (lf 14966513807) (lf 139100906021021) (lf 59930565173291) (lf 128652524994576)) (node (lf 32438747504683) (lf 14832771277) (lf 8389566549) (lf 128658296356966))) (node (node (lf 95117487743115) (lf 1080961229026328744) (lf 66526963769431) (lf 3227941)) (node (lf 100615582834835) (lf 101717107974297) (lf 1013431976714764496) (lf 3424615)) (node (lf 6509830161) (lf 11806492700915523780640) (lf 68727060930667) (lf 102265050841116)) (node (lf 129205167055019) (lf 7583965257) (lf 13872528070710125199416) (lf 129205167055019)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 5704933395) (lf 14020102025498824900668)) (node (lf 1187857) (lf 4094107701) (lf 136904298930377) (lf 3211577)) (node (lf 828746454143238280) (lf 138001394393267) (lf 127558852821158) (lf 3309941)) (node (lf 100616656707719) (lf 7047159881) (lf 1135039063399170220) (lf 136351656640566))) (node (node (lf 13355901063) (lf 97318524510375) (lf 14832836821) (lf 8658067577)) (node (lf 5570453523) (lf 31339772796967) (lf 12839492372788570325020) (lf 3178821)) (node (lf 1286173) (lf 68723570860085) (lf 136905372803303) (lf 3473791)) (node (lf 7046897705) (lf 13691871370) (lf 1085497268139327664) (lf 138552827412566))) (node (node (lf 5033517067) (lf 7583703085) (lf 118211661586583) (lf 3449251)) (node (lf 954862087250813074) (lf 3825655861) (lf 1843423) (lf 3490135)) (node (lf 14899429518) (lf 1135011022429913260) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 58827831894059) (lf 14832738445) (lf 139104933028021) (lf 131957099724906))) (node (node (lf 112710479126669) (lf 3691421747) (lf 66526426882073) (lf 3162407)) (node (lf 100615582834823) (lf 136901614297241) (lf 123709823844560) (lf 3342697)) (node (lf 1482921) (lf 1745097) (lf 68727060930637) (lf 126454307012636)) (node (lf 1053937981860438154) (lf 62128917192781) (lf 136905641238713) (lf 1053937981860438154)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 14363033811) (lf 139105067180253)) (node (lf 792713258540826760) (lf 12416622771) (lf 9150593986187843240136) (lf 3359035)) (node (lf 972878684850667656) (lf 138001260109995) (lf 127008761233574) (lf 3424633)) (node (lf 127005338427527) (lf 15638012103) (lf 62129454063665) (lf 123157785346106))) (node (node (lf 92918464454791) (lf 96768768688294) (lf 14832803989) (lf 8658034801)) (node (lf 14161191059) (lf 1396146674501730326) (lf 123709890863261) (lf 3342661)) (node (lf 846763051944411276) (lf 4094009373) (lf 136904835915945) (lf 85771570872336)) (node (lf 15637749927) (lf 6241787981) (lf 203417436569682) (lf 1966192))) (node (node (lf 13624254603) (lf 97318524526737) (lf 972895731106496662) (lf 3383707)) (node (lf 30238247673875) (lf 66524279136297) (lf 53332555800609) (lf 3408225)) (node (lf 2214830105) (lf 4094107697) (lf 138004616011947) (lf 1245208)) (node (lf 10994736874783114616842) (lf 1504253957957566534) (lf 138555110105268) (lf 138554572243056))) (node (node (lf 1171471) (lf 3959873587) (lf 123709622509781) (lf 3244331)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 1884387) (lf 3244397)) (node (lf 30239724216359) (lf 5839069255) (lf 13429788193594314162220) (lf 138548935098396)) (node (lf 3288703019) (lf 132506252353741) (lf 136905574121656) (lf 3288703019)))) (node (node (node (lf 4765048839) (lf 26941189349415) (lf 7852433491) (lf 1139548161054703804)) (node (lf 936845489248256136) (lf 12685090997) (lf 9150593986187843141784) (lf 3350935)) (node (lf 10537361555) (lf 1126003273486450842) (lf 62129454243881) (lf 3219847)) (node (lf 1035927981128999046) (lf 14027399305) (lf 13577380161131920359472) (lf 136351925076026))) (node (node (lf 110512261243017) (lf 1450033) (lf 48934106587159) (lf 1056881)) (node (lf 12013756563) (lf 101717107859607) (lf 1135030266232471756) (lf 3457359)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 1080992019110232232) (lf 117657408552976)) (node (lf 12416524425) (lf 14027432139) (lf 2007157) (lf 128657893703776))) (node (node (lf 11476885643) (lf 132503030849681) (lf 53332287348821) (lf 3162395)) (node (lf 47832446984211) (lf 3825541145) (lf 106390194929471084095537184) (lf 3539297)) (node (lf 6509830173) (lf 1441222253529727024) (lf 1062978719843958954) (lf 131951596797976)) (node (lf 129204361732267) (lf 1712209) (lf 66528306077753) (lf 129204361732267))) (node (node (lf 9731956875) (lf 100617462112403) (lf 136904298930391) (lf 3457327)) (node (lf 118209782145159) (lf 1531963) (lf 57731273252903) (lf 3408241)) (node (lf 56628540203047) (lf 127008023044231) (lf 139104127639757) (lf 136351119769646)) (node (lf 4094042157) (lf 123709085524113) (lf 1121530463204868280) (lf 4094042157))))) (node (node (node (node (lf 141838208024582) (lf 12684992683) (lf 1080978823225868432) (lf 2072701)) (node (lf 11745222795) (lf 1482805) (lf 136904298930389) (lf 3424567)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 128108608643239) (lf 3424627)) (node (lf 10847144912192706764806) (lf 7047028807) (lf 1135039063399415980) (lf 126456051843126))) (node (node (lf 11208351879) (lf 1360113478899417102) (lf 14832804051) (lf 25636634718)) (node (lf 5570224147) (lf 16443154581) (lf 68725987057741) (lf 3506497)) (node (lf 12550627475) (lf 4094124077) (lf 13282160193960348811304) (lf 3383707)) (node (lf 7046766631) (lf 7181279307) (lf 132506990739632) (lf 128657222615126))) (node (node (lf 2885804043) (lf 7583703087) (lf 12617996333166656798742) (lf 3326211)) (node (lf 99516339658901) (lf 101167352037526) (lf 794719) (lf 3342675)) (node (lf 10335993998) (lf 139100905971869) (lf 59930564976683) (lf 131951059927056)) (node (lf 58827026571307) (lf 15906513101) (lf 68727597867093) (lf 131956831289446))) (node (node (lf 112709673787531) (lf 1080961228892078224) (lf 53332287348761) (lf 3260709)) (node (lf 10268893319) (lf 136901614297269) (lf 123709958095064) (lf 3457383)) (node (lf 368681) (lf 630857) (lf 62129722712141) (lf 117658213859356)) (node (lf 129204361715851) (lf 7584096337) (lf 13872528070710125068344) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 5839151123) (lf 14020102025498824769596)) (node (lf 82209907429036952849072140) (lf 3825639445) (lf 123709622395033) (lf 3277113)) (node (lf 972861642219094152) (lf 103916399583387) (lf 1044962122311188646) (lf 3342709)) (node (lf 127005875314855) (lf 5973286921) (lf 1974385) (lf 138550679928886))) (node (node (lf 13356032135) (lf 97318524510351) (lf 16443449557) (lf 8658067569)) (node (lf 10134659219) (lf 31339772698647) (lf 139103322218709) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 132506789404873) (lf 3506559)) (node (lf 11879653543) (lf 1679437) (lf 7852548179) (lf 1835104))) (node (node (lf 9597722763) (lf 3288670225) (lf 999917878962176198) (lf 3482023)) (node (lf 954862087519248530) (lf 3825655849) (lf 1827031) (lf 3244381)) (node (lf 14899396750) (lf 1135011022429913244) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 58827026554891) (lf 15906480269) (lf 136905641074869) (lf 136355146301546))) (node (node (lf 112711552868493) (lf 3959857203) (lf 66526963769429) (lf 3211559)) (node (lf 118209782161559) (lf 136901614280857) (lf 1859683) (lf 3391851)) (node (lf 1482925) (lf 1745101) (lf 68727060930605) (lf 128653330300956)) (node (lf 1053944578930204810) (lf 62128917192777) (lf 136905641107641) (lf 1053944578930204810)))) (node (node (node (lf 4764852231) (lf 15906218125) (lf 14228807826) (lf 139104664527037)) (node (lf 936828446616682632) (lf 12685058227) (lf 8265118743802991411352) (lf 3391803)) (node (lf 972878684850651272) (lf 138001260044443) (lf 1908841) (lf 3449251)) (node (lf 127005875298439) (lf 13490512009) (lf 13577380161132188991568) (lf 126456320278586))) (node (node (lf 92919001325703) (lf 96768768688270) (lf 16443416725) (lf 8658034785)) (node (lf 10403111059) (lf 1396146124410372118) (lf 139103322218653) (lf 3162443)) (node (lf 990878240020267148) (lf 8389107757) (lf 136905372803273) (lf 95667175669776)) (node (lf 12416589993) (lf 7315529805) (lf 203417436569650) (lf 2031736))) (node (node (lf 10403045515) (lf 132503030849709) (lf 999917878962077846) (lf 3293449)) (node (lf 47830433718291) (lf 66524279136281) (lf 53332555735073) (lf 3440993)) (node (lf 53328528777241) (lf 4094107681) (lf 138004481728683) (lf 123155503644696)) (node (lf 10994736881380184383498) (lf 1504253957957566478) (lf 136355885252788) (lf 138555109113976))) (node (node (lf 3154255887) (lf 3691405331) (lf 136903762043093) (lf 3309867)) (node (lf 12282159239) (lf 1116994424628740248) (lf 1917155) (lf 3342701)) (node (lf 56628003282983) (lf 6912925767) (lf 139104396091627) (lf 1425454)) (node (lf 4094009387) (lf 123709085556881) (lf 136905573990584) (lf 4094009387)))) (node (node (node (lf 9597689991) (lf 26941189349391) (lf 6241853525) (lf 1139548161054572732)) (node (lf 936845489248239752) (lf 12416622741) (lf 9150593986187708924056) (lf 3375425)) (node (lf 10537361547) (lf 1126003273486385306) (lf 66527500755017) (lf 3375485)) (node (lf 1035927981531652230) (lf 15638143177) (lf 132507057856689) (lf 138550948364346))) (node (node (lf 900812294115631238) (lf 3288719405) (lf 48934106488855) (lf 1056865)) (node (lf 14161240211) (lf 100617327796375) (lf 1008927826794610844) (lf 3490127)) (node (lf 990895282651824268) (lf 139100906021045) (lf 1117020816129196200) (lf 1179664)) (node (lf 15637881001) (lf 14832738507) (lf 8389599349) (lf 131956428636256))) (node (node (lf 13624369291) (lf 132503030833297) (lf 66526426882133) (lf 3490077)) (node (lf 47832446984199) (lf 8120639529) (lf 106390194929471084095471648) (lf 3162467)) (node (lf 2214797329) (lf 1441222253529727008) (lf 1126029664986939562) (lf 136349643374616)) (node (lf 102815948431499) (lf 6510223437) (lf 66528305946681) (lf 102815948431499))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 123709622509721) (lf 3522863)) (node (lf 7896026202252887867526) (lf 33539064487979) (lf 1612345848116297798) (lf 3457393)) (node (lf 56628003266567) (lf 117661167575174) (lf 139104127639725) (lf 102266795671606)) (node (lf 3288702989) (lf 132505178546321) (lf 16980599019) (lf 3288702989))))) (node (node (node (node (lf 1138823) (lf 11611234445) (lf 1728595) (lf 68727329366077)) (node (lf 11745222791) (lf 3825639475) (lf 123709622493337) (lf 3506487)) (node (lf 119309428007061) (lf 103916399648939) (lf 127008828350631) (lf 3178869)) (node (lf 100617059377319) (lf 5973352521) (lf 1080994218401956012) (lf 128655075131446))) (node (node (lf 13355835527) (lf 1360113478899384334) (lf 16443416787) (lf 2056415)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 53332555702301) (lf 3522881)) (node (lf 12550627467) (lf 4094124061) (lf 13282196222757367775272) (lf 3408255)) (node (lf 3825606697) (lf 7181262859) (lf 132506990543024) (lf 131955757547606))) (node (node (lf 5033287691) (lf 62125695688721) (lf 12617996332616565440534) (lf 3350935)) (node (lf 117108525703317) (lf 100617260679318) (lf 778327) (lf 3424599)) (node (lf 122056126677134) (lf 139100905906333) (lf 58830516477995) (lf 136349106503696)) (node (lf 58827831877675) (lf 14027432077) (lf 13724936103172250435636) (lf 136354877866086))) (node (node (lf 112710479093899) (lf 1466419) (lf 66526426882121) (lf 3309861)) (node (lf 12282175639) (lf 101717107875993) (lf 123709958095056) (lf 3211625)) (node (lf 160532187676712) (lf 178126521466952) (lf 62129722712109) (lf 1277980)) (node (lf 129205167022219) (lf 6510223377) (lf 13872528070709319761976) (lf 129205167022219)))) (node (node (node (lf 2617319431) (lf 15906250925) (lf 1522263958689046546) (lf 14020102025498287898684)) (node (lf 82209907429036952849072136) (lf 7852204085) (lf 136904298930329) (lf 3309881)) (node (lf 972878684850667668) (lf 138001394393259) (lf 1044962122311188646) (lf 3252619)) (node (lf 100617059360903) (lf 14027399367) (lf 62129722695729) (lf 117660227125306))) (node (node (lf 9740205152083657170950) (lf 96218744414351) (lf 14564368533) (lf 8658067553)) (node (lf 10403094675) (lf 1396146674501828646) (lf 123709890928797) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 4094074909) (lf 132506789404841) (lf 3539327)) (node (lf 12416524455) (lf 6241755211) (lf 7852548147) (lf 1884262))) (node (node (lf 10403029131) (lf 7583703081) (lf 8191327264458147414166) (lf 3514795)) (node (lf 954862087519273109) (lf 3825655833) (lf 1843297) (lf 3318163)) (node (lf 122056126677134) (lf 1135011022429847708) (lf 138004616012003) (lf 102264782405656)) (node (lf 58827831861259) (lf 5436399631) (lf 139104664330421) (lf 138554169589866))) (node (node (lf 112711552966797) (lf 3557187603) (lf 66526963769417) (lf 3309863)) (node (lf 12282159251) (lf 136901614182553) (lf 7181492323) (lf 3457387)) (node (lf 12081004712) (lf 14228750536) (lf 13429734148749316948012) (lf 131951865233436)) (node (lf 1053944579064422538) (lf 53331750363153) (lf 136904835801273) (lf 1053944579064422538)))) (node (node (node (lf 2617434119) (lf 8707709976289488486540) (lf 1744981) (lf 139104664395965)) (node (lf 7674638247921714299016) (lf 12148170901) (lf 9150593986187843240088) (lf 3522875)) (node (lf 1269787) (lf 846779546229620890) (lf 66528037642343) (lf 3539321)) (node (lf 819750800968704134) (lf 14564335817) (lf 13577380161132188991536) (lf 128655343566906))) (node (node (lf 92919001391241) (lf 96768768655502) (lf 1761367) (lf 1056889)) (node (lf 12013723795) (lf 101717107957927) (lf 139103053717661) (lf 3342667)) (node (lf 990895282651873428) (lf 8389107741) (lf 136905372803241) (lf 100065222246416)) (node (lf 11879653513) (lf 5436448781) (lf 203417436438578) (lf 2064508))) (node (node (lf 11476787339) (lf 97318524493969) (lf 999917328870719638) (lf 3490065)) (node (lf 47830433718279) (lf 3825639449) (lf 53332287299617) (lf 3490145)) (node (lf 2214830097) (lf 4094042145) (lf 1126029664987136202) (lf 126454038577176)) (node (lf 102816082665643) (lf 1504253957957533710) (lf 138554908508340) (lf 102816082665643))) (node (node (lf 3154239499) (lf 11289668611578937106450) (lf 119311441764505) (lf 3359023)) (node (lf 14429642887) (lf 1116994424628641944) (lf 1892455) (lf 3285391)) (node (lf 56628540153895) (lf 56630687883271) (lf 132507057873101) (lf 123156980039726)) (node (lf 3020251149) (lf 132505178579089) (lf 1121530463204868280) (lf 3020251149)))) (node (node (node (lf 11208302727) (lf 26941189316623) (lf 5973385237) (lf 1139548160517701820)) (node (lf 1204243) (lf 16443187381) (lf 1810525) (lf 3408193)) (node (lf 12550643867) (lf 1126002723126591642) (lf 66527500754985) (lf 3391869)) (node (lf 1384489) (lf 14564270217) (lf 132507057660081) (lf 1753174))) (node (node (lf 900812294652502150) (lf 3288719401) (lf 47834326425623) (lf 3162371)) (node (lf 14161436819) (lf 828762948696850582) (lf 1135028616360984732) (lf 3539279)) (node (lf 14966546583) (lf 103916399599773) (lf 1117024664621220008) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 8121131093) (lf 136354475212896))) (node (node (lf 13624500363) (lf 132503030800529) (lf 48934106603545) (lf 3178789)) (node (lf 10256777027746147745798) (lf 8120639513) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 53328528744465) (lf 1441222253529661472) (lf 1126029114627145898) (lf 138548666662936)) (node (lf 129205167038635) (lf 7583965261) (lf 66527500640313) (lf 129205167038635))) (node (node (lf 9731956871) (lf 102816619585683) (lf 136903762043081) (lf 3326259)) (node (lf 1253401) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3482023)) (node (lf 56628540137479) (lf 126457260597382) (lf 139104396091597) (lf 117659958689846)) (node (lf 7315267629) (lf 132506252353681) (lf 16980598971) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde39f82470eed 0x1cd612882450e69 0x1f5e1f284c507a5 0x166a3ecc39706dd) (w 0x1c5433c47db8e6a 0x1ee428b87be8fbb 0x1f8623887568fbf 0x1d6a3f1c7250d39)) (q (w 0x1f963e887bd08e2 0x1ee2353c6510d4d 0x1c4a3f0c7c70fc2 0x1fa635087e78e2a) (w 0xd823f5c3610bc6 0x12041b747ed84a2 0x19de39286768fdf 0x137c38987150da9))) (q (q (w 0x145c2f046d58bca 0x194c39186248e27 0x1fc639286d08ca7 0x1b443f9c7250e45) (w 0x1fde26f87f58c4a 0x1b92349c7250d25 0x1fe628186e58c9a 0x18943f9c7f30e21)) (q (w 0x1ff616482c28ff7 0x1be23ffc3bb0fb1 0x200e39188018e4a 0x1bca402c6250b36) (w 0x15c433188078e1e 0x15c440386ac9013 0x1b6432b480786ce 0x202e0f182388caf)))) (q (q (q (w 0xd82406c17b0445 0x1cb4312480f848a 0x2046193876e8e5b 0x8923edc5170fb5) (w 0x177c2cd48138396 0x1be41b084df0bbf 0x53a40ac69d0da2 0xb44157481781f2)) (q (w 0x206e194835a9033 0x20762d483c50b49 0x90612085230b2d 0x148e1c7839708a9) (w 0x158c3d982550b49 0x82430d481f8ac2 0x1a4c34e4821840a 0x2096265814c9047))) (q (q (w 0x142a413c5750b45 0x120c2fc48298322 0x20b62ba85569057 0x522417c48d09d1) (w 0x3a40a6483181d2 0x1b5e36c86d69067 0x1bfc35d48358d4a 0x20de24785fa8d77)) (q (w 0x1af241cc3f909d1 0x192c34246bd8db2 0x1c7c390869e8c97 0x1a5639086948d3f) (w 0x3241dc63d0f59 0x20f63c881210246 0x46c41fc11d0019 0xd9c32386b29083))))) (q (q (q (q (w 0x1ca431248438cd2 0x12c4256836e8e53 0x1fbe23b87ee908b 0x1e7a423c1910465) (w 0x193433d4849898e 0x1a0639286809097 0x1a723f4c7e90bc9 0x193c343484d8d02)) (q (w 0x1b1e38a86c68c9f 0x189433d86ff0e55 0x19f2427c2270cf7 0x2146113867d8ca2) (w 0xb1a429c1d90469 0x118c3c548558322 0x1c7a42bc7830efe 0xb443df48598e42))) (q (q (w 0x1c6c330485b8f06 0x32345c1670d16 0x1aac1b3485d824e 0x2186265862890bf) (w 0x191e0b386470cd1 0xa361b3828d0d66 0x19a632487030b6d 0x18a2431c0550471)) (q (w 0x2140a548658bfe 0x21a6070814890cf 0x20d41af486b824a 0x21be0f0800c90db) (w 0x49c438c1250019 0x49c042814e90e7 0x2026404816690eb 0x1ae243bc2730601)))) (q (q (q (w 0x138a43cc6d10e4a 0x14d4422836f07e6 0x21ee2fa85f90b92 0x21f6317862b0f7d) (w 0x144243fc57f0b4d 0x1a12440c1890a5e 0xb242fa46858fba 0x220e0c885108fbb)) (q (w 0x1dca442c1910471 0x1c8a443c329064e 0x1f8e312835f0fc6 0xc9c3b54889866e) (w 0xcdc3e7488b8f2a 0x145c280488d8eda 0x1a2e34582e0911f 0x189c0f088630639))) (q (q (w 0x10cc09880cc90c7 0x13bc3dd4891815e 0x225614b80cc9127 0x225e25c83470275) (w 0x16a244cc41108a1 0xe6429e489b8366 0xb0a44ec5a70b4a 0x16a244fc0e304fe)) (q (w 0x1bf2450c397073a 0x84c2ae48a38c9a 0x72c18148a5840a 0x5ac17a48a7865a) (w 0x90c1b042f585ee 0x1c1638a870485ef 0x22a602880570125 0x1692380c7250e01)))))) (q (q (q (q (q (w 0x5b417947258ac2 0x16f430648ab82d2 0x1926324871f115b 0x982457c0090251) (w 0x1a7c1ae48b1836a 0x5ec3d748b38c1a 0x52245bc781116b 0x1c442f348b98236)) (q (w 0xa4c14d831a9177 0x22fe34e835c917b 0x18fa460c8230601 0x1432f88c38e32) (w 0x7140e688c582ce 0x23262df85e4918f 0x8a2381c7210e05 0x5c428148cb8396))) (q (q (w 0x233e21780cc919b 0xafa468c39f0079 0x12469c17104ce 0x16da31fc6410c7e) (w 0x80c0f646418b7a 0xac246ac239046e 0xb443ae48d784e6 0x72c3bd48d9859e)) (q (w 0x13143d6477b8f36 0x2376139830491b7 0x532328c6510d2d 0x5ec281469781ee) (w 0x2386349871c91bf 0x238e02d805d0abd 0x239602b80590abd 0x1562473c2d106c1)))) (q (q (q (w 0x200435c48e98aea 0x1bf432686a28d73 0x16ec190861c8c9b 0x20062ba86188dfb) (w 0x52a475c0730449 0x1752476c05b00ae 0x16ec30e48ef885a 0x1bfc37748f1893e)) (q (w 0x81410582348ddf 0x23ce0d682348dff 0x8e247ac2990ba9 0x1bb247bc8d500b6) (w 0x167c2c346ed8e42 0x23e62b0861e8b3f 0x168a47dc65105fd 0x3c40a448fd8a5a))) (q (q (w 0x2406218861e91ff 0x1ad2360c7190d81 0xe7c04e46b58e32 0x1fb631187ec9207) (w 0x1de63bc82430e89 0x1de2482c219048a 0x158c30747798e6a 0x24261c8837e920f)) (q (w 0x1662485c45708a2 0x1c54371490d8ac6 0x1c5626084e48dc7 0xdba487c05b0295) (w 0x148c22889118856 0x5b413245238786 0x245621284e49227 0x14f248bc4c10299))))) (q (q (q (q (w 0x24662d185a70372 0x246e239847906dd 0x13a248ec48b06dd 0x99c163491f9236) (w 0x248e0b482f89243 0x175a492c42506dd 0x249e2f885f9053e 0x522494c4c109cd)) (q (w 0x24b6163892b8176 0x24be2de846b0bc9 0x17e2498c267063d 0x24d616489338a2a) (w 0x105249bc4c109d1 0x6f429d4939884a 0x8e249dc5f10bea 0x6bc0cc493d83ca))) (q (q (w 0x250616382c3127f 0x3bc0a489438176 0x1446186aa928b 0xfe41b746ab86ce) (w 0x251e03d814a9187 0x11544a4c4230829 0x2536013894b88ae 0x253e27483c309c9)) (q (w 0x25461b4836d0932 0x59a4a9c5150be5 0xe5c27248439086 0x10b430c495589ce) (w 0x25661c8837c92af 0x137a436c86d09b5 0x132c435495b87e2 0x257e28384f292bb)))) (q (q (q (w 0x139a4b0c27b0585 0x1fcc2f2496387ea 0x25962de87f38c4a 0x14424b3c7f509b5) (w 0x11424b4c399071e 0xcdc1ae496b88f6 0x1fa41ae496d8c62 0xf242c447e98c6e)) (q (w 0x14542dd85e092df 0x25ce2b1854892e3 0xdba4bac52b0b51 0x16a24bbc48d090e) (w 0x179c11d89798a2a 0x24724bdc2df06c2 0xfcc461491d890a 0x168c107896e9187))) (q (q (w 0x7640b7496f8b52 0x25f60c98189001a 0x22842d2858306dd 0xdbc1e2855a92ff) (w 0xc623ffc3970ffe 0xfa4c0c2990546 0x260e04e8099003a 0xf2479c8f30471)) (q (w 0xd5c30749858376 0x262603d8144930f 0x142a327c64f0d95 0x137a4c5c18d0a5e) (w 0x1c9c312498d87c2 0x26462548966931f 0x264e0c582e70589 0x189438f87210e4d))))))) (q (q (q (q (q (q (w 0xd9a390c6090e3f 0x1c9e1ee86b38d66 0x183a4cac71d0c15 0x1fc426c469f8d3e) (w 0x1b6436547238e46 0x1fc6328872e8d97 0x25b24cbc625060a 0x1a224ccc6db0d4e)) (q (w 0xac439786898d52 0x36416a86a98c4a 0x113401584509337 0x267e0b08966933b) (w 0x26864ce837f0899 0x138a4d1c3e50b31 0x1fec38949a588f6 0xb0c01481988ff7))) (q (q (w 0x200c31249a78582 0x26a628b84fc9007 0x17e24d5c0b90585 0x26b6299850b035e) (w 0xd9a4d7c18d0a15 0xb41be46ad8d5a 0x17c24d8c5090a16 0x6cc29d49b38a56)) (q (w 0x26de2dd860c936b 0x113422b80ed0939 0x1ac635883669373 0x169a4ddc1ff100d) (w 0x69429449bd87ee 0x26820d2c4fd0a06 0x1c8c31249bf88f6 0x1fc63f886248e47)))) (q (q (q (w 0xeaa4ccc99909b5 0x27062ac855700be 0x13a23f8c7f10601 0x1f5a4e1c4e70856) (w 0x14ac2d147d786ea 0x271e1678360938b 0x272616180290581 0x253a44ac0b11129)) (q (w 0x13244d249cb8996 0x1c4e3198712934b 0x251a44bc06f112d 0x21449e49cd8996) (w 0x264e0758992927b 0x256a120c6330481 0x18f4436495b8c72 0x2226318888890db))) (q (q (w 0x1240ac6371029 0x191400246438c86 0x191632f8166800b 0x59a32fc66102cd) (w 0x19940b346618cc6 0x59e33381668cc7 0x18921b3c6af06cd 0x1cac31246658e5e)) (q (w 0x197636c865c8c4b 0x1962333c7190db9 0x1c6432d46598e32 0x19ae38c866a8cb7) (w 0x197a338c7190ce1 0x1c3c330465f8e36 0x1ab638786ac8cc3 0xd9a331c6f70cc5))))) (q (q (q (q (w 0x1b3c32a43678dee 0x190e36786428cab 0x19fa357c6cf0d61 0x1a6c348467f8d36) (w 0x1634d80048d23 0x167a34dc42711e9 0x18c440d459f878a 0x1b3e31987da8d63)) (q (w 0x1176233845d0d5d 0x119e1ed83f50d9d 0x165c30583530bc5 0x194c45188590e22) (w 0xd72367c625131e 0xf242d346d9864e 0x147428f88428dbb 0x1c3e01180fc8def))) (q (q (w 0x250238cc05b03d5 0x7aa38dc0090172 0x1cae18f831b040a 0x1662397c6530d39) (w 0x47c09b47db9006 0x16a410785889037 0x84c2c348f58b46 0xcd432349cf8c3a)) (q (w 0x52c026813493a3 0x3bc00649d3823a 0x1cbc1b049d581ea 0x1a7e34f835e93af) (w 0x4e405682a10195 0x258a4ecc149026a 0x15c0f549db8966 0x277e34e835e93bb)))) (q (q (q (w 0x1ff24f0c1c71085 0x8ec34f47fd84ce 0x14ac2d185a90ac2 0x1f6e2b187da8d3f) (w 0x13a24f1c0f10019 0x49414049e58996 0x18a24f3c31d0632 0x132c27249e98982)) (q (w 0x27b606c844293d7 0x16ca4f7c0250019 0x1abc37449f18b76 0x27d62ba89c093e7) (w 0x149632f86e70a49 0x1392373c07f0299 0x15ac42149f78c4e 0x3440a449f98ada))) (q (q (w 0x27f613385b493f7 0x16524ffc8030b29 0x273c30c4a018ac6 0x14ac4d849cf8b92) (w 0x28162dd85f49407 0x166a503c3290fc5 0x13f2326c3610c9a 0x2fc38d4a0986ea)) (q (w 0x282e151861e8e37 0x138a506c2a30ba9 0x2bc0654a0f8996 0x187a508c13d0272) (w 0x155a506c619141a 0x13343144a13877a 0x1c8e1f28722942b 0x285e26680e908a1)))))) (q (q (q (q (q (w 0x286625b84b906dd 0x1cc0a34a1b8c3e 0x287632386f4828f 0x28344abc42b12ad) (w 0x28860b0835c943f 0x1052511c5630c11 0x2e622a844d0172 0x14222b7c6f30add)) (q (w 0xa6418d4a258a5a 0x28a627685b4944f 0x168a515c6010c51 0x1692516c393071e) (w 0x1152517c5a70732 0xebc1e94a3181da 0x440024a338766 0x28d61eb83d3008e))) (q (q (w 0x12ae35686cd0955 0x16d42d980ab081d 0xf4c02383a88157 0xee44dd43a987ae) (w 0x1b3628b85950b36 0x26ee1dc83af0a91 0x288a51bc6470dd5 0xe4c2854a238b7a)) (q (w 0xd040f54a398a26 0xa541404a3b863e 0x28fe18f8a3d863a 0x29061cb839d104d) (w 0xc72521c69d06c1 0xb0a522c1e70246 0x230c2734a478176 0x93c16e86b09493)))) (q (q (q (w 0x29362ee860c9497 0x1392527c1df0639 0x29462648a4908e6 0x294e1b5838f0171) (w 0x23d61b4852d11e9 0x1fca52ac4070b6d 0x2b40664a578b76 0xd7252cc113022a)) (q (w 0x17ca52dc7f30dfa 0xd7430682c90b76 0x1b6c36986a710b2 0x1a7e34f83db09ba) (w 0x19ce330867303a5 0x137234fc52b0d3d 0x1ad442f4a5d8fea 0x27cc29346b58752))) (q (q (w 0x297e039814a93e7 0x142c284802d032d 0xb14149828294c3 0x29960ca8a63858e) (w 0x11fc22a4a6781ea 0x11642fa437986f2 0x29a61ae89670592 0xdba535c2c906c1)) (q (w 0x11d41b74a6d8a6a 0x116c26c4a6f88fe 0xe444d84a718942 0x12241b74a738a12) (w 0x10c44934a758922 0x29e629589b314ef 0x1f6621583c30fb1 0x29ee1b58535124d))))) (q (q (q (q (w 0xd7253ec5770b45 0xca41af4a7f8652 0x172c17285f29503 0x172c19e861c9507) (w 0xc7405d8280950b 0xdac1cc8926950f 0x191433881d09513 0x1ca438285b283a3)) (q (w 0x2a3613f82c69517 0x187a547c2a30bad 0x2a462fe857d068e 0x17e2549c5fd0c51) (w 0x2a5e2998a9585d2 0x14dc2d281b50bf1 0xdc0894a998aea 0x2a7631381489537))) (q (q (w 0x2a7e29d816b0bad 0x512550c1170291 0x2a960688aa3822e 0x52253ec8c314f9) (w 0x26b45304aa78996 0x2aae12e85aa9553 0x137a34fc3290d3d 0x1b5c26f4835906a)) (q (w 0x2abe17585f4955b 0x24a500c3e51401 0x160430d4ab180d2 0x2ad62bb836e9567) (w 0xdba45cc0f11171 0x14ac0cc4ab7884e 0xa242e34ab98a6e 0xdba2d9c5b30b72)))) (q (q (q (w 0x9742d34abb8b92 0x27b255fc579157b 0xbac55449ed88ca 0x273c1b74aa98bf2) (w 0x2b0602188c4939f 0x2832561c0b70635 0x2b162fe836f0af6 0x12f2563c5fd1001)) (q (w 0x93c3234ac986d6 0x5dc27f4acb8496 0xef44884acd8a3e 0x29044ab836e959f) (w 0xdb42494ad18aea 0x14ac5544ad386d2 0x2b5623184de9553 0x283256bc1cf0a99))) (q (q (w 0x17e256cc36d0afe 0x2b762998adb85de 0x191a56fc3db0fed 0xd642f34ae185b2) (w 0x2b96077814895c7 0x2b9e245884509cd 0xb02562c8451589 0x19fc3594ae984ce)) (q (w 0x172c2fa427784ee 0x2bae218836e8cff 0x2bb630c87d90be1 0x1392573cae709d1) (w 0x19441814aef908a 0xdbc1e485a295e3 0x2bd6321870a95e7 0x1b4a57bc5e90b45)))))))) (q (q (q (q (q (q (q (w 0x175a324c4db0c92 0x3bc14146d3885a 0x279a57cc2c1058a 0x39c0a64afb83be) (w 0x191433881d495fb 0xedc20f828c8ce3 0x4bc09681a703fa 0x4be08d800c825b)) (q (w 0x21b20fec4a91331 0x1e2a146c3370952 0x78c18f43b785be 0x266602d800c883f) (w 0x1e32397c72f0d61 0xcb43074aff866e 0x2c0e0f3831e9603 0x2c1616c833106b9))) (q (q (w 0x2c1e11e823f0c89 0x2c2625984af06dd 0xb5e19182d706b9 0x59a43fc3f710fd) (w 0xc7a585c23d047e 0x277a586c31d052a 0x1d824efc653064e 0x2bfe25984b115fe)) (q (w 0x8d2587c081046d 0x78c18e4b1184b6 0x95411a4b138c02 0x23cc0cd8238962b) (w 0x2c6614a861c962f 0x247258dc2df0bc9 0x8da53ec48514fa 0x6242854b1d84b6)))) (q (q (q (w 0x132c08f814a963f 0x15641df83aa9643 0xdac24d4b238abe 0x6cc0cd4497892e) (w 0x2c960c482328937 0x2c9e18e80bb0631 0x1d52594c20b0b4d 0x2cae167885b0906)) (q (w 0x241a596c1710471 0x229e19688a711c2 0x16d2470ca770be1 0x2a7c49d4a7784e6) (w 0x16ec2fb4a9f924e 0x2cbe14c82808bef 0x2cc605b80230019 0x2cce0b482551139))) (q (q (w 0x237259ac67d0449 0xaf418f48dd8382 0x2ce605b800c966f 0x28fa59dc1f51189) (w 0x6441624b3d83c2 0x2d0607b89e2967f 0x142428981b3032d 0x2d1613982ae9687)) (q (w 0x1e0a5a3c1610ea5 0x5743f64b2b9656 0x6bc14182c28fdb 0x2d26531819902d6) (w 0x5f60be81751189 0x187430d83c90979 0x24c60e089309697 0x88a5a6c4f30ab5))))) (q (q (q (q (w 0x9144e34b4f8cfa 0xe741c98454938f 0xabc10d82fe96a3 0x2d5603a822696a7) (w 0x242230bc617151d 0x242622b8451004e 0x2d5e5a4802514c5 0x2d6601280270a25)) (q (w 0xc6a5adc2431501 0x2c07e4a3b9476 0x27540a74b5d800e 0x2c6e2358b1a96bf) (w 0x2ba2475c1c111d5 0x194411182ff02e2 0x3d459c4ae98cfa 0x1ee25b0c2c50582))) (q (q (w 0x14ac2854b6382f6 0x25e61ed897896cb 0xcae134832b05fd 0x3845b3c0e50019) (w 0x2dae16887b496d3 0x24ae077892b0585 0x2ad25b6c5bd0f6d 0x5c44904ab59142)) (q (w 0x2dc627787b096df 0x52a5b9c21702dd 0x13bc2da4b75823a 0x2de629a85a296ef) (w 0xefe2ac83bf0abd 0x166a5bdc37507ad 0x2d8c3c14b7d87d2 0x2dfe19b876896c7)))) (q (q (q (w 0x15625c0c11f0291 0xf941ea4b838af2 0x2e1e1228596970b 0xca447dc8fb0cc9) (w 0x2e2e043814c9713 0x21411a4b8d81ca 0x1544f74b8f83c2 0xc5a4f7c2350466)) (q (w 0x189c5934b918502 0x49c18e4b9390d6 0xc7459389ee972b 0x17525ccc1d7172f) (w 0x2e6e30f861b0862 0x16942d483c50b11 0x384092814e973b 0x2e86043800c973f))) (q (q (w 0x7645d04ba3810a 0x2e9612a8233046e 0x2e9e18f82050635 0xdf25d4c0e70291) (w 0xa6c18c4bab9472 0x6d40d78232975b 0x2ec61a089e6975f 0x2352480c9010ba9)) (q (w 0x5125d9c23903b6 0x16045994bb5845e 0x76c2be8558976f 0x1bfc18e457d8bfa) (w 0xdac20a4bb983ae 0x2eb25ddc45506fe 0x24042e94bad8526 0x24240c880888ba7)))))) (q (q (q (q (q (w 0x2eee4a48bba9203 0x2ef63b884710e95 0x2efe3da84710ea5 0x14025e0c8c30b51) (w 0xa4c1634bc38dca 0x2f1e0c78a62978b 0x16925e4c4f50a15 0xf1c09e4bcb8aea)) (q (w 0x23fa5e6c4b309ce 0x5ba47fc4cd024a 0x21c0a74bcf867e 0x2f4e0c782c697a3) (w 0x11645eac3e709bd 0x2f663008b2297af 0x325edc1270291 0x2f7e03d8bdd80fe))) (q (q (w 0x2f863b384a90f6d 0x49c0a580570639 0x13944a784be97c7 0x2f9e30081ea97cb) (w 0x2cc60a58b310635 0x2fa618b80b71721 0x42a598cbe31661 0x39401a8113119e)) (q (w 0x18a418a8238806b 0x161e1e48586919f 0xc625f5cad3021d 0x6dc0854bed867a) (w 0x494070814497df 0x2f660f18bd897e3 0x2fce1b4836b097d 0x25525facbe10f59)))) (q (q (q (w 0x161c30e4bf797e6 0x8da5fcc61b0b0f 0x2f225fdcb590326 0xfec1b74bc98c02) (w 0xa411b4bfd87ea 0x300659c8bff8046 0x28641e188450979 0x76c5c14c038862)) (q (w 0x17d41ce89b4980b 0x26d42fc4c078be6 0x301c2eb842d06d6 0xe34007802e936b) (w 0x3c32a8166801f 0x3e046808f03ee 0xc6a017c36d0805 0xa64151898100b6))) (q (q (w 0x83c119408d8c4e 0xf9426e41f78412 0x8dc02b81ec871b 0x6bc0b48baf0cab) (w 0x145c2cb4baf836a 0x23d2605c2451813 0x200247ac36b1186 0x187a400c5751416)) (q (w 0x1692505c61b1806 0xcf430d4c038a56 0x2972606c5ff0b96 0x230c2714c0f87b6) (w 0x304e2ba861a9823 0x172c310829b0be5 0x305e1fe836e982b 0xdfa4dfc4c9137d))))) (q (q (q (q (w 0x306620a80b90012 0x27fe316856313fd 0x152a60dc39d0a7d 0x14cc2854c1d8396) (w 0x3086298836e983f 0xd361a6816d069d 0x21f43e086350fa9 0x28641a38620869f)) (q (w 0x18f416789d690fb 0x1fe43124c2382c2 0x11ac3a647f989de 0x20c2024c258f16) (w 0x30a61cc853e984f 0x30ae231846b0ea9 0x30ac3ae84650f7d 0x1e8423887509857))) (q (q (w 0x24b6077892c985b 0x2baa617c1d90471 0x13a44a784e50732 0x61c57c494f8996) (w 0xdb42024aeb82d6 0x30b43d44c3186d6 0xa641604c2d9856 0x11341c989a09867)) (q (w 0x1eec2328758986b 0x30e602b8232986f 0xf261dc4270829 0x30e411b4c3d8736) (w 0xda44bb88389873 0x17cc2168ab4987f 0x8da55ac5f9173a 0x2e72620c1b90366)))) (q (q (q (w 0xe4c2fc4c438a6e 0xdd43d74393889a 0x17e46164c45888a 0x49c0a24c4788b2) (w 0x312443881449893 0xdce1b989f290e3 0x1be424f88f90b31 0x23e61f286530e46)) (q (w 0x1c24f9c57b0c3d 0x17341b7405380a6 0x312e06281149893 0x312a2e7c5cf06dd) (w 0x167a625ca7505da 0x10c430b459f841e 0x24e605e89388c2f 0x205a542c5ff1509))) (q (q (w 0x13344194817899a 0x29163008a449067 0x2432540c6311501 0x18ac456490d8c5a) (w 0x241e3168906915b 0x2002626c0e50dcd 0x3ec5e948018bfa 0x29c62618a7097a7)) (q (w 0x2c12529c39714a5 0x189c4a54b058c56 0xe3631c838c989f 0x2882605c6331815) (w 0x11fc1c94a218c7a 0x2b462fe8ad08727 0x2802533c00914cd 0x18b44534a018c72))))))) (q (q (q (q (q (q (w 0xa360ad828c914f 0x310a01ac16b0069 0xdd41b94c4382d2 0x1fee31987fa86e7) (w 0x1c8a4b2c62b12c9 0x18c445947238c72 0x267e31e899e9167 0x1b3a480c0251201)) (q (w 0x18dc4bd46cf8c56 0x23e626288f892f7 0x27b2538c62f14e1 0x13145c249ed8986) (w 0xe36262838c970b 0x2d6a511c6331445 0x2c59e4b5b8c62 0x271e31d89c6967b))) (q (q (w 0x1c8a01ac0090069 0x18c45034723898a 0x2e263188b88940f 0x1a7a366c6330d99) (w 0x18e447c469f8c7a 0xf9c03a83d691f3 0x22ca628c4c306ea 0x8044214c53866e)) (q (w 0x315e27784fe98ab 0x53c457c007115d 0x316e1f3874898b3 0x7b262ec3e70e65) (w 0x317e1198c390412 0x262630c3690b11 0x1402631c1ed00a2 0x3bc4b04c6586ea)))) (q (q (q (w 0x31a61dd83aa98cf 0x662635cc5f0b49 0x13d2636c2830012 0xdd43e44c6f83b6) (w 0x6440c3889c98e3 0x14f6630853c98e7 0x27ba630c11b15c9 0x155427a4c7580b6)) (q (w 0x142c51c853e98ef 0x1f2428b87d498f3 0x31f60428b7498f7 0x138a63fc0831049) (w 0xdac1b68425080a 0x32060c68af889c7 0x7a2641c17118ad 0x17e2ac855700be))) (q (q (w 0x149a0c0c66d0301 0x180c3144c85946e 0x2d840c7800c990f 0x322e041814c9913) (w 0x1cfa646c2a30be5 0x2ce41604c8f87d2 0x324e062813c9923 0x32562f982990585)) (q (w 0x325e2ac83bf0b15 0x144a64cc0f514c5 0x3bc5234bab9756 0x326e07c814c948f) (w 0x51264ec6270295 0x13344854c9f81a2 0x328e21384509943 0xafa652c1db0465))))) (q (q (q (q (w 0x10b45474ca7830e 0xc5c5f3831a951f 0xb0a5f3c00b016a 0x15442d24ca981da) (w 0x32b627989c09957 0x187a657c5ff1735 0x174c5594cb18b02 0x12cc48d4cb38b02)) (q (w 0x32de13c816e996b 0x1f4a65cc4270bad 0x198c34c4cbb8b7a 0x1dfe612877e8d33) (w 0x2a7a612c4ef1351 0x145c2f14cbd8862 0x18040f18b96997f 0x330e451890c9983))) (q (q (w 0xc7c18e833f196d 0xcec13c8316998b 0x62c65b82c2998f 0x17fc30d4cc98052) (w 0x333630085589997 0x1a6e34d89390c39 0x279a2c3c5871995 0x17fc2c34ccf975a)) (q (w 0x9401182c48b0f 0xe641cb85f899a3 0x335613c85d699a7 0x30e2091c123198d) (w 0x83c2ac4cc78416 0x197c0c04559992e 0x14f629e8b9c8303 0xb0266bc0f30585)))) (q (q (q (w 0x63465b4cd98322 0x22b266dc2c3058a 0x17e2456c62b0e3e 0x3e459f4cdd8da6) (w 0x299c0c88baa99bf 0xba40b74ce189ea 0xcf418d4ce385ca 0x11ec2744ce58bfe)) (q (w 0xb9c0c382c499cf 0x33ae0eb8b2699d3 0x33b62f986150b49 0x23a2677c27b0581) (w 0x14ac53048e98bfa 0x33ce27787ae99e3 0x33d6006819b1871 0x33de0b881c10465))) (q (q (w 0x1cc2492c9251339 0x1fda0aac15902aa 0x7b411a499d8c6a 0x33ee003802519f3) (w 0x1f1a5a7cb4f0cc9 0x16e267ec78b02f6 0x18b43124cff8152 0x88c0228b3a9a03)) (q (w 0x9141af4b3b844e 0x9c613882b49a07 0xbfc180804903a5 0xf361e6858a83a7) (w 0x162e0d1828f02cd 0x5b40468be70019 0xb0416180290546 0x12ea046c299053e)))))) (q (q (q (q (q (w 0x12ee09b813300d6 0x123c2fa894f0bf1 0xe6c048803c97cf 0x5340a480af021a) (w 0x2dca048c62701c2 0x1f0a5b9c057009a 0x89c409878702f6 0x1cbe318872e9a0b)) (q (w 0x275a683c1b504c5 0x30e45b049d785a2 0x342e0418b109a13 0x7da491c16d1245) (w 0x132c0a54d0d8322 0x344625086ae9a1f 0x1832510c2df1441 0x2742689c5bd09a6))) (q (q (w 0x16f43fd49d18662 0x345e5c6883e9a2b 0x241a598cb310291 0x95c0b744d589aa) (w 0x12843594d1984a6 0x11bc4c64d1b894a 0x34462528d10931b 0x34760ca80eb0589)) (q (w 0x88c11280130309 0x347e13e831a830b 0x60a690c1711689 0x310463c4d23802e) (w 0x34842854d258a16 0x178c30385969a43 0x21a608d88688c0f 0x616322866b0309)))) (q (q (q (w 0x201a693c0830295 0x79411a48078772 0x2be2695c8e51a53 0x163c2a54cef99de) (w 0x1bbc2a54d2d85fa 0x34c65ac8baa9a5f 0x194c38e8a4d12cd 0xd744c686471a36)) (q (w 0x293632986d1160a 0x2932699c11d128d 0x17ca526c6530d3a 0x62460f4d358a56) (w 0x15be330856e983f 0x198660182091739 0x5ba578caf10cc9 0x1c9269bc25904aa))) (q (q (w 0x12bc5fe47258a2a 0x13a469dc4e51a73 0x34fe1288b7c9a7b 0x3506070811b0289) (w 0x28626a1c52f1795 0x35162c0861f145e 0xe861d0839b0b51 0x19126a3c41b0b8d)) (q (w 0x29d42fc4d498cd6 0x352e177857f0a6e 0x29526a6c58102dd 0x12142724a558b76) (w 0x35462658d4f9492 0x2ff26a9c42f0279 0x355627284e7090e 0x33de5a28cf705fd))))) (q (q (q (q (w 0x20e26abc2730fe1 0x5ba6acc8450916 0x17f42cf4d5b85de 0x167e273861d0c42) (w 0x25fa6aec633197d 0x34d455a85f9085a 0x9145034d5f9806 0x19943538a689ac3)) (q (w 0x140c1c2852894d3 0xfdc4e24d6389fe 0xaac1114d658aee 0x18c4332867d0e5e) (w 0xf241b74d679712 0x13a46b4c5a71142 0x35b64e18a491ad7 0xaba53bc5bb14ed))) (q (q (w 0x1362169c2d302e6 0x72c47d4d6f88de 0xad40398c9e91f7 0x12cc48e4c9f844e) (w 0x16e26b8c4e709d2 0x13c46a3c5b51a8e 0x191432386670e1a 0x13c42e085b49ae7)) (q (w 0x88a36fc6df02ce 0x15d42d34d758386 0x35e61ff84e69aef 0x13926b4c42b1ad1) (w 0x26245ee45ed8bda 0x83c2ae4bdd828a 0x160c5364d7b8406 0x305a536c5a70b52)))) (q (q (q (w 0x35f65368c1787ee 0x29a26bfc1cb05fd 0x30e460049b7936e 0x30060c88b3f0582) (w 0x360660382991369 0x186a551c0731545 0x25ea6c1c29f0536 0x28bc5054d8595be)) (q (w 0x127c4b34d878b4e 0x362e32988149b13 0x34c26c6c0e30019 0xe742fa4d8f89ea) (w 0x364654185cb0a76 0x23f24d7c1bd135d 0x28742b948fd87fa 0x364e1d88572943b))) (q (q (w 0x365629683fd0b51 0x365e09e84350ba9 0x191c1d886f50ae5 0x351a60ecc1d0a9a) (w 0xf942cd4d998e1a 0x201628b88049b37 0x51408b89210609 0x204c111807302e2)) (q (w 0x15400643058396 0x23f647e8a1a9b3b 0xc1633e86510609 0x286e32386eb1ac5) (w 0x11646cfc9330b35 0x194c47c8da18df2 0x270c6b54da387ca 0x35c448e8d3a9ad7))))))))) (q (q (q (q (q (q (q (q (w 0x24742724da593b6 0x21126d3c4e707ea 0x230c6b84da987f6 0x299c0064dab895e) (w 0xbac5f34dad823a 0x330e66186a29b5f 0x16926d8c3fb105d 0x16f43b94ab5956a)) (q (w 0x36d603a82249b67 0xd426dbc2d10ec1 0x90c4734db98416 0x36f61f384dc9b77) (w 0x36fe10982090639 0x1fd63fa8bf509b5 0x26da6e0c43b0b6d 0x8dc3ba471f8e3e))) (q (q (w 0x1cc0b8821f136f 0x33742f9421f8476 0xb34126836099bb 0x370e11d8c42849b) (w 0x237a19cc6990671 0x14dc55a469986ea 0xa8c5344dc584be 0x371e53a85f494d3)) (q (w 0x300a6e4c4a90ecd 0x1f8a6e5c2130416 0x118c3a34dcd8486 0x2b526decdbd09b6) (w 0x2b526e7c77118ba 0x373c25487d518b6 0x14ac3c44ad59b7a 0xf943a24dbd8f0a)))) (q (q (q (w 0x14cc2884dcf87ce 0x374e23187b49ba3 0x3756329869d05ed 0x12526e6cdcd0ee9) (w 0x17d42f9842b073a 0x1cdc16787309baf 0x14dc12f85a89bb3 0x377612982349bb7)) (q (w 0xedc3a64ddf83ae 0x10b466a43b791b2 0x33562958d350bf2 0x1f8a6f0c3e70e79) (w 0xbb42fa4de3848a 0x362430f4de58b96 0x15ec53a4d898af6 0xdbc2bf861e9bcf))) (q (q (w 0x17e42e485351432 0x5ba6f4c6270bea 0x213a6f5c341067a 0x6b4530484f82f6) (w 0x179447884da9bdb 0x1a8435287e70dae 0xb9c171816e9bdf 0x2a1a6f9c2c31be3)) (q (w 0x2a1e313816d0412 0x5ec6fac3750ff1 0x14dc12f85a49bef 0x189c1a08a4e9bf3) (w 0x37ee1f287f6949f 0x189c658c3411961 0x37fe6a58df89bfb 0x118c1f388351b75))))) (q (q (q (q (w 0x20d63da87810e7a 0x38063a382d10e6d 0x380e1af835d0486 0x189c3f988f112cd) (w 0x97c4bc84de9c0b 0x268e12289a29c0f 0x332704c62713cd 0x2252705c0af086a)) (q (w 0x189c6df4e0d886a 0x383e1e184029b7f 0x38463b783370fa5 0x289e313833b144d) (w 0x384e2d383f70979 0x166c28a8adb02dd 0x9141af86a31146 0x128c35946a387ca))) (q (q (w 0x10c470944a3894e 0x189c55985811bfa 0x1a1440c44a784ba 0xcdc45646858452) (w 0x97c44d82c495b7 0x32dc6f9489b85ce 0x89400782269bfb 0x1a9c33e8323049a)) (q (w 0x19943f187f70cae 0x1c9a007c2430e5a 0x2ae45e5424d88b6 0x2ab622c8aac8e4f) (w 0x2b862518ae106b9 0x194c4b383e10d3a 0xb241624e138fee 0x3856113836102e2)))) (q (q (q (w 0x385e16482671951 0x381270cc52b0bf1 0x2bec0b74e1b8592 0x13446cf4afb8c4e) (w 0x379457d4d9f88b2 0x1ac04a4afb95ba 0xd744078e109c3b 0x42c21788949c23)) (q (w 0x32dc6724e1f8226 0x14dc3e24e2182de 0x5c40bd81bf0a66 0x389623189649c47) (w 0x5ba713c9d11a35 0x7c70f4e298532 0x272607589c9058a 0x340188e1d1895))) (q (q (w 0xe462485f49c3b 0x1ac624cc4b14ea 0x312e06282ed0266 0xd1462484b90c39) (w 0x38ae31382ed0b96 0x17e2716c5c90be9 0x38be53a836f0a6a 0x452718c5370bf1)) (q (w 0x4d401b806b14ea 0x5ba719c0c302de 0x3140854e358a72 0x17d471a8aba9c6f) (w 0xbac53a8de50bf2 0x5bc00f8e369c6b 0x7e0758993058a 0x18f43138def06c1)))))) (q (q (q (q (q (w 0x1dee3bd87cc9bdf 0x129e3138d45094d 0x8a254dc2e71535 0x9144eb467b8cf6) (w 0x18ec6f14d458c6e 0x38de2bc82169bc7 0x38e60de81af0a15 0xb3416580db118d)) (q (w 0x38f61f287da9c77 0x47c5228b690289 0x14ac5398aa8948b 0x38f43d98df70f5e) (w 0x2aa63cf87b109ea 0x1d9c71ec15b1111 0x1edc5548a451c7f 0x1cc31e87910f02))) (q (q (w 0x390601b810a9553 0xc6c06882670d51 0xa343b3811f028a 0x1edc3da82d108c6) (w 0x189c3cf87910f02 0xb44712428d8c7a 0x1cc554828c9c4b 0xc7408f8e3e851b)) (q (w 0x199433e82250382 0x18f431387910f6e 0x38ea146c775051a 0x99c15a82af01ba) (w 0x189c5a781c10632 0xeaa554c6650d12 0xc742af83bf024e 0x2d3c28181c109da)))) (q (q (q (w 0x1b94313817b06ea 0x366c3d94e3b8c4a 0x13d428585150a56 0x1be40b8817b0f5e) (w 0x1e7c31e86531552 0x362453a4aa98f62 0x38ec3d78afb08b2 0x189c5914afb8c4e)) (q (w 0x1d9c0ad8afa9647 0x1cc31e8aa9148a 0xf3c26c4afb8f3e 0x1b2c36b849f088a) (w 0xac402886870272 0x51413380d116d2 0x1d9c08f831b063a 0x118c1688def02b6))) (q (q (w 0x189c3cf8afb0f6a 0xf3e03987750c7a 0x1a1e6068de71bc9 0x21cc0b782ef0069) (w 0xa0418c831b03be 0xd63138bf1148a 0x2c41778e410111 0xa040f3816f0012)) (q (w 0x50c18d831d149e 0x2aa434380350282 0x15440f540358c4e 0x142c66588211312) (w 0xac428a85bb01a2 0x192c3d785e70bca 0x19e40b8817b0fce 0x99c0e082250d0a))))) (q (q (q (q (w 0x1cf408f831b063a 0x37bc0ad81630ece 0xd43da846305a2 0x189c3c083cf0f3e) (w 0x1cca01ac7750c7a 0x12f21e7c15b02c6 0x379454283c90912 0xc74704811f181a)) (q (w 0x28644f944bd8c4e 0x1246248862714ea 0xd614680350f21 0xa3608f89c910e5) (w 0x5c45a781c1063a 0x18f431380e7058a 0x23ac0a2467985d6 0x1eaa342c627063a))) (q (q (w 0x1f52343c7651c7a 0x56c71e896708c6 0x18f408f8be10ece 0x199433e86849043) (w 0x208434348eb81ce 0x19e431e88eb023e 0x19e633c87748d0f 0x118c0ad8e1b1391)) (q (w 0x18f43da8767001a 0x47c09281270f3e 0x18f4332867d0d0a 0x1dd4343867901ce) (w 0x187201ac0350f22 0x189c24f84d314ae 0x1a161f08d6e8cf3 0x136201ac4cd0069)))) (q (q (q (w 0x1c4433c85e712f2 0x1cb43298e050dae 0xb44410c4630d0f 0x27ce1778e3091d7) (w 0x1eca4dec5771379 0x261c52e4a45848a 0x16a42d283db0ac2 0x18f4329871d0476)) (q (w 0x293e0bd8c64930f 0x2e741048a870631 0x1eba52bc6270b4a 0x2a1e28a8a85949e) (w 0x310c27a8cf114ae 0x8ec31e86250dca 0x2aa6522879f0f02 0x37fc6fb8cf10f5d))) (q (q (w 0x1e0427a87b10e7a 0x18f455487b30f3e 0x1e443ba8243048a 0x118c2f34aa9806a) (w 0x1ed457dc63d05a2 0x1c4411d8a570a2a 0x1e7c522863d0ca6 0x47c6df4a578f02)) (q (w 0x16ec3b78ccb0b0e 0x118c70285e502b6 0x1e243e887a705a2 0x161e31e86530e22) (w 0x432475c63d11d5 0x1ed26b7c42b0866 0x161c3c0879f11d6 0x1dd452b82450476))))))) (q (q (q (q (q (q (w 0x161e01a8aa90f22 0x23846e484351035 0x2a1240dc9870be2 0xdbc40d85150a56) (w 0x1cf44de8a7514f6 0x1b9411d82430f6e 0x1e04522863d0c4a 0x38943da481b8f3e)) (q (w 0x295e3db87810f3e 0x161c3ba80351036 0x14dc606816e9037 0x77c3d98bcb0aea) (w 0x142c3e244bd897a 0x154440c817102f6 0x47c18d831d04ce 0x2bec665876f0a2a))) (q (q (w 0x1a2438885bb02b6 0x199432987f31c0a 0x118c168863d0c4e 0x303603f81449553) (w 0x1e243e88aa90f4d 0x12f611d8245097a 0x35dc2ba83991415 0x206c25e8aa99796)) (q (w 0xd411d87750c4e 0x293225ec7910b0e 0x161e31e835906a6 0x51240dc46312ca) (w 0x6644e48cd1023e 0x310c16182c519aa 0x1ed24e4c0e705d6 0x1e7c40dc7b71036)))) (q (q (q (w 0x36260398228949b 0x5140b8867d0382 0xa341628665063a 0x39c31e862705d6) (w 0x8fc11e8a4c851b 0x10d4087428d851a 0xbac53a8e2f0bea 0xd41468790949b)) (q (w 0x38d2146c4bd0eea 0x36fe39e84a710fe 0x226a6e4c87f1499 0x1a1c6fe835915be) (w 0x1cf43da84a708c6 0x8ec6df823b0c7a 0x2f72343c0e70486 0x264c13f800d024e))) (q (q (w 0x1cec2538dfd1be6 0x90c11d868701ce 0x12f41468a450f22 0xd62668775006a) (w 0x194c6f1871d09a9 0xea2146c63d0fb6 0x15ac1b986470d6e 0x166c16682cb0ada)) (q (w 0x1be4538835b1346 0x194c35e86d70d4e 0xa3431e872d0cca 0xc842ec87b307ca) (w 0x24c464f428d8f02 0x1a2433e8627169e 0xa343db43738cca 0x1f64719800c851b))))) (q (q (q (q (w 0x24c04e807b00fe 0x29d4035803705de 0x1e7c14687748753 0x388a146c775148a) (w 0xdcc0b7803704be 0xdce08f833f0676 0x16343c087670e7a 0x12f6527876a894f)) (q (w 0x129a26ac33b02dd 0x1a9c0b1835b0592 0x18f433287e31c7a 0xb241b944a78642) (w 0x58c1ad87730e92 0x19943f186a702b6 0xc8431e84a70f1a 0x58c6e643738b1a))) (q (q (w 0x14dc55a825f0e7a 0x129e31e816f05de 0x1d921b9c3730ee9 0x56c343c761097a) (w 0x1694601871f0a2a 0xc8419f821317c2 0x1ade31e86250dca 0x1adc190833b094d)) (q (w 0x14ac34346b78476 0x1c7c4c3815b0a2a 0x189437286b717c2 0x303a343c3210c7a) (w 0x2f843b985a702b6 0x1ade31e833f0426 0xcec0b783a913e5 0x56c53443a9823e)))) (q (q (q (w 0xea45f0877306a2 0x18f434387490d6e 0xdcc121823b0642 0x1dc2146c28d0eea) (w 0x2dac3c043739b6e 0x1994353835a8753 0x1dc423187648d0f 0xf6c52e815b09b2)) (q (w 0x1b5c19f82130b4e 0x295a35bc63d0e5a 0xa363c88035051a 0x1a923b2c15b0fc5) (w 0x56c1af86a3155a 0x18f43d9876707ca 0xd0c190833d0682 0x1ed40ad8d448d47))) (q (q (w 0x24c63c087b30ece 0x24c2534c3730d0d 0x1cf2351c3430d46 0x37ac6ff89f317ae) (w 0x56c1af86a50dae 0xd0c190863d0ece 0x27ce31e8a689263 0x20d42318e0715f5)) (q (w 0x18f43c087b51bd6 0x18f43b289f2906b 0x1a8c49883430642 0xbbc67646a38eea) (w 0x1d9611d816f0a6e 0x1a943f386d71069 0xea40ad835d0d42 0xd0c190863d0ece)))))) (q (q (q (q (q (w 0x1a8c52287650f3e 0x1a8e3ba833d0682 0xf943298da10e45 0xd435187908ecb) (w 0x32146c4cd051a 0x32351c7791312 0x272466a84f311ca 0x19f4113823b0d46)) (q (w 0x514332807319a2 0xb0c162830902e2 0x189c175889f01ce 0xa3401a87750c7a) (w 0x39c19f8dfc906b 0x199403988509263 0xb141848171028a 0xb2434343098586))) (q (q (w 0x39c190863d0612 0x56c23181fc8613 0x1f4c3d387d10b0e 0x8f4122863d0ede) (w 0x1adc6fe41fd847e 0x39c4988be103fa 0x239459141fd8476 0x13cc0a286a3173a)) (q (w 0x336c08f83070366 0xd446f9889f058a 0x5ac0b482e71326 0x39c184823b03fa) (w 0xd43ba8627106a 0x6c470f41fd851a 0x5bc6f982e7058a 0xcf41a1834101ce)))) (q (q (q (w 0x1e44146803503fa 0x31c0874035899a 0x56c4ef41b18912 0x1be45358d9e83fb) (w 0x194c52e87f70d4e 0xa3631e83e50cca 0x175a183c72f0f6d 0x29d4035813d018a)) (q (w 0x14542f985f9085a 0x1d942cd849f0e7a 0x194c37c82c907ca 0xa3614681630c7a) (w 0xc1a184c2ed1ab5 0x29d2146c035051a 0xc1e2fa856f075a 0x1ec4034825d1c6d))) (q (q (w 0x7040e587b30e7a 0xd465038d6702c6 0x1d2462d8075001d 0x4fc099400f8c7a) (w 0x9746be80c70362 0x58c007458780d2 0x1f4c2c3800f8e92 0xd4616480ff06a2)) (q (w 0x72c0e185bb060d 0x47408d8e1c860f 0x312462583f70282 0x1ecc39e84a70d0f) (w 0xd41948a0702c6 0x3714343816e894f 0x129c3e9800f0d0f 0xd407f82c906a2))))) (q (q (q (q (w 0x1a1a1a8c28d0eea 0xc400644a78b0e 0x4fc08e811b021a 0x35f424480c70266) (w 0x5bc034825d018f 0x129c17682ef0913 0xd4439787d3001e 0xa343ba803501fe)) (q (w 0xf843fb400f8f02 0x90c39e428d88c2 0x1ac0a0809886a3 0x5bc6248c4b07ee) (w 0x1ecc1a885871b8a 0x31a035c2450476 0x1ecc1a8816f00d2 0x8ec03582ed05de))) (q (q (w 0x3e3ba800f048a 0xb341658765060d 0x1d846b3860d0c1e 0xd6c0ad82c90ee6) (w 0x1c7433286a706be 0x1ae31e88870ca6 0x261c60185150979 0x15840ad87610ede)) (q (w 0x194c38e860f0e3e 0x8ec31e86250dca 0x2f8403587b7048a 0x1e7c3ba800f110e) (w 0x7f2007ca57006a 0x370446b406b8c7a 0x158430d85bb04e6 0x1d944d188f90592)))) (q (q (q (w 0x1be433286890c4e 0x18f439487050ca6 0x2974146824c818f 0xb341aa864712ce) (w 0x38ac24441fd8c7a 0xd840b1873d1bfe 0x1a9c06387b303fa 0xc8c192863d0cca)) (q (w 0x16046a5816e818f 0x172c2b089a30f66 0x31c24f861d0c3e 0x18f432986f90c4e) (w 0x2d3c17e82ae818f 0x5ba0fec6650d12 0x1ecc6ff8e2b0b0e 0x134c47c424d8e7a))) (q (q (w 0x58c164824d0eca 0x189c06387e306b6 0x1d9c31e86650d4e 0x1dd401a878100d6) (w 0x2acc2e48d7c818f 0x21fc53a8de502de 0x189c39e87b31bfe 0x31c11d82450486)) (q (w 0x31e007879f0eea 0x9363138dd311f1 0x5ec0b986850a49 0x7f433c83250646) (w 0xea457d89d706b6 0x1a9c39686d70f6a 0x18f432987110cca 0x1eca0fec781049a)))))))) (q (q (q (q (q (q (q (w 0x91411d87b511d6 0x3c06381fd0f02 0x3e01a879f0eea 0x2812063c0730131) (w 0x15842bb860b14ea 0x3468e84f283fb 0x221c3e7811d1646 0x45c52387f10652)) (q (w 0x89c0e08073028a 0xb140b88305169e 0xbac07382c304ce 0x1d22126c6650cfa) (w 0xca444387d3094e 0x17e44bf8ab4851b 0x1ecc5268ab906da 0x1fc408b8145004a))) (q (q (w 0x39c16282c304ce 0x914121828d05d6 0x18f4175824d0476 0x93600780350eea) (w 0x1fc2146c3290f6d 0x5c413382271546 0xd6c16482c50586 0x1a9c073828d060f)) (q (w 0xa3631e86650cfa 0x122611e823f1035 0x1e7c3ba824d051a 0x37a2126c00f006a) (w 0xbac3b387b10922 0x1ac1828da30f66 0x18f433282eb0c4e 0x372439e428d81ce)))) (q (q (q (w 0x129e6e487428923 0x8ec12184911489 0xc1a146c0e7051a 0xc1e332867d0d4e) (w 0x12462f2835512cd 0x12f630f85bb093e 0x1ed43d9846311f1 0x20fa2c3c62709a7)) (q (w 0x89c03981451a82 0x39c162801f02e2 0x160425e401f9be2 0x1db4231801f1566) (w 0x199433e86270f9a 0x7e31e86530e22 0x12f627685bb13f9 0x5bc0b1825d0e8d))) (q (q (w 0xb2417382e306c2 0x270451784bd0586 0x189c3b884b91432 0x12e62ba80e70c7a) (w 0x127c25c84630921 0x15d430d861f0b76 0xc141838587003e 0x1a9c073862700d6)) (q (w 0x1c1432987110cca 0x1ed200fc63d0e52 0x8ec31e83531042 0x5140b88d888923) (w 0x2bc41338117058e 0x199433e81cb11f6 0x12e455487b08973 0x7c11d8a450922))))) (q (q (q (q (w 0xa34073863d0c4e 0x1e7c3ba800f049a 0x84c5ce400f806a 0x2a3c2fc401f8b4a) (w 0xf942cd85150be6 0xd6c16486530df2 0x18f433286a70642 0x1f2c0e58d66849b)) (q (w 0x93612687890fa6 0xe8c1dd80c71709 0xd2c037820b114a 0x17cc2fc82a314ea) (w 0xf942cd873d0a2a 0x1cb435e834d0c4e 0x9343d986530df2 0xb243f1816305f6))) (q (q (w 0x1994353832106b6 0x190c347406f8c7a 0x29c15581a305c2 0x2d3c03b8079050e) (w 0x72c40988fb15e2 0x2a1a03cc6650cfa 0x1cf41fb85a3138a 0x1f8c0b186250dca)) (q (w 0x13b450440a78c7a 0x168c02f85151b7a 0x1cdc4de83f70416 0xbec3138577014e) (w 0x1f8c0b186250dca 0xc842c687b10c7a 0xd2c1088134814f 0x173421a8431027e)))) (q (q (q (w 0x29d471785f50362 0xb240378079014e 0xd3419080ff06b6 0x18f433286a705f6) (w 0x9cc47d406f8bb2 0x23ec1398780814f 0x32b2063c63d0f62 0x6c631381fd1806)) (q (w 0x27043d784ed0d31 0xbb41a582131b96 0x1edc39e89bd0362 0x194c38e83210c4e) (w 0x8ec12186250dca 0x31c3c0863d05f6 0x1e7c190806f148a 0xef409a406f8eea))) (q (q (w 0x262445280c30756 0x300c3bc87cb0d46 0x8440a280250332 0xd2c08b81690426) (w 0x91413382950fe2 0x12e416282c30476 0x1bc07382eb060e 0xd34190863d0c4e)) (q (w 0xc1a037c77505f6 0x1bc52b80e70912 0xd43cf87750c7a 0x384a037c00f0642) (w 0x371a063c63d02b6 0x18620d8c6150af6 0x1ecc3b2849f14ee 0x1ca438286270f02)))))) (q (q (q (q (q (w 0xbec313805f09da 0x7f46fc873c83fb 0x6c41a3834502de 0xb2403c87b10ece) (w 0x1f8c353816306b6 0x18f407f866500d6 0x1e62ec83210eea 0x1e40d8c0e7060d)) (q (w 0x1e619087750c7a 0x1ecc2bf83091b8d 0x1e220fec2130c2a 0x1e02053c7cb014e) (w 0x16946018515150a 0x8ec19081fd014e 0x32b2053c6250dca 0x90c3138741137a))) (q (q (w 0x7f62ba823b1806 0xdd45bd821f0a01 0x35dc28a83db03fa 0x9143d9823b1796) (w 0x1894372872d0d7a 0x29e31e8245014e 0x1eca0fec4a70f95 0x51401281fd0e4e)) (q (w 0x8ec25c87f1022e 0x99c1628243048a 0x29c17580e70586 0xc843cf863d00f2) (w 0x9cc5a940798eea 0x1a243c083a9014f 0xc8431e86650ca2 0x84657187f683fb)))) (q (q (q (w 0x42c1fe842f0925 0xb9c01b889b1536 0x1db41a3834502de 0x1f343a18463018e) (w 0x118c10840378642 0x1ed431e86530e22 0x2f2c6bb851507b6 0x12e43d9823b006e)) (q (w 0xc8431e81fd01ce 0x8fc121823d048a 0x1bc03c87750f3e 0xea201bc035001e) (w 0x1994353835b0362 0x1e401b83210c7a 0xd43ba800f00de 0x30c099400f899a))) (q (q (w 0x3e00787ac806b 0x271201bc4090d55 0x80c0b7406f8afe 0x315a063c1b900f3) (w 0x32fc3cd41b182f6 0x1f320fec7950f32 0x1f2a108c79b0396 0x187210fc7990396)) (q (w 0x11c43cd424d9bae 0xa36172867e850f 0x5543a5815f0e65 0x1d7c23887d482ab) (w 0xc2626787f4860f 0x1eaa143c2870e9d 0x1f921a5c75f08ca 0x133c26d84dd07ca))))) (q (q (q (q (w 0xe8e2328756869b 0x4cc09c84330195 0x17e2ba805e8273 0xb1422b802d1215) (w 0x1cf45df8bd48753 0x12464b287d28913 0x129e6d987130ed5 0x1c6c531802d1691)) (q (w 0x320225cc45108aa 0x12443e844bd82d6 0x161e32988ba8af7 0x114422b83910939) (w 0x185628b8586893b 0x18f64778ca30ba9 0x256233cc52f1739 0x2582342c02b0892))) (q (q (w 0x200c5be468781c6 0x26d457c4247848e 0x1a8e01681988d1f 0x1aae4d38c6d15f1) (w 0x1c8235bc3f11219 0x11943d347138ac6 0x241c3d9471f8eb6 0x30dc3d24727865a)) (q (w 0x1d3c232878e8e5f 0x7a647681e88ecb 0x1f96006819516c1 0x326a3fac0f50dcd) (w 0x154044480397be 0x2641cd803e9037 0x206c0a640938126 0x1d1a40dc0f90292)))) (q (q (q (w 0x8541e6482180ea 0x20d61528e0a879b 0x20ba007c4c1001d 0x131c5bd482f8996) (w 0x21462658d78907f 0x325243fc63b1a7d 0x18ec407489b85ca 0x1316262898c901f)) (q (w 0x17a45dc6331811 0x1334401405f8bfa 0x23ae2ff8a3a9007 0x138a476c16d1965) (w 0x2404844e38846 0x1b5631a86d48123 0x33d2263c4c71bed 0x130c56a48f982d2))) (q (q (w 0x131631a84c48987 0x268a498c3971511 0x18dc6dd49618c76 0x261e31b89d692ff) (w 0x35f23edc62d0fb5 0xf9c41f498d84ba 0xbe1b5802e9327 0x5ba4d1c8bb0f65)) (q (w 0x16042d349bd8412 0x275e6cb86209393 0x242a4efcc510f89 0x324f9c90918b2) (w 0x53402a892b19a2 0x1eea4fec0f90292 0x1ae441f4a058ac6 0x24ac3f24a3b8b36))))))) (q (q (q (q (q (q (w 0x295e699800c949b 0x1262534c267062d 0x1014535c4e91386 0x259463d4a7792a2) (w 0x354c2724a858b0e 0x2fd445644af895e 0x2922544c7bf0f82 0x2a6e2728a8f890e)) (q (w 0x20fa551c0731049 0x1f1c4108aa987d2 0x240c4c14aad8e8e 0x9fc006490389d2) (w 0x124654284909307 0x1e4a542c19118f1 0x1d5a3c7c78f08c6 0x2272559c7a308d6))) (q (q (w 0xe8401e453d8a7a 0x13a461e81148743 0x1f0423187aa956b 0x1056271841495ab) (w 0x742271c0f90585 0x2ef43b4404b8096 0x1ebc4d187b483a3 0x195632a82329347)) (q (w 0x1f443d384630f79 0x2b8e3c7879a95bf 0x2bc61b88171111d 0xdc42dc8b6f0a05) (w 0x2d4e2288455080e 0x5ba5b7c27f19ad 0x34543ca4b7b83ae 0x30e25c2c79d0f32)))) (q (q (q (w 0xf9441f4bbd830e 0x1d4c16f849097af 0x30260928ae497bb 0x303e04281270295) (w 0x2e8c42ec85d0295 0x5843a74c099812 0x9fc0798940986f 0x2f765df8bdc987b)) (q (w 0x1ebc3a982df0c29 0x39c5d1814c9893 0x227c49f8a8c9897 0x227c5ed800c913f) (w 0x1f8a44fcbdd01ce 0x346c68889d11616 0x21ac625493f92ce 0x53244fc89f17ba))) (q (q (w 0x39c63081491b3a 0x2f6e122806b094e 0xc0e18181171751 0x129425086f70386) (w 0x32ec194860d0bc2 0xb645ed87d30f8a 0x1dd45ee8b850922 0x1944329871d0e22)) (q (w 0x12e25edc89f0cca 0x1164231879f01da 0x12e644f8bdd17b6 0x281c2de85910c15) (w 0x1f8a2c8c7c90652 0x1acc0b38acb064a 0x16443fd84210d5e 0xb7416c83eb07da))))) (q (q (q (q (w 0x12444ce89670e3a 0x318462545918ca6 0x1644388815b094e 0x227c25c8b850ca6) (w 0x7e418144a797ba 0x12842f0860b0dee 0x1c7432882d9094a 0x199424888ad0e22)) (q (w 0xca465d87c50ca6 0x227c5c284a70fa6 0x385c2db430397ba 0x129442141fd83fa) (w 0x292c194824b0c1a 0x2c142de81fd140e 0x1144203846f08da 0x118c3cf80ed08b2))) (q (q (w 0x194c38e87110d3a 0x298a0fec98f0e06 0x344a248c2c7017e 0x1f243ca81fd0652) (w 0x1ca438e86e3111e 0x5c422a83710ca6 0x3b422c84510922 0xc0c5ee84630f3e)) (q (w 0x38820fec7b3113e 0xc0e2ff831d0682 0x3882253c07b029d 0xc6a181c30303ba) (w 0x30b462444b99306 0x39c26780f90b23 0x373c39a8d8a8b6f 0x315244fc14f00f6)))) (q (q (q (w 0x302c1f582dd05b2 0x1a7437c8815101e 0x292e12286531bc6 0x1cc22dbc5b7113d) (w 0x58c0b08ba9128e 0x16fc3fd45b78b6e 0x20141f68a4b08da 0x2b94006489f848a)) (q (w 0x227c3d745b78b6e 0x11443cf489f8eea 0x32525c45908c6 0x39c3a54b85816a) (w 0x5840ad814d023a 0x16dc02a889f17b7 0x9141f2880497bb 0x3408d876a9817))) (q (q (w 0x1dd45ee815b1816 0x16de3d985b7113e 0x53c40b80e70b21 0x16462db84cf010a) (w 0x191c3f182011175 0xb6421086b31596 0x1be430a87fb05ba 0x326c3cf489f8ca6)) (q (w 0x2f7602a8dfb08c6 0x259c1f583ed113d 0x2f742c8489f933a 0x5bc1648ca68b23) (w 0x3394190834106ba 0x1d4413f84b91b1a 0x325eec5ff001a 0xc841ae82c916de)))))) (q (q (q (q (q (w 0x118c2388bdd0972 0x17fc329869d113e 0x92c1f68ae096df 0x1f8c4ce89670d3a) (w 0xb9c65443ed8ca6 0xfb423187e10f46 0xd040b7876b033e 0x12e467283210686)) (q (w 0x17fc5b7800d04fe 0x2bc424843ed899e 0x340798a4b08aa 0x227c22c84630f3e) (w 0xfb43d787290dc6 0x7f62c885b703fa 0xfb60f1827f063d 0x2f405a8a4b1bf5))) (q (q (w 0x7f62c881fd001a 0x16dc57288670019 0x56c0b0874a8b23 0x1f860058c4b023a) (w 0x42a2afc5fd0abd 0x55444fc10f11a2 0xafc0a681870106 0x2ec05a80af18c2)) (q (w 0x118c30a82c9001a 0x16dc0fe85910fc2 0x2f463089f282ab 0x1e7c468c9d5001a) (w 0x56c630876a93e7 0x30244f98155001a 0x16dc0fe85910fc2 0xc9437b41558f66)))) (q (q (q (w 0xb7c51082d70b0e 0x1ed20fec6530d3a 0x27ec622415582aa 0x1e7c231872d0d96) (w 0x3e45dd89088b23 0x16462c8800b102e 0x2b6a03ec07d1621 0x16de3db876717ea)) (q (w 0x323f0cc3d0019 0x24fa1f6c60107da 0x2c142f082dd0a3a 0x1ca43f385bd12ca) (w 0x2462484c6530d3a 0x23ac2ba8a0d06d6 0xf6c48487b70bfe 0x118c4b3899d093e))) (q (q (w 0x5543ba87e10f3e 0x164400687af04fe 0x16d428e82768fc3 0x16f458284a10bc2) (w 0xb9c07182be84ef 0x25ec0b78753030e 0x9dc3db8bb719ca 0x259c4ce89bb07b6)) (q (w 0x9fc04f82fb0552 0x1ca438287e709de 0x263c37686530d3a 0x36345a942778f5e) (w 0x11642318bbf0f3e 0x1ca4371870504ee 0x1f841f687b109de 0x164400687af02aa))))) (q (q (q (q (w 0xfb607c8b4884ef 0x209a28ecbbb1215 0x127c1ed8ac712e2 0x1ca44b3899d0fce) (w 0x1f8612c8bbc8b23 0xa0c14c82950c41 0x168c28a8a089233 0x13bc2a585610f5e)) (q (w 0x1b8c37683db0396 0x1ca44c787f70f62 0x1ebc48487b70b22 0x1bda484c4630f22) (w 0x2c142f0860b03fe 0x12842de8329140e 0x194c38e87110d3a 0x12863fb89670766))) (q (q (w 0x13fc1f786af0b15 0x1f437b873d0b0e 0x10242a581c1038e 0x24642dc85b50ac2) (w 0x1c14371846304ce 0x1e444c786ed0e52 0x5c46fa407d89de 0xb8c03e80e7057e)) (q (w 0x5bc3d88753050a 0x1edc5db859112f6 0x127c1d983db0942 0x259c3fb869d0e22) (w 0x118c3c887af0ca6 0x24243ba800d0fc2 0x8ca03ec1550f3e 0xb0a1f7c259030e)))) (q (q (q (w 0xfbc0b7827b05c6 0x25ec0f6875301c6 0xf6c3db8bb70b22 0x1fdc250869d0e22) (w 0x118c3c887af0ca6 0x1dd403e800b0f3e 0x9dc0aa879f1212 0x162e38d890a89ff)) (q (w 0x210a1f6c3ed01e6 0x11b423784a505ba 0x22b41ae860b03fe 0xca450384a1160a) (w 0x194c38e869d0b7a 0x1646076851c8943 0x16443a98bbf1b09 0x554329869d0e22))) (q (q (w 0x23240fe87528b23 0x259c16482e31376 0x2d4c13d84590586 0x1ec41f784ef02de) (w 0x1edc5db8a9303da 0x1c4437187050dda 0x194c394898f0942 0x3cc00587910f5e)) (q (w 0x55427f83ed0b22 0x1a7452d41fd84ee 0x81402f42778ca6 0x233416243ed91d2) (w 0x2fe05f89aa8943 0x44227fc2991631 0x16da2c8c391072a 0x7f417d84cf107a)))))))))) (q (q (q (q (q (w 0x16de07c851c85f7 0xc26006811b0611 0x16dc17d800b00f9 0x7f418482fb8016) (w 0x292c05e800c8613 0x7f417d8309170a 0xc2643981fc85f7 0x1e7a03ec5b700fa)) (q (w 0x342c6f045b79212 0x16dc3ba8bb703da 0x2c46845b78fee 0x2c17d81550b6e) (w 0x1f405a80bd1496 0xbec549830903fa 0x58c0b0873080fb 0x34073894703fb))) (q (q (w 0xbee03e8ae50292 0x1d9a184c05517b5 0x250c00645b782b6 0xbec03e830913aa) (w 0x53404183ce8bc3 0xc2400680b50236 0x1ed42f0807d05f6 0xde206803680fb)) (q (w 0x2dea17dc45908a1 0xc2611b8239036a 0x178642480fb122d 0x178437bc0091299) (w 0x178642480fb0982 0x188c28b82df0c99 0x4ee065813a8e37 0x2b923f0c27f11d5)))) (q (q (q (w 0x3e4485851d017a 0x20f62f084c11092 0x7a2464c92911b5 0x321c481855b0406) (w 0x6340c8895f1202 0x115c006892d11fe 0x2b3c42283c90796 0x11e448d893900aa)) (q (w 0x13a40a4814d08fa 0x3e42f088db0982 0x7a6464883d1092 0x5341e5c0bd1b39) (w 0x2db43f448cd8292 0xf1450f47e9866e 0x32468c47b1236 0x206c02a8191125a))) (q (q (w 0x11cc5fe8149029a 0x7a42f088db0982 0x23320f4c83d01f2 0x7a422885e10982) (w 0x7a642480f90982 0x206a2f0c9af0979 0x32f449d481b9006 0x2336139879c907b)) (q (w 0x1cc23f4c7e90f6d 0x3dc373490182ae 0x1fa60a987e88dcf 0x1ec2481c1e90f01) (w 0x1d9a484c7b30ac6 0x211448d84b30fd2 0x1d4c3da82d508b2 0x232448188db08fa))))) (q (q (q (q (w 0x232613588188fd3 0x13a2481c0e91915 0x212446d84c10fd2 0x54c0ae87328fd3) (w 0x2406480874a922f 0x24663a2815d0eb5 0x1fa44248479126d 0x94438d47e991b6)) (q (w 0x241e19b89068e37 0x1e22494c87f0e85 0x29ca49bc73710fe 0x6b462149398a56) (w 0x33c4295850b127f 0x13a423d88489287 0x1fa63f488db0982 0x18a443381270c05))) (q (q (w 0x148c078800d108a 0x2124492836f084a 0xf0c26088db09c2 0x2db4629494d8fd2) (w 0x127c1ff873d02a2 0x2c243b388450f6e 0x1e0450b875305aa 0xdbc21287b503d2)) (q (w 0xf0c46d84e11092 0x229c3c841518fd2 0x1ecc4e68117024e 0x127c3d88151080a) (w 0x2c243b388450f6e 0x109429180f1001a 0x1384424892506de 0x1fa41e184c111b6)))) (q (q (q (w 0x1304529894d0eea 0x1c6a0a8c7e91092 0x343a38dc7e907b6 0x21643938791024e) (w 0x242403d85950df6 0x145400684050f66 0x26fc2f880f11366 0x1d9c21284310a46)) (q (w 0x2c241b789250f6e 0xf6c31184c1108a 0x236c270849f0f62 0x21240a887e90786) (w 0x21243f484c114a6 0x212452888da82a3 0x94466187ec8b2b 0x236a37dc7e907b6))) (q (q (w 0x1bec39e47158e2a 0xb5438a847317fa 0x1e0442487e911b6 0x1bdc1e546fb83d2) (w 0x3a450b88330292 0x1bec3a983cb88fa 0x212446d84c10f6e 0x5442ca87b30f6a)) (w 0x6fb8f62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224851335921670),(7,123160269013145),(15,9298244509318241558704),(23,123159598211216),(26,6936682921528952774796),(27,3210107309380807507974),(37,22669499174299319677575208),(41,918845935957803149),(47,76473450479738993033724076),(53,436900844861259805),(55,9335174030110903369933),(60,98967926169768),(62,614087780911355058662230728798),(70,9039909001651203514542),(72,9261238417431947583635),(73,53198934853679317580349574),(83,777520038636113978410867761199),(85,13652112894997371207764),(92,999917878962192582),(95,116010826260627),(99,128105185681579),(145,6899906541816393212043),(150,386576056749472643801173466243810168381466),(151,86322065784966),(156,56826155056903920744022156),(157,4462655056206179551408873255616652),(163,122056126677007),(168,15705284703),(170,5030631862445897054113182163673182),(179,222104838832168),(190,31131758528153741401669642),(192,16322417233370934451429382),(194,6125540256393235927987932551790632),(210,891425031574052344718489616454),(216,13208350699117684908079),(232,9150593952648576835612),(233,777516413555760094553181634604),(244,1499231),(251,130303873360038),(254,83572548182049),(264,9150639005135377129515),(271,8855491099955487432747),(288,13577348635934796931113),(291,4722875446808451342353),(294,5132068675008150598438717417259160),(312,11437247068317056942099),(315,5132068666239158297670816255901728),(323,9150422813660022513722),(326,1139547609419407541),(361,11437526291494759424041),(363,11806492700365566509081),(378,136351858475160),(379,11806492698715896414225),(381,999917328870326361),(385,9334894775043940892811),(386,130872972157213357795311663),(387,9298275989428407902297),(388,6899915548466227757198),(405,11585118260682304167978),(412,37478951172067865624117276),(421,9298122867041077305433),(422,7140022271286031101436025530712096),(423,138555109933185),(424,9664077871),(435,220457719136328),(441,1116992773615460380),(444,9187519002281500024982),(454,1585329197751697440),(457,9187478466036227449016),(464,8892123369431062618246),(465,8486186877131357364311),(468,69521425950599285541626006),(475,136351656902713),(479,1126029114627170474),(485,123709958054041),(486,138554573168781),(487,85771571437601),(502,76473450479738993235148974),(503,1085468127255675049),(522,8855450587356694986896),(527,9224430485583491883162),(558,1824024375511933004),(563,911191878703055561616668893287),(580,871584746666182607667114786848),(584,950361788238839958),(587,1117015867454570648),(589,1049465169229701254),(590,614085967522769794793001386134),(592,108205650081569638345097286),(593,1837521980522823709),(595,999883789739106443),(597,4575211411229903487004),(599,8302034749397180588172),(604,75564800543959784178663558),(605,623989487467996328087736451217),(606,1040433780853498025),(609,7140032177224344669734709418975264),(610,1585333595798052896),(611,4722848424660461609007),(617,626473226892794361253485797424),(618,851283145454321821),(625,118209849516210),(639,1139548159443640499),(654,8486502191231237505158),(657,8191349782456284356758),(658,33853797224871843798024232),(670,623996742093032377854448730280),(684,76171551088751611135533226),(687,1139539913509257386),(695,33853944816841031007174696),(701,76171477301707687473119288),(702,1139539913509036205),(707,4722911475605470642232),(709,569519521387187744467288481926),(712,7416487435122425118868),(714,16175038559),(719,76473561115165242275889329),(729,112443752373287389384835154),(731,10469777441),(743,1139545409590984885),(745,9224489064268377325748),(751,911162559004888571988586995760),(752,1040455771220271273),(758,9187582054326020571321),(763,1121523865061097589),(771,62481180045575623294736281731837919280),(778,38690090848697360352739384),(779,16443482301),(786,28455207006),(798,9150688564528863936662),(799,213856219643910),(800,1666400589724663858),(801,222652312666118),(802,213308745809960),(803,224853617901608),(804,2596457950850820294415753547317280),(805,3449143),(806,38689795660247137419395104),(807,2810167),(808,3547451),(809,27717009502),(810,8633913992795529773222),(811,3514641),(812,3186967),(813,3186971),(814,3514653),(815,216057524879400),(816,623997044324487282614945054891),(817,220455571390504),(818,28992077918),(819,3187043),(820,229255959691314),(821,3186983),(824,32038674276311596202786826),(825,32038452888361113923944458),(827,3383599),(828,76171219020334484220641449),(829,4722789847075960176654),(830,3547439),(831,1139547609419415733),(832,3383607),(834,14564253847),(835,828762948898070675),(836,3547447),(837,36269877760486248263516184),(839,623997044287575754777094971572),(840,3350841),(841,3383611),(842,3416379),(843,122060220252295),(844,13208332681419566800943),(845,76473782579670868758519963),(847,5050916748228279694519476251222048),(849,1035937327380496551),(851,3547457),(852,4722789852024635015190),(853,69520097645399546329940136),(854,218258695880776),(855,222656742391880),(856,1441220604195176496),(857,224306009833544),(858,826975986245220043517405495366),(859,111225787599529899735777297),(860,3023183),(861,3481935),(862,3514703),(864,3187027),(867,3449175),(869,3514711),(870,61147003124512628533347499552801423432),(871,37783396497502685851615326),(873,138554908549300),(874,299616551934922587820161171488),(875,3514721),(876,11806492700365767835677),(878,1085489020191482032),(879,1000367381845491118793814278184),(881,3449191),(882,3481959),(883,122060220276871),(886,3416427),(887,3481963),(891,999917324843737223),(893,138555110015071),(894,1139548159443116093),(895,103915594293390),(896,3383667),(897,3416435),(898,3449203),(903,7896026202252887867535),(905,38690238436166247341867100),(906,14765719647),(908,1053937981860438171),(909,36574175471426181462695953),(911,8855401009271242760281),(912,4722929496601989464156),(913,62128917282904),(914,132502963200105),(916,28186771550),(917,75566497644411818020651146),(918,28723642462),(919,8634085150470546735193),(922,95667176218673),(946,7896044216647773003834),(955,8264925050529462878257),(956,131953073455153),(957,9150639005139001606187),(959,9150548930945954291766),(967,8265105217604838694970),(1003,12322934004627232448586),(1004,14832836817),(1005,4612194984015461744688),(1006,136905573990457),(1007,9150621011627119288416),(1008,626468388938756412872705859722),(1009,576512433376854048),(1010,1040432681274458250),(1011,3449209),(1012,1704031),(1013,38690090862208706440200224),(1014,11806425166162566520849),(1015,119311441690777),(1016,4722789854223926706202),(1017,4722911482202540408888),(1018,122058072793223),(1019,4722803383716452892704),(1020,4722848424660931493926),(1021,4464634545523806421080),(1022,100615380738099),(1023,8670987647470515396778),(1024,1139543212648267957),(1025,118209782104209),(1026,38690090848697360352673840),(1027,37480722275694266527842348),(1028,37480722275684918531293224),(1029,1058448728514674830),(1030,11142297321521979711530),(1031,1441214006924009504),(1032,1080949679992578107),(1033,11142315338119512449038),(1034,1020099166546597750554042433568),(1035,118209782169742),(1036,1396182408629731366),(1037,8191322743263917654150),(1038,132506722082992),(1039,8560077475252167090283),(1040,1116971880478531599),(1041,2629947),(1042,15100723342),(1043,1139543212648366288),(1044,1044962122311065775),(1045,1121523864993988761),(1046,9335178533710799323338),(1047,123709018415257),(1048,122060220350617),(1049,14429659278),(1050,134700644655253),(1051,9187577554574884929689),(1052,1085491220154351817),(1053,1835137),(1054,76171514195260714602135752),(1055,1504258906229702670),(1056,10537361542),(1057,3099395317540793450536),(1058,139103322218696),(1059,1040432131049119914),(1060,1753183),(1061,3481903),(1062,2629943),(1063,38689426680315922522431502),(1064,132506252443793),(1065,792729753295634571),(1066,1040432131183337622),(1067,9150593984536427307062),(1068,3416445),(1069,1117015865104793657),(1070,999901931412504710),(1071,213310893555784),(1072,2048225),(1073,8228094636420488282251),(1074,16980361403),(1075,122057535996043),(1076,122056328028307),(1077,122058341294227),(1078,29319919527920163138961440),(1079,842269349062525062),(1080,102814404690054),(1081,12550627462),(1082,999901933358727307),(1083,1414163272303042586),(1084,2892111),(1085,76473745654665222811222200),(1086,9335151509361906786461),(1087,202317723664401),(1088,1085494517078286505),(1089,1044962120432017583),(1090,1040432130981970062),(1091,138548934582331),(1092,563001633689305117),(1093,1035930179346415677),(1094,1135035759427665981),(1095,13208413754460270542886),(1096,121508115734677),(1097,1053965465020031072),(1098,116560246309013),(1099,9334975834338937225364),(1100,8191327264458348347539),(1101,1121523862846480534),(1102,9150670557827942449320),(1103,55616786497414924738887814),(1104,132505715417264),(1105,3481969),(1106,1126029113016426669),(1108,792727552393306248),(1109,136351858475181),(1110,563016480183779388),(1111,102265051635847),(1112,833263249520951440),(1113,4612208486565724749856),(1114,126447528566823),(1115,126456051392551),(1116,122060220375187),(1117,13577348635934797389872),(1118,1126002723596443802),(1119,1855553419247812640),(1120,1445688469694595098),(1121,132506252378321),(1122,1918659564040838266886),(1123,32340684347767820887670790),(1124,1396182408629755942),(1125,11142315338119445266446),(1126,1135009369000697907),(1127,8191196638075767971982),(1128,76473782476093027077775569),(1129,828762946816860199),(1130,8633913992245169733770),(1131,1396148323836420118),(1132,136349642858551),(1133,1835103),(1134,1414224295198384154),(1135,13208332681418425950255),(1136,1135044010866090200),(1137,1126029114626760843),(1138,1126029114626662539),(1139,11806492734450561318944),(1140,1139543212648317098),(1141,76473192009122789901680778),(1142,9335178537559492362413),(1143,136355885293748),(1144,1139548157295632477),(1145,96218677321870),(1146,9298244509318174744777),(1147,8633913992245169840270),(1148,69519950035413761118060678),(1149,38689574254271261716135983),(1150,626473226634521953468650070161),(1151,14429937811),(1152,702645114417455128),(1153,999917326521540753),(1154,131951059410991),(1155,14020088508102268911645),(1157,8486502191235264069766),(1158,13577366650333239574576),(1159,122057267462283),(1160,121510599164104),(1161,1080963428250878096),(1162,1013431976446304467),(1163,85771570913305),(1164,1080947483117223969),(1165,123709622509772),(1166,136904298930380),(1167,1013431976379154636),(1168,100616455241779),(1169,136351858401432),(1171,1135044010866049236),(1172,13577857559735456055400),(1173,122058140213395),(1174,122058072965267),(1175,113643749973274491781316633),(1176,138555176919241),(1177,136903694680169),(1178,136903694032953),(1179,13577884602226021564470),(1180,9187564043226314383574),(1181,9187577558973267247304),(1182,129204361674891),(1183,9298280541963685273767),(1184,8486326530506415587462),(1185,623997044324487282064853745838),(1186,8486502173640662081670),(1187,122056126636171),(1188,14564352146),(1189,999917328065020050),(1191,134705812611288),(1192,9150598492536249622680),(1193,136905573728361),(1194,123709958095049),(1195,1139548160517677269),(1196,119311374540934),(1197,106389641527148872540094481),(1198,123707608735891),(1200,1657386792527863855),(1201,1013431976714674321),(1202,563016480183746616),(1203,4722803383716721393696),(1204,127007620407462),(1205,9187491980683735875734),(1206,1441220603993653277),(1207,9298244509318241820880),(1209,13356005721448725102666),(1210,1121528813870252208),(1211,123709622419609),(1212,132502963167313),(1213,931027632500442595834974175257),(1214,8523206506205483950226),(1215,11806461172968749006865),(1216,1126034609567867050),(1217,842273747645841542),(1218,900821639964467334),(1219,544987235649716256),(1220,84672462856331),(1221,1085494518957400233),(1222,1121528812594897041),(1223,27918336094),(1224,38690238350587407785787421),(1225,12322888965331752198158),(1226,15200693646216236204092),(1227,4722789853673566847002),(1228,94018647244934),(1229,38690090763120168722120729),(1230,4464548966684519170080),(1231,436900847076179993),(1232,8486502191785355919560),(1233,13577920662914649129008),(1234,1121520017039089872),(1235,8486331036855090659496),(1236,13208413754460270772294),(1238,1121523315976634537),(1240,1044962122311319752),(1241,1121530463808970968),(1242,76171514195260712118812839),(1243,96768164479022),(1244,5030592245946530158944270576828599),(1245,1630361895557636173),(1246,130304208887976),(1247,9187514500331140169928),(1248,1126029664987136204),(1249,123709958037712),(1250,1121528814205984976),(1251,11806425144171730042905),(1252,1139543210835968173),(1253,15101264077),(1254,123705394077835),(1255,626473226929687874697927688392),(1256,224858516987944),(1257,999920074092609675),(1258,12282159242),(1259,626472621987072624182892404876),(1260,67103500510853794400239756),(1261,1013431975707648145),(1262,1053937981860438159),(1263,827016490277817631779909394449),(1264,264944558653512676857186967592),(1265,118207634555014),(1266,15101264080),(1267,9224218816401273946282),(1268,2048095),(1269,15101296856),(1270,12618009843415447429145),(1271,792729753094414482),(1272,203426093613138),(1274,9335178533710799323340),(1275,138003810582744),(1276,37783101318056363772248104),(1278,122060220596407),(1279,4612194984016132948048),(1280,13577366650333239771233),(1281,9187564043226314358984),(1282,8634085101539662078048),(1283,563001634427633696),(1285,9335178530960275210428),(1287,123709823844560),(1288,66498742345067553988214924),(1289,9224435015574619922637),(1290,2048215),(1291,118761685926041),(1292,139103053611165),(1293,7261399777570449922909246547361830),(1294,37480832969660159670714408),(1297,14020088512500718198876),(1298,1085494518957547718),(1299,9039909001651069100186),(1300,203424885801010),(1301,15772401851),(1302,132506990485703),(1303,132506990485680),(1304,8191327264457341984921),(1305,1504253958830006342),(1306,123624987904019421229932562),(1307,198465338834984),(1308,127008761258150),(1309,316946806048848149575692058638),(1310,75564763627951440673325202),(1311,9224214310052061986962),(1312,1139543212648243401),(1313,1855553418979311648),(1314,16106528815),(1315,101167351947411),(1316,1085491220154384596),(1317,8191300207120281772121),(1318,1040453572062797962),(1319,13208337187767973240879),(1320,132506252443863),(1321,122060220801225),(1322,203426094538802),(1323,999885438738112646),(1324,65289816507438526236926088),(1326,4722803383716721328160),(1327,14899429391),(1328,8560329705972183711912),(1329,837770147146154130),(1330,8523233532199885226119),(1331,127006076756103),(1332,846779545692618803),(1333,74961702850856957110714520),(1334,9187564032779745624237),(1335,136903762043084),(1336,12987070831177098764368),(1337,1044962122311344342),(1338,136903761952921),(1339,614090803336760244048189653136),(1340,9298280541963484373208),(1341,1135044011470029001),(1342,9187564045425740357849),(1343,11806492736649853075488),(1344,1441220604195110944),(1345,1139547610493149365),(1346,74962256293718160435437736),(1347,13208918221938892398639),(1348,76171477229674282825269308),(1349,576524530555273298),(1350,842273746773524627),(1351,8892344075504718651545),(1352,1139539913106366621),(1353,16980467934),(1354,1121523865061089449),(1355,1121523315305275561),(1356,9335174030111171870889),(1357,1085491220154384537),(1358,16845586582),(1359,76171514195260714266558664),(1360,14899396635),(1361,15100723215),(1362,9529679895),(1363,15100756118),(1364,12322934004626560786446),(1365,8892393620597372199057),(1366,827018908129600988872463540271),(1367,1121530462130856089),(1368,6494033123002691993736),(1369,8486466127797655748697),(1370,4564091871487851971928147270697094),(1371,134704336044232),(1372,9187564044322335940742),(1373,1139547611365736648),(1374,1085497266528428177),(1375,1085496716772614289),(1376,15717659148627495421599750),(1377,9224218816399394660499),(1378,9335169523212338495688),(1379,1139544862318485724),(1380,1008927826257715356),(1381,224857711607857),(1382,13208413748962376736809),(1384,1139543212648243404),(1385,1117015867454570701),(1386,9298167937122211668057),(1387,13355924648406880313355),(1388,9335178537559492624589),(1390,1121523315305160857),(1391,9150666047630171045977),(1393,9150593984536695742522),(1394,122058072866963),(1395,1139547610023706832),(1396,1072111691360620170398830813226),(1397,837770698043023529),(1398,76473782584192613549408465),(1399,1139534415682797768),(1401,8892375600151817486536),(1402,205060126621702),(1403,9187582063123053093072),(1404,837770698043064486),(1405,13872496536165609562167),(1406,122058072858766),(1407,8302030241399103266870),(1408,114852675792881974466011165),(1409,9224430485583491711115),(1410,1441220608355901472),(1411,213308745850927),(1412,123709890822301),(1413,222104838873135),(1414,1126002723327918234),(1415,792729752825897095),(1417,1058449279075868826),(1418,1085463729074946190),(1419,8486322025257252274310),(1421,13872528070710125060121),(1422,1085463728604979342),(1423,1044962122311000233),(1424,123707608768654),(1425,1058470172212674698),(1426,1040428282691272873),(1427,1126003273486385299),(1428,1085497266528559277),(1429,8265118744350733107257),(1430,96218677100583),(1431,134702389682322),(1432,1126021965251305626),(1433,9150670557827942441133),(1434,1950085030084952078),(1435,75564763632450092297044119),(1436,98416425255046),(1437,6125438744705404038538038238920710),(1438,9224214310052397531275),(1439,1040432681274695830),(1440,14429642890),(1441,8523413684433464967302),(1442,1396148323836420134),(1443,10201341985),(1444,69520097640890996886749318),(1445,76473782561663618685304988),(1446,1062978720112394410),(1447,4722789847626051567654),(1448,1049460773398061206),(1450,1360113478899384337),(1451,69520097640890996886749327),(1452,127008760782983),(1453,11806479189566281744401),(1454,963870386017198219),(1455,999899732926120074),(1456,101167352037514),(1457,8486511180284925698087),(1458,1121528813870399654),(1459,84122774159498),(1460,10268893322),(1461,16643465271),(1462,16912425077),(1464,15704318051),(1465,71333560143779537324466315),(1466,122056327938187),(1467,1666395640982986802),(1468,1121528814205796553),(1469,842272098110234792),(1470,13577380161131920097297),(1471,1008892086827352125),(1472,122058341326998),(1473,9224457533572756381866),(1475,13577380161132188991535),(1476,563001634427650090),(1477,122057535963271),(1478,122057535987847),(1479,102816149790859),(1480,56826413423925238221193362),(1481,846779545692610707),(1482,1126003273486385291),(1483,9224218816400871252138),(1484,9224218816400871252141),(1485,9335178537559156818100),(1486,9298244509318241452204),(1487,999901931882307726),(1488,96217066496138),(1489,11745247375),(1490,1085463729074913426),(1491,1126002723126616218),(1492,122058072866969),(1493,1040455773099180166),(1494,1126002723596443818),(1495,1053944579802652841),(1496,76473782304935348033396906),(1497,6862977020473640075402),(1498,788223954242453654),(1499,9335169526511208620205),(1500,9224214306203972616334),(1503,136349643186265),(1504,1085495068646342832),(1505,1914087023149891622),(1506,833266548525547670),(1507,6863013050369096958087),(1508,1130531065322496166),(1509,1139543212648366256),(1510,8302034744999134077076),(1511,851283145991192733),(1512,999895334879674503),(1513,968374537145409671),(1514,106390194929471083826642961),(1515,12322934004627232448526),(1516,1058470169796796554),(1519,9799082127),(1520,138548934877277),(1521,1126021965251305611),(1522,9298172445126060310684),(1523,136904298659993),(1524,56826413423925238221193367),(1525,614085967227576838220386844820),(1526,9335178504020361101482),(1527,6789199049178161004692),(1528,102814606057614),(1529,138553297805468),(1530,138553498763357),(1531,1135030816055304348),(1532,76473782561672416254722220),(1533,1040455770549117063),(1534,123709286916241),(1535,96768768532615),(1536,1040432681274704047),(1537,1121528814205984944),(1538,9224457533572756398253),(1539,9187577558973266985127),(1542,84672462856327),(1543,122058341474443),(1544,8892344075504718643412),(1545,9335178535360469491900),(1546,9335174027362191507637),(1547,132505379938449),(1548,69521425955105635827343560),(1549,1117024664621359272),(1550,492749472607348385689250130003689879191592),(1551,1121523315976298665),(1552,1121524415823773900),(1553,436900844592824345),(1554,13208413754460539248710),(1555,8855378519866314449039),(1556,1117024664621293736),(1557,1117015863091470423),(1558,1117015867252736089),(1559,788225053686874251),(1560,131955691233424),(1561,1103483076057931942),(1562,8597218688323234226386),(1563,837753100084658209),(1564,96768768655499),(1565,16443400338),(1567,1085491220154228889),(1568,128104850071694),(1570,12618608826014581317654),(1571,8560298174177856389209),(1574,122056059527303),(1575,1130521717258764434),(1579,1612347497450889254),(1582,702640713217220636),(1583,8744810635517526139046),(1584,122058072891539),(1585,579418809391159452893722058894),(1586,1612345848116207654),(1587,101167352160403),(1588,14027415690),(1589,72846414752945283790135462),(1591,124806315221163),(1592,1135033558256771143),(1593,74962293209700666021634215),(1594,792729752087707787),(1595,16846184619),(1596,9150666051479267508390),(1598,122057536020619),(1599,123706803404945),(1601,1612380483001057383),(1602,36271648864101102147436584),(1604,828762948495360138),(1605,122057535963281),(1606,1121523863249158325),(1607,1008885488952279121),(1608,6789226069126523469958),(1609,8117414168678488023180),(1611,76171551088751611135492266),(1612,837770147146121351),(1614,16845586574),(1616,1035946125889290374),(1618,1058442681200779430),(1621,8892389116999019921579),(1623,9335169523759611076788),(1624,9335178533709792370861),(1626,1013431426757615773),(1627,842273747646120104),(1628,138554908500148),(1632,1058449279075877039),(1634,75564763632450092364177562),(1635,851276548451647627),(1636,6899911046515666509959),(1637,1139544861982556347),(1638,1062978719843836074),(1639,9224218816401475289258),(1640,101167351849095),(1641,136903225057464),(1643,968375087236792467),(1644,1040432681274720431),(1646,1135044010865787060),(1647,1040449723772100783),(1648,8634116675670220660911),(1649,136901614297260),(1651,1121520017173307600),(1652,824254950418882710),(1653,9224218816400804126867),(1655,837770698042949779),(1656,75264524642109965081100456),(1657,15435915363),(1659,6369444191570174142607773384761394),(1660,70729023428980979902038154),(1661,70729023428980979902242951),(1662,9150620988537844391975),(1663,1666385741552508947),(1664,233104854622302),(1665,11806492730052850343968),(1666,747786514375139103323181146126),(1667,1080965627274182828),(1668,828762948562706598),(1669,132502896590993),(1670,1067480117562171565),(1671,15100756110),(1675,8191142584983896662162),(1676,98967926202513),(1677,1837537373954220104),(1679,9224218816401206624403),(1680,93700311349839724968083511),(1681,10847144907794660253719),(1682,74962256293718159898493070),(1683,122057535996049),(1684,1058442681200525451),(1685,9224430507023834407051),(1686,7342512083313423121744144143638577),(1687,1914089222441812010),(1688,1040455773099180175),(1689,122056327962763),(1690,1121530463808970936),(1691,132503232192687),(1692,1013431426220269713),(1693,8302034751047857315985),(1694,1013431976445845649),(1696,86321931640974),(1697,9335137998015349260457),(1698,4464621024276342235168),(1699,112443752373287389384572978),(1700,162181455118376),(1702,1139543212782157992),(1703,1121528813467713756),(1704,136905372737756),(1706,1013431976714248337),(1707,4722789854223926747162),(1708,9335174030110500831453),(1710,13872496542763753201720),(1711,76171514199765414411960496),(1712,4612194976866287083552),(1713,891425031574052344718489354278),(1714,9187564045425673085073),(1716,1085489020795486384),(1717,8892344075504785686704),(1718,1085491220154286256),(1719,995412625906122888),(1720,1121520017173250205),(1721,7504798598752546588746912274677800),(1722,11142099159290017587238),(1723,1139543212648169648),(1725,1126029113016328365),(1727,11585037196439035723823),(1728,76171514195260712118804647),(1729,1139548160517415093),(1731,9335178533710866120880),(1735,1053969320760361103),(1736,626472924366146514227314466984),(1737,13429788193594314154028),(1738,1085494517279621265),(1740,123324084749819051956928562),(1741,13577380161131920498736),(1742,85221950218374),(1746,1121520017172832401),(1747,1121520017173348497),(1748,1139534415615631505),(1749,9187564039927511097501),(1750,8523233532200355061906),(1751,136904298651801),(1752,1013431975439179921),(1754,1360113478899417105),(1756,1135011022027235484),(1761,9298280541963685273649),(1765,1121528813870096557),(1767,131951059804241),(1768,1121523314097201318),(1769,136345952133207),(1770,4722789852024097996817),(1771,75264635291046463315312792),(1772,819738704729284624),(1773,1121528812326428817),(1774,788225053955334286),(1775,842269349196734606),(1776,9664471121),(1777,508958438966288416),(1778,1139547609419391129),(1781,139100906021032),(1782,70126220951324129169359015),(1784,101717107900569),(1789,4722875442960160981024),(1790,6899906536868456636566),(1792,1116992772810154000),(1793,792356585258722914493660520480),(1798,134702188167317),(1799,1008927826593251472),(1800,792357796324418884868403224608),(1802,6491118844266153752427700827717646),(1804,1121528813870317752),(1811,4612122918723365871656),(1812,134702188298408),(1814,1139547609419653304),(1820,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520326,get4 s2520326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc28a86811a41 0x1fb438d864d0d3a 0xf6c311815d04a2 0x7a43c082d50fd2) (w 0x2ff42ff873d0f22 0x13d4272847311a2 0x1ed442487e90982 0x1bec0a885950f66)) (q (w 0x11f4272459591b6 0x236c26085950ea6 0x21222cac1511092 0x11ec272464d9682) (w 0x236c26085950df7 0x1cf20a8c1511092 0x54c0ae87671a72 0x236c1948b6d1166))) (q (q (w 0x1e443db849f0fd2 0x1ed40f4878105aa 0x45c18045958ea6 0x1ec3418d0f0d2a) (w 0x34432684050562 0xcb44df85231366 0xdbc3ee8767084a 0x294c139894f1612)) (q (w 0x21243c0879111c2 0x13840f484c10f6e 0x16543f483c311b6 0x1ffc08b88dc865b) (w 0x16d406884ed154e 0x1a24328870111ae 0x11cc2f287170e22 0x2db4139871508b2)))) (q (q (q (w 0x236c31187b505aa 0x1d4c19681510fd2 0x1e440f487811092 0x236c26088490df6) (w 0x23940a541e9865a 0x54430089e8865b 0xf2c42441e983d2 0x7a60f488db0982)) (q (w 0x5440f485fd13d1 0x7a648b890082a3 0xf2e44388c106b5 0x13063a781530ec5) (w 0x1152270c1510ca5 0x1f42276c0270046 0xdfa291c62b0c5a 0x3e440b845509da))) (q (q (w 0x16560b1873c89db 0x188e3a981530ecd 0x1cfa326c8391611 0x7f60fe875502ba) (w 0x194e0a8817b0cf5 0xef46bd83c30db9 0x1a0e29b8a948cf7 0x1eca36eca050f79)) (q (w 0x145c43f46fb87ca 0xfee1fd84e88e03 0x28ba38ac6370f69 0xda456447178aea) (w 0x1c9e0ab873c8e37 0x21123eec24506b5 0x56c3b747e988f2 0x1c8e0a889670e46))))) (q (q (q (q (w 0x1cda3f6c6310f6d 0x19e23ffc74102f6 0x1334481467982d2 0x229e0c98b0e9093) (w 0x47c459c4cd1061 0x234623e84e89183 0x1f0246dc1891ba1 0xc845cb46dd8dba)) (q (w 0x268246ec35d0476 0x1e22480c4250856 0x24ea481c7c502f6 0x23741b044318862) (w 0x26844808c1891bb 0x2f4c079800c9213 0x5442204925858e 0x137e0a884de8883))) (q (q (w 0x137226dc15109b5 0x54426c44dd82a2 0x11160a8844489b3 0x110a223c151088d) (w 0x54440a444382a2 0xf560a883d4902b 0xf4a1ebc15107ad 0x5441ec43d382a2)) (q (w 0x22260a8888887b3 0x21b24a6c15112cd 0x5444ad486d82a2 0x257e0a8896492b7) (w 0x266a354c1510d51 0x5443f9496582a2 0x1b3e0a886ce8fe7 0x1ca2332c1510cc9)))) (q (q (q (w 0x5444c7472982a2 0x1cb60a8872c92cf 0x28d2312c1510c49 0x5444cb497182a2) (w 0x265e0a88a32931f 0x1ad234fc1510d3d 0x54450346b582a2 0x1fde0a887f69337)) (q (w 0x27fa4d5c1511711 0x5443fc49af82a2 0x26fe0a88a8a8ff3 0x267a36ac1510da9) (w 0x544611499f82a2 0x27ce0a88a5c93d3 0x1c823fdc1510ff5 0x544456472182a2))) (q (q (w 0x1fc60a887f0915b 0x26724c3c151130d 0x544680499d82a2 0x23ee0a888fa93f7) (w 0x35823edc1510fb5 0x5443f149ff82a2 0x28160a88b4e8fc7 0x2f52427c151109d)) (q (w 0x5441a64a0782a2 0x1ae0a8806a869b 0x378a504c1511a89 0x5446ab4a0d82a2) (w 0x18560a88614943f 0x1c4a2bdc1510af5 0x544123471382a2 0x28860a88a88848f)))))) (q (q (q (q (q (w 0x1222519c1511889 0x5442c3448982a2 0x26460a889908b0f 0x3752324c1510c91) (w 0x5440aa4a3582a2 0x296e0a88dfa82ab 0x9da402c1511009 0x54403e427782a2)) (q (w 0x546663886280fb 0x1112431c2350ee9 0x16842744a5d8d96 0x8d4012819a9513) (w 0x2a56039883e9517 0x20fe3d7883f0f3d 0x166c2cc82011909 0x1bde01186f6954f))) (q (q (w 0x32e2564c5ff1761 0x2b3e4d98e19053e 0x2f2256dc29f05e1 0x24fe2958601127e) (w 0x1dd2037c3f300dd 0x2b86164823b1802 0x2bc61af8d0306ba 0x2c3e1728c330be9)) (q (w 0x229c1198c6f1755 0x9ec66b4b1184a6 0x2c66079889884f7 0x1be426e83b90b31) (w 0x2ada1f5c3eb0da2 0x2ade2fc85f50a6a 0x2baa5a7cb510a75 0x30cc69a4b51836a)))) (q (q (q (w 0x68c1114b5385ca 0x2dbe2c08b2896db 0x25d25c2c5c91365 0x162a5c4c9c5041e) (w 0x15e4601458b8012 0x72c5408570972f 0x2ec60d58c848ae3 0x38525b6cb6d0309)) (q (w 0xd6a5ddc6a70cfa 0x190c0b382cb0646 0x5cc0bc81c30392 0x1a9c33e8227044a) (w 0x1cb436b84d8977b 0x2c5226cc63508c6 0x22440864bc9810a 0x1804581489189ca))) (q (q (w 0x21644b34b03824e 0x2f560058c7497a7 0x186030811d0269 0xf5a09ac1cb131d) (w 0x21e61f284df10f2 0x260a5edc3371a05 0x2f7616282c3031e 0x5ba20fc601083d)) (q (w 0x23ce0f08bb911e6 0x144a604c2e90585 0x64c4384c0b8322 0x233e467814e9833) (w 0x33e20980cf0181 0x43a611c29b0c39 0x132c41d4c339c1a 0xef61de83aa987b))))) (q (q (q (q (w 0x1882621c2270ee9 0x1dd2622c581040a 0x2a2c1194c498466 0x17ee17685fa9517) (w 0x1eca625cd7f0f61 0x247438a4c518c76 0x139a629c83b07e6 0x12c456c4c558962)) (q (w 0x30f4573871498b3 0x1c56629883b0fda 0x3142629c2430e8d 0x12d427247158e2a) (w 0xfee1fd8aee98b7 0x17c2066c0cd0219 0x20e45774c6d986a 0x30f43f6871515df))) (q (q (w 0x271238ac83b18a2 0x2a6427a47ed9186 0x17244c6483b935a 0x1fb254cc58110fa) (w 0x138452147ed970a 0xc0e09383029487 0x34143ca884f0ef9 0x1e4c36c8768987b)) (q (w 0x138445f4c518e2a 0x27ca63ac715117f 0x15d45054c7b8e2a 0x321e0048c989903) (w 0xeee2ab83bb1381 0x187a4e0c2551731 0x1604474867b040a 0xfee26583fa8cf7)))) (q (q (q (w 0x2e662cd84e10df1 0x32564d8838f0a11 0x177a64cc2510b31 0x177e3128a431146) (w 0x31e46988c410a15 0x327e0ed8ddc9937 0x2e9a223c6cb088d 0x9145214ba78c4e)) (q (w 0x19a633489669947 0x1892653c7150fc5 0x13d464a4ca98d76 0x204018809a995b) (w 0x132c6b588508137 0x30c44ec4cb387fe 0x30fc5848a9a9977 0x32f634e880e9537))) (q (q (w 0x16a226ac33f09a9 0x2d9c0a24cbf8a5e 0xdac1cb80cc9987 0x323614d8c8c819b) (w 0x1252663c02706f9 0x2b6c2fc4cd5801e 0x1bbc3124adb8be2 0x18b4270899499af)) (q (w 0x83c660462d8ac6 0x138436849958426 0x336e265800e9983 0x2112427c715109d) (w 0x328a672cd551b62 0xf9426f4ca38c76 0x33d638a84e099db 0x3392680c51510fd))))))) (q (q (q (q (q (q (w 0x20c0a24d058996 0x1ade12886b69a1f 0x329a688c083046d 0x14b45e04d138642) (w 0x1492296c845095a 0xe3c66345258352 0x62465f82370a1a 0xaac6b1438f8a5e)) (q (w 0x8ec28a87ea8557 0x1fca3f5c5a70b46 0x1b4c70c4bc185aa 0x1c6418c4cc79a6a) (w 0x12a432443198636 0x1e343c5878310ae 0x183a1a7c34f0ec2 0x1184359464997a6))) (q (q (w 0x1c444bd471988b6 0xf7c35947618d3a 0x1c544a6497b87c6 0x18bc25489f297a7) (w 0x345612887e293e7 0x34760ab8327194d 0x34861ba8a5d0e59 0x1ca269cc7150e59)) (q (w 0x21040a44d3f8e2a 0x192619486489a8b 0x13244d2847b1211 0x352e105816e934b) (w 0x13f26a9c23b1485 0x348437184591266 0x24ce1ba84ef0e52 0x1e6a2a6ccd70a99)))) (q (q (q (w 0x79c51e4cd785a2 0x1c542a64a3d9606 0x356e12a87749aaf 0x35862de83290c59) (w 0x23ea6b1c71512cd 0x160444e48fb8e2a 0x9cc4c74d6782d2 0x88e1228222931f)) (q (w 0x235a6b5c2591649 0x35e606c84450c9e 0x213646b884d14fd 0x2b0a6bec39d0a75) (w 0x9142cd4ac3816a 0x8d40d6880a9b0b 0x2d1c3d64d8983c6 0x5242658cdb1b17))) (q (q (w 0x43c1cf89109b1b 0x16463449118216 0x350e11d8d429b2f 0x2b16243848d1589) (w 0x35a25cac1e71729 0xf943ed4d698fb2 0x224e44987b89b3f 0x24326d0c4650e61)) (q (w 0xf04029490d848a 0xf0607a898280a7 0x1ec25c1c6011705 0x2ddc3b64da396ee) (w 0x1d04690873a96ef 0x1e7c69087ae9b67 0x34422c8d218e2a 0xae413c8cc701f2))))) (q (q (q (q (w 0x1c146d187ae9b6f 0x17d42dd8dbb8e52 0x1c540ee8b831b6e 0x331c29b84f302de) (w 0xae413c826719ba 0x14446904b838782 0x116407c80d10d0a 0x2e0c18185370d06)) (q (w 0x2e1a5c1c3c1057a 0x1b7638a87bd0dba 0x18144d7871309a2 0x1c4e38a84e10df2) (w 0x1ef25c3c34b0db9 0x33cc2da471f8e3e 0x297652e8d38998f 0x36de0dc8c471a41))) (q (q (w 0x6fc216839f0929 0x273a0dfc5f90be6 0x17a466a8dd706da 0x1c14663439f8c4e) (w 0x16ec690872f0e52 0x6fc29c839f0bea 0x1c5d587151b6e 0x1c4c5c3830309ea)) (q (w 0x138428a85bb0df2 0x1c7c62385f50eea 0x2eac69084590e5e 0x344313814311e6) (w 0x49c07380f9000e 0x1b720dfc71509ea 0x1c7c3978b871402 0x18a462385ff0a2a)))) (q (q (q (w 0x34843ba84e10df2 0x34438a84f51756 0x6fc07380f9000e 0xae415e83c11706) (w 0x6fc433826704f2 0xaf415c827904ce 0x6fe1e081271706 0x21fc27e84ef0e85)) (q (w 0xdd436488a30dca 0x28ca1cfc7af1466 0x219466e45398d96 0x17a44a746c98996) (w 0x9e415c81bf0d92 0x17d422c839e8bd3 0x9e436485150bd2 0x6fc1e08127139a))) (q (q (w 0x1f2a0dfc0d10572 0x1ebc38a81bf1266 0x6fe06882b91706 0x6fa1cfc7790fc5) (w 0x3e427a80071756 0x3e43cf82bd0782 0xf6c5738cdc837f 0x15842cb85990a2a)) (q (w 0x132c0a580590aba 0x283427081fd0df2 0xc840f38127048a 0x17a638a8601172a) (w 0x17a44e68d8b1419 0x2e5419081270eea 0x6fc49e87b30c02 0x2e0c15e82b904f2)))))) (q (q (q (q (q (w 0x17d20dfc3c101ce 0x38b215cc9491876 0x323c3de43c1890a 0x18c04945e99b9e) (w 0xcdc39946c9800e 0x1cbe0f18ccc8e27 0x36123f1c3e50e3d 0xfa41eb49338e2a)) (q (w 0x253e1c48bb09293 0x10b445088c30929 0x228669a8e1912ea 0x273e23280d90889) (w 0x1952500c91d0bf1 0xb125c1c16f030e 0x13fc1404b87837e 0x2b260b68ac89877))) (q (q (w 0x136a647c1931471 0x2e1c1604cc788c6 0x16a629b85a8970f 0x33360c582e9170d) (w 0x87a561cac3029d 0x17f4609421f848a 0x2e563008b949827 0x27f2343c2e30d0d)) (q (w 0x18c453f49fd899a 0x335631d8d0294ff 0x2f22681c4b509cd 0x132c4aa41d983b2) (w 0x33b631c8cec9793 0x24ba5edc63b17b5 0x18e41f5462b8c56 0x24be2ff893e87d7)))) (q (q (q (w 0x1cba3f0c00b0fc1 0x5a4364472f932a 0x24fe3178a068d93 0x206a4a2c0091289) (w 0xdac480481b899a 0x26562fe89f49203 0x33248fc4c9123d 0x18c442640cd8736)) (q (w 0x27d62478ac4909b 0x20124c8c62f1321 0x18ec57848058c66 0x23ce09388f28c77) (w 0x28f21c7c259071d 0x7e42b84a078016 0x181e31986068ae3 0x1faa391c7150e45))) (q (q (w 0x18dc13b47eb8c6e 0x1694282855a84ef 0x15e458a8059169a 0x156e12a81db0466) (w 0x316a1afc71506bd 0x132c68146378996 0x19ee2fe867a947b 0x21e230ac6330c29)) (q (w 0x18c432446338c72 0x19261728d908c63 0x13b231cc63914b5 0x3cc2c544ed899a) (w 0x162e2fe8c8081e7 0x23ca43cc4cb1a79 0x180450348f3810a 0x24262648908940f))))) (q (q (q (q (w 0x4e252dc0e517a1 0x2aa43d74139809a 0x2b163cf873d0f66 0xb12578c0750e89) (w 0x2d525e8c2c31b02 0x26d23bbc73f0eee 0x35f42f94c8182d6 0x2aa66548aa89a07)) (q (w 0x2d32690c2430e7d 0x11943a94b4d9b2e 0x30dc3c94d3d89be 0x13fe27f816e986f) (w 0x9542d38c690ab9 0x156e2bc81db0ab6 0x239647285590469 0xeec2d380c70b45))) (q (q (w 0x1e6a063c3bf0aee 0x114a1ddc74f05be 0xefe1bd85130052 0x114e0cb81ad0cf1) (w 0x2c8a33cc1db1515 0x2352472c62711ca 0x335c3be4c2f985e 0x1e2416887d099af)) (q (w 0x31e06389949afb 0xd326c0c6390fa1 0xb4453f434d9982 0x1d8c19b879c9983) (w 0x261c3ea4887910e 0x1d7c3b087d29b0b 0x11061ba84409b23 0x2bce21587d915e5)))) (q (q (q (w 0xf3c3b481570e7d 0x10c621584309b2f 0x16a26dbc3e50f31 0xebc35a45a984b2) (w 0x22ec3c546b587a6 0x346a6dec7890f0a 0x36fe26d84df07c2 0xbfc02481f30ce5)) (q (w 0xb2427141f38602 0x4b61c3812c89c7 0x8f40e1832515d1 0x37062de862c870f) (w 0x2ac26e2c0d10d51 0x34ea018c0810062 0x2064ed891f1236 0x168e2d1861312dd))) (q (q (w 0x184e2958af314f1 0x23b24b7c5171475 0x17b431049db8416 0xe642d0853a8bdb) (w 0x1e1c47387cc8b43 0x83c4fb861e91cf 0x12b461049f78416 0x279251dc9f70962)) (q (w 0x16860b48a3b0b42 0x27dc2f8861110c1 0x1c5452145a18b42 0x2186193876c8c23) (w 0x4324fbc3751849 0xef251dc113053a 0xb9c5754ab180b2 0x30961218d1c9843)))))))) (q (q (q (q (q (q (q (w 0x1d4a69dc3ad06cd 0x32a441f4dc7859e 0x1ed458d87529b93 0x326258dc7150f3e) (w 0x9142cc4c9987d2 0x373e26588649b9b 0x306e60d8c2909d1 0x308a614cc770a25)) (q (w 0x1efa611c627053e 0x33943df4d819b02 0x55c0ad875d0e8e 0x336c5d44ce582a6) (w 0x1efc0b187469ba3 0x51426580831bab 0x37843fb4ddd8292 0x379e6748dfc9bc7))) (q (q (w 0x19126f4c2df0e95 0xb2c1668b071aea 0x72403b8652960f 0x9c606d82709aeb) (w 0x37be60183c512e9 0x1d52317c62f0e41 0x1da2390c74b02b6 0x1c86390816102a6)) (q (w 0x37ce3cb84ef0f29 0x3a6fac4630fed 0x72c4064df79516 0x37ee38a86649bf3) (w 0x342c5c680e11331 0x5224cccc8b1a4e 0x1a626fec0f9099a 0x194c39485470dc6)))) (q (q (q (w 0xf661ba8ca907b2 0x17f42ba8a131329 0x300c0d68cf08e53 0x30c0864a1396ca) (w 0x32a62c58826821b 0x1fda6ffcc73046d 0x1daa0afc3e702be 0x1eb2702c7c9066e)) (q (w 0x1de45214e078fee 0x382651584f48ef3 0x1e4c3de89ff0f81 0x383636584429c17) (w 0x34725e3c009178d 0x28d439f4e1384a2 0x75c12a82329c2b 0x13244684e17831e))) (q (q (w 0x244e0b5891291a3 0x177e12285df1339 0x34922bcc5790ab9 0x31e24cecb590326) (w 0x1822692c50b037a 0x1acc2e287f3083a 0x1c7434e835b13a2 0x1be42cb852109c2)) (q (w 0x3ac5e344e189c2 0x148627a882881d7 0x17166f4862b0e95 0xb1a253c11d094d) (w 0x240158a630626 0x182663b8c291756 0x299a1d1c3a30f71 0x2eac013802b119e))))) (q (q (q (q (w 0x2eaa467c1911816 0x8e401581e113c6 0x132c63049e38a26 0x254e4a985009817) (w 0x1a5a45cc4cd1171 0x1ae45be4697899a 0x152c2d789aa8d73 0x18b44fd86ef0ac6)) (q (w 0xe244f045af8652 0x165c16683b30b5e 0x27ec45186b10fb6 0x18b421086650d4e) (w 0x27862b186310652 0xf4e35e854707a5 0x190c1eb80110889 0xf4c2dc80a9081e))) (q (q (w 0x1af435983850716 0x259c381872d0d96 0x18b4210858d0a46 0x73c2b186310652) (w 0x3212054c6c50f36 0x2a41b289bb09de 0x18c44fd86ef0b26 0x59c3cd85631596)) (q (w 0x26ba054c24f0496 0x9cc43b80a912f6 0x19444f085af1596 0x10842c685230cca) (w 0x158c31883290c5a 0x3772054c79b0f9a 0xac43f880d1022e 0xb2c134877b14fe)))) (q (q (q (w 0x1a2435380a90656 0x163429186650ca2 0x290a054c79b0652 0x23a134c23f05b6) (w 0x28d439681010cae 0xf9c121816102be 0x1974096408f80ea 0x1cb44c889f3117e)) (q (w 0xed440441018952 0xb6e1158b9c825b 0x29fa195c2d50565 0x26042f9436585be) (w 0xf4e31381e3175a 0x1952210c7170b15 0xb0a0d9c1690366 0x14bc655452385d6))) (q (q (w 0x32522a3c38f1ad6 0x151a2c5cb890a56 0xa4c42a454784b2 0x16be0738b3e8b27) (w 0x2744316828f117d 0x14ac330428f9596 0x10862108d768c5b 0x18c619d811f1625)) (q (w 0x193232bc3db12e9 0x11ac13b464d9ad2 0x38c491465d85be 0x2522071c1ed001a) (w 0x4e40a546618d72 0x1ae62328cec8273 0x1ab4137840b0b71 0x287437886f30c7e)))))) (q (q (q (q (q (w 0x7fc0d4858f0ae6 0x28141c28047002a 0x199433e8c570452 0x259c38186250dca) (w 0x11e277854d0762 0x1012137c4c909d1 0xec61e184c914a6 0x15d452089570931)) (q (w 0x194467b43c38bfa 0x30aa205c2730d12 0x3224cc45915b6 0x17fc598454d9172) (w 0x2b221a1c11f0686 0x1afc1eb457383ae 0x199607280cc8b1f 0x1ed231ac63509bd))) (q (q (w 0x1116222875308d6 0x132c57787e914a1 0x2bbc4228a8e8d5b 0x184c48446bf987e) (w 0x1644010803c8d8b 0x1142088c44f0222 0x1324673444f899a 0x1bc66f6850a8b23)) (q (w 0x132c5738da91b4d 0x1c5e3828d728de7 0x2c346c48bb902dd 0x2392396c1e30c02) (w 0x3643a9480983b6 0x1e5c6cf8798917f 0x1c543ee48e58f3a 0x242638a8b988fbb)))) (q (q (q (w 0x69c13982cb03e5 0x7ce12a8ca4834f 0x1ffa491c7151b89 0x23c44a6495780ea) (w 0x23c638a84711782 0xd8a1b0c71506c1 0x1c541ad43638e2a 0x137e38a84de86b7)) (q (w 0x179226dc71509b5 0x1c542f345e58e2a 0x178e38a85e28bcf 0x183a2ccc7150b31) (w 0x1c542cb460f8e2a 0x182e38a860a8b2f 0x183226ec71509b9 0x1c541ae460d8e2a))) (q (q (w 0x166e38a859a86bb 0x2592354c7150d51 0x1c543f9494d8e2a 0x189638a86248fe7) (w 0x1fda16bc71505ad 0x1c543fc47f78e2a 0x259638a89be8ff3 0x1fc24b3c71516f9)) (q (w 0x1c5450247f18e2a 0xbde38a82f69303 0x131a261c7150985 0x1c5450f44c78e2a) (w 0x91e38a82469323 0x161a244c7150911 0x1c5458045878e2a 0x278638a8a34937f))))) (q (q (q (q (w 0x1f20aac71502a9 0x1c54329407d8e2a 0xf2e38a83ca8ca7 0x2a9a46ec71511b9) (w 0x1c545dd49fb8e2a 0x287638a8bbc940b 0x263a50fc7151879 0x1c5436c498f8e2a)) (q (w 0x28d638a8e028db3 0x36ca520c715198d 0x1c5469e4a438e2a 0x19a638a8668951f) (w 0x3842553c7151551 0x1c546e44aa98e2a 0x2cc638a8de29603 0xe7a1a6c7150699))) (q (q (w 0x1c5468a439f8e2a 0x25be38a896e96fb 0x4d25ccc7151931 0x1c545e041358e2a) (w 0x2ee638a8dbe973b 0x239a5ddc7151b35 0x1c546ba48e78e2a 0x2f0638a8d52977b)) (q (w 0x3852134c71504d1 0x1c543bc4c298e2a 0x23e38a808e8ef3 0x177a1ecc71507b1) (w 0x1c546dd45df8e2a 0x31de38a8dcc987b 0x57a270c71509c1 0x1c54080415f8e2a)))) (q (q (q (w 0x321638a8e068203 0x1982147c715051d 0x1c546fa46618e2a 0x11e38a80469933) (w 0x203238ac7351885 0x1ba40b3852703f2 0x166c1dc838b0d5e 0x914451884b18ee)) (q (w 0x157402c8ba08773 0x76c11c81f70c4e 0x13743d640598322 0x2fd41b186a50dae) (w 0x17a409988871b2e 0x33ac05d80b10996 0x94c105820d00b2 0x7cc0ed82330476))) (q (q (w 0x2cfc16481910c4e 0x94e408879880b3 0xadc05b80b1021d 0x1ec40e58222816f) (w 0xa0a15bc7910f66 0x1a7205bc28d016e 0x944308428d99ea 0x149e3ef887e86c7)) (q (w 0x5ba2aec4cd08a9 0x2a3417482e51766 0x1cd6077800b058a 0x1e841ba8bc30c49) (w 0x46c6cb4811899a 0x1a5e04386969743 0x32183c3070f81 0x49409386978d2e))))))) (q (q (q (q (q (q (w 0x1a5e47f86969767 0x325e1c2cf18e9 0x13344334c4391fe 0x31ea34bc6971766) (w 0x79458b4bb387ce 0xf2a63bc007010a 0x2f5408b823b04e6 0x245c167800d1a4e)) (q (w 0x1a5c26684c10ea6 0xf2e07b80e901e2 0x3dc1e58c7d0019 0x2e8a1e5c4cd01e2) (w 0x2f45d14ca59172 0x245c3a9847d08a2 0x5340418ca51b2e 0xf2e26683cb0292))) (q (q (w 0x245e27a85051279 0x3382652c2730d51 0x32ae042888503ca 0x187c30e857f0b9d) (w 0x18260c886088b9f 0x187631284ef1a5d 0x18943778cf30a95 0x339e6e987ac998f)) (q (w 0x1ec40e08561198d 0x19f46fd4ceb8aa6 0x644492860899e7 0x2d94115862c8c13) (w 0xb6e16d850a8c5b 0x249602b805b1939 0x1ed45d582fb0bcd 0x2b40a78627045e)))) (q (q (q (w 0xbd41db82a70166 0xc3c5fd83130c4e 0x8bc5d540b3862a 0x1f9c0598697173e) (w 0xdb42e886271a7e 0x145418986090c5a 0x26f42ce8bfb001a 0x13d40f582db0a5e)) (q (w 0x17fc2c4858519d6 0x8242a9892503da 0xb6e22a879e8167 0xbee3b687f90ed5) (w 0xc3e3cb87f90f29 0xc4e2fe85ff0ca9 0xc5613982d10d51 0x17fc3c887b50f02))) (q (q (w 0x10e4226879e8aa7 0x210c16e85e708b2 0x368c2dc85bf080e 0x2be4160828504ce) (w 0x1ec427785ff0c4e 0x1eb2226c3710bfa 0x184422c84d709d2 0xf6c22682c90bce)) (q (w 0x315c2cd838302e2 0x145c2b385651352 0x2a143d789a309de 0x13d4313823b16a2) (w 0x1b9445187b30f62 0x1f9c6b187030c4a 0x17f42ff87b51a7e 0x30e40718232889b))))) (q (q (q (q (w 0x2ffc2fe85ff0576 0x5c461c8c9081c7 0x30043d7851718ae 0x1ec42268bff01c6) (w 0x1ed431286e50f66 0x38e06885530bfa 0x10c2778cff02f9 0x99c63c81350f5e)) (q (w 0x2be4160832302d6 0x1c0c27a838715d2 0x89415b81711ac6 0x1ecc0688553048a) (w 0x1ec407187750396 0x17fc3c88dfb0cfa 0x16fc42140438bfa 0x35742b289a90706))) (q (q (w 0xc8c277880502ea 0x1f743d789a3064a 0x5c402182c91a4a 0x38c3ba82b7048a) (w 0x1a9c3d987b109ea 0x1b944518dfb0cfa 0x1ed469f87e70c4a 0x10e2fe85ff0f22)) (q (w 0x10f42dc89210aa5 0xdc422a879f0872 0x13bc30a89a908b2 0x13d43138d250f5e) (w 0x189437287b30f62 0x17f43da8d630e06 0x315a071c2c90086 0x2a143d781758a2e)))) (q (q (q (w 0x2d143c082b70eea 0xb240718171035e 0x19f43d987b109ea 0x18943728dfb0d12) (w 0x17fc3c885fd0f6a 0x64415b877481c7 0x2a8409a42bb82e2 0x9cc40c42c18c4e)) (q (w 0x5d43d782bb0f02 0x19f43d987b102e2 0x18943728dfb0d12 0x17fc3c885fd0f6a) (w 0xb0418987748707 0x31e428581690372 0x1ec427a81750f5e 0x1ed431286e50f66))) (q (q (w 0xb143c082730bfa 0x1e4407180430706 0xdc416d42c18bfe 0x26a42dc84590876) (w 0xb6e31384ef0c2a 0xc941228ac11439 0x170409a8d7f0142 0x6e40d985e30eea)) (q (w 0x31e4285819f0a2a 0x5c15682db0f5e 0x1e042a982730582 0x10c0718383058a) (w 0x194437287030fce 0x37ec3128d631a7e 0x1ecc3d884f50f6a 0x10e2ff87910bfa)))))) (q (q (q (q (q (w 0x8643538d8d101d 0x189c0a340e3822e 0x4d20a3c11701a2 0x38e0688dfb01c6) (w 0x19b417f83230cbd 0x8cc0c181f10382 0x9cc11d81a10626 0x5c427b8dfb0ca2)) (q (w 0xb062ff87910eea 0x53c04186610e79 0x34408b81470c4e 0xb6e3d9877506e2) (w 0xa440528af50b8d 0x73c2da85b90836 0xb6c4c789910a86 0x145407182c10b2e))) (q (q (w 0x5c400b850b0a26 0x13d43028b450562 0x10c2ec87b30f62 0x228c6fd868904e6) (w 0x17f46b187030c4a 0x2bd2071c5ff0f22 0xa462dc8d47014a 0xb062cc894f0b2d)) (q (w 0x1c1c06e86c1081d 0x351c148841b014a 0xb042a185b50b72 0x26440e781c70516) (w 0x18944518273131e 0x2a720e7cd630e06 0x1ec430281cf022e 0x13dc2ff87910bb2)))) (q (q (q (w 0x1cf20e7c5fd01a2 0x189c0e782511916 0x51c09a41cf81a2 0xab40e787751196) (w 0x19f413985fd0f62 0x51e2ff87911bf6 0x73e08b862714bd 0x4d40e782451025)) (q (w 0xbfa0e7cdfb0cfa 0x8ec11981c106a6 0x263a148c5ff0f22 0x150c17f83270232) (w 0x60c6a380030002 0x191c32d866b0e1a 0xa442cb85670c8a 0x14540e787750596))) (q (q (w 0xad40b881a30a16 0x181427b80e3028e 0x17643d987b109ea 0x194434482730086) (w 0x1c0c31288a31bf6 0x17fc3c885fd1ac6 0x1dd40dc81b28003 0x14541ce81b10a76)) (q (w 0x10c3d885f30bea 0x368c2dd86250dca 0x1c0c13980010f5e 0x17fc3c885fd1ac6) (w 0x13f421f879e8007 0x3443138515169e 0x10fc22b879e81c7 0x344203862706e2))))) (q (q (q (q (w 0x29bc69d86c2828f 0x256a0c1c79f081e 0x123c39e87ad0b2a 0x60c06c87531916) (w 0x11640a384fd0a32 0x1dd45d780e30be2 0xac445b80d1014a 0x106c00182c9168a)) (q (w 0x13bc6d185b90b76 0x1b9438180010f5e 0x18946b186890dae 0xaa41398dfb1a72) (w 0x17f43d987b10c4e 0x602185ff0f22 0xd8416b8acb1b31 0x1d9c6d2873c8007))) (q (q (w 0x2d1c0a9815d0f5a 0xbac3a9800301c7 0x368c2dd85f30592 0x17fc3c886050c4e) (w 0x17f43d884ef0bb2 0x38e07187528007 0x1bbc1b08d2d18e9 0x39c29141478c4a)) (q (w 0x1aba0c1c62701c6 0x11ec1d6879f0812 0x128c25541b39402 0x267c3fb83b30832) (w 0x1a3417081b30f5a 0x7c433181670c8e 0xadc3ba8aeb02de 0x11642dd817112ca)))) (q (q (q (w 0xb242fc85f315f2 0x99c1368183028e 0x146c28c8a830006 0x17643d986050a2a) (w 0x13bc00087810086 0x19f467a869d0f62 0x17f46b187031bf6 0x1922001c5ff0f22)) (q (w 0x6840c0414782d6 0x7c416b83611946 0xbac0b7875301c6 0x51c57c82c905d2) (w 0x315c27e81710036 0x189434e86e50006 0x189c27b8cf509de 0x1e442fe87b30f62))) (q (q (w 0x43c080430bfe 0x317c43e87668007 0x328c11d83270eea 0x1e442fe861118ea) (w 0x142c51c85eb0bfe 0xb940b782c90f66 0x17fc00187af0bc2 0xbac07185fd09ea)) (q (w 0x189c02180010f02 0x19dc65e87748037 0x38c00d82bb0322 0x17fc31382c905d6) (w 0x1e0402187b30bfa 0x6e00187af0002 0x17fc2fe8cf30575 0xc3d780010f02))))))))) (q (q (q (q (q (q (q (q (w 0x112452e879e81c7 0xdc40688b0f08b2 0x38c28982c515f2 0x1e0400187af0036) (w 0x13d42ff80430002 0x6c43be40018bfa 0x2f4a001c7970f2a 0x1b9c52b401b893e)) (q (w 0x38e3848d468087 0x6063cc86390f25 0x2b4a09ac2730269 0x21cc41841838962) (w 0xdbc1e389d88367 0x73e57b86208373 0x95e0c482571a21 0xd6a148c23b06b5))) (q (q (w 0xade11d82ad851a 0x23e215dc29b05e5 0xc411b823512fa 0x1842018c16f1a32) (w 0x14ac49b42d78592 0x16045bc42db8a2a 0x1dd403a884e8627 0x2aaa1c1c23b04aa)) (q (w 0x29c1ad438787fa 0x1a9c3ba877b05a2 0x9cc32882ff0d12 0xff66858d96875b) (w 0x9cc3cd878f0fe5 0x1066068840f8d52 0xaa40b682f3021e 0x1c4458d443982d2)))) (q (q (q (w 0x30dc45f88d70d02 0x32c221cc79f0872 0x16543d644498bfe 0x11362c08a2f04ba) (w 0x52221ccaef0871 0x365c31081310832 0x1754517825d0416 0x4c62c0816d06d6)) (q (w 0x21f46cb83f71579 0x16040b685d506de 0x115667287708833 0x1e3c21d82730cd1) (w 0x21f422a87f3081e 0x10e40988419086a 0x4c6577879f0b02 0x37ec2c383ad0f1d))) (q (q (w 0xc8468585a50a2a 0x160412e8621188a 0x127c26c87ac875b 0x9742d383db075a) (w 0x160443e8d9708aa 0x4c42dd8aef0f3e 0x1882098caef089a 0xe741cb88ed0b46)) (q (w 0x23bc2c0887d068e 0x276c2d5439782da 0x60c1b7839d0b46 0x60e2c087d90856) (w 0x82c2d285150b0d 0xe5c22a81830c42 0x5b4098845911de 0xd0465741318b02))))) (q (q (q (q (w 0x2a4c098418382da 0x1c82098c5810306 0x8146cb8d0b19b6 0x189c26588ed068e) (w 0x12c41b741318262 0x43c2148a16873b 0x1c8460b80e90fde 0x16046cb8b2907ee)) (q (w 0x5a40b682f3068e 0x4c21d6c2a90d5a 0x28b405c43f78d5a 0xe5c4eb84b71432) (w 0x8346cb84cd1526 0x2e62c0816d04ba 0x3c40068b730d91 0x103e0b4816d142e))) (q (q (w 0x109c31e83bf005e 0x10a60b6862111de 0x365c1df840f08a1 0x10a425b8d69084a) (w 0x28bc6b384f50832 0x2e44e486270bfa 0xeb41fb858111da 0x129c6ea40b98262)) (q (w 0x2e400682d108aa 0xeb616884548263 0x10840f7821700d2 0x2c2c0825d1332) (w 0x1a605c88d910d6 0x46c44b8911026d 0xb240348d970186 0x3802034c0b911b2)))) (q (q (q (w 0x2e4154885b02c6 0x23640348131189a 0x243c10b40698172 0x160412e807b00c6) (w 0x394070800d0b2a 0x2e442d88d900d2 0x189c47640638552 0x1a435f806280d3)) (q (w 0xeb2031c0b911b2 0x1a603180b9068e 0x1a426583fd001d 0x18c1a3820511b2) (w 0x56c3c940638172 0x35646a740698ec6 0x30e2db87ac8173 0x160454c8535070d))) (q (q (w 0x1eb403180c30b2a 0x4c426580b88263 0x73c608406380c6 0x12d431085c91186) (w 0x2e61a385810996 0x4c661e82730f21 0x5a4601825519e1 0x16ec27a8131039f)) (q (w 0xaa422486211522 0x2862098c3470b02 0x1eb20f7c1310626 0x7bc1ed849f18f6) (w 0x2e609880b900c6 0x4c622c8bd30f59 0xd1c47685fd072d 0x28b451241ef8172)))))) (q (q (q (q (q (w 0x23b42fe84f51432 0x85e2c080b9068e 0x114406883150f21 0x1eb423186d48627) (w 0xb443f583db0c6e 0x18842dd81ef00c6 0xc562c08347042e 0x60c18a83130f3d)) (q (w 0x109c0f788ed0c4e 0x188405c816d0baa 0x1ed42c08347042e 0x37e43e341ef8172) (w 0x19f447389870f36 0x1dd411d8dfb0d4e 0x17f40f78bb71ace 0x1604154818311da))) (q (q (w 0x2e605c834700c6 0x358a0f7cc990f69 0x17fc3c842178d2a 0xc5619387668627) (w 0x18c5b5838798ea 0x1ec2189c3130172 0xc5417f43978bfa 0x7041398dfb0ca2)) (q (w 0x73c05c81691516 0xaa42fe84f50626 0x1b8c0d843158b02 0xc543ba8d3f0f5e) (w 0xc4c0e785a50a2a 0xaa42c085fd09ea 0x5ec4c04315872e 0x9543ba81cb0f5e)))) (q (q (q (w 0xc4c0e783150476 0xaa42c085fd09ea 0xaac6a34313872e 0x198c32387090dd6) (w 0x1e42155c2cb059a 0x361a189c5ff0626 0xaac5e08c750642 0x16040f886050b1a)) (q (w 0x1c14371831300c6 0x8fc50d43159a7e 0x5a40eb8a8a872f 0xefe33d8994875b) (w 0x361c4c683830e85 0x332c2e483130b02 0xc542778df30682 0x13cc1df85d90b02))) (q (q (w 0xe0e1908c74862b 0x1604476818319ae 0xfdc18a87ae87ef 0xc5618980630552) (w 0x7044748b710555 0xc9c36c82ff05a2 0x18c0f886050b1a 0x1944353827309e6)) (q (w 0x34fc38286e31bf6 0x1db21fbc3150f5e 0xefc5bb43fd89de 0xefe2c0861b0b76) (w 0x23a416883fd0555 0xefc190820518ea 0x1b8c38287af07ee 0x13cc18a82731a7e))))) (q (q (q (q (w 0x18c0f886050b1a 0x300a102c3130172 0x28a40e743158476 0x160430d88ed0b76) (w 0xfde1688c74877f 0xc846e583fd8f6a 0x18c1548273077e 0x34fc38282050626)) (q (w 0x187c1fc871a877f 0x27146e584f51952 0x73e2c081cf0a56 0x127c29684dd0f25) (w 0x1b5c2f185bb0c32 0xd7435086a50fce 0x169428a879b19ae 0x82c5b783db077e))) (q (q (w 0x73c47681830642 0x18c2c082a9040a 0x35ba031c3130172 0x2e6219810f130a) (w 0x60e1588d23055d 0x1eb20e7c4630c29 0x11943d6420582c2 0x188c25a8d8a8627)) (q (w 0x28fc4ee814a877f 0xfe60938b3d1606 0xe7441786650019 0xa041fc440f895a) (w 0x257420781271752 0x365c26583bf0bfe 0x9cc2cc879887f3 0x241467a86a90df2)))) (q (q (q (w 0x186c49e85610eea 0x344066441997f2 0xd241ed800b0832 0x3844488148884f) (w 0x4213840f0853 0x6bc17787810baa 0x29641fc82c905ce 0x12344178c3f0076)) (q (w 0x132c1df816f073a 0x34a201dcd97095a 0x10641fcc1971746 0x99416482bb17f2) (w 0xfe215dc00d02d6 0x10621fcc00d02d6 0xa845fc83f905a2 0x99426582bb156a))) (q (q (w 0x2ad215dc00d02d6 0x103e0b5829f054a 0xf6c61f82bb08a9 0x39c3c080e101a2) (w 0xe6c51d80e5081e 0x12b41ce848d105e 0xefc6cb84cb0076 0x103c2fd8c3f0002)) (q (w 0x132c1cd8a3b01ca 0xe74246882f0732 0xefc6cb803b095a 0x17fc19e8be28577) (w 0x394070800d0576 0x1234417839b1476 0x132c1df803b073a 0x3201dcd97095a))))))) (q (q (q (q (q (q (w 0x199215dc16d0852 0x27ec3ee433d8012 0xacc0be879902e6 0x1be4135827304ea) (w 0x33d435486a70d12 0x214a0bec9051bf6 0x16840be8775010a 0x39c3c088ab0bb2)) (q (w 0x2c02080cd01a2 0xb246e7833d0576 0x30fc1ed839b14b2 0xe741c0848d105e) (w 0xefc01d816d03e2 0xee6cb84ad0996 0x1063a381570ee1 0x1fda066c835021d))) (q (q (w 0x1334373417d87b6 0x70459682ae83e3 0x192c43b898f06aa 0x9cc6b186951a7e) (w 0xcf621184128577 0x8e40e0821705fd 0x12ea10bc2730286 0x1734151810f027e)) (q (w 0x17d426580c50cfe 0x20c6208d410062 0xc6265800f0bf2 0x10041b68a0b0bad) (w 0x17d426586271c32 0x39c6198522821f 0x33606681448733 0x10d408182a514b1)))) (q (q (q (w 0x126c08780988207 0x8d411b8207137a 0x31040b78d190dfe 0xe407283990bf2) (w 0x20c0668103022a 0x43e2fa84cb001e 0xf6c3d685b718f5 0x7b2103c4cb17ea)) (q (w 0x14c02883cd0aae 0x189c11582070132 0x1ac3b740538106 0x33d437c88e51776) (w 0x8d464b823b0f5a 0x126c70c850500a6 0x145404184cb0c4e 0x245c00640538bf2))) (q (q (w 0x14c58e8a9f1756 0x19fc2e682a30636 0xe4087816d0532 0x4fc0728103022a) (w 0x17d41cc80cd01c2 0x20c26686270bf2 0x3201cc4cb001e 0x1c8c3d6405397e2)) (q (w 0x2cc43d640cd97ea 0x1cf40ac8bb28207 0x257a087c7ad0ece 0x4563db87b505aa) (w 0x30b40acc7530f02 0x8ae06c88d6840f 0x22b21ccc7830f26 0x16427a439b8652))))) (q (q (q (q (w 0x64442a8bab02de 0x133453382e701ce 0x16617184cb001e 0x34408b8d0f0b29) (w 0xca435487f118ea 0x1e043d687b704e6 0x164265800f0592 0x25d202cc7910ea6)) (q (w 0xe762958421195a 0x8dc1198c6f1a61 0x10065a28780879b 0x34fc32583cd02e2) (w 0x132c00784cd02de 0x34fc3258400881f 0x2ac46bd84f48803 0x10040b882390a16))) (q (q (w 0x83c30d861f0bd6 0x103c03c84cb001e 0xbbc17682c905d6 0xbb40b786270642) (w 0x9cc67b420f85de 0x358c32586950f02 0xb2410782b71a7e 0x83e17584cb001e)) (q (w 0xade1ce8dcb02dd 0x1643c8820f0ea5 0x192c5a28856841f 0x28ec0688d3f14ba) (w 0x29cc0b88371072a 0x13d428585091362 0xa7c6c18c130b3a 0x9540b782e30536)))) (q (q (q (w 0x3c16484cd0c4e 0x1eb21cac1b50996 0x132c313829b09a6 0x82c5cd439d8476) (w 0xe74179816f1a1a 0x3c31381b5072a 0xf340b743958996 0x2e6a1cec2e70322)) (q (w 0x38e45928baf0aa2 0xf36313839d05e6 0x50c00689590219 0x8dc61c8511010e) (w 0xd240d781bd0376 0x3c26688ab05e6 0x13341e6839d0996 0x326a086c4cb001e))) (q (q (w 0x104a0ddc2330aa2 0x14fc4d841bd884a 0x46c11a871b0aa2 0x132c26680c10282) (w 0x6ec0c983f901c2 0x3c266862717f2 0x46e0b6816b0996 0x3040f681410469)) (q (w 0x132c007800b01c2 0x5045ea8cf88377 0x132c5da800e85e7 0xd245d182348693) (w 0x132c007816d05e6 0x144099810e8693 0x41411a81ed1152 0x6ec17983490286)))))) (q (q (q (q (q (w 0x6f408d842118be 0xa4c6c1829d093e 0xb8c14d8c23053e 0x3c1ca810d02da) (w 0x13343cf84cb0c4e 0x6e00d827680a3 0x1e4410780510ea5 0x78c27a405180b2)) (q (w 0x1660da8e39164a 0x41624f8c2317e9 0x64c4ce8b1d021d 0x78c27a810510e6) (w 0x22f45d6811f0282 0x132c007862705da 0x21541888884820b 0x8d46dc8cce821b))) (q (q (w 0x15cc0b7411b96f6 0x4fc0a0810d0236 0x3c02c8627023e 0x43a086c1050996) (w 0x37ac5fa811b0106 0x3c0828059063a 0x2f3c08686270996 0x414265800f00b2)) (q (w 0x43e313810d063a 0xc740878d4b108d 0x132c00780590c4e 0x4145bd810d020a) (w 0x166265800f00b2 0x2e540ef8c690af1 0x2e242c58dcb09ea 0x1d4a082c4cd0c4e)))) (q (q (q (w 0x5ba028c05100b2 0x24e427a83d30a8e 0x13340828e190a56 0x132c00787b300b3) (w 0x43631c87ac820b 0xe2082c4cb020a 0x94448440318062 0x17a401cc7b30e7a)) (q (w 0x17e401885150996 0x1642d7810508b2 0x362202cc4cb001e 0x307c4ac84f5010e) (w 0x3c2668add11b6 0x13d41c741058996 0x49c59e410f8a8e 0x44c06484928237))) (q (q (w 0x323c28980210216 0x13d426680e50326 0x2c320ddc4cb001e 0x3409280e1176a) (w 0x189c08d81bb1756 0x132c00785af00b2 0x2e920ddc4f5099a 0x6f6004816f0326)) (q (w 0x2e9c51f80b10215 0x2c541d081410286 0x5bc0eb82551a16 0x16bc31381bb037a) (w 0x1334265800f021e 0x340c9880a8287 0x5bc5868141024a 0x43c0a1855b03c6))))) (q (q (q (q (w 0x3c2d7811b099a 0x13d20a1c6270996 0x26740c981bb9016 0x2fbc132420f810e) (w 0x202c11980830416 0x82e265800f03c6 0x5bc4528beb0755 0xc7c058820b0312)) (q (w 0x4940708b27161a 0x133431381e3001a 0x2882058c4cb001e 0x135464c83211bd6) (w 0x8bc3da85e91726 0x132c3cf800f0106 0x340708871099a 0x2c427a8c9b0312))) (q (q (w 0x133402c8143041e 0x132c00785af0236 0x46c02940598c4e 0x50e31384cb001e) (w 0x2e8c6cb84d5164d 0x64c0a18083045e 0x132c00786270312 0x11645a580cc8287)) (q (w 0x47c18688350192 0x51403c810b0226 0x8dc11c81050042 0x326c28989e31756) (w 0x189c27a81431a62 0x1334265800f0b5e 0x4145e7402180b2 0x2c46cb89131626)))) (q (q (q (w 0x8cc04380830282 0x840f180591016 0x132c00785af0236 0x37ac36940c98c4e) (w 0x2e4c2f985f907a6 0x14140c9800d0162 0x78c5ec80c90312 0x3c2d7811b0042)) (q (w 0x365a010c6270996 0x78c0b78d0b0c62 0x2c626586270ab6 0x47c5868bcf0639) (w 0x330a064cd0b1b2e 0xcec153827d1746 0x3c08f8a27018a 0x2fec00640cd8996))) (q (q (w 0x365c041825b17e2 0x3240eb816f019a 0x8408780b109ea 0x3c2d7811b00b2) (w 0x132c26686270ea6 0x145401c402180a2 0x1ed422c85f91c32 0xf9c2ca8c990fee)) (q (w 0x2a944c740398e7a 0x342c0b881c1056a 0x192c0418273163a 0xc43da40599a7e) (w 0x1eb431c8c9908b2 0xd5410b40b18996 0x34415a88d702e2 0x2c415d8117028a)))))))) (q (q (q (q (q (q (q (w 0x192c02c87b30df6 0x13343cf80831a7e 0x843c882730f5a 0x132c00785af0f02) (w 0x35ca010c0ff00a2 0x8401c4059864a 0x1e7c02884cb0f5a 0x13d2010c4cd01fe)) (q (w 0xe60068bab03ca 0x14604381930471 0x1264017883b124d 0x1e7c616852b12ea) (w 0x3260fe81028163 0x1e0c39f82cf06c5 0x32405884650e3e 0x7f4266879f0ea6))) (q (q (w 0x249a058c4cb0042 0x25d4172802f056e 0x33654b8e190a56 0x184428a82c9188d) (w 0x33d437c825110fe 0x40e6d0873e81ff 0x33438f80ff81fe 0x8406481fd185a)) (q (w 0x1e7c05884cd0996 0x13343cf40b1899a 0x33616f89e08193 0x1e0c39f82cf13c1) (w 0x17a2082c1fd0eaa 0x3212087c3db12ea 0x125c087845903fa 0x132c01084cd0162)))) (q (q (q (w 0x1d4c047873c8163 0x27a43a9408f8f5a 0x84047410f8f02 0xa7c0b7408f8996) (w 0x96412a8e191366 0x1e7c0fe80fe8287 0x116461681430e3e 0x2c401084cd0996)) (q (w 0x43207fc08f0eea 0x132c01087b303fa 0x371c3c040ff81fe 0x32aa105c1fd0c22) (w 0x33640b78b6104f2 0x82c16b8191099a 0x8ec265802103fa 0x1dd407f825504b2))) (q (q (w 0x1eca047c0b1011e 0x1bec26f40b18c72 0x2d1c35c87b281ff 0x34e436b87530f5a) (w 0x13343cf80210996 0x8ec32b8c848417 0x1eb45a3810f08ca 0x8426587530f3e)) (q (w 0x2b6a087c20b099a 0x16c44f6420b9076 0x1b2c3f387ad1636 0x36469c8d3f0d52) (w 0x843a9420f8f02 0x1e7c08783b7041e 0x43e01084cb099a 0x173c27a898b02dd))))) (q (q (q (q (w 0x8ec4768d950842 0x127c63a86110642 0x83e3d68b47133e 0x1fca10bc65d1b01) (w 0x1ef43df87dd0dfa 0x37ec353821702c2 0x2f4c65187bc842f 0x83c10b849f077e)) (q (w 0x85e5858a04841f 0x30b410782df0f69 0x328c0be8d90841f 0x18ac3e0816119ea) (w 0x1ed469f87e705be 0x5f63cf8c2d041e 0x1fdc1ed8b890df5 0x5f43d6846502c2))) (q (q (w 0x132c010808f021e 0x83e0648627099a 0x6b413bcb870979 0x21b20d6c2631a0e) (w 0xa9425d888717c2 0x34d409f842d011a 0x2a0c44d8c8d1c32 0x5bc232816105ca)) (q (w 0x6b4295825f0f5a 0x43c0be82190476 0x13342658021011e 0x23610780c90c4e) (w 0x2c209fcce31141 0x4fc18987ad040a 0x5f410780c9011a 0x189c2658021011e)))) (q (q (q (w 0x9da046c4cd021e 0x1c01c413f831a 0x2c4439a8ce31912 0x43c0c88239099a) (w 0x164a01cc08f0106 0x13d40f28b6113aa 0x8e40b78039150a 0x20c12b8b11163a)) (q (w 0x43c04784cd0322 0x1dd404687528073 0x18a4010c0390042 0x2b0a046c5ff0073) (w 0x23e0928b27045e 0x34e2087c2d106b9 0x38245d5417d888e 0x320d6c0870042))) (q (q (w 0x21c439831704fa 0xaca102c22f010a 0x344070820f9b8e 0xb6c19e800d0182) (w 0x192c4518c8d0bea 0x5c44398d3f0c4a 0xa6c15182950542 0x1d240ab810e8183)) (q (w 0x2c6a12bc78d0ee6 0x16f44568bf512ba 0x37ec3f386a704ae 0x3043da8ba31a7e) (w 0x5bc102832109aa 0x20c0d681890322 0x3060468087010a 0x6261db8b9f0019)))))) (q (q (q (q (q (w 0x6b65cf80e510b9 0xc34102c0510019 0x52c12bc125024e 0x21cc0a542638042) (w 0x23c10242778326 0x18040f1880b172a 0x178c159878a811f 0x145469f87e70c96)) (q (w 0x16ec2e8836b1362 0x9f405682f5054e 0x624068800d173e 0x8404784f51832) (w 0x84607819302e2 0x6265cf8b66815b 0x143428a85870f69 0x30b4102ca5d06e2))) (q (q (w 0x13d43cf8189076e 0x8e40f08021011e 0x14345448c1a8313 0x81422c844506e2) (w 0x34fc3638021076e 0x13d40c481ad0f3e 0x8dc0b58021011e 0x2b4010814d01a2)) (q (w 0x5bc6208b1e815b 0x98c04784f5015a 0x2b6010808d0182 0x144c132802b1915) (w 0x8411b8b651756 0x29ea0c4c4f5183e 0x6220d6ca031272 0x2c320c4c02104ee)))) (q (q (q (w 0x3624047816f04ae 0x624010860103c6 0x233a047c0c1015a 0x30404781910376) (w 0x1dd2047c7750042 0x158c30e40c18d2e 0x6ee2658b808313 0x2f1a0f1c47d142d)) (q (w 0x8160aa80fb81f6 0x95e1f882510b31 0x1f52131cca30f31 0x14dc415427795aa) (w 0x179c2de827684f3 0x15dc29e429b8bc6 0xa7644e8583113a 0x26046fd89571669))) (q (q (w 0xda45848a48853f 0x36419542a186da 0xb946648b868547 0x69c54042a782da) (w 0x108215bc32914fe 0xd84087823b0642 0x1b9431242f385a2 0xc460fa867085eb)) (q (w 0xc4e1538ccd02dd 0x13d2195c33b1a3d 0x1704292433d8c02 0x13721a4c5e70bca) (w 0x22e4401436987ba 0x133c616899e86db 0x19e21c7c49f0ea6 0x132c3d6439582d2))))) (q (q (q (q (w 0x258c48d439d968e 0xeae0a986d88743 0x31d21e6c15d05ed 0x33d434e8cd51afa) (w 0x355457f836e87a7 0x105c5b183f99b62 0x145c4bd83e5126e 0x261c3c28647100a)) (q (w 0x8940d18cfd03ea 0x189442588a3044e 0x91466d83d30516 0x68e10c8ca3076e) (w 0x1abc3c1841707f1 0x59c1ef83e507c6 0x1e1410082dd100a 0x18944518dbd0f16))) (q (q (w 0xedc66d828b048a 0x2c841b943df8432 0x1f544ff8bdb0f36 0xee21f1c3b71a0a) (w 0x36041f2838d083a 0x282416683e310b6 0x1cc03a8e0107be 0x1894651828b0346)) (q (w 0x33d434e8d390dae 0x20020d1c7b307a6 0xba457543b98e52 0x79e0f388e887a7) (w 0x2f621efc021119d 0x1ad463d43e38236 0x1cf427e83e709de 0x17e401885150b2a)))) (q (q (q (w 0x1e7c1ba84cb0f5a 0x189435d8d3f0dc6 0xc626680210f5e 0x1fe40b88309185d) (w 0x1bec41f87b100e6 0x37940b780630afa 0xc2617787af09e6 0x16ec3178e270c15)) (q (w 0x5dc28a85f1103e 0x216427787f909fa 0xfe669f86e31ac6 0x156c0ed85590729) (w 0x5bc3db83f90f62 0xc4177830905da 0x1ebc1ba86250d76 0x1e7c313802109e6))) (q (q (w 0x3c3d68781099a 0x116c3da87530996 0x1eb4231846108ca 0x116426584cd0f3e) (w 0x76e1d187a28063 0x249a184c4630c69 0x137a1cac975005e 0x189c1f143f988ca)) (q (w 0x31e1dc80c687c7 0xee60b78cb717d9 0x204a200cd7d0af5 0x104e3e5840f99e6) (w 0x2761ed823b0139 0xf3220cc4ef0f95 0x5ec15143cd859e 0x20626480808547))))))) (q (q (q (q (q (w 0x108e2658c55123d 0x2ea2212c4c912d5 0x132c69344278996 0x10ae2658ae68853) (w 0x20b2216c4cb15dd 0x132c2cf44338bfa 0x10e66d58d4e886b 0x21ea1dcc5ff0771)) (q (w 0x33ec32a443b8996 0x113626585ec888f 0x31a0cec4530339 0x1a5c05640c78bfa) (w 0x4e60058138815b 0x3802229c23b194d 0x1a9c653835d04a2 0x33043e6435d9bf6))) (q (q (w 0x12363e787870f2e 0x2332249c5151905 0x394006878d1606 0x54c3af80e101ce) (w 0x34ca24bc2670ee6 0x90c6da44998996 0x129e0c88b528937 0x1f0217ac2f518ad)) (q (w 0x12ae0a684cb02b6 0x10f44b889970e31 0x16c4706443d81b6 0x3645ce86a91a72) (w 0x16c415844ad85aa 0x221a158c2d10bca 0x1fe2258c127023a 0x3e43d58c7102e2)))) (q (q (q (w 0x22143e787c9029a 0x1f0225bc05b010a 0x8e225dc4cb00d6 0x16c04284bb096e) (w 0x4743b98bd50476 0x12aa02dc1270f3a 0x16c65387f1092e 0x2142588bd50476)) (q (w 0x1dcc093879d022e 0x12c44c8405b823a 0x1e34093879d022e 0x50c1ca405b80b6) (w 0x181c3cd43958a56 0xab437c87110652 0x29fc3a4449799ea 0x12de04388248957))) (q (q (w 0x12ee3af82df0fa9 0x2b5a25bc0f5096d 0x133468b44c9874e 0x34c3cf875b1166) (w 0x191431f809f01b6 0x34e3cc82530646 0x12617f80490601 0xc9437287050555)) (q (w 0x189469f861109de 0x1f2c4c3899b194e 0x235c1aa82fe8603 0x34fc6fd864b0ca2) (w 0x11c30e44d384e6 0xcdc0808ca6808f 0x141659f87748203 0x33b4145838b1761))))) (q (q (q (q (w 0x1a74368835f06c2 0x13e627c85b48717 0x14366f78a6f1365 0x34aa29dc52b1abd) (w 0x164c59f453d8c4e 0x21dc411810e8a7f 0x149629285e28a87 0xb122a3c57d1011)) (q (w 0xebc63d4553978a 0x34e435e83dd07aa 0x155e12f8cbe875f 0x166c2cc82010715) (w 0x156e64f87748ab3 0xf5a2b2c8830ee9 0x133402145678df6 0x133437b40439172))) (q (q (w 0xfec3f483a08ae7 0x32d44ec43a1899a 0xec2239c4cd08e6 0x37921d8c9310d8a) (w 0x103c3c945798906 0x58c3e0440f8f76 0x13344a5457b8e92 0x1d040b187b88afb)) (q (w 0x13342b9814c8b03 0x1dd22c2c0f70b07 0x1334273458991aa 0x8e40da80788b27) (w 0x5e440c41b5846e 0xb4c27b86df0c86 0x133424184551216 0x1c146fd86890b0a)))) (q (q (w 0x72444387751a7e 0x9cc09a89910386 0x27c08b80e9131e 0x27e3ba8129017a) (w 0x19f41eb809d044d 0x1b469c8dfb0d7a 0x634084837102de 0x24ac4a289b902e2)) (q (w 0x27c3c08687125a 0x1334645877500d2 0x11dc241807301d2 0x2f450b84810fde) (w 0x5343908d970252 0x52439080e9099a 0x1b639080e9099a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980599024),(1,886435798775119776134115835951),(2,224851335921670),(7,123160269013145),(13,76473782007651037207789600),(15,9298244509318241558704),(16,1892575),(23,123159598211216),(24,14966767705),(26,6936682921528952774796),(27,3210107309380807507974),(28,2048231),(29,1139532212229767201),(32,1116978479159509025),(33,14429692049),(35,37480648475195075696345126),(36,1414163272303001611),(37,22669499174299319677575208),(40,127005338452103),(41,842257252488396934),(44,61479310120980861655055242699146149928),(45,1135003323767808124),(47,76473450479738993033724076),(48,990878239617589387),(49,139104395567159),(52,1008908581581832225),(53,53330273763357),(54,8265109721206815277089),(55,9335174030110903509197),(60,98967926169768),(62,9150621010532305518689),(64,123709487816849),(70,16980435131),(71,1040449174217523246),(72,9261238417431947583635),(73,53198934853679317580349574),(77,7674638264415126954119),(83,777520038636113978410867761199),(84,74962034730071763123576887),(85,13652112894997371207764),(86,9150625494890412630188),(88,131947905613856),(89,16846266539),(91,626472923480504639755627323545),(92,547234787217611050929297162374),(95,116010826260627),(96,14429937710),(97,15033663521),(99,139104396075234),(100,1826902),(102,544961395582771217),(103,4340960596166344098156036932944019),(105,326701980344701921864874975172573725278214),(113,120906233110589793607516210),(117,837770147750158471),(121,8486502191233452327059),(125,968376186748395655),(127,1585399016740028448),(128,563003281882980378),(129,8264825971336050040848),(130,8264961083726608728111),(134,123152886333472),(135,1441218405239021600),(136,36890458415883496521294012752573137040),(138,1135043451445239833),(141,1126002723395068043),(145,6899906541816393212043),(150,37480722275687667310362664),(151,86322065784966),(152,123159865688096),(154,481917599413035034),(156,67102319775117888913080459),(157,4462655056206179551408873255616652),(159,1121523313157791913),(161,9187564043225642967215),(163,9335174029561080242357),(168,8228090126223656927371),(170,74962256289212361784475745),(172,1135043457754267736),(175,53332219731985),(179,222104838832168),(186,13208413754460539248678),(190,47834259308566),(192,8855446063957603205152),(193,767611684168065468537604784168),(194,6125540256393235927987932551790632),(196,563012083009773610),(206,76171219020307546051502214),(209,9150666050926557913120),(210,891425031574052344718489616454),(211,777458383419313632872713560110),(214,9298280541963484414166),(216,13208350699117684908079),(217,999917327326847110),(218,833264898855452814),(220,549711876185148496196490444952),(221,123707608768662),(222,8892371074009718390919),(223,1121499123834839191),(231,4464621029226963460152),(232,9150593952648576835612),(233,777516413555760094553181634604),(236,132502896615563),(237,8486511197880870289497),(241,123709488251033),(243,9335137998015013806219),(244,85772108693537),(247,1116946039740956704),(248,14429593735),(249,1085496714558021798),(251,130303873360038),(254,123155504037921),(258,5030631862445897198256961233477729),(259,9298276029016866996376),(261,626472924403049035414726164632),(263,1396199451059863574),(264,9150639005135377129515),(267,1072178182281104295121545068558),(271,8855491099951259574315),(273,1360149213027319846),(277,11437373171306854801433),(288,13577348635934796931113),(291,62129386676241),(294,5132068675008150598438717417259160),(297,1080966175620202557),(299,1657386792527863825),(305,8855274856800871374880),(308,25841274978329),(311,123709555400912),(312,11437373171306787553299),(315,9298276029016866521177),(316,9187564034427402395801),(317,968375087236817043),(323,9150422813660022513722),(326,321),(327,123617277250579845555224608),(328,175933739204664),(333,931007081019835672894481694776),(334,76171477306276165736333480),(335,8486322008206633984042),(336,1085491220154261661),(337,93696215596118192817561625),(339,1121499123834855559),(341,61484056214735868069710193856604463148),(342,4026990640),(344,113650464570084781338320918),(347,792376530431646556752827498528),(348,136903359135890),(349,6456999969384713953306),(352,7464223873909382567510261274902572),(363,12415533088),(365,111230362932560310414999606),(377,96723400707168341942788128),(378,58830852251686),(379,1441182670238515217),(381,8634112140176970268700),(384,594281945149964563470143062048),(385,1139513522344231051),(386,130872972157213357795311663),(387,9298276029012705771609),(388,12987052816778589241376),(391,8634112156669644849190),(392,32038784983802034270830602),(393,1121499123834781831),(394,1121528814205984817),(396,75566497648920365718945964),(405,9224214309501433757843),(406,9224430507026921242763),(412,37478951172067865624117276),(414,16846184635),(417,139103120613533),(420,7626485626316221622787699097608236),(421,9298122867041077305433),(422,9150666008039900545056),(423,5111781306087448420074736876699680),(424,9664077871),(429,175925887434800),(430,9150404794864540024864),(431,175925887369248),(432,175925618933792),(433,62126165327889),(434,11806479223651947511833),(435,220457719136328),(436,1585320401323008032),(438,118209782194321),(441,1116992773615460380),(444,9187519002281500024982),(449,12684034080),(451,85765866848288),(453,8356649896469945385721488038264864),(454,1585329197751697440),(455,1117014217985294433),(457,9187478466036227449016),(458,623997044324473767417009791120),(459,59485386977857125768472550465236992038),(460,767590531065842693005772259353),(461,68727597662267),(462,14966521889),(463,1080959577744703520),(464,139103322169489),(465,8486511163792654278743),(468,69521425950599285541626006),(469,1441184320109912089),(470,8486344547104082747565),(471,53331481591822),(472,623997043734132916663917093008),(475,136351656902713),(476,9334894775044209459368),(477,1116994972370288697),(478,14832722058),(479,139103053217825),(480,1139547610023633080),(481,76473708761182572614697112),(485,1135025315341852705),(486,1441182120482643985),(487,85771571437601),(489,1121498574078992553),(490,183623811153934),(492,3948067150367910387726),(495,1040455773099319471),(497,8670987650767372337327),(501,15200626076826045120544),(502,76473450479738993235148974),(503,1085468127255675049),(507,66524480462880),(508,12986944724889504055321),(509,139103322177681),(510,136343468826656),(512,9298276037810811961432),(517,130872714015360478022664247),(519,70730425426523139070091278),(521,72544182757539843632652302),(522,8855450587356694986896),(524,1080992560946405475),(527,1058448728716075162),(528,1139543212648005808),(529,139103322169552),(530,1121520016703504534),(531,123707340308633),(532,123706803437713),(533,139104932864208),(534,139104395993304),(536,9187559539076595622088),(537,1139543212648317130),(538,9335151503315935133873),(540,1121528813467713693),(541,9335174030110500782264),(542,826973266125254944301039149079),(544,1540287703315832914),(545,1540279456911474710),(546,12618689922693643943958),(547,8633913992795529773191),(548,1139543211641364653),(550,76473745632147224539922617),(551,118761685926038),(553,11878760480),(554,9335169516060881649697),(558,1824024375511933004),(563,911191878703055561616668893287),(569,68010084208611122906071180),(580,12987624804171660402720),(582,792357796619918102712984354848),(584,950361788238839958),(585,1612416770911330407),(587,74960263567914511593046064),(588,123705595404427),(589,166029410254865),(590,614085967522769794793001386134),(592,108205650081569638345097286),(593,1837521980522823709),(595,9187564043223428407471),(597,96723363376734269283237904),(598,544983939262373913),(599,8302034749397180588172),(600,138548868112445),(603,123707340480647),(604,75564800543959784178663558),(605,1135043455740772409),(606,1040433780853498025),(608,837755302798901281),(609,871585959133831136440144814112),(610,1585333595798052896),(611,481941790816395311),(612,1630361895557357579),(617,265742617403465750),(618,103916399558813),(620,544988887400505424),(621,1585320401323098144),(622,1585320401323032608),(623,1585320401054597152),(624,309521583996839002460630941736),(625,118209782366265),(630,8486475169636829028506),(636,13651113089833116254247),(639,9335178522162168692904),(642,1040432681274490926),(646,9187577559523090161840),(654,8486502191231237505158),(656,1053969871657164975),(657,1121496924475826326),(658,62476170260689030679217743843805241388),(659,111230326025557511192182801),(662,9335137995815923720368),(668,1932170689885429782),(669,9298280541963484070064),(670,8670987650766634082443),(671,1040432131384664214),(673,4464382314254637989914),(675,8855495625552797491373),(678,118208037208198),(681,100617462005910),(683,1085494517749325969),(684,68462706006797076615730139628048875552),(685,1058441029919817774),(686,118761685827734),(687,1139539913509257386),(690,1044962120432017454),(691,1504334223447212046),(695,33853944816841031007174696),(696,7383589410300383433029353218596896),(697,14429577351),(700,1139547609352282265),(701,1135030261064368161),(702,118210788769938),(704,1035951069262037025),(705,14429634695),(706,1761415),(707,66527433523256),(708,8633913987295756763182),(709,9187564043226314358957),(711,237499880882190),(712,136904298914000),(713,123709823836368),(714,9664471073),(715,1657386792527921200),(716,1657386792527724592),(717,1657386792259289136),(724,1121528812326477993),(727,1040432681274695833),(729,112443752373287389384835154),(738,113644783112542010760421404),(745,9224489064268377325748),(751,4464621025927287398432),(752,1040455771220271273),(753,1693419988130267192),(755,1693419987324829752),(756,131956428898385),(763,1121523865061097589),(774,1711436585662906428),(775,1711436585126035516),(776,3758489632),(777,9298280541963484373192),(778,544997684231733304),(779,16443482301),(782,59380809392170),(785,10470228001),(786,424),(790,623997044324487282064853688491),(793,4169401058205423108110),(795,139103322177693),(796,62128917250080),(797,11806956639300933353504),(799,213856219643910),(800,1666400589724663858),(801,222652312666118),(802,213308745809960),(803,224853617901608),(805,3449143),(806,8892344075504785424541),(807,2810167),(808,3547451),(809,463901001343385614),(810,8633913992795529773222),(812,3186967),(813,3186971),(814,76473782453520594389696537),(817,220455571390504),(819,3187043),(820,7785300018),(825,32038452888361113923944458),(830,3547439),(832,3383607),(833,1121528812863414441),(834,14564253847),(835,100617461899411),(836,3547447),(837,36269877760486248263516184),(839,623997044287575754777094971572),(840,3350841),(841,3383611),(842,3416379),(843,14429937839),(844,13208332681419566800943),(845,76473782579670868758519963),(847,616566985867709923647262515232),(849,1035937327380496551),(851,3547457),(852,30790016974870),(853,69520097645399546329940136),(855,222656742391880),(856,1441220604195176496),(857,224306009833544),(858,100949217066446112716030022),(859,13577366650333239713809),(861,3481935),(862,3514703),(864,3187027),(867,3449175),(869,3514711),(870,61147003124512628533347499552801423432),(871,4612231017761558331496),(875,3514721),(876,1441184320109936669),(878,911200040096166724809433808943),(881,3449191),(882,3481959),(886,3416427),(887,3481963),(888,8560329705972183736494),(889,139104932864145),(893,16106922065),(895,103915594293390),(896,1657391190909968401),(898,3449203),(903,7896026202252887867535),(905,702640715096104976),(906,11142617126028152455182),(907,8539201488538781780368222090264616),(908,1837521980254511180),(912,123155772538913),(914,132502963200105),(915,9663946781),(917,75566497644411818020651146),(918,1058448728514576526),(919,1058470169796796589),(944,124528251687765581851000857),(946,7896044216647773003834),(955,747783489994383623398969696294),(956,1080959577744670752),(959,9150548930945954291766),(1003,12322934004627232448586),(1005,563012083009585200),(1006,1441214007192518703),(1007,9150621011627119288416),(1008,76473192009125538680750227),(1009,72543814282076662012780625),(1010,1040432681274458250),(1011,3449209),(1014,76473745654671270729228504),(1016,32989308665882),(1017,66528238829624),(1018,122058072793223),(1019,53332220182560),(1020,58830784872486),(1021,544999334170386520),(1022,100615380738099),(1023,8486322008206566809616),(1025,118209782104209),(1027,37480722275694266527842348),(1030,11142297321521979711530),(1032,8265145704920300388390),(1034,124523824041332732282142752),(1035,118209782169742),(1036,1396182408629731366),(1037,968374536876736646),(1038,132506722082992),(1040,1116971880478531599),(1042,15100723342),(1043,1139543212648366288),(1044,1044962122311065775),(1049,14429659278),(1051,9187577554574884929689),(1052,1085491220154351817),(1053,9335174030110903435433),(1054,76171514195260714602135752),(1055,1504328733740892174),(1056,10537361542),(1057,3099395317540793450536),(1058,139103322218696),(1060,118209245290641),(1061,3481903),(1062,4611951761595419590678),(1063,463901001410535438),(1064,132506252443793),(1069,1117015865104793657),(1071,213310893555784),(1072,1053928081825701947),(1073,96768432914478),(1074,16980361403),(1075,122057535996043),(1076,122056328028307),(1077,122058341294227),(1079,842269349062525062),(1081,12550627462),(1082,999901933358727307),(1083,1414163272303042586),(1084,123709554925713),(1087,202317723664401),(1088,1085494517078286505),(1090,1040432130981970062),(1091,138550948626493),(1092,68722698223645),(1093,1035930179346415677),(1094,1135035759427665981),(1095,13208413754460270542886),(1097,1053968771675086944),(1098,116560246309013),(1100,8191327264458348347539),(1101,1121523862846480534),(1103,55616786497414924738887814),(1104,75264524642103368145567896),(1105,3481969),(1107,1040428282691068039),(1110,68727597662268),(1111,102265051635847),(1112,833263249520951440),(1113,14429667481),(1114,126447528566823),(1115,126456051392551),(1116,14429692051),(1117,13577348635934797389872),(1120,118210050629785),(1121,132506252378321),(1122,1918659564040838266886),(1123,32340684347767820887670790),(1124,1396182408629755942),(1128,123709488234649),(1129,828762946816860199),(1131,1396148323836420118),(1132,136349642858551),(1134,96723289783476537746980896),(1135,13208332681418425950255),(1136,1135044010866090200),(1137,1126029114626760843),(1140,1139543212648317098),(1141,76473192009122789901680778),(1142,9335178537559492362413),(1144,626473224678649094022084427801),(1145,1126002723260850315),(1146,9298244509318174744777),(1147,8633913992245169840270),(1149,481918149437308975),(1150,626473226634521953468650070161),(1151,14429937811),(1152,1035949974918717653),(1153,8855473083357954695207),(1154,131951059410991),(1155,14020088508102268911645),(1156,62129386946608),(1158,13577366650333239574575),(1162,1013431976446304467),(1164,1080947483117223969),(1165,123709622509772),(1166,136904298930380),(1167,123709488234700),(1169,83016886444082),(1171,1135044010866049236),(1172,13577857559735456055400),(1173,122058140213395),(1174,122058072965267),(1175,9261387053816064991401),(1176,138555176919241),(1177,1657386792259289135),(1178,136903694032953),(1180,9187564043226314383574),(1181,9187577558973267247304),(1182,129204361674891),(1183,12987070831177165438993),(1184,8486326530506415587462),(1185,623997044324487282064853745838),(1186,1035949972368244883),(1187,122056126636171),(1188,1504264402646474766),(1190,544983387359035417),(1192,9150598492536249622680),(1193,108208048433037489553850406),(1194,123709958095049),(1196,119311374540934),(1198,123707608735891),(1199,68727597629496),(1200,1657386792527863855),(1202,7785431122),(1203,1657386792259026961),(1204,127007620407462),(1206,1441220603993653277),(1207,36574175471421786637598734),(1208,15090940898555117887506),(1209,13356005721448725102666),(1210,1121528813870252208),(1211,123709622419609),(1212,132502963167313),(1215,11806461172968749006865),(1216,26391433527334),(1217,842273747645841542),(1219,66524144861216),(1220,84672462856331),(1221,1085494518957400233),(1223,32439284351002),(1224,32989308706842),(1225,12322888965331752198158),(1227,183624683593798),(1228,1085489567732277393),(1229,68723436552224),(1232,8486502191785355919560),(1234,9187514500331140153544),(1235,8486331036855090659496),(1237,68723436568618),(1238,1121523315976634537),(1239,563012083009781840),(1240,1044962122311319752),(1241,1121530463808970968),(1242,76171514195260712118812839),(1243,96768164479022),(1245,1630361895557636173),(1247,14020088505352482938909),(1248,9224457507731615899821),(1249,123709958037712),(1250,1121528814205984976),(1251,11806425144171730042905),(1253,15101264077),(1254,123705394077835),(1255,12618009843414642122777),(1256,224858516987944),(1257,999920074092609675),(1258,12282159242),(1260,67103500510853794400239756),(1263,827016490277817631779909394449),(1264,30789479956497),(1266,15101264080),(1267,9224218816401273946282),(1269,15101296856),(1271,792729753094414482),(1272,203426093613138),(1273,563003285104230429),(1274,1139539913442271385),(1275,13208413754460539248727),(1276,37783101318056363772248104),(1278,14429913271),(1279,563012079788089376),(1280,1121523865665241272),(1281,9187564043226314358984),(1282,130872972157180921396854798),(1283,1058448728984338571),(1284,544997681010171936),(1286,62126433886240),(1287,123709823844560),(1288,66498742345067553988214924),(1289,75264524664630714949877934),(1290,2048215),(1291,118761685926041),(1294,130868396936808676827742222),(1295,747786514375157185341655736334),(1296,9298276029012973977660),(1297,14020088512500718198876),(1301,15772401851),(1304,8191327264457341984921),(1305,1540357522304196630),(1306,96723215973965194959642656),(1307,198465338834984),(1310,139103322112157),(1311,9224214310052061986962),(1312,12987052816778924843040),(1313,8486466123397393989648),(1314,16106528815),(1315,101167351947411),(1316,1085491220154384596),(1317,8191300207120281772121),(1318,1040453572062797962),(1319,13208337187767973240879),(1320,132506252443863),(1321,122060220801225),(1322,203426094538802),(1325,999895334879699079),(1328,8560329705972183711912),(1329,837770147146154130),(1330,8523233532199885226119),(1331,127006076756103),(1332,846779545692618803),(1333,74961702850856957110714520),(1334,9187564032779745624237),(1335,136903762043084),(1336,12987070831177098764368),(1337,1044962122311344342),(1338,136903761952921),(1339,614090803336760244048189653136),(1340,9298280541963484373208),(1341,1135044011470029001),(1342,9187564045425740357849),(1343,1441220604195176480),(1344,1441220604195110944),(1345,1139547610493149365),(1346,74962256293718160435437736),(1347,13208918221938892398639),(1349,8486322025807343861928),(1350,842273746773524627),(1351,12987192428367037726752),(1353,16980467934),(1354,1504280897536057424),(1357,1085491220153868441),(1361,15100723215),(1363,508963388580306958),(1364,96723363809133159824875552),(1366,827018908129600988872463540271),(1367,1121530462130856089),(1369,8486466127797655748697),(1370,4564091871487851971928147270697094),(1371,9187564034978970435768),(1372,9187564044322335940742),(1373,1139547611365736648),(1375,1085496716772614289),(1377,75566054927062595078873230),(1378,12323506031606749069326),(1379,1139544862318485724),(1380,1139513522277163178),(1381,224857711607857),(1382,13208413748962376736809),(1383,9298280541963484332243),(1384,1139543212648243404),(1388,9335178537559492624589),(1390,1121523315305160857),(1391,9150666047630171045977),(1392,1040432123062132782),(1393,9150593984536695742522),(1394,122058072866963),(1398,76473782584192613549408465),(1400,1080943082922696719),(1401,1085495068377948360),(1404,837770698043064486),(1405,13872496536165609562167),(1406,122058072858766),(1408,126458199146510),(1410,1441220608355901472),(1411,117276946601783268303298598),(1412,123709890822301),(1413,222104838873135),(1418,1085463729074946190),(1419,8486322025257252274310),(1420,8191327264458348617875),(1421,1693489813695692916),(1422,1085463728604979342),(1423,1044962122311000233),(1424,123707608768654),(1425,1058470172212674698),(1429,8265118744350733107257),(1431,134702389682322),(1432,79171347480608),(1433,9150670557827942441133),(1435,75564763632450092297044119),(1436,98416425255046),(1437,6125438744705404038538038238920710),(1438,9224214310052397531275),(1439,1040432681274695830),(1440,14429642890),(1441,8523413684433464967302),(1442,1396148323836420134),(1444,69520097640890996886749318),(1445,76473782561663618685304988),(1446,8707921675161204768911),(1447,72544146395566073649102998),(1450,1360113478899384337),(1451,69520097640890996886749327),(1452,127008760782983),(1453,11806479189566281744401),(1454,963870386017198219),(1455,999899732926120074),(1457,8486511180284925698087),(1458,1121528813870399654),(1460,10268893322),(1461,16643465271),(1462,6125540257300004097690147737665578),(1464,15704318051),(1466,122056327938187),(1470,62126433763345),(1471,1008892086827352125),(1473,70729023460508926341406892),(1474,9335174030110903435477),(1475,1121499123901980838),(1476,1121528813870252205),(1477,122057535963271),(1478,122057535987847),(1479,102816149790859),(1480,56826413423925238221193362),(1482,129205234262155),(1483,9187564045425672847533),(1484,202317723697169),(1488,1008891538548326433),(1489,11745247375),(1492,122058072866969),(1493,1040455773099180166),(1499,9335169526511208620205),(1500,15054128499941815549984),(1501,1657386792259428400),(1502,463903200903553035),(1503,136349643186265),(1505,32989040082969),(1507,837770147750133895),(1508,15101296841),(1509,1139543212648366256),(1510,8302034744999134077076),(1512,76171514195260712118837398),(1513,53332488683552),(1515,12322934004627232448526),(1516,1058470169796796554),(1517,11806479219253095694365),(1518,6899911046515867697290),(1519,9799082127),(1520,138548934877277),(1522,9298172445126060310684),(1523,136904298659993),(1524,56826413423925238221193367),(1529,138553297805468),(1530,138553498763357),(1531,1135030816055304348),(1534,123709286916241),(1535,96768768532615),(1537,1121528814205984944),(1538,9224457533572756398253),(1539,9187577558973266985127),(1540,1121496924475957398),(1541,123707340333203),(1542,84672462856327),(1545,1139544862318485692),(1546,9335174027362191507637),(1547,132505379938449),(1549,9150666052578712469672),(1550,492749472607348385689250130003689879191592),(1551,1121523315976298665),(1552,837770147750289561),(1554,32438747373585),(1555,8855378519866314449039),(1556,8264789916148537090080),(1557,1117015863091470423),(1558,1117015867252736089),(1560,131955691233424),(1562,8597218688323234226386),(1563,1008908581313396769),(1565,9335178522162370076818),(1566,128658296438834),(1567,1085491220154228889),(1569,118210050474118),(1572,96768433111086),(1573,11585609153591711776815),(1574,122056059527303),(1575,1130521717258764434),(1576,96722330548270654896406560),(1577,1116971880478548015),(1579,1612347497450889254),(1580,9335178537559492665549),(1581,1139534415682797725),(1582,702640713217220636),(1584,122058072891539),(1585,579418809391159452893722058894),(1586,1612345848116207654),(1587,101167352160403),(1589,72846414752945283790135462),(1590,75264635318068610969821394),(1593,74962293209700666021634215),(1594,4026990624),(1595,1058472368484507787),(1596,9150666051479267508390),(1597,53332488618016),(1598,122057536020619),(1599,123706803404945),(1600,76171514195260712118722727),(1603,102266863665287),(1604,828762948495360138),(1605,122057535963281),(1606,136904768463029),(1609,8117414168678488023180),(1610,1044962122311319761),(1612,544988887064903712),(1616,1035946125889290374),(1617,62126165450784),(1618,32439351566358),(1619,4026925088),(1620,9335137998015416565948),(1625,132506252083345),(1626,1013431426757615773),(1627,842273747646120104),(1628,138554908500148),(1629,4868328016752475135566624815448204),(1632,11806479223651947700256),(1634,75564763632450092364177562),(1635,126451085828138),(1639,9224218816401475289258),(1640,101167351849095),(1641,136903225057464),(1642,1441214007192444960),(1643,1116994974383554617),(1645,14966702233),(1646,1135044010865787060),(1647,1040449723772100783),(1648,8634116675670220660911),(1651,136354474958935),(1652,824254950418882710),(1654,1585329197751664672),(1655,837770698042949779),(1656,75264524642109965081100456),(1658,413),(1662,9150620988537844391975),(1664,202325776801809),(1665,75264635363109005356892328),(1666,139103321661585),(1668,828762948562706598),(1669,132502896590993),(1671,96217603424401),(1673,12683968544),(1676,98967926202513),(1677,1837537373954220104),(1678,32438814482449),(1680,1008885487811043375),(1683,122057535996049),(1688,1040455773099180175),(1689,122056327962763),(1690,1121530463808970936),(1691,132503232192687),(1692,428),(1695,420),(1696,86321931640974),(1697,9335137998015349202993),(1698,122056328003718),(1699,112443752373287389384572978),(1700,162181455118376),(1702,1139543212782157992),(1704,136905372737756),(1707,58830449360938),(1709,132503030833198),(1712,563016481458970683),(1713,416),(1714,9187564045425673085073),(1717,1085494515534741673),(1718,1085491220154286256),(1719,995412625906122888),(1720,1121520017173250205),(1721,7504798598752546588746912274677800),(1724,26599578080275080573018137),(1726,1117024661197946937),(1728,9150666047623862616096),(1730,9298275974030614200352),(1733,15033630753),(1735,1053969320760361103),(1737,13429788193594314154028),(1739,123155772473377),(1742,85221950218374),(1743,563012083009724464),(1746,1121520017172832401),(1750,8523233532200355061906),(1751,136904298651801),(1755,1080966171660525626),(1760,563016481458970684),(1761,9298280541963685273649),(1763,10201014327),(1765,1121528813870096557),(1767,16980385979),(1768,100616992145561),(1770,1117015862554853409),(1771,75264635291046463315312792),(1772,819738704729284624),(1773,1121528812326428817),(1775,842269349196734606),(1776,9664471121),(1779,6899906538517992513686),(1783,1121528813870227632),(1784,101717107900569),(1785,1053968769124950074),(1787,569520126145240954462455267481),(1788,91277847448039477437923375),(1789,432),(1790,14429905050),(1791,74962293209700666021634190),(1794,1135033560404377661),(1797,76171182081785596146475040),(1799,1008927826593251472),(1801,62126366629905),(1803,8892172917275381571719),(1804,1121528813870317752),(1812,134702188298408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4036807b0299 0x1b626687211b2e 0x13346a2409d8086 0x1044006409f8b0a) (w 0x6dc01f4109942e 0x153201fc0950132 0x3a404f40958b0a 0x1b6036809d03fa)) (q (w 0x26611d85a71209 0x246c2728a531611 0x57439c409d899a 0x1d1c1cd8748813f) (w 0x6de04f849f02ba 0x11f408e806708e5 0x12cc45c84eb001a 0x11f40f440678b0a))) (q (q (w 0x247a0e4c4cd09d2 0x32ea033c1c900ce 0x72645984cd14a2 0x18dc0e483b1036d) (w 0x22cc026875308e6 0x133404a811d16ea 0x2f40f1406780ce 0x20cc0a480550252)) (q (w 0x133403381e901d2 0x4245fe406780da 0x11f4274847d0b0a 0x342c3ba4095899a) (w 0x1dc445687728213 0x127c65a888702a6 0x9bc23d84230b26 0x226204ac0950ea6)))) (q (q (q (w 0x2ff400684cd01e2 0x2541fa891b0b0a 0x1e0204ac06700da 0xfd448d83fb0796) (w 0xab20dbc00b1006 0x54c167876f048a 0x221c3a983ff0f02 0xfec00588030932)) (q (w 0x6dc3ba83f51236 0x6de0368067012a 0x246c0db8915142d 0x1b426683f517fa) (w 0x19401f41b780ce 0x234427484791236 0x6dc03d8585099a 0xfe0368067012a))) (q (q (w 0x3292032c0a90fa9 0x28c2033c99106aa 0x8c43ba406d899a 0x96c3ba40958476) (w 0x31419d81328153 0x1aa41908a68818b 0x3e43c080d1055a 0xb3c266803f0292)) (q (w 0x13340a480f90f02 0x241402b80e90ea6 0x49c4e6814b0292 0xfc34b8775099a) (w 0x1614621803e8267 0x247a099c133036f 0x3a40f482a1013a 0x6dc09389cd0292))))) (q (q (q (q (w 0x27601f84cd0266 0x161426681b30e41 0x7f2099c09d007e 0x27409988c10086) (w 0xdec2be403f807e 0x5246878cda813b 0x1fdc4bc85868267 0x4c00a87f88367)) (q (w 0x560eb87748027 0x1eb43a984650191 0x7261648c74836f 0x1eda0dbc4cb036d) (w 0x1ed42de838f0cba 0x189c0648b1b0f5a 0xe742668cf50e22 0x8c61928b6c83c7))) (q (q (w 0x1dd211bc32506bd 0x132c0f1426f8e5a 0x1b1c158844283c7 0x1d4a150c7e70c96) (w 0xca431d41e383c6 0xb4e6b5816e8563 0x143ba8077042d 0x18435786b31912)) (q (w 0x1cf45fa83dd07c2 0x37ec0af8bd30fee 0x20443dc40058996 0x14d424a8417000a) (w 0x301c2fa8dd7049a 0x14547148295052e 0x154c44d82c302e2 0x28cc06880d501ae)))) (q (q (q (w 0xa140b6816b0c4e 0x319c2658d390d96 0x133406481e305ca 0x28ca002c021036e) (w 0x143cf878101b2 0x840db8d390d96 0x2dc40d24005899a 0x1abc0b786e9157e)) (q (w 0x1bec1f084091bb6 0x110439e899707b6 0x2f4c3fb863906ea 0x6dc3d687af02be) (w 0x1af426581e30bb2 0x34fc3718d390d96 0xe7400280210192 0x3643638a32800b))) (q (q (w 0x1dd2030c7811a7e 0x143a940778b52 0x3261a981a6800b 0x2a1206ac2a10f69) (w 0x1641af40d78bc2 0x486090832a80b3 0x189c04288e30289 0x1a1c0068005001e)) (q (w 0x30140738ce902de 0x3ac313802109e6 0x1eda0afc005001e 0x31c3c882731356) (w 0x31dc59181c10f02 0x13cc0af8005001e 0x39c6f3415f8042 0x1400783e3034b)))))) (q (q (q (q (q (w 0x189c602815f034f 0x842798005001e 0x238c4c4826482bf 0x39c67486270a7a) (w 0x5bc343800d000a 0x3ac00280e719d2 0x3c01084f30a8e 0x4343d941b7800a)) (q (w 0x4360af81b70062 0x4340afc72f034d 0x842798005001e 0x69e6108004821b) (w 0x37c41ba84ef0941 0x34fc371879f0f62 0x78e00284cd01ce 0x342c0a080350985))) (q (q (w 0x854109800d162a 0x7645db8b330412 0x254a01ac005001e 0x5c461e83750b76) (w 0xbac2918af904ce 0x39c0f1816d006a 0x3c075879f0f5e 0x1b8c67a86d1000a)) (q (w 0x8408684cd1a7e 0x5bc07385528283 0x7dc2d24213800a 0x14540b8821304aa) (w 0x224c1ba84fd0ff2 0x1b8c0a087bb0f72 0x1e7c08680211a7e 0x1400781a7099a)))) (q (q (q (w 0x140d2800e8283 0xd04249801e834b 0x9544e081d70466 0x189c3d187a5034a) (w 0x34fc3718005001e 0xbac5ee401f899a 0x1b4401a80e7010a 0x95411a8e1719ea)) (q (w 0x3c00f81a503ae 0x39c002401f800a 0x385c0a8800c806b 0x3c01a8de7151a) (w 0xdd43fc4035800a 0x1eec3dc803502e2 0x840a0801f0f42 0x318a00fc10d099a))) (q (q (w 0x2cc40418d0b04b6 0x3c01887f707b6 0xd600f810d000a 0x169c1ed80310fed) (w 0x5a412a8df70412 0x84002800f006a 0xeb201ac7ad003e 0x26c029414184aa)) (q (w 0x2cc41ed808304b6 0x189c018811b0fee 0xd400f8005001e 0x18e43e2401f8f5a) (w 0x2be405b868e806b 0x116467382eb0a46 0x2c4266879f000a 0x1407381e302da))))) (q (q (q (q (w 0xb2446e40538f5e 0x379c0eb862717ba 0x379c0b688f3000a 0x3c31380e700a6) (w 0x7c67a869d000a 0x14e3d6810d0042 0x14c00f80310161 0x238c006401f8f5a)) (q (w 0x5bc3438ba3028a 0x189c0db80eb180a 0x39c674802109e6 0x3c0af8005001e) (w 0x14e01084f3000a 0x14542ca825b18d5 0x3c3fc84fd02e2 0x843d784ef000a))) (q (q (w 0x1e7c1ba801f0f62 0x26e01084cd0f5e 0x1cc0b888f70289 0x26c1ba85670ff2) (w 0x39c3d8879f001e 0x8426687af000a 0x33146cb405380a6 0x75c70b8d0b10e6)) (q (w 0x1cc6ef85948137 0x379c04d83750ace 0x39c3d78ce900a6 0x84002800f0c4e) (w 0x1b8c266801f0f3e 0x1eb469c8d3f0d7a 0xaec08b813280a7 0x16540418b690f22)))) (q (q (q (w 0x140078c7707c6 0x14c3c0802109e6 0x1c9417a409b803e 0x2c740e081710c3a) (w 0x3ae0418d0b04b6 0xe944b885190d65 0xf9427e840d0812 0xdd42208a330fae)) (q (w 0x1b8c69c86cb0d7a 0x3ac3d984ef1a7e 0x3c01887af0b2a 0x13343cf8021000a) (w 0x7c04d87b100a6 0x1a7415b40058f5a 0x3e6b1869519ea 0x132c002401f93fe))) (q (q (w 0x8601b817c800b 0x16ba018c1b5167d 0x35240c1403785d6 0x8a410f822680a7) (w 0x64429f80308137 0x3ae16f83aa8063 0x23f42e9816b04c1 0x17f447684211826)) (q (w 0x350c0b7410d8aea 0xc841a2834706be 0xcd4292410d821a 0x1f5419488768237) (w 0xca42a141338f16 0x3164568842c828b 0x1454941518bfa 0x335c4af879c82bf))))))) (q (q (q (q (q (q (w 0xe241a4417d8f36 0x339c57d8309034b 0x69e3da82d10f5a 0x6de12883f11029) (w 0x75e1f2838b0b35 0x13720f1c1cb16d9 0x19d20fbc3dd094a 0xcc408d42098c86)) (q (w 0x5f463a871108de 0x1e742de8cd719ea 0x1be40eb411b8f36 0x75e1f285de82fb) (w 0x14a06bc0d70ee9 0x84e1928323049e 0x85634e823702f9 0x85e520838d0fa1))) (q (q (w 0x261a10fc44b0921 0x46e3c9877d0236 0x2ee2109c213021d 0x7dc26286b308da) (w 0x8ce0e382fe8453 0x8d60c88cef0019 0x19211bcdff0ee9 0x1dd2032cd7d05a2)) (q (w 0x1403e424d978e 0x95614682f280fb 0x128c1b442658f36 0xcbc0b386470d5e) (w 0x8160028204851b 0xe34262846d0d99 0x1f0a14ac3e50c72 0x282410941e383c6)))) (q (q (q (w 0x1e14139898705a2 0x192c67a869d0f8a 0x364c6ab42139a7e 0x1c346a382fd0a96) (w 0xc8c19286470dea 0x152a15bcd3f0e0a 0xbd20e3c1c703fe 0x184415b81a90342)) (q (w 0x1d5a0ffc4ef18ea 0xc26002876b1536 0x147c30e804b0a91 0x5c46398c570ac2) (w 0xa1410c87970caa 0x72c60e404b9706 0xa163b6876b09de 0x22ec2cd82010259))) (q (q (w 0x145c16c82dd06a6 0xb7c3ad8757025b 0xcae4fa8c5a85b3 0x94a198c0050ed6) (w 0xcc4195833b825a 0xb66002854105b2 0x1902195c0051535 0xdc4203888f11a6)) (q (w 0x1e7c076806d08a2 0x15ac2b6816708ba 0xb2466b83bb05ba 0x1c142f186cf160a) (w 0x116434e87110dc6 0x1fec67a8d3f0a2e 0x142de87950f32 0x1454d875e81db))))) (q (q (q (q (w 0x1d3c682879c8663 0x22c470c43418e72 0x27142bb8a6f072a 0x32a21a2cb8912ea) (w 0x329c164832119a6 0x209c5e5823b0c22 0x2bb42e48c16868f 0xd262ba85fd104e)) (q (w 0x25d470c81431161 0x14ac64a858b1272 0x96c5418cf08287 0x2e244ba855702de) (w 0x11d45c2425b8a56 0x14ac12d8c17192a 0x14549852084b7 0xb34127836086d3))) (q (q (w 0x9ee172827a8713 0x11421c5c0b30b4d 0x37bc2868a6f1972 0x96c0a1438f800a) (w 0xd1e295834709ea 0x29fc11d82c90a75 0x14314439b9502 0x87e10f8512873b)) (q (w 0x23a402f82030841 0x11fc53d405f87da 0xd2427a825a8407 0x71c155425b8a56) (w 0x1f3a1a4c4ef03fe 0x26ac3e443a5801e 0x1be42ac8ca6875b 0x101c4f843b199ea)))) (q (q (q (w 0xf2e00289a11276 0x1db21a4c3490601 0x255420243d78396 0x11a1eec00509ce) (w 0xddc46343e18312 0x146c13a826b07c2 0x5ec00182b5061e 0x192c3cb877d0f2a)) (q (w 0x17a21bbcd3f0dc6 0xd361a68c7b1092 0xf941c683750d69 0xcb21f0c46108b6) (w 0x3fa196c00511c6 0x31b21f1c7b508c6 0x26bc2d943ed800a 0xfb42f884070a2a))) (q (q (w 0x16ec05543f18bb2 0xd9c360870907e2 0x26ec1e5838110be 0x36dc1c68459083a) (w 0x1b5c3cc8df30302 0x1bb469f87051a72 0x82055c4371ac6 0x10f44cb83a70026)) (q (w 0x1f5c5eb838d08c2 0x1e640c08db706ea 0x34e436b86bd0f2a 0x1d4c16a822a8043) (w 0x12a44df41818f6a 0xb5627885b88457 0x1dc21b3c36b124d 0x1422b436b8b8a)))))) (q (q (q (q (q (w 0x536002814c874f 0x5220a7c005029d 0x140a54149800a 0xf2e002886a8297) (w 0x26821f8c00512a1 0x1443243f5800a 0x104600289d88813 0x292220bc00513a5)) (q (w 0x1441c4421800a 0x10f60028ae48847 0x28aa221c00516bd 0x145c6444b800a) (w 0x115e0028c4c88a3 0x2f9222ec0051869 0x145fb4473800a 0x11de0028bcc88eb))) (q (q (w 0xe4a23cc0051259 0x144954393800a 0x11fe0028c3e88fb 0x3182240c0051385) (w 0x146b84493800a 0x12860028a6a8933 0x29da24ec0050939 0x1452644a3800a)) (q (w 0xea600283a8894b 0x12ba254c0051569 0x1469944af800a 0x132e00287f48967) (w 0x552266c0051495 0x144a24155800a 0x139e002886689cb 0x251a274c0050a39)))) (q (q (q (w 0x145d444eb800a 0x147600288748a1b 0x240228fc00516e9 0x146934521800a) (w 0x14d60028b4e8a4b 0x2c62079c00501e5 0x14434453b800a 0x151e0028ac28a7b)) (q (w 0x296a2a4c0051915 0x1460d454b800a 0x154e0028da48a9b 0x31f22acc0051331) (w 0x1457e4567800a 0x4e600281388b0b 0x19322c5c0051ad9 0x141a14593800a))) (q (q (w 0x10e600284388687 0x6e2088c0050221 0x1422a41b9800a 0x1056002841488ab) (w 0x2e2a1bcc00506f1 0x13e42f14005800a 0x13e613985bd168a 0x2c22235c46b0959)) (q (w 0x108e5288cb50846 0x65a0c3c1870ee9 0x7943ba41978432 0x63e0c7877483cb) (w 0x1dd20c9c1930ee9 0x8640444087810e 0x96612c87748113 0x9820f5c21903d5))))) (q (q (q (q (w 0x8e43ba42618432 0x7860f087748473 0x1dd20c8c1910ee9 0x20c3ba4085810a) (w 0x8be11787748107 0x662116c22d0ee9 0x23dc3ba41998432 0x167637f8774895b)) (q (w 0x119a2cfc93d0ee9 0x86453044678432 0x168e44087748b43 0x2d222d2cb170ee9) (w 0x8644a045a98432 0x16c659e87748b5f 0x2d0a2d9c21911d5 0x8645ab45b78432))) (q (q (w 0x114622887748b7f 0x1dd22e2cbb70ee9 0x2f643ba45c793de 0x17365d187748b93) (w 0x2ae22e7cc890ee9 0x2ffc3ba45d18432 0x17565c787748ba7 0x1dd22f0c8850ee9)) (q (w 0x33843ba45e398fe 0x17ae41487748bcb 0x1dd22f6ccdf0ee9 0x111c3ba45fb9a12) (w 0x181e10c89a6888f 0x1dd2304c21919e1 0x377c3ba460b984e 0x186e10c86aa8c33)))) (q (q (q (w 0x1dd2272c21909c9 0x139c3ba43ef87de 0x187610c881a89cf 0x1dd202fc21900bd) (w 0x8644a1451d8a3a 0x189e60f87748c43 0x1dd2314c2190e55 0x14943ba462b914e)) (q (w 0x18be10c86a28a4b 0x1dd2079c21901e5 0x7643ba441f883e 0x18c610c87e083b3) (w 0x1dd218cc2190631 0x21243ba46359516 0x192658f87748c7b 0x1dd2326c2190eed))) (q (q (w 0x152c3ba45498a92 0x195e10c8dd08a97 0x6721cfc219073d 0x34dc3ba419d8432) (w 0x197e10c8a128cbb 0x1dd2330c2190ef1 0x15643ba43df87be 0x199658e87748ab3)) (q (w 0x1dd22b3c5670ee9 0x86437844298852 0x102e20587748cd7 0x1c520f9c1f30ee9) (w 0x21bc3ba466d8432 0xaee15d87748ce3 0x1dd233bcd190ee9 0x18b43ba41418282)))))))) (q (q (q (q (q (q (q (w 0x19e663b87748c5b 0x1dd20dec1bd0ee9 0x2b43ba405180a2 0x195632a8774815b) (w 0x1dd202dc05b0ee9 0x129c3ba4395872a 0xde01b8774894f 0x1dd20dac1b50ee9)) (q (w 0x143ba40d381a6 0x14fe29f8774800b 0x1dd225bc4b70ee9 0x8143ba42d385a6) (w 0xda61b48774840b 0x1dd2086c2190219 0xf4c3ba4219869a 0x12e0258774869b))) (q (q (w 0x1dd2018c0310ee9 0x3ec3ba4235846a 0xf4e01f879e81f7 0x3233dc53d0019) (w 0x114429e867f8ace 0x14c455d85f48d0f 0x45623281148a63 0xfc0a4870f0295)) (q (w 0x1a3e301839c8d1b 0x1e6234ac48f1395 0x73e3c98795039e 0x18440b8823b136d) (w 0x1a5e6fd8689168a 0x16641928519100d 0x1a860648ca71212 0xa1c504863d0e71)))) (q (q (q (w 0x18541e9879f036e 0x1e543c981cf19ea 0xaa466b879b0f32 0x73e1008806836f) (w 0x1564228867b079d 0x1362100c1610ea6 0x2b1c413849f07b6 0x1fcc2c385bb0a2a)) (q (w 0x57c3db428788c6 0x136629e8d96879f 0x14f62288559001a 0x18dc211832b0785) (w 0x7e60fc86728787 0x1ce42c9c59310a1 0x164e2c987488c2b 0x1eda339c0730299))) (q (q (w 0x33d4388879109f2 0x34fc3828dfb0d12 0x13e6168815f0f5e 0x1ed2339c0d10ce5) (w 0x8ec65944f989f2 0x1a8e194899b146a 0x17e42fa8a5508b9 0xacc068854888bb)) (q (w 0x9444db873902e2 0x37ec34486110476 0x9c406e8b3a8d4b 0xbf4355c17b056a) (w 0x203402283108d5b 0x35ca188c795109e 0xc4413983250d56 0x28341c48ca30516))))) (q (q (q (q (w 0x19f467a869d048a 0x34fc3828dfb0d12 0x1ad6241845c8d57 0x1ae613880dd0c7d) (w 0x7d40ea80a30411 0xabc15980450022 0x5ec427880d168a 0xc8c0b98d72808b)) (q (w 0x1e541398325168a 0x28e12287dd008a 0x11612280450fb9 0x1a9412880830e71) (w 0x15845a641738c22 0x263c1ab81c10b32 0x5240a681171322 0x1a241ed88d701a2))) (q (q (w 0xbfc0fc859883ab 0xb3416580c90092 0xf6c2a081d506aa 0xc420eac2730ca2) (w 0x91450683890596 0x33d434e879904c6 0x11720fccdfb0cfa 0x4431f420988f6)) (q (w 0x5ec4278271056a 0xbfc0e18d730c8a 0xd5416682cb0092 0x9cc1e982450146) (w 0x19a428a85f68023 0x113c1b884070a02 0x1a2415a80d10aba 0xc4669f86e31bf6)))) (q (q (q (w 0x1a5c12880830e91 0x1074350845d8c22 0x1f4c1f28639071a 0x194400787c10f92) (w 0x33d46fd86d10df2 0x14063c8815f0a82 0x1e7c188c4830621 0x1aac3af817b0bef)) (q (w 0x27fc4e382c90f92 0x33d434e85d91946 0x8ac08c469784e6 0xb2c32d856f0142) (w 0x2ef44c8823d047e 0x29fc58382b503ee 0x1f1448183291336 0x19f434486970fa6))) (q (q (w 0x9cc34e86d10e3a 0x382c0fc8cf51bf6 0x13e42a082a90a02 0x2104292411982be) (w 0x1a40b184510e72 0xaea0fbc793186e 0x20c6a0422b822e 0x11442bd8773001a)) (q (w 0x140607085cc8577 0x70408b85a50292 0xaec19489ab1322 0x56c0b0875308a2) (w 0x7f20adc2730552 0x14940a4814b0a02 0x1f041948991022e 0xaa433c81f702b6)))))) (q (q (q (q (q (w 0x5220adc11902be 0x14644fc42bb822e 0x36dc527896114e2 0x1e6402282cd0596) (w 0x15043c987950f3a 0x1a7408c83d302be 0x19f467a86f90da2 0x34fc3718dfb0d12)) (q (w 0x443e9450182b6 0x1a2433e8cf50d3a 0x34fc3828dfb0ca2 0x15ee06881488adf) (w 0x18fc370840d05a9 0x5ec0bc86470c8a 0x1aa415a82cd0596 0x1240e181170af6))) (q (q (w 0x15bc19489ab1322 0x1944382850104e6 0x56c6fd8d3f0d12 0x17642a0811907a6) (w 0x20f208cc15f09f2 0x11ec2c889eb1262 0xb3c5f3874e82b7 0x13e43cc81730592)) (q (w 0x2f9c3af42d58232 0x1f4c22e82c9059e 0x13e42a082d5001e 0x1eca16ac11902be) (w 0x7a20eac49903aa 0x45c214814916d2 0x15ea22ec8871322 0x75422e4501822e)))) (q (q (q (w 0x1e4467a8dfb0df2 0x13e415482d50cf2 0x18fa0eac11902be 0xad413880dd0092) (w 0xca453f82d5960e 0x56c3e989030f3e 0x33d434e82a90d2e 0x37ec32886890cfa)) (q (w 0x57c2a081f904e6 0x56e27c81d50232 0x15ac2e185191085 0x183c306859b0ada) (w 0x27ac4f2849f07b6 0xb34165874f091e 0x11412282cf06aa 0x1a743ca879d0f32))) (q (q (w 0x19f467a871d0df2 0xad20fccdfb0d12 0x264408b857b116e 0x9cc2b785198652) (w 0x37ec344815b03f2 0x1504154811903aa 0x4660af84f90bb2 0x203414582cd0d59)) (q (w 0x1a2433e8ca70c22 0x364426415b9bf6 0x3c3db41d5859e 0x13cc2a080c70f22) (w 0xb3c1cc41f98232 0x1a24100853d0ea6 0x7e41e982a91bf6 0x80608c82a90cf2))))) (q (q (q (q (w 0xe6658386b90569 0x1e4413985190f6d 0x14666fd86890552 0x46410084f300be) (w 0x15ae34c87948403 0xffc255c9e10955 0x80c10489a50592 0x34fc3828cf50d3a)) (q (w 0x12410d83988413 0xca44cd89ab14fe 0x9cc104879f0f6e 0x19f434486510f22) (w 0x17c67a8dfb0d3a 0x46427c84f303f2 0x19e422e41f98402 0x13cc06387910552))) (q (q (w 0x10e408c820103f2 0x146408c84f90402 0x46608c84f3018e 0x1e641548cd702e5) (w 0xc8c0d0805282e7 0x31d43088b45064a 0x14e1398dfb0d12 0xb3416580c900b1)) (q (w 0x1c14007805305a2 0x37ec69f869d0ca2 0x1d7202cc27319ea 0x1640b941a181b2) (w 0x5ce08c84f70a82 0x167c2a48ba10019 0x5c4068857b08a2 0x253440c86a90ea6)))) (q (q (q (w 0x37ec34483d305a2 0x8ac29241f984e6 0x7dc0fc8dd50106 0x27d431b41f982e6) (w 0x15ec002812e8403 0xb44354812f81a2 0x8263da856704e6 0x221c01d89f513d5)) (q (w 0x178c08b81e90fe2 0xb4435480d10af6 0x45c214422b84e6 0x8ac22a80410266) (w 0xaa46fd86510412 0x1063c881f902e6 0x27d4682803b13d5 0x2d7405a81288077))) (q (q (w 0xfc0f485e30852 0x60c0b281d28267 0x284321866f0cea 0x2d1446b8049002e) (w 0x150c34e86810d26 0x1643c84165821e 0x16608c84f70a82 0x2a4292862b1081)) (q (w 0x5ce2b3853d03fa 0x60e6cb85590e41 0x10408c805902e6 0x514280884c80b3) (w 0x7543ae41458f6e 0xedc3cf81450faa 0xaa41e1832b0846 0x221c1688164828b))))))) (q (q (q (q (q (q (w 0x46427b854102a2 0x1643c8814504e6 0x4ba0a2c7b50082 0x16f458d412f8ace) (w 0x1c443da87b702cb 0xedc09788d70d02 0x1d9a0b9c2a90656 0xa4420541d38e4e)) (q (w 0x15640e941f98d4e 0x1e440a881730266 0xaa402c8145007e 0x28243cc40418082) (w 0x1c5a02cc0410f36 0x34fc16682cb064a 0x1f4465189ff141a 0x10450487b2828b))) (q (q (w 0x150402c8273028a 0x166020811909ee 0x287201dc2010075 0x1fc44c783570442) (w 0x36c5a28149022e 0x37ec354868901a2 0x1ac20a2c27307a6 0x1a9c3448651014e)) (q (w 0x5143c840a78652 0x54602c804105a2 0x13c4321840d0b71 0x191415a866702f2) (w 0x45c0e1857b02ce 0x1c143f882ff0092 0xb3416586890ca2 0x5146fd8d3f06aa)))) (q (q (q (w 0x5443cd827302cf 0x13dc2a0805907a6 0x1e6a02cc0410232 0x13dc15482650236) (w 0x326208dc58d0232 0x1e7c13b829b034a 0x221c3e087490086 0x43c660897f047a)) (q (w 0x13dc168898705e6 0x1c4434e858d0082 0x1ed408c811b19ea 0x95402c411b80b2) (w 0x185444341518f36 0x261c4f08c750476 0xaa43cd8cd702a2 0x54608d80590082))) (q (q (w 0x25fc11d8593110d 0x261c179810f1982 0xc9c1fd8a3482e7 0x43462c877115a2) (w 0x5cc35187d50bfa 0x46c0a88cf50d3a 0x16402081190552 0x1045b5814480b3)) (q (w 0xaca020c79100b2 0x14c42fc40598c9e 0x29cc4d6410d94ea 0x9142cb411b8a66) (w 0x24c4054840282a3 0x1f4a0b9c9c51806 0x3c06487c1042a 0x33d46fd80530ca2))))) (q (q (q (q (w 0x46427b85410f22 0x3e0af80410bb2 0x165429281170fe1 0x9cc3db87ad0652) (w 0x3e0af800f03ee 0x7e3d9801f0f6d 0x59e139816707a5 0x57c2a0801f0f21)) (q (w 0x7c0b38790803f 0x46427b8541001e 0x371c0fc86da801f 0xf6c22c848309be) (w 0x5e60218345072a 0xf1c0d2cc8d1925 0x1d4c4e2817305a6 0x6b40ea854f0aaa))) (q (q (w 0x127c5fa81790f3e 0xca41ce852b0d3e 0x4643c883cf0f5a 0x5e6020800f02be) (w 0xf1c0fe81a51b2d 0x42416989311c1e 0x153c2aa89c502e6 0x5e401f81ad073a)) (q (w 0x464007852b02be 0xbb40b741738082 0x5e653a8e1915ba 0x1e4467a869d0735) (w 0x57c0208119079e 0x359439c41a5801e 0x1e4c61b816302f2 0x13dc2a081668387)))) (q (q (q (w 0x3c0b981a50386 0x34d20b9c0410232 0x4f42eb8927020e 0x184c0fe8d97005e) (w 0x372c498825d041a 0x3c2958b89172e 0x1040b9816d034a 0x3542007c15f0232)) (q (w 0x41e2958a7d11c2 0x3c0af8119003e 0x1a543a7401f8082 0x154c498809f080a) (w 0x17342ad413d8932 0x2f9c176816f0122 0x1ce424789e5073a 0xf6c28a89328123))) (q (q (w 0x55c4f288e10122 0x1d8c2478add13d6 0x33d437c813d0982 0x45c03340918f32) (w 0x123c09781b900cf 0x10146188b091396 0x4be24c85531262 0x272c4f2860b0295)) (q (w 0x11d43f8848f022e 0xaa409788870266 0x57c00f809104e6 0x59c08c8041001e) (w 0x46427b85410122 0x7c020800f02be 0x1040af800f020e 0x2ac3cf400f8232)))))) (q (q (q (q (q (w 0x1e4c00787970042 0xa543e1401f836e 0x1b443dd87cb0f9a 0x1e7a010ccf50df2) (w 0x1f1a020c219042e 0xc8c46240918426 0x31d40bf80a50496 0x1a245a288d70c22)) (q (w 0x33d434e83891bf6 0x2942ee87b4814b 0x33d43688ced0992 0x34fc38285b50b72) (w 0x13bc6b186ed04e6 0x210a055c2a90122 0x2b342e084c5038e 0x26ec05587d10602))) (q (q (w 0x1b8c67a86d10082 0x16e420d8d630dda 0xaa404884ef0b6a 0x1061398d3f0e0a) (w 0x1ef4055c4c90149 0x13bc2dc804110b6 0x1c1415480210122 0x9cc6b186ed1a7e)) (q (w 0x1184357870a8043 0xfb4165879f1a8e 0x132422c89bb014a 0x106c2dd8ced071a) (w 0x13bc2dc85b5080e 0x358c3768cf50da2 0x176469f870504e6 0x1f12020c7b10f5e)))) (q (q (q (w 0x358c37686e30692 0x1eb2083cd3f0e0a 0x17643d881070082 0x7c00786050042) (w 0x264408b85248043 0x1edc35b83290e7a 0x841d28cf50df2 0x1eb43d9801f001e)) (q (w 0x52c0688066803f 0x17a441f4021829a 0x1af401080730106 0x7c0fb803f1a72) (w 0x10620c87c4803f 0x1bb415480650155 0x1c1427785b91ac6 0x196139800f1a7e))) (q (q (w 0x1ec2033c47b07d9 0xb440554119801e 0x1bb433187091a8e 0x33d434e83891ac6) (w 0x34fc38284ef0b72 0xff4192832304e6 0x20da055c2a90122 0x13f41648dc70a2a)) (q (w 0x1e7c2648375014a 0x16d420385bb00ce 0x1c1437184ef0b72 0x9cc6b186ed1a7e) (w 0x46405580678f5e 0x29600f87910c0a 0x132446b817f01a5 0x2b34168810f1032))))) (q (q (q (q (w 0xc040838041038e 0x181405287c50f96 0x37ec3448cf50d3a 0x358c3768d3f0dc6) (w 0x1063c88273001e 0x19c15480650121 0x3c02083a5003e 0x2b1200fc7b30f22)) (q (w 0x1e4401080730106 0x7c01f8d390d7a 0x1f0c5538742803f 0x198c13a80e28083) (w 0x7d40098065918e 0x3354165809b0446 0x98c0bd85170a36 0x37cc00187970f32))) (q (q (w 0x33d434e82a90f2a 0x1c143718dfb0cfa 0x19e00f800f1a7e 0x1aac0bd82c90bed) (w 0x1f2c3e180a30eb2 0x9cc3448cf50d3a 0x34fc00f80670e0a 0x17640078dfb0cfa)) (q (w 0x1f2c50489c70f9a 0x3c00f8cf50d3a 0x37e41a98b448123 0x28e13988fb02f6) (w 0x28c3e288b70445 0xaa403380910396 0x7c6fd86890cfa 0xa244b240678c0a)))) (q (q (q (w 0x88c21f88c70b72 0x237c28d80dd01b6 0x1e5c3cc837702f6 0xaa43ca8df30006) (w 0x1c143718dfb0cfa 0xe00f800f1a7e 0x1f0c00882d10089 0x19f467a869d0f96)) (q (w 0x1c146fd86510d12 0x181400f800f1a7e 0x4603383d30006 0x72c09a850109a5) (w 0xf4c0018011008b 0x26a001c01f00ce 0x5ec46f897307a2 0x37cc3cb87990f3a))) (q (q (w 0x1b8c6fd867d0f2a 0x3c6b186ed1a7e 0x1232008c003003e 0x1a7415487cb0d2e) (w 0xc00f800f19ea 0x28c1d640678022 0xf4a048c2730396 0x29c194817b05aa)) (q (w 0x2443e787c300ce 0x7c001801104e6 0x37ec33e86890ca2 0x1a1c3b84003801e) (w 0xb441fe88d9064e 0xe2008c4f700a6 0x7f2001c0030002 0x7e04185cd09b2))))))))) (q (q (q (q (q (q (q (q (w 0xf4c0c0867b03a5 0xc007868e80a7 0x19e00f80208007 0x2462b183350581) (w 0xf5204dc4571081 0x2e6403a83e90a8a 0x1f3c3a480a58936 0x128c25a8bc8814f)) (q (w 0x1d7a055c03f03d2 0x187a069c74902ba 0x12d451e83dd078a 0x196423180de81b7) (w 0xc9411d86450366 0x206400b83fd130e 0x9cc3548dfb0d12 0x8ec32a40178006))) (q (q (w 0x20644c380df82e2 0xaac0ff40e3801e 0x38c3e687c709de 0x18142c683fd064a) (w 0x1b8c6fd868900c6 0x34fc3828d630dda 0xc007879104e6 0x14a008c7910022)) (q (w 0x1a2404380850106 0x1e440088dfb0042 0x4cc68281d28023 0x12d442840218552) (w 0xce40bd88c880a7 0xaec4c740e38f2a 0x235c5a280d10436 0xb4463a860501c6)))) (q (q (q (w 0x8fc11e8dfb0d12 0x38e0958011130e 0x1cf2083c1a70f3d 0x38c27b81070086) (w 0x34e436b89e10b1a 0x261c11e8cf50e22 0x38e16880030022 0x5a083c28d0ec5)) (q (w 0xc8c46b81350142 0x11c4236846f020e 0x38c62881b30f62 0x1b5c1688c75001e) (w 0x1a2467a869d1a72 0x8f411d80031bf6 0x5e0088987047e 0x1ed200dc4630035))) (q (q (w 0x37cc2b54017802e 0x28600783d3028a 0x1ce4150809b0af5 0x30dc0348ae302c6) (w 0x34fc1e9803f0f26 0x5c1688145002e 0x1143cd40698022 0x3c00b87b100d2)) (q (w 0xe843cf40178022 0x1e541a087390546 0x1a600b80110c0a 0x2d1425a88510ffd) (w 0x18142c682a9050a 0x358c3768dfb0d12 0x278403486d90646 0x33d434e82d118ea))))) (q (q (q (q (w 0x8fc11e8dfb0d12 0xc0078017130e 0x14b442840698022 0x14c39e409b8e72) (w 0x1a404d86d90ece 0x261c4f0869d0476 0xc00b801119ea 0x10bc09b406985a2)) (q (w 0x1dc425a86370842 0x4d41908327022e 0x1e6c001801707fa 0x4400780690f9a) (w 0x26e04f874e80d3 0x27e25a832b10a2 0x1d8c0a981570681 0x4204fc605013e))) (q (q (w 0x5c034809f028a 0x1f32071c2d10006 0x1a404f80e3008a 0xc0078011002e) (w 0x5e13583388023 0x5c40cd82af033e 0x8ec0fd8655088e 0x3c1548c750c22)) (q (w 0x1a2400180630c0a 0x28dc29440459bf6 0x315c0cf838500d3 0x111c0b8819b061e) (w 0xccc197823b0caa 0x18c2c68c750c22 0x1b8c3ca87970bb2 0xc008800f1a7e)))) (q (q (q (w 0x8fc00b40e38552 0x31d430882af03f6 0x203200bcdfb0d12 0xe5a083c1c5047a) (w 0x31d43088017065e 0xc2c68df30556 0x1b8c0bd85d90c0a 0x19f40838d3f0e0a)) (q (w 0x1e5c3ca80111bf6 0x29bc4504017801e 0x15fc41d81af021a 0x142c32f86090cd6) (w 0x46627a810d8a56 0x1842097c2330555 0x18c0078b4501be 0x37e0018dfb0d12))) (q (q (w 0xf9c3cf8a950b49 0x159c35a845103da 0x1ac2ac876d0e86 0x1eec3e180c90eb2) (w 0x1944031800f0552 0x9cc69c86bd1bf6 0xc0088d3f0e0a 0x4ba035c2cf0592)) (q (w 0x37ec32884ef056e 0x9cc6b186ed0dc6 0x1ebc1668d3f0e0a 0x442ec86050b1a) (w 0x1ac097c0df0006 0x34d2035c79101be 0x5c42e58b450592 0x13d4313850b02de)))))) (q (q (q (q (q (w 0x3c035852b00c6 0xc3c88dfb0d12 0x22d45a2406b8022 0x1e440358dfb0d12) (w 0x18fc1a980488267 0x1e7c06e827102b6 0xad43ac8b070622 0x1a2433e817b0146)) (q (w 0xb241398dfb0ca2 0x4cc3d78049859e 0x1ac0088791001e 0x3c154806b0232) (w 0x273a035c0110006 0x1e4c3a780d900b2 0x1646bc875280b3 0x30542bf8a6f0f3e))) (q (q (w 0xe4416482ed15e6 0x172c4d98d3508b2 0x19240b8837102de 0x13d4285810d0a12) (w 0x14ac031800f0552 0x11202cc0030022 0x1d8a00bc01701c6 0x9241958ca70666)) (q (w 0xb3c15583410e9e 0x3c6f98795002e 0x176430280030b1a 0x34fc38286e300d6) (w 0x11606f80178022 0x31d43a080531115 0x2d1402282f702f6 0x33d434e806b0006)))) (q (q (q (w 0x11600b8dfb0d12 0x1d64653832b10c1 0xb3c6fd86510192 0x1140358003025e) (w 0x23ea029c00f002e 0x1243e18309064e 0x9cc02282cf00a6 0x44001800f002e)) (q (w 0x5e4105401780d6 0x5c295806f123a 0xc03182a900d6 0x41c15540178022) (w 0x7dc6f987950142 0x176430280030b1a 0x37ec33e800f0f62 0x4469f87050dc6))) (q (q (w 0x2840334045802e 0x11400b8d3f0dc6 0xd5447d80668093 0x1ec402282730092) (w 0x10d2022c017001e 0x7e432a84b50642 0x2d140a281710042 0x16ec6fd868900c6)) (q (w 0x11404f8273187a 0x12600780170006 0x28f4029c3db107d 0x1af411c802100e6) (w 0xad40b881c11a72 0x45c32882ff0af6 0x9cc02483551322 0xc022803f013e))))) (q (q (q (q (w 0x8600b8dfb0d12 0xad40108221143d 0x264417f81170af6 0x9cc024835906aa) (w 0x19f43448651013e 0x11400782a91bf6 0x2562010c0170006 0x434284842d0326)) (q (w 0xaa427a80590a16 0x14ac00b803f001e 0x1a3c00180110042 0x356c5364003801e) (w 0x1dc1c58634801f 0xffc054858a8023 0x1d0c0ae8758802f 0x1e417282348043))) (q (q (w 0xd342f089b703ca 0xeec1b140458322 0x1d9a024c7990e72 0x13d406b405981d6) (w 0x1ae0738a0480cf 0x7f400684b30ed1 0x27e690840e80f3 0xb7c07589e10e65)) (q (w 0x892050ccf50d3a 0x28e10887470486 0x54448483b50ae1 0x1bd427885b50bb6) (w 0x61432382fd0dc2 0x1a7437c867d0e0a 0x34fc191832505ba 0x28346518cf51bf6)))) (q (q (q (w 0xc8c11840c9848a 0x37ec5068ca30cfa 0x9a43ae40d7848a 0x37605e814881b3) (w 0x1eec3de81cb01ad 0xa2c04840df8006 0x12cc249800c8123 0x41e1218a0481c7)) (q (w 0x35a08cc0030f01 0x18ca097c32707ae 0x1ecc099c45906e2 0x1244039844f074e) (w 0x81407c81910062 0x266c0e78ca6826b 0x15243a3825104ae 0x2b8c22d846101ce))) (q (q (w 0xf9431c8c99185a 0x33d436886f9071a 0x150408c81350f3e 0x63c0438588826f) (w 0x13d41ef8155000e 0x4f409b87b2827b 0xdfa09ac119026a 0x1fdc22c855d06ce)) (q (w 0x57c1a6853501f2 0x46407c80fb026a 0x113c09983a6826f 0x644022849100e6) (w 0x3e407d8135026e 0xe8a022c3e50232 0x27cc1f0876b0d0e 0x33d436887f70f6e))))))) (q (q (q (q (q (q (w 0x1d92099cd390d7a 0x4cc01b834b0562 0x33d434e83e50fee 0x15040af80450f3e) (w 0x1aca01bc119026a 0xe041368acb132e 0xdfc3348611061e 0x15742dd82c906e2)) (q (w 0x116420e85f10bf2 0x34e43fb8c7b0d7a 0x17a407c8ca1080e 0x13a405e88170106) (w 0x328429a849102e2 0x3ec01b8135069a 0x113a022c11901f2 0x17b42f5821f0bde))) (q (q (w 0x46407c80450322 0x11601b84f5026a 0x39c29180b715f1 0x39c2a4413785d6) (w 0x51c09b8752827b 0x4de22c84f507be 0x367c68d824f051d 0x118409b81330f6e)) (q (w 0xf9431c838d07f2 0x1e7c1ef8cf50da2 0x4d401b84f5008a 0x64427440378232) (w 0x11607d80f914c6 0x173c04281e510c5 0x1eca099c23b0592 0xb7c2f34037806e)))) (q (q (q (w 0x1cfc09e8c2b0eaa 0x4d63df85270fbe 0x242201bc0370f59 0x4de1228ca3126a) (w 0xd432081750259 0x101c2ae84591b02 0x1b8c50683a90c5e 0x138c1338d3f0e0a)) (q (w 0xb140b88cf50df2 0xd607c8ca30592 0x141c2af81d70421 0x1f94258805d0afa) (w 0x704141816b006a 0x5c440b8223148e 0x19f450282c500e6 0x28346fd82c909c6))) (q (q (w 0x91408c80f91946 0x18bc2be4035806e 0x5f202ec16b01f2 0xa0c0fa805d09ee) (w 0x205c0b880bb0446 0xb2403982c50586 0x9146518a0d140a 0xdc67a8dfb0cfa)) (q (w 0xd42ec811901f2 0x176502858e806b 0x2b8c23283250d15 0x177c48481ab0516) (w 0xf946518a0d0c72 0x91401a879f0006 0x177c1d840bb806e 0x13dc0a2c3e5048a))))) (q (q (q (q (w 0x146c34882e082a3 0x24241fc83b10e32 0xa2c1f583e50c72 0x91467a8ca3141a) (w 0x2ec2ec8d390dae 0xdc00180350f3e 0x4b406440358f66 0xb7c3aa80e7060a)) (q (w 0x37ec4ff82450f06 0x283467a86f91946 0x5c4259864c8177 0x186c57c818b001a) (w 0x1e0c24987bd028e 0x57c06f41578006 0x2ec3df815709ee 0x19f416483270ed2))) (q (q (w 0x382c6fd8ca3141a 0xdc01a87930f7a 0xb940da40358006 0x342e7818f010e) (w 0x2ee042800c806f 0x1d52018c5cd0061 0xdb431e876901d6 0x149c09a873f0f3e)) (q (w 0x33d445186a70e22 0x1e0c3df86251bf6 0x184206fc7930006 0x3ae4cd8ca7025a) (w 0x1cca096cd1d0ee1 0x12430883ab04a2 0x302c16484270ea6 0x178c27480bf017a)))) (q (q (q (w 0xd407d80f91942 0x1266fd86a70232 0x1e6c3ca87010e71 0x189445180ea817f) (w 0x3ac128873c81d7 0x27dc49440eb8a82 0x1b94451851701d6 0x2a8c55340eb8c4a)) (q (w 0x3ae2f180eb0e8e 0xb7c44586870ead 0x1d041288611194e 0x178c05f80eb0f8e) (w 0x28ca075c6251146 0x11141ba87b51566 0x3ac06880e7026b 0x34e436580490f3e))) (q (q (w 0x32024c119006a 0x1243d940eb810e 0x266c0a3805a8093 0x13c049823b0cee) (w 0x3d40778791001a 0x178c2148083027a 0x126024834d006a 0x19fa027c0f50499)) (q (w 0x384c39e405b9816 0x1e44027805b0ece 0x1ecc01a81190092 0x24e07a80048093) (w 0x55e2b38147801a 0x27dc19d415b9816 0x3b416f834082cf 0x38a076c0350f36)))))) (q (q (q (q (q (w 0x59c44541738996 0x27fc19381730ee2 0xb244fe879f01da 0x12408c8a0d1946) (w 0x189437288a30116 0xb4531408b8f66 0x3e4079857d09d2 0xf7423381e2805b)) (q (w 0x1edc25a8a3d05b2 0x228c651828b0006 0x27fc312884b120a 0x1245068325064e) (w 0x1e7c5568767006a 0x1aec05f8327005a 0x1243128a0d1146 0x17f406d40ed8232))) (q (q (w 0x228c19d832101b7 0x18441cf85410fa6 0x2bc4209899b0c4a 0x3b43cc87c50fa2) (w 0x12401a808b120a 0x10ac1e08bfc8117 0x283465188870592 0xd43d980ed8aa6)) (q (w 0x91a079c08b0092 0x13ec113416789f6 0x1ce443f80751292 0xa942f941758f2a) (w 0x145423b83c71422 0x334c484836f1612 0x12645f383db1862 0x89c0b3888a82f3)))) (q (q (q (w 0x5e439980751292 0x228c01a8175064e 0xc8433082c9120a 0x189442586bb073e) (w 0x22e024808b01e6 0x104c4cd80db0fa5 0x22c3cc8af104a6 0x3cc482839f0642)) (q (w 0x32024c049006a 0x321c033859f08f2 0x19e08c80490322 0xe42a98001110d) (w 0x1412000c049006a 0xb242b285f90d0a 0x9444b386110a2a 0x22e31288a30e72))) (q (q (w 0x16e0c88c8700b5 0x221c3998d0106d1 0xc9c31288a300b6 0x22c67a869d0c76) (w 0x33d434e863b0002 0x12408c803500ce 0x15425240018f66 0x35ca033c4270b0a)) (q (w 0x328c14580c901b2 0xc944ff8d3f0e0a 0x283406b82fd0396 0x328c16480670776) (w 0x12427b80350006 0x22e3d980010232 0x1e5a064c12f1419 0x32406bc739014a))))) (q (q (q (q (w 0x3b40bc888702be 0x283465183210592 0x12427b8003048a 0x228c69c86bd006a) (w 0x404586251096 0x39c22240018f66 0xf4c27285a901a2 0x34e436580030f02)) (q (w 0x37c1e987b906ea 0x43c084cb02aa 0x9144b740358006 0x17a42c28073003e) (w 0xf4c0fe8dd50b02 0xd400180010f02 0x56c09e8622806b 0xd400180010f02))) (q (q (w 0x154272800c8093 0x22e26584270b0a 0x139400684b30c45 0x43c084cb0116) (w 0x12602480350006 0x74a01dc03b0155 0x1e04024803502b6 0x321a045c0030002)) (q (w 0x154336808902e2 0x1e04213858500e6 0x145c12340c98006 0x1ac416f87570e62) (w 0x2fc55680c901a6 0x228c42586bb0d3a 0xf4c01d862519ea 0x22c02489050002)))) (q (q (q (w 0x1cc020403b806a 0x1060738585060a 0x840558d6101a5 0x1aec06b8aad0082) (w 0x18946fd88a31096 0x4001878107a6 0x124045803b120a 0x21043904035806a)) (q (w 0xee265813d0a4a 0x11e40b88245044d 0x16140398055001a 0x212c00187810a1a) (w 0x12cc00640418c4a 0xec02087208093 0x43c084cb01c6 0x167c256403b8006))) (q (q (w 0x10a40c8808313aa 0x221c15640418bc6 0x188c0338d050592 0x10426580e3048a) (w 0x43c080350076 0x36b4286403b8006 0x1e046cb81fd0926 0xec01a80030002)) (q (w 0x7a407380308083 0xc60c8815b08f2 0x161402a8a670111 0xd40208031084e) (w 0xec00080030f02 0xb2425e854c8117 0xdc42888515092e 0xf4c69c86cb088a)))))))) (q (q (q (q (q (q (w 0x5c400180010f02 0x52403980d10cda 0x34c006811d0a3e 0x212c0f480ab1816) (w 0xc44828a670c4a 0xc3c080350082 0x1ecc045803b0002 0x161423e8d9c8063)) (q (w 0x1e201ac2eb0a1a 0x1c84095849302c2 0xee26580350ea6 0x16142e784a50b7d) (w 0x143408e82eb01ce 0xec6cb81fd0926 0x188a020c0030f02 0x132c01a80410aa6))) (q (q (w 0x400187810062 0x3d4668814c80f3 0xf1c208811d001a 0x36bc66984051612) (w 0x22e24c8c311816 0x1e046058567006d 0xf7201bc0410006 0xca423b80d3077e)) (q (w 0x24141ad81750642 0x22c17280cb0592 0xc3c08daf1816 0x1e402084991862) (w 0x189435d884b1146 0xc40008cf50d3a 0x24640188001006e 0xc402080791b5e)))) (q (q (q (w 0xde00180010f02 0xc8406983bf0899 0x16642b082ad0d62 0x241467a869d0df2) (w 0x36bc04d891900b6 0x22c164849907b6 0x1e04018804100f2 0x7a401b80010006)) (q (w 0xc402080791b5e 0x600180010f02 0xc663a8ae1194d 0x280201bcc650f29) (w 0x7cc0b7405b903a 0x129c0c8834d09ea 0x429581190bd6 0x1a0c6a687ec80f3))) (q (q (w 0x14ac541806f123a 0x1d3423881b280df 0xc3c1878b076e 0x2cc1ce409b8002) (w 0x2a404d8001046e 0x408480830ab2 0x2ce07d807c8137 0x1efc3e083650ea9)) (q (w 0x1a7436884890f26 0x3261f38c98817f 0x2cc40598ce70f3d 0x1eb2059c1190f5a) (w 0x26c05940cb80fa 0x1d0c612876c8137 0x1b643fe82fe8167 0x72c24d8733064e))))) (q (q (q (q (w 0x19f467a869d0166 0x28a06bcdfb0ca2 0x132c03e40a39042 0x16fc2c240d98232) (w 0x130c06dc0e70926 0x13cc000805f017e 0x33d408c802d0f3e 0x1eb406c8d390dae)) (q (w 0x28c6f08c98817f 0x19f43d680d9017e 0x464016879f1bf6 0x6443c0409b8136) (w 0x400180830cca 0x25a424e837c817f 0x262c2a885ab005e 0xfbc2d1852f05ce))) (q (q (w 0x14fc248816f0cba 0x167c11a800d01de 0x644533800103e6 0xf7c23c804481b3) (w 0x4640c880d909ea 0x6ca05fc09b017e 0x8ec05e82c9099a 0x1ec5028129094a)) (q (w 0x39c0a6814900e6 0x1d4a05ecdfb0002 0x2efc3fb83db0ec2 0x2fc67a8001017a) (w 0x46404d8a6701c6 0x17204dc7ad0f6a 0xdc403a824307ce 0x1e7c073806d0e7a)))) (q (q (q (w 0x2cc422c8463177e 0x26c08c80bf0f6a 0x266c0af87c080bb 0x1cfc03a8243013e) (w 0x2fc04d805d0f26 0x341402c875280bb 0x16667a869d0f22 0xf24653823b0b4d)) (q (w 0x120402c84bf110e 0xffc3c0885102e6 0x1ed402e80030002 0x1b6249815680b3) (w 0x230c24380b913d5 0x26e073847f0b16 0x31d411d82df0ea6 0x12dc0638887194e))) (q (q (w 0x46403684f300b2 0x227a04fc00100ba 0x96405786110592 0x21404d81290476) (w 0x39c213858508a2 0x92402540b98002 0x1e546f986110476 0x1b9400087390776)) (q (w 0x1d4a025c6250dde 0x1714025838705be 0x402c80b9013e 0x1a3c02e811900da) (w 0x14fc17c404b813e 0x179429780f90bda 0x2e4443815f06d2 0x4025803102b6)))))) (q (q (q (w 0x1ed402e811900b2 0x1ce41dd82f68063 0x33d434e84aa8097 0xcc45ad8730813f) (w 0x33d434e809f05be 0x2c043398a328173 0x28f431b83db08b2 0x4195804b0172)) (q (w 0x1b2c67a869d00b2 0x464016879f1a72 0x329a05ec03100ba 0x1cc205fc88706a2) (w 0x35c0e580e70936 0x17c3c880b30142 0x427980bd017e 0x19f408c803100b2))) (q (q (w 0x10bc20b40a19bf6 0x12d405ec6370842 0x124c006804b0172 0xc402c80010656) (w 0x2845338cf50d3a 0x1aa05cc05d0232 0x1ce402580750486 0x19f424d873c8097)) (q (w 0x19c3a9406b9bf6 0x57c04f82c905be 0x12c03581cb0166 0x37ec34e80a10172) (w 0x464018805919ea 0x4b80ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966266),(1,1523767),(2,10067435566),(7,9187564032779745599534),(8,621521164245898494469209456686),(9,58830784421895),(10,102815948431406),(11,132506251829294),(13,76473782007651037140680736),(15,123154899255329),(16,1053925885352951841),(22,1035946124278947887),(23,123159598211216),(24,136351924469792),(26,136901479833734),(27,108207347195509928664449062),(28,2048231),(29,1121519464799674401),(31,1761313),(32,136904231567393),(33,14429692049),(34,968376186748157998),(35,37480648475195075696345126),(36,86321461862534),(37,136351925084192),(39,102266863411246),(40,127005002620974),(41,1504328733741948942),(44,136351925280800),(45,9187564043776002818224),(46,136354475753504),(47,9335137998015013797935),(48,1035927975759634457),(49,139104395567159),(50,4125806661722748463916186885165013367534190598),(52,36271907132028932963270696),(54,12282208302),(55,9335174030110903509175),(59,1121528812326428718),(60,136904701329454),(62,1117019163707097185),(64,123709487816849),(65,9731956782),(66,9597706286),(67,9597673518),(68,648596970684858415),(69,75264487721577130220560528),(70,16980435131),(71,1040449174217523246),(72,7464236255425580095622086169927728),(73,12282028078),(74,765703205647949870),(76,1062963870932803631),(77,72846082490870076175155334),(78,1040449721490096263),(81,91283050019909639678656559),(82,111233499189736339107340305),(83,7464753769373254943875359356887087),(84,132503030603822),(85,76473708756673471066538017),(86,9150625494890412605486),(88,131947905613856),(91,626472923480504639755627323545),(93,80273946492974),(94,9335137992517052768395),(96,14429937710),(97,15033663521),(98,6899897521421925163148),(100,544988887064510481),(101,1117019166458962054),(102,544961395582771217),(103,4340960596166344098156036932944019),(105,1134990678645768225),(106,15533275451155380887574),(107,579411252497865108047815630880),(109,8486340044052935942191),(110,14161199251),(113,100615851221126),(117,80273946525742),(127,1585399016740028448),(128,563003281882980378),(129,8264825971336050040848),(130,8264961083726608728111),(131,130872972157180370634285070),(132,132502560841774),(134,76473745654668521614262319),(135,1441218405239021600),(136,4381532852081048213366829793575056),(138,9298275959189354766361),(140,1523894),(141,1121523315976618153),(144,1126002723327811731),(145,6899906541816393212043),(150,9150287688076464881681),(152,123159865688096),(153,8670793953643472494638),(154,103372308198056926615625750),(155,9187451388354644795424),(156,6936786505969716887691),(157,4462655056206179551408873255616652),(159,1121523313157791913),(160,8892366574258851520558),(161,9187564043226314358928),(162,508962839495827488),(163,100615112966190),(164,1261718),(165,1261710),(166,1228942),(167,10335993998),(168,1040393642839498784),(170,9150666050926625734753),(172,1135043457754267736),(175,2072811),(178,13873068553795116441721),(193,1085490665967960097),(195,100616656707630),(196,563012083009773610),(199,100616522227758),(200,127005875298350),(203,819747502366441519),(204,1035920284480225327),(206,76171219020307545581469743),(208,9150269673679834505239),(209,9150666050926557913120),(214,9298280541963484414166),(216,13208350699117684908079),(221,123707608768662),(222,8892371074009248358446),(223,1121499123834839191),(228,12415631392),(232,9150593952648576835612),(233,10470162465),(236,132502762119214),(237,8486511197880870289497),(240,102815813951534),(243,9335137998015013806219),(244,85772108693537),(245,1053936882281431087),(247,1116946039740956704),(248,14429593735),(254,123155504037921),(255,7342539321923554608830255066447904),(257,1135044011470020809),(259,9298276029016866996376),(263,1396199451059863574),(276,15054128499943426236448),(278,97318255845422),(279,94019452526638),(288,13577348635934796931113),(300,132503030800430),(301,1139547611097522321),(304,797231703320035375),(311,1058448727105191982),(315,9298276029016866521177),(316,9187564034427402395801),(317,1121514516997644435),(323,76473450479681262699864120),(334,76171477306276165736333480),(335,8486322008206633984042),(336,15532703494002704834582),(339,1121499123834855559),(348,136903359135890),(363,12415533088),(365,111230362932560310414999606),(378,58830852251686),(381,8634112140176970268700),(385,1139513522344231051),(387,9298276029012705771609),(393,1121499123834781831),(394,1121528814205984817),(396,75566497648920365718929455),(405,132506251927705),(406,137454725906571),(414,16846184635),(417,16980074653),(419,9335174030110903418912),(422,1121498574078943278),(423,5111781306087448420074736876699680),(424,9664077871),(430,9150404794864540024864),(431,175925887369248),(432,175925618933792),(437,113648177331480815502811164),(441,1116992773615460380),(444,1121523315238314134),(449,12684034080),(453,1130536011581227179),(454,1585329197751697440),(455,623997044324473762466791555222),(457,1121514518809747640),(462,250),(463,1080943079433035808),(464,139103322169489),(465,8486511163792654278743),(471,53331481591822),(472,36271944012020027274690592),(475,136351656902713),(476,9334894775044209459368),(478,14832722058),(479,139103053217825),(481,9335169526511544574109),(485,12550611091),(486,1441182120482643985),(489,704545),(492,3948067150367910387726),(497,12987624852547017826336),(504,1117016417008984216),(506,1035946675981140168),(507,66524480462880),(508,12986944724889504055321),(509,139103322177681),(512,9298276037810811961432),(516,2072763),(522,1080987619788210320),(527,1058448728715903022),(529,132506252402845),(530,1121520016703504534),(531,123707340308633),(532,123705394077742),(534,139104395993304),(536,9187559539076595622088),(537,1139543212648317130),(540,136905372737693),(541,9335174030110500782264),(542,12282183827),(544,1540287703315832914),(545,100615649869962),(546,12618689922693643943958),(548,1139543211641364653),(549,1925307),(551,118761685926038),(552,10268762158),(553,11878760480),(555,10268844167),(565,66526292402201),(569,1135030815652741276),(570,138553566240924),(574,12349530259),(575,132506252288153),(580,12987624804171660402720),(585,12282208403),(592,9150598488137800417432),(596,557138306461838821665126088838),(599,1013427026764472460),(601,10537279627),(604,75564800543959784178663558),(605,1135043455740772409),(609,871585959133831136440144814112),(611,481941790816395311),(613,12282110087),(618,103916399558813),(621,1585320401323098144),(622,1585320401323032608),(624,309521583996839002460630941736),(627,10335903790),(628,1035946121862725766),(629,10335953035),(630,8486475169636829028506),(639,9335178522162168692904),(646,12282183833),(654,102814404665390),(656,126458670014677),(657,1121496924475826326),(658,10335952942),(668,1932170689885429782),(669,972895731307700371),(675,9224218816399394627726),(677,84672664100910),(681,136904298438801),(683,1085494517749325969),(684,132501419991086),(697,14429577351),(700,1139547609352282265),(702,118210788769938),(704,1035951069262037025),(705,14429634695),(706,12282175630),(707,66527433523256),(709,132506252345520),(715,1657386792527921200),(718,103915459821614),(720,8560329705972183662639),(722,8486322022506594091054),(724,69520097640877802478682159),(727,8486326530504804843567),(728,9224214310050988122158),(729,76473192009122788559372335),(731,8523413684433464639535),(735,69520097640877802478755887),(739,792727003308638254),(740,1058470169796493358),(742,9799065646),(743,828762946549137454),(744,9187564044321865908271),(745,96767157788718),(746,102816149495854),(751,4464621025927287398432),(752,1040432130646196270),(753,123705125642286),(756,131956428898385),(765,828762948562632750),(771,8486331036855090610223),(774,1711436585662906428),(775,1711436585126035516),(776,3758489632),(779,16443482301),(780,842268247806033966),(781,69520097645399546329890863),(782,968374534997590063),(784,623997044324487282064853745711),(785,10470228001),(786,424),(788,75566497644411816678342703),(790,623997044324487282064853655598),(792,76473192009125537338515503),(796,62128917250080),(801,222652312666118),(805,3449143),(808,3547451),(809,463901001343385614),(811,100615649959983),(816,1080943079164600352),(822,11142482000992471924750),(824,842267148361449518),(830,3547439),(833,1121528812863414441),(834,14564253847),(836,3547447),(838,819739804778512417),(845,76473782579670868758519963),(851,3547457),(852,30790016974870),(855,222656742391880),(861,3481935),(862,3514703),(869,3514711),(875,3514721),(876,1441184320109936669),(878,911200040096166724809433808943),(881,3449191),(882,3481959),(887,3481963),(889,139104932864145),(898,3449203),(905,702640715096104976),(912,123155772538913),(959,9150548930945954291766),(1005,563012083009585200),(1006,1441214007192518703),(1009,72543814282076662012780625),(1010,1040432681274458250),(1019,53332220182560),(1020,58830784872486),(1035,118209782169742),(1036,1396182408629731366),(1042,15100723342),(1055,1504328733740892174),(1057,3099395317540793450536),(1058,139103322218696),(1061,3481903),(1063,463901001410535438),(1064,132506252443793),(1069,1117015865104793657),(1073,96768432914478),(1081,12550627462),(1084,123709554925713),(1091,138550948626493),(1092,68722698223645),(1094,1135035759427665981),(1098,116560246309013),(1101,1121523862846480534),(1110,68727597662268),(1111,102265051635847),(1113,14429667481),(1121,132506252378321),(1137,1126029114626760843),(1140,1139543212648317098),(1144,626473224678649094022084427801),(1146,9298244509318174744777),(1151,14429937811),(1154,131951059410991),(1155,14020088508102268911645),(1158,13577366650333239574575),(1164,1080947483117223969),(1166,136904298930380),(1169,83016886444082),(1171,1135044010866049236),(1175,9261387053816064991401),(1176,138555176919241),(1183,12987070831177165438993),(1198,123707608735891),(1206,1441220603993653277),(1211,123709622419609),(1216,26391433527334),(1217,842273747645841542),(1219,66524144861216),(1220,84672462856331),(1221,1085494518957400233),(1225,12322888965331752198158),(1229,68723436552224),(1234,9187514500331140153544),(1240,1044962122311319752),(1242,76171514195260712118812839),(1250,1121528814205984976),(1254,123705394077835),(1256,224858516987944),(1258,12282159242),(1263,827016490277817631779909394449),(1264,30789479956497),(1266,15101264080),(1267,9224218816401273946282),(1269,15101296856),(1278,14429913271),(1281,9187564043226314358984),(1282,130872972157180921396854798),(1283,1058448728984338571),(1286,62126433886240),(1287,123709823844560),(1290,2048215),(1296,9298276029012973977660),(1297,14020088512500718198876),(1305,1540357522304196630),(1306,96723215973965194959642656),(1311,9224214310052061986962),(1313,8486466123397393989648),(1314,16106528815),(1329,837770147146154130),(1330,8523233532199885226119),(1331,127006076756103),(1340,9298280541963484373208),(1341,1135044011470029001),(1347,13208918221938892398639),(1351,12987192428367037726752),(1364,96723363809133159824875552),(1367,1121530462130856089),(1369,8486466127797655748697),(1371,9187564034978970435768),(1378,12323506031606749069326),(1380,1139513522277163178),(1382,13208413748962376736809),(1383,9298280541963484332243),(1388,9335178537559492624589),(1391,9150666047630171045977),(1400,1080943082922696719),(1401,1085495068377948360),(1412,123709890822301),(1413,222104838873135),(1424,123707608768654),(1429,8265118744350733107257),(1431,134702389682322),(1432,79171347480608),(1435,75564763632450092297044119),(1436,98416425255046),(1440,14429642890),(1445,76473782561663618685304988),(1450,1360113478899384337),(1452,127008760782983),(1454,963870386017198219),(1457,8486511180284925698087),(1458,1121528813870399654),(1462,6125540257300004097690147737665578),(1470,62126433763345),(1471,1008892086827352125),(1475,1121499123901980838),(1476,1121528813870252205),(1480,56826413423925238221193362),(1482,129205234262155),(1493,1040455773099180166),(1501,1657386792259428400),(1505,32989040082969),(1512,76171514195260712118837398),(1513,53332488683552),(1517,11806479219253095694365),(1519,9799082127),(1520,138548934877277),(1523,136904298659993),(1524,56826413423925238221193367),(1529,138553297805468),(1530,138553498763357),(1540,1121496924475957398),(1542,84672462856327),(1556,8264789916148537090080),(1558,1117015867252736089),(1560,131955691233424),(1565,9335178522162370076818),(1566,128658296438834),(1572,96768433111086),(1573,11585609153591711776815),(1575,1130521717258764434),(1577,1116971880478548015),(1582,702640713217220636),(1586,1612345848116207654),(1594,4026990624),(1596,9150666051479267508390),(1597,53332488618016),(1600,76171514195260712118722727),(1616,1035946125889290374),(1617,62126165450784),(1619,4026925088),(1627,842273747646120104),(1635,126451085828138),(1639,9224218816401475289258),(1646,1135044010865787060),(1651,136354474958935),(1658,413),(1662,9150620988537844391975),(1665,75264635363109005356892328),(1666,139103321661585),(1673,12683968544),(1688,1040455773099180175),(1692,428),(1695,420),(1704,136905372737756),(1709,132503030833198),(1719,995412625906122888),(1726,1117024661197946937),(1730,9298275974030614200352),(1733,15033630753),(1735,1053969320760361103),(1739,123155772473377),(1751,136904298651801),(1760,563016481458970684),(1761,9298280541963685273649),(1763,10201014327),(1765,1121528813870096557),(1767,16980385979),(1772,819738704729284624),(1776,9664471121),(1789,432),(1790,14429905050),(1794,1135033560404377661),(1799,1008927826593251472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x19f43ea83c30145 0x1740008dfb1336 0x1643a382430f36 0x90c09680310096) (w 0xc4025879b0e8e 0x1b43c0403180b2 0x60c000404b8006 0xb8c08540598096)) (q (w 0x4a40b7803d015e 0x26c0428d5b04b2 0x39c213847f0b0a 0x12c02c801703d2) (w 0xc43c080010126 0x36c3c0403d8006 0x132c02440598006 0x3202ec1fd0093))) (q (q (w 0x164001878114ca 0x174073850d023a 0xc43c0803d0926 0xdd455940598006) (w 0x2092033c4451466 0x1b2c03380d10b7e 0x124c01f83d31a72 0x1e0402c80010656)) (q (w 0x1ae01e80030062 0x419583bf0179 0x33d4388816480db 0x38c006806d01a6) (w 0x124c01f806b14ce 0x1e0402c80010656 0x1d1a035c0030062 0x1ac3ae815d0092)))) (q (q (q (w 0x424980590656 0x12600180310f02 0x16602480c30061 0x127c44388ad0f6d) (w 0x15404488511a0a 0x1e0400084270b0a 0x164024803d0006 0x1ae23a84a0807b)) (q (w 0xfc42883ff077e 0xc401e81e90002 0x522018c0590092 0xc3c080f5115e) (w 0xf401887b4807b 0x264c3ab40318092 0x14e469c403d8e62 0xbc707813a8093))) (q (q (w 0x1340b78b891b96 0xde40c6814f1136 0x16a4531811d0a56 0x402180f9001a) (w 0x40c52140598926 0xf9c1fc803c80db 0x34259806d00ea 0x189435d8cf50da2)) (q (w 0x16a406887ad0f3e 0x249a01ec0590926 0x2714498802f092a 0x50c27a854f02be) (w 0x14ac01c800d0966 0x10401a8059007a 0x124c01880010872 0x41a017c04b0232))))) (q (q (q (q (w 0x53201ec73d00ea 0xbc53380f50b7e 0xbe02581190926 0x2fd4443860d0f6d) (w 0x116455780b70b76 0x156467a871d1662 0x1040738523058a 0x464175800117ce)) (q (w 0x2f9c3d68031005e 0x12e018811905d6 0x3e402280dd1941 0x2a41c5404f809e) (w 0xfe459883db0212 0x1b44000875308ca 0x13c3cf839d19ea 0xc408c84cf0082))) (q (q (w 0x3a027c7ad0096 0x9ec29d816f1186 0xd34000804508f6 0x1eba007c0310232) (w 0x16c0b8851518ca 0x31d411d82c90bf6 0xbc08c8887194e 0x1894372879f0002)) (q (w 0x116027800f0062 0x1b6402cc1ff0ed9 0x18943778cf50d3a 0x30f42d6844080b7) (w 0x5c413384590a06 0xb2416282c30876 0x17642c6837500b6 0x18943728d390d96)))) (q (q (q (w 0x57c3c887af0c0a 0xbc08c8001008a 0x13c00780310f3e 0x329c0998c74808b) (w 0x114077815f110e 0x180a02dc02f0232 0x28cc22c805b085a 0x34e4365804501a2)) (q (w 0x3c3cf8001073a 0x5c0f4400f809e 0xbc000804f001e 0x3e01880790096) (w 0x17d430382990c35 0x4c400bc0010d06 0x2fd44438c750592 0x116279800100be))) (q (q (w 0x1a7436c80590ed5 0x12e31286ef19ea 0x13e3b5837505f5 0xb1422c80d10091) (w 0x12c3c84059802e 0x42c6804b8592 0x99c625405b8bb2 0x13c06883270586)) (q (w 0x11640b887910092 0x37ec328801700b2 0x31d43028886809f 0x1e7c02782c900b6) (w 0x3c0178045005a 0x1e42022c1190062 0x2114068885101ae 0x11422c848b0092)))))) (q (q (q (q (q (w 0x17c08c802d0f3e 0xbc00784f30002 0x12c00b404f8062 0x1634302805f009e) (w 0x13cc08c85d90002 0x12e018802f001e 0x35a027c5770b4d 0x14542e880370996)) (q (w 0x13c61e85bb0be6 0x230c06882c304ce 0x121448e81710092 0xb2400b805908b2) (w 0x221c6538c750476 0x1b94016879f0096 0x3c01780010c4a 0x5e02281190062))) (q (q (w 0x5c0208daf0c45 0x5e01780310232 0x18740a6800b0111 0x114c1c7402d81f2) (w 0x226c016825b110e 0x4533852b01f2 0xbc00780170232 0x153c18a400f8062)) (q (w 0x221c30181ad194e 0xe40078001068e 0x3e018802f002e 0x1bc53c8bf315e5) (w 0x3c3c080411aa2 0xc401780170a56 0x222000c0010006 0x39c213882500aa)))) (q (q (q (w 0x9f4000400383d2 0x5e3008000801f 0x2016c1df0001 0x47c000402f824e) (w 0xde09280008063 0x2020c31d0001 0x17fc00040458636 0x13e18f80008097)) (q (w 0x202ac3170001 0x7840004015802a 0x16e13f800080b3 0x202fc30b0001) (w 0xcfc000406d83ba 0x1d6186800080df 0x203cc3cb0001 0x2574000409b90e6))) (q (q (w 0x2862048000813f 0x2051cb210001 0x16c400040a98896 0x2ce2d98000815f) (w 0x205bcbe90001 0x172400040b99722 0x2fe47f8000817b 0x2061ccb70001)) (q (w 0x48c00040c78baa 0x35e30c800081a7 0x206cc51d0001 0x18a400040db8972) (w 0x236046800081bb 0x206fcccf0001 0x107c00040e393ce 0x3ce497800081db))))) (q (q (q (q (w 0x207dc6310001 0x135400041038606 0x42618c8000820f 0x208cca070001) (w 0x2e1c000411d972a 0x48e0df8000823f 0x2092c5470001 0x2b240004127947e)) (q (w 0x4ae6e780008253 0x2096c4490001 0x19c4000412f8686 0x4ce0a080008263) (w 0x2060c0c10001 0x23c00040ad815a 0x4ee0dd8000811f 0x209ec2a70001))) (q (q (w 0xc4c00041419306 0x4860908000829b 0x20abc33d0001 0x9bc000415b966e) (w 0x57e0f3800082bb 0x20b0c3b90001 0x2df439b4001818a 0x4043b740c58f12)) (q (w 0x47a0b2c7bd0fa6 0x1f020b3c2e9030e 0x238c05e417396fe 0x2bc05e4175802e) (w 0x2be00b84f302ea 0x274205ec2670089 0x43c2778229159a 0x1ed43d787b10f6e)))) (q (q (q (w 0x1b446fd86a70f02 0x5d631286e519ea 0x32639e80c90f3d 0x8bc0b782e5023d) (w 0x4c20b3c167002a 0x320bcc015029a 0x344228807901b2 0x1e0408a80490ea6)) (q (w 0x28467380c10f3e 0x4563d680c10f3e 0x5f607a8087029d 0xdc0a3407d80fa) (w 0x50203ec07d005e 0x5740768087010a 0x45403e87ac81db 0x17602e872080fb))) (q (q (w 0x169208ac46500c1 0x1d4c07081310176 0x3043cf81150292 0x51e08a87528177) (w 0x3043cf80bb0a96 0x57607281468177 0x1e7c05d809b000a 0x115c39e40bb8182)) (q (w 0x1eb20bfc3e70ea6 0x59c22140bb8176 0x11f42e7405980b2 0x15419081c902cf) (w 0x1520c0c0590282 0x48c11d81839a26 0x602063c0d9018e 0x2ec02c80c702fa))))))) (q (q (q (q (q (q (w 0x3ac431405980fa 0xdc01786110476 0xdc0b381790592 0x1f405d8059005e) (w 0x24c01a81fc80b3 0x1f405d80590076 0x1edc0c487b0806b 0xd8202cc7b30f5e)) (q (w 0xc8405e407d859e 0x27c2e6814a8127 0x1b2c03380350177 0x52406887b51a72) (w 0x26a033c0c10f3e 0x31e03380bd88a2 0x14075c0d10269 0xdc69c86cb001a))) (q (q (w 0x1e7c0638067005e 0x2d7406c40058182 0x24c49140678182 0x53c3a982cf1786) (w 0x49c0988781010e 0x1d4c5e180c48127 0x2b12063c1250642 0x24c06380d980e6)) (q (w 0x2ec69c86bd0852 0x1e02049c0350182 0x174c3a9823b00fa 0x37ec353814f001a) (w 0xd405d85cd00ce 0x16940e0805880cf 0x12c033800901b2 0x34e435e84290126)))) (q (q (q (w 0x16601a80c1015e 0x7ec3db85691085 0x1844663826b02ee 0x223470286a90566) (w 0x11a422f8bc3059e 0x70402487530f02 0x1e7c0a785a501a2 0x1f60608dfb0d12)) (q (w 0x8ec116800f0305 0x4cc03b801102de 0x2403e807300a6 0x2ec1ce804b00ce) (w 0x34e435e80590872 0x2bc00280c1006a 0x460958034801f 0x1edc3b38dc712d9))) (q (q (w 0x19e6fd86a700b3 0xc43c080bd0022 0x14c4f2400f801e 0x1e7c02484590023) (w 0x1cc0688d390d7a 0xd406081490296 0xc405e862280a7 0x32007c00f00a6)) (q (w 0x21c04a4077831e 0xb1c0f481410c22 0xb2417589d50bc6 0xdc0b3817900ee) (w 0x140298031005e 0x1f42002c035001e 0x171a007c789021e 0x280c1c780b7016a))))) (q (q (q (q (w 0x2e246e58d5b1262 0x13d431680f302de 0x14054839d011a 0x1400a80ac806b) (w 0x1de0b680ac80a7 0x1f608380b70291 0x2dfc510408782d2 0x1b5c1f180938f82)) (q (w 0x21c094879f1a72 0x3a04ac0c1011e 0x3e67a869d06ba 0x27c1db82af0f01) (w 0xc8402a80b904ce 0x192c63c8171001e 0x10a405484f51a7e 0x3040478169012a))) (q (q (w 0x7a2007c00500a6 0x365c0068095813e 0x21c007852509ce 0x14c02880c1011e) (w 0x3e0028077000a 0x1400a80510019 0x2b4029c037005e 0x35a007c005001e)) (q (w 0x241c3b440778106 0x31ec3dd87c10f7a 0x1c7403e85e917ea 0x2dc09d407d99ea) (w 0x185c5074083820e 0x21e61884850bea 0x21c06780d1041d 0x214006809f05e2)))) (q (q (q (w 0xc8402f859d018a 0x192c27a8bab02e2 0x1f404180391a7e 0x3c04680510152) (w 0x5a400a805300ee 0x14060808f02da 0x27c02c8780801f 0x1f4041800f0172)) (q (w 0x2340548cf50d3a 0x5b400a805302d2 0x14060808f00ee 0x7c0378094801f) (w 0x139c0a580b7001a 0x14403b800f0292 0x23c0b6801500a6 0xd3a007c0c1000a))) (q (q (w 0x7e190806f07ee 0x15413388190f01 0x37ec3448129003e 0x14543bf8586803f) (w 0x15413389b1055e 0x23d404f83b70706 0x4a46fd8689003e 0x5c43da80a909ea)) (q (w 0x23c00a8d5b1892 0x1bc0f4401f8182 0x7c0a48079016e 0x1dc01a81bd001a) (w 0x5a400a81d900a6 0x304002808f02da 0x3b46c7400f801e 0x23c00a80530bc2)))))) (q (q (q (q (q (w 0x1400781910182 0x1f0c04887c8800b 0x9ac16582ae801f 0x7e1778278802b) (w 0x194c0d481c500d1 0x14542cb4035909e 0x1894425822480a3 0x187a02cc07300a7)) (q (w 0x57c2198075077a 0x5c27988e90aea 0x11e02387f880bf 0x261c30881ab00c9) (w 0x6c43828013043a 0x11c0e28d3f0dc6 0x37ec344817b002a 0x9d400c86428027))) (q (q (w 0xd416888190566 0x4c11382451616 0x37ec344867d002a 0x6c41c28047039a) (w 0x5ec3fc8d3f0dc6 0x9dc15087d48027 0x66174813e802b 0xb2408f8c810331)) (q (w 0x337201ac0051946 0x47c2e8819902d6 0x9041aa84e080cb 0x158c5118dc10766) (w 0x1ed43d88245121a 0x1c7437c87b30f6e 0x8c044406999ea 0x3203ac14b0292)))) (q (q (q (w 0x4da03bc14b00f6 0x1e9c3d0863908b2 0xbc2c1800c80fb 0x22459c814e8107) (w 0x70402c4085800a 0xc84020812500b3 0x1ecc1c687ac810f 0x28469c86d717ea)) (q (w 0x65a047c79f0086 0x14048cbab0236 0x23c21b80a909ea 0xa040b681ea811f) (w 0x144a04ac0dd024e 0x23c60680290056 0x53a014c0a909ea 0xae00280891682))) (q (q (w 0x14c08283b115e1 0x152047c5e9120a 0x23c2fa81c1165e 0x23e2ec80e90d0a) (w 0x1164595893f0f6d 0xb2415c808f089e 0xe7c308873d0642 0x16dc4828d390dae)) (q (w 0x13dc050802b0016 0x2a427a8029000a 0x53c02c81268057 0x241bd80f7189e) (w 0x1401489050056 0x1404280dc8057 0x23e02b814a80b3 0x2a401584f50121))))) (q (q (q (q (w 0x2eec3ad40ad800a 0xb6c16780e50dba 0x1684308814f0a2a 0x1be4056811b16b2) (w 0x2a427a802b19ea 0x2840028029120a 0x9140438a0c8053 0x1fc0a5402b8f66)) (q (w 0x464015800d010f 0x89a015c005002e 0x53c039838d16c6 0x1b5c3d980f1048a) (w 0x2b66fd867d1a72 0xfd422c80b11655 0xb2405682b90726 0x1a9c0218bf51552))) (q (q (w 0x1f8c07f40ad9bf6 0x2be3cf86d7151e 0x1e0c058c4c70f75 0x2834651800f015e) (w 0x343d98079048a 0x1764056879f09d6 0x33d437c8d390142 0x21c00280290056)) (q (w 0x5ac68185f4801f 0x2c015c0b9165e 0xc841648055010a 0xa7c1cf86610382) (w 0x1400789050052 0xb240158054810b 0xe7c33081c10642 0x24140428009053e)))) (q (q (q (w 0x3e0028029001e 0x1b5c506838d02e5 0xc45fa8d3902ca 0x140078029822e) (w 0x2914502400f8142 0x37ec40b807301f2 0x11403680c28057 0x24141af83210082)) (q (w 0x1066fd86a709d6 0x13ac4828b550e79 0x1040ab8bab02e2 0x37ec33e8019001a) (w 0x66002800f0056 0x124c16182c91551 0x2812020c05b01de 0x30340a7890500e6))) (q (q (w 0x10400c804581ea 0x2840028dfb0d4e 0x5ac3034019801e 0xb24091811f136a) (w 0x12cc03d8aa9029e 0xd44ef87bc80b7 0x16c2f4873d00fa 0x34e435e802b001a)) (q (w 0x646fd86a70082 0x11400280a1001e 0xa400780051bf6 0x1d2a007c0050142) (w 0xb3c3af875b17b6 0x1e400640199552 0x4bc6cb872109d6 0xa60a4814b0046)))))))) (q (q (q (q (q (q (q (w 0x124015c4d70f71 0x1ec43db80910fb6 0x704093801702ae 0xfc122884f00a6) (w 0x1cc068878107a6 0xd60a4814b0046 0x340b1807b0e89 0x52c01180350f7a)) (q (w 0x1e46c540358292 0x3c0148005006a 0x11622b809a806b 0x16e0188d970e42) (w 0xd4073803b03f9 0x3e007805b0292 0x13dc651814510b5 0x3c00287b30346))) (q (q (w 0x12c020800c806b 0x55201dc00501b6 0x39c4c4404182a2 0xb7c05287550e7e) (w 0x47402087bf0f76 0x19f437c83210076 0x328c50686bd0d4e 0x1469c8dfb19ea)) (q (w 0xee3d98035001e 0x24140398a051bf5 0xec07a814f181a 0x27f201dc035000a) (w 0x7bc3d4404185ae 0x30b422b85e90bbe 0x91402087ad0c72 0xbc01b800d000a)))) (q (q (q (w 0x1ecc007803b006a 0x34c401587da806b 0x49c00b81570f62 0x213c11381c102e2) (w 0x30b4070824500a6 0x34fc33e80d5002a 0xfc1e980051bf6 0x1cc0a480d1001e)) (q (w 0x16c01487810296 0x2b7c2004015806a 0xfc0078029002a 0x172007c03500b6) (w 0x3c00ac43d0a1a 0x1882007c03500b6 0x83a015c005021a 0x1a243c087af02f6))) (q (q (w 0x13a406880e91bf6 0x3408c84f50056 0x26201ac00f000a 0xcdc444860f0ac2) (w 0x2fd463d83db18ba 0x5ba01dccf50e3a 0xc840378ca71b86 0x13401d80010172)) (q (w 0x12c3db814b00ae 0xee2758119073a 0x90c3a084c70e85 0x2a3a020c781053e) (w 0x45401d873107ce 0x50c3cf8d390dae 0x1eb4275811909ea 0x3c0028035001a))))) (q (q (q (q (w 0x1d5c2638758806b 0x2c43dc403b8e9a 0x13d401581470f06 0x1e405f879f0152) (w 0xd60078005006a 0x74202ec1190019 0x2fd45e9830712da 0x1b5c1db84890086)) (q (w 0x22cc6fd86a71a72 0x1eb401a8a150096 0x49c047800c8087 0x12c0ce8baa80df) (w 0x342758c2880fb 0x12c03e817510b6 0x17427a804300de 0x10e01a800f000a))) (q (q (w 0xedc0ac82870f69 0x3c05f8c2d0f3e 0x1be0218079006a 0x127c096855709fd) (w 0x56406e805907b6 0x13d403e87f717a6 0x2fc616800b00de 0x10c03c8035001e)) (q (w 0x45401d4059800a 0x2fc3cf80590152 0x166002804300f2 0x1efc3c1846b0ea9) (w 0x1e405f879f00b2 0x53a01ac0350086 0x1d2021c0f70ae6 0x166003820708ae)))) (q (q (q (w 0x3c015815d0291 0x2a4021879f09ea 0x12c0218059006a 0x1c00280a9012a) (w 0x263d680350012 0x13a201ac6570911 0x11c3d1404381f2 0x56c02481c10f4a)) (q (w 0x30f2023c17101a2 0x16ec0238c0904ce 0xba422c811f0be6 0x12c30285370d06) (w 0x10c065808d0206 0x23400280fb001a 0x20fc6f087ac808f 0x9c2be8d390d7a))) (q (q (w 0x3d4606814f00e6 0x1407d808d008e 0x11e6fe8008804f 0x5bc036838300a9) (w 0xf202cc12313aa 0x16bc0a7814100f6 0xb941748dfb00b2 0x140d680650592)) (q (w 0x24054802709ea 0x1222013c047001e 0x3bc00687ad09d6 0x52469c86d701ce) (w 0x1842013c009004e 0xf608f82c906a2 0x1eb469c86d70069 0x30340a78025007a)))))) (q (q (q (q (q (w 0x14004802701ea 0x1459c80b28013 0xd600b8038804f 0x1d9a01ec0370139) (w 0x1eb4023c7b70202 0x3c01a805f00b3 0x17e0048031022e 0x68201ec0f70079)) (q (w 0xedc06a87ad0036 0x12c3cf8d3f185a 0x1eb406487b48037 0x6e3c0801b08ae) (w 0x19c04984570985 0xf43cf87810036 0xc40158d390dae 0x13d400780090136))) (q (q (w 0x13bc009403d80be 0x1b63ac87570027 0x2cbc61d85211695 0x1b45e183210212) (w 0x1be025860500c6 0x1bc00f857902dd 0x33f4157401f80c6 0xc8408488f104ce)) (q (w 0x1a241db806d18ea 0x1b602586051bf6 0x1a6c0b582970221 0x116408480e301be) (w 0x115c51a8b310642 0x3dc6fd86a700da 0x1b601781eb0096 0x1b43dd80130f71)))) (q (q (q (w 0xdc302801f00c6 0x16401887810136 0x1aba009c1170062 0xb2c585821d075e) (w 0x37ec3538c7506be 0x37c54385f8803f 0x118422d801f0642 0x115c0208b3108b2)) (q (w 0x34fc37181150076 0x7043c0801b0096 0x45401d84570082 0x1eb4023879f0f5a) (w 0x26c02f803d0026 0xc408b800f000a 0xdc04140138012 0x6e009800901f2))) (q (q (w 0x136c3cf846502fd 0x34e436b87ad09ba 0xcc12f8096803f 0xf6c2688b3100fe) (w 0x2b64038879f03de 0x12c0a681eb02c2 0x127c3d68be1025a 0x2a400d809b003e)) (q (w 0xbc00780050026 0x7f2004c0090062 0xe8a009c00d00f6 0x1e43a980610ca6) (w 0x7044ea800d0f02 0x13cc1968b39009e 0xf4c0028017006a 0x5240a5802300e6))))) (q (q (q (q (w 0x15c093401b8012 0x81c070800d003f 0x3c014807d0056 0x6c27a81490046) (w 0x14004803f0296 0x10f42868012801f 0x5240a58023001e 0xf642c0400f8012)) (q (w 0x131c0ed401387a6 0x4c275800d00f2 0x1cc1e9803f0f02 0x540a4814b0046) (w 0x6c3d8800f0092 0xf4c002814901a2 0x26004805b0012 0x1e003808700e9))) (q (q (w 0x34fa007c01f0129 0xfec22c878101aa 0x524068879f0de6 0x27540a440138012) (w 0x35200ac009139a 0x12c50a401b88b2 0x1e043538018803f 0xa600280199bf6)) (q (w 0x278463a87130e91 0x2adc019c2c90057 0x29ec4d283f507e6 0x11ec014819d16ca) (w 0x1405484f50012 0xaa014c01f00ee 0x1dc0148035876e 0x1d1200fc01f000a)))) (q (q (q (w 0xb3c4f08ca30102 0x1d4c00f87810846 0x52200fc0050012 0x10c200fc01f01fa) (w 0x279423989eb07fe 0x16dc09a804908b2 0x34e4365847506fa 0x6c43c40298f3e)) (q (w 0x9c01487810aa6 0x2c27a814901a2 0x2405f879f1a7e 0x2c03a801b800a) (w 0x7e00280a9003e 0x9e05f808d0085 0x1054567820309d9 0x2f7c07c847b084a))) (q (q (w 0xb7c6294029902e 0xee6fd802b140a 0x1cc5ef80270052 0x3e440b80bf0276) (w 0x3343a840278ea6 0x152014c7a90e76 0x1cc0e0814f0246 0x47c0b882271302)) (q (w 0x184433e83210592 0xf64828dfb073e 0x10e40d6803300c9 0x1427a8009007a) (w 0x4e40e080d2807b 0x222419a876716da 0x10614583210552 0x4ea021c0a70fa5))))))) (q (q (q (q (q (q (w 0x1043b384f701d6 0x184401480431112 0x1af44e68905073e 0x37ec33e8d390d96) (w 0x1060138cf50df2 0x90c39882df0e8d 0x1c441b5802b1112 0x15c02a404799ea)) (q (w 0x1edc02380a3020e 0x1d7a024c9cd057a 0x4ec03980470076 0x262c5d58049029e) (w 0x12ea01dc9cd0052 0x4ec0158047808e 0xa401d813501a2 0xf469c86cb0082))) (q (q (w 0x13d400689cd0142 0x24054801f004e 0x7e00f843d000a 0x1e00f80070009) (w 0x27c0a480e500ed 0x12c015401f8012 0x27ac4f289311612 0x12c5f3848f0592)) (q (w 0x524072805d001e 0x24213814b013e 0x9e003801f000a 0x25dc14e80a51af9) (w 0x984015888d1756 0xa4c39e81970952 0xa5c0b5816d0002 0x28d419080550172)))) (q (q (q (w 0x1af4353867d0df2 0x13469c8dfb19ea 0x13d4074808900ae 0x39402e800f0096) (w 0x109c0a5809f0292 0x1c00f80050012 0x11ac3da4001804e 0x1daa003c7810ea6)) (q (w 0xe4329875702a6 0x7c03980050aa6 0x13c0e080150f02 0x244e68b39002e) (w 0x40a4814b0046 0x5401f8012804f 0x91402940138002 0x48403540398f66))) (q (q (w 0xffc2c5825f02de 0xb401380130072 0x54027868d0382 0x1cc01f8005002e) (w 0x244e68b39003e 0x40a4814b0046 0x8c00d868c8027 0x7c000814b0292)) (q (w 0x244e689d50026 0xb2404540138292 0x2448c81e90fba 0x1541908dfb0d4e) (w 0x15c01f8b5d0246 0x140a480230112 0x56000814b0026 0x2400a84390005))))) (q (q (q (q (w 0x14011808916ba 0xfc0a480130296 0x14428740038002 0x2ac02181710ac6) (w 0x2464482866d0042 0x41c257401580e6 0x23d41f8836f03d2 0xdc400a808d1316)) (q (w 0x2d740018135088a 0xfc27a80d10012 0x5240118089009a 0x1b2c35e814b0026) (w 0x1be46fd867d1a72 0xf4c054800519ea 0x24400840038002 0xfc27a8073091e))) (q (q (w 0xc2138d390d7a 0x52401180a90012 0x4600280010296 0x44034832b03a5) (w 0xc213800f0096 0x2400280890016 0x40a4814b0046 0xd2000c0a90026)) (q (w 0xc400c400383d2 0x188c03387808017 0x132c006400f8062 0x24379800f001b) (w 0x3e0008037005e 0x37643c083cd0ea5 0x37ec35380a10056 0xc400781e9000a)))) (q (q (q (w 0x1f945e840118002 0xcc0008037005e 0x4018809b01ea 0x26c0004013800a) (w 0x5e0ca8b64802b 0x14543d882f50f5d 0xb2408f8cdd02e2 0x5c018813d0056)) (q (w 0x440508013002a 0x4018800f03d2 0x3e00280a909ea 0x26a003c0070f3d) (w 0x41d080070996 0x26a003c009001e 0xffc23a84a103e2 0x3401886230016))) (q (q (w 0xbc0048005000e 0x1e0078001006e 0xb244fe80470051 0xc400181e90056) (w 0x1400780070142 0x746b740038002 0x1e02003c0e5104a 0xdcc1a983371b0a)) (q (w 0x37ec353802b146a 0xafc24388948017 0x26a006c1130216 0x123c4f58473000e) (w 0x2400180010062 0x74c00540078142 0x2e018809b08ae 0x3416481d30055)))))) (q (w 0x114044801d004a 0x1c00580e70b0a 0x2400280030142 0x8031005e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h45 h55 h57 h59 h61 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u39 := (R (R (R Z4104 u45 45) u103 103) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2520326 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1094 18),(R Z2058 u103 103),(R u127 Z3165 127)⟩,⟨Z332,(R (R Z1285 u81 81) u121 121),Z2258,Z3572⟩,⟨Z585,(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R Z938 u17 17),Z1799,Z2794,(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z118 65),Z1141,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨(R u1 Z417 1),(R u82 Z1331 82),Z2341,Z3616⟩,⟨Z650,Z1500,Z2664,Z3875⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2904,Z4115⟩⟩,⟨⟨Z194,Z1189,(R Z2191 u59 59),Z3318⟩,⟨Z455,(R (R Z1389 u95 95) u123 123),Z2382,Z3697⟩,⟨(R u79 Z765 79),Z1535,Z2700,Z3912⟩,⟨Z1023,(R u98 Z1938 98),(R u57 Z2969 57),Z4140⟩⟩,⟨⟨Z275,(R Z1229 u96 96),Z2228,Z3489⟩,⟨(R u79 Z539 79),Z1418,Z2472,Z3774⟩,⟨(R u32 Z796 32),(R u32 (R Z1631 u31 31) 32),Z2753,Z3944⟩,⟨Z1063,(R u39 Z2016 39),(R Z3092 u59 59),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R u57 Z2067 57),(R Z3198 u61 61)⟩,⟨(R Z349 u103 103),(R u18 Z1297 18),Z2265,Z3579⟩,⟨Z611,Z1479,(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨Z950,(R u34 Z1811 34),(R Z2804 u114 114),Z4046⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u1 Z424 1),Z1341,Z2345,Z3620⟩,⟨(R Z669 u109 109),(R u32 Z1504 32),(R Z2673 u50 50),Z3883⟩,⟨(R u18 Z983 18),(R (R Z1877 u33 33) u45 45),(R (R Z2910 u119 119) u128 128),Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1196 32),Z2205,Z3331⟩,⟨Z501,Z1394,(R u127 Z2414 127),Z3721⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z1547 u96 96),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨Z1037,(R u98 Z1948 98),Z3003,Z4157⟩⟩,⟨⟨Z287,Z1236,Z2232,Z3496⟩,⟨(R u79 Z545 79),Z1429,(R (R Z2486 u80 80) u128 128),Z3799⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),Z2761,Z3952⟩,⟨(R Z1070 u81 81),(R u39 Z2021 39),Z3111,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),Z2094,Z3209⟩,⟨Z386,(R u18 Z1306 18),Z2269,Z3587⟩,⟨Z615,Z1490,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z961,(R u98 Z1827 98),Z2875,(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨Z172,(R Z1176 u95 95),(R u98 Z2160 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),Z2369,Z3639⟩,⟨Z704,(R u32 Z1513 32),Z2681,Z3895⟩,⟨(R u82 Z999 82),(R u34 Z1911 34),(R u57 Z2922 57),(R (R Z4128 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u32 Z1202 32),(R Z2219 u123 123),Z3339⟩,⟨Z512,(R u32 Z1401 32),Z2446,Z3758⟩,⟨Z788,(R Z1552 u96 96),Z2733,Z3929⟩,⟨(R Z1044 u17 17),(R u39 Z1971 39),(R (R Z3012 u114 114) u121 121),Z4163⟩⟩,⟨⟨(R Z298 u66 66),Z1247,Z2242,Z3517⟩,⟨(R u79 Z551 79),(R Z1441 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3810⟩,⟨Z917,Z1746,(R Z2778 u50 50),Z3959⟩,⟨Z1076,Z2031,(R (R Z3118 u123 123) u128 128),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1129,(R u34 Z2122 34),(R Z3224 u128 128)⟩,⟨(R Z403 u80 80),(R u82 Z1323 82),Z2273,Z3602⟩,⟨(R (R Z640 u15 15) u45 45),(R Z1495 u95 95),Z2653,Z3866⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),(R Z2883 u55 55),Z4061⟩⟩,⟨⟨Z185,(R (R Z1181 u95 95) u119 119),Z2172,(R u63 Z3272 63)⟩,⟨(R u65 Z447 65),Z1370,Z2375,Z3680⟩,⟨(R Z721 u80 80),Z1525,Z2693,Z3902⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4135⟩⟩,⟨⟨(R u65 Z233 65),Z1215,Z2223,Z3422⟩,⟨Z522,(R u32 Z1407 32),Z2456,Z3763⟩,⟨Z792,(R u32 Z1623 32),(R Z2748 u119 119),Z3935⟩,⟨Z1052,(R (R u39 Z1984 39) u55 55),Z3071,Z1052⟩⟩,⟨⟨(R u39 Z319 39),Z1262,Z2254,Z3539⟩,⟨(R u79 Z557 79),(R Z1446 u96 96),Z2598,Z3826⟩,⟨Z934,Z1780,Z2783,Z4030⟩,⟨(R u18 Z1083 18),Z2054,(R (R Z3122 u123 123) u128 128),(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1103 82),(R Z2059 u103 103),(R (R Z3175 u109 109) u121 121)⟩,⟨(R u79 Z334 79),(R (R Z1286 u81 81) u121 121),Z2259,Z3574⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R Z940 u17 17),(R u34 Z1800 34),Z2795,Z4041⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),(R u63 Z3235 63)⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),Z2342,Z3617⟩,⟨Z652,(R u32 Z1501 32),Z2665,Z3880⟩,⟨(R u18 Z972 18),Z1852,(R (R Z2906 u119 119) u128 128),Z4118⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1190 32),(R Z2193 u59 59),Z3325⟩,⟨Z486,(R (R Z1390 u95 95) u123 123),(R u63 Z2388 63),Z3703⟩,⟨(R u79 Z768 79),Z1536,Z2707,Z3913⟩,⟨Z1025,(R u98 Z1942 98),(R u57 Z2971 57),Z4153⟩⟩,⟨⟨Z276,(R Z1230 u96 96),Z2229,Z3491⟩,⟨Z541,Z1423,(R Z2482 u128 128),Z3787⟩,⟨(R u32 Z797 32),(R u32 Z1632 32),Z2755,Z3945⟩,⟨Z1064,(R u39 Z2017 39),(R Z3093 u59 59),Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),(R u57 Z2074 57),(R Z3199 u61 61)⟩,⟨Z353,(R u18 Z1299 18),Z2266,Z3582⟩,⟨(R Z612 u80 80),Z1480,(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z951,(R u34 Z1813 34),(R Z2805 u114 114),Z4048⟩⟩,⟨⟨(R u65 Z129 65),Z1156,(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨(R u1 Z426 1),Z1343,(R Z2354 u45 45),Z3632⟩,⟨Z671,Z1507,Z2678,Z3884⟩,⟨(R u18 Z985 18),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2911 u128 128),Z4123⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1197 32),Z2211,Z3333⟩,⟨(R Z509 u66 66),(R u32 Z1395 32),(R u127 (R u79 Z2418 79) 127),Z3722⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z1548 u96 96),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z1038,(R u98 Z1949 98),Z3004,Z4158⟩⟩,⟨⟨Z288,(R u57 Z1239 57),Z2233,Z3498⟩,⟨Z546,Z1430,(R (R Z2487 u80 80) u128 128),Z3800⟩,⟨(R u82 Z907 82),(R u98 Z1736 98),Z2767,Z3955⟩,⟨(R Z1072 u81 81),Z2025,Z3112,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3211⟩,⟨(R Z400 u80 80),(R u82 Z1316 82),Z2270,Z3589⟩,⟨(R Z616 u80 80),Z1491,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z962,(R u98 Z1828 98),Z2878,Z4056⟩⟩,⟨⟨Z173,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),Z2370,Z3641⟩,⟨(R Z718 u80 80),(R u32 Z1514 32),Z2682,Z3896⟩,⟨(R u82 Z1000 82),(R u34 Z1916 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1211,(R Z2220 u123 123),Z3341⟩,⟨Z515,Z1403,Z2448,Z3759⟩,⟨(R u32 Z789 32),(R u32 Z1617 32),Z2735,(R (R Z3930 u45 45) u109 109)⟩,⟨(R Z1046 u17 17),(R (R u39 Z1979 39) u55 55),(R (R Z3013 u114 114) u121 121),Z4164⟩⟩,⟨⟨Z300,(R u57 Z1248 57),Z2250,Z3521⟩,⟨Z554,(R Z1442 u96 96),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3813⟩,⟨Z922,(R u39 Z1751 39),(R Z2779 u50 50),Z3960⟩,⟨(R u18 Z1077 18),Z2051,(R (R Z3119 u123 123) u128 128),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1130,(R u34 Z2125 34),(R Z3225 u128 128)⟩,⟨(R Z404 u80 80),(R u82 Z1325 82),Z2274,Z3613⟩,⟨(R u79 Z645 79),(R Z1496 u95 95),Z2654,Z3868⟩,⟨(R Z967 u81 81),(R u98 Z1838 98),(R Z2884 u55 55),Z4063⟩⟩,⟨⟨Z187,Z1182,Z2174,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u65 Z449 65),Z1375,(R Z2376 u109 109),Z3684⟩,⟨Z722,Z1532,(R Z2696 u114 114),Z3907⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),Z2965,Z4136⟩⟩,⟨⟨(R u65 Z237 65),Z1218,Z2224,Z3441⟩,⟨Z528,(R u32 Z1411 32),Z2458,Z3764⟩,⟨(R u32 Z793 32),(R u32 (R Z1628 u31 31) 32),(R Z2749 u119 119),Z3936⟩,⟨Z1053,Z2011,Z3086,Z1053⟩⟩,⟨⟨(R u79 Z328 79),Z1264,Z2255,Z3540⟩,⟨Z558,Z1447,Z2604,Z3827⟩,⟨Z935,Z1792,Z2787,Z4032⟩,⟨(R u18 Z1087 18),Z2055,(R Z3123 u128 128),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1107 82),(R Z2060 u103 103),Z3177⟩,⟨(R u79 Z340 79),Z1288,Z2261,Z3575⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),Z2624,Z3837⟩,⟨(R Z941 u17 17),(R u34 Z1802 34),(R Z2801 u114 114),Z4044⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),Z2343,Z3618⟩,⟨(R u79 Z656 79),(R u32 Z1502 32),(R Z2670 u50 50),Z3881⟩,⟨(R u18 Z974 18),(R u39 Z1855 39),(R (R Z2907 u119 119) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1191 32),(R Z2195 u59 59),Z3327⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),(R u63 (R u39 Z2390 39) 63),Z3706⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1545,Z2710,Z3914⟩,⟨Z1027,(R u98 Z1943 98),Z2977,Z4154⟩⟩,⟨⟨Z277,(R Z1234 u96 96),Z2230,Z3493⟩,⟨(R u79 Z543 79),Z1424,(R (R Z2484 u80 80) u128 128),Z3789⟩,⟨(R u18 Z890 18),(R u34 Z1719 34),Z2756,Z3950⟩,⟨Z1065,(R u39 Z2019 39),(R Z3094 u59 59),Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),(R u57 Z2080 57),(R Z3200 u61 61)⟩,⟨Z377,(R u18 Z1302 18),Z2267,Z3585⟩,⟨(R Z613 u80 80),Z1481,(R Z2643 u119 119),Z3849⟩,⟨Z952,(R u34 Z1814 34),Z2859,Z4049⟩⟩,⟨⟨(R u65 Z130 65),Z1158,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨(R u65 Z434 65),Z1349,Z2367,Z3635⟩,⟨Z694,Z1510,Z2679,Z3885⟩,⟨(R u82 Z997 82),Z1905,(R u57 Z2920 57),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1199 32),(R Z2217 u123 123),Z3335⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),(R u127 (R u79 Z2427 79) 127),Z3745⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z1549 u96 96),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z1039,(R u98 Z1950 98),Z3007,Z4160⟩⟩,⟨⟨Z289,(R u57 Z1242 57),Z2235,Z3500⟩,⟨Z548,Z1436,Z2488,Z3803⟩,⟨(R u82 Z910 82),(R u98 Z1739 98),Z2768,Z3956⟩,⟨(R Z1074 u81 81),Z2028,Z3113,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1121 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3221⟩,⟨(R Z401 u80 80),(R u82 Z1319 82),Z2271,Z3591⟩,⟨(R Z617 u80 80),Z1493,Z2647,Z3861⟩,⟨Z963,(R u98 Z1829 98),(R Z2880 u55 55),Z4059⟩⟩,⟨⟨Z175,(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2371,Z3661⟩,⟨(R Z719 u80 80),(R u32 Z1515 32),Z2690,Z3900⟩,⟨(R u82 Z1007 82),(R u34 Z1917 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1212,(R Z2221 u123 123),Z3357⟩,⟨Z516,Z1404,Z2450,Z3760⟩,⟨Z790,(R u32 Z1618 32),Z2744,Z3931⟩,⟨(R Z1048 u17 17),(R (R u39 Z1982 39) u55 55),(R (R Z3015 u114 114) u121 121),Z4167⟩⟩,⟨⟨(R u39 Z310 39),(R u57 Z1251 57),Z2252,Z3524⟩,⟨(R u79 Z555 79),(R Z1443 u96 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3817⟩,⟨Z924,(R u39 Z1763 39),Z2781,(R (R Z4024 u45 45) u109 109)⟩,⟨(R u18 Z1081 18),Z2052,(R (R Z3120 u123 123) u128 128),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1132,(R u34 Z2128 34),(R Z3226 u128 128)⟩,⟨(R Z405 u80 80),(R u82 Z1328 82),Z2275,Z3614⟩,⟨(R u79 Z646 79),(R Z1497 u95 95),Z2655,Z3873⟩,⟨(R Z969 u81 81),(R u98 Z1839 98),Z2898,Z4064⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1184 32),Z2179,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z450 65),Z1381,(R Z2377 u109 109),Z3686⟩,⟨(R Z723 u80 80),Z1533,(R Z2697 u114 114),(R (R Z3908 u45 45) u109 109)⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R u57 Z2966 57),Z4137⟩⟩,⟨⟨(R u65 Z238 65),Z1224,Z2226,Z3456⟩,⟨Z532,(R u32 Z1412 32),Z2459,Z3765⟩,⟨(R u32 Z794 32),(R u32 (R Z1629 u31 31) 32),(R Z2750 u119 119),Z3938⟩,⟨Z1057,(R u39 Z2013 39),Z3087,Z1057⟩⟩,⟨⟨Z329,Z1267,Z2256,Z3543⟩,⟨Z562,Z1452,(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨Z936,(R (R Z1794 u97 97) u103 103),Z2788,Z4034⟩,⟨(R u18 Z1088 18),Z2056,(R u127 Z3152 127),(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1108 82),Z2064,Z3195⟩,⟨(R u79 Z343 79),(R u18 Z1290 18),Z2262,Z3578⟩,⟨Z607,Z1478,Z2636,Z3842⟩,⟨Z948,(R u34 Z1810 34),(R Z2802 u114 114),Z4045⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),(R u127 Z3255 127)⟩,⟨(R u1 Z423 1),Z1337,Z2344,Z3619⟩,⟨(R u79 Z658 79),(R u32 Z1503 32),(R Z2671 u50 50),Z3882⟩,⟨(R u18 Z981 18),(R u39 Z1868 39),(R (R Z2909 u119 119) u128 128),Z4120⟩⟩,⟨⟨(R u1 Z207 1),Z1192,(R Z2196 u59 59),Z3328⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R u63 (R u39 Z2399 39) 63),Z3719⟩,⟨(R (R u79 Z772 79) u80 80),Z1546,Z2719,Z3916⟩,⟨Z1032,(R u98 Z1944 98),(R Z2991 u50 50),Z4156⟩⟩,⟨⟨Z282,Z1235,Z2231,Z3495⟩,⟨(R u79 Z544 79),Z1428,(R (R Z2485 u80 80) u128 128),Z3794⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2757,(R (R Z3951 u45 45) u109 109)⟩,⟨Z1069,(R u39 Z2020 39),(R Z3096 u59 59),Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1115 82),(R (R Z2086 u33 33) u45 45),(R Z3201 u61 61)⟩,⟨Z378,(R u18 Z1303 18),Z2268,Z3586⟩,⟨(R Z614 u80 80),Z1482,(R Z2644 u123 123),Z3854⟩,⟨Z960,(R u98 Z1826 98),Z2872,Z4054⟩⟩,⟨⟨(R Z165 u2 2),Z1167,(R u98 Z2158 98),(R u63 Z3267 63)⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),Z2368,Z3637⟩,⟨Z695,(R u32 Z1512 32),Z2680,Z3886⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),(R u57 Z2921 57),(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1200 32),Z2218,Z3337⟩,⟨(R Z511 u66 66),(R u32 Z1400 32),Z2435,Z3756⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1550 u96 96),Z2731,Z3924⟩,⟨Z1043,(R u39 Z1965 39),Z3010,Z4161⟩⟩,⟨⟨Z293,(R u57 Z1245 57),Z2240,Z3505⟩,⟨(R u79 Z550 79),Z1440,(R u57 Z2499 57),Z3806⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),Z3957⟩,⟨(R Z1075 u81 81),Z2029,Z3117,(R Z1075 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1126,Z2117,Z3222⟩,⟨Z402,(R u82 Z1322 82),Z2272,Z3596⟩,⟨Z618,(R Z1494 u95 95),Z2652,Z3864⟩,⟨(R Z964 u81 81),(R u98 Z1836 98),(R Z2881 u55 55),Z4060⟩⟩,⟨⟨Z184,(R (R Z1180 u95 95) u119 119),Z2170,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u65 Z446 65),Z1369,Z2374,Z3670⟩,⟨(R Z720 u80 80),(R u32 Z1516 32),Z2691,Z3901⟩,⟨(R u82 Z1008 82),(R u34 Z1918 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4132 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1214,(R Z2222 u123 123),Z3397⟩,⟨Z521,(R u32 Z1406 32),Z2453,Z3762⟩,⟨(R u32 Z791 32),(R u32 Z1620 32),(R Z2747 u119 119),Z3934⟩,⟨Z1051,(R (R u39 Z1983 39) u55 55),(R (R Z3016 u114 114) u121 121),Z1051⟩⟩,⟨⟨(R u39 Z316 39),(R Z1256 u17 17),Z2253,Z3536⟩,⟨(R u79 Z556 79),(R Z1445 u96 96),Z2594,Z3823⟩,⟨Z926,Z1766,Z2782,Z4025⟩,⟨(R u18 Z1082 18),Z2053,(R Z3121 u123 123),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1135,(R u34 Z2132 34),(R Z3227 u128 128)⟩,⟨Z406,(R u82 Z1329 82),Z2329,Z3615⟩,⟨(R u79 Z647 79),(R Z1499 u95 95),Z2656,Z3874⟩,⟨Z970,(R u98 Z1840 98),Z2901,(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1187 32),Z2185,Z3317⟩,⟨(R u65 Z452 65),(R Z1388 u95 95),(R Z2380 u109 109),Z3688⟩,⟨(R u79 Z763 79),Z1534,(R Z2699 u114 114),Z3909⟩,⟨Z1021,(R u98 Z1937 98),(R u57 Z2968 57),Z4139⟩⟩,⟨⟨(R u65 Z239 65),Z1227,Z2227,Z3488⟩,⟨(R Z534 u15 15),(R u32 Z1413 32),Z2460,Z3773⟩,⟨Z795,(R u32 (R Z1630 u31 31) 32),(R Z2752 u119 119),Z3939⟩,⟨Z1058,(R u39 Z2014 39),Z3091,Z1058⟩⟩,⟨⟨(R u79 Z331 79),Z1273,Z2257,Z3561⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨Z937,(R (R Z1795 u97 97) u103 103),Z2793,Z4039⟩,⟨(R u18 Z1089 18),Z2057,(R u127 Z3154 127),(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
