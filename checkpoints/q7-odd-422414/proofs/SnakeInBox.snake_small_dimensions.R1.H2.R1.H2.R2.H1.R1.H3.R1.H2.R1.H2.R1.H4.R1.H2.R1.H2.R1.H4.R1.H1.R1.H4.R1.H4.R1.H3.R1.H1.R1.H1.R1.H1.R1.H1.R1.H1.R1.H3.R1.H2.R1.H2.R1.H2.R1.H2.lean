import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s1999266 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1053955576127045770) (lf 11677679662) (lf 1138823)) (node (lf 14161207443) (lf 122060287918230) (lf 15704490090) (lf 14161207443)) (node (lf 12550758539) (lf 1941613) (lf 12550758539) (lf 12550758539)) (node (lf 136352328261814) (lf 4722929499901061333084) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 7305658333200028598407) (lf 999913480378728646) (lf 133053121708086) (lf 7305658333200028598407)) (node (lf 819738705199775878) (lf 549489738181591066) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1941645) (lf 138005152948435) (lf 1941645) (lf 1941645)) (node (lf 12685107357) (lf 3350935) (lf 12685107357) (lf 12685107357))) (node (node (lf 10537246859) (lf 1080978823360118984) (lf 15436611686) (lf 10537246859)) (node (lf 6107389979) (lf 827491) (lf 6107389979) (lf 6107389979)) (node (lf 106114751783057) (lf 8121147507) (lf 106114751783057) (lf 106114751783057)) (node (lf 1745091) (lf 1179738) (lf 1745091) (lf 1745091))) (node (node (lf 927837190414786694) (lf 16443449557) (lf 136353267253326) (lf 927837190414786694)) (node (lf 1368103) (lf 136904835915977) (lf 1368103) (lf 1368103)) (node (lf 1499191) (lf 136904768684216) (lf 1499191) (lf 1499191)) (node (lf 13490512009) (lf 12483526714) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 1597579) (lf 14832771277) (lf 131953073193006) (lf 1597579)) (node (lf 7748434236364146507923) (lf 1777753) (lf 136355683172466) (lf 7748434236364146507923)) (node (lf 129205167055019) (lf 16175177963) (lf 129205167055019) (lf 129205167055019)) (node (lf 33539064422427) (lf 1056887) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 109961364447366) (lf 999912930287337614) (lf 13087752250) (lf 109961364447366)) (node (lf 101715094462601) (lf 14832795852) (lf 101715094462601) (lf 101715094462601)) (node (lf 26391433494542) (lf 138005018599635) (lf 26391433494542) (lf 26391433494542)) (node (lf 106115490054320) (lf 3277139) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 112710479126669) (lf 1080978823225868432) (lf 16644571256) (lf 112710479126669)) (node (lf 102265051635858) (lf 128108608643239) (lf 102265051635858) (lf 102265051635858)) (node (lf 16174817457) (lf 7986896951) (lf 16174817457) (lf 16174817457)) (node (lf 116561924391106) (lf 16644178040) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 114908697043081) (lf 9003002018649834406036) (lf 16107044954) (lf 114908697043081)) (node (lf 127005338427527) (lf 136355080093896) (lf 127005338427527) (lf 127005338427527)) (node (lf 101717107859607) (lf 8389615707) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638143177) (lf 1278042) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 11208302727) (lf 14832738445) (lf 102266795671606) (lf 11208302727)) (node (lf 116558702747794) (lf 14564368537) (lf 116558702747794) (lf 116558702747794)) (node (lf 1548459) (lf 576522881958805552) (lf 1548459) (lf 1548459)) (node (lf 846779546229620890) (lf 2048222) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403045515) (lf 7583965263) (lf 128655343566906) (lf 10403045515)) (node (lf 119307280490633) (lf 70374918914128) (lf 119307280490633) (lf 119307280490633)) (node (lf 96768768688294) (lf 1126034063570387122) (lf 96768768688294) (lf 96768768688294)) (node (lf 680003) (lf 1245328) (lf 680003) (lf 680003))) (node (node (lf 5301985295) (lf 14295916691) (lf 15705071722) (lf 5301985295)) (node (lf 990878240020267148) (lf 127558852821158) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 63225878470707) (lf 136905641238745) (lf 63225878470707) (lf 63225878470707)) (node (lf 13490512007) (lf 1573016) (lf 13490512007) (lf 13490512007))) (node (node (lf 936845489248256140) (lf 14967054487) (lf 128658296356966) (lf 936845489248256140)) (node (lf 126455515504774) (lf 549497984988561450) (lf 126455515504774) (lf 126455515504774)) (node (lf 101167352037526) (lf 8255332411) (lf 101167352037526) (lf 101167352037526)) (node (lf 1663051) (lf 16644276344) (lf 1663051) (lf 1663051)))) (node (node (node (lf 13355835527) (lf 43985767317518) (lf 12214550582) (lf 13355835527)) (node (lf 10268893319) (lf 136903762026649) (lf 10268893319) (lf 10268893319)) (node (lf 1450125) (lf 132506990543024) (lf 1450125) (lf 1450125)) (node (lf 1126002723126591642) (lf 8658034801) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 13624369291) (lf 114912858284177) (lf 12483264570) (lf 13624369291)) (node (lf 972878684850667668) (lf 133606435250403) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1450033) (lf 68727597867123) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 12483428410) (lf 1728707) (lf 1728707))) (node (node (lf 113809185431687) (lf 14564368595) (lf 13825163342) (lf 113809185431687)) (node (lf 990895282651824268) (lf 1908841) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 133603213598867) (lf 136905574121688) (lf 133603213598867) (lf 133603213598867)) (node (lf 8486430125394151096454) (lf 16107372656) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 10403094675) (lf 14161600663) (lf 15436054630) (lf 10403094675)) (node (lf 10994520702000933650442) (lf 1126029664987136170) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 136902151184567) (lf 16846315755) (lf 136902151184567) (lf 136902151184567)) (node (lf 129206375243915) (lf 12886327342) (lf 129206375243915) (lf 129206375243915))))) (node (node (node (node (lf 1204359) (lf 14027432139) (lf 11677769774) (lf 1204359)) (node (lf 12013756563) (lf 118761350283414) (lf 133057014022256) (lf 12013756563)) (node (lf 15772115115) (lf 68727060930667) (lf 15772115115) (lf 15772115115)) (node (lf 136351858475160) (lf 4722929499901061333052) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 84122371432583) (lf 936862535504150670) (lf 136351656640566) (lf 84122371432583)) (node (lf 84122774184073) (lf 549489187821797402) (lf 84122774184073) (lf 84122774184073)) (node (lf 1062952877965000844) (lf 134706483716307) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12953559197) (lf 3178821) (lf 12953559197) (lf 12953559197))) (node (node (lf 112710479093899) (lf 941365585509941392) (lf 15705047146) (lf 112710479093899)) (node (lf 102814874558611) (lf 1892455) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607919) (lf 8121147495) (lf 132504104607919) (lf 132504104607919)) (node (lf 1679561) (lf 15704653930) (lf 1679561) (lf 1679561))) (node (node (lf 927837190347636870) (lf 16443482325) (lf 13825441870) (lf 927837190347636870)) (node (lf 56628540203047) (lf 136905372803273) (lf 56628540203047) (lf 56628540203047)) (node (lf 531455546046693414) (lf 2056315) (lf 531455546046693414) (lf 531455546046693414)) (node (lf 14564335817) (lf 1573020) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1597587) (lf 15906513101) (lf 133052584837166) (lf 1597587)) (node (lf 86321931657363) (lf 8120901717) (lf 16241361010) (lf 86321931657363)) (node (lf 129204361715851) (lf 15906726093) (lf 129204361715851) (lf 129204361715851)) (node (lf 549472143847866394) (lf 1007735) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 1138699) (lf 1712209) (lf 113262180548666) (lf 1138699)) (node (lf 119307280507017) (lf 14832795804) (lf 119307280507017) (lf 119307280507017)) (node (lf 25841342136334) (lf 133605898215603) (lf 25841342136334) (lf 25841342136334)) (node (lf 12953551032) (lf 3342691) (lf 12953551032) (lf 12953551032))) (node (node (lf 13758505101) (lf 1728595) (lf 1572988) (lf 13758505101)) (node (lf 102265051635850) (lf 128108608413863) (lf 102265051635850) (lf 102265051635850)) (node (lf 16174686353) (lf 7986798647) (lf 16174686353) (lf 16174686353)) (node (lf 1630279) (lf 1179772) (lf 1630279) (lf 1630279))) (node (node (lf 114910844559497) (lf 14967054547) (lf 16241279066) (lf 114910844559497)) (node (lf 127005875298439) (lf 136355549880520) (lf 127005875298439) (lf 127005875298439)) (node (lf 100617327796375) (lf 8389615675) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270217) (lf 15704752234) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 13355786375) (lf 8707854109071898132620) (lf 12886392886) (lf 13355786375)) (node (lf 1237015) (lf 16711885001) (lf 1237015) (lf 1237015)) (node (lf 1400973) (lf 576522881690370096) (lf 1400973) (lf 1400973)) (node (lf 1126003273486450858) (lf 8658067577) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 11476787339) (lf 132505178595533) (lf 131953878499386) (lf 11476787339)) (node (lf 119309428007061) (lf 1859683) (lf 119309428007061) (lf 119309428007061)) (node (lf 96768768688270) (lf 1099011914909499570) (lf 96768768688270) (lf 96768768688270)) (node (lf 811075) (lf 1278096) (lf 811075) (lf 811075))) (node (node (lf 96216999387275) (lf 16309182611) (lf 16107724912) (lf 96216999387275)) (node (lf 990895282651873428) (lf 1044962122311188646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 102816619585683) (lf 136905641238713) (lf 102816619585683) (lf 102816619585683)) (node (lf 15503843527) (lf 13825671246) (lf 15503843527) (lf 15503843527))) (node (node (lf 936845489248256136) (lf 14564253847) (lf 131956831289446) (lf 936845489248256136)) (node (lf 126456052375686) (lf 130307900334283) (lf 126456052375686) (lf 126456052375686)) (node (lf 100617260679318) (lf 8255266907) (lf 100617260679318) (lf 100617260679318)) (node (lf 58829979639883) (lf 1278076) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11208417415) (lf 43985767284750) (lf 126456051843126) (lf 11208417415)) (node (lf 12282175639) (lf 1117012018828214424) (lf 12282175639) (lf 12282175639)) (node (lf 1941681) (lf 132506722107568) (lf 1941681) (lf 1941681)) (node (lf 1548349) (lf 1056889) (lf 1548349) (lf 1548349))) (node (node (lf 13624500363) (lf 132505178595473) (lf 1597632) (lf 13624500363)) (node (lf 972878684850667656) (lf 128658297348290) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953460911) (lf 136905641320661) (lf 12953460911) (lf 12953460911)) (node (lf 1859779) (lf 1573008) (lf 1859779) (lf 1859779))) (node (node (lf 783705509597364358) (lf 14832804051) (lf 126457662455886) (lf 783705509597364358)) (node (lf 1745010702) (lf 66528037642343) (lf 1745010702) (lf 1745010702)) (node (lf 102266796662930) (lf 136905574121656) (lf 102266796662930) (lf 102266796662930)) (node (lf 14027399367) (lf 16241590386) (lf 14027399367) (lf 14027399367))) (node (node (lf 12013707411) (lf 14966907031) (lf 131957099724906) (lf 12013707411)) (node (lf 12550791339) (lf 1062978719843958954) (lf 12550791339) (lf 12550791339)) (node (lf 136901614297241) (lf 16846315707) (lf 136901614297241) (lf 136901614297241)) (node (lf 129206509461643) (lf 11677491246) (lf 129206509461643) (lf 129206509461643))))) (node (node (node (node (lf 1597575) (lf 14832738507) (lf 126455514972206) (lf 1597575)) (node (lf 14161240211) (lf 122060287819926) (lf 136355548954736) (lf 14161240211)) (node (lf 15771984011) (lf 68726792478797) (lf 15771984011) (lf 15771984011)) (node (lf 136352328261784) (lf 4722929499901061201980) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 110511187435657) (lf 999913480378728590) (lf 12214829110) (lf 110511187435657)) (node (lf 101715094462613) (lf 1810525) (lf 101715094462613) (lf 101715094462613)) (node (lf 1433647) (lf 134706483716275) (lf 1433647) (lf 1433647)) (node (lf 105565801365660) (lf 3260741) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 13758472331) (lf 1080978823360118928) (lf 16107700336) (lf 13758472331)) (node (lf 102814874558603) (lf 531481937547378726) (lf 102814874558603) (lf 102814874558603)) (node (lf 132503030849681) (lf 8121147447) (lf 132503030849681) (lf 132503030849681)) (node (lf 1745097) (lf 16107307120) (lf 1745097) (lf 1745097))) (node (node (lf 114908697059465) (lf 14832803989) (lf 15435874394) (lf 114908697059465)) (node (lf 100617059360903) (lf 136355549880550) (lf 100617059360903) (lf 100617059360903)) (node (lf 101717107957927) (lf 8389615731) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638077641) (lf 1597596) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 106662426919046) (lf 14027432077) (lf 136351119769646) (lf 106662426919046)) (node (lf 117108525703317) (lf 8120901705) (lf 16644014200) (lf 117108525703317)) (node (lf 129205167022219) (lf 16175177933) (lf 129205167022219) (lf 129205167022219)) (node (lf 549472143847800858) (lf 8590934134) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 10403029131) (lf 5436465229) (lf 12482986042) (lf 10403029131)) (node (lf 119309428007063) (lf 14832730268) (lf 119309428007063) (lf 119309428007063)) (node (lf 97318524477583) (lf 1126034063570518226) (lf 97318524477583) (lf 97318524477583)) (node (lf 12953551024) (lf 3285391) (lf 12953551024) (lf 12953551024))) (node (node (lf 13758603405) (lf 12470512450370236071954) (lf 13826023502) (lf 13758603405)) (node (lf 102264984453258) (lf 127008828350631) (lf 102264984453258) (lf 102264984453258)) (node (lf 132504104607889) (lf 66528440393817) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893181639) (lf 1278104) (lf 13893181639) (lf 13893181639))) (node (node (lf 792713258540826760) (lf 14564352151) (lf 16643981402) (lf 792713258540826760)) (node (lf 100067236438150) (lf 549498535348551754) (lf 100067236438150) (lf 100067236438150)) (node (lf 101167352135846) (lf 8255332459) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638012041) (lf 16107405424) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 10134610055) (lf 1695823) (lf 13087719478) (lf 10134610055)) (node (lf 100615582834835) (lf 14564270233) (lf 100615582834835) (lf 100615582834835)) (node (lf 1941675) (lf 132506990739664) (lf 1941675) (lf 1941675)) (node (lf 1126003273486450842) (lf 8658067569) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 13624270987) (lf 114912858316945) (lf 133053390143546) (lf 13624270987)) (node (lf 828746454143238280) (lf 63229100089443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96768768655502) (lf 1126033512673722546) (lf 96768768655502) (lf 96768768655502)) (node (lf 1630403) (lf 11678122030) (lf 1630403) (lf 1630403))) (node (node (lf 113809185431691) (lf 1089987672217763986) (lf 16241942642) (lf 113809185431691)) (node (lf 990895282651873420) (lf 127558852591782) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 133603213631667) (lf 136905641107641) (lf 133603213631667) (lf 133603213631667)) (node (lf 13893165191) (lf 1245274) (lf 13893165191) (lf 13893165191))) (node (node (lf 936845489248239752) (lf 14967005383) (lf 133056342933606) (lf 936845489248239752)) (node (lf 1400875) (lf 138004481728715) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 8255266875) (lf 1515577) (lf 1515577)) (node (lf 129206509478091) (lf 100067235512366) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 13355901063) (lf 43435675926542) (lf 128655075131446) (lf 13355901063)) (node (lf 12282159251) (lf 549489738181656650) (lf 12282159251) (lf 12282159251)) (node (lf 1548429) (lf 1085497268139327664) (lf 1548429) (lf 1548429)) (node (lf 12953559227) (lf 1056881) (lf 12953559227) (lf 12953559227))) (node (node (lf 7453250302387237781643) (lf 132505178579089) (lf 13825998926) (lf 7453250302387237781643)) (node (lf 972878684850651272) (lf 133056343859394) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11879702673) (lf 16443654356) (lf 11879702673) (lf 11879702673)) (node (lf 11953940565911115726914) (lf 1597584) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 927820697673220230) (lf 16443416787) (lf 131955220676686) (lf 927820697673220230)) (node (lf 352291) (lf 136905372803303) (lf 352291) (lf 352291)) (node (lf 133053122240658) (lf 136905573990584) (lf 133053122240658) (lf 133053122240658)) (node (lf 14564270279) (lf 1245308) (lf 14564270279) (lf 14564270279))) (node (node (lf 10403111059) (lf 122060287918278) (lf 133056611369066) (lf 10403111059)) (node (lf 11745452171) (lf 1126029664986939562) (lf 11745452171) (lf 11745452171)) (node (lf 136902151184537) (lf 16846250171) (lf 136902151184537) (lf 136902151184537)) (node (lf 927853687049044106) (lf 13087653934) (lf 927853687049044106) (lf 927853687049044106))))) (node (node (node (node (lf 1204363) (lf 15906480331) (lf 128654538260526) (lf 1204363)) (node (lf 14161436819) (lf 122059885166742) (lf 16107143280) (lf 14161436819)) (node (lf 102816082649227) (lf 132507057873101) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531963) (lf 4722929499900524331068) (lf 1531963) (lf 1531963))) (node (node (lf 109960827576454) (lf 999913480378695822) (lf 12886425658) (lf 109960827576454)) (node (lf 119307280507029) (lf 8389369947) (lf 119307280507029) (lf 119307280507029)) (node (lf 26391433527310) (lf 134706483585203) (lf 26391433527310) (lf 26391433527310)) (node (lf 106115490054320) (lf 3162451) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 10537279629) (lf 1080978823360086160) (lf 16241918066) (lf 10537279629)) (node (lf 85772310036618) (lf 128108608643271) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953460881) (lf 7986896999) (lf 12953460881) (lf 12953460881)) (node (lf 1745101) (lf 16241524850) (lf 1745101) (lf 1745101))) (node (node (lf 97316510998665) (lf 16443416725) (lf 15704342618) (lf 97316510998665)) (node (lf 127005875364007) (lf 131957033582792) (lf 127005875364007) (lf 127005875364007)) (node (lf 101717107957911) (lf 8389615723) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399305) (lf 13825704014) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 9597689991) (lf 15906611405) (lf 11677958190) (lf 9597689991)) (node (lf 116558434312338) (lf 16711885013) (lf 116558434312338) (lf 116558434312338)) (node (lf 1450155) (lf 576522881959002192) (lf 1450155) (lf 1450155)) (node (lf 549471593488007194) (lf 2056415) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 13624254603) (lf 5436465225) (lf 126456320278586) (lf 13624254603)) (node (lf 101715094446217) (lf 1827023) (lf 101715094446217) (lf 101715094446217)) (node (lf 96218744414351) (lf 1126034063570518194) (lf 96218744414351) (lf 96218744414351)) (node (lf 12953518256) (lf 3187075) (lf 12953518256) (lf 12953518256))) (node (node (lf 1171471) (lf 16309199059) (lf 15436636262) (lf 1171471)) (node (lf 846763051944411276) (lf 127558852821190) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466419) (lf 66528440295513) (lf 1466419) (lf 1466419)) (node (lf 15503794375) (lf 11678187566) (lf 15503794375) (lf 15503794375))) (node (node (lf 936828446616682632) (lf 14967054535) (lf 1015898) (lf 936828446616682632)) (node (lf 126456052433063) (lf 549498535348355114) (lf 126456052433063) (lf 126456052433063)) (node (lf 101167352135830) (lf 8255332443) (lf 101167352135830) (lf 101167352135830)) (node (lf 8560262142083443769480) (lf 16241623154) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208351879) (lf 43985767317574) (lf 113261912113206) (lf 11208351879)) (node (lf 10268893331) (lf 16711884953) (lf 10268893331) (lf 10268893331)) (node (lf 1548465) (lf 132506990739632) (lf 1548465) (lf 1548465)) (node (lf 1126003273486385306) (lf 1056893) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 11476885643) (lf 132505178595529) (lf 136351925076026) (lf 11476885643)) (node (lf 972861642219094152) (lf 106994141352965631956762658) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96218677297294) (lf 2007157) (lf 96218677297294) (lf 96218677297294)) (node (lf 1663171) (lf 12214992950) (lf 1663171) (lf 1663171))) (node (node (lf 96216999387271) (lf 7852433491) (lf 1597564) (lf 96216999387271)) (node (lf 8117414155484147122316) (lf 127008761233574) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133602945163411) (lf 136904835801273) (lf 133602945163411) (lf 133602945163411)) (node (lf 15503777927) (lf 15704719466) (lf 15503777927) (lf 15503777927))) (node (node (lf 5570256915) (lf 14967005335) (lf 136354877866086) (lf 5570256915)) (node (lf 58827831894059) (lf 1126029664987136202) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115288719513) (lf 8255135803) (lf 106115288719513) (lf 106115288719513)) (node (lf 113813212455051) (lf 102266258800686) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 13356032135) (lf 114912858300615) (lf 131953610063926) (lf 13356032135)) (node (lf 12282159239) (lf 549489738181656602) (lf 12282159239) (lf 12282159239)) (node (lf 1941693) (lf 1990771) (lf 1941693) (lf 1941693)) (node (lf 106115557187741) (lf 3326251) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 86321394720907) (lf 132505178546321) (lf 1572954) (lf 86321394720907)) (node (lf 1269787) (lf 133056612294850) (lf 1269787) (lf 1269787)) (node (lf 16174686383) (lf 16645005524) (lf 16174686383) (lf 16174686383)) (node (lf 1679555) (lf 13825605710) (lf 1679555) (lf 1679555))) (node (node (lf 927837190414786698) (lf 14832836821) (lf 133054732320846) (lf 927837190414786698)) (node (lf 811043) (lf 132506789404873) (lf 811043) (lf 811043)) (node (lf 133053390676114) (lf 1121530463204868280) (lf 133053390676114) (lf 133053390676114)) (node (lf 15638012103) (lf 12215091254) (lf 15638012103) (lf 15638012103))) (node (node (lf 12013723795) (lf 999917878626533526) (lf 136355146301546) (lf 12013723795)) (node (lf 15772016811) (lf 1126029114627145898) (lf 15772016811) (lf 15772016811)) (node (lf 105565532897432) (lf 138004951548090) (lf 105565532897432) (lf 105565532897432)) (node (lf 1053954476615417994) (lf 113261375242286) (lf 1053954476615417994) (lf 1053954476615417994))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x892247c1e30391 0x722248c22903b6 0x541134493852a 0x125e101848e892b) (w 0x8e40e44499844e 0x84c0e4449b846a 0x127e04c8284893b 0x12861b983750859)) (q (w 0x106a24cc4990451 0x11da251c343068a 0x128e25184230696 0x32252c0f7024d) (w 0x7dc11044a782b2 0xa5c1b044a9871e 0x30c062800c8957 0x10b41b48438895b))) (q (q (w 0x12c622b800c895f 0x32259c43b0019 0x45c0d744298852 0x88225bc1ab096b) (w 0xa4424944b983a6 0x32c00380c88927 0x11841a284168193 0x105620a800c8197)) (q (w 0x6b2230c0fd0265 0x39c0b944bb8276 0x12fe14b835c897b 0x4da260c3650709) (w 0x42417e44c38062 0xd0422344c586fa 0xd1422444c78892 0xae417c44c98826)))) (q (q (q (w 0x13361cd84488997 0x119a267c1490359 0x1286250843106ee 0xe32268c0e7026d) (w 0x130c0cb44d386ca 0x32261c38f020e 0x113400644d587fa 0xa441288280889b)) (q (w 0xc5c0f282e889af 0xe6c24244d98632 0x54c0b744db873a 0x7a418d4095812a) (w 0x47c17e415383c6 0x71c12444dd8222 0x5440c544df838a 0x138e16d830e89c3))) (q (q (w 0x49a272c3030701 0x3dc09544e78272 0xe1e181838689d3 0x4aa11bc2370391) (w 0xe417f44eb81c6 0xd417f44ed806e 0x5440b144ef8066 0x13c6071812882c7)) (q (w 0x2c249809704fd 0x44408b813284ff 0xe8c1d783a689e7 0xc4618183108747) (w 0x7221d3c1d30451 0xba418a43af84be 0x13d60ea828685d3 0x9f227bc33d06b1))))) (q (q (q (q (w 0xb9c1ac421f843e 0x13ee181830e89f3 0x10602081a3019d 0x5ca0c1c1830355) (w 0x5540cc44fd82aa 0x140608b81aa89ff 0xab2281c3970895 0x127a155c2ab038e)) (q (w 0x98c19642ad8926 0x27404f800c893f 0xdec0aa83348a0b 0x14261a0838c8a0f) (w 0xb52285c3970719 0x862286c1e503b6 0xc0c176450f8462 0x304150451186ce))) (q (q (w 0xc6c08d83148a27 0x145e07e800c8a2b 0x3c014451981d2 0xa1a28dc07500e2) (w 0xa8228ec2af03a6 0x89228fc369054e 0xe32290c0390062 0x149620285238686)) (q (w 0x1002293c155065d 0xc24175452986d2 0x14aa296c33b0a57 0xcbc12c816506ba) (w 0xde40e4852d065a 0x14be118830e8a57 0x14ba298c33f0659 0xb84204840d0732)))) (q (q (q (w 0xb64076852b05be 0xae41fe82cf05ae 0xda41c0452b8602 0x1034207839b054e) (w 0xcb40e483370676 0x10042958275039e 0x7ec0fc830107fe 0xde41fe82ff05f2)) (q (w 0x4340ad452b8572 0xde415c852b066a 0xa3c1414533800e 0x14de18484f88a6b) (w 0x103a29cc33b051e 0xa9c207453b8726 0x14fe1cb840e8a7b 0xe342a0c369081d))) (q (q (w 0xfd41a584010a87 0x10322a2c533080a 0x14cc2a2853b0a72 0xde408684fe8a67) (w 0x26c148828289ff 0x14cc1fe81d9079e 0x4142954533855e 0xda41c6452b8a66)) (q (w 0xa4404b82828a67 0x3415781d9079e 0xe0229cc3fd0a56 0x45417f4545854e) (w 0xa0a2a4c3790a8f 0x152e157850503b2 0x14e62a482b90a71 0x14ec1b585450801)))))) (q (q (q (q (q (w 0x129c206840f07ee 0xcb419a83370676 0xff4295853905e6 0xf3a179c30106f2) (w 0xa6619d85370532 0x150a295c19f0355 0xe3229bc4010686 0x14dc206453986d6)) (q (w 0xb4214cc4050532 0xcb429682cf003e 0xa62296c3790572 0xa66179852d0a7e) (w 0xa64179c3790721 0x14b608684a68533 0x7613e801d0501 0x14de00e81d904f9))) (q (q (w 0x10322a2c3370701 0x6c07844e389c6 0x7222a4c16d02de 0xa661fe82990616) (w 0xa722a6c0c1053d 0x13e4271454f83e2 0xa9c2948381066e 0xffc2008231081e)) (q (w 0xa6418082af04d6 0x10241ce82f3080a 0x15460d683f889c7 0x7222a9c395081d) (w 0x138c2aac307049e 0xac2271c29907fa 0xb6429745578462 0x9d415782cf07fe)))) (q (q (q (w 0x102427182b90602 0xc3a271c29905e6 0xbac167434f869e 0x156616e83588a5f) (w 0xa641fe855509c5 0x2fc14f42998a7e 0x3404b83ce89c7 0xd540b7455587fa)) (q (w 0x3040c7455b8662 0x53c29683f70abb 0xff40ec82830ab6 0xe2c20082af06f2) (w 0x3d4202834b07ea 0x156c00f82828a5b 0xfe22afc15509fa 0x53c0b7856182f2))) (q (q (w 0x157c1fb80c1031e 0xe2c20083790a5a 0x3d4202834b07ea 0x14b408285048a5b) (w 0xa641bc83fd05fa 0x158e202834b07ea 0x152c00681570ab5 0x144c1fb454b8a0a)) (q (w 0x7e4282854b0abe 0xff4153856303e2 0xfd41c5840106f2 0x150c20784050696) (w 0xff40e482f30802 0xa6a282c4090aa6 0x150e13e82870136 0x14ca2a5c2a70801))))) (q (q (q (q (w 0xcc22a9c3430732 0x154c202455b867e 0x1414204840f081a 0x8f418c45058802) (w 0xc640a583b48aa7 0x157c11e83b48abf 0xa641fe81c90a0a 0xe8e1d181bc876b)) (q (w 0x76417e800103f9 0xfd40b385350a5a 0xa641fe85330696 0xcc4147835d038e) (w 0xabc1bc83b50676 0x144a1dac40505e6 0xe5c1da450586ee 0x14921dac401081e))) (q (q (w 0x234134451386d2 0xbdc01d81fc84d3 0x144c207452585f2 0xed4200840d0a76) (w 0xec1fe81fc876b 0x74c13e452d838e 0x14b429dc2af0a6b 0xbdc19684cb04c2)) (q (w 0xed41bc82990572 0x43c0d483f88a5b 0x55c076456386a6 0xb3c168801f001a) (w 0x44419685310ac6 0x14b426583350076 0xa6415c82f707fa 0xaf21dac3b506f2)))) (q (q (q (w 0x1ec04842bd8376 0x9560dc82548123 0x7620fec1b703f9 0x6dc0ff41d9836a) (w 0x8060db820083ff 0x12e224bc1b7092d 0xde426544b9855e 0x14b6131833e8997)) (q (w 0x3e20d8c1b10499 0x37c15b40dd81ba 0x3e604b84d681bf 0x142a126c2af09e9) (w 0xda414e42b786d2 0x13d61ce830e89af 0x6f61d683a50379 0x37a1cfc3a1073d))) (q (q (w 0xaea06fc2c10366 0x6ec00641b38376 0xe86227800c8583 0x321d2c4550019) (w 0xf9400643ad88a6 0x113e228800c87cb 0xd3a1dec3bd0019 0x59c0ad434f8732)) (q (w 0x11461b9838c82cf 0xc62229c1f30539 0x4440ca4563841e 0x62417741998332) (w 0xa8e0f982a28313 0xcd224fc25b093d 0x14422b2c32f04ba 0xcec2ac456783e6))))))) (q (q (q (q (q (q (w 0x15ae0d181ac8ad3 0xe322b6c2dd0a29 0x27c26a456f86ce 0x75c1434571813a) (w 0x135e0f984d68ae7 0xe322bac3490719 0x5c006457786de 0x15ee1b785088af3)) (q (w 0x85a2bec36d0719 0x1424206457f83e6 0x160e0ce81ac8b03 0xc2418b45858292) (w 0x162600c82868b0f 0xbda1d1c3a30361 0x92c229454f8a9e 0x16061b785808b17))) (q (q (w 0x157e158822b0abd 0xed415c824b0a9d 0x163613583908a9f 0xe442c7c2750a5d) (w 0x14cc1a184050572 0x101c284840b076a 0x9522c8c369081a 0x164e142827d0102)) (q (w 0xb7e0e782df059d 0x165600d809b01d9 0x14922cbc1cf059d 0xde415c85910386) (w 0x10141808303080e 0x103c1c68343069e 0x102c206821507fa 0xd3e20482310b02)))) (q (q (q (w 0x6c216fc2b905bd 0x79418b41b180ee 0xb7c14c45918632 0x166e1c0840e8b33) (w 0x3ac16b459d8602 0x7e412984d503ae 0xb7c17b8525076a 0x7e61fe83790572)) (q (w 0xea428f81b10539 0x100c1c08305037a 0x101c20781f307f6 0x10141fa859d03f2) (w 0xe341a18345069a 0x102c145828d042a 0x6c61a7840d0b02 0x95c2cd41bd8aae))) (q (q (w 0x16640fc42578602 0x1dc12b83a283f3 0xfec20182a1053a 0x6c4158822f045a) (w 0xfd40fc840703e6 0x10341a18405068a 0x102c0de8409071a 0x10242af82150b02)) (q (w 0xbda03bc1b1037a 0x26c14241b18572 0x1de29e8076837b 0x7e62aa8099079d) (w 0xe4203bc0770801 0x77c168421586c6 0x814292422d85ae 0x65a117c2b90362))))) (q (q (q (q (w 0xa2e0868257818a 0x1de03b85410801 0x65a146c10305fd 0x164a16fc19d0206) (w 0x5b2182c1c5039e 0x5340d7434d82aa 0xb3c00f80ec869f 0xb8c0e443a385a2)) (q (w 0xa4c14781c885c7 0xfee17085968753 0x13da0d7c17d035d 0xb742ac840384c6) (w 0x97c104848e89ab 0x149619e835c891f 0x5c229ec17d06c1 0xd842a0c2850596))) (q (q (w 0x5722aac17b0136 0x157e0c981970106 0xa0a2cbc5770815 0xd740b8825d0596) (w 0x14940bd809b06c2 0xd241fa83cf02f6 0x102c200840f0a66 0xd1c299452580ee)) (q (w 0x103c2058525080a 0x8c427d45258802 0x166614b83ce89f7 0x1632292c0770a4a) (w 0x1dc14983b506f2 0xa642a7458d8a4a 0xa9c1bc838b05c2 0x4142b84299881e)))) (q (q (q (w 0xed40ef8282820b 0x30408183f685c3 0x414170824b053e 0xfdc27f8570820b) (w 0x92c05f80c105c2 0xb861c5829d0542 0xb840f8810505f9 0xa72082c3790716)) (q (w 0x47c2a842e18716 0x103c15381050236 0xa64202834b07ea 0x41603b85250b1a) (w 0xd2c20282b90745 0x4141b0856107ea 0x10042c6852500ee 0x8c418184f4820b))) (q (q (w 0xe2e2cc80768533 0x147a170c24b05c1 0xb8428383f70182 0x10141a583f5054e) (w 0x13ec20482dd0576 0x7cc03b852507fa 0xfe215dc2d9080e 0xaec1b083cf02fa)) (q (w 0x4141c58077081e 0x4160aa819480ef 0x100429980770801 0x11c0364077881e) (w 0xb860ce81a88577 0xe321c5c1550a91 0x74c16743b58696 0x8a402a84de87ef)))))) (q (q (q (q (q (w 0xb5c15f81fb0442 0x15c41ae855902d2 0x74c2c9828504ba 0xd2420283f50a6a) (w 0xff620583fd068e 0x101e0ea84950509 0x74c142859505ad 0xffc1fe85968813)) (q (w 0xc621fec59900ee 0xe8a24ac3090296 0x10021d1c36102f6 0x1fc0ca43fd87fa) (w 0x102c1fe858089bf 0x7342c943fd8802 0xce4260440b838a 0x7e412582868673))) (q (q (w 0x89c0f88035053a 0x5f425b41f98442 0x10341e783f9053b 0x13d610283ae8983) (w 0x74c158822b03f1 0x103c1b4807707fe 0x144c20041f98802 0x7e6260840f03f2)) (q (w 0x14d41948409079d 0xe4403b83ff0512 0x5ec28081ae8653 0xd2c1fa83cf07f2) (w 0x10142068363071a 0x7ec11243298652 0x93c19d832c8803 0x7e419483908813)))) (q (q (q (w 0x74c0de432987fa 0xd0c1a2840507ea 0x6f4294838c837b 0xf3c144807707fe) (w 0x6f60fc8329081e 0x8820fcc3630719 0x8cc11b432983ea 0x8de16e83a28467)) (q (w 0x1dc1ff82af0379 0x1dc2a5840e80ef 0x6f612c825480ef 0xabc14280810a69) (w 0x1f428e436383a6 0x5a41ae43cf810a 0xb3c0f4852e87eb 0xffe253819487fb))) (q (q (w 0xcf203bc53f00ed 0xb12202c35b04c2 0xae4297440d8566 0x6c040800c881f) (w 0x13ee0ea82848983 0xe1a27fc2b905fd 0x144093438786ce 0x98412c832c8a03)) (q (w 0x144e02b813484c3 0xe42292c13f0265 0x43c09b4529855e 0x81c0fe4535826a) (w 0x15aa29fc2ff05f2 0x1e406c4549828e 0x7b428d407981aa 0x20c0c9451b80ea))))) (q (q (q (q (w 0x45c18c454b832e 0xba610782e88a9f 0x1546068811d01a5 0x89a150c1f30541) (w 0xd622b0c1d500b2 0xb9c27b44038806 0x9f426082848ae3 0x90e10182428b03)) (q (w 0xcd22c6c1bd0509 0x7740ec459582b6 0xd720eec2870502 0x45418b45978752) (w 0x166e07682d68b33 0x75412682590509 0x167e0e982d68b3b 0xb5a124c2090491))) (q (q (w 0x7fa2d0c0170032 0xb2c07841ff85ea 0xbe410382fe85eb 0x14e61ca8538840f) (w 0xbe22d1c051077d 0xe40fe45a58612 0x47c1c88197055e 0x40c10382ff05f2)) (q (w 0xcbc196808702b6 0xc3e1ca830e85ff 0x169e17c811f032d 0x15e22d4c0510879) (w 0x15e609981310062 0x65c0c8837b02b9 0x65c2a5857882bb 0x15e22d5c0fb0323)))) (q (q (q (w 0x159419f45ad827e 0x7cc21f45af865e 0x16ce0b281808b63 0xfca2dac1f30a3d) (w 0x94c0ee45b7854e 0x16ee07281728b73 0xfda2dec2a7053d 0xfa21abc36306ae)) (q (w 0x3a409a43f78b6e 0xde415e45a18b42 0x16922dbc2fd05f6 0x7a417345bf81fe) (w 0x91a0f4c35b06ba 0xaf2122c2450386 0x9405b4247864a 0x170616e831686b7))) (q (q (w 0x722093c5a3024d 0xc0ec423f847e 0x6c22c9c2550b26 0x151e15c83790a8e) (w 0x12322d1c0390199 0x57a2e1c3970736 0x4c22e2c327010e 0x1fc0af45c78066)) (q (w 0x4d20b6c17102da 0xde417f45c78b8e 0x17260be852a85ff 0xc4a2e5c1e1004d) (w 0x82c17e45cd873a 0xafe0dd82be8b9f 0x6c2260c1b90981 0xdf416f41b186f2)))))))) (q (q (q (q (q (q (q (w 0xe9e15783a685bf 0xa2a27ac1b709e9 0xe54188428b86fa 0x158615785608623) (w 0xce22cec2af0b39 0xe541c343398726 0x174607f8524870f 0x101a2ddc09f0b75)) (q (w 0xabc2054407855e 0xab600282ac8817 0x1422146c37d0519 0xe741c645098726) (w 0x8be1bc822e8ba7 0x17e02f800100c1 0xbdc17c803b03f9 0xa4e149840a80c3))) (q (q (w 0x1622205c3650a11 0x4540984509802a 0x2400584b28b13 0x175e10181fc8bab) (w 0xa12162c2d90589 0x21419a45d983b2 0x17540ab85168bb7 0x177601b85788a2f)) (q (w 0x8b6168822d05d5 0x152a2efc0e50019 0x3fc09845e181f6 0xa60f680288bc7) (w 0x64a2f2c09b02dd 0x5542d745e786f6 0x17ae073822c8bd3 0x152c0cb8039018d)))) (q (q (q (w 0x152e1318570818f 0xa322b8c13b0321 0xe1a146c1bb036e 0x6740d545ed854e) (w 0x17c60d081968bdf 0x6b22f3c1550bcd 0x6c0b745f3821e 0xbe21a6c155069a)) (q (w 0x66c0c945f586fa 0x6cc0eb82d48bef 0x17ee08b85c68bf3 0xd722fec11b05f1) (w 0xabc22c45ff82fe 0xdd407b82ee8c03 0x13861b884e08c07 0x1412302c0c107d1))) (q (q (w 0xdb4218460783e6 0xd2c23a460986e2 0xe6e1cd838c8c17 0x9a0b1c34902c5) (w 0x56a032c1e700ca 0x5040d641e7800e 0x6e40e085308283 0x554198460d8376)) (q (w 0x18460a381ac8c1f 0x143a309c10b0265 0x5c079461583e2 0x124412482248c2f) (w 0x54c10781c8844b 0xde427f41538632 0x1246043815a8493 0xbf20a9c25f02a5))))) (q (q (q (q (w 0xb8a27fc10f0236 0xb8e18c831b061a 0xb8c11ec23d047d 0xc360238070847f) (w 0xc6e1b3836908cd 0x95a30cc36508d5 0x95e1c78107820e 0xe1230dc38f0331)) (q (w 0x81a30ec2a706d2 0xc2c17e42078572 0x18661b486188617 0x187e08f81170b81) (w 0x11ba11fc14b047d 0xc2a310c48b06de 0xda421f430b8206 0x106c16e841e8c47))) (q (q (w 0x7b60f680268c4b 0x189e1df82310789 0x4ca30cc6190c41 0xd82310c0fb027a) (w 0x15dc21f462985ba 0x116c1a582b68aef 0x18063008463082e 0xa0a315c2670121)) (q (w 0x132415b462d83b2 0x10fc26485328c5f 0x95414145338896 0xae42d746318596) (w 0x32319c38f02aa 0x15ec22346358186 0x18e61b5846e8c6f 0xfc231dc4a10719)))) (q (q (q (w 0xf2a31ec3df068a 0xe3231fc3c106d2 0x6d416746418c32 0x52c18646438376) (w 0x6fe0df82a88297 0xc361c781010be1 0x6840cb8113019d 0x90c18c45f1871e)) (q (w 0xc06642438b22 0x8ec0a546458002 0x191e02480d08297 0x192610980790b45) (w 0xc3231cc3770c71 0x18c4078430d818a 0x2e4008815504ce 0x254255835d0176))) (q (q (w 0x2560bd817102de 0x171400882f50505 0x17941ae81710176 0x26c14b817b0956) (w 0xbd631c84ae81e3 0x352257c03f00dd 0xe3c29f45c58c92 0x18c61c7855e8a7f)) (q (w 0x25604d82970129 0x1202183c3070aa5 0xc6e18d846f06e6 0xc5a0f4c24703d1) (w 0xa9c2334247823e 0x44417c45538902 0x124419742f9871e 0x112a248c38f065a)))))) (q (q (q (q (q (w 0xed4220463986d2 0x188c22546498826 0x1112311c5030c92 0xa6422246498a1e) (w 0xa5c1d1823705b2 0xe32325c623087a 0xd9c325864d8992 0xc942fb83848c97)) (q (w 0x3dc2ac8427066e 0x1444178844501ea 0xacc1b3838f052e 0x10f432682a703e6) (w 0x192c15f843f06ce 0xfe422186230896 0x18540d842f1855e 0x111c225830f0602))) (q (q (w 0x8c4209838d0692 0xb642228639087a 0x188c14b83a3046e 0x10fc1fc85a905e2) (w 0xae42ba8446861f 0x104c1788623061e 0xe8c1b7843e8747 0x188c18782b9088e)) (q (w 0xbc6157853305e2 0xbc211bc297046d 0x25407842f18a06 0x148c220409585e2) (w 0x112421f863901e3 0x3dc2ae430f812a 0xc3e281830e86df 0xdbe213814f06dd)))) (q (q (q (w 0x16ba1d1c6370891 0xd9c1c785e906de 0x91c0c943678896 0x4ac09480f50272) (w 0x3841648649071e 0x1414213815509fa 0x7cc15383a306ce 0xbc404d85a9087e)) (q (w 0xfe404a84cd061e 0xabc221844b087a 0x111c26685768253 0x147a123c095098e) (w 0x63a1b3c24903e2 0x53c060836701ea 0x18cc2d78369084e 0x91c15c843f0896))) (q (q (w 0x25418782f1071e 0xd1c20d40958252 0x182c21041298692 0x63e1c6814f8252) (w 0x182421a837508f9 0xbc6202853c848f 0xc3e1b2836d0901 0xd9623e856f0915)) (q (w 0x53c1b2830f031d 0xad416282f0831f 0x11e4245848101c6 0x5f40a78397084a) (w 0x1dc04a818f0b86 0xad6123838c831f 0x12ac16c82990c49 0xd2426942c582fa))))) (q (q (q (q (w 0x18c2178c41d0902 0xbc2187c1ad021e 0x67c18743658afa 0x105c1628424861f) (w 0xd941a083490846 0x2540c782f10586 0x66c27381a8858b 0x5f402880c1031a)) (q (w 0xad41a2848908d6 0x254123843501ee 0x11f422f842100ee 0xc3c1f7418d858a) (w 0x63604a82c5031a 0xe742e18237090d 0x6340c782bf072e 0x63e251838c831b))) (q (q (w 0x8de23683450831 0x2e2123c149035d 0x25215ac27704d6 0x18f431d42c5896e) (w 0x5240d681a305e3 0x170a187c095048e 0x91e04a830f048e 0x19e03580670425)) (q (w 0x121a035c29d0129 0x11a214ec39d072e 0x121c22e847b0b6a 0xaa406a80bf0626) (w 0xb6417581c3038a 0xf12187c627053a 0x189c1e183cb0622 0xbc42b58139028e)))) (q (q (q (w 0x91c14e809500d6 0x91e2c2809480d7 0x1232178c31b0719 0x1aa1b2c425068a) (w 0x5f42f74247848e 0xdb614e838c86cf 0xac419582890505 0x75c18782a7059e)) (q (w 0xdb42518365046e 0x31418d84a70132 0x189c1c7860d053a 0xc6c31e836c8563) (w 0x4640cb81930562 0xd9c0ce8147021e 0x2541c785830272 0x1ae123806b031a))) (q (q (w 0x12da0c6c0510855 0x1ae04a806b02ee 0x13720c9c1390949 0x90e1c783090486) (w 0x7c41f380510431 0x15ac24a84dd0456 0x8660a681ad071e 0xe6a121c2430359)) (q (w 0x8641214247868a 0x52404a806b00ee 0x941204219812a 0x90e038806d0406) (w 0x18c00785d700e9 0x47426e8243006a 0x864035838f035a 0x68c1d94243812a))))))) (q (q (q (q (q (q (w 0xc3e11b838c8563 0x90c1b3c2b10359 0xd1421b4243812a 0x8dc15385050822) (w 0x136c17a838d06ca 0x8640be84ff03e2 0xe3c1218095058a 0x67c0d6421980d6)) (q (w 0x31c12484d88487 0x67408183090c62 0x90c170817d071e 0x86404a806b0292) (w 0x40c06384fe858b 0xe3c295819d0352 0xdbe10c809500d6 0x72c31382170c01))) (q (q (w 0x26406c80af0042 0x7f400680ef040a 0x132c02f81f1036e 0x51c27f80c30c62) (w 0xb7c08181190236 0x6741c7828b0486 0x1ac10c82c506de 0x13fc0d64021812a)) (q (w 0x841c78103018e 0x86404a806b033a 0x840bb84b48043 0x840bb81ab012a) (w 0x6743084021812a 0x86157802080bf 0x1ae20f83450909 0xa8204ac1470761)))) (q (q (q (w 0x2540d640af86e6 0xf3204ac1250042 0x49401080c78346 0x841e84095812a) (w 0x25604a812503e3 0xf210bc01509f9 0x3042374219840a 0x824154428b8872)) (q (w 0x10bc1a184368543 0x27404f82c0858b 0xd041a1847485bf 0xdce1a3848886df) (w 0x74c1fe83050a5d 0xdbc1b98476860b 0xdce0e9828486df 0xe9c0dbc1b70931))) (q (q (w 0x6dc114437583a6 0x69e09c81a6836f 0x5dc1cdc5490761 0x12dc0bb83cd096e) (w 0xe760d184ce82ef 0x183a032c00f00c9 0xdec29343a386f6 0xc2e1be830a87cf)) (q (w 0x169a1bac2af06e9 0xabc18243ef86fa 0xff61cb861c860b 0x101628480190b19) (w 0xf0a20cc1b90659 0xa340c840f781ee 0x12ea146c37d0212 0x4ec0d4441b8346))))) (q (q (q (q (w 0x117624f8530886b 0x62a235c1110359 0x14c309418b8c0a 0x5dc10a80f088eb) (w 0x100602a840088ef 0x10f223ec08b0169 0x1236221843f0546 0x112224ac02500dd)) (q (w 0x176223bc17708ee 0x77412a81c504b2 0x886119822083bb 0xaa212cc0830bb5) (w 0xbd41c64499893e 0x4de07d8136896b 0xc2ce82550499 0x10160018404849b))) (q (q (w 0x1182267c035044d 0x94c19a44618276 0x9f2273c15709a7 0x76227fc1b9036a) (w 0xb042cf41df83be 0xd8e0e983630b02 0x1512282c54b09f1 0x5fc1b0451f8606)) (q (w 0x6e400585948a4f 0xd1420e452b8376 0x6400a82848a67 0xe4c1ca84848a97) (w 0x15661a28450890b 0x11422aec24b0a99 0x181c21f456b8696 0x15be152843d0886)))) (q (q (q (w 0x181c221457786f2 0xefe2a483be8afb 0xf0630385490781 0xefc1e085490785) (w 0x15dc1558379054a 0xefc1bd8426877f 0xf042a483b88783 0xefe1bd83bf0556)) (q (w 0x11a21e0c53308fd 0x624057447f8c0e 0x7040df418983e6 0x14ce1df8390837f) (w 0x15de0e181c50551 0x15722c0c56b08f1 0x64006455d854a 0x15f6152857c8b1b))) (q (q (w 0xa1405d801303b1 0xae410784988b3b 0x15c2e8422f845e 0x98c1988157001a) (w 0xc1c23a82a904b6 0x842ce4145828a 0x5160a2817b0136 0xc1e0c382f50a45)) (q (w 0x104a24cc1870969 0x112424c834b028a 0x11041dd83d1060e 0x15bc11785030aee) (w 0x8242b14145877e 0x1176159845c860f 0xa862b685690541 0x5160a2839d0555)))))) (q (q (q (q (q (w 0x18b2174c20905d1 0xaa225ac00300fe 0x6bc28d42e985d2 0x83c104814d063a) (w 0xd2c285431d8422 0x146e24284988a17 0x32a2b1c6070781 0xc0c0c4456982ee)) (q (w 0x15a40bb85628313 0x15bc0a282a50a36 0x174c0bb82368ac7 0x15bc2b1856988d2) (w 0x158e0a2818705ea 0x3c21a1c3430881 0x1124242818705ea 0x158c0a283bf045e))) (q (q (w 0x146e0a2851a890b 0x8bc28d81770945 0x12162b183bf090a 0x10f422281890885) (w 0x110c1c3847e8313 0xa941178189087a 0x5140c382f5077e 0x116c1a584168313)) (q (w 0x11c41a5841c882f 0x59e03f8166883b 0xa0a22dc17b0bc9 0x16ec08581d905be) (w 0xbf417b8077064a 0x8142ae8537012a 0xefc13182a9041e 0x13e42bb818705ea)))) (q (q (q (w 0x11041a584130afa 0x12640c48577087a 0x11120c4c485028a 0x5140c482df872a) (w 0x106c01083b08313 0xaac29983258a92 0xd2c20f41898312 0x62421f441f88e6)) (q (w 0xc440be81a688e3 0x119c0d1823107aa 0x121423883bf045e 0x62423484590556) (w 0x14f41ea41a7828a 0x11c42bb81a705ce 0x5160a284850312 0x112a0c4c3b50849))) (q (q (w 0x15241e541a7828a 0x5160a281a70556 0x3c6224850301e1 0x69e1cb8557083d) (w 0xf621dac4170719 0x8bc07843d98ba6 0xa6c010841b0ade 0xefc155818705ea)) (q (w 0x51412f85330aee 0x6cc1a8832c88e3 0x11ea18ac56d062a 0xf4c1ea85570c0e) (w 0x97c154820f062a 0xa94144826b091e 0x5142998471052e 0xf4218ac397077e))))) (q (q (q (q (w 0x11ce0a28471052e 0x4e40a1812700ed 0x5ba093c31d02a6 0xf620a9c17903d2) (w 0x49c0a983d3034e 0xbdc17e80f508e6 0x11c414b8315045e 0xaa424784f5041e)) (q (w 0xa9429982710aee 0xa240c382f5077e 0xf72093c14504be 0x5140938471052e) (w 0x5160e882ac824f 0xa042ca807f0669 0x22c04b80b682a7 0x61e1bb854c82f3))) (q (q (w 0xf520d3c0530965 0x162c19641d18042 0x7a60d9841d082e 0xf9a093c1bf024d) (w 0x13340c74271867e 0x12042c084248513 0xc0c1ca8380855b 0x1104275841285ef)) (q (w 0x15b414d43158b52 0xffa18ec57704be 0x3a42894377820e 0x12b40d083768703) (w 0x3ac04f84fc87ff 0x41401b863481d7 0x105e07581a10bce 0xa5c15482090639)))) (q (q (q (w 0x1932150c2a104be 0x109c20b831b0a06 0xa8409382ab077e 0x127c2bb82e88543) (w 0xba615081b3077e 0x127c154813f060d 0xc761df82a10366 0xed220bc127084d)) (q (w 0x15ac20944718a06 0xa8428184410886 0xe2c1a9851488e7 0xaa4104847307ce) (w 0x127c174831d082e 0x10fc1df82a10366 0x118a150c2ab073a 0x11742b342e9872e))) (q (q (w 0x10e421984d70496 0xc76152842b0862 0x17e21c5c4e30329 0xb021f3c0e905d6) (w 0x117608383770186 0xc7618e81a107ce 0xc7424f858f0a61 0x9dc27e431d8722)) (q (w 0x7c60f8853287cf 0xaac1508577063a 0x4da18ec3bf024e 0x75c0748283002a) (w 0x4dc0d0845c826f 0xcac0d0838a826f 0x4de15281370496 0x48c1c5c13d0775))))))))) (q (q (q (q (q (q (q (q (w 0x83c10881a101f6 0x4de21381370752 0x11760eb80e905ad 0x41e083863506ed) (w 0x109c09b845d07fd 0xaac18e831b024e 0xa942714137877e 0x2be05783d6863b)) (q (w 0x129a09bc13703e1 0x12b40ca81970202 0x66618e819883e3 0x104209bc137087d) (w 0x136c21884370ab2 0x7c60cf81f0863b 0xe7c214802b01b9 0x14c422e83ab04a6))) (q (q (w 0xbbc15980df093e 0x10cc0f983030a22 0xc7c21584310872 0xb52015c1250586) (w 0x41c0eb80e905d6 0xc72015c02b033e 0xa840f880dd82ee 0xaac09b83bf024e)) (q (w 0x97c04c829a81bf 0x138a074c01d050e 0x3a412582a50636 0x14ba092c57703ae) (w 0x67c09281950656 0x3a41df812701ba 0x4dc155857703ae 0x60a074c0df0542)))) (q (q (q (w 0x3ac07481258042 0xac06e819f01be 0xaac09383bf0aee 0x15a409b82a10636) (w 0xae09b82a10636 0xe1c0cd81410771 0x10ac0c6850e81bb 0x10cc0f980dd00ee)) (q (w 0x37621584310872 0x65a06fc5c907a5 0x6b405780bf021e 0x17240cf82a501be) (w 0x37615280dd015f 0x10b406fc5c907a9 0xefc09b802b01ba 0xae15082ab024e))) (q (q (w 0x37621884d70871 0x63a074c2a50856 0xc6c09380e904e2 0x14c412582a109b6) (w 0xac0d983bf093e 0x119416d829881d3 0x11bc233846908da 0xac15080e908b2)) (q (w 0xe542b5841081d3 0x10cc217842702ee 0x112a09bc4310872 0x6561da818d85be) (w 0xc0c2a2831b03d1 0x63418d838d083e 0x7c620e83d883d3 0x121c212834b0ba5))))) (q (q (q (q (w 0xa5c0f881e908f2 0x107415b41e98636 0xab4125845304e3 0x6342bb81e90a6e) (w 0xac07483bf032a 0x656152831b0542 0x9c422884e5083d 0x6340c4847883d3)) (q (w 0x13e419b81e88313 0xcb428f841e83d3 0xa5c13581f1071a 0x15dc0ca818903d2) (w 0x3a41df81b3031a 0xa9418d82a10056 0x141c12581988313 0xa8409b818902aa))) (q (q (w 0xac0d981270636 0x49c09b80af077e 0xefc01582a10556 0x37c21f402b81d2) (w 0x49c074802b085a 0xb141c6402b8556 0xbd401583bf045e 0x49c21c84370726)) (q (w 0x83c10284c4815f 0x3a631c828881bf 0x3a409d819f0321 0xaa412d82630746) (w 0xefc084822f01be 0x4de057802b0556 0x62612d825f0a6d 0x3a20c6c5c3031d)))) (q (q (q (w 0x3a61df802b045e 0x3a40cf812505e5 0xac09b80af0556 0x496102830a81d3) (w 0x98c1d141378552 0xac09bc13704b6 0x17c2057c0af01d2 0x98c19881590b5a)) (q (w 0x37c154825b04ca 0x98c2ff40e98212 0x4e407a8500831f 0x83c102830705fa) (w 0x63e238818f0552 0x64627a830b0751 0x1dc0c88639031d 0x15dc15580e90042))) (q (q (w 0xefc1178533084e 0x3a6093802b015e 0xaa41d4826309f1 0x3d418a418f8aee) (w 0x81406f85b700ee 0x109c074818f041e 0xac11780af024e 0x142c20840df877e)) (q (w 0x49c21c82f5085e 0x3a61df802b045e 0x3a41ce8125031d 0x8bc05782ab01be) (w 0x105a057c3bf0056 0x5dc057802b026e 0x37e21f80af815e 0x37c179841b03a1)))))) (q (q (q (q (q (w 0xae057802b0556 0xde08280370bcd 0x164a015c1bf0055 0x2be01585370312) (w 0x37e1a283490911 0x37c21083410845 0x16ec04e800c81d3 0x17ec261409d82e6)) (q (w 0x4161cb848a81eb 0xb8a092c1bb0831 0x185c09941278292 0xea41b141378262) (w 0x12e4157823500aa 0x37c22a83c7074e 0x10120b9c161029e 0xe9c0b98189802a))) (q (q (w 0x5ce1578161029e 0xb5c10181ff0721 0x93400a801b044e 0x5840a781d3055e) (w 0xb841bf40158002 0x167c1ab812d0722 0xdd40fa82bf0b36 0xe941b1828f0752)) (q (w 0x6e0e982af08aa 0xd415f84610b35 0x54223801b03f6 0x5840a781d301be) (w 0x152c1b1401582e6 0x6bc223401b855e 0xe2418941738272 0x5422f823102e6)))) (q (q (q (w 0x18a4241853d05b2 0x5840a7829702fa 0xfc068401581be 0xf6c00a844681bf) (w 0xabc04f84fa802b 0x53e028821a813f 0x111c00a81770841 0x12d41578280802b)) (q (w 0x5ce157837282c3 0x63e068848f0179 0x1d20c8c0c101b5 0xe320cac0b7091e) (w 0x15425741998b86 0x6fe00385dc835f 0x12406880b100e9 0x7a6029862083a3))) (q (q (w 0x14920f8c0e705ad 0x190a0fac13f0b32 0x138420941ff85ba 0x2400583bc8437) (w 0x8c609f85aa845f 0xc62103c38f040d 0x8c039424d8476 0x67c0cb425b80ae)) (q (w 0x3ec0ce8570832f 0x8c630f823084bf 0x99608f811b0519 0x3de09580f70771) (w 0x137a095c2b90a7d 0x7ac1d7427180fa 0x33a0f5c0b50172 0x14c1dd42898186))))) (q (q (q (q (w 0xa3e1cb8456851b 0x169214dc2030b9d 0x1b41dd42a186fa 0xe9c0fd82be8557) (w 0x13b41f742ad8b3e 0x17d2086c38f021a 0x14a401542b78212 0x80c11342c3871e)) (q (w 0x133c11042c58452 0x5c10b42218466 0xb040dc8506842f 0x8ce1bd8271001a) (w 0xa8201bc37b006d 0x240df42718206 0xde01b8232837f 0x512083c37b020d))) (q (q (w 0x99415b41458386 0x7fe0ff82308467 0xd8a118c4ff0a6d 0x21c0b04265855e) (w 0x2be27f80ae82c3 0x582150c3990a45 0x126c2b0416180fe 0xb560298460856f)) (q (w 0xf8a16fc09500ed 0x17f409942e182ee 0xe3c2df42e389de 0x4ac0f385ae85df) (w 0xe3c2f580ff0466 0xfaa0f3c2b905de 0xf32177c4430836 0x13b40f380d70042)))) (q (q (q (w 0x151c09081fd023e 0xcb413384090586 0xabc1c78061049e 0xd0c1f841e7838e) (w 0xbd40ad8177071a 0x14fc276810d01ae 0xb0c090811f022a 0xcb413384090b86)) (q (w 0x71c1578061049e 0x7142b281e702c2 0xf8a030c38f04c2 0x10240c6410d81a6) (w 0x4861c780610636 0x76400c801f0a69 0xf44010809b0506 0x714157812102ee))) (q (q (w 0x4861c7824f04c2 0x342e3813f0459 0x10240e084e701ce 0x484010845d071e) (w 0x1fc0c080b8827f 0x1594130813f0b2a 0x93c19682670812 0x36209fc3d1071e)) (q (w 0x32606680c9005a 0x5861d885490799 0xe141f9418d827e 0xc6c2e181410336) (w 0x106c1fb80210766 0x102409f818d0042 0xe3c127832d066e 0x41c31e413f80c2))))))) (q (q (q (q (q (q (w 0x6641b283fd0336 0x117418781550636 0xcdc20485c30382 0x18418d824f065a) (w 0x159409f81550242 0x67c0c14061871e 0x41e0aa83d1079a 0x102409f80610042)) (q (w 0xa0a030c38f0aca 0x190c092812186a2 0x4fe1c781b9036a 0xf32090c1210659) (w 0x41c09f84a7061a 0x41e0ac81550142 0x7a409fc027016d 0x129c13d830d0c56))) (q (q (w 0xfec0108643059e 0x9c05e4141852e 0x8418681e90c56 0x12c414c83ac817b) (w 0xd4c05e844f089a 0xabc196814105b2 0x8cc14b83fb02b2 0xe3c083802103fe)) (q (w 0x7a4048813e817b 0x6e413b84a7061a 0x1841fd8297017a 0x14c205ec1070042) (w 0x97c04885b3056a 0xe3c004830d01ea 0x129a048c02100c2 0x41c1c780910c1a)))) (q (q (q (w 0x11c1d84091817a 0xb0c1e681a101b2 0x840ac8061011e 0xa8a048c09108ba) (w 0x2f618d861b017e 0x2f4237829908d1 0x154c14f40bd85b2 0x186c05f80bd08ce)) (q (w 0x16f423140bd8636 0xb7405e80f588b2 0x9d4167861b017e 0xabc1c783350496) (w 0x40c09540bd8636 0xcfc05e838f09da 0xe3c048832f0c36 0x84a048c061055e))) (q (q (w 0x15e409e811b048a 0x3342cd80fd005a 0x4ca05ec6450b46 0xd423080bf8716) (w 0x1164060842a820f 0x47c0d483ba8257 0x4b402982450426 0x1142cd8107007a)) (q (w 0xf32022c2d70002 0x14407b804b01a2 0x372025c2f501ea 0xa2c1ea80c1054e) (w 0x11400640dd8096 0x5bc05e845d0a32 0x72413b832f06a6 0xb3c16e806107f6))))) (q (q (q (q (w 0x6e4129827505ae 0xb0c048838f066a 0x3740954045855e 0x8403b808f0096) (w 0x2f4070824b008a 0x9dc197835302de 0xb7403083fb0392 0x94c13a82d7059e)) (q (w 0x2441c783350372 0xf42022c2af0586 0x43c08880210352 0xd4c022820701fe) (w 0x1841fd81c9065e 0xcd40dc8275059e 0x1161c785af071e 0x56c16b80e705bd))) (q (q (w 0x244022827504a6 0xd4c13d81708097 0xd8205ec2d105ae 0xb3a06ec26f0596) (w 0x59406e80e18242 0xe3c19680bd02d6 0xcb40228061067e 0x38205ec38f0096)) (q (w 0x31c0d640e1871e 0x31e076817f0276 0x31c29e855107c5 0x9bc16580dd0586) (w 0x4442f9810c818f 0x14d402e813d0262 0x34206ec2af0586 0x37401083cd009a)))) (q (q (q (w 0x72407080c70586 0x1ec03f853107f6 0x1654001800704b2 0x11402580bd0a56) (w 0x116030838f0122 0x14fa025c0ff026d 0xe3c16f80ff05c6 0x324086407f855e)) (q (w 0x2f61f385068123 0x1dc2e3858d0269 0xd5414181b5012a 0x139c030832d0a62) (w 0xb82063c171071e 0xb0c2e380cd0aa2 0x1840bd808f05be 0x2f40b8838f09ce))) (q (q (w 0x3860f7849c81bb 0x44c00780ed848a 0x1624100800d00ae 0x842e381350262) (w 0x9d406e818505ca 0xabc06381b904d6 0x1fc02280610586 0x5c41c784e702ee)) (q (w 0x13642c48020801f 0x35c1e640c7830a 0x4c406681110226 0x5ec04782df0b8e) (w 0x184161800f018e 0x5dc1c784e7008a 0x242007c171017a 0x45c0bb82c3011e)))))) (q (q (q (q (q (w 0x37601880cc818f 0x3c063838b0041 0xe3c273817700c2 0x5dc048400f817a) (w 0x44409882de8123 0x2f41618091022e 0xe3c03084e7011e 0xcd2007c00f0136)) (q (w 0x2461c7816b04ee 0x3407e828d017d 0x5dc1c784e7024a 0x2f6007802101ca) (w 0x12ac19381df0505 0xcfc0bd845b052e 0xabc01080e5017a 0x3c048804500c2))) (q (q (w 0xeea007c17707a2 0x2461c7825f0c42 0x46408d813d01d9 0x3840368244817b) (w 0x2f409b81150226 0x2f616182af03ea 0x10d409b81130555 0x9ac05e84f306a6)) (q (w 0xcfc001838f0b2a 0x410080910922 0x4400b801f055e 0x3c07780f3000a) (w 0xe2c030804500fe 0x9ac05e8353086a 0xcfc001838f0b2a 0x410080910922)))) (q (q (q (w 0x14008801f055e 0x5c279806100fe 0x11400780ef01e6 0x7e12c80dc8023) (w 0x4ec09881110351 0xf3403fc02102fa 0x124419f801107c6 0xe6c048c061001e)) (q (w 0x3c248833f00fe 0xcd203fc01100c2 0x44412980d700f6 0x11c02b8131034e) (w 0xe3c00f82c3027a 0x24400885350776 0x1ec269401180fe 0x1fc1dd407b811e))) (q (q (w 0xb9c0f2806e811f 0x165413585270052 0x1143228259003e 0x8fc008802100fe) (w 0x14ac0308491067e 0x23c023838f001e 0x8403d85510122 0xb0c1c780910022)) (q (w 0x17c1d8401180c2 0xa6008801f87a2 0x18628185850539 0x4dc03dc13b0715) (w 0x44014802101f6 0xf8a007c00f008a 0x97c1c5401181aa 0x3c1c781bb0b56))))) (q (q (q (q (w 0x32c2b383c08053 0xe34035823706ca 0xa4010801e808b 0xa62818044803f) (w 0x7c0ce81a107c5 0x9ac148855a803f 0xae40254045871e 0xfa42f683ec8097)) (q (w 0x4c4164831705de 0xf34010804b026e 0x6b40cd8111023e 0xc941d983f3028e) (w 0xb0203fc177001e 0x11c03c80d5037e 0xb0c1dd83e30702 0x1fc010838b0366))) (q (q (w 0x1284014408f801e 0x2942bc85508053 0xd641918283012e 0x6ec16182970956) (w 0xc5c0148021001e 0x69409882c9059a 0xe2c0478111023e 0x3c15982af0366)) (q (w 0xa6010807f003e 0x84014838b0095 0x1fc1e8807f001e 0x44c08880108053) (w 0x55c06e838b0262 0xb0c07384bd0a6a 0x18b2025c09b0042 0x116c19f8045038a)))) (q (q (q (w 0xe3c12981570662 0xf44025809b055e 0x11600f807f0052 0xeea047c13d08e9) (w 0x177c098409180fe 0x55c048813d011e 0x12c0d980ff0376 0xa403f83d10042)) (q (w 0x24205ec01f001e 0x16ec02282c1011e 0x12c0d98021017a 0x7c03f802907a2) (w 0x25c23e400f801e 0xa62498178803f 0x34a022c0970111 0xdac1f9404b8192))) (q (q (w 0x22c144407f87c2 0x23e19b82f68113 0x24602b80230575 0x2f604d817b0a81) (w 0x181421680c107c1 0x31e01a8212817f 0x12e4113803504c9 0x3c2dc40c9880e)) (q (w 0x1f425e40cb8006 0xde412c407d82ae 0xa4414040d78572 0xbca070c00f049e) (w 0x3c30c40e5801e 0x1864007821481db 0x3ce1cb848081df 0x3d60ad852d0661)))))))) (q (q (q (q (q (q (q (w 0x61a07bc2c50391 0x74c07b40fb854e 0x3c29d824f01ef 0x3fe30f813681fb) (w 0x5600a81050c81 0x4c2082c37d0abd 0x5dc08480e70716 0x109c0c8843e820f)) (q (w 0x13440278093020e 0x272084c177097a 0x39c21d81090216 0x168428b410982ee) (w 0x42e07381770262 0x42c087811b0995 0x172085c1090572 0xc00380870a3a))) (q (q (w 0x4f40b6815f02ce 0x42c08480e709a2 0x39c2f1810f020e 0x87202ec17707f2) (w 0x174221843d0b62 0x5dc1fc81f10396 0xafc073804f0b3e 0x14d40bb83f900ba)) (q (w 0x1760bb83f901ce 0xfe2083c1770775 0x4260838177027a 0xe0425981570139) (w 0x17408381090b8e 0x5dc21d83f901ce 0x39e042828080bb 0x52084c39707b9)))) (q (q (q (w 0xe5c23c410b86f6 0x44e1cb83ca821b 0x140c0bb83970849 0xa740a48502822b) (w 0x170c0be81088243 0x42609085030352 0x44c0a6811f0499 0x424281805105d2)) (q (w 0x38c30f810c80a3 0x44e08a85c309d2 0x44c090c3970871 0x3cc084805100c2) (w 0x87c1184051853a 0xaf408882f90b6e 0xd4c19d825d0352 0x170418c83170392))) (q (q (w 0xea40a483090b22 0x186281828f00a2 0x3ce28181490b0d 0x80c1bc84dd0351) (w 0x3cc093833d06a6 0x1840e385030292 0x52030c28f00a2 0xa3c2cb40e581ca)) (q (w 0x4442db820300c2 0xc2418c85c10352 0x426281814900a2 0x52089c3890819) (w 0x9c417f812102c6 0x38c08481750226 0x3cc2e082d9021a 0x45403081490612))))) (q (q (q (q (w 0xa74028850302ee 0x5440c540518b86 0x5dc07f81ac80c3 0x1dc28181430b86) (w 0x50c235829d00a2 0xa7402880770a06 0x7e2071c38d00a3 0x32c00a40f380a2)) (q (w 0x25402e84408197 0x3fe19283cc812b 0x15d2084c05105e1 0xccc00a410d80a2) (w 0x4561bc80148227 0xafa090c4a70029 0xc7c12a4125863e 0x4ae1278014824f))) (q (q (w 0x52096c2530029 0x1441c141318642 0x4de0aa8014826b 0x131a09dc33b0029) (w 0xc7c27b413f863e 0x50e02884508283 0x13520a8c0510af5 0x6c400a4155863e)) (q (w 0x566207801482af 0x100a0afc31f0525 0xd3400a4163863e 0x59e124801482cb) (w 0xc120b5c31f06dd 0xc7c0c4416d863e 0x5d618f81dc82e3 0x3a20bfc05108ed)))) (q (q (q (w 0xac00a40e9863e 0x3ae07580148057 0x14120a9c1530029 0xc7c2af4183863e) (w 0x62618f8618830b 0x6f201bc0370029 0xc7c156418b863e 0x64610b8014831b)) (q (w 0x52007c00f0029 0x3d400a40d781ae 0x41618f810481eb 0x5207ec0fd0029) (w 0x1f400a40e181c2 0x14418f8640802b 0x1f61a380e280a3 0x6661d0834b01c5))) (q (q (w 0x50614082510281 0x1e603c80cd01a9 0x104a058c0b100dd 0x6961db83df0a92) (w 0xaa0d4c41b07bd 0x142ea40e981d2 0xa600580288363 0x14004800b07c9)) (q (w 0x6ee1b8810c836b 0x6f6085800f0721 0xeec0e0c0550965 0x13e41fa818c83a7) (w 0x77e157822083bb 0x79602a849b0445 0x2040e082af0451 0x41c136809f02ee)))))) (q (q (q (q (q (w 0x63428680fc8383 0x27c0dc800c81fb 0x38a0c6c08104da 0x4ac12e84f902d6) (w 0x126c11d823901fa 0xabc07781b9044e 0x41c02a816904da 0xd7c0bf40fd831a)) (q (w 0x7740b6416985ce 0x97413682af02d2 0x8ec11c812b024a 0xabc0dc82270936) (w 0x7ec083805501fa 0x9b404f800d0382 0x27e13c80810372 0x14207ec12900a1))) (q (q (w 0x27c083c1a50692 0x3da094c0e5024b 0x324260801b0a1a 0xabc0dc827904da) (w 0xbc24a81c88037 0x32602a81e503ee 0x77c094831b06d9 0x6e413c81250256)) (q (w 0x32624d80c881ef 0x5f41ae81310721 0xeec07b83450792 0x405081a50192) (w 0xabc04f80810372 0x494095827904da 0xef404c83b081ef 0x6e415b80f70102)))) (q (q (q (w 0x1052098c1250256 0x27c04081310332 0x3dc00d81290636 0x57200dc1250256) (w 0x6da040c19f0be6 0x27e15782730522 0x89207bc17701f9 0x33c06c81490062)) (q (w 0x6b40528119028e 0x6cc08941258356 0x5dc0ad80f7022a 0xabc0d1812481ef) (w 0x44e0bb80010142 0x724131808d01a1 0x20413e81cd01ee 0x20629d82af02ee))) (q (q (w 0x2040cb80fd02a5 0x7dc01c8009055e 0x6cc050803b005e 0x6c29d811303f6) (w 0x3d2017c1770002 0x67c25c84a901fa 0x5dc06780d1031e 0xe602181f70012)) (q (w 0x124c01c8031013d 0x29c05682970156 0x2400d802f04e6 0xbe0bb80010142) (w 0x352018c1270055 0x12da01cc0430432 0x40508041014a 0x144015403b82ee))))) (q (q (q (q (w 0x68c0d580a50096 0x284017803b018a 0x12a020c1770002 0x314052817d01d2) (w 0x284017803b0346 0x6ac02081770002 0x13fc006402f8346 0x71c018400d8132)) (q (w 0x14ec00d81728063 0xee1a4800e8037 0x10600d848f0971 0x3c20983470129) (w 0x734065403b8076 0xc6a021c12d050e 0x6140de405181ca 0x3cc0bb819f0be6))) (q (q (w 0x1ae0bb85c900d6 0x2060d081030209 0xba022c12d0089 0x86c213402f800e) (w 0x27e08681a4812b 0xf2c1f985490895 0x59401b816e8143 0x15c0d34037826e)) (q (w 0x3e401d853880af 0xee22583d1084e 0x1c412d803f0965 0xeec02b83e307a2) (w 0x5dc0d8809c80af 0x304213409d834a 0xe3c2f040a5887e 0x4f404840a78042)))) (q (q (q (w 0x841f183bb0966 0x5dc2f981848123 0x29c007838f0122 0xf8c02f83b2814f) (w 0x17e01080a704ae 0x29e01084bb0715 0xf8a055c5d30889 0x8425d83bb008e)) (q (w 0x12f40aa8180815b 0xa0c01d81d9088a 0x3c24982a903d6 0x20c0428003055e) (w 0x25c0ca8025019e 0x1e41dd808b014e 0x244005805f015a 0xee01084bb07c6))) (q (q (w 0x1c4097810d0139 0xec10782090246 0x2b406780790106 0x3b400780910116) (w 0x8425d83bb07c6 0x72201dc0a700be 0x441048025011a 0x6fc02b82ab019e)) (q (w 0x24003803f00a6 0xf8c1dd80a70076 0x4ca004c0210976 0xeec02980090222) (w 0x841dd813d0042 0x68c16a83b28077 0xee00480210076 0x160c0d1806107c1))))))) (q (q (q (q (q (q (w 0x1ec0bb81a90336 0x153c05540578042 0x13cc08f834100ca 0x7c05c82970892) (w 0x8404880970116 0x2402b83e30076 0x10fa00fc00f01da 0x2402b802182a2)) (q (w 0x27a01dc00f01da 0x7c01d844902f6 0x3b4007800900ae 0x2407f83d08013) (w 0x3e19b81348013 0x7e0bb81bb0349 0xf8201dc2db0b99 0x18440ce8549003e))) (q (q (w 0x5f400784be803f 0xc0c07181770c7a 0xfcc03f80e507d6 0x15241f6819b02c2) (w 0x18440ce801f0c22 0x13c05f80da801f 0x38404980a900da 0x6d41a7854f047a)) (q (w 0x3c2c2814d003e 0x184408f811d02c2 0x14117400f8a92 0x25c01783bc803f) (w 0x15e00783b302c2 0x17e32281190485 0x13401485cb04fd 0xb402f83bd010a)))) (q (q (q (w 0x58400480d301b2 0xecc0d1800f0766 0x784142402d801e 0x5840138009052a) (w 0x16a013c057001e 0xd9a026c2250a42 0x24026405b801e 0xac0c485d2809b)) (q (w 0x52425d83c5009a 0x8441a280cf00b6 0x124c24784f50792 0x2dc0be82b1052a) (w 0x69402b8027016a 0x7c1d9816102ee 0xf0a013c02d001e 0xac31380810622))) (q (q (w 0xca4084404d8766 0x124c247800903aa 0x26400481d5050a 0x1ac1e48345009a) (w 0x52406786450b92 0x5dc0d281390232 0x7c01680a10346 0x584013800f0766)) (q (w 0x3c1d981a3035a 0x9e12381a4803f 0x2ec142801303d9 0xbc00640138012) (w 0xa5c0be853d0026 0x58400f808b0012 0x38a006c00f0766 0x6941e483450c7e))))) (q (q (q (q (w 0x36007800d02ee 0x3e039820d00d9 0x1d4009c11701a9 0x8c2a5806e803f) (w 0xf4400683bb0012 0x11c1dd402d801a 0x341f1800d005a 0x644066801e805b)) (q (w 0x12403780030002 0x38a00fc3bb07c6 0x7c0d2834500a2 0x2428481710062) (w 0x16414b84490006 0x124c024802300de 0x341dd83e3000a 0x7e00683d1005a))) (q (q (w 0xf42016c00d0775 0x8e006802d0046 0xb6093810b00f1 0x284188829b0885) (w 0x8ac0018001005a 0x43c09c820d003a 0x5140e4800f022e 0x23411e84450a96)) (q (w 0xf440118099016e 0x2400f800507c6 0x724018800d0776 0xc0048145003a) (w 0x26405b808d0936 0xeec1f183d10046 0x7600f8005001a 0x3c22081390075)))) (q (q (q (w 0x8c115801903ae 0x111424982970892 0xf4400e8291047a 0x3400f80050776) (w 0xf4404c82868033 0xa82016c009001a 0x111414b844905ea 0xf4400e8291047a)) (q (w 0x3400f80050776 0xacc2d882ec805f 0x3c00b82eb05a6 0x3942218303022e) (w 0xa5c0f18023024e 0x8f4222849b087a 0x3bc05083bb0522 0xc00f802f0882))) (q (q (w 0x742498019005a 0x3e00683d1000a 0xa8422080eb004d 0x8f422282970892) (w 0x7414880050776 0x3400783d1003e 0x11040c58572801f 0x10fc1b482a1001e)) (q (w 0x112404c80030142 0xa4411e8445052e 0x141dd83d1003a 0x3e004800d003e) (w 0xa1c0938037004d 0xda4150844103ae 0x26400180a1087e 0x8f422282970892)))))) (q (q (q (q (w 0x2cc1dd82910012 0x834247800f01b2 0xf8c00f80050926 0x1e400683d1003a) (w 0x123c249820d001e 0x7c1e883e3003a 0x60068001000a 0x110a001c03f0025)) (q (w 0x39c06840058afe 0xd6c03481c90412 0x22c04b800902f2 0x2540a7805c801f) (w 0x4c06b80048027 0x8ac00081cb03b2 0xa54052843d087e 0x123c06c819b01a2))) (q (q (w 0x22c0d88493041a 0xa1c00683e307a2 0x123c10680d1010a 0x25c045800f0926) (w 0xeec1f183d10012 0x174a007c00d0362 0xf4414b8013827e 0x5642464017801a)) (q (w 0x112415084408033 0x150c26485d2803b 0x5c00e80190496 0x8f422280a50012) (w 0xf4414b82950776 0x1200bc00d0362 0x10f421f800582ae 0x5c0e581d90026)))) (q (q (w 0xa5c24b84930416 0x11141e8822b052a 0x40d883bb047a 0x26c04f4013801a) (w 0x1400481270502 0x7640e482030416 0xf4411581cb03b6 0x3c0d8843d087e)) (w 0x16009800d0002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,135),(1,8117364615888246022283),(2,7822360852838024167546),(4,223),(6,193),(8,990897483755503756),(9,8006841806023738998906),(10,8523220017003292156018),(13,15503917263),(16,12885893235),(19,12214812793),(20,918820645915222152),(21,14832746610),(28,61964384996719718646792331),(32,1040453023850643650),(33,8486502183534656118898),(34,6567734528705788272754),(37,8117414171427267051666),(51,71334740848004539675189385),(59,1425454),(62,8188223591),(68,6936818031167041331340),(71,9039467613148895076444),(74,7084387493898434871322),(79,12214812787),(82,12886425627),(87,8486502194534202065096),(88,65591900248760962237186188),(94,75264229494202588986794137),(99,71334740861516985543000203),(100,64080706283441251129893003),(107,1058472916428152946),(110,102264984453263),(111,8117274542246028517515),(112,117108257243250),(113,999542),(120,136354878455930),(124,122060086124691),(125,68725584314427),(131,1491059),(144,7158178972145177116786),(147,116562393710707),(149,14295916658),(150,14161174642),(157,136905641074802),(160,75264192560178741956993139),(161,7919722587),(165,1085481320187043982),(168,8121114715),(170,9187564043225978830963),(174,6936818044912077586578),(175,136903090839667),(177,1121523865396904051),(179,1058472919582457970),(186,69521425910033900995919987),(193,75264487744115471537471603),(195,50583642456123),(201,797195961876471822),(210,1490998),(215,7674777866107433869448),(216,1597632),(232,4462667441652123926058495919726737),(233,932350685781024902),(236,1035941177416278150),(256,128656686538890),(287,1121528812595069073),(308,73752592536779443454320793),(378,1523835),(412,563016481593065532),(429,7969898747490334834833),(487,127007485812883),(512,8670969628123867521163),(517,8389599347),(585,119310703411353),(589,954878033860771985),(594,481917598943272974),(601,105562915291270),(606,1040432131183337622),(632,463901001410535438),(634,121510599155912),(636,9187577558973267247304),(639,14899937475),(682,9187519002281566986393),(721,111612913737874),(738,584374197137547170310356443276),(769,486447588594638895),(791,1116998272918986843),(803,8117490716677812420753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1999266,get4 s1999266 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1999266 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x10fc21380fb0895 0x4c13e824b001a 0x1102002c0050012 0x252007c00d00fa) (w 0x61c12582810136 0x3421383d10012 0x4c153844a8027 0x29421f804b0336)) (q (w 0x1122009c00d07c6 0x4c0aa801782a2 0x3c07c800d087e 0xf4404682910012) (w 0x18ba009c00d07c6 0x112c134809b0276 0x4c015812b01c2 0x7140e382910482))) (q (q (w 0xf441f1843f000a 0x26c0704005801a 0x38c1a58347034a 0x126c249801b0882) (w 0xf441dd81b1046a 0xa02002c005001a 0x340784013825a 0x13c27880768033)) (q (w 0x1d40378139027a 0x111200ec03f0146 0x52c22584f9011e 0x10040d78443004a) (w 0xeec1f183d100aa 0x25c009401f854a 0x24015801f0966 0x341e882970002)))) (q (q (q (w 0x2407c823e8027 0x8c00f84b28047 0x4004815f0306 0xf4414b81b10776) (w 0x41a00fc013001a 0x9401481750136 0x4c00f80af0386 0xeec1f180010012)) (q (w 0x4e00683d1052e 0xa040e480850c8d 0x2404b808b01f2 0x23403381c8803f) (w 0xc06c85a30236 0x6bc0388025022e 0xf4425981d3007e 0x8e0d883bb07c6))) (q (q (w 0x2404b8043003d 0x45c06e80708053 0xfc02580df005b 0x26c00e81a4805f) (w 0x1bc06e8002803b 0xa140ec81e100ea 0x8c01f802f003a 0x4c00780290966)) (q (w 0xeec1f180010012 0xf4414b84410362 0x3e00c800d000a 0x110c17d82c70281) (w 0x6940c083490286 0x4440388063097a 0x21404380cf022e 0x2414082850172))))) (q (q (q (q (w 0x1c00780050002 0x3421f808b012e 0xa5c20584488027 0x814020802b0026) (w 0x7242258049041e 0x3c07c800b001a 0xa541ad40138012 0x1dc00a80268033)) (q (w 0x7cc10983010c06 0x1c06b84430402 0x11240a8843d087e 0xa5c1e78427087e) (w 0x4c024801f01a2 0x1400680190392 0x3c07c80970016 0x341dd808b0012))) (q (q (w 0x5a005c00d07c6 0x2f404f4013801a 0x24015801302c6 0x3c00d800d087e) (w 0x27c00485548027 0x340104015801e 0x5600680150892 0x12a00cc11700e1)) (q (w 0xfc00280d1005a 0xf8c000800b0966 0x6e009800d0776 0x1dc0b384a50885) (w 0x4f402780350066 0x28c03a806f0272 0xfc0078427000a 0xeec000800b0966)))) (q (q (q (w 0x341f1801b002a 0x47c0638070802b 0xa140e781c9022e 0x2427f8005002a) (w 0x2c259803f001e 0x23400983bb0002 0x5600683e30036 0x940e4811b0b89)) (q (w 0x4406e806f00e2 0x4c00d808d002a 0xf8c1dd84b3007e 0x4006800909fe) (w 0x2c2009c00b000a 0xf8c00880d901ba 0x54401540158776 0x1400a84f50082))) (q (q (w 0x6c421f8295001e 0x12cc01f82970892 0xeec1f180010016 0x112a00ac00d0026) (w 0x74200dc2a50672 0xeec1f1801b0006 0x7440c984428007 0x1dc001802b02ce)) (q (w 0xd4019805301ba 0x3c002804f03a6 0xa4414a81c9084e 0x12cc14b84490362) (w 0xeec1f180010016 0x540cd800d0026 0x12cc01f80150032 0x3400583e30776)))))) (q (q (q (w 0x341e880050002 0x22c022400385ea 0x425981210186 0x6c41f183d10006) (w 0x6840084005801a 0x401e81d30056 0xfc00180c5000e 0x341dd83e3000a)) (q (w 0xc0808004800f 0x3240e681c88017 0x33c01c802b011a 0x1c01a81a101aa) (w 0x14062803f0016 0xeec1f183d10006 0x5a002c00d0362 0x10fc0938281052e))) (q (w 0x33c046815d0136 0x22425980c50202 0x400480470342 0xeec1f183d10006) (w 0x5001a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h48 h55 h79 h84 h86 h95 h107 h109 h112 h119 h123 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u8 := (R u48 (R u16 (R u15 Z786 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s1999266 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z1904 u109 109),(R Z4024 u109 109),(R u65 Z24 65)⟩,⟨(R u65 Z447 65),(R (R u107 Z2219 107) u123 123),(R Z4161 u126 126),(R u65 Z447 65)⟩,⟨(R u86 Z1057 86),Z2753,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z3198 u190 190),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z139,(R Z2005 u119 119),Z4047,Z139⟩,⟨(R Z559 u79 79),(R (R Z2300 u47 47) u173 173),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2944,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u86 Z1534 86),Z3613,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u86 Z281 86),(R Z2058 u112 112),(R Z4073 u32 32),(R u86 Z281 86)⟩,⟨(R u15 Z634 15),(R u34 (R u18 Z2551 18) 34),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1216,(R u63 Z3019 63),Z1216,Z1216⟩,⟨(R u98 Z1732 98),(R (R Z3908 u8 8) u109 109),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z2157 98),Z4112,(R Z351 u79 79)⟩,⟨Z917,Z2681,Z917,Z917⟩,⟨Z1341,(R (R Z3122 u123 123) u128 128),Z1341,Z1341⟩,⟨(R u98 Z1829 98),(R Z3945 u14 14),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1942 98),Z4030,(R u65 Z30 65)⟩,⟨Z455,Z2223,Z4165,Z455⟩,⟨Z1064,(R u86 Z2783 86),Z1064,Z1064⟩,⟨Z1455,(R u63 Z3233 63),Z1455,Z1455⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z2010 u119 119),Z4052,(R (R Z191 u66 66) u84 84)⟩,⟨Z599,(R (R (R Z2376 u109 109) u112 112) u126 126),Z599,Z599⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2955,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3703,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z288,(R Z2063 u112 112),(R Z4077 u32 32),Z288⟩,⟨(R (R Z667 u79 79) u109 109),Z2624,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 Z1223 86),(R u63 Z3031 63),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3916 u8 8),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z392,Z2166,(R Z4129 u109 109),Z392⟩,⟨Z962,(R (R Z2697 u84 84) u114 114),Z962,Z962⟩,⟨Z1375,(R u63 Z3127 63),Z1375,Z1375⟩,⟨(R u98 Z1839 98),(R (R Z3951 u14 14) u109 109),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1949 98),Z4034,(R u65 Z117 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u107 Z2253 107),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2883 u55 55) u184 184),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R Z1494 u95 95),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R u48 Z2019 48),Z4060,(R u65 Z231 65)⟩,⟨Z606,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z606,Z606⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2961 u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3895 u8 8) u12 12),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u15 Z320 15),(R u107 Z2094 107),Z4094,(R u15 Z320 15)⟩,⟨(R Z719 u80 80),(R (R Z2642 u119 119) u123 123),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1248,Z3111,Z1248,Z1248⟩,⟨(R u107 Z1781 107),(R (R Z3925 u12 12) u32 32),(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩,⟨⟨(R Z403 u80 80),(R u107 Z2203 107),Z4153,(R Z403 u80 80)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2726 u55 55) u181 181),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3137 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1852,(R Z3959 u14 14),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z4040 u109 109),(R u65 Z127 65)⟩,⟨(R u107 Z547 107),Z2265,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z2909 u119 119) u128 128),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1499 u95 95),(R u63 Z3269 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z2044,(R Z4064 u126 126),(R u65 Z238 65)⟩,⟨(R Z614 u80 80),Z2525,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1182,Z2966,Z1182,Z1182⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3902 u8 8),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z333,(R u98 Z2145 98),(R Z4104 u109 109),Z333⟩,⟨(R Z723 u80 80),Z2647,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1280,(R (R Z3118 u123 123) u128 128),Z1280,Z1280⟩,⟨Z1795,(R Z3936 u12 12),Z1795,Z1795⟩⟩,⟨⟨(R u65 Z437 65),(R u107 Z2211 107),(R Z4157 u126 126),(R u65 Z437 65)⟩,⟨(R Z1044 u22 22),(R Z2748 u119 119),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1427,(R u127 Z3161 127),Z1427,Z1427⟩,⟨Z1888,(R Z4019 u32 32),Z1888,Z1888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1932 98),Z4026,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R u107 Z2220 107) u123 123),Z4162,(R u65 Z449 65)⟩,⟨(R u86 Z1058 86),Z2755,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z3199 u190 190),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z172,(R Z2007 u119 119),Z4048,Z172⟩,⟨Z593,(R (R Z2302 u47 47) u173 173),Z593,Z593⟩,⟨(R u86 Z1126 86),Z2946,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u86 Z1540 86),Z3632,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z282,(R Z2059 u112 112),(R Z4074 u32 32),Z282⟩,⟨Z650,Z2594,Z650,Z650⟩,⟨Z1217,(R u63 Z3023 63),Z1217,Z1217⟩,⟨(R u98 Z1735 98),(R Z3913 u8 8),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z2160 98),(R Z4113 u126 126),(R Z352 u79 79)⟩,⟨Z935,Z2690,Z935,Z935⟩,⟨(R (R Z1363 u31 31) u155 155),Z3124,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩,⟨(R u98 Z1836 98),(R (R Z3946 u14 14) u32 32),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1943 98),Z4031,(R u65 Z32 65)⟩,⟨Z486,(R u48 Z2235 48),(R Z4166 u126 126),Z486⟩,⟨Z1065,(R u86 Z2789 86),Z1065,Z1065⟩,⟨(R (R Z1470 u31 31) u157 157),(R u63 Z3237 63),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z194,Z2011,Z4053,Z194⟩,⟨Z600,(R (R (R Z2378 u109 109) u112 112) u126 126),Z600,Z600⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2958,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3774,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u86 Z289 86),Z2064,(R (R Z4078 u32 32) u126 126),(R u86 Z289 86)⟩,⟨(R (R Z668 u79 79) u109 109),Z2630,(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 Z1224 86),(R u63 Z3036 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z1746,(R (R Z3917 u8 8) u126 126),Z1746,Z1746⟩⟩,⟨⟨Z398,(R u107 Z2197 107),(R Z4130 u109 109),Z398⟩,⟨Z963,(R (R Z2699 u84 84) u114 114),Z963,Z963⟩,⟨Z1381,(R u63 Z3128 63),Z1381,Z1381⟩,⟨(R u98 Z1840 98),(R Z3956 u14 14),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1955,(R Z4035 u32 32),(R u65 Z118 65)⟩,⟨Z512,(R u107 Z2257 107),Z512,Z512⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2884 u55 55) u184 184),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R Z1495 u95 95),(R u63 Z3265 63),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z2040,Z4061,(R u65 Z232 65)⟩,⟨Z607,Z2488,Z607,Z607⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2962 u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3896 u8 8) u14 14),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z329,(R u107 Z2106 107),Z4096,Z329⟩,⟨(R Z720 u80 80),(R Z2644 u123 123),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1273,Z3112,Z1273,Z1273⟩,⟨(R u107 Z1789 107),(R Z3928 u12 12),(R u107 Z1789 107),(R u107 Z1789 107)⟩⟩,⟨⟨(R Z404 u80 80),(R u107 Z2205 107),Z4154,(R Z404 u80 80)⟩,⟨(R (R Z967 u81 81) u84 84),Z2732,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3138 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1866,(R (R Z3960 u14 14) u126 126),Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1983 u47 47) u55 55) u167 167),Z4044,(R u65 Z128 65)⟩,⟨(R u107 Z548 107),(R Z2275 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z2910 u119 119) u128 128),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1500,(R u63 (R u48 Z3270 48) 63),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z239 65),Z2047,(R Z4066 u32 32),(R u65 Z239 65)⟩,⟨(R Z616 u80 80),(R (R Z2537 u81 81) u114 114),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u86 Z1210 86),Z2994,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3903 u8 8) u32 32),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z2148 98),Z4108,(R Z347 u79 79)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2652,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3119 u123 123) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u98 Z1826 98),(R Z3937 u12 12),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z440 65),(R u107 Z2214 107),Z4158,(R u65 Z440 65)⟩,⟨(R u86 Z1051 86),(R Z2749 u119 119),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1430,(R u127 Z3163 127),Z1430,Z1430⟩,⟨Z1894,Z4020,Z1894,Z1894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1936 98),Z4028,(R u65 Z27 65)⟩,⟨(R u65 Z450 65),(R (R u107 Z2221 107) u123 123),Z4163,(R u65 Z450 65)⟩,⟨(R u86 Z1059 86),Z2761,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z3200 u190 190),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨Z185,(R Z2008 u119 119),(R Z4049 u126 126),Z185⟩,⟨Z594,Z2329,Z594,Z594⟩,⟨Z1129,Z2947,Z1129,Z1129⟩,⟨(R (R Z1549 u90 90) u126 126),Z3637,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩⟩,⟨⟨(R u86 Z283 86),(R Z2061 u112 112),(R Z4075 u32 32),(R u86 Z283 86)⟩,⟨Z652,(R (R Z2616 u55 55) u179 179),Z652,Z652⟩,⟨Z1218,(R u63 Z3025 63),Z1218,Z1218⟩,⟨(R u98 Z1736 98),(R Z3914 u8 8),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z386,(R u98 Z2161 98),(R Z4127 u109 109),Z386⟩,⟨Z960,(R (R Z2695 u84 84) u114 114),Z960,Z960⟩,⟨Z1369,(R u63 Z3125 63),Z1369,Z1369⟩,⟨(R u98 Z1837 98),(R Z3948 u14 14),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z1944 98),Z4032,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z498,(R u48 Z2240 48),(R Z4167 u126 126),Z498⟩,⟨Z1069,(R u86 Z2795 86),Z1069,Z1069⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63) u191 191),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z225 65),(R u48 Z2013 48),(R Z4055 u109 109),(R u65 Z225 65)⟩,⟨Z601,(R (R (R Z2379 u109 109) u112 112) u126 126),Z601,Z601⟩,⟨Z1161,(R Z2959 u123 123),Z1161,Z1161⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3823,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u86 Z293 86),(R Z2088 u43 43),Z4080,(R u86 Z293 86)⟩,⟨(R (R Z670 u79 79) u109 109),Z2636,(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1228,Z3074,Z1228,Z1228⟩,⟨(R u107 Z1777 107),(R (R Z3918 u12 12) u14 14),(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩,⟨⟨(R Z400 u80 80),(R u107 Z2200 107),(R Z4131 u109 109),(R Z400 u80 80)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2721 u55 55) u181 181),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3135 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1841 98),(R Z3957 u14 14),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1958,Z4037,(R u65 Z125 65)⟩,⟨Z541,(R u107 Z2258 107),Z541,Z541⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2906 u119 119) u128 128),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R Z1496 u95 95),(R u63 Z3266 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z2041,Z4062,(R u65 Z233 65)⟩,⟨(R Z612 u80 80),Z2499,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2964 u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3900 u8 8),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z330,(R Z2115 u109 109),Z4098,Z330⟩,⟨(R Z721 u80 80),(R (R Z2645 u119 119) u123 123),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1274,Z3113,Z1274,Z1274⟩,⟨(R u107 Z1790 107),(R (R Z3930 u12 12) u109 109),(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩,⟨⟨(R Z405 u80 80),(R u107 Z2207 107),Z4155,(R Z405 u80 80)⟩,⟨Z1023,Z2743,Z1023,Z1023⟩,⟨Z1394,(R u63 Z3139 63),Z1394,Z1394⟩,⟨Z1881,Z4017,Z1881,Z1881⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1984 u47 47) u55 55) u167 167),Z4045,(R u65 Z129 65)⟩,⟨(R u107 Z554 107),(R (R Z2297 u47 47) u173 173),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2911 u128 128),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u86 Z1528 86),(R u63 (R u48 Z3272 48) 63),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z244,Z2053,(R Z4067 u32 32),Z244⟩,⟨(R Z617 u80 80),(R (R Z2538 u81 81) u114 114),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u86 Z1211 86),(R (R (R Z3016 u90 90) u114 114) u126 126),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3905 u8 8),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z2151 98),Z4110,(R Z348 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2678,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 Z1827 98),(R (R Z3939 u12 12) u126 126),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u107 Z2217 107) u123 123),Z4159,(R u65 Z443 65)⟩,⟨(R u86 Z1052 86),(R Z2750 u119 119),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1439,(R u127 Z3165 127),Z1439,Z1439⟩,⟨(R Z1900 u109 109),Z4021,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1937 98),Z4029,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R (R u107 Z2222 107) u123 123),(R Z4164 u126 126),(R u65 Z452 65)⟩,⟨Z1063,Z2782,Z1063,Z1063⟩,⟨Z1447,(R Z3201 u190 190),Z1447,Z1447⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z2009 u119 119),(R Z4050 u32 32),(R (R Z190 u66 66) u84 84)⟩,⟨Z595,(R u48 Z2332 48),Z595,Z595⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2948,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1653 u80 80) u95 95),Z3697,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨(R u86 Z287 86),(R Z2062 u112 112),(R Z4076 u32 32),(R u86 Z287 86)⟩,⟨(R (R Z666 u79 79) u109 109),Z2623,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 Z1222 86),(R u63 Z3029 63),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u98 Z1739 98),(R Z3915 u8 8),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z391,(R u98 Z2163 98),(R Z4128 u109 109),Z391⟩,⟨Z961,(R (R Z2696 u84 84) u114 114),Z961,Z961⟩,⟨Z1370,(R u63 Z3126 63),Z1370,Z1370⟩,⟨(R u98 Z1838 98),(R Z3949 u14 14),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1948 98),(R Z4033 u126 126),(R u65 Z115 65)⟩,⟨(R (R Z509 u66 66) u90 90),(R u107 Z2252 107),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2880 u55 55) u184 184),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1473 u31 31) u157 157),(R u127 Z3255 127),(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R u65 Z227 65),(R u48 Z2016 48),Z4059,(R u65 Z227 65)⟩,⟨Z605,(R u127 (R u107 Z2425 107) 127),Z605,Z605⟩,⟨Z1167,(R Z2960 u123 123),Z1167,Z1167⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3866,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z300,(R u107 Z2093 107),Z4092,Z300⟩,⟨(R Z718 u80 80),(R (R Z2641 u119 119) u123 123),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1235,Z3079,Z1235,Z1235⟩,⟨(R u107 Z1780 107),(R Z3922 u12 12),(R u107 Z1780 107),(R u107 Z1780 107)⟩⟩,⟨⟨(R Z401 u80 80),(R u107 Z2201 107),(R (R Z4132 u109 109) u126 126),(R Z401 u80 80)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z2724 u55 55) u181 181),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3136 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1850,(R Z3958 u14 14),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1979 u47 47) u55 55) u167 167),Z4038,(R u65 Z126 65)⟩,⟨(R u107 Z542 107),(R u107 Z2259 107),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2907 u119 119) u128 128),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R Z1497 u95 95),(R u63 (R u48 Z3267 48) 63),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z2043,Z4063,(R u65 Z237 65)⟩,⟨(R Z613 u80 80),Z2512,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2965,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3901 u8 8),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z332,(R u34 Z2125 34),(R Z4102 u126 126),Z332⟩,⟨Z722,(R (R Z2646 u119 119) u123 123),Z722,Z722⟩,⟨Z1277,Z3117,Z1277,Z1277⟩,⟨(R u107 Z1792 107),(R Z3935 u12 12),(R u107 Z1792 107),(R u107 Z1792 107)⟩⟩,⟨⟨(R u1 Z424 1),(R u107 Z2209 107),Z4156,(R u1 Z424 1)⟩,⟨Z1038,(R Z2747 u119 119),Z1038,Z1038⟩,⟨Z1426,(R u63 Z3140 63),Z1426,Z1426⟩,⟨Z1882,Z4018,Z1882,Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1985,Z4046,(R u65 Z130 65)⟩,⟨(R u107 Z558 107),(R (R Z2299 u47 47) u173 173),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2912,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1529,Z3525,Z1529,Z1529⟩⟩,⟨⟨Z275,Z2056,(R (R Z4069 u32 32) u109 109),Z275⟩,⟨Z618,(R (R Z2539 u81 81) u114 114),Z618,Z618⟩,⟨(R u86 Z1212 86),(R (R (R Z3017 u90 90) u114 114) u126 126),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u98 Z1731 98),(R Z3906 u8 8),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z2154 98),Z4111,(R Z350 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2679,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z3121 u123 123),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 Z1828 98),(R Z3944 u14 14),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u107 Z2218 107),Z4160,(R u65 Z446 65)⟩,⟨(R u86 Z1053 86),(R Z2752 u119 119),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z3175 u109 109) u126 126),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z1903 u109 109),Z4022,(R Z1903 u109 109),(R Z1903 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
