import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2569631 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 127008023060679) (lf 3506479) (lf 141838208024582)) (node (lf 14161436819) (lf 16443449557) (lf 3391869) (lf 14161436819)) (node (lf 127005875298439) (lf 8781695141208057757862) (lf 127005875298439) (lf 127005875298439)) (node (lf 101717107957911) (lf 134156727894194) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 84122371432583) (lf 1663051) (lf 3547567) (lf 84122371432583)) (node (lf 118209782145159) (lf 136903762043093) (lf 117658213859356) (lf 118209782145159)) (node (lf 12550758539) (lf 15906463915) (lf 12550758539) (lf 12550758539)) (node (lf 12416639129) (lf 206716307144760) (lf 12416639129) (lf 12416639129))) (node (node (lf 112710479126669) (lf 183623811121166) (lf 3490135) (lf 112710479126669)) (node (lf 102814874558603) (lf 122060556353738) (lf 126456051843126) (lf 102814874558603)) (node (lf 35737416622125) (lf 16980484301) (lf 35737416622125) (lf 35737416622125)) (node (lf 103366643761306) (lf 8389369917) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7674638247921714299016) (lf 14430150867) (lf 3539303) (lf 7674638247921714299016)) (node (lf 106113677861009) (lf 139103053652125) (lf 106113677861009) (lf 106113677861009)) (node (lf 30240126951443) (lf 132507057660081) (lf 30240126951443) (lf 30240126951443)) (node (lf 175926223011888) (lf 3326211) (lf 175926223011888) (lf 175926223011888)))) (node (node (node (lf 9799024774) (lf 126458200129735) (lf 3424565) (lf 9799024774)) (node (lf 116558434312338) (lf 16443416725) (lf 95667175669776) (lf 116558434312338)) (node (lf 1908903) (lf 66528037642343) (lf 1908903) (lf 1908903)) (node (lf 101167352037526) (lf 68727597867123) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 2885804043) (lf 5436448781) (lf 3162443) (lf 2885804043)) (node (lf 963870385950048390) (lf 136903762043033) (lf 1523770) (lf 963870385950048390)) (node (lf 1433647) (lf 15235375275) (lf 1433647) (lf 1433647)) (node (lf 16711688377) (lf 136904835801273) (lf 16711688377) (lf 16711688377))) (node (node (lf 3154255887) (lf 925777) (lf 3408225) (lf 3154255887)) (node (lf 12550627467) (lf 122059885199514) (lf 105565599039546) (lf 12550627467)) (node (lf 62126769446929) (lf 16175194343) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738222026781) (lf 139104664395965) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1204243) (lf 14430134419) (lf 3457393) (lf 1204243)) (node (lf 19596214316) (lf 2883676) (lf 19596214316) (lf 19596214316)) (node (lf 133602945163411) (lf 1085498367650955440) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115490054304) (lf 3547567) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 13355786375) (lf 14027399367) (lf 3522871) (lf 13355786375)) (node (lf 47832446984211) (lf 188022327394326) (lf 126453501706256) (lf 47832446984211)) (node (lf 1908921) (lf 136905372803273) (lf 1908921) (lf 1908921)) (node (lf 31339772813337) (lf 136905641320661) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 11476770955) (lf 14832771277) (lf 3457359) (lf 11476770955)) (node (lf 88520954929289) (lf 14967087315) (lf 1966192) (lf 88520954929289)) (node (lf 1360113478899417102) (lf 129757540335786) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 3959840811) (lf 136904768684216) (lf 3959840811) (lf 3959840811))) (node (node (lf 96216999387271) (lf 132505178579089) (lf 3514795) (lf 96216999387271)) (node (lf 103914386186381) (lf 8389369933) (lf 136352327729216) (lf 103914386186381)) (node (lf 132504104607919) (lf 16040911023) (lf 132504104607919) (lf 132504104607919)) (node (lf 139100906021021) (lf 139104597278908) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 5570256915) (lf 1744981) (lf 3309941) (lf 5570256915)) (node (lf 11745419399) (lf 23757471843) (lf 11745419399) (lf 11745419399)) (node (lf 133053390676114) (lf 7852679219) (lf 133053390676114) (lf 133053390676114)) (node (lf 178126521466952) (lf 3227941) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 11208417415) (lf 14564335817) (lf 3440961) (lf 11208417415)) (node (lf 100615582834823) (lf 999917878962176198) (lf 105563317338136) (lf 100615582834823)) (node (lf 1342104577746755594) (lf 16040960203) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 66524816023577) (lf 138554908754132) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 11476885643) (lf 14832738445) (lf 3391829) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 14832722075) (lf 105564793733166) (lf 7969822186296669536392)) (node (lf 1071953480082866318) (lf 68727060930605) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 103916399583387) (lf 8389566573) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 114909770817679) (lf 1728595) (lf 3359079) (lf 114909770817679)) (node (lf 8117414155484147122316) (lf 14832803997) (lf 136353804124246) (lf 8117414155484147122316)) (node (lf 16174686353) (lf 1657386792527921200) (lf 16174686353) (lf 16174686353)) (node (lf 138551351550108) (lf 1949918) (lf 138551351550108) (lf 138551351550108))) (node (node (lf 12013723795) (lf 14564368595) (lf 3424633) (lf 12013723795)) (node (lf 15503515783) (lf 1612345848116068390) (lf 15503515783) (lf 15503515783)) (node (lf 1396146674501828646) (lf 134706483716275) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14228750536) (lf 3326251) (lf 14228750536) (lf 14228750536))))) (node (node (node (node (lf 1138823) (lf 118210990497927) (lf 3522863) (lf 1138823)) (node (lf 29139004497941) (lf 14564368533) (lf 3416479) (lf 29139004497941)) (node (lf 1450151) (lf 1071984270166769830) (lf 1450151) (lf 1450151)) (node (lf 100617327796375) (lf 134156727763122) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 110510650499207) (lf 181424519471114) (lf 3178821) (lf 110510650499207)) (node (lf 819738705199775878) (lf 119311441764505) (lf 131951865233436) (lf 819738705199775878)) (node (lf 102266259726474) (lf 16040878283) (lf 102266259726474) (lf 102266259726474)) (node (lf 16711622839) (lf 206716307046456) (lf 16711622839) (lf 16711622839))) (node (node (lf 112159850864778) (lf 183623408467982) (lf 3539287) (lf 112159850864778)) (node (lf 10537361547) (lf 122060556353690) (lf 131953610063926) (lf 10537361547)) (node (lf 35737416622097) (lf 139104396091597) (lf 35737416622097) (lf 35737416622097)) (node (lf 846779546229620890) (lf 14020088509751603462204) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7674638256168252850316) (lf 133605092925651) (lf 3244397) (lf 7674638256168252850316)) (node (lf 88521156264080) (lf 1135028616360984732) (lf 88521156264080) (lf 88521156264080)) (node (lf 11289920815357093109778) (lf 1085498367919587536) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 175926222979120) (lf 3350935) (lf 175926222979120) (lf 175926222979120)))) (node (node (node (lf 1543626759) (lf 117661167575174) (lf 3359031) (lf 1543626759)) (node (lf 116558702747794) (lf 1761367) (lf 100065222246416) (lf 116558702747794)) (node (lf 1515697) (lf 62129454243913) (lf 1515697) (lf 1515697)) (node (lf 100617260679318) (lf 68727597867093) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 5033287691) (lf 14027432139) (lf 3342667) (lf 5033287691)) (node (lf 1253401) (lf 136903762026649) (lf 1572928) (lf 1253401)) (node (lf 26941189349415) (lf 130857723248842) (lf 26941189349415) (lf 26941189349415)) (node (lf 136902151184537) (lf 136905574121688) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 3154239499) (lf 663569) (lf 3440993) (lf 3154239499)) (node (lf 10478164998020038606868) (lf 1810525) (lf 117660629778496) (lf 10478164998020038606868)) (node (lf 12953460911) (lf 16175194287) (lf 12953460911) (lf 12953460911)) (node (lf 68723839311901) (lf 139104127525053) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 3422724115) (lf 133605092909203) (lf 3482023) (lf 3422724115)) (node (lf 1368103) (lf 23623073872) (lf 1368103) (lf 1368103)) (node (lf 133603213598867) (lf 1990771) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115489988768) (lf 3522841) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 10134610055) (lf 14564270279) (lf 3522875) (lf 10134610055)) (node (lf 47832446984199) (lf 122610110882003) (lf 131951059927056) (lf 47832446984199)) (node (lf 1908873) (lf 16712081641) (lf 1908873) (lf 1908873)) (node (lf 35737953558553) (lf 139104664576213) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403045515) (lf 15906513101) (lf 3490127) (lf 10403045515)) (node (lf 119307817394327) (lf 14967087259) (lf 1982578) (lf 119307817394327)) (node (lf 1360113478899384334) (lf 130857051963562) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 11584825526706189451290) (lf 1024115) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 79174434898054) (lf 132505178546321) (lf 3539297) (lf 79174434898054)) (node (lf 121508719763613) (lf 6241755165) (lf 126458199326806) (lf 121508719763613)) (node (lf 132503030849681) (lf 62129722695729) (lf 132503030849681) (lf 132503030849681)) (node (lf 139101174472861) (lf 139104060407996) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013707411) (lf 6241820755) (lf 3342709) (lf 12013707411)) (node (lf 15503581351) (lf 16309346531) (lf 15503581351) (lf 15503581351)) (node (lf 7852171315) (lf 7718330419) (lf 7852171315) (lf 7852171315)) (node (lf 1679561) (lf 3326245) (lf 1679561) (lf 1679561)))) (node (node (node (lf 13355901063) (lf 15638077641) (lf 3473729) (lf 13355901063)) (node (lf 118207768879239) (lf 999917878962176150) (lf 126454038577176) (lf 118207768879239)) (node (lf 102816082649227) (lf 16040960171) (lf 102816082649227) (lf 102816082649227)) (node (lf 12953526455) (lf 138555110105300) (lf 12953526455) (lf 12953526455))) (node (node (lf 13624500363) (lf 15906480269) (lf 3359063) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 14967005387) (lf 131953073193006) (lf 7969822190145161576584)) (node (lf 1071953480082833550) (lf 1639371844329504812) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102816351084699) (lf 8389566557) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 97317584773261) (lf 47834460741651) (lf 3408231) (lf 97317584773261)) (node (lf 88521223381137) (lf 16980353229) (lf 138552827412566) (lf 88521223381137)) (node (lf 132504104607889) (lf 1657386792527724592) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 3162371) (lf 1581121) (lf 1581121))) (node (node (lf 14161207443) (lf 14832804051) (lf 3449251) (lf 14161207443)) (node (lf 100617059360903) (lf 1612345298024710182) (lf 100617059360903) (lf 100617059360903)) (node (lf 1396146674501828630) (lf 134706483585203) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1630279) (lf 3359023) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1204359) (lf 127007083520135) (lf 3309875) (lf 1204359)) (node (lf 46731190542357) (lf 16443482325) (lf 3383707) (lf 46731190542357)) (node (lf 1515687) (lf 1071983720075411622) (lf 1515687) (lf 1515687)) (node (lf 101167352135846) (lf 133605831098546) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10268844169) (lf 1679563) (lf 3293509) (lf 10268844169)) (node (lf 963853893275631750) (lf 136903762043081) (lf 1425454) (lf 963853893275631750)) (node (lf 4094009387) (lf 16040878251) (lf 4094009387) (lf 4094009387)) (node (lf 136901614297241) (lf 136905641238745) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112160656171146) (lf 1712209) (lf 3318163) (lf 112160656171146)) (node (lf 12550643867) (lf 122060556288154) (lf 136351656640566) (lf 12550643867)) (node (lf 62126769446959) (lf 138554573168844) (lf 62126769446959) (lf 62126769446959)) (node (lf 102816283967642) (lf 139104664527069) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638256168252850312) (lf 16309199059) (lf 3375473) (lf 7674638256168252850312)) (node (lf 105563922071704) (lf 1827031) (lf 105563922071704) (lf 105563922071704)) (node (lf 102816619585683) (lf 1085498367919587504) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557105825) (lf 3482023) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 10134560903) (lf 126457260597382) (lf 3424567) (lf 10134560903)) (node (lf 1237015) (lf 188022327492678) (lf 105562780467216) (lf 1237015)) (node (lf 1450121) (lf 16175145191) (lf 1450121) (lf 1450121)) (node (lf 1515577) (lf 13724936101522781667380) (lf 1515577) (lf 1515577))) (node (node (lf 5033517067) (lf 14832738507) (lf 3359055) (lf 5033517067)) (node (lf 1261038683667218452) (lf 136903761928345) (lf 1753174) (lf 1261038683667218452)) (node (lf 26941189316623) (lf 130857723248810) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711622809) (lf 136905574121656) (lf 16711622809) (lf 16711622809))) (node (node (lf 3154239495) (lf 7583965201) (lf 3473761) (lf 3154239495)) (node (lf 10478164998020038606860) (lf 8389369941) (lf 126456722931776) (lf 10478164998020038606860)) (node (lf 11879702673) (lf 1958119) (lf 11879702673) (lf 11879702673)) (node (lf 106115557187741) (lf 139104597410012) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 3422740499) (lf 16309182611) (lf 3506545) (lf 3422740499)) (node (lf 56628540203047) (lf 2883664) (lf 56628540203047) (lf 56628540203047)) (node (lf 102266796662930) (lf 7852679267) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115221553312) (lf 3522845) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208351879) (lf 15638012103) (lf 3350935) (lf 11208351879)) (node (lf 100615582834835) (lf 122610110881943) (lf 1245208) (lf 100615582834835)) (node (lf 1044936280432230536) (lf 16712016073) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 66524816023607) (lf 139104933028053) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 11476787339) (lf 14027432077) (lf 3293523) (lf 11476787339)) (node (lf 119307817394313) (lf 14832787659) (lf 2031736) (lf 119307817394313)) (node (lf 1360112928808026126) (lf 1941613) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 103916399648939) (lf 1024059) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 95667176464522) (lf 131955422757064) (lf 3309923) (lf 95667176464522)) (node (lf 8117288054694580748428) (lf 8389369885) (lf 131955757547606) (lf 8117288054694580748428)) (node (lf 12953460881) (lf 62129722499121) (lf 12953460881) (lf 12953460881)) (node (lf 105565801365660) (lf 1139544861982818492) (lf 105565801365660) (lf 105565801365660))) (node (node (lf 14161191059) (lf 7852433429) (lf 3252619) (lf 14161191059)) (node (lf 12282290311) (lf 16242229475) (lf 12282290311) (lf 12282290311)) (node (lf 7852204085) (lf 7718199347) (lf 7852204085) (lf 7852204085)) (node (lf 1745097) (lf 3162411) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13356032135) (lf 15638143177) (lf 3506497) (lf 13356032135)) (node (lf 118209782161559) (lf 999917878962077846) (lf 136349643374616) (lf 118209782161559)) (node (lf 12550791339) (lf 15906660555) (lf 12550791339) (lf 12550791339)) (node (lf 106115288719513) (lf 206716307144808) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 7453250302387237781643) (lf 183623811153990) (lf 3424599) (lf 7453250302387237781643)) (node (lf 1269787) (lf 14967005339) (lf 105565330604086) (lf 1269787)) (node (lf 1071952929991475342) (lf 16980517101) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103366643826858) (lf 8389566525) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 6493974569610265067656) (lf 1522279351851835410) (lf 3424615) (lf 6493974569610265067656)) (node (lf 106113677893785) (lf 14832738461) (lf 131956831289446) (lf 106113677893785)) (node (lf 1080969475564880016) (lf 1657386792259289136) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1441187618913452080) (lf 3227907) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 12013756563) (lf 16443416787) (lf 3539321) (lf 12013756563)) (node (lf 127005875364007) (lf 1071984270166999238) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146674501730326) (lf 133605898215603) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 5839069255) (lf 3440943) (lf 5839069255) (lf 5839069255))))) (node (node (node (node (lf 1204363) (lf 127008023044231) (lf 3326259) (lf 1204363)) (node (lf 86321931657363) (lf 14832803989) (lf 1179664) (lf 86321931657363)) (node (lf 1368201) (lf 1908841) (lf 1368201) (lf 1368201)) (node (lf 101167352135830) (lf 2007157) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13490135177) (lf 1663115) (lf 3342661) (lf 13490135177)) (node (lf 963870386017198226) (lf 119311441666201) (lf 1490998) (lf 963870386017198226)) (node (lf 7315234859) (lf 16040681643) (lf 7315234859) (lf 7315234859)) (node (lf 12953526425) (lf 136905641107641) (lf 12953526425) (lf 12953526425))) (node (node (lf 1171471) (lf 663625) (lf 3375457) (lf 1171471)) (node (lf 12550627475) (lf 120960373571738) (lf 138550679928886) (lf 12550627475)) (node (lf 62125695688721) (lf 1974511) (lf 62125695688721) (lf 62125695688721)) (node (lf 1548349) (lf 139104664527037) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252833928) (lf 16309215443) (lf 3441009) (lf 7674638256168252833928)) (node (lf 105563922071696) (lf 23623073872) (lf 105563922071696) (lf 105563922071696)) (node (lf 133603213631667) (lf 1085498367919390896) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3514795) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 11208302727) (lf 1646665) (lf 3506487) (lf 11208302727)) (node (lf 47832447000599) (lf 188022327492630) (lf 117657408552976) (lf 47832447000599)) (node (lf 1908913) (lf 16712016103) (lf 1908913) (lf 1908913)) (node (lf 35737953558581) (lf 139104933028083) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 9597722763) (lf 15906480331) (lf 3440975) (lf 9597722763)) (node (lf 119307280507029) (lf 977398781112287384) (lf 1884262) (lf 119307280507029)) (node (lf 1360113478899417126) (lf 130857723052202) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1531963) (lf 136905573990584) (lf 1531963) (lf 1531963))) (node (node (lf 96216999387275) (lf 7583965201) (lf 3490145) (lf 96216999387275)) (node (lf 121506840682651) (lf 6241820701) (lf 131954281152576) (lf 121506840682651)) (node (lf 16174686383) (lf 1958063) (lf 16174686383) (lf 16174686383)) (node (lf 139101174472891) (lf 139104597409980) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 5570224147) (lf 1089988771796639890) (lf 3539313) (lf 5570224147)) (node (lf 12282355879) (lf 1859683) (lf 12282355879) (lf 12282355879)) (node (lf 133053122240658) (lf 7852679251) (lf 133053122240658) (lf 133053122240658)) (node (lf 696397) (lf 3178789) (lf 696397) (lf 696397)))) (node (node (node (lf 13355835527) (lf 13490512009) (lf 3375425) (lf 13355835527)) (node (lf 118207768879251) (lf 119311441649815) (lf 100065759117336) (lf 118207768879251)) (node (lf 1400875) (lf 16040960227) (lf 1400875) (lf 1400875)) (node (lf 66524279136281) (lf 136355885498580) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13624270987) (lf 15906611405) (lf 3342675) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 14832787611) (lf 2064508) (lf 6789122479188201341064)) (node (lf 1071953480082866342) (lf 68727060930637) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 103916399648923) (lf 942139) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 95667176464518) (lf 114912656949392) (lf 3342691) (lf 95667176464518)) (node (lf 8117414157133615939732) (lf 16980353237) (lf 133055269191766) (lf 8117414157133615939732)) (node (lf 16174817457) (lf 1657386792527921232) (lf 16174817457) (lf 16174817457)) (node (lf 138551150198940) (lf 1958111) (lf 138551150198940) (lf 138551150198940))) (node (node (lf 10403111059) (lf 12544308438262509879316) (lf 3375481) (lf 10403111059)) (node (lf 15503646887) (lf 1612345848116297766) (lf 15503646887) (lf 15503646887)) (node (lf 93091568025198314593337364) (lf 134706483716307) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745101) (lf 3244331) (lf 1745101) (lf 1745101)))) (node (node (node (lf 7305658333200028598407) (lf 14564270217) (lf 3522881) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 999917328870719638) (lf 1277980) (lf 118209782145171)) (node (lf 11745452171) (lf 15906660523) (lf 11745452171) (lf 11745452171)) (node (lf 136902151184567) (lf 1693419988130267192) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 112710479093899) (lf 183623811153934) (lf 3473751) (lf 112710479093899)) (node (lf 10537361555) (lf 14966939803) (lf 117659958689846) (lf 10537361555)) (node (lf 1450033) (lf 16175177933) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 8389501021) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7674566190327676371080) (lf 1522279351986053138) (lf 3506535) (lf 7674566190327676371080)) (node (lf 106113677893777) (lf 16980353181) (lf 136354877866086) (lf 106113677893777)) (node (lf 1466419) (lf 132507057856721) (lf 1466419) (lf 1466419)) (node (lf 175926223011896) (lf 3293443) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 14161240211) (lf 14832836821) (lf 3187075) (lf 14161240211)) (node (lf 127005338427527) (lf 1071984270166999206) (lf 127005338427527) (lf 127005338427527)) (node (lf 1396146124410372118) (lf 134156727894226) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6912925767) (lf 3457327) (lf 6912925767) (lf 6912925767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e60a381490971 0x12e424481450919 0x1236124823c8913 0x116225cc21903f1) (w 0x11ec1fe4459890a 0x138e242841689c3 0x11e220fc3e9083d 0x139e20c84e588f6)) (q (w 0x119e23c847b08cd 0x7e2274c2f305f9 0x12141fd42a7854e 0x11e423d844a89d7) (w 0xe84276c2ed08f3 0x13c6184839c89df 0x11da279c48508ed 0x93c24344f588b2))) (q (q (w 0x4140c344f78962 0xfea27dc18b09f3 0x13cc20543fb89c6 0x13ce242846489c7) (w 0x4ba27ec11d0279 0x3ec0c444ff81da 0x13ac23245018132 0x14160a281e28a07)) (q (w 0x141e252811d0951 0x22284c09b0539 0x6540bc450b82d6 0x84410c829c8a1b) (w 0x144619e83628a1f 0xe0a289c2a90761 0xcf41954515871e 0x1466228844e8a2f)))) (q (q (q (w 0x1476175851b883a 0x10ca218c46b0861 0x11ae200843388a2 0x2fe05f80c30011) (w 0xfcc0f883e3084d 0xa8e15182a68187 0xa6207ec0fd026d 0x146c0f042a784ce)) (q (w 0x4cc1f283fe87c7 0x121420543f38836 0x102e27383a087ff 0x10f21f3c3e7081d) (w 0x121421d442788f6 0x100a21ec4770877 0x109c217440387d2 0x7e2217c2410522))) (q (q (w 0x10ec223451f85b6 0x120624184808a43 0xeba211c42303e1 0x3240e04523871e) (w 0x149e0e781be8a4b 0xcba294c11d026d 0x5440f3452b823a 0x14b61f981e082a3)) (q (w 0x111c242c4850859 0x14c61c783aa8a5f 0x1032299c34306cd 0x10bc256440d89c2) (w 0x12cc0b384a8885f 0x138625b83b3076a 0x14d604a8165030d 0x14de10c821d06d1))))) (q (q (q (q (w 0xd1229cc3e508d1 0x140c1ac453b8466 0x140e1b384b086b3 0x41f7847f07b5) (w 0xe2425a43db81d2 0x138c1d14389896e 0x65424e44e382fa 0xfa4209449d8326)) (q (w 0x104e0cb83a087d3 0xcca29ec0ed05f5 0x78a01bc035006e 0xcf4196453f832a) (w 0x10b6279842c8a83 0x4e21f2c3e50835 0xf9423444f3823a 0xe1c0e383d087cb))) (q (q (w 0x150e19e83cc88d3 0x147a2a2c1950955 0x151e160851f85ae 0xb221acc3590261) (w 0xe5a2a4c0c704d2 0xadc0e0454b8502 0xb2c1c383d08a9b 0x154606382c28a9f)) (q (w 0x9ba2a9c3970799 0xcd41e9455584fa 0x5e22acc1c70aaf 0x11fc214455b81da) (w 0x15760e783d08853 0x51425d81430925 0x10ec23244bb8252 0x15860cb84d08abf)))) (q (q (q (w 0x11722b1c2670591 0x9fc0fc445d88f6 0x1036206812e8acb 0xeba2b3c4f505ed) (w 0xb222b4c3ab0222 0x42c0f4456b844e 0x59c0c541eb83d6 0x15be0b381c48adb)) (q (w 0xf32061c0c301d1 0x84c10545718502 0x15d61f182e88ae7 0x11b22bbc24f05d9) (w 0x99c14d457988a2 0xb6c11282c48af7 0x142615185088afb 0x8e6118823900c1))) (q (q (w 0x15fe164822d0585 0x77a2c0c1670709 0xdec1cb45838396 0x102e20581de8b0b) (w 0xa442c3c52105d9 0x162e06e81e88b13 0x13b618484ed0745 0x113a2c6c3410655)) (q (w 0x89c199444f8af2 0xbb4297823c8af3 0x5ec1f384408a5f 0x163e124835687cf) (w 0xbfa2c8c1210add 0x91c1764593861a 0x165e0aa81ec8b2b 0x166607a81a10311)))))) (q (q (q (q (q (w 0xd5a2c5c1cd0b15 0x16622cdc2e9089e 0xb2c17445998132 0xd1407c85928b3b) (w 0x164e1bf839301f3 0xf622cfc08f0b11 0x11442204317862e 0x1146090850a8883)) (q (w 0x160a2d0c20d0531 0x10422d1c453083e 0x6c14d44118842 0x168c17445a58532) (w 0x16862d285a08b47 0xbaa2d3c24906b5 0x157c14645a98492 0x9240ff855f86ae))) (q (q (w 0x9242c3828c8b57 0x42c0c4458783fe 0xbfc08283b08b5b 0x3dc17f45af861e) (w 0xd341ec45b1861e 0xbfc00e820a8b67 0xc122dbc2fd0b6b 0xe3c1e645b98212)) (q (w 0x45c110832e8b77 0x16fe19283848b7b 0xb9a2e0c51f0b75 0x7c2290c2910a42) (w 0x89416041f1884a 0x170e1cd837e884b 0xd9a2e2c4790739 0xd1c1ec45c784a2)))) (q (q (q (w 0x172e16585a88b93 0xb9a2e6c2d70799 0x7fc24645cf8596 0x174e0da81228ba3) (w 0x7e22eac0790011 0x66420545d7844a 0x176e0c981e28bb3 0x17760c380190309)) (q (w 0x158a2efc0730115 0xf7c000456385ca 0xf861f0800087bf 0x3a2000c3dd0001) (w 0xfc407443dd87de 0x5de204817681d3 0x9de241843904ed 0xfaa0bbc47b02ed))) (q (q (w 0x10841f643eb8842 0xfbe23f83f487db 0x3a2000c4750001 0x111421a40e988ea) (w 0xf7e22283de87e3 0xfe20f8c44503e1 0x105420343f5882a 0xf8620a83e087f3)) (q (w 0x13ea203c27d0b09 0x107c0f0440980f6 0xf961f2835a882b 0x10f4147442183c2) (w 0x9f41c244358742 0xd241ec44398702 0x11161f08456887b 0x115e0f184e70745))))) (q (q (q (q (w 0xd9c1b1813f060e 0x11d60e783d286c7 0xf4221ac08f0869 0x23c147447b84fa) (w 0x120e00a800888ff 0xe8221ac1970869 0x107c23b81df08d2 0x22234c4430876)) (q (w 0xcdc06145858136 0xe541e640c38672 0x102604084088bc3 0x15c22f1c51905d9) (w 0x118c19d457184fe 0xd9c10d83648677 0x13a61a684e888c7 0xd342f2c2f30655))) (q (q (w 0xe8c0ba838c8bcf 0xe4c131837e82eb 0x5d60ba839c84c7 0xf822f4c0f70311) (w 0x90411e802b0016 0x1bc12e84370bd7 0xcaa037c28d0522 0x88a12ec33f044a)) (q (w 0x10de120823d0056 0x14422f6c24905d9 0x17be1838511868e 0x77c2f8c51b05d1) (w 0x15ae064856a8be7 0x17d606482270589 0x17de0648227058d 0x17e621b85eb0855)))) (q (q (q (w 0x2e22fdc1a1030d 0xdbc14745fd8bbe 0xc1410a82fe8bff 0x180e0e781c08c03) (w 0x73c302c33d07a5 0x18260e485748c0f 0x11b2305c2d505d1 0xd5e1ab860d8bc6)) (q (w 0x1442307c16f0389 0x702308c219043a 0x9ba060c1210182 0xa32309c2c500fe) (w 0xd14195461584b2 0x18660b381848c2f 0xb6616e82d903f1 0x108a30dc2370689))) (q (q (w 0x10a621b84238852 0x79a216c42d06b5 0x56c1b3461d833e 0x187e1e581c082b7) (w 0xa8615282a103f1 0x16da310c2cd05cd 0x7e217ec2fd0426 0x12e2155c2ad0556)) (q (w 0xec225cc27f0462 0xb02311c3650216 0x6b41d846138c26 0x189e1a081f88c4b) (w 0x1632314c1ab0761 0x6e4198458d844a 0x8942be834107a6 0x18b617283d88c57))))))) (q (q (q (q (q (q (w 0x6f40e0807d02dd 0x18c618d83c70c5f 0x18ae2c683d70c55 0xf64319c34d05e9) (w 0xf8421546358c56 0x18de0b2818a87c3 0x18e618781a30761 0xcf41a383130c45)) (q (w 0x18ee00d85728c47 0xb0231ec26d0709 0x16ea31fc237045e 0x18fc150464185b6) (w 0x7e231fc26705ca 0x59c0df42318462 0x10ac0f784368c87 0xa8431f8640886f))) (q (q (w 0x96c1f082228c7f 0xa34015800b03de 0x10ec246824100de 0xb9c2908447090a) (w 0xe3c2b4400b8492 0x5860b081768057 0x7e20bbc33f03f1 0x17840fc43e1872a)) (q (w 0x113c1ad45218a3e 0x11e623c82e88bc3 0x7e2320c0c90b21 0x15c619e86110ae2) (w 0x11c2308c16b0389 0x1714176464583e2 0x7dc1a185528b8b 0x154e18786248687)))) (q (q (q (w 0x15dc312c44f06b9 0x2041374647849e 0x192e14083988c93 0x93e12785e10aed) (w 0x222bbc62505d9 0x7022f0c01900f6 0xb542d1464d8242 0x72c16a85748b47)) (q (w 0x13160cc84c48c9f 0x22328c11d0389 0x47c09c46538072 0x6642f9404f809e) (w 0x14ce12885328cab 0xdfa32bc0c50381 0xcca32cc28104f2 0xbcc32c465b85ea))) (q (q (w 0x5d632281748cbb 0x19160aa81a703d9 0x115e0a2830908ad 0x13d61d184f505f1) (w 0x112c1dc84e509e1 0x166e18482e70b36 0x7e22f2c3450bc9 0xd3432e82fd043a)) (q (w 0x3cc09b465d85e6 0x70403e81bc8cbf 0x58c1da838c8cc3 0x10160b9840508e2) (w 0x4c2238c51f0585 0x199608b86638806 0xb0a115c22b04ad 0x8c2333c1f904fe))))) (q (q (q (q (w 0x8c616482c504f6 0x83213dc16d0709 0x83614f829b0426 0x99c1c2466984d2) (w 0xf6e09283da8cd7 0x199a13dc26704f5 0x48c19946678afe 0xf761f783dc8cdb)) (q (w 0x4ba1f7c1450bb5 0xffc0bc43fb87f6 0xd1c33645db882e 0xe661e483988cdf) (w 0x19c600a80170609 0xa7c14d82010ccd 0x199633284528403 0x7d416b847b08e1))) (q (q (w 0x5de29b817685af 0xf3c15a81b50661 0xf2c2a64471879a 0xccc1eb82c488f7) (w 0xc6415d83d88a9b 0xf440db854c8ce7 0xac41e8447b88f6 0x11ec18d81b507b2)) (q (w 0x2040b684710ce6 0x11c61c7838106fe 0x8be196822f0665 0x13321acc14506b1) (w 0xd661ac84cb0b56 0x11ee03080470962 0x1240ff824b085d 0x124e26a849309ba)))) (q (q (q (w 0xd642a6c049090d 0x15400f808d0926 0x8ec252820908f6 0xf641958293066a) (w 0x19640fc830704b2 0x43c089810906fe 0x8e41624209843a 0x90211cc0470a9a)) (q (w 0x132c266847b83fe 0x1214098814506aa 0xba422984470806 0x158c16282cb06b2) (w 0x43c11c830704b2 0x196410e81f90226 0x9241ae423986fe 0x12c411c84a486ab))) (q (q (w 0x79c112820907ae 0x4840dd8451036a 0x7e41d48117023a 0x8740b6810f0cb2) (w 0x8261c0837f0102 0x12c411cc24906ad 0x8241128331066a 0xc1c10e865903f2)) (q (w 0xd5e0d682ae8413 0x29c00f435983e6 0x10fc2188243008e 0x7e25681ff051a) (w 0x126c04783e708fd 0x7c053c4d30982 0x8841138009020a 0x2040c6825902be)))))) (q (q (q (q (q (w 0x90e2ad84a4803f 0x2c31082d10851 0x90c26184c70492 0x10ec2088431088e) (w 0x7fc1468443087e 0x9242f1840e87cf 0xf9c25f84d50486 0x7c30b834f014e)) (q (w 0x83c10982ad043e 0xdac133835906ae 0x196412c815f08e2 0xdfc10483ad031a) (w 0xc3c17e401f8702 0xdfc2d9834d0526 0xcac1198254814f 0x8641bf83d70576))) (q (q (w 0xcc40dd816c8413 0x95411282330462 0xe041bf82190102 0x7e053801f0412) (w 0xc5429b810b0759 0x7c1a3825d03f2 0x12b200fc5690cb2 0xd1419640a783fe)) (q (w 0x10b42464209845e 0xccc1968221066a 0xcc241420f8492 0x1984019c139026e) (w 0xa141cb42318382 0x62a121c3d3079e 0xe6a0c5c0fb0132 0x4da149c3810872)))) (q (q (q (w 0x11e41d042bb8696 0xd66300820a86af 0x4da1cdc2f305fd 0xbda1f3c10b020a) (w 0xcf41b2442988b2 0x10c6135820c885b 0xc0a21fc24b05d9 0xe3c1e74479869a)) (q (w 0x120e1a784fc88ff 0x7b2246c11d0665 0x47415d44938352 0xa6c2d280a28577) (w 0x12fe0ec81c08937 0x952263c5db03b9 0xd7e119821b06be 0xf5c00980190275))) (q (q (w 0x132e0c481850baa 0xbd227ec51f07a5 0x74432b455b86f2 0x17560e781e68b57) (w 0x14e40f0855906b5 0xbb4229844d083e 0x185e1a383668ab3 0x125232bc1a90ba9)) (q (w 0x55c2ea46618b3e 0x19d619e83ce8ce7 0xc4428f83a50a85 0xf8c17643a58c46) (w 0x86412284fd038e 0x4fc0ab83610956 0x188c1a3842d0a22 0x94c0fc4361874a))))) (q (q (q (q (w 0xf8e06282c2874b 0x3cc0b680070cd9 0xd341c2845101ee 0x1c337462385e6) (w 0xbfc07b80f302da 0xccc2f28451061a 0x8022f2c2f3069a 0x1804100c20b05ca)) (q (w 0xbcc1a6812301e6 0x20403e80790076 0x13840b6466d800a 0x7e4132837f0726) (w 0x19b40048205044a 0x1982336c03b05e6 0xdfc14480b90492 0x8940fc865d04ca))) (q (q (w 0x12c425681fb05e6 0x6c2db830d0222 0x129c10382050022 0xd3433681670a16) (w 0x22144c03b05e6 0x2232ec20704d6 0x10e42eb820504da 0xbcc01d8289070a)) (q (w 0x175e11380088513 0x11ac099466184da 0x12ac0a2820e8cdb 0x40c07984a503ce) (w 0xcf41e384b1020a 0x1804330837f0b86 0xcb40fd81f5040a 0x83e179834d0512)))) (q (q (q (w 0x1403e80790401 0x80407c80088403 0x89c132837f0726 0x83c0fc8439065a) (w 0xbcc1a68289045e 0x10e413185e481f3 0x170a100c2f303ee 0x81c32e82010c4e)) (q (w 0x80607c85e705e6 0x81e0fb82650b25 0x184243824d0abd 0x12c42e1810f04b2) (w 0x97411d82330682 0x19c4008820703f2 0x12b42db820b060e 0x3e42f3833503f6))) (q (q (w 0x802008c2f3069a 0xccc00885630072 0x46179834d01f2 0x4bc2a6813f00c1) (w 0x92c1204201826a 0x81e03084870a9a 0x81a107c3b5096d 0x80420084330206)) (q (w 0xdc08f8031094a 0x3e4199811703f6 0x180407582170422 0x85e179834d0022) (w 0x170c03e83c5058d 0x24136837f070a 0x440fa8205042e 0x4617980f90bce)))))))) (q (q (q (q (q (q (q (w 0xd3407cc2130b5d 0x16da10bc01105e6 0x197410b8263861e 0x85e00882f3069a) (w 0xc3c17f801d0c45 0x89400882f3069a 0xe441a681f9045e 0x12a2132c2f30022)) (q (w 0x994102850b076a 0x12dc1798217070a 0x241028262842f 0xdfc1c0865d0102) (w 0x44179834d042e 0xd342d88470840b 0x16c4008421785e6 0x7e2131c2f3069a))) (q (q (w 0x5b4228822f01f2 0xc179834d0722 0x4410b8205000e 0xbcc131801f04c6) (w 0x11ac10040f98022 0x12940818107040e 0x45c08f80310a76 0x1984199420181d6)) (q (w 0x85c1028003069a 0xbcc07c83850022 0xdc0fd8200840f 0xc3c17f803b0bce) (w 0x4410b8205040e 0x16ba100c34d05e6 0x80419f81f90a6e 0x179c18782ff0206)))) (q (q (q (w 0x3e421c82070076 0xd340088217040a 0xd342dc401185e6 0x4407cc4e905e6) (w 0x80616583d28023 0xec2102c20f0951 0x8542d04207833e 0xd3c1ec42158532)) (q (w 0x98e01a8136842f 0x6240c2807902e1 0x98e131813a84cb 0x92c09885bd047d) (w 0x9b625284870a9a 0x12bc144c0110965 0xeb414081768533 0x42409d41778762))) (q (q (w 0x7fc2c44381821e 0xb9c1df835a878f 0x121422384650873 0xefe1df82e688a3) (w 0x88c08c83f50855 0x100c09883b5005a 0xcdc19c83bf08a6 0x108c111433786b6)) (q (w 0x1884173802d05a2 0x11b420185190262 0x9040fe833708de 0xb61248451047e) (w 0x7de0f981f7055d 0xa9a111c2850731 0xd1c12e423f85ca 0xa9e1a7852a84bb))))) (q (q (q (q (w 0x101219bc3930b99 0xd4432f439986e2 0xfd61a3842c877f 0x15602a800300ad) (w 0x18d202bc2db0c55 0x124120440585b6 0x16d2211c1ff0496 0xbe2215c4e905e6)) (q (w 0x4c0c4442d83fe 0xcac01d812288a3 0xeb425a403b865a 0xc12196c3070612) (w 0x474118435986b2 0x9f613e829a88db 0x112051c0770145 0x1dc0df44e98476))) (q (q (w 0x157e06280e28a57 0x61a2c9c33d0485 0xc7c1b245a1813a 0x16d608186188b63) (w 0x16de08e834f0461 0xb122dcc2670b49 0x140400445bd818a 0x14409e45018a6a)) (q (w 0xcbc31983308b9b 0x179e0b381bc8bcb 0x188e0c380770389 0x59c30c8019030d) (w 0xa7c10985648c4f 0x9fc1d742138536 0x8dc2f2429b872a 0x18ae15c85e48acb)))) (q (q (q (w 0xec200ac01508a1 0x4f2228c21b0432 0x594311413d81f6 0x120c1a780368c47) (w 0x18d60a384868c67 0x13c232ec1210011 0x3dc1ac44f18ace 0xb8c19482c686b3)) (q (w 0xabc03d81f3070a 0xa560598295014a 0x484171c5e10b7d 0xa04325829507b2) (w 0x73c0e68207075a 0x6e40c3810901ea 0xa060cd810303da 0xb8c14ac3b30965))) (q (q (w 0xb8e0c384b70242 0xe0c184838709e1 0x16441b285e10962 0x12cc14982ef063e) (w 0xa0425a82e30766 0x40c07581cf096e 0x61c07b84af0212 0x22140c1b90336)) (q (w 0x71403b82938192 0x3d40cd81870502 0x1382140c19b030a 0xefa140c281039e) (w 0xdc02942e38296 0xce0638032806f 0xbec0198563014d 0x16401b82ef063a)))))) (q (q (q (q (q (w 0xf9c07580f103da 0x129428382bb0272 0x442578365035e 0x7fc17d403782ae) (w 0x16600884af05de 0xe2c037c1ff00dd 0x16400f84b5014f 0xdc076862d095a)) (q (w 0xe1c2598011095e 0xd9419a83c30766 0x55c14084a7038e 0x111c22c843b090a) (w 0x91417584490902 0x127c0e784b705aa 0x29c1ce4037839a 0x12bc1d9862d095a))) (q (q (w 0xc1c189830d096a 0x121421d84e5006e 0x91417584470896 0x127c0e784b705aa) (w 0x92c0374037839a 0x65c24a80e1090e 0x13941e183a30716 0x112c242843b0902)) (q (w 0x12b417484470892 0x12d41d984af0c5a 0xc4c186833503da 0xda41b383070222) (w 0xa0425381c7006e 0x127c0e784b705aa 0xde1a38157039a 0x7ec0ff823f0959)))) (q (q (q (w 0x1661d8830705f2 0xbbc061830b05ed 0x6dc065866b0106 0xa9424a8667017a) (w 0x1bc25682670552 0x582041c4b3038e 0x3a400080850322 0x165c07083f7092a)) (q (w 0xa42a6804d0232 0x60d78133025e 0x9dc065807104bd 0x125422a808507e2) (w 0xbe407082f103fe 0xd4c249848705ee 0x20c000813f028e 0x9241eb83b90672))) (q (q (w 0xfb4201844b0892 0x16421d848508a6 0x16a422384590352 0x12cc1a784a501da) (w 0xb5401b84b10766 0x12dc0e381cd093e 0x614084a7039e 0x8e41e183870659)) (q (w 0x112424081a90002 0xdc25881c70b52 0x127c0e784b705aa 0x166c25a4001839a) (w 0x12dc16a82490002 0x12c40e6849f039e 0x7fc0054001806e 0xb541d9862d095a))))) (q (q (q (q (w 0x73424f81cf096e 0x12bc00080370962 0xde1d982888003 0x60e784b70002) (w 0x1661d6864b0761 0x138a038c11d05c5 0x772041c197011e 0x3bc0c4408587e6)) (q (w 0xc4c1fa40a78342 0xd1c2a040c382ae 0x5861c783ac8197 0x6f20c8c25103f1) (w 0x84c161423f839e 0x97e17282670afe 0x4cc097802907b5 0xa061fd81dc84ef))) (q (q (w 0xaee1cf836d05ed 0xd12171c14503c1 0xfe4239430b8476 0x12ec24484ce8673) (w 0x18c086805e868b 0xd1c19e815a80c7 0x56e16681f0821b 0x7720f8c19903bd)) (q (w 0x16aa166c3a309ce 0xa408c4353823a 0x56a1b6c12f0266 0x2640c4415b85a2) (w 0xdac13242d18202 0xe061c082fe873b 0x146420d85390871 0x178c20e439f883a)))) (q (q (q (w 0xf6e09085248773 0x180418286710415 0x3a6074833a860b 0x80219dc30d07e9) (w 0xd6c100c2eb066a 0x106c20e85390a32 0x15a41a082aa87e3 0xfe61c783d087ef)) (q (w 0x13f221cc24909d9 0x8dc0fc444988c6 0x1702239c3670a6e 0x122615682ab0682) (w 0x1432249c2f308e1 0xcdc0c8440d881a 0xcf41a3836708c6 0x12ee19e86168323))) (q (q (w 0xe92239c27f08e5 0x98c265425184a2 0x97612e852084c7 0x5821d2c0950011) (w 0x147c1e844cb821e 0x139e165854289c7 0x184a1dcc2490771 0xd92278c3950632)) (q (w 0x6540ef417782ee 0x47432f84c08a4b 0x11b2260c24b08f6 0x11b60ca81df038e) (w 0x107c24284c10956 0x11c21f8453088e 0x14fa260c4f3096a 0x146421f44f38286))))))) (q (q (q (q (q (q (w 0x13cc255443f883a 0x14fe2538537887e 0x130626084a5096a 0x70422981c70829) (w 0x4fc125811d05da 0x78a2a0c4bd018a 0x15042558195087e 0x14fc2524541827e)) (q (w 0x39c26084b50a82 0x11ec01b84ae8983 0x92c1768447090a 0x4e408d85008a7f) (w 0x14fc023854d094a 0x13840c24501896e 0x1406280853f8206 0x121a2a0c4870982))) (q (q (w 0x13062a081a10982 0x168a2a0c1d9037d 0x12dc253849f032a 0x130406d84ab096a) (w 0x15fe32e81c48acf 0x16640ec864d0011 0x12fa2f0c5350b7f 0x166400446018242)) (q (w 0x6ec080865a8c27 0x189c04c81870312 0x178406482bf0012 0x178606d81018a6a) (w 0x127a2b3c4c10ace 0x12ac0c686178b46 0x36c2b3864d896e 0x26414944c18982)))) (q (q (q (w 0x782149c535030e 0xc4c1b4439f873e 0x10ec30a82c68acf 0xbb429784470442) (w 0x31412581ff0c2b 0x36c2438037095e 0xe442ef465b896e 0x6f232fc3af0172)) (q (w 0x7fc29e466183b2 0x2c19f84b08cdf 0xcbc1bc83af0556 0x19c61b581bb0666) (w 0x63c0a0822901d1 0x33417585a90786 0x1464240858303c2 0x117c22d841f07da))) (q (q (w 0x141c07682fb08c2 0xe0c17783870cc2 0x12bc0ff8671070a 0xb5405e81af006e) (w 0xa5425b849f0396 0x33625b82bf057a 0x196c26084a7035a 0x50608e84be81d3)) (q (w 0xec2114c11d0b99 0xaac0fc82bd862a 0xdec163822505f7 0x2c258437b8722) (w 0x15041bd83ad0626 0x12bc0ff83b30966 0x3a432d84c1006e 0x2411484a486f7))))) (q (q (q (q (w 0x18040b580eb01da 0xdc2598179095e 0x160c073841707fe 0x15040af83b3093e) (w 0x3a432d837b031a 0x5e616a849e81d3 0x196c0bc80e9094d 0x7f4123858881d3)) (q (w 0x3a607484b683fb 0xa4a114c0990011 0xb4417a4247834a 0x32415f83330012) (w 0x14d412381670376 0x69429a85bf034a 0x12ac260865b01d2 0x7040f2813881d3))) (q (q (w 0x5460d3815083cb 0x8840de867103c9 0x8f402384a50a0e 0x111c242847b0846) (w 0x12cc12581ff05d6 0x121c01b83b3095e 0x6ac25b800102f2 0x6ae07080dd035e)) (q (w 0x166c25281510961 0x111c242824b0846 0x121c01b84af05d2 0x12dc00084b502f2) (w 0x54607080dd0356 0x4840e240e981d2 0x6ae187830282f3 0xb7416c82ab0579)))) (q (q (q (w 0x110414841e581ce 0x8f60ff817f081e 0x2c11b813f0a05 0x197c25c82ab0c9e) (w 0x84076823d011a 0x12fc30080090a0e 0x12cc25781ff02d6 0x33424f83b3006e)) (q (w 0xb2c0d781e501b6 0x12ac25b815f01d2 0x11b42524021894e 0x78c2438537027e) (w 0x114c24f841f01b6 0x12d40ca82e90b46 0x12dc25584a70042 0x6fa010c0e90596))) (q (q (w 0x12da066c0d3019e 0xacc2a040cf8766 0x860748021019a 0x1294229841f08d9) (w 0x42c25a853705d2 0xb2c06d8487035a 0x12ac25386170956 0x3a4010818d096e)) (q (w 0x8428084868043 0x33601081a101b6 0x33407385e10041 0x860a880cd0c9a) (w 0xeb413f821d055d 0xc540fc40cd875e 0x3a60ac836881a7 0x131424b41518626)))))) (q (q (q (q (q (w 0x158424c41e5893a 0x23c24a4237893a 0x3641a08042847b 0xf4c0b78007010e) (w 0x1e405c424787f2 0x148c1ca816f0bbe 0x9fe01281ad0ad2 0xba2149c429088d)) (q (w 0x139428c83a10a9e 0x12c2168c419083a 0xb2c1ab437b867a 0xf3c1e983c3870e) (w 0x31412381be87db 0x91e07382df03a2 0x78420d85390b4d 0xacc0df440f828a))) (q (q (w 0x5641b2441b87a6 0x17b21b2c3d70626 0xee40f044238a32 0x1562220c1450853) (w 0x147c22dc1450492 0x9fc1b082ad0962 0xd6a13fc4a501b6 0x12c40a282490c1a)) (q (w 0x120619a836108db 0x125e1b084410961 0x9fc240841b038e 0xf5c01082470956) (w 0xc841634247894a 0x6fc1e9840704ff 0xb7c0e880c507a2 0x116c25843218b56)))) (q (q (q (w 0x9241f88504880f 0x129c0ca84b1028a 0xfc41e5840687e3 0x9140744499896a) (w 0x14641d182ed060e 0x77c20c841d09ca 0x126224ec3d7032a 0x17c224cc4a5067a)) (q (w 0x65420381df0596 0x15d41658558897f 0x12fc26181450492 0xfc625a83f1038e) (w 0x6541f681c70939 0x12641f884b5094e 0xc8407384ab094a 0x91e1eb8021048e))) (q (q (w 0xfe41e9855504fd 0xb7c0e880c507a2 0x5142d3427f8b56 0x14d4064861287db) (w 0x7042cc865c87e3 0xebc18a83e08933 0x130615583e18762 0xbea261c1a50682)) (q (w 0xf3c16d8285034a 0x89c197428587a6 0x6dc2ee800885f7 0xf5c17d44c58192) (w 0x11041b284b08a03 0x12942618285038e 0xd961ed8008850b 0x9fc07382850955))))) (q (q (q (q (w 0xa2c12381a50a6a 0x1262142c3d70042 0xf1a145c53507e2 0x3dc03084af048a) (w 0x2401880350206 0x61c0e2808d0162 0x14d40b386190c4e 0xbd42eb83328063)) (q (w 0xf5c0c4859901ee 0x101a01ac1b50a6a 0x2428083cb067a 0x840da80350132) (w 0x15fa01ac53507ae 0x131401880350bba 0x12ac29a84a50516 0x84142832101ce))) (q (q (w 0x91c0d0824707ae 0xfb422785a88063 0x91e0a284aa806b 0xa1612486250b51) (w 0xa2e2d4851b0a09 0xc41e3c2e50959 0xfc61d984d68063 0x101e19e83d70891)) (q (w 0x15b2224c4530b9d 0x103c258444f89f2 0x16ec1b081c7066a 0xb7c1db84b307f2) (w 0x129410284a901ce 0x19b423d44998062 0xd8425844c381da 0xbbc3374503828a)))) (q (q (q (w 0x11642498471095e 0x7841db84170966 0x129c24f81c90a06 0x36c25282050952) (w 0x126601884ad0932 0x12d4243843f09e5 0x126425284a7087f 0x146427382e889e7)) (q (w 0x12dc20e8387097e 0x6542d181df0816 0x12d425384a90392 0x126427980db093e) (w 0x12662558031094a 0xec4291810904c9 0x139e01884a8897f 0x191a279c3130761))) (q (q (w 0x12c228dc161060e 0xb7c1c7851b0a86 0x39c24385030966 0x139c0d2820f076e) (w 0x125a24cc4a50932 0x126406d849f0392 0x125e25284e7041e 0x100c242833d04d9)) (q (w 0x156422984470962 0x83c12582df05da 0x12a407383d7090e 0x9142f740e78062) (w 0x165417684b102ea 0xb3c272851908b6 0x106420e82cb05a6 0x7842ba84b7076e))))))))) (q (q (q (q (q (q (q (q (w 0x127c25a81c9076a 0x125c25480e701b6 0x7e2073c031094a 0x6442594175866e) (w 0x12c41da84b7076e 0x4fc0a28143090e 0xc425284a901ce 0x39e24485228063)) (q (w 0x8aa018c0310955 0xcf419784bb08c6 0x6340c4419187ae 0xb3e09981e301d6) (w 0xaaa018c2e50061 0xeec20542d38082 0x8d4069432f8782 0x43c1c8806500ba))) (q (q (w 0x18a069c3b1075e 0xaac2e0823b0466 0x177a119c523055a 0x2ee05d80b70506) (w 0x147211ac3bd06ad 0x3c05d423b85aa 0x3e04c85dd0312 0x58205dc1a50981)) (q (w 0x61c0c481710212 0x2401f80d5015e 0xb840d284bf0b32 0x62408380b6807f) (w 0x69401f8087012a 0xfe05d8599017e 0x14ca057c2d103c5 0x6842f440bb87ae)))) (q (q (q (w 0x3e007836481ab 0x2ec19e846302e9 0xf5c179835882e3 0x44408282fe82eb) (w 0x72c1cf428387ae 0x1464310806e85a3 0xff420084270866 0x3140e08117025e)) (q (w 0xecc12482d1093e 0xb8625b8037095e 0xc4c0bbc1ad02ed 0xb8425883d702b2) (w 0x153401b84af01da 0x12b425484a7096e 0x12bc076840c85c3 0x7040af8117006e))) (q (q (w 0x193c24f80c5037e 0x12a425384b7096a 0xc1c07442e185c2 0x121c258845d05f2) (w 0x914125824907fa 0x3b40ff84c30266 0x129c25b8037095e 0x129417083d7095a)) (q (w 0xb861eb830481d3 0xbfe159848107a5 0x2be25a8195015d 0x5bc0398079016d) (w 0x6fc0d680250466 0x12942a680af05fe 0xfb2182c031008e 0x92428c84650402))))) (q (q (q (q (w 0x4c4258840109d6 0xbfc0e0811706c2 0x129c18284a7015e 0xfdc23f40af894a) (w 0x2bc2544131871e 0x59430940af81d2 0x127c06080c5037e 0x3a060c4b70c9e)) (q (w 0x3e0d2853504fe 0x4842fd80990749 0x11b2074c5e702ce 0x3a41218335067a) (w 0xc425280c1001e 0x3e17280af0952 0x7fc17c830702ed 0xf5c00884af01da))) (q (q (w 0x3060d684f2815f 0x5de1eb833f0b8d 0x3060bb82ab0181 0x1be242843b00dd) (w 0x11dc17383bb0741 0x7e4138806f088e 0xc1c1b4824504a6 0x12bc0ff80ed09ea)) (q (w 0x12d40ca83b3006e 0xf5c25b80c10403 0x121c0bb84a7095a 0x12940a284b10286) (w 0x94c27e4271827e 0x121c13884bb067a 0x50c0a2813f0962 0x10b2138c4a5001e)))) (q (q (q (w 0x6541d1427f81da 0xcf410d84fc85cf 0xa5217fc3f50976 0x9c425484b701d2) (w 0x140c0748592860b 0xc140a284a90962 0xb9400784a504e2 0x17416980d2801f)) (q (w 0x11c2a681ad004a 0x127c25984af0986 0x92416883b3006e 0xc2414c40d3896e) (w 0x3a60ca82cd0766 0x18c1bb853b0655 0x8940208047058e 0x192c062802d05b2))) (q (q (w 0xec40ec82ad0556 0x574085810f075a 0x12c407484b501a6 0x12dc0e384a507ae) (w 0x153412584c2805b 0x10542304041890e 0x71c1d984b3015e 0x102031c4ad096e)) (q (w 0x18c01b84af02b2 0x129c01684b7094a 0xf7a016c031095a 0x1b41cc80930052) (w 0x14340be8281010a 0x12cc00884af01da 0x13941d083890716 0x77420b841907fe)))))) (q (q (q (q (q (w 0x129401684b5032a 0x12b425384b7038e 0x50c06084868053 0x4fc25281450962) (w 0x121c0bb82010052 0x4fc0a281430962 0x12a425384b70052 0x3c25283d7095a)) (q (w 0x71c21484b08053 0x12d424e843e805b 0xb41b08037894e 0x12c2016c1c7094a) (w 0xbc2744063828a 0xbe1b3806700ca 0xb40318503006d 0xa400781c7094a))) (q (q (w 0x13840bc402985ca 0x166429a80c50012 0x634080402d8342 0x12dc1eb849f0b46) (w 0xba016c029005a 0x121c2588159004a 0xbb4122824b0492 0xf5c0f0841d0a32)) (q (w 0x7fc19d84ae806f 0x94c262851f0c2a 0x121c012802f048a 0x4fc0a281430962) (w 0x12b40d08535006e 0xb40e881c707ae 0xa40078031094a 0x12ca007c2e50952)))) (q (q (q (w 0x4c42594029876e 0x119c1f6402d876e 0xf4c1c383350742 0xbe0ca82df07a2) (w 0x12c419e82df07a5 0xbe25a84a7005e 0xe1c28c859d07a1 0x7240ef840b083a)) (q (w 0x12d40ca802f093e 0x1294253820f005a 0x83c007402d801e 0x11041bd847e805f) (w 0x127c0e483b70966 0xa3201bc1af007e 0x119421d806f04e6 0x924184800b06ba))) (q (q (w 0x182424f400b83fe 0xcf41e982cb05be 0x44257800b0962 0x101c258403f8966) (w 0xedc01f813f028a 0xc42528037096a 0xbc016800f095a 0x6340238232805b)) (q (w 0x107c20181dd0266 0x3b4020866f08c2 0x4423884af05de 0x71c25383b70966) (w 0x140c00784ad005a 0xc601884a5005e 0x6941db80e70965 0xc6007802f0062))))) (q (q (q (q (w 0x4fc14081b1098d 0xc1c18484b107ea 0x12bc07681ff09ea 0x6541db84b30022) (w 0x175a01bc4b5094e 0x2fc0c382c7012a 0x6842cc855b06ee 0xf5c16f803b0a86)) (q (w 0x12c40ea833d0022 0x4425781af0016 0x5c4243403f8966 0x4fc0a281430962) (w 0xdc1db84b3007e 0x12941eb8031096a 0xb40e3800f095a 0xf5c01d400f805e))) (q (q (w 0x12ac172800e805b 0xbe17e85ae801f 0x92412081fb01f1 0xde1da84c88063) (w 0x180a01dc47b095d 0xb2c15982e90cca 0x121401d84ac807f 0x18d42584063888e)) (q (w 0x1b6201813300cb 0x21604e85fd0b41 0xa2057c645001d 0x10602084af0022) (w 0x4fc17284ad094e 0x129405784a903da 0xddc16340af801e 0x48c2a183430072)))) (q (q (q (w 0x118c194851f04ae 0x30c1eb81910976 0x55c05fc33d005a 0x34e06e81d68183) (w 0x34c0f38157001d 0x3c05780e10182 0x12a403280408183 0x30425284ad094e)) (q (w 0xb9400780af01c2 0x1912020c00f034e 0x40f340af81c2 0x1040078157034e) (w 0xbb421580628183 0x18a41d682ad0c96 0x13dc2a683d7021e 0x452031c0af034e))) (q (q (w 0x18a409980b501d6 0xa1422983070806 0x123c16a814705d6 0x8426a84a109b6) (w 0x15341eb806303da 0x2bc0d3858b09ee 0x121401884d280c7 0xc626b84470612)) (q (w 0x2d600780010081 0x121c127803f0aad 0x4fc252854d0962 0xecc018403f83ce) (w 0x136416a82eb050a 0x18c26a84a109b6 0xf5c27b803f0042 0x4fc0f4854d0b16))))))) (q (q (q (q (q (q (w 0x2bc05a81e705ca 0x129402080c1034e 0x14fc0f64031801e 0xfe0ce80dd03a6) (w 0x1942588647090d 0x2c408a83070083 0x11ac01d40638312 0x153403284ad0266)) (q (w 0x13dc03180eb01ee 0x6740f680bf05ca 0x129401f81d7015e 0x12d2031c00f0062) (w 0x12c425684af0016 0xdac0ba81610017 0x55c087810304ca 0xfc0eb8063027e))) (q (q (w 0xc42cc819d05ca 0x18a4005403f801e 0x274059836b02ea 0x43c081818904ca) (w 0x7a40f3813f02ae 0xc42cc819d007e 0x7d4042403f801e 0x8bc1b482a30456)) (q (w 0x79c0da82090666 0x42408382f50baa 0x62406a81670206 0x2bc1eb809d0b42) (w 0xfc2031c19d0b16 0x136c00480c90b22 0xf5c0ab81ed0042 0x18c0ce85350b32)))) (q (q (q (w 0xc2c01e4021839e 0x2406481210a02 0x14d42eb81cf0042 0x14d41b28599033a) (w 0x16640578055007e 0x3e0078031033a 0x12ea010c15501c5 0xe4c2a1403182ae)) (q (w 0xb428f81f905ea 0xc4129833b067a 0x55c0f680e30176 0x7a401081e6805b) (w 0xc60ff84dc8043 0x8201ec0290951 0x4b417c403f801e 0xec00581ff0612))) (q (q (w 0x11642598011095e 0xbb422383b7090a 0x12d425484b10492 0x4016800b895a) (w 0x4a4007819b007e 0xcd42e0401185ca 0xc1c18a858f005b 0xedc29c84b302c2)) (q (w 0x12c412482ed089a 0x425480110186 0x46094819b007e 0x191a01dc4f705d9) (w 0x155c127403f8612 0x4fc0ab84b105be 0x7a406f848703ce 0x12ac008819b03a6))))) (q (q (q (q (w 0x9b419a824e8023 0xf5c09484870962 0x114c22384850806 0x4fc0aa81570076) (w 0x81201dc19b03ce 0x75a02ac03b039a 0x12ac01d80550002 0xc5415740118022)) (q (w 0xee0b085230cb2 0x1dc30883250b01 0x442d940558812 0xb5c324406383b6) (w 0x31416f83e3037e 0xa7c00e820c80cb 0x19642e1401d8312 0x2760908332810b))) (q (q (w 0xe5a058c19b0ce5 0x62205ac54b04fa 0x43c10340bb8206 0x175205fc1cf0c3a) (w 0xb411c40bb8176 0x584291832d043a 0x67c06184b1071e 0x12a40318029095e)) (q (w 0x4ac0d9402d840a 0x57c1ae80bd05ee 0x14e416482ef038e 0xf3c1c183e908b2) (w 0x111c22685d706fe 0x27c050838708a6 0x742e282ed066a 0x2c13382490472)))) (q (q (q (w 0x172425883090952 0x12bc0ed8011040a 0x2e01684b500c6 0x6342e484390961) (w 0x12d40ed80110016 0xa403184af005a 0x1dc329400b8952 0x40df81bd030e)) (q (w 0xa5400ec1670c4e 0xa60cd84b70016 0x554150806501c5 0x7a42ea8057017e) (w 0x7600e82f5039e 0xc243238155090d 0x76c008801d096a 0x2c425885d5027e))) (q (q (w 0x12bc055800b0052 0x15ca00ec19b00c6 0x165a016c01b052e 0x92423d406581c2) (w 0x1960ce806480ef 0x7a410380b30175 0x102055c19d039e 0x43c05584b50612)) (q (w 0x19cc2588063095e 0x67403280290baa 0x2e00e800b092a 0xd1200ec2e50b71) (w 0x1e429540298252 0x18e1eb82628083 0x12ba032c2b90381 0x59400440ab83fe)))))) (q (q (q (q (q (w 0x2c10b84a48163 0x2ee00584a48167 0xfe25a803f090d 0x100205ec247025d) (w 0x31c32840bf8846 0x59c22740c182ca 0x34e27c86368187 0x35622b81990929)) (q (w 0x78206ec33507a9 0x9242bb40df87f6 0x2da073c309028a 0x12aa043c08701b6) (w 0x12bc05984a501ce 0x47c2bc40b78962 0x85c05b40db869e 0x960128086816f))) (q (q (w 0x13a043c1690c79 0x2dc25a404f869e 0x59406940b78b92 0x1f403f838481a7) (w 0x35606a84b080ff 0x712073c0c501b1 0x27c33440e98236 0x14140a283f2813f)) (q (w 0x406134855081f3 0x17a08dc23d0959 0x8dc25e4123808a 0x4b61a385668257) (w 0x1422098c00f07b1 0x92425841438406 0xd4407981aa82af 0x4fc0e3823082b3)))) (q (q (q (w 0xa4a0b8c1e303be 0x42c265417585de 0x190c01c85e682ef 0x4f6009813c8073) (w 0x27a08dc11b094d 0x100c167409f85ca 0xee42824179883e 0xfb40e380dc8323)) (q (w 0x113420f853903c2 0x9240a282ed08a6 0xe3419c816281bb 0x6760e582e282c7) (w 0x67e08e83d707cd 0x61a0d5c0130905 0xd8425a41b18346 0x4ae0f2812a8367))) (q (q (w 0x9720e4c2150755 0x3bc03141cb867a 0xe020e9c1a3039b 0xec20ebc3d705c2) (w 0xefa0edc1890c76 0x69c2c541dd829e 0xc341a4836883c3 0x8060c6828a83db)) (q (w 0x82a045c2870115 0x2040b74017802e 0x4741a781708103 0xd0411282a682e3) (w 0x82608e80ca840f 0x4ec1808211002d 0xd2c18680f303da 0x4ee11285bc802f))))) (q (q (q (q (w 0xa340f7825b0bf1 0x111c242843b00de 0x18ca0f6c1ff05da 0xb40ac41ef85ea) (w 0x4e2016c1ef0c72 0x51409741ef869e 0x82e16f80e2825f 0x9bc03d80750171)) (q (w 0x9c15581ad0a26 0x9e18a81f503e6 0x120a03ac1f30285 0x4741a781390206) (w 0x50e1c384ee8273 0x6b630383c30ce9 0x8461b883750869 0x856230847d0575))) (q (q (w 0x1232115c4b908e5 0x60c241422f869e 0x8c60c080b1002a 0x74416f80c501ad) (w 0x39a02fc05f008a 0x39402d81d105be 0x57202dc15500be 0x16c25285110016)) (q (w 0x11440f98015022a 0x59c10e8059043a 0x604118800d0306 0x2c404c81f50112) (w 0x2e0c082bd02ca 0x7e41ca80dd0961 0x4425b858d0a3e 0xecc25b81cb07ae)))) (q (q (q (w 0x2c11884b3094a 0x11e2005c16705ea 0x6c0c1800b061e 0xc641e6400b8162) (w 0x5616182c50aaa 0x9bc0e083270591 0x5414d80cd0792 0x3341e2862a802b)) (q (w 0xf4c27883d08037 0x540db81bb0036 0x5940b383d909c2 0x2c05080990302) (w 0xaac052400b8162 0x59c01640158542 0x6e252800b0306 0x1592016c3db0015))) (q (q (w 0x88c1d78015045a 0xb9405240158006 0xc2fa8059801e 0x4a401681b5002a) (w 0x5940c0800b0036 0xc84071400382ce 0x5602080088017 0x18a00dc2b106fd)) (q (w 0xb60a580ef0336 0xf5c122836702ad 0xb601680ba8083 0x62202dc08f0521) (w 0x15406140038006 0x17e2ed850480ab 0x138a031c34b06d1 0x612044c1f5072a)))))))) (q (q (q (q (q (q (q (w 0x10ec2ff40038006 0x18e18980628133 0xe07a81a30005 0x40205dc34d0735) (w 0x1404f40d785ca 0x5601c8014813f 0x7ba00bc14f002d 0x1ac0b14039823a)) (q (w 0x2b40bd817304ea 0xfac04781970826 0x10ec23b84430822 0x23e234828e80d7) (w 0x20e07683090105 0x129a056c0c901d1 0x17cc25540e78a8a 0xb601680b281d3))) (q (q (w 0x2ce135816b0709 0x14a080c1030b59 0x12d208ac005000e 0x664276415d81ce) (w 0x134421c84ce82c7 0x35425a416b899a 0x52424340d5895e 0x65c21c41498962)) (q (w 0x6060f6858882e7 0x14c20acc1590949 0xc440f9803d0ae2 0x616015803c8307) (w 0x3340d1831708e1 0xe3c0c282ad054a 0xf423f851f007a 0x6a416f81d4830b)))) (q (q (q (w 0x148a0c2c1850337 0x147c0c28161043a 0x128a0c2c205007a 0x12ac014828b0c12) (w 0xc7c03383e7094a 0x394003847f09d2 0x68c0b6819b02ee 0x87c066818d0352)) (q (w 0xb2c01584b90556 0x6c25482e507ae 0x60c16d82df071e 0x61415885150a3e) (w 0x18a00dc205007a 0x1f41634063829e 0xc4217406782da 0x13dc014854d0842))) (q (q (w 0xd7c068801300c2 0x75404682c700b2 0xb40b480110312 0x145409b84a500ce) (w 0xec13c831d063e 0xc3c0848113055e 0xcd410e83a9021e 0x12b41eb83f9038e)) (q (w 0xd04155833d05ca 0xe3c00d85690b76 0x1452008c03d040a 0x68c238831d00ce) (w 0x6c00881610b76 0x12aa009c03d040a 0xa3c221841f03be 0x4c014c2590236))))) (q (q (q (q (w 0x5840c681a90346 0x16ec1a082ab0022 0xb9425683f9038e 0x8141c7801b0ad2) (w 0xa41604011807a 0x6a40d18471063a 0x441fc81c7031a 0x15a415084ad0556)) (q (w 0xf41c785bb0682 0xb02009c2050036 0x87418e81f904f2 0xa8400981610076) (w 0x441c785690556 0xf410285bb0682 0x66425a40118036 0x53c0e64013892a))) (q (q (w 0x122c26184908037 0x1240a384c28053 0xee0a2835a8063 0x12600282e50861) (w 0x194202cc0970b09 0x5dc32b40678a16 0x21604285a480fb 0x16f2068c14b0071)) (q (w 0x640d5410985be 0x44e15c83d28033 0x16c209bc1a5030d 0xf5c00b81dd061a) (w 0x73c2db4017829e 0x58601684aa828f 0x51a0b4c66b0965 0x93c25841478296)))) (q (q (q (w 0x1941bc833082db 0x82a032c475079e 0x73c0f5865702aa 0x7ac2af81be8307) (w 0x61632b8155039e 0xd0402180d901c5 0x5bc0dd800700e6 0x7ac32b8155030a)) (q (w 0x1f40c184750c5e 0x11d2003c1cf005a 0x10e016855d0c62 0x12c425a8083095d) (w 0x51c2528495094e 0x1ce01684ad000e 0x6b203ec02d0235 0x20e0e784df032e))) (q (q (w 0x10440be81970365 0x3b40ff82910886 0x1c03984a50106 0x125403e8147095a) (w 0x1622039c02d094e 0x129a03ec1ff0496 0x84425a4083805a 0x110c208817b092a)) (q (w 0xc7c18081fb0522 0x2ec259862f0486 0x6340828111069a 0xb40e7815503ce) (w 0xb400384ad0236 0x1c005808300e6 0x4c2003c1cf03d6 0xa2005c007028e)))))) (q (q (q (q (q (w 0xd3427b854d02da 0x1942568335094a 0x18bc0de800b027e 0x3842ea8147005a) (w 0x1c0e781a703d2 0x153433184488053 0x45c18d847509ee 0x4fc0a384a50052)) (q (w 0x69c0f480e10baa 0xd1c0058007039e 0xa841f040078016 0xa612680308017) (w 0x3f2018c0490965 0x68400d404987ae 0x19613384b28037 0x12ca039c2f30965))) (q (q (w 0xdac0b7408386fa 0x3661c784b28177 0x12ca070c1670965 0xdac17a40e38ac6) (w 0x4462dd84b281fb 0x12ca098c3370965 0xdac20241478c7e 0x5b613d84b282cf)) (q (w 0x183a00fc01f0965 0xdac111416f86d6 0x7600e84b282f7 0x12ca0c1c5b50965) (w 0x186425941858c4e 0x66e23f84b2832f 0x12ca0d2c36b0485 0x97c25941a78b82)))) (q (q (q (w 0x6ae1b585e48353 0x12ca0d6c3f90965 0xdac31741b38926 0x2d61b580b4836b) (w 0x12ca061c0c30965 0xdac01e4087810e 0x1fe03f84b2807b 0x12ca0bbc1770965)) (q (w 0xdac01341b78ade 0x5600a84b2804f 0x12ca02ac0550965 0x2cc259402b8056) (w 0x19e03384b28167 0x12ca0ddc6410965 0xdac04041bd8af6 0x21604284b28103))) (q (q (w 0x19a021c36b0085 0x14ba033c11d02de 0x1e40d441cb8492 0x5b403fc16900fe) (w 0x1840aa80e482d3 0x5b61eb852880c3 0x149a08cc1270231 0x53c25d415f82be)) (q (w 0xbb425b824509ee 0xc7c141414f8c16 0x5e17280168353 0x149409f81c705fd) (w 0x220cac19503c6 0x30607d80db0182 0xc242c3836f0b89 0x9441b340fb8492))))) (q (q (q (q (w 0x5e00b843c839b 0x220e8c2b50425 0xa84290829d0406 0xc6406b83cd016a) (w 0x33c17283d903a2 0x48a05ac225007a 0x114023854d00c2 0x8bc07f80fc80c3)) (q (w 0x151a06bc4830012 0x18207fc1f904c2 0x153428780750046 0x35c252816701fe) (w 0x2d408480470a92 0x2417280cf007a 0xb9401e80b50a92 0x1e419381c48047))) (q (q (w 0x18b400480c70a92 0x2d601182e5007a 0x3b40bf815f0179 0x100c20884b1095e) (w 0x18412282eb08a6 0xc9c08482c50596 0x14046816f022e 0x1294253809b001a)) (q (w 0x8c05a80a10032 0xb940b3834d068e 0x12e424d40bd819e 0x35e06282b700c2) (w 0x86408583b101a9 0x39412a805d0436 0x1142a6804700c2 0x31406b80430956)))) (q (q (q (w 0xd1c1a68167017a 0x28400280cf05ca 0x64252809b001a 0x12a43168023016a) (w 0x187c0d5400d876e 0xf409080c90bea 0x33c172800d044e 0x66039802e801b)) (q (w 0x8e04681890235 0x68c07b81db0605 0x32a017c30f07ae 0x7b403e40438242) (w 0xf42438289095e 0x121a022c2e5095a 0x2bc022c0450496 0x15602a83d8808f))) (q (q (w 0x6f202ec0c5036d 0x574074406185ca 0x12dc0ce849e816b 0x2cc0b440bd8956) (w 0x61400a81868167 0x54c1fa401581c2 0x35608f82fa818b 0xa7a06bc3d702a1)) (q (w 0x25c01840e585ca 0x25e05d81c28063 0x3a6081810f0605 0x104a07bc2450bc5) (w 0x6a40e040ff8776 0xd5c0e38387079e 0x66416582b30caa 0x4262e984fa8207))))))) (q (q (q (q (q (q (w 0xba41ab8099088d 0x71c30281568133 0x23c1b785d909de 0xecc25b80990596) (w 0x58425a808f8332 0x55c0a180dc8133 0x67c19d84a50962 0x12d42f481030202)) (q (w 0x4e01684ab0026 0x82406581090349 0x3ec258833d0086 0x12d400980fd095e) (w 0x12dc04c808d0952 0x4e1e383b3076e 0xf4003808f0955 0x46c1d984b7096a))) (q (q (w 0x4e1728013095a 0x6541b180f70839 0x23e1eb833d0087 0x7c204cc1fb01d1) (w 0xbb40e38453083e 0xd8c128804481d3 0x3de1eb833d0262 0x12c40ab8163095d)) (q (w 0x12d4144819901ee 0x3de01684ab0026 0x66419782350ca9 0x3dc25b80370203) (w 0x3a201bc4b5005a 0xcf41b1841b048a 0xa2425784390962 0xf5c0cc8101096e)))) (q (q (q (w 0x4c01b84ab01c2 0x129c01bc4b5005a 0x2ac0ab858881d3 0x12dc047828901ef) (w 0x4c0f284b50202 0xdc172811b095a 0x434243408f81d2 0x162403e824502ae)) (q (w 0xa2405584ab095e 0x46c256808f040a 0xde01b801305ca 0x111c23b80ff05d1) (w 0x2ac02d843b00d6 0x12b400984b50512 0x3a401b81af05ca 0x175c04e4013892a))) (q (q (w 0x3d40b280fd0162 0xf5c01181870bd2 0x68c172811b011a 0xf5c18780188047) (w 0x7ec0ac401985ca 0x55c258859f0322 0x64c1d984b706c2 0x12b4009802f094e)) (q (w 0x46a017c4ab05ca 0xd840ab85890046 0x2ac00883b3096e 0xb940178013095a) (w 0x372017c2890047 0x68c25884a5019a 0x3641b0817703a6 0x162201bc01305ca))))) (q (q (q (q (w 0x60c046831f0082 0x68c0d880870c46 0x13840dd80030012 0x2ac00980370022) (w 0x8c25582e5095a 0x35c2434023805e 0x167c03e824502ae 0x129c25780ab0236)) (q (w 0x4c1728023095a 0x1c0084023805e 0x8c06782e50026 0x4b200cc0130032) (w 0x121c122815702aa 0x12bc055807d0b12 0xb9408d84ad0026 0x12540118019005a))) (q (q (w 0x23404c85888027 0x5c053804902ae 0x4a4283801307ae 0x3142584017876e) (w 0xb9c2f6814f060e 0x106420e84e50a32 0x5c0ae84a702e2 0x12ac01e8353093e)) (q (w 0xecc25b83c7096a 0x154a00bc013001e 0xecc25b82070556 0x4c00780170022) (w 0x4c0d0839c802f 0x14c241401981de 0x47406080a7027a 0x36c00983d70032)))) (q (q (q (w 0x4e408a816e8033 0x8e08e822f057e 0x41401240198032 0x19440a0806700f2) (w 0x5b401980510182 0xf5c08e82090072 0x640a980db0026 0x3f4009800f007a)) (q (w 0x2ac0e54019802e 0x8bc11084ad0962 0x3c1728019007a 0x5e00b80fd0026) (w 0x5c00cc0470025 0x3c00b8071004b 0x2bc009402f8026 0x3f40168023006f))) (q (q (w 0xbc0128013001e 0x6c0094017802e 0xf5c0a981cc8037 0x1cc0eb40238262) (w 0x3c079801705ca 0x13c00440258026 0xbe009800f029a 0x12bc2588149007d)) (q (w 0x6c04a802f0956 0x4c00780a70b32 0xcf4011401b804a 0x8e009800f002e) (w 0x129c257830905cd 0x17b422584e5096a 0x8c017c4b10956 0x814012801b008a)))))) (q (q (w 0xaac1a081a68037 0x4400d4023855a 0x2404a80c28037 0x5c07080ad0316) (w 0x12da01cc013001e 0xeec12281570a22 0xe8417682e9060e 0x107427285190746)) (w 0x4c00781710832 0xe425584b502ba 0x3f8036 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12953559227),(1,136901748514951),(3,139102583791803),(5,1139547609352470712),(6,14429347855),(7,14966702233),(8,2039994),(9,1826968),(10,846779546632380530),(11,1826931),(12,14966857914),(13,14966849722),(14,118761685311602),(15,1121530462801936498),(16,869298094524825752),(17,1139547609486270578),(18,1892575),(19,1121512319182119027),(20,4169428079252425007121),(21,139104932790386),(22,1581239),(23,1117024664419827894),(24,1035946122064060530),(25,8781492448984833540251),(26,508966137695313967),(27,14966857873),(28,14966808759),(29,13577312604387119996975),(30,1523827),(31,16644825280),(33,626470506440747295629354926135),(42,999901933895573618),(43,139103389196475),(44,118207768879242),(46,842273747042017394),(47,34154552733074675485499430),(48,118761685434482),(49,136905372598447),(50,14430134386),(54,15975961310911032246286),(55,15237524071872297861200),(58,999917328266371207),(59,1504264404861640718),(63,124259243548786),(64,116010692010099),(65,124808731189362),(66,623996741539576004203577925746),(68,139104932765884),(69,121506505072786),(75,56826413423919739589247091),(79,126458267099283),(81,819740354534367366),(85,15435751495),(87,12953264273),(88,842273747645841542),(89,1017931725500735602),(90,1116998272918716476),(91,136354878701751),(93,100067571810419),(94,11807051219843796574255),(95,2482289),(97,102816619348082),(101,139104396001450),(103,2064499),(104,106115422871694),(105,102816619348115),(106,130857722830987),(108,139104933027954),(109,15168037003),(111,2398346971951317467174),(112,102816619585650),(113,118211057238130),(114,118211594469526),(115,105565331071033),(123,131956831084566),(124,4169256925423617753102),(125,544998784414572631),(126,15436898419),(136,1139547610761887858),(137,1139540461721452699),(138,9866182799),(140,1342132616232787978),(141,117659959230487),(149,1116998272919207993),(151,11142342363015744405542),(155,1121496924475826326),(157,999920077314154653),(163,1139547609486778482),(171,1966161),(173,222659493994568),(174,136352328237113),(180,1017931725769457778),(181,9150666050927229141048),(182,1004405533053411494),(185,544997684231462937),(186,1589895470011703334),(188,130872972157190267312922638),(189,134705007009907),(192,513466988208193606),(200,62126769504303),(203,842274297670320242),(205,1139547610761625714),(213,129755929460851),(214,1139547609687883890),(217,1139547610426032242),(218,846779546498056307),(221,102816619257970),(228,75264635318068610969821394),(240,106115422724249),(251,119311374590104),(254,5839069206),(256,833228059645059119),(262,8486502191235264069766),(263,2064443),(266,130568453148416927244681254),(267,1818799),(276,824242854582960266),(277,1085498366912831664),(282,563016480049307704),(285,176480005521437),(287,1139516821147631786),(315,747734221765796391422965989382),(319,13208337187767973240879),(324,1892466),(336,136903762043084),(337,119311441690777),(341,136903761952921),(363,1139532765811146906),(369,1441214007528095791),(407,563016480116449336),(426,202317723664432),(438,91284893901607603404111910),(494,20065976364),(498,1445717610041311280),(499,130854300278954),(503,11806425149669825175577),(511,3383607),(513,3547439),(519,508966135883333679),(527,3547457),(529,3514481),(530,122060556353741),(537,3514703),(539,1837652272113909830),(546,195164521971718),(556,3383655),(578,3383631),(589,67103352950441142543122578),(609,31133049948863736691679246),(629,3383599),(639,11142297321521979711530),(642,1441214007528063023),(651,1139543212849643722),(652,3514721),(659,1139516821147631770),(662,2398346971951317434382),(670,13208332681418425950255),(678,9664061455),(680,999920077649698963),(692,16712106200),(693,122059885076619),(696,139104395927756),(699,62129386946608),(702,139103120760986),(708,47834125090838),(722,999917878962176135),(729,1892574),(740,1974494),(741,23624130673),(744,1504264404861640778),(746,1139516821147680944),(757,15090940898555117887506),(758,2883697),(762,122060556165259),(763,120960373448843),(777,100615582793866),(781,138554573168861),(808,102816284008602),(819,999918428382363802),(823,13208332681419566800943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569631,get4 s2569631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x106122806302ad 0x121403785eb086d 0xbb42c484470122 0x5c009800f0082) (w 0x12b405584af094e 0x6c01282e50072 0x6600c801b807e 0x2e2012c0370035)) (q (w 0x17dc045861b0456 0x2a406d80d50106 0x3c4083865100a6 0x52c08a816d0066) (w 0x47406883e703c2 0x1c016801707ae 0x4c007801b05ca 0xbc2007c019004a))) (q (q (w 0x3c10b4013888a 0x6600785c8802f 0x129200dc00f0b65 0x3c1ec4017802e) (w 0x3640a381c8804b 0x1092019c00f00ca 0x5d40b44037801e 0x2ac0c040398bda)) (q (w 0xb41848039095a 0x55c2588289095e 0xe400884b48073 0x129414484af01da) (w 0x1724007803d042e 0x3c1644011801e 0xfe007857c8073 0x17d2020c00f0b49)))) (q (q (q (w 0x3c2a84045801e 0x1260078666808f 0x126a027c00f05ad 0x3c1064051801e) (w 0x16e007856a80a7 0x2da031c00f00e9 0x3c0424067801e 0x1be007813a80d7)) (q (w 0x129a007c00f00a9 0x392008c02d0022 0x5f429e81fb011a 0x15607683ff08b2) (w 0xc24282841f0429 0x14642e5811080e3 0xb8c207841d066a 0xb2c19a803480e7))) (q (q (w 0x1cc0e381ad0336 0x12aa01ac4ab0962 0xc242bb40738022 0x12bc2588249096a) (w 0x1d401a820e80eb 0x12a42588289028a 0x4400b803d00e6 0xf60d780118032)) (q (w 0x42039c1210021 0x31c00840758192 0x20e0e0801080fb 0x42042c1bf0021) (w 0x73c008408781c2 0x2360dc80108117 0x42022c0450021 0x11c008405780ae))))) (q (q (q (q (w 0x23e2ea8010808f 0x4202dc05b0021 0xf41b64095832e 0x600080108133) (w 0x4204ec23f0021 0x34c00840a78186 0x2b60da80108153 0x4205bc5270021)) (q (w 0x1c00840b98376 0xf601e8118800f 0x42037c06f0021 0xc00840b18162) (w 0x17602e80108007 0x42007c00f0021 0x25c0084015802a 0x2cc03580088023))) (q (q (w 0x14029406b80ca 0x1c05d808100f2 0x122002c0cf016e 0x5ec1d68569062a) (w 0x142554047808e 0x39c07680708093 0x12425784a7096a 0x162588017000a)) (q (w 0x46008806904ed 0x14e09283dd0131 0x1742034c1c70105 0x9c25680390442) (w 0x7e40c684950016 0x105c027850507de 0x100427581c70866 0x1408b84ff01be)))) (q (q (q (w 0x3b40248145007e 0x1600b84a7095e 0x5c0a280690a59 0x51405f84fe8017) (w 0x116429e4027802e 0x141402f841706e6 0xf7401e403981da 0x100c008403d824e)) (q (w 0xec207846f038e 0xe40c78157007a 0x13425680ab004e 0x14005800d0096) (w 0x51425784a701da 0x33c25880170092 0x23408940058032 0xd1c065833d0a2e))) (q (q (w 0x45c05d809c8017 0xadc1e94011826a 0xa8405680410636 0xd52013c08b000e) (w 0x8540c6808f027e 0x9c012403b8612 0x100c232803b096a 0x2400884b109d6)) (q (w 0x1f403a800b00ae 0x1407e8007001a 0x5c25780ed019e 0x4bc02982e28023) (w 0x18c2564027828a 0x125402b81f900ee 0x64c0e384330112 0x3e4296840102ba)))))) (q (q (q (q (q (w 0x12ac0a280ed0266 0xf41f2403b802e 0x2fc0a2812f004e 0x2ac01c818f02ae) (w 0xec006804b095a 0x1d400580090962 0x3b400884ab00fa 0x1407e8017095e)) (q (w 0x1600d84a7019e 0x2e11380730355 0x1d400583cb0105 0x17b2005c073008a) (w 0x24050817908a6 0x12ac0a2809f001a 0x11c042400d805a 0x68c03e80a900f6))) (q (q (w 0x2c00180090162 0x4407d84b48023 0x14005800d095a 0x12c400d84af002e) (w 0x5a002c019019e 0x29a005c005006a 0x3c0198003014a 0x15c2001c0050036)) (q (w 0xcc015800b03ee 0xe00280030366 0x4ac0b581910961 0xc00280170512) (w 0x64400b400b8032 0x2c00d8066801b 0x64425540038006 0x129a005c4b1002e)))) (q (q (q (w 0x2c25584950326 0x64258400b8032 0x45c06f400d801a 0x12c40ec814500ba) (w 0x5400c80eb038e 0x12ac006818d012a 0xc0058017000a 0x2e02580128007)) (q (w 0xcf425380430969 0x38c191807e801b 0x18400e80510146 0x140328003005a) (w 0x154177801e8023 0x111c010818d074e 0x12bc01680010bda 0x5c00d80190962))) (q (q (w 0x44150803705ba 0x140328003004a 0x6001802d094e 0x125425781730969) (w 0x400c84b10036 0x6001802d094e 0x46c256801901ed 0x6c001802d0002)) (q (w 0x8c002802a8003 0x162001c001000a 0xaa4032806100b6 0x8ea008c0050002) (w 0x12dc24f80bd02ae 0x4e00180170962 0x80200ac42308bd 0xc1c22a83b102b6))))) (q (q (q (q (w 0x54337827f05e2 0x12ac25b84af03fa 0x442568017000a 0x19ba001c01b0006) (w 0x51400a84c30016 0x24404984ab02ae 0x5c0028003095e 0xe00884ad0036)) (q (w 0x12c2005c2dd00dd 0x4c00582ab0006 0x8a2001c4a70002 0x21c09b80b9001e) (w 0xa005c0050002 0x182001c00b0032 0x19402d800100b2 0x6c017400b800a))) (q (q (w 0x8d405a40138006 0x12d400684b7065e 0x4c1a384ab02ba 0x3c30940038006) (w 0x400280030172 0xa8c16d80368007 0x400280650016 0x2003c003000e)) (q (w 0x12c2005c003015e 0x129c24384af0052 0x64008800d895a 0x2c00d8003005a) (w 0x118429e400f802e 0x26c07281fb00da 0x1ac00480ed05de 0x194018805b095e)))) (q (w 0x1c0008005094e 0x3c00b800b0a9a 0x34001802d0036 0xc01680170016) (w 0x190036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  intro h15 h16 h31 h39 h44 h55 h59 h61 h64 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2569631 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1780,Z3542,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z452 65),(R u98 Z2157 98),Z3874,(R u65 Z452 65)⟩,⟨Z963,Z2643,Z963,Z963⟩,⟨Z1370,(R (R Z2960 u123 123) u125 125),Z1370,Z1370⟩⟩,⟨⟨Z172,Z1852,Z3620,Z172⟩,⟨Z558,Z2252,Z3950,Z558⟩,⟨(R u117 Z1069 117),(R u117 Z2736 117),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u84 Z1428 84),(R (R (R Z3094 u44 44) u59 59) u64 64),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z288,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3722,Z288⟩,⟨Z652,(R (R u109 Z2323 109) u125 125),Z4044,Z652⟩,⟨Z1184,(R u117 Z2787 117),Z1184,Z1184⟩,⟨(R (R Z1497 u95 95) u125 125),(R u61 Z3187 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z402,(R u109 Z2091 109),Z3792,Z402⟩,⟨Z820,Z2375,Z820,Z820⟩,⟨Z1238,Z2901,Z1238,Z1238⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3327,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1793 u97 97) u103 103),Z3566,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z2163 98),Z3900,(R (R Z509 u66 66) u90 90)⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2652,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2966,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1918 34),Z3661,(R u1 Z206 1)⟩,⟨(R Z564 u79 79),Z2259,(R (R Z3965 u15 15) u79 79),(R Z564 u79 79)⟩,⟨Z1129,(R u117 Z2745 117),Z1129,Z1129⟩,⟨(R u84 Z1438 84),Z3117,(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u39 Z310 39),(R u48 (R u39 Z2019 39) 48),Z3759,(R u39 Z310 39)⟩,⟨(R u109 Z664 109),(R (R u109 Z2328 109) u125 125),Z4050,(R u109 Z664 109)⟩,⟨Z1202,(R u127 Z2837 127),Z1202,Z1202⟩,⟨Z1503,Z3222,Z1503,Z1503⟩⟩,⟨⟨Z406,(R u109 Z2103 109),Z3829,Z406⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48) u64 64),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1277,(R Z2910 u128 128),Z1277,Z1277⟩,⟨(R (R Z1655 u95 95) u128 128),Z3339,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1826 98),Z3579,(R u65 Z118 65)⟩,⟨Z528,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3912,Z528⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2690,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1397,Z2994,Z1397,Z1397⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1942 98),Z3684,(R u65 Z226 65)⟩,⟨Z596,(R u109 Z2303 109),(R (R Z3977 u15 15) u79 79),Z596⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u117 Z2751 117) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u61 Z1465 61),(R (R Z3122 u123 123) u128 128),(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨Z332,Z2053,Z3763,Z332⟩,⟨Z705,(R u48 Z2343 48),Z4077,Z705⟩,⟨Z1217,(R u127 Z2850 127),Z1217,Z1217⟩,⟨Z1536,(R (R Z3226 u125 125) u128 128),Z1536,Z1536⟩⟩,⟨⟨(R u1 Z424 1),Z2117,Z3848,(R u1 Z424 1)⟩,⟨(R u84 Z949 84),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u61 Z2919 61),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3491,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1836 98),Z3616,(R u65 Z128 65)⟩,⟨Z546,(R Z2217 u123 123),Z3925,Z546⟩,⟨(R (R Z1048 u17 17) u53 53),(R u117 Z2729 117),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨Z1413,(R (R Z3016 u90 90) u114 114),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1949 98),Z3708,(R u65 Z237 65)⟩,⟨Z615,(R u109 Z2311 109),Z4019,Z615⟩,⟨(R Z1179 u95 95),Z2768,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1481,(R u61 Z3182 61),Z1481,Z1481⟩⟩,⟨⟨Z388,Z2064,Z3784,Z388⟩,⟨Z722,(R u109 Z2362 109),Z4122,Z722⟩,⟨(R u84 Z1227 84),(R (R Z2881 u55 55) u64 64),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2145 98),Z3860,(R u65 Z446 65)⟩,⟨(R u84 Z953 84),(R (R Z2619 u55 55) u59 59),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2947,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3525,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1781,Z3543,(R u65 Z24 65)⟩,⟨Z471,(R u98 Z2158 98),Z3875,Z471⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2645 u123 123),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1381,(R (R Z2961 u123 123) u125 125),Z1381,Z1381⟩⟩,⟨⟨Z174,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3632,Z174⟩,⟨(R Z559 u79 79),Z2253,Z3957,(R Z559 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u117 Z2738 117),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1429 84),(R (R (R Z3096 u44 44) u59 59) u64 64),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3724,(R (R Z296 u66 66) u86 86)⟩,⟨(R u109 Z653 109),(R (R u109 Z2325 109) u125 125),Z4046,(R u109 Z653 109)⟩,⟨Z1190,Z2793,Z1190,Z1190⟩,⟨(R Z1498 u125 125),(R Z3203 u64 64),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z403,Z2093,Z3813,Z403⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2381 u112 112),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1260 u17 17),(R Z2906 u128 128),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3328,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1794 u97 97) u103 103),Z3572,(R u1 Z99 1)⟩,⟨(R (R Z510 u66 66) u90 90),Z2170,Z3901,(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2653,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2977,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1932 98),Z3670,(R u1 Z207 1)⟩,⟨Z565,Z2265,(R (R Z3966 u15 15) u79 79),Z565⟩,⟨Z1130,(R (R u117 Z2747 117) u125 125),Z1130,Z1130⟩,⟨Z1439,(R (R Z3118 u123 123) u128 128),Z1439,Z1439⟩⟩,⟨⟨(R u39 Z316 39),(R u48 (R u39 Z2020 39) 48),Z3760,(R u39 Z316 39)⟩,⟨(R Z694 u16 16),Z2329,Z4068,(R Z694 u16 16)⟩,⟨(R u84 Z1213 84),(R u127 Z2841 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1516,Z3223,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z414 1),Z2106,Z3830,(R u1 Z414 1)⟩,⟨Z917,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z917,Z917⟩,⟨Z1280,Z2912,Z1280,Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),Z3439,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1827 98),Z3596,(R u65 Z125 65)⟩,⟨Z532,Z2197,Z3914,Z532⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u84 Z2691 84),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1400,Z2997,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1943 98),Z3686,(R u65 Z231 65)⟩,⟨Z598,(R u109 Z2306 109),(R (R Z3978 u15 15) u79 79),Z598⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u117 Z2752 117) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R Z1468 u31 31),(R u63 (R u61 Z3125 61) 63),(R Z1468 u31 31),(R Z1468 u31 31)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2056,Z3764,(R (R Z348 u79 79) u103 103)⟩,⟨Z713,(R u48 Z2344 48),Z4118,Z713⟩,⟨Z1218,Z2872,Z1218,Z1218⟩,⟨Z1542,(R (R Z3227 u125 125) u128 128),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z2122 34),Z3849,(R u65 Z440 65)⟩,⟨(R u84 Z950 84),(R u117 Z2525 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u18 Z1297 18),(R u61 Z2930 61),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1735 98),Z3496,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1837 98),Z3617,(R u65 Z129 65)⟩,⟨Z547,(R Z2219 u123 123),Z3934,Z547⟩,⟨Z1063,(R u117 Z2730 117),Z1063,Z1063⟩,⟨(R u84 Z1425 84),(R (R Z3017 u90 90) u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1950 98),Z3716,(R u65 Z239 65)⟩,⟨Z616,(R u109 Z2313 109),Z4030,Z616⟩,⟨(R Z1180 u95 95),(R (R Z2776 u50 50) u53 53),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1490,(R u61 Z3183 61),Z1490,Z1490⟩⟩,⟨⟨Z393,Z2068,Z3786,Z393⟩,⟨Z814,(R u109 Z2363 109),Z4123,Z814⟩,⟨Z1228,(R (R Z2883 u55 55) u64 64),Z1228,Z1228⟩,⟨Z1606,Z3317,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),Z3861,(R u65 Z447 65)⟩,⟨Z960,(R (R Z2620 u55 55) u59 59),Z960,Z960⟩,⟨(R (R Z1364 u31 31) u59 59),Z2948,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1746,Z3536,Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1782,Z3560,(R u65 Z25 65)⟩,⟨Z472,(R u98 Z2160 98),Z3881,Z472⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2646 u123 123),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u84 Z184 84),(R u117 (R u109 Z1886 109) 117),Z3639,(R u84 Z184 84)⟩,⟨(R Z560 u79 79),Z2257,(R (R Z3963 u15 15) u79 79),(R Z560 u79 79)⟩,⟨(R u18 Z1081 18),(R u117 Z2739 117),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1430,Z3111,Z1430,Z1430⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2011,Z3756,(R (R Z298 u66 66) u86 86)⟩,⟨(R u109 Z654 109),(R (R u109 Z2326 109) u125 125),Z4048,(R u109 Z654 109)⟩,⟨Z1191,(R (R Z2805 u86 86) u114 114),Z1191,Z1191⟩,⟨(R (R Z1499 u95 95) u125 125),Z3220,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z404,(R u109 Z2096 109),Z3826,Z404⟩,⟨(R (R Z826 u79 79) u112 112),(R u127 (R u109 Z2420 109) 127),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1273,(R Z2907 u128 128),Z1273,Z1273⟩,⟨Z1646,Z3335,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1795 u97 97) u103 103),Z3575,(R u65 Z116 65)⟩,⟨Z512,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3903,Z512⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u84 Z2680 84),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1394,(R Z2990 u50 50),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1936 98),Z3680,(R u1 Z213 1)⟩,⟨(R (R Z588 u16 16) u44 44),Z2269,(R (R Z3970 u15 15) u79 79),(R (R Z588 u16 16) u44 44)⟩,⟨Z1135,(R (R u117 Z2748 117) u125 125),Z1135,Z1135⟩,⟨(R u84 Z1440 84),(R (R Z3119 u123 123) u128 128),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z2021 39),Z3761,(R u39 Z319 39)⟩,⟨(R Z695 u16 16),(R u48 Z2341 48),Z4073,(R Z695 u16 16)⟩,⟨(R u84 Z1214 84),(R u127 (R u117 Z2843 117) 127),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1529,(R (R Z3224 u125 125) u128 128),Z1529,Z1529⟩⟩,⟨⟨(R u1 Z420 1),(R u109 Z2109 109),Z3831,(R u1 Z420 1)⟩,⟨Z935,(R (R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48) u64 64),Z935,Z935⟩,⟨(R (R Z1282 u81 81) u90 90),(R u61 Z2917 61),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3458,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1828 98),Z3613,(R u65 Z126 65)⟩,⟨Z541,Z2203,(R (R Z3919 u15 15) u79 79),Z541⟩,⟨(R u84 Z1021 84),(R u84 Z2693 84),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1401,Z3003,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1944 98),Z3704,(R u65 Z232 65)⟩,⟨Z609,(R u109 Z2307 109),(R (R Z3979 u15 15) u79 79),Z609⟩,⟨(R (R Z1155 u31 31) u55 55),Z2753,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1478,(R u63 (R u61 Z3128 61) 63),Z1478,Z1478⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z2058 u103 103) u112 112),Z3773,(R (R Z350 u79 79) u103 103)⟩,⟨Z719,(R u48 Z2345 48),Z4120,Z719⟩,⟨(R u84 Z1225 84),Z2875,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z3228 u125 125),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z2137 34),Z3854,(R u65 Z441 65)⟩,⟨(R u84 Z951 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u18 Z1303 18),(R u61 Z2931 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1736 98),Z3517,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1839 98),Z3618,(R u65 Z130 65)⟩,⟨Z548,(R Z2221 u123 123),Z3938,Z548⟩,⟨(R u117 Z1064 117),(R u117 Z2732 117),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1426,(R (R (R Z3092 u44 44) u59 59) u64 64),Z1426,Z1426⟩⟩,⟨⟨Z244,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3719,Z244⟩,⟨Z618,(R u109 Z2315 109),Z4035,Z618⟩,⟨(R Z1181 u95 95),(R u117 Z2781 117),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u61 Z3184 61),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z400,(R (R Z2089 u33 33) u45 45),Z3787,Z400⟩,⟨Z815,(R u109 Z2364 109),Z4154,Z815⟩,⟨(R Z1232 u86 86),(R (R Z2884 u55 55) u64 64),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3321,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3864,(R u65 Z449 65)⟩,⟨Z961,(R Z2641 u123 123),Z961,Z961⟩,⟨(R (R Z1366 u31 31) u59 59),Z2958,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u39 Z1751 39),Z3539,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1792,Z3561,(R u65 Z28 65)⟩,⟨Z486,(R u98 Z2161 98),(R (R Z3897 u15 15) u79 79),Z486⟩,⟨(R u84 (R u82 Z999 82) 84),Z2647,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2965,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u84 Z187 84),(R u117 (R u109 Z1898 109) 117),Z3641,(R u84 Z187 84)⟩,⟨(R Z561 u79 79),Z2258,(R (R Z3964 u15 15) u79 79),(R Z561 u79 79)⟩,⟨(R u18 Z1083 18),(R u117 Z2742 117),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u84 Z1437 84),Z3113,(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨Z300,(R u48 (R u39 Z2016 39) 48),Z3758,Z300⟩,⟨(R u109 Z663 109),(R (R u109 Z2327 109) u125 125),Z4049,(R u109 Z663 109)⟩,⟨Z1192,(R u127 (R u117 Z2834 117) 127),Z1192,Z1192⟩,⟨Z1500,Z3221,Z1500,Z1500⟩⟩,⟨⟨Z405,(R u109 Z2102 109),Z3828,Z405⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1274,(R Z2909 u128 128),Z1274,Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),Z3337,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1799,Z3578,(R u65 Z117 65)⟩,⟨Z522,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3907,Z522⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u84 Z2682 84),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1395,Z2992,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1937 98),Z3683,(R u65 Z221 65)⟩,⟨Z595,(R Z2271 u112 112),(R (R Z3975 u15 15) u79 79),Z595⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u117 Z2750 117) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1447,(R (R Z3120 u123 123) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z329,(R u48 Z2031 48),Z3762,Z329⟩,⟨Z701,(R u48 Z2342 48),Z4075,Z701⟩,⟨(R u84 Z1215 84),(R u127 (R u117 Z2847 117) 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1530,(R (R Z3225 u125 125) u128 128),Z1530,Z1530⟩⟩,⟨⟨(R u1 Z421 1),(R Z2114 u97 97),Z3832,(R u1 Z421 1)⟩,⟨(R u84 Z948 84),Z2488,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u61 Z2918 61),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u34 Z1723 34),Z3488,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1829 98),Z3614,(R u65 Z127 65)⟩,⟨Z542,Z2205,Z3923,Z542⟩,⟨Z1023,(R u117 Z2727 117),Z1023,Z1023⟩,⟨Z1404,(R (R Z3015 u90 90) u114 114),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1948 98),Z3706,(R u65 Z233 65)⟩,⟨Z612,(R u109 Z2309 109),(R (R Z3980 u15 15) u79 79),Z612⟩,⟨(R Z1177 u95 95),Z2767,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1479,(R u63 (R u61 Z3137 61) 63),Z1479,Z1479⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z2059 u103 103) u112 112),Z3774,(R (R Z351 u79 79) u103 103)⟩,⟨Z720,(R u109 Z2361 109),Z4121,Z720⟩,⟨(R u84 Z1226 84),(R (R Z2880 u55 55) u64 64),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1551 u86 86) u90 90),(R u127 Z3260 127),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2140 u44 44),Z3858,(R u65 Z443 65)⟩,⟨(R u84 Z952 84),(R (R Z2616 u55 55) u59 59),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1311,Z2946,Z1311,Z1311⟩,⟨(R u98 Z1739 98),Z3521,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1840 98),Z3619,Z139⟩,⟨Z554,(R Z2222 u123 123),(R (R Z3940 u15 15) u79 79),Z554⟩,⟨(R u117 Z1065 117),(R u117 Z2733 117),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1427,(R (R Z3093 u59 59) u64 64),Z1427,Z1427⟩⟩,⟨⟨Z282,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3721,Z282⟩,⟨(R u109 Z651 109),(R u109 Z2317 109),Z4039,(R u109 Z651 109)⟩,⟨Z1182,(R u117 Z2782 117),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),(R u61 Z3185 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z401,(R (R Z2090 u33 33) u45 45),Z3791,Z401⟩,⟨Z817,(R u109 Z2365 109),Z4156,Z817⟩,⟨Z1235,Z2897,Z1235,Z1235⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3325,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),Z3866,(R u65 Z450 65)⟩,⟨Z962,(R Z2642 u123 123),Z962,Z962⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 Z1763 39),Z3540,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
