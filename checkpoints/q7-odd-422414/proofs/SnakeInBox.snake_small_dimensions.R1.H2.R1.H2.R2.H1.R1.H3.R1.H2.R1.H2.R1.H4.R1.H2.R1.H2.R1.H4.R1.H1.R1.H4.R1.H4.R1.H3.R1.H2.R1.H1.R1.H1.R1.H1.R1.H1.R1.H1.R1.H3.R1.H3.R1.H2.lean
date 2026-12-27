import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13826023502) (lf 90119) (lf 90119)) (lf 8486285992611741450374) (lf 129206509478091) (lf 8121147495)) (node (lf 918828891648401546) (lf 131403384971431) (lf 7852433429) (lf 3227941)) (node (lf 17044108140563) (lf 16443154611) (lf 6375989279) (lf 126453501706256)) (node (lf 18144022437905) (lf 12953452704) (lf 549498535348551722) (lf 13825761358))) (node (node (node (lf 4764803079) (lf 15369617486) (lf 4764803079) (lf 4764803079)) (lf 15637749897) (lf 15906480331) (lf 136905574121688)) (node (lf 113811198697607) (lf 62125695672337) (lf 14564253847) (lf 3178821)) (node (lf 2066179465188917542920) (lf 100617260679318) (lf 860261) (lf 10201374744)) (node (lf 106113677861009) (lf 1745091) (lf 13429720636300764741676) (lf 11677491246))) (node (node (node (lf 9740205152083120300038) (lf 917605) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361715851) (lf 8781587041621250719886) (lf 1933532)) (node (lf 114910844690577) (lf 864788446778294416) (lf 12691900403601361141784) (lf 3318163)) (node (lf 32437673631771) (lf 1531963) (lf 131407277777123) (lf 10469810204)) (node (lf 434221) (lf 13893165191) (lf 576522881958805552) (lf 12214550582))) (node (node (lf 11476787339) (lf 11879686285) (lf 114912791199888) (lf 3187075)) (node (lf 14161207443) (lf 133603213631667) (lf 1810525) (lf 3252619)) (node (lf 121506840682651) (lf 35738222026797) (lf 66528037642343) (lf 827422)) (node (lf 56628003282983) (lf 15638012103) (lf 134156727894194) (lf 128655343566906)))) (node (node (node (node (lf 1138823) (lf 15435874371) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 927853687049044106) (lf 7986798647)) (node (lf 43433863553039) (lf 1071953480082833550) (lf 14832836821) (lf 3162407)) (node (lf 30238650327047) (lf 65424767508531) (lf 576512435524665376) (lf 136349106503696)) (node (lf 2214846481) (lf 680003) (lf 131407546245291) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 15906611405) (lf 16712007896)) (node (lf 927837190414786694) (lf 91882494649641645356941328) (lf 14966907031) (lf 3293509)) (node (lf 88520954929301) (lf 31339772813337) (lf 1908965) (lf 10201464856)) (node (lf 105563922038928) (lf 1745101) (lf 1067481769849749676) (lf 11677769774))) (node (node (node (lf 110512261111943) (lf 16643981413) (lf 110512261111943) (lf 110512261111943)) (lf 8633913990596238000266) (lf 1712209) (lf 1056887)) (node (lf 7674638256168252850316) (lf 32439284424723) (lf 14564270233) (lf 3211625)) (node (lf 50029859659787) (lf 270248416591036442) (lf 131407277777063) (lf 133051376877596)) (node (lf 1384611) (lf 1646665) (lf 64329148424243) (lf 128655075131446))) (node (node (lf 13624500363) (lf 1433647) (lf 63228026200147) (lf 3350935)) (node (lf 7748434236364146507923) (lf 8929043885775664726162) (lf 6241820701) (lf 3219847)) (node (lf 121506840682645) (lf 35738221912093) (lf 108807456308923179341512744) (lf 917534)) (node (lf 88859811120682653817520134) (lf 14027399305) (lf 13724904574675183108148) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 917571) (lf 1204363) (lf 1204363)) (lf 3288670217) (lf 6241755211) (lf 66528440295481)) (node (lf 43432789794823) (lf 62125695688749) (lf 14832803989) (lf 3244337)) (node (lf 10268893319) (lf 531455546046693414) (lf 63229100089443) (lf 95667712540696)) (node (lf 2214830097) (lf 1728707) (lf 1071986469458690250) (lf 1335408))) (node (node (node (lf 10134610055) (lf 15435874394) (lf 10134610055) (lf 10134610055)) (lf 102816082665643) (lf 1695823) (lf 8255332411)) (node (lf 2951695242168969052172) (lf 97318524493969) (lf 122060287819926) (lf 3293511)) (node (lf 119307280490633) (lf 31339772715033) (lf 65427989127267) (lf 10469269532)) (node (lf 811043) (lf 1630279) (lf 16040911055) (lf 11677859886))) (node (node (node (lf 900812294652502150) (lf 133056342933606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 5436465169) (lf 1949918)) (node (lf 3422740499) (lf 92487031319405306755432466) (lf 1117012018828214424) (lf 3309933)) (node (lf 85772310036618) (lf 102816351084699) (lf 127008828350631) (lf 11677319198)) (node (lf 1482921) (lf 5973352521) (lf 4501537042520553046066) (lf 105565599039546))) (node (node (lf 9887797121271134789642) (lf 26391433527310) (lf 14295916691) (lf 3244301)) (node (lf 86321931657363) (lf 4094074931) (lf 14832738461) (lf 10939924496)) (node (lf 990879889489084564) (lf 35737953509409) (lf 128108608430249) (lf 12214255651)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 136905641320629) (lf 12885729344)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 7315628109) (lf 4722911483303528562744)) (node (lf 96216999387271) (lf 62126769446959) (lf 14564352199) (lf 3211577)) (node (lf 819738705199775878) (lf 100617327796375) (lf 8634112179769926238370) (lf 10201096216)) (node (lf 4362346513) (lf 827477) (lf 1071985919098699946) (lf 16644333688))) (node (node (node (lf 13355901063) (lf 16643981402) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 423381800648753166) (lf 16443613405)) (node (lf 97317584773263) (lf 864788446912544936) (lf 5973385241) (lf 3162451)) (node (lf 972861642219094152) (lf 35737953443865) (lf 531481937547378758) (lf 105563585773596)) (node (lf 1859747) (lf 113812943986823) (lf 62129722695761) (lf 105565330604086))) (node (node (node (lf 10403029131) (lf 136355146301546) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 7583965201) (lf 1056881)) (node (lf 10403094675) (lf 102816485367955) (lf 4501428942933745877066) (lf 3277173)) (node (lf 1286173) (lf 12550750362) (lf 1044962122311188646) (lf 548894)) (node (lf 1876149) (lf 5973286921) (lf 134706483716275) (lf 12482986042))) (node (node (lf 112710479093899) (lf 97318524510351) (lf 5973385299) (lf 3277077)) (node (lf 954848893111279762) (lf 7852204085) (lf 778319) (lf 105562780467216)) (node (lf 1318945) (lf 12953452704) (lf 1117020815994978472) (lf 12886237248)) (node (lf 127005875364007) (lf 58829979639883) (lf 16712114357) (lf 12885819456))))) (node (node (node (node (node (lf 155655) (lf 737347) (lf 155655) (lf 155655)) (lf 8486322021408760414342) (lf 113813212455051) (lf 8121147447)) (node (lf 1171471) (lf 792729753094504590) (lf 14564368595) (lf 3260709)) (node (lf 17044108140551) (lf 16443154581) (lf 1827023) (lf 128652524994576)) (node (lf 35736342749209) (lf 1597507) (lf 549498535348355114) (lf 737315))) (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 13758980237) (lf 16712106216)) (node (lf 783705509597364358) (lf 62126769446953) (lf 14967005383) (lf 3195205)) (node (lf 3246771085906328846344) (lf 12282282134) (lf 893029) (lf 15369175064)) (node (lf 88521156264080) (lf 1679561) (lf 15906726093) (lf 13087653934))) (node (node (node (lf 9740205152083657170950) (lf 1876080) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167022219) (lf 8781650092566125297806) (lf 16376496348)) (node (lf 6493974569610265067656) (lf 1466419) (lf 16711885013) (lf 3162467)) (node (lf 50029859676187) (lf 67624059232299) (lf 128108608643271) (lf 126454307012636)) (node (lf 827437) (lf 127007486173319) (lf 576522881690370096) (lf 12214640694))) (node (node (lf 13624270987) (lf 15906250925) (lf 114912791167120) (lf 3285391)) (node (lf 12013756563) (lf 133602945163411) (lf 6241869909) (lf 3309943)) (node (lf 86322065875085) (lf 35738222026781) (lf 62129454243913) (lf 1875998)) (node (lf 30239724199943) (lf 13490512009) (lf 134156727763122) (lf 12483166266)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 2751782921) (lf 1053954476615417994) (lf 13798705064518622167094)) (node (lf 25840603750411) (lf 1071952929991475342) (lf 16443449557) (lf 3211559)) (node (lf 100615582834835) (lf 65424767508519) (lf 576512435524599840) (lf 85772107743256)) (node (lf 4362346527) (lf 811075) (lf 130307900334251) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 136353267253326) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 14832738445) (lf 136905574121688)) (node (lf 927837190347636870) (lf 106114751783085) (lf 122060287918278) (lf 3342661)) (node (lf 84122774184073) (lf 35737953558569) (lf 1941733) (lf 133051108442136)) (node (lf 319523) (lf 1876173) (lf 16040943847) (lf 15369355310))) (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 5436465229) (lf 1007735)) (node (lf 7674638256168252850312) (lf 63225878470707) (lf 16711884953) (lf 3309929)) (node (lf 50031738740763) (lf 549472143847866394) (lf 128108608413863) (lf 136349911810076)) (node (lf 1417379) (lf 5973286983) (lf 65428660052019) (lf 12214730806))) (node (node (lf 7453250302387237781643) (lf 26941189349415) (lf 63228026183699) (lf 3211529)) (node (lf 29138736029715) (lf 8929061900174174208146) (lf 6241755165) (lf 83572547584016)) (node (lf 121506840682637) (lf 11658617006051033448476) (lf 108807751456828358694338600) (lf 16241279006)) (node (lf 100617059377319) (lf 15638143177) (lf 13724918087123332661300) (lf 13087801408)))) (node (node (node (node (lf 1335435) (lf 1597552) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 6241787981) (lf 66528440164409)) (node (lf 43433863667727) (lf 35737416622121) (lf 16443416725) (lf 3326257)) (node (lf 12282175639) (lf 531455546046693398) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 4362346525) (lf 1859779) (lf 1071986469458690218) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 15704342618) (lf 11208351879) (lf 11208351879)) (lf 96218878664843) (lf 423382350740144198) (lf 8255266907)) (node (lf 2951695242168969052168) (lf 106114751783057) (lf 122059885166742) (lf 3342663)) (node (lf 720660063086346376) (lf 66524279136281) (lf 65427989127239) (lf 95667980976156)) (node (lf 1368227) (lf 56630151028807) (lf 16040911023) (lf 133052584837166))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 62127843434513) (lf 8658034801)) (node (lf 5570453523) (lf 102816619602099) (lf 51133398278219) (lf 3285391)) (node (lf 102265051635858) (lf 102816283967642) (lf 131407143297191) (lf 12214255646)) (node (lf 1876137) (lf 7047094345) (lf 4501528034770401509426) (lf 12482797626))) (node (node (lf 86321394720907) (lf 26391433494542) (lf 16309182611) (lf 3293453)) (node (lf 117108257235091) (lf 3557187605) (lf 121510263619740) (lf 95667175669776)) (node (lf 990879889489084556) (lf 576496490458316832) (lf 136904835670185) (lf 12215148598)) (node (lf 127005875314855) (lf 1663051) (lf 16443662549) (lf 15369502784)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 6241755149) (lf 4722911483303528431672)) (node (lf 113809185431687) (lf 62125695688721) (lf 14564352151) (lf 3277117)) (node (lf 1253401) (lf 100617260679318) (lf 8929260084949279064226) (lf 13087473688)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 1941613) (lf 100067235512366))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 131405666967751) (lf 16376496348)) (node (lf 97316510998665) (lf 797232803100295312) (lf 8120901705) (lf 3211609)) (node (lf 972865490711134344) (lf 66524816023593) (lf 531481937547378726) (lf 10469531676)) (node (lf 368681) (lf 15503794375) (lf 62129454063665) (lf 12214362166))) (node (node (node (lf 11476770955) (lf 16241279088) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 114912858316945) (lf 8657969217)) (node (lf 12013707411) (lf 133603213615283) (lf 4501428942933745877018) (lf 3309941)) (node (lf 3394471143134332141588) (lf 102816283967642) (lf 1071984270166769830) (lf 1597470)) (node (lf 1026919682631073954) (lf 7047028745) (lf 134706483585203) (lf 12483076154))) (node (node (lf 95118293082253) (lf 131403519221931) (lf 6241853525) (lf 3293461)) (node (lf 954862087250813074) (lf 4094074901) (lf 778271) (lf 13087408144)) (node (lf 18144022470681) (lf 1581232) (lf 1925227) (lf 1335363)) (node (lf 127005338427527) (lf 50033081278475) (lf 16443416757) (lf 133053792796736))))) (node (node (node (node (node (lf 286727) (lf 1597530) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 129206375243915) (lf 7986896999)) (node (lf 25840603766799) (lf 1071953480082866342) (lf 14832804051) (lf 3309861)) (node (lf 30238650343447) (lf 134152566751380) (lf 6241853521) (lf 9664593936)) (node (lf 2214846489) (lf 581699) (lf 549497984988561450) (lf 1335386))) (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 14832771277) (lf 16712106200)) (node (lf 927820697673220230) (lf 62126769446929) (lf 14967005335) (lf 3227973)) (node (lf 3246879176145877778452) (lf 100617260679318) (lf 958565) (lf 126454038577176)) (node (lf 105563922071704) (lf 1745097) (lf 15906726061) (lf 113261375242286))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 6862972516324592599178) (lf 8781650092566125265038) (lf 16376496348)) (node (lf 7674566190327676371080) (lf 32439284441139) (lf 14564368537) (lf 3309923)) (node (lf 50031738724379) (lf 67624059232283) (lf 128108608643239) (lf 128653330300956)) (node (lf 827445) (lf 15503777927) (lf 1990771) (lf 15369420854))) (node (node (lf 11476885643) (lf 15906218125) (lf 114912656949392) (lf 3293443)) (node (lf 14161240211) (lf 133603213598867) (lf 6241869901) (lf 3342711)) (node (lf 121506572230805) (lf 33539064504349) (lf 62129454243881) (lf 15435874334)) (node (lf 56628540203047) (lf 14564335817) (lf 133605831098546) (lf 133053390143546)))) (node (node (node (node (lf 1335431) (lf 15704342595) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 1053955576127045770) (lf 2039929)) (node (lf 43432789794827) (lf 1450033) (lf 14564368533) (lf 3162411)) (node (lf 10268893331) (lf 65424633258023) (lf 576512435256164384) (lf 10200793112)) (node (lf 35736342732825) (lf 1630403) (lf 130307900137643) (lf 15704809578))) (node (node (node (lf 11208302727) (lf 827482) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 15906480269) (lf 8255332459)) (node (lf 1187857) (lf 97318524526737) (lf 122060287918230) (lf 3162439)) (node (lf 119307817394327) (lf 35737953558553) (lf 2007269) (lf 136349643374616)) (node (lf 352291) (lf 1876181) (lf 16040943823) (lf 126455514972206))) (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 5436465225) (lf 70376932425822)) (node (lf 7674638256168252833928) (lf 63225878437907) (lf 136903762026649) (lf 3342697)) (node (lf 102814874558611) (lf 549472143847800858) (lf 131407143526599) (lf 286750)) (node (lf 1482915) (lf 7047028807) (lf 67627683438643) (lf 133053121708086))) (node (node (lf 1155085) (lf 26941189349391) (lf 12470512450370236071954) (lf 3227913)) (node (lf 46730922074131) (lf 1482805) (lf 12839352759550854397980) (lf 85771570872336)) (node (lf 720662262378037388) (lf 1581121) (lf 136904835915977) (lf 16643981342)) (node (lf 96218610196615) (lf 14564270217) (lf 16712114419) (lf 113262583201856)))) (node (node (node (node (lf 1597579) (lf 16241279043) (lf 1597579) (lf 1597579)) (lf 7046897705) (lf 7315529805) (lf 66527500640313)) (node (lf 96216999387275) (lf 62125695688745) (lf 9003002018649834406036) (lf 3162419)) (node (lf 12282159251) (lf 531455546046595094) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 2214797329) (lf 827465) (lf 1071986469458493610) (lf 16241680498))) (node (node (node (lf 13355835527) (lf 917594) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 423382350740144142) (lf 8255266875)) (node (lf 88520417992845) (lf 106114751766673) (lf 1777753) (lf 3244363)) (node (lf 7969714099905612644488) (lf 35737953542169) (lf 65427989127207) (lf 100066027552796)) (node (lf 1400995) (lf 12027736542807803314182) (lf 16040714415) (lf 136351119769646))) (node (node (node (lf 2885804043) (lf 15704391786) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 7583965261) (lf 1056889)) (node (lf 3025491222364862709779) (lf 100617462112403) (lf 67626206978123) (lf 3178869)) (node (lf 102265051635850) (lf 12550815914) (lf 1071984270166999238) (lf 12482723870)) (node (lf 1482925) (lf 5436416009) (lf 4501537041969656250418) (lf 13087752250))) (node (node (lf 95117487743115) (lf 25841342136334) (lf 1089987672217763986) (lf 3326221)) (node (lf 99516339658901) (lf 7852171315) (lf 1826911) (lf 100065222246416)) (node (lf 990878240020267148) (lf 576496490458251296) (lf 1117020816129425608) (lf 12482723875)) (node (lf 127004935774343) (lf 50033081294923) (lf 16443662517) (lf 126456722931776)))) (node (node (node (node (lf 1105927) (lf 13825163342) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 14027432139) (lf 4722911483302723125304)) (node (lf 113811198713999) (lf 35737416605713) (lf 14967054535) (lf 3326269)) (node (lf 48932092846101) (lf 12282380454) (lf 8929278099347788546210) (lf 113259898847256)) (node (lf 106113677893785) (lf 1646787) (lf 62129722712141) (lf 102266258800686))) (node (node (node (lf 7305658333200028598407) (lf 15436914790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082649227) (lf 8781650092566125297862) (lf 1999084)) (node (lf 114910844559501) (lf 864788446912544912) (lf 5973286937) (lf 3277145)) (node (lf 972865490711117960) (lf 66524816023577) (lf 531481937547149350) (lf 113260167282716)) (node (lf 434217) (lf 13490512007) (lf 576522881959002192) (lf 13087719478))) (node (node (node (lf 13624254603) (lf 16643981424) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 114912858284177) (lf 1056833)) (node (lf 10403111059) (lf 133602810945683) (lf 4501428942933745811482) (lf 3342709)) (node (lf 3394471143134332141580) (lf 102816283967642) (lf 1071983720075411622) (lf 13825064990)) (node (lf 1368103) (lf 14027399367) (lf 133605898215603) (lf 15369453626))) (node (node (lf 112710479126669) (lf 131403519221927) (lf 7852466261) (lf 3178789)) (node (lf 954862087519248530) (lf 7852236853) (lf 6376087631) (lf 113259361976336)) (node (lf 35736342749213) (lf 1581216) (lf 59930564976683) (lf 1597603)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 9150688575524852891828) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876163) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 129206509461643) (lf 7986896951)) (node (lf 43432789811215) (lf 1071953480082866318) (lf 16443416787) (lf 3326245)) (node (lf 30238650327059) (lf 1499191) (lf 576512435524665424) (lf 133050571571216)) (node (lf 35736342749201) (lf 614467) (lf 131407546245347) (lf 1876131))) (node (node (node (lf 4765048839) (lf 13825343566) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 15906513101) (lf 136905574121688)) (node (lf 927837190414786698) (lf 91882494582086001678942224) (lf 14161600663) (lf 3260741)) (node (lf 3246879176145877778440) (lf 35737953558581) (lf 1876195) (lf 128653061865496)) (node (lf 105563922071696) (lf 1876169) (lf 15906480301) (lf 11677679662))) (node (node (node (lf 92919001325703) (lf 16242221170) (lf 92919001325703) (lf 92919001325703)) (lf 8633859947400709554314) (lf 8781650092016033906830) (lf 1056891)) (node (lf 7674638247921714299016) (lf 63225475784723) (lf 16711885001) (lf 3342691)) (node (lf 50029859659795) (lf 67623924949035) (lf 131407277777095) (lf 10469900316)) (node (lf 10773348927599370633250) (lf 8486430125394151096454) (lf 67627817787443) (lf 126456051843126))) (node (node (lf 13624369291) (lf 1062946280693907596) (lf 1728595) (lf 3326211)) (node (lf 14161436819) (lf 6863008549520194945170) (lf 6241869853) (lf 3187075)) (node (lf 121506572230797) (lf 35738221977629) (lf 66528037642313) (lf 15704342558)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 2007157) (lf 136351925076026)))) (node (node (node (node (lf 1597575) (lf 15705071722) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 1679437) (lf 66528440295513)) (node (lf 25840603750407) (lf 35737416622125) (lf 16443482325) (lf 3326251)) (node (lf 100615582834823) (lf 252231819058266134) (lf 1859683) (lf 10939990040)) (node (lf 2214830105) (lf 1663171) (lf 131407411962027) (lf 917539))) (node (node (node (lf 13355786375) (lf 1876058) (lf 13355786375) (lf 13355786375)) (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 8255332443)) (node (lf 2951623176328392572936) (lf 106114751783081) (lf 118761350283414) (lf 3211591)) (node (lf 119307817394325) (lf 66524816023607) (lf 1892455) (lf 10469228572)) (node (lf 417827) (lf 1026937276964864194) (lf 16040943791) (lf 128654538260526))) (node (node (node (lf 900812294115631238) (lf 15435956326) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 7583965263) (lf 1958111)) (node (lf 3422724115) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3244397)) (node (lf 102814874558603) (lf 549471593488007194) (lf 131407143526567) (lf 1335326)) (node (lf 1417385) (lf 4899528713) (lf 4501537042520553046098) (lf 136351656640566))) (node (node (lf 9887797121270329483274) (lf 26391433527334) (lf 16309199059) (lf 3293449)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 14832803997) (lf 9663922192)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 136904835915945) (lf 11678277678)) (node (lf 127005338443943) (lf 15638012041) (lf 136905641320661) (lf 12885639232)))) (node (node (node (node (lf 1335443) (lf 16241942642) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 5436448781) (lf 4722911483303528562776)) (node (lf 113809185431691) (lf 35737416622097) (lf 14967054547) (lf 3277107)) (node (lf 12282159239) (lf 531454995955236886) (lf 133606435250403) (lf 105563317338136)) (node (lf 4362346521) (lf 827469) (lf 1062978719843958954) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 16241279066) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 423382350740111374) (lf 8255135803)) (node (lf 88520417992841) (lf 106114751733905) (lf 8120901717) (lf 3293515)) (node (lf 972865490711134356) (lf 66524816023605) (lf 65427854876743) (lf 102265050841116)) (node (lf 1466531) (lf 13893181639) (lf 1076488969238724782) (lf 102266795671606))) (node (node (node (lf 5033517067) (lf 133056611369066) (lf 5033517067) (lf 5033517067)) (lf 4094009357) (lf 7583965257) (lf 8658034753)) (node (lf 10134659219) (lf 133602945179827) (lf 67626206978075) (lf 3195253)) (node (lf 102264984453258) (lf 12550815898) (lf 1071984270166999206) (lf 12885426206)) (node (lf 1876141) (lf 7047159881) (lf 134706483716307) (lf 113262180548666))) (node (node (lf 112709673787531) (lf 97318524510375) (lf 1744981) (lf 3178773)) (node (lf 117108525703317) (lf 4094107701) (lf 778331) (lf 102264245534736)) (node (lf 990879889489035404) (lf 576496490189815840) (lf 1049465172316979368) (lf 12483584058)) (node (lf 100617059360903) (lf 58829174317131) (lf 16712114389) (lf 128655746220096)))) (node (node (node (node (lf 2617319431) (lf 13825253454) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 14832738507) (lf 136905641238745)) (node (lf 113811198697611) (lf 62126769446957) (lf 14967054487) (lf 3350935)) (node (lf 48932092846089) (lf 12282380438) (lf 827491) (lf 10201284632)) (node (lf 106113677893777) (lf 1679555) (lf 62129722712109) (lf 105564793733166))) (node (node (node (lf 13745036271623) (lf 15705350250) (lf 13745036271623) (lf 13745036271623)) (lf 129205167055019) (lf 8191291231262545068174) (lf 1999068)) (node (lf 114910844559497) (lf 864788446912512144) (lf 8120901657) (lf 3244381)) (node (lf 1269787) (lf 94300641405253634983526424) (lf 531481387455791142) (lf 10469720092)) (node (lf 827433) (lf 15503843527) (lf 576522881959002160) (lf 113261912113206))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 114912791199944) (lf 3162371)) (node (lf 12013723795) (lf 102816619585683) (lf 4501428942383386017818) (lf 3162487)) (node (lf 88521223397525) (lf 35738222026805) (lf 1908841) (lf 737310)) (node (lf 30239724216359) (lf 14564270279) (lf 134156727894226) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 96218744414351) (lf 7852499029) (lf 3195173)) (node (lf 1237015) (lf 12148170901) (lf 6376087583) (lf 9664413712)) (node (lf 2214846493) (lf 12953452704) (lf 549498535348551754) (lf 13825064995)) (node (lf 6715398561535624495238) (lf 99740291233316286277107722) (lf 8121147507) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7a430c5230b41 0x1be2431c29b054a 0x1bce43186f30532 0x113c431c4f90865) (w 0xe141c5853890cb 0x21a61f283ae90cf 0x9c2435c6010a71 0xa5c1bb486d810a)) (q (w 0x21c60f2853e90df 0xdd2439c4bf0e49 0x12fc394487586c6 0x184051487790ba) (w 0x21ee22d844290f3 0xdda439c87310a5 0xf94268487d854a 0x220628b855490ff))) (q (q (w 0x185a441c4c9075d 0x1432442c5610c02 0x22260c5888789f6 0x1c02445c6370c99) (w 0x1bba446c84f08b2 0x1932447c76908b2 0xcbc18848918c02 0x22560ee853a9127)) (q (w 0x225e1c783930b21 0x111244cc21b0af1 0x1074434489b8062 0xeba44fc445113b) (w 0x1b3a450c45b08ba 0x168434086cf8dc2 0x168436786a49147 0x8fc14545a18736)))) (q (q (q (w 0x43c0fb83228d9f 0x229e1708354914b 0x1d1a454c29906ed 0x1d1a455c83509ce) (w 0x65428648ad86c6 0x44425848af88b2 0x18cc31a87d89163 0x227e44f84469167)) (q (w 0x22d630086030f8d 0x22d43e7860910a5 0x213c0f987ca916f 0x13dc27d875e9173) (w 0x22f611682709177 0x143430ac6150b85 0xb9400d48bf86ee 0x145c41848c1836e))) (q (q (w 0x230e2ff8601106e 0x19f434ac6e70d29 0x9ba167c1c7059e 0xb402848c58532) (w 0xf741f284b0918f 0xec1dd82009193 0x23362b0853c9197 0x1652467c5610c39)) (q (w 0x12c2468c28700c6 0x18f2469c6510aa6 0x132c31448d584be 0x236627d850a91af) (w 0x1e1640287850035 0x236e3ec814d029e 0x1de63f587790035 0x1dde3ea87770035))))) (q (q (q (q (w 0x1a1c1cd86690d55 0x237e1df843c91bb 0x1942441c4c51105 0x440a948e18b6a) (w 0x1e1c00d415382aa 0x14ac296863a82ab 0x20ac30187be8f0f 0x1ef43b9801a91c7)) (q (w 0x239611982868ee7 0xc92473c2ab06fd 0x132c31248e983f2 0x1a64374867e91d7) (w 0x198c34b48ed838e 0xe6a331c68305a2 0x14b431e46978d42 0x180c3b648ef8a56))) (q (q (w 0x1a1a479c75311e3 0xa2a334c1c70cd2 0x17b4312468780be 0x234e469832491eb) (w 0x23de1bd825b06a9 0x23e6293852d0bc1 0x23ee1ab806506a9 0x12ca47ec23f0509)) (q (w 0x165247fc38d0722 0x17fc3fd4901847e 0x180c3fe49038ffa 0x228c0e349058f72) (w 0x241e2f685e09147 0x1112484c5170b25 0xedc222490b877e 0x243e2f68620921b)))) (q (q (q (w 0x1db2488c6590ed1 0x19543fe49138caa 0x10dc41349158cba 0x10f403180a2922f) (w 0x18dc4194919888a 0x156a48dc8b30fc2 0xa2a48ec1f90b66 0xd8c3a1491f83f2)) (q (w 0xd8c3f249218fbe 0xe4c2ae49238e92 0x23b419f4925871a 0x8f4343835891db) (w 0x1e8c00d46878c9e 0x59407e49278ede 0x6a0b2c0d90922 0x1d9a248c8010f02))) (q (q (w 0x3f23c0c76b0a22 0x14b42ef492985fe 0x8f4143492b8a4e 0x11c4256492d813e) (w 0x6cc100492f898a 0x1d940a087428403 0x195442e49318fbe 0xb4c1aa49338cb2)) (q (w 0x14a42968622926b 0x42c16f831e926f 0x19c2ca851c9273 0xea4232493b802a) (w 0xf0c222493d874a 0x1f040f28830927f 0x250e25f861a9283 0x251611282c306a9)))))) (q (q (q (q (q (w 0x197a4a3c22504e9 0x71c003867d0dce 0x252e08283149293 0x3f24a6c28d04e5) (w 0xb0c18d494f891a 0x198432f800692a3 0x198622c85c08cbf 0x11124a1c3331285)) (q (w 0x11242e049538072 0x255e196831492ab 0x1cb24acc28d06ed 0x1ed24adc32d065e) (w 0x146a4aec7e7045a 0x166228dc1b90a4e 0x16624afc06500ce 0xdda4b0c06100c6))) (q (q (w 0xa6c2e14963865e 0x259e2f3863a92cb 0x170a4b4c5e70c7d 0x25b62b0896b8532) (w 0x9c24b7c32f0ead 0xb2c2ea49718106 0x25ce2cd85c08597 0x17f24bac29b04e1)) (q (w 0x79413949778916 0x25ee082831292f3 0xa1a4bec3010c7d 0x166c320497f842e) (w 0x260e16183109303 0x1ae24c2c48f0c81 0x1702350c6a10dce 0xa5c38246b9851a)))) (q (q (q (w 0x9a414c89878f62 0x261e37989869313 0x8124c5c3330ff9 0x12c24c6c5b50b62) (w 0xefc223498f876e 0x16c446f49918b62 0x264e2b0861891bf 0x265601b803b0965)) (q (w 0x10fa4cbc489075d 0x12b24ccc0330076 0xf04259499b87be 0x267e161834e933b) (w 0xaf615f81cf0579 0x18a215fc55f0a79 0x15842df453d8abe 0x268e120828a9343))) (q (q (w 0x6a4d2c1ff0aad 0x1462387c71b0e1e 0x25224d3c5b30b5e 0x6a162c2c50592) (w 0x143c2f041c98392 0x26ae17083249353 0x9ca4d6c5610b85 0xb841ae49af8536)) (q (w 0x237646e81c69363 0x14624d9c5ed0c75 0x116428645198a4e 0x26de0338446936b) (w 0x22c24dcc2e1063d 0x191c1b948b19106 0x15cc26386209377 0x266e4cd84b2937b))))) (q (q (q (q (w 0x171c331c663038d 0x10ac06349bf85ea 0x16ac484442b884a 0x270627085089213) (w 0x17924a1c6031285 0xb5418f49c385c2 0x271e2ff864c938b 0x27261f383dd0ab5)) (q (w 0x17f24e5c5170bbd 0x19324e6c3010bb6 0x113c21a49cf8cb6 0xbc1f1805093a3) (w 0x274e0ce837c87c7 0x13724eac14b09b9 0x275e31983f90286 0xd524ecc3f90b09))) (q (q (w 0x114428649db8602 0x158425f861c93bb 0x140c1df84b293bf 0x16d44bf828a93c3) (w 0x19c02f844292ff 0x10042d1859093c7 0x279e22785bc93cb 0x21c4f4c4510869)) (q (w 0x27b632987b093d7 0x1e7a4f7c6590f61 0x27c60bc818b06fa 0x27ce2f784c30c49) (w 0x1ec44fac56113cd 0x139c28449f78b36 0x27ee0c2875093f3 0x27f643585610f61)))) (q (q (q (w 0x1e924ffc2431361 0x1ed43d6850313ee 0x17cc2ef4a0193e6 0x11342864a038a2e) (w 0x28065018a00940b 0x14e2501c2b70701 0x27bc5004a078abe 0x282606e831e9403)) (q (w 0x4ca355c6ab0735 0x22143d84a0b808a 0x283e2d68650941b 0x1eb2508c56110d5) (w 0x161c32849fd93fa 0x2302509c5f30bbe 0x28045094a158486 0x283650687ac9403))) (q (q (w 0x284e25580390959 0x111a50bc1970a11 0x28664ce83c10062 0x286e50983c70955) (w 0x141a50ec44f0b81 0xdc1004a1f896a 0xeba510c31d063e 0x1eac5008a238b46)) (q (w 0x52c26d4a018f46 0x289e2438624944b 0xeba514c65913cd 0x1e8c3d585a308de) (w 0x5fc2854a019402 0x28b622785069457 0x1942517c0e1063d 0x15bc3144a318b56))))))) (q (q (q (q (q (q (w 0x1a96352839a9467 0x157251ac3c30ab9 0x141a44cc5551132 0x28042f6863b09c2) (w 0x1e8c50d84b509ee 0x16b43d887a5089e 0x28e606984da946f 0x28de3d38a370ca1)) (q (w 0x286a51dc6090c99 0x52c1a74a3d941e 0x2906161831e947f 0x287a521c2e3063d) (w 0x142250fc62509c2 0x138439984b502fe 0x17b44d984f10c4a 0x280451b84f50ea2))) (q (q (w 0x28de3d587a3075e 0x28da522c21b0aed 0x134251bc7b10cb2 0x291e25584b30226) (w 0x21e2354c6a90735 0xec421e844708b6 0x16542c8850f10d6 0x28042d684011432)) (q (w 0x1ed43d587a3075e 0x2214270896690d7 0x12d4442c6530a0e 0x21ac3d28a1b089e) (w 0x15843d18a0109ee 0x1eb43d88a370f6a 0x1804329861690d7 0x21ac3d349678ac2)))) (q (q (q (w 0x2866089831e90d7 0x9542d04a4985c2 0x16f42e184bb096e 0x194c3d487a1110a) (w 0x1ec422782558ac2 0x1e942bd87ad081e 0x21ac27a87b50a06 0x1eac3d183af146e)) (q (w 0x614284486b9402 0x1c4251bc751110b 0x12d425f84ad021a 0x293604384349497) (w 0x293e32684d50869 0x21c21b4a518a16 0x1a86350839a94a7 0x2752503ca070c41))) (q (q (w 0x122431249d58c6e 0x17bc50089b314ab 0x1e8c51e4a5790d6 0x18ea51ec86b0916) (w 0x280451e886b0912 0x1e8c2d68a1a947b 0x3dc24a4a3d947a 0x28f651e8650892b)) (q (w 0x164452cc0690811 0x28ac3994a5b8b26 0x113c31d84ef09c2 0x142a4f6c9ed0f62) (w 0x27b43da4a5d89c2 0x140c3d285f30ea2 0x21ac52b8a3d09ea 0x15e44d2486b9402))))) (q (q (q (q (w 0x6c12282e3039e 0x226452c83c31182 0x17942ef83a90bde 0x1e8c3d5876f00d2) (w 0x1dbe20f86408bdf 0x1e8c3d585ef075e 0x242428b85ab0b22 0x12aa2f7ca0110d6)) (q (w 0x28343da486b877e 0x27b61968376934b 0x283618f80370639 0x231a28dc3930a35) (w 0x36c49448c78432 0x14660dc85189253 0x7fa175c1b705d5 0x6cc10241ff8366))) (q (q (w 0x17f629685fc840b 0xba228ec1b90a39 0xe4423a42e9836e 0x9160da824488eb) (w 0x91a124c1b50491 0xe3c2044247836a 0x80e0d982028813 0xb9a1e3c38d078d)) (q (w 0xe3c20542e7836e 0x16a629585a88817 0x2272206c38f0819 0x14a42ba489d871e) (w 0x15de29485768aeb 0x237a2bcc5290af1 0xdb44c348df8a06 0x26360d9898c930f)))) (q (q (q (w 0x269a4bbc52d12ed 0x14b44e649a78372 0x232e0d988ca939b 0x17a22b4c5210ad1) (w 0x197444445e98a4a 0xed61c283b4947b 0xff21ffc38707fd 0x6b411743fd870e)) (q (w 0x15ae290856a845f 0xb422f5c5250bd5 0xe2423642d1835e 0x7a60d581e888db) (w 0x144a0f3c1ab03cd 0x6c428a45138362 0x24be086892e8a2b 0x2672496c5b51259))) (q (q (w 0x19544a1499d8a06 0x22be32c88ae9287 0xb3a4dac6591369 0x14944df42cf835e) (w 0x24ee0dc893a937f 0x143252bc65d0a11 0x14044ee4a5989f2 0x27d632c89f493bb)) (q (w 0x294a52fc4f709b5 0x19544ef4a538a02 0x22fe32b88be93bf 0x1a332c665000d) (w 0x19f40e340078cce 0x19f633f81c68ccf 0x71a33fc681038d 0x1a140e346818d06)))))) (q (q (q (q (q (w 0x1a0e351839a838f 0x182a1cdc6a70735 0x1b9430546858dc6 0x182e36f860a8d47) (w 0x1ab2353c6e70d85 0x1b9c34446ad8dce 0x1a36373868c8d13 0x1b5a305c6e70c15)) (q (w 0x1ba433e46c38dd2 0x1a0e37486828cfb 0x19fa336c6e10cd9 0x1b84352467f8dc2) (w 0x1a0636986808d4b 0x19ba1cdc6d30735 0x1b04339466f8d82 0x19ee360867a8ce7))) (q (q (w 0x1ada358c6c10d61 0x1b0433246b78d82 0x1aa636086a88ccb 0x1a3a33ac69f0ce9) (w 0x1a7c349468f8d3e 0x1a7634f869c8d27 0x6a003c69f000d 0x73400d41b38366)) (q (w 0x6e60dc801a839b 0x6a0dac1b50035 0x72c00d41b7836e 0x1a7e3bd801a8397) (w 0x6a360c74f0035 0x1e5400d46d38f16 0x1b7e3c8801a8daf 0x6a370c7990035)))) (q (q (q (w 0x1bc400d46e38f1a 0x3600681da8037 0x76a009c01303b5 0x1df40ed4017802e) (w 0x144e1c5851283b7 0x144a28ac38b0a29 0x147c28a45138a3e 0x55640381548a2b)) (q (w 0x1472372c3930a31 0x149c4d3451d8a4e 0x1ba624389cc8dcf 0x1a7a0dcc3930371) (w 0x201c0ed43838706 0x1a7e21385a883b7 0x1b4a360c75b0d81 0x205c36b46d39016))) (q (q (w 0x1b7e40986de8daf 0x1b8a370c81b0dc1 0x1bec00d46e3901e 0x1bc630188928037) (w 0x26fa37dc4f913a1 0x13fc4ea474f835e 0x1dee032893a89ff 0x277a3bec18913b9)) (q (w 0x7f4173478b8c02 0x4c00681b68f1b 0x1e56319864c8f23 0x91a3ccc3f909b1) (w 0x1940a8480780ca 0x24ee07283569127 0x111421e80630815 0x26fe19e8372934f))))) (q (q (q (q (w 0x1e944e6c5b10ca1 0x27562298a4c93a3 0x249a4eec7950f5d 0x277e0098017001a) (w 0x10d24d4c2c31351 0xf144934a4d87e6 0x298e10b831c94c3 0x2952532c3c50965)) (q (w 0x181c3264a55891e 0x29a60a284da94cf 0x1932535c59b0b79 0x29be3d98a6d8c5e) (w 0x271a35cc59b0d71 0x29ce3da8a718c5e 0x1b2a53ac0330365 0x25a430d4a778d52))) (q (q (w 0x19f4364856892d3 0x29e6316864c8ad3 0x29ee09c81f3009d 0x10ca53ec6310c99) (w 0x271c3da4a7f87f2 0x2a0e2fb86249503 0x12b2542c5f70c7d 0x39c5174a8788ce)) (q (w 0x5cc06c80fa945f 0xd42594a8982ee 0x277e3d589de9517 0x11b2546c19314ad) (w 0x1384320446d8d42 0x90c53088988d43 0x1eac48485170b56 0x29862f784731402)))) (q (q (q (w 0xed2547ca2d0f61 0x10d44328025804a 0x13c41d74a91889e 0x2a563208a9389de) (w 0x1eac3d181430e66 0x1252399c4dd0ea2 0x2a4224ac5f308de 0x16f2548c6830d5e)) (q (w 0xc8a2b3ca910ace 0x119c2554a9783e6 0x38423a4a998762 0x136a54dc4b10956) (w 0xeec2aa4a9d88ce 0x1d444f8850a953f 0x2a8e3d8844f1543 0x9621a80250865))) (q (q (w 0x1642440c5ab1101 0x2a9e2d58aa58a2e 0xbe630e82f90bd1 0x2aa62f9846f0bbd) (w 0x12c217cc2f90c2d 0x1ea45484aab8226 0x17d42f04a918f42 0x277c557c2d7155b)) (q (w 0x145c44085a50ae2 0xeec54883f90f5e 0x2a463d687b30792 0x28043d783f90acd) (w 0x1e843d4859b1522 0x138c2728a730f66 0x180c3cd86011546 0x1ec422787b50c9a)))))))) (q (q (q (q (q (q (q (w 0x159e55184e10c82 0x10ce20984110865 0x13b2539c33b038d 0x312276c6a50d7e) (w 0x45c53244238846 0x29961d884b08d7f 0x2a4620c84110afd 0x12aa366c6690d99)) (q (w 0x62c1b94aa38776 0x159e2b387a69563 0x221a559c9290271 0x259a55ac44f030a) (w 0xf842ab4ab78bce 0x113c2864ab98aba 0x296a55ec7b11577 0x2afe28b8aa5083e))) (q (q (w 0x12c2560c5d90c79 0xef41d74ac3878a 0x1ebc5008640958b 0x1e9c31787b30c66) (w 0xb6c2f04ac78ace 0x16944ef8ac98bea 0xeec4408a5b0ae2 0xe8c3d185170b56)) (q (w 0x158453586409597 0x2b1c56587ad159b 0x1ed421887b1089e 0x18bc3d986370f3a) (w 0x159c3d386330f5e 0x2b3e2ec831e958f 0x952568c5d70c79 0x1eb41d78255881e)))) (q (q (q (w 0x17bc5308a0108de 0x1ebc3da87ab0f46 0xd62569c7b10f66 0x2b5e1218ad5829e) (w 0x1c4423988b1124e 0x141c25a84bf0956 0x2b4c1d183a509e6 0x13843da87ab0f46)) (q (w 0x27f2569c7b30f5e 0x103c35486c50a2a 0x2a3c1d784bb096e 0x1e8c2f78a6108de) (w 0x1ed43d087a90f56 0x18cc3d786370f3a 0x292a362c62f0f66 0x2a3c56b892708e6))) (q (q (w 0xe8c1d283bd09e6 0x113c56983b10d8a 0x18dc3ce87b50f62 0x18bc3d986330f5e) (w 0x2b1c27085670f4e 0x1eb422782548d8b 0x11bc55f87b1075e 0x1eac3d185ef1402)) (q (w 0x18bc3d987b50862 0x159c3d386330f5e 0x956362864f158e 0x17be088810d124d) (w 0x5343d4c0f101d1 0x12bc1de89271182 0x12d425f87110bde 0x1e8c3d8844f0a0e))))) (q (q (q (q (w 0x18bc3d984e10f6a 0xe941d184f315ae 0x18cc3d78ac704aa 0x159c3d386370f3a) (w 0x27dc5688a5a8a0f 0xe8c56587ad0a0e 0x1ebc362864f04aa 0x18bc319879d0f66)) (q (w 0x1e8c2b387a70c6e 0x155212ac7b50862 0x24ea283c55f0762 0x8e41ac456781ce) (w 0xe941ee8a9a8bdf 0xe941dd8a9a8d8b 0x24ee170831c8f3b 0xdea4fbc3f90869))) (q (q (w 0x28062e189fd851a 0x142a525c6050c99 0xef42584a5b889e 0x155401d81fe94c3) (w 0x12d42864a8f8aae 0x2276241889c958f 0x2b2e26384c3075d 0x2a7a568c4b51479)) (q (w 0x45c5614a9f8ada 0x133c26683ae95a7 0x1224212886895b3 0x2b6e2b6862890d3) (w 0xc8a56ec5a50c81 0x18a456fc4b10a96 0x17e43114ae18226 0x2b962fc863e95c7)))) (q (q (q (w 0xba2573c68b03cd 0xd54574c35901c6 0x2bb604180c695d7 0xc92577c5ab0a35) (w 0x152c2574af185be 0x18a43128323090e 0xb4c1ab4af38226 0x17e451989de95eb)) (q (w 0x2bde2708add0c4a 0x2be63d98a6d0f4d 0x1ec42278af71541 0x12c09d4aa184aa) (w 0x1e9c3178a4a95ef 0x2a8655087ad0f66 0x19043d8844f14d5 0x1cca57dc55f09c2))) (q (q (w 0x1ec457d89e70b36 0x2be430287ad0ada 0xfe43d9862f0abe 0x9543d38aa10f5e) (w 0x279e2d386408e67 0x1cce399862904a9 0x2af2550c5450645 0x27c63a889f1096a)) (q (w 0x12742aa47338e66 0x17c62f88624957b 0xeba57cc19714ad 0xb841ab4afb884a) (w 0x2bfe03d80c295fb 0x95439989f111e9 0x1cce1708a2084ab 0x27c612a8a0f0f49)))))) (q (q (q (q (q (w 0x1552580c21f0aed 0x18ea581c5b1077e 0x1eb446f841f0842 0x21a456e4b058c0a) (w 0x10040f988df13be 0xefc571851d0ab6 0x1eb43cd85b11606 0x2b2c3d986050c0e)) (q (w 0x1c424efc7a30f56 0x28de25a84cb146e 0x2a6a583c401075d 0x1eb443583bf144e) (w 0x12c2513c7b30c0a 0x29ba44dc3c11136 0x28dc12a87a5144e 0x175417a85ea946f))) (q (q (w 0x169431e4b098b9e 0x274612a89d09617 0x1e9a542ca85075d 0xedc54d4a37946e) (w 0x1842214b0d874a 0x16b42038599161f 0x3ce07980e89623 0x1ecc3d7862d1501)) (q (w 0x13ca51bca3713e2 0xa8c3344a81874a 0x2c561bb8b13853e 0x7fa58bc3f30885) (w 0x67c1be4b198066 0x27ec47587109637 0x28dc3da85ed0a12 0x2c7620f899693f7)))) (q (q (q (w 0x1e9432885ad13b9 0x1e9c3d6860104aa 0x136a4e8c9fb13a2 0xf8421e49dd950e) (w 0x11cc08a84ac887b 0x12d447a8a3693f7 0x2aaa51bc7b513a2 0x180c3d6879b077e)) (q (w 0x100443d479b8c02 0x1c443cd864c90f7 0x9543d284b5097e 0x27c43d787a70c66) (w 0xdf2388c9d1146e 0x15b4310479b82f2 0x95428187a48f5f 0xf0c2ad47118e22))) (q (q (w 0x109c58243c383fa 0x277c565861f0c8a 0x1e8c2ff87b5144e 0x1eae28187b30f56) (w 0x21aa4e8c48308e9 0xefc28184b101c2 0x27c628189cc93bf 0x289e07280dd13c1)) (q (w 0x13843d387ab14dd 0x1e9e12a87a50e22 0x1eae2aa83eb1131 0xbe635486db05f1) (w 0x26962f385ed1349 0x1e9451bc5030ca1 0x2b343d84a6f84aa 0x1c443d6850509c2))))) (q (q (q (q (w 0x2a1e270863e8f5b 0x1eb43da47118e22 0x1e9e3d385ed134a 0x1c423d6c3a90b51) (w 0x1e9453785b10f4e 0x1124443425584aa 0xedc23984aa8e23 0x269646083568f4f)) (q (w 0x18fa537c5f90c49 0x27bc12a4acd8bea 0x27be131863c84ab 0x2262582c44f0b85) (w 0x3840d94b1f8a2e 0x7ec28c4b21806e 0x12c228cc23f0512 0x1a341174b238782))) (q (q (w 0x18cc3e44b258cce 0x2ca611e8358964f 0x1f3a595c22504e1 0x113c45f4b2d867a) (w 0x2cc614c88be965f 0x6d2599c4e70a15 0x12fc2864b3580ca 0x2ce628b8598966f)) (q (w 0xf042588483113d 0xa941ba4b3b933a 0x2cfe0498270967b 0xdd25a0c4b711b9) (w 0x139c5464b438532 0xd7c19a8372951b 0xa3c14981c6968b 0x5c0098772968f)))) (q (q (q (w 0x6244da4b498f8a 0x2d3619e83769697 0x177a5a4c00d1691 0xa225a7c48b0906) (w 0x8fc1ac4b518132 0x2d5628b8b4e96a7 0x111a5abc1a70265 0x80c1454b59813e)) (q (w 0x7bc2ab497f92fe 0x2d7620e840a96b7 0x16642c984210811 0x2d263e28b4896bf) (w 0x19325b0c6590c99 0x8741f14b638cba 0x5da5b2c0c50192 0x19025b3c17301b2))) (q (q (w 0x25c3b94b6984c6 0x7bc1424b6b8136 0xd64071835496db 0x2dc61fc84dc96df) (w 0x1b6e17a86db0bd1 0x16020c8c1910e5d 0x26c21f4b73845a 0x26c2224b758782)) (q (w 0x7741394b778782 0x1616287858496f3 0x170a5bdc30105d1 0x2c842584b7d854a) (w 0xccc4a54b7f8956 0x2e0e4e884b09703 0xb9a5c2c0df036d 0x2e1e2f285df0602))))))) (q (q (q (q (q (q (w 0x14fa5aecb5d0889 0x22742584b898a22 0xf7c1e3489d888a 0x25225c5c4b3095a) (w 0x7e41914949849a 0x6d40d9828a971b 0x157410d81fe971f 0xa6441a4b918aaa)) (q (w 0x2e560cb871e9727 0x12c23d4c4730f51 0x2e5e1e0899d0906 0x2e4249fc5b1127d) (w 0xf142ae4b998776 0x2e761df855c9737 0xeba5cfc3b10a7d 0xefc5c84ba18776))) (q (q (w 0x744175831e9747 0x9ba5d2c3230402 0x10a42794ba78536 0x2eae31f863d1753) (w 0x16fa5d6c29b0ded 0x212a5d7c6290abe 0x1a343334bb1926e 0x2ed614c89ec9767)) (q (w 0x149c2948b031079 0x2ee6180863c976f 0xefc4c8889d13c1 0x2eee1df855a913b) (w 0x1572532c4b514c9 0x12c25dec033006a 0xa641384bbf8776 0x2f0e0ee826e9783)))) (q (q (q (w 0xdd258bc449162d 0x14442c04bc5852e 0x2f262a58200978f 0x2b2a5e5c5a30c79) (w 0x177c5e58bcd8722 0x18943068bb10bda 0x10842cc4bcb8bda 0x114c5be4bcf8b26)) (q (w 0x24c3774b7d8cb6 0x21437e40898112 0x170a044c0890eba 0x196455d4bd188a6) (w 0x1d5c0c486f897a7 0x2f5e0c2875e97ab 0x2f663ae81410e79 0x1f8c3b481410e8d))) (q (q (w 0x113c14c87ec97b7 0x1d5a5eec5bd0b7e 0x268a5efc7ed0126 0xacc3fd49a38b5e) (w 0x3436b4be18e0e 0x325f1c8470026 0x1e425f2c2af0556 0x5a5f3c2af0556)) (q (w 0x343c24be98ec6 0x6cc1424beb8026 0x76c009800d036a 0x1b043b1801297db) (w 0x2fbc3b1800c97df 0xfe437d4be997d2 0x2fc627387c097df 0xa1c142805f14e9))))) (q (q (q (q (w 0x2fb25f9cb6f14eb 0x2fcc1ac4bed802e 0x11d25fac23117e7 0x123c2fe4bf7890a) (w 0x1de25fcc6410c7a 0x1fcc0068013002e 0x2ff61fc87ee97f7 0x155a5ffc4510a15)) (q (w 0xec42ae4c018a2e 0x26164c285fc9807 0x18fc31e84290b51 0x164a46ac8d5180b) (w 0x16bc11a8c078b4a 0x114422c88269813 0x30363c587f89817 0x303e39b89f90fb1))) (q (q (w 0x30463a584bf0e15 0x304e41c84bf0e3d 0x1f8a60ac5b30ca1 0x139c39b4c178f16) (w 0x306e2d98b8a9833 0x2d7a60ec1f70649 0x27e439e4c1f8b5e 0x308e2d5855a9843)) (q (w 0xd62612c58f0ca1 0x17b431e4c27846e 0x30ae28887c69853 0x253e09d894f0265) (w 0x1b3a60fc23f183d 0x8fc2cc46cf8b5e 0x12b45098118985b 0x2ef40fd82889427)))) (q (q (q (w 0x30c60f68b50985f 0x117a619c0990505 0xa2222fc42707ce 0x193c61ac031006e) (w 0xc8c18e8b85186f 0x2bee2478afa9873 0x188c31283eb1489 0xf6400f80429877)) (q (w 0xf6433781c687b3 0x30f605880b3049e 0x118623083a308c5 0xc044ed806506ad) (w 0x97c131828488c7 0x1841244c3f8c9e 0xa644d04c418512 0x311602681349887))) (q (q (w 0x311e3b5862f0ebd 0x1902624c65d06ed 0x29a257dc63d15f6 0x17e431e4a698c6e) (w 0x313645d8af89897 0x27b2627c7810ba1 0x2241384c518cba 0x3156479864c98a7)) (q (w 0x11d454d800b078d 0xfac1ef888098af 0x1b041718c5498b3 0x1d7c202863709fa) (w 0x1db432985a3154a 0x2f3c2f28a150eaa 0x2a963ad85170b56 0x2a3a62dc56f0aad)))))) (q (q (q (q (q (w 0x16ac0e782350af2 0x1d745528408951f 0x39c0348769077e 0xf143604aa58016) (w 0x1b02552c069154a 0x2a942f283c508e6 0xeba552c51700d2 0x2a945e783bb1552)) (q (w 0x145c2d587630eb6 0x317628b8aa8954b 0x288a62fc2d7063d 0x2a9c3b1875b18ba) (w 0x2f2a552c3bb154a 0x2a965528c5d8a2e 0x8ec5c88aaf17d1 0x157410d80090482))) (q (q (w 0x2a9444085170b56 0x1b040fd82448477 0x177c2f080e705b6 0x145c2ae81d50bea) (w 0x31862d5823b154a 0x2e423c6c78d0d81 0x15743c6800b05c6 0x318e23985e48f1b)) (q (w 0x8e411d82350f1a 0x157410d8c6117d2 0x2a9444085170b56 0x31c5d386ee98cb) (w 0xf9c1f786c1177a 0x17b43b4857918ca 0x8e43a8878d0bc2 0x2fa412d825d046a)))) (q (q (q (w 0x774112823b18c2 0x145c2d5855d0436 0xc4211dcaa51102 0xdc09c870d0666) (w 0x15740ee82691722 0x31c377478d8ea6 0x16fc2de828d08a6 0x2584203805d0eba)) (q (w 0x1e343a881fb0d82 0xb0c16b82ff11e6 0xf9c1f785f50bc2 0x15e43d58be90ca6) (w 0x31742d2876d0ed2 0x157410d855f0ec6 0x166c2cc8aa51102 0x16ac28b823b0b26))) (q (q (w 0x2e9e2d28be88f1b 0x22042ae821b05ba 0x16ac11d8593154a 0x2e9a3c6c78d0a2e) (w 0x164c3c685e10bea 0x22042ae821b0476 0x8ee2d58517154a 0x11023c6c06702ad)) (q (w 0x1db221fc43f0c9e 0x2a4c32244418c52 0x2a962d885768c8b 0x176c5d3c0e705d5) (w 0x16bc3284c618602 0x29a62738a6898cb 0x247a633c3010639 0xf8450d491f8b66))))) (q (q (q (q (w 0x1b942f24c698956 0x31b6155837a98d7 0xbaa637c0610509 0x31c6191831d01be) (w 0x31ce02381110275 0xa22468c24111a1 0x10b40404c6f98de 0x5dc320805918eb)) (q (w 0x8ec3b54c7782e2 0x17fc63dc76518f3 0xf843144c7d8c02 0x7bc5f64c7f8956) (w 0x2e12640c5270dca 0x320e1ab8359047a 0x32160c581990ddd 0x1384643c9810b81))) (q (q (w 0x322e0bf89f89913 0x32363e5844f0f7d 0x4f2647c6590b85 0x64c1ba4c9181ea) (w 0xe4c28e4c9386c6 0x1b9e1c986e68a3b 0x2c8234fc2630d3d 0x3945fb4b218722)) (q (w 0x29162948a4497ef 0x2642480c5af1201 0x32145ea49918a06 0x280e0d08a0297ab) (w 0xf6258ec38f1639 0x140c43543d98416 0x2dde2818b7690d7 0x1e425bac50316e9)))) (q (q (q (w 0x171c36d4791802e 0x1b6e2818b968b8f 0x2e725b6c5b316d9 0x45c60e4b978b62) (w 0x1dee293877a973b 0x12524ebc4fd13ad 0xf943624495898a 0x226e281889a8d8b)) (q (w 0x2d8a586c5031619 0x193c60d44fb89f6 0x307632c8a5a9837 0x310a5b9c63516e5) (w 0x16bc4684c438ca6 0x31fe2638c7e91a3 0x11b2458c00f1161 0x16d44bf446d8712))) (q (q (w 0x2276281889c92ff 0x30ea5d1c5b11745 0x75c3224c3b926e 0x275628089d48c8b) (w 0x26fa579c4c315e5 0x1b9c28c49bf8caa 0x2f7632c8bdc8a33 0x143259dc00f1675)) (q (w 0x240544c858caa 0x1a420440a7814e 0x1e42054c5910b26 0x13bc24a479183b6) (w 0x1e9e28187a6892b 0x306a64ac4c71619 0x13e460e4c1b8b6a 0x2a3627b8a8c983b))))))))) (q (q (q (q (q (q (q (q (w 0x22725e9c4f917a5 0x196c5da489d8b62 0x2d8627c8b60976b 0x2afa64bc4fd0f29) (w 0x65c4df4abf8b56 0x2c7e2d58b1e937f 0x2cea28cc00f0a31 0x18145c44b3b8a06)) (q (w 0x326632d88a89713 0x2a2a64dc0670815 0x96446e4a8b8062 0x1bb4228873c993b) (w 0x31bc12f8248993f 0x14ac0544ca1850a 0x149c652c3ab1947 0xbac0058200994f))) (q (q (w 0x32ae1e384b09953 0x30ea656c0310645 0x7e461d4caf8bda 0x32ce07285e49963) (w 0x32d600981db0365 0x296265bccb10645 0x19453a4a59889e 0x155c55c85789973)) (q (w 0x32ee28188e08af3 0x164c2c880690489 0x1b36366856a997b 0x32fe050809f0d81) (w 0x33062da80a112a5 0x1d92661c2d50639 0x158442f49ad935a 0x5c5c74cc590a2)))) (q (q (q (w 0xabc0ed8be50026 0x5c3704be58556 0x331e425800d0026 0x542664c3f90b05) (w 0x37408c4ccb81ba 0x333e1f78050999b 0xd62668c09d018d 0x3741ab4cd380be)) (q (w 0x201e403835699ab 0xc6a66bc1d5126a 0xc6e00580dd0402 0x24ea66cc25f06a9) (w 0x2f92399c733042e 0x2c0a8427984f2 0x4c00b81b899b7 0x1e4266ec527001a))) (q (q (w 0x5c0d94cdf85a6 0x338e0ed801319c3 0x339638384531051 0xdea34dc6810d35) (w 0x19c0a84ce7855e 0x10f2674cb6f06b2 0x2fca21ec57707ce 0x1a675c23f0b5e)) (q (w 0x44c09d41038206 0x33be15b8be899db 0x1da2678c1930a15 0x2bbc2cb4cf3983a) (w 0xadc66f4aef8b2a 0x67c1bf4cf5856a 0x24ec01b831e99ef 0x337c18f4cf985c2))))) (q (q (q (q (w 0x1aaa67dc03703e2 0x23dc5f44cfd9626 0x15dc1f5862499ff 0x23fc1ef89969a03) (w 0x2f42681c4ad0966 0x1eb42fe4d058abe 0x156a3d6cc0517f2 0x341e37286e7078a)) (q (w 0x16a2627cc4f0ec9 0xcc6564d098b32 0xf9c1f28628995b 0x34362d785989a17) (w 0x343e36785af12c1 0x2f42688c1130e19 0x98c5fc4d138536 0xa6c3774d158f5a))) (q (q (w 0x346608a831e9a2f 0x337a68dc1f90639 0x347618f832303e6 0x91a68fc23b0ecd) (w 0x348612f85b30b12 0x1c8c00980170e1d 0xc8a691c723001a 0x14cc5e84d2583d6)) (q (w 0x114c31b8a530c9a 0x34a61188b6e9a4f 0x34ae00b800d0369 0x1242696c5031039) (w 0x208400b8013001a 0x34c60a0873e9a5f 0x188a699c08504e5 0x8b42c14d358bda)))) (q (q (q (w 0x18d41a645838c6a 0x34c60a58d309a6f 0x1f8269cc3f909fd 0x214269dc6310c5a) (w 0x19543264d3d8c12 0x5c402c80809a7f 0x52c3974d4182ee 0x27dc3df4d43828a)) (q (w 0x343694d458f92 0x351e41e8013002e 0x214a5f1c01717c5 0x19326a4c7cf03ca) (w 0x8b44364d4b9176 0x353e28084389a9b 0x25226a8c5b513c5 0x2526139826f00aa))) (q (q (w 0x1bc429d85e71351 0x8e460349a98c32 0x354e112826e980f 0x3556196818306e5) (w 0x83629a820d0ad5 0x355e08681110369 0xdc2318cd50365 0x3566180831d063e)) (q (w 0x18826adc09304e5 0x1fe26aec52d0a52 0xae2379c9890de6 0x262606480c5043a) (w 0x229a6afc2b306fd 0xb842f14d61846e 0x1b9c2c782469ac7 0x359e31b84dc9acb)))))) (q (q (q (q (q (w 0x3226b4c1f9187d 0x5ca6b5c26504c6 0x7b41444d6d89c2 0x35c611f8bf29adf) (w 0x35ce19b835f06e5 0x29ae1128a6b0b25 0x31bc14480991181 0x17a458986dc9aeb)) (q (w 0x15602a822e9aef 0x9ca298c5310b7d 0x281202ac26f00aa 0x17146384a058976) (w 0x9c401181e89af3 0x12dc354402384de 0x35f61f984fe9af7 0xeba6bfc14d06ad))) (q (q (w 0x1a240114d819572 0x26c49f40238cce 0x168620c85a08d13 0x258a49fc241050d) (w 0x7bc62d4d83851a 0x36161fc857e98b7 0x80a6c3c3090695 0xf442364d89842e)) (q (w 0x11b66208b6c87a3 0x33da6c5c1dd0de1 0x12dc3554cf78566 0x363e24284f29b1b) (w 0x324a6c8c65b06ed 0x17b431f4c938cba 0x361e6c383729b27 0x19426cac59b1451)))) (q (q (q (w 0xfe42c14d978dce 0x366e2cd8b729b33 0xb121bcc28d06f1 0x89c11581e303be) (w 0x23c045866483bf 0xb1607382e683c7 0x16ac28b85f31b01 0x36066cd86408ccb)) (q (w 0x366e611851d0ab1 0x13024bac08512e9 0x16526cec6830d76 0xdd26cfc25b04c6) (w 0x30d45c24da18cba 0x7e45c6831d18de 0x29ce53983769b47 0xa1261ccc6f1871))) (q (q (w 0xfac580495992b2 0x2a4a580c8f51a6a 0x23d469a8d9307d6 0x2b8c2fc8d009b4b) (w 0x30126d3c1d11a03 0x2aba6d4c1d50bf2 0x166c6214dab8a2e 0x19962d186649b5b)) (q (w 0x8a6d7c1dd1aa5 0x29743204db1845a 0x36ce14c8da094bb 0x133e2b684cf0c51) (w 0x1652597c299165d 0x17e46384a4d949a 0x36de0f58c709b6b 0x36e613981dd18e1))))) (q (q (q (q (w 0xdca6ddc0631b3d 0xb409c4dbd865e 0x31d663a81749b7f 0x2b526e0c29712c5) (w 0x7744a34dc3847a 0x371614b8d32928f 0x21b234dc69b06d5 0x30743e54dc7852e)) (q (w 0x36402581389b93 0x35be1588d6e9b97 0xa2a6e6cad90c49 0x75415d4dcf8142) (w 0x374e1748dd183a2 0x1c126eacdd106f5 0x302e60586fd089e 0xd626ebc21b0ab9))) (q (q (w 0x376e1bd8dd984b6 0x156a231c4630025 0xcbc1894ddd8ade 0x37860b083569bbf) (w 0x378e11882ad050d 0x37963df8bd30f95 0x2cb64ad8b2d0e25 0x256e4ad898b0e2d)) (q (w 0x262e15881eb0511 0x34ae0ed80131a55 0x5845728d9305d1 0x168c0404de7829a) (w 0x44078824702ea 0x364c32082e904be 0x20cc53c88368103 0x24a406f813894f3)))) (q (q (q (w 0x189447a85f705d2 0x29bc3c88a6f0096 0x364c5d48c289bd3 0x37b65a188349bd7) (w 0x216a6aecd5d1bd1 0x4c0a84de98532 0x18cc42b4def802e 0x37ce3268df18c5e)) (q (w 0x2c1e2c8838f160d 0x1fe253ccdf314f1 0x37d632e8df38cb2 0x21bc6fbc30b04e5) (w 0x37ee12682709bf3 0x216a6feca6d10ad 0x22a26ffc707136a 0x356431e4e01865e))) (q (q (w 0x380e59583549ab3 0x2ba2040c08106ad 0xd52574c1d504be 0x211c5f14807900e) (w 0x3374695859297c7 0xa6450e4e058c9e 0x1432703c769143b 0x29b43f74e099816)) (q (w 0x3836605850a9c17 0x383e40e86331049 0x37064158dc10df9 0xcbc37a4e118f7e) (w 0x2cbc3e54e138e12 0x38560d9831c965f 0x1e1a70bc00d0026 0xeb61d583ad09e6))))))) (q (q (q (q (q (q (w 0x353a70ccc970ecd 0x38760498e1b87f2 0x299e3df8a671051 0x36606c849301f9) (w 0x33a417485d90b31 0x1666327835516de 0x24a270fc6f304e1 0x30743fc4e218926)) (q (w 0x389602f81509c47 0x1fb2713c3c7095d 0x2d026e0c7bf1b82 0x1a6a5a0c3670896) (w 0x38a617b824d0412 0x181c31784d31611 0x1b0c28f8845105a 0x130435e86bb0736))) (q (q (w 0xe1c208847b0796 0x114421a84370a1a 0x20604083588d77 0x379c1aa82251c3d) (w 0x22470684e10102 0x5e42658a6f034e 0x13b2040c2550a06 0x258c42e44ed905a)) (q (w 0x1b0e2cd8297143a 0x1c2419788a90e09 0x1b0e27086410d86 0x2c262cd8a1d0f95) (w 0x1b0e27086410d86 0x1be44828451149d 0x370470686c30fde 0x20412a81790112)))) (q (q (q (w 0x296a040cdf50a06 0x1b0e14c844f1912 0x299a52dcae919b1 0x23d469688290c5e) (w 0x166431e4c898996 0x372a2ccc5a50472 0xd5c0a88d2b021a 0x29bc6ae88fb06aa)) (q (w 0x296c3204d5d8996 0x132c47a8c1d09c2 0x370627389d694b7 0x1d1c3b4883510aa) (w 0x35742cc8a5b1b97 0x16662658a6f075a 0x35766958def06b9 0x66c0bc85991911))) (q (q (w 0x112c6c645999bea 0x13ac27486aa9913 0x142c644850889d3 0xcbc454882689d7) (w 0x5e43df87ed1056 0x2d042844c89922a 0xa4c1b98a050a16 0x139c1978377051e)) (q (w 0x20d43c7884110ba 0x2d063a387cb1022 0x36360d681ab04e9 0x1b0e12a86c31681) (w 0x1fbc6f3c4e71c45 0x24543618def8e72 0x1f2c6de885c8d87 0x16643618c889c3f))))) (q (q (q (q (w 0x5e412a80810336 0x36fc10040818a06 0x86c2658af301ee 0x166646b81130646) (w 0x12bc465854b0aed 0x86c2cc84750d87 0x235c0d382e10646 0x24e450c84cb0226)) (q (w 0x11d425745998102 0x8045798c898a96 0x86c7108139008a 0x235c17086250646) (w 0x66c50c84cb0226 0x166604089390b32 0xcec3348a0509d5 0xdd41b3836906ee))) (q (q (w 0x19a450284e889d7 0xd9c1b483770676 0x251c4d54dbf86ea 0x29244144947914e) (w 0x20ac6968a711c57 0x251e08989469c5b 0x3dc01d8a7b078d 0x25dc2fe84af074a)) (q (w 0x286419182d30dd2 0x3834270863f0226 0x5e412a8089128e 0x69c2cc89150102) (w 0x307442e4a7b8a06 0x20e43a584e71c1b 0x1cfc5c984ea9c5f 0x13ae41687831006)))) (q (q (q (w 0x216a718ca710e91 0x13ae2758a71183a 0x200c39f8b931b7d 0x2924275882d0f06) (w 0x36fc2738e309b7f 0x9547178a4909d6 0x245428181791c5a 0x29ec0cd80810b32)) (q (w 0x2046f787ec8103 0x5e42818a7b0336 0x13ae1a182708103 0x166639f83631bd9) (w 0x1fba524c2990ed1 0x23d43b54a7b9116 0x37be0f98c709b7f 0x1cfa716c91b0c99))) (q (q (w 0x114451e487590ea 0x13ac27d4e2f8dee 0x1494290861689d7 0x2ffc47a86ba9c63) (w 0x183432e811b0d77 0x38d65bc83229c67 0x38cc3db8e378226 0x140c3eb82970996)) (q (w 0x183c2e187e29c67 0x1f9c717850b149e 0x1bdc14b84511c66 0x2240bc87d70fb2) (w 0x1932307c65d0a06 0x1bf431b82971bf2 0x140c04487bf1a5a 0x197435d4df98cba)))))) (q (q (q (q (q (w 0x2c2452646bb8c1a 0x353413887c9044a 0x193c14b84510d76 0x1c0a35dc65d0236) (w 0x1c1c62e86f3117a 0x13ec30486070e02 0x1aec37a86ff0c6e 0x132c28180891bf2)) (q (w 0x318410d86c28d77 0x286446b86250646 0x95426586bb0226 0x19742818e108d77) (w 0xf6433686708d87 0x9cc285841b00e2 0x8ac11380b30162 0xa5c22882710efa))) (q (q (w 0x180c27d43d98cba 0x1bfc38486370837 0x22436183d90dea 0x261c71a43d98a06) (w 0x183c35d83d90226 0x140c04481790236 0x69c0ac808104aa 0x183e089832287b3)) (q (w 0x3064336cc1d0fc5 0xd32338c7d70fb2 0xd8c136c37504da 0x34b45ec873d0c6e) (w 0x1aee32e85030126 0x34c20b85cb07a1 0xd2c285850908f2 0x139c53484fb02ba)))) (q (q (q (w 0x2f6439e863706c6 0x1974281881f1a5a 0x105e32e859887a3 0x1cd430388f50e91) (w 0xc243e182ce88f3 0xa3c14982f30b96 0xdcc1a5815b01a6 0xd8c2738a6906ea)) (q (w 0x34e31b865d08f2 0x1140adc54b078d 0x318409c84af009a 0xc8c46b86251c42) (w 0x13ec06981131432 0x132c20b814b0c6e 0x1ba069c2550a06 0x142c0ae822b0896))) (q (q (w 0xb0c33984e90692 0xcdc50c8b470cd2 0xdcc3e0828f0526 0xd8c0a08dbd06ea) (w 0x1e0c401873f140a 0x197441c8d2d105a 0x1cd4301874a80df 0xd8c5a18e1e82bb)) (q (w 0x18dc27d865d02ba 0x14241fa8d7a85e7 0x1aa2184ca0509fe 0x281418484e509c6) (w 0xc246b98b468613 0x1cec3a087310e96 0xb0c50c43498cba 0xd241b184178696))))) (q (q (q (q (w 0xf4417981131c6a 0x34c037814b0c6e 0x9540bc86710d76 0x66c05685030102) (w 0x181c6df406f87b2 0x56a069c65d0c9a 0xbac257800b1196 0x286447a821b18c2)) (q (w 0x44c19188d70c4a 0x132c53780d30ea6 0x1d543af85030c6e 0x44c14b8e3481a7) (w 0x34c3b689630ea6 0x5e43778089052e 0x1bc12a85030cba 0x139c67940d38102))) (q (q (w 0x56e3ae875f0e5e 0x1bc069819b0a06 0x375c5fd406f82f2 0x1fd46d585171102) (w 0x183430089051206 0xe6c35e8add0982 0x142c1e584e109c6 0x1fc4327864d0efa)) (q (w 0x114452983b10fd2 0xfd41fc87f71be6 0x46c37c8451086a 0x140c3f6875702f2) (w 0x379c39c40d38fde 0x1fbc31b80d30336 0x1bc3e887ed17be 0x5e404082550a06)))) (q (q (q (w 0x20628284da80df 0x34aa069c7c311d9 0x1e42179c35519b2 0xbce47782f315d2) (w 0x2baa1a4c18b1931 0xbcc70283d18472 0x23bc5198a6f18ba 0xa646fb88a885e7)) (q (w 0x23d42668dea87b3 0x11e60c58c4887eb 0xd2641a832f0691 0x136e41b84e70e91) (w 0x37c4419862d106d 0x166603d817289d3 0x336a338cb4714e5 0x29c436b46738012))) (q (q (w 0x337c1ab46bb8f0a 0x1cc63c88d5c8d87 0x2bd41ac82371a5d 0x88c2b7884e8e77) (w 0x55a3a0c1dd03ca 0x1eda465c0090016 0x1f40b748ed8296 0x10bc5b3878c930f)) (q (w 0x293607b816e8f1b 0xfbc51083190275 0x18942fb83af099e 0x29a649b8ad90c52) (w 0x3532539c4f113cd 0x86c6384ae9852e 0x385a584c62911ea 0x3d40b84bd98f22)))))))) (q (q (q (q (q (q (q (w 0x35760db8e1499b7 0x1f8a6b9c6371069 0x257442c4d7b8532 0x36fe14c885c92bb) (w 0x181c6ebc8f51051 0x140c3df84cb16c6 0x375e3178dd69bcf 0x379a6f5c299104d)) (q (w 0x140c2658d2d1bae 0x12440a7873a9baf 0x86c0168e210e77 0x4dc49c88d70c4a) (w 0x44c191831f0276 0x132c281806f1bae 0x379e1858d5a9baf 0x62c32e8df786ee))) (q (q (w 0x28cc52d8b489c0b 0x1f3430287c70f96 0x62c7028a6f11ea 0x7946ad4a5b8996) (w 0x23d427482f31062 0x3072179c4cb0f82 0x1974527c44f149e 0x216a708c0930316)) (q (w 0x385e3178e1591ea 0xbcc27d84cb1c22 0xbce12a8a5b09f6 0x132c3e586071c29) (w 0x375c179829909f6 0x2e4c1794a5b84aa 0x9d270fc2551bae 0x387a4a2c311128a)))) (q (q (q (w 0xbcc14c8a5b1c2e 0xbce12a8dd70996 0xb842498c890401 0x4ec09b821b005a) (w 0xc7c49c88d70c4a 0x132c17981130646 0x381427d42f380de 0x954281882b1b7e)) (q (w 0x293a52dc2f30f9e 0x197442e864b0126 0x954281882b0316 0x293e179883914b6) (w 0x20ac52dc0931c69 0x293c6df81130a06 0x2d8a179c2f304aa 0xcbc23c4a4f8c06))) (q (q (w 0x36bc4d54c899bd6 0x17fc7154daf914e 0x20a26ebc5030c9a 0x19746eb4e178bfe) (w 0x18bc4dc88289baf 0x375c08985031a5a 0x32262818c890f7e 0xd2612a83490f81)) (q (w 0x113c3e54dd785e6 0x13ec3098a3d1c3f 0x19740c58377065e 0x192c70f8a509c57) (w 0x19741bb832f1c56 0x387e12a80930316 0x1864427855f1801 0x193c4a281dd03ca))))) (q (q (q (q (w 0x56434d82fd0c06 0x21043c7885510b6 0xd040c5865d1682 0x18cc31780930c1a) (w 0xa3c149836f149e 0x32246eb8e1f0532 0xa643e582f304aa 0x9541798c891c3e)) (q (w 0x19746de42fd9bae 0x2d0c3e5818b128b 0xbcc0c5865d05fa 0x166c50e42fd84aa) (w 0xc7c1698bf9106a 0x216a5a0c60d0cba 0x38d414c84fb0bfe 0x9540498113128e))) (q (q (w 0x18bc708885a9b7b 0x251c5a08dbd0c96 0xbf408982550126 0xbce12a82f31912) (w 0x95427d8b931c09 0x23d441b42fd9a5a 0x1f643e082fd0c62 0x2f2425742fd8996)) (q (w 0x4ec630821b005a 0x235c50c86250646 0x132c17e8113128f 0x117c6b542fd9072) (w 0x17b46148d2f0c42 0x181c41188291466 0x29bc0418b630c12 0x13ec1ec882688bf)))) (q (q (q (w 0x62c32e825508be 0x37e426586370f7e 0x62c12a87d71056 0x3174427445f8a06) (w 0x30a42cd8d9910aa 0x181c14c87e310b6 0x188612a8e050c12 0x22a4139820901a5)) (q (w 0x1f2c3b8865d0532 0x18843db836106be 0x24c0c5811b09f6 0x1bc17982fd08be) (w 0xf6442e462184aa 0x197431087cf09f6 0xbf422f80930316 0xf6612a806f05e6))) (q (q (w 0x19743f1814b1b0d 0xbbc069445f8316 0xa3c149834b06e6 0x1dc43db83750296) (w 0x19745a1845e81a7 0x13ec069818b04aa 0x62c32e811b07b2 0x95403782f305fa)) (q (w 0xf6626588f481a7 0x18dc31787e70fca 0x44c265894688bf 0x251e16b8a188c43) (w 0x20ac0498dbf1c69 0x117c06981130c42 0x140c12a806f05fa 0x106c3e040d385e6)))))) (q (q (q (q (q (w 0x140c52787be85fb 0x106e20d87b688bf 0x1dc43dd83090ce1 0xd7c27d86030f86) (w 0x197422f841b06c2 0x2ac220dc2fd0316 0x117e32e87bf065e 0xdcc18482ef168d)) (q (w 0x1edc1ba814b0696 0x180c3e187710f76 0xbf420d845f09f6 0xbbe281818b0cba) (w 0xcbc32e88a90fc5 0xbbc1a486370f6e 0x296a177c18b04aa 0xbf669681131726))) (q (q (w 0x140c3eb80931c6d 0x95417783499af6 0x2b742d28abe8837 0x36c40f988251a5e) (w 0x1dfc183833b0646 0x18044118801103e 0x251c1bb85ff1052 0x197427d85ff1052)) (q (w 0x44c281835f06c2 0x9542818deb0316 0x19741848b4688bf 0xe1c6a743098316) (w 0x363418444fb870a 0x38d414c884109f6 0x106c1af845f0126 0x34c17782fd0226)))) (q (q (q (w 0x1f8a184c25505e6 0x9540c5865d1686 0x106c0a584168837 0xbbc12a82fd0612) (w 0x13aa17ec2f301a6 0x37b431b864b1726 0xd2431b8d2d0126 0xbcc06982ef05fa)) (q (w 0x34e12a865d0316 0x35fa177c6571c01 0xb4c51042f385be 0x1cc06242fd83a2) (w 0x169420485948613 0x140c3278a730472 0x105e2c583548693 0x193c28b81f51735))) (q (q (w 0x117e3c681728837 0x1bc2275c0931179 0x18b43b544fb83ca 0x1e363278b5e8ce3) (w 0x260a454ca6d0ed5 0x354c1aa4983865e 0x8ec3b281e51306 0x293e5dc8bf89307)) (q (w 0x17b461485a31b99 0x43c08586c094b7 0x229c1708243063e 0x2d066ac8bf89563) (w 0x1d7c3b3863316c5 0x2e4e2cd8e0696bf 0x181c479876b1852 0x140c3ae865d16be))))) (q (q (q (q (w 0x181c63d4b5f8ea6 0x296c4544b9b8c12 0x2e6c3af87630eb6 0x2e6c5b148a98ea6) (w 0x18bc4c1876a94b7 0x2e6c454876d14b6 0x1d5432e875316be 0x36bc3b548a98ebe)) (q (w 0x29cc5f449838bfe 0xc8c710821914d2 0x189409b8a190276 0x44c3ad84cb14de) (w 0x1db44c18b6294b7 0x1d543b3863314b6 0x2d024c1c1130ebe 0x260c5588a5b1726))) (q (q (w 0x1d543ad875d1152 0x34c3a8865d0a06 0x34c3a88a4900de 0x215431988349153) (w 0x296e59387c09307 0x29a600a80190da5 0x2ac63df832f1055 0x1d9a593c4e71839)) (q (w 0x18043b24b418c66 0x222c3af4b5f8eda 0x2ee653e876a9727 0x22a4069865d1725) (w 0x3400b86de8cbb 0x64c39e4b938026 0x210440888dc9793 0x325c42a4c7b8f1e)))) (q (q (q (w 0x356631b875e9913 0xb162ef82c50bc1 0xfe42f68a6f0b0a 0x132c3b3876b045a) (w 0x1d4c4798b9b0c0e 0x140c3ae864b0682 0x2f0c19145858ebe 0x292411681131737)) (q (w 0x16143b68c7d0ece 0xd0432e85850c42 0x34c03787511152 0x2a43b7859081a7) (w 0x197656083548b0b 0x1fea2c2c64f0b09 0x1dbe317875198ba 0x28ec454c6330fdd))) (q (q (w 0x301a524c7f50fee 0x168c5834bc38c9e 0x1bec3fc4b07875e 0x1ee451d87f498fb) (w 0x35ae2b983ae9477 0x1ff429d85610ff1 0x158453582749af7 0x2f2c3fe87f9089e)) (q (w 0x1ee43fa81e50c9e 0x1fbc31787fb0fda 0x143c1ec8d7a94d7 0x1fbc31787fb14d6) (w 0x794304850317be 0x292451d87b90fea 0x37cc06987b90f3e 0x31f43f64a3b81a6))))))) (q (q (q (q (q (q (w 0x2f7c3f687f707f2 0x1fbc069879f1493 0x24143264a6b81a6 0x29ae2818a6a9af7) (w 0x1ee432686070ea1 0x34c5358a3b0ede 0x1fba3a8c0d30fde 0x28545e7476f8c5e)) (q (w 0x128c1d785e51aff 0x2fec20d8b910776 0x1f445548bc31592 0x1fac3f9864f0c6e) (w 0x1dbc3fd87ef0a2e 0x774601441b9af6 0x34c3a8841a9807 0x34c6f98a6b1476))) (q (q (w 0x1d461fc8c7c8837 0x2f6251dc44f0ff1 0xbf449c82211786 0x44c31088d70276) (w 0x1fac3f9806f0996 0x146c0698a6b0836 0x1ff453887ee85fb 0xbf606987fb05fa)) (q (w 0x1f425e1c5d90c45 0x1fd263ec6371372 0x1fbc63e8d8d9122 0xbf41ec87fd0226) (w 0x1ce217ec0d30836 0x8b451f4c7d82fe 0x34c6f982fc947f 0x24e453980fc85fb)))) (q (q (q (w 0xebc53781371a3a 0x2bcc26581130c42 0x1fac3f9806f099e 0x1be20d82fd01a6) (w 0x382a267c4e70e71 0x1bc48187fb122a 0x16942c2406f81a6 0x2a5c28b8dab17f6)) (q (w 0xbf420d806f0226 0x1de2037c0d314d6 0x140c03740d3829e 0xbf612d8d2a80df) (w 0x4c00b86070dad 0x1d4a20dcb49001a 0x18863b585858c0e 0x24e630386050f8d))) (q (q (w 0x29ae49c8d3d0f99 0x193254bc17f0e6d 0x18d442b4af394d6 0x2bca69ecd3b0fca) (w 0x274c6e54af389d2 0x1bc6d7c659104e 0x34f43264af395e6 0x36f64fe82709b63)) (q (w 0x114464f8dc10ddd 0x2246fe83f9086a 0xfe44ea87ca993f 0x18846dfc7c90dea) (w 0x37c45338c9f0c0e 0x193430387c094cf 0x68453388330c5a 0x954037837d033a))))) (q (q (q (q (w 0x1dac6e0883694cf 0x20a442b89d30e92 0x9ca533c06f14ce 0x302c14689171806) (w 0x684044864f06f6 0x299c12a865906fa 0x245e037851d15e6 0x1932533c3f913a9)) (q (w 0x264c3f34af3916e 0x1ba601c7df0fc6 0x180c3e04c9f86fa 0x5745998dcb9072) (w 0x2b1c47a4dcd8c9a 0x6740d08c0b1b9a 0x245c0378c9f02f2 0x87c10b85569b9b))) (q (q (w 0x1f9c31a88589baf 0x1d9c31a87549bdb 0x5fc0c486ec9be3 0x373648d8dcc9be7) (w 0x37326fcc1d51809 0x20e26d7c06f1b5e 0x20c26e6c8590c66 0x15846fec84d0c66)) (q (w 0x19344c18dcd0b86 0x2c0445b828d1816 0x245c1be81a106f6 0x17646eb4e0180de) (w 0x193c4038c050576 0x19cc0ff85789baf 0x376c131863d0bb2 0xfd46eb81cf11ee)))) (q (q (q (w 0x674327837b1c02 0x245c6d7837d0342 0x345c3b441ff80de 0x24cc4e983f49a2f) (w 0x7fe48b806f03fe 0x2ee05f80bb085d 0x2fe3f1822d10a9 0xfd60ed801717b1)) (q (w 0x245e0898ab31431 0xdf40d080891c6d 0x2ace1bd828d04aa 0x1bba0ffc06f03fe) (w 0x1d520c8cdf30322 0x1f8a5ecc7d70126 0x18144264bad975a 0x209c14d86fc9b5f))) (q (q (w 0x37ce4fe88bc9baf 0x2cca700c17f1839 0x35643aa4e05889e 0x381e1bd806e9ab3) (w 0x142c2708c871155 0x302c0ce8179190f 0x3846037828d0342 0x19ac1a583650cf9)) (q (w 0x82c1e7804303be 0x9cc138824f003e 0x2f6c52980b10166 0x20443a387050ed2) (w 0x209c3e5878f1082 0x384432386590fc6 0x5e408d8e07051a 0x302c12a8089033a)))))) (q (q (q (q (q (w 0x10e0378c9f0342 0x1efc41586031a7d 0x1edc30187e683bf 0x1e346528d2a8417) (w 0x367a127ccdd0c9e 0x68415d823919d2 0x193c4e9837d06f6 0x10e021806f03fe)) (q (w 0x235c4998c0b190d 0xa341be817913a6 0x280c1bd821f06f6 0x1bc559806f0086) (w 0x1d94448876c8087 0x1bb459986fe80df 0x1d1c599883483ff 0x22460581ff135e))) (q (q (w 0x140c02141ff9266 0x7542fa8c048087 0xf3e5a0875e86cb 0x19ae1ab88fb02a1) (w 0x1fe2376c12d0645 0x1f92420c729032e 0x1c5a4d7c62f0c6e 0x1c52501c18b030a)) (q (w 0x20da559c71f1116 0x26be4d787d90c62 0x2d060c581970e19 0x2f6e38f86370e29) (w 0x321e3e5860310b9 0x327e38986090e49 0x329638f862f0e55 0x367e3e086370f6d)))) (q (q (q (w 0x2af63278abd1465 0x19325f5c01717d5 0x34d46384e07994a 0x1d2a708c1f30ade) (w 0x1c2a70fc83913f2 0x1cba715c18502fe 0x38be715870d031e 0x1c725c9c8431725)) (q (w 0x34b2719c7291576 0x20aa71ac73d13f2 0x22aa71bc71d097e 0x38d4284850d089e) (w 0x139c60e88769c6b 0x38d46088e371826 0x21da71ac2690086 0x130c5d44e39889e))) (q (q (w 0x17e4312863f0c7a 0x68c15a82b707ea 0x38d41d6837d06f6 0x1d9a5d4c2690086) (w 0x18cc5b846718ce2 0x10c7178ba896e3 0x20bc5f54ba984d2 0x38d625f87e697d7)) (q (w 0x297271dc1610c81 0x38f61318a5d9816 0x114438484bf0dd5 0x38fe284850b1c6e) (w 0x67c71e82690575 0x21da71ec37b06fa 0x1384314864112e6 0x302c286850b096a))))) (q (q (q (q (w 0x67c1468e3d043e 0x9a4021837d06f6 0x1db24b9c79b1752 0x157c5ee4b37966e) (w 0x1ff42cd86290ff2 0x138425a84bf0c82 0x1fb451d850b0a1a 0x25cc3ab8a030e2e)) (q (w 0x25ce13480430a06 0x28ee59c825f154d 0x20d25d4ce350e29 0x38e471b4bdd983a) (w 0x1c3271ac5090a16 0x1baa0cac189032a 0x38e60ca86ef030a 0x63e394818f0e8d))) (q (q (w 0xfcc1fc8a3b0fed 0x38f65d887909477 0x2a92720c791120d 0x390e69a88f507d6) (w 0xbe2722c9af0c99 0x259c22b841308fe 0x392601889aa9c8f 0x1eb2725ccf51441)) (q (w 0x39364778cdf19ae 0x393e3ef86351099 0xc8c259803b1715 0x394e2a984b29ca3) (w 0x131c2bb4e558646 0xdea72bc6250c46 0x15243144e5984c6 0x397620f806a9cb7)))) (q (q (q (w 0x217272fcc610c45 0x14344da888d0c02 0x1f7c30087e69cc3 0x39961d484d09cc7) (w 0x399e08a81170371 0x39a62ff860110a1 0x2234735c6010e11 0x3986326850d1cc2)) (q (w 0x1c22736c60510bd 0x11443834e6f8bfe 0x1e7444c4e719052 0x14bc1df8bb70f56) (w 0x24c22784368f3b 0x39d655d882a9ce7 0x214a6f7c1d11bdd 0x335a736ce691cda))) (q (q (w 0x33d41bd4cd785a6 0xc7447b8cb49cef 0x14a42aa4cb59cee 0x24dc73b831c9cf3) (w 0x39f62ff885c9cf7 0x213a70bce171055 0x3a0642d8e7f8c0a 0x3a0e41186051051)) (q (w 0x12c2742c4871535 0x36bc42b4e87877e 0x3a2e0b086729d13 0x4c0ed800d19c1) (w 0x338624d85de83b7 0x23d42a485410646 0x2072746c5ed1a6a 0x1434455844f1842)))))))))) (q (q (q (q (q (q (w 0x30867048b1b0a12 0x3a3e1b68973139a 0x27bc6024e91830a 0x17b467088f493df) (w 0x1d0c4fc883099c3 0x11fc43382f893f3 0x115c4b385611c62 0x142428688ab08aa)) (q (w 0x2c6c70f89f90c02 0x1b9448d8ce11cc2 0x25cc2e28c21141e 0x3a440c282f986da) (w 0x2e4c2278c8490cf 0x27e618f8d2f1c7a 0x387e3eb86371039 0x217441c8e050e95))) (q (q (w 0x85c1bd4e059056 0x318458589f91d27 0x61413485b71ca2 0x3a441b689730ca2) (w 0x219c18f82d70646 0x12cc1ef84d093f3 0x102c4cc4e95895a 0x2dfc268887f0746)) (q (w 0x8024ccc0090782 0x32bc4cc8e979d26 0x283c37288ff1552 0x46c134832313f2) (w 0x219c748836d12e6 0x1f9c60b87de90cf 0x1ac41fb80249333 0x193430586850d2e)))) (q (q (q (w 0x37b442c8e37089e 0x3a3443b88191092 0x14bc32885c5060e 0xdb44b989cd1462) (w 0x12fc25e84b90236 0x29442998a008c17 0x24c2278c13086e 0x23d443b88531c6e)) (q (w 0x3a4c5104685896a 0x304c51f82c3063a 0x23d45d48ded10b2 0x1a1450784b504d2) (w 0x12fc305836d12e6 0x182e0c2811b10ce 0x18a431285491b69 0x1ac61c7889e8d0b))) (q (q (w 0x219e1df85b11322 0x227e1b689730ca1 0x1a1625a86850ca1 0x38dc42c80931be5) (w 0x28c408d86851752 0x27dc60949f9897e 0x28062278e370126 0x25cc74889cd13f1)) (q (w 0x2c2a4fcc60b06da 0xbaa4c2c5a5130a 0x86c1008a210016 0x18a431285f918e2) (w 0x39b453e885e94a3 0x12d425f8a511752 0x61408d82691842 0xbaa53ec9f90c16))))) (q (q (q (q (w 0x305e5108e570bf2 0x305c0e88e9318e1 0x267474b4c17822a 0xc7c1918c3b18c2) (w 0x1f6260bc269182e 0x283c6d84db59832 0x305c736836d12e6 0x182e30589f914fa)) (q (w 0x194469089c10c81 0xd5c032836d12e6 0x6d24e0c8a705c2 0x270c1c88a2f19f2) (w 0xd5c03285b70b1e 0x1b824fcc8a705c2 0x12d425f89fb15a6 0x27e469089c11852))) (q (q (w 0x25cc328818504d2 0xb841ab806506da 0x3a2c0da49c1914e 0x28bc53ec64106fe) (w 0x270c12f825b0722 0x283c2d886e5048e 0x229c1ab80651382 0x25cc134865105c2)) (q (w 0x32d24e0c60b06da 0x45c08a8e09056e 0xdb44b98a3119ae 0xb7c23a4c1784d2) (w 0x17dc60b831f1caa 0x28c4477837b13de 0x305e1b689730ca2 0x305c690cd1506f5)))) (q (q (q (w 0xdb44b98a3119ae 0x38ec1ac4c1784d2 0x68c12d82631be7 0xc7473d8e5799be) (w 0xdf451986290a92 0x34842a4c8ef06f6 0x194466b8c17096a 0xdb44b982691462)) (q (w 0xc7c67a8e08982f 0x392e15b8e4a9cf7 0x23bc134837b1c12 0x5842f74e09982e) (w 0x33d466f81a315ba 0xdf4314821f1442 0x304a2f7c8ef06f6 0x337a745c64d0c5e))) (q (q (w 0xdec18f8323042e 0x3a2c42f4e9191de 0x19442db85ef1cda 0x305c70484b5097e) (w 0x46c1b6897304d2 0x38264e0860b030a 0x23bc5108cb51cad 0x1c0265ac37d06f6)) (q (w 0x3a046ff89b50c0a 0x32d415b84e90c9a 0x335c4e68117022a 0x2a5265ac37b141e) (w 0x33d413181a3192a 0x32d418f88ff1d22 0x3484477837b06fa 0xdb44b98a0f19ae)))))) (q (q (w 0x32542bb4a9584d2 0x27341bd8629043e 0x6144e08a95096a 0xdb44b9860b0236) (w 0x283c66b8d211c12 0x9a430589c11c12 0x10da305c36d12e6 0x1d72299c5c30a66)) (q (w 0x2c6c37749c199e6 0x1bba0cace2f032a 0x3a343284a95936a 0x65455d875c996b) (w 0x2734305811b0ed2 0x32d4342836d12e6 0x342c36d12e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,16949685320931284596141119062757670946),(18,98531217857765665227227208),(33,122607224692830),(42,90068884532268669761585190),(55,9150620958851165044766),(64,36875705896008547085983770),(68,113259361722383),(83,113261375783055),(84,8781713157805590560972),(93,71334740848004539675189385),(95,1053944574902657067),(105,58035339130936131205513280),(108,1103480875222524053),(121,64383048328715367900954771),(129,1012654900665982928595003260938),(169,12483526811),(170,125903880405126),(173,113260166905886),(174,1116992773615968284),(178,121508115734677),(199,85772108431393),(200,10470162465),(202,106113072898078),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,1026919682631073959),(239,9150512902146922102862),(241,122406174417886809864421391),(243,10847144907794660253702),(244,10847144912192706764806),(255,614080524921291490776385372192),(256,1035923583082487942),(257,1035927981128999046),(258,1035927981531652230),(261,1116994974384054330),(262,13282196230454150496295),(279,10994736881380184383498),(285,133606435250206),(290,837765199746654346),(291,1053937981860438154),(292,1053944578930204810),(295,71032620078056829302931594),(298,11677712430),(310,2596450506284257890817111471898639),(316,71939498851661743459262635),(350,105564995960976),(351,1049403591276150822),(354,9003105606937009897652),(357,36876591447815424003498039),(359,282280554095039643588122443794),(360,11289920815357093109778),(371,837769598330101906),(372,1089971177462849682),(373,1089973376486105234),(375,4464621008333423632416),(377,102816619405459),(380,330792679866996625331060396752724017143840),(382,1026919682966642856),(388,62870046285209169762017416),(397,69519986937908557700620435),(420,8670974120176341196938),(434,16309371061),(444,12953321521),(449,80273610948675),(461,14794739153262386675778),(470,1876124),(474,1468229558448218118),(481,8781695141206782566535),(483,1035941177416278150),(487,15704481822),(488,8929282580404407533741),(492,16712097945),(497,109412682498185),(506,1026921332435419304),(510,12175328513094859710474),(511,12175328519691929477130),(516,113263389532298),(517,128656552321162),(518,128656686538890),(523,1067482319538315442),(525,73148424621736776397291639),(529,62871706699349633019265160),(533,8154384215269987958920),(537,423389497565749318),(542,71939683485758758525157544),(543,936862535504150670),(544,127557845319710),(559,584374197137547169209099985036),(560,14027440272),(561,9039931519648602062987),(566,4827792911429812183138106617438374),(570,133055135768722),(572,35737886392351),(584,927821796849270862),(586,133604958249113),(615,864776896603971648),(621,133051376877661),(628,16242262139),(629,3947959048583220944927),(630,28110846098317551004565532),(637,4464575972337149952047),(639,414381198463688735),(643,1071983720074649671),(649,194620672491619),(650,194621209395299),(652,68613440138143526198296711),(653,16242229475),(654,16242262243),(664,38690017061723814897672240),(665,2596443093152718591545483249188878),(670,16711876713),(676,616566381405209996681700368536),(691,14161502355),(692,2271889873848535090615370251567138),(693,13282196222757367775272),(698,136355080093896),(699,128108541313192),(700,9150657044280012767398),(705,486447588594638895),(706,100063545024542),(716,8117346603139205382289),(720,269902968788200383292715319340),(724,130307833036972),(739,1819521877275213875),(756,1675403390463148084),(757,1675405039931916340),(759,5050901892648934554870632932556952),(760,136905506881717),(766,1117027414004367540),(773,58337422881249267879763993),(775,12282282137),(778,38690090848689662831566896),(784,133053121749022),(802,9003074067446503940253),(814,1094504467058352298),(815,14351864145614343323654),(816,576522881958543377),(817,2312442300355490579888528234397714),(818,606664070238193087282589221030),(819,14315123789751604543522),(820,15089887040847405711394),(821,102816283852946),(822,837720113527865376),(823,3318025),(824,133056611442718),(825,10470252679),(826,3350797),(829,3318037),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,5050891977944949590680253459980313),(835,1004405532986228875),(836,8523395675534191108231),(838,3186987),(839,3350827),(841,3350833),(842,3186995),(843,14315123807345938333762),(845,247606446115881701997610811420),(846,3350845),(847,130307833077937),(848,1933405),(849,15053083661530871676982),(850,14647165200672710262850),(851,3187043),(852,14942313105852063088706),(853,15052993570294320398402),(854,3187015),(856,4827778053430401524721643029053582),(859,3318091),(860,1067450427056726096),(861,73145399157525012705910878),(863,1040453573807628423),(864,80273610948638),(865,8412557571358731862170),(866,133055806841033),(870,2434149150677748454006948261855266),(871,1058448728514674830),(873,1035908187906162790),(875,1089951383434608754),(877,117111881121927),(879,80273610948720),(880,1116972981198831736),(881,1053922586415644778),(882,15705358563),(883,16040878255),(884,136355885244595),(886,977381735594729625),(888,544971292731129894),(889,864786795630829615),(893,62127709175822),(903,684627416971264024),(904,941322696770453535),(920,8412557569709464420508),(921,8966153550553756868782),(925,510087820219908679208912601166),(928,616547338535794468622944296999),(935,37178785752499914044407826),(936,7084031659497677651982),(951,105561371598912),(953,819735405792378934),(955,837749804301860922),(956,864771402066083904),(957,8929296118144344219787),(958,576509136116899857),(960,1089999759597133854),(962,80273610948698),(963,1876188),(965,544997684231471129),(966,8670987650768647307402),(968,1026919683100868776),(970,576525630670880859),(972,36876185524866912287866959),(973,1581089),(974,74962330112222404330373327),(979,1094493470600011923),(980,73448811289628777125167251),(981,74962182506742967994884294),(982,1117025764199792812),(983,1121530463137759433),(1027,1053945129088696492),(1056,105563317731361),(1072,1639370194860736556),(1073,43985767317574),(1074,62127709175878),(1075,69823878797960874911457422),(1076,1026942225639678146),(1077,127008090243279),(1078,216198623455862801),(1079,4722659247634904252433),(1080,4353895526037841174575),(1081,1117019161626460249),(1082,47152829736813112009818144),(1083,136349643309145),(1084,783720353071489158),(1085,71939757236698009872507022),(1086,4722875425365424341009),(1087,1117012018828288152),(1088,1094503917638443206),(1089,1026940025743884441),(1090,4722789871818058752025),(1091,576509136184016927),(1092,576509136184287263),(1093,576525629798441019),(1094,126453501706321),(1095,9664339998),(1096,576527830633734238),(1097,94018714427538),(1098,752166015937077346),(1099,130857723322563),(1100,74962182506742967994745030),(1101,1071975472530317447),(1102,1040456872140914830),(1103,8781519474427733721135),(1104,8412670175645416308881),(1105,269902968788123804504984715298),(1106,100617059246215),(1107,133603213631658),(1108,105561371533376),(1109,10469900381),(1110,702623118883528763),(1111,508958440845156369),(1112,8412715208892306628743),(1113,12483256427),(1114,126456051998839),(1115,136354878374007),(1116,761200153763561526),(1117,95),(1118,481917598943272974),(1119,36574175430885540693934112),(1120,8965991420966902775942),(1121,1058470715122966618),(1122,508942495175229478),(1123,109962371203209),(1124,122059818082454),(1125,12483518599),(1126,4464643552723060965414),(1127,38690090871220856651710520),(1128,1062978716488294539),(1129,8523395679930627276950),(1130,16376479915),(1131,16712007833),(1132,576511335207272479),(1133,707150362641645626),(1134,2028448957264014187371642338213922),(1135,127007553347786),(1136,14899863727),(1137,1117005969500332110),(1138,8781442908839042203787),(1139,106114617548960),(1140,1040432131183337622),(1141,16712106137),(1142,6863008500583537827867),(1143,229),(1144,136347428249630),(1145,136351656632350),(1146,16712098008),(1147,106115422896301),(1148,16309330098),(1149,12550815883),(1150,8781708627814328426662),(1151,14899765398),(1152,1062978718233223343),(1153,1117025761380720704),(1154,1116998272918937664),(1155,136905506963634),(1156,1094504467595583658),(1157,8781690632659420176526),(1158,8781650092566125289614),(1159,136905507012824),(1160,1056798),(1161,16644055070),(1162,16644571265),(1163,7969948303579313021064),(1164,589326561757607511420547760262),(1165,15704998011),(1166,1044962120432017583),(1167,1040432130981970062),(1168,8486340029205837258813),(1169,8929061886975671803965),(1170,130857387450534),(1171,783706608773414958),(1172,116560246309013),(1173,16309330130),(1174,932347939015483531),(1175,122060086124691),(1176,1035930179346415643),(1177,2031745),(1178,102816619602090),(1179,2040037),(1180,126456051982451),(1181,133603213631654),(1182,14295900304),(1183,8781708621766947094667),(1184,1035927975893524519),(1185,66528238559257),(1186,544971293066715168),(1187,133602945179801),(1188,136123914136696357036982884273683326713862),(1189,4353683833213707083801),(1190,97309933486094),(1191,54407565543407564495143048),(1192,100616455241779),(1193,71939277558301695017074823),(1194,941322698448797744),(1195,4353724365610353369110),(1196,589312355477089803850874290208),(1197,1116998270905163831),(1198,9150639005139001606187),(1199,1071985919098314891),(1200,1071985919098216587),(1201,4722911454162376327200),(1202,4722875446807511818257),(1203,544999334170386520),(1204,8117143919712879181880),(1205,4722875446807511965743),(1206,38690090848697359413026863),(1207,864757652734271518),(1208,78618302996522),(1209,8228072085981321756719),(1210,508932599234945041),(1211,1117027414004408500),(1212,463901001410535438),(1213,4353683833214512390169),(1214,14765433011),(1215,69520872399639044158505094),(1216,1802349),(1217,15704481904),(1218,1117025764266901677),(1219,66498483964537087903039633),(1220,515041091202301341315915432076),(1221,8781474434036165386382),(1222,1076474122610204806),(1223,999917878425231510),(1224,127007486197902),(1225,38690090871222506590363704),(1226,122059884912775),(1227,8412710712439907877058),(1228,9150620990732706971673),(1229,122059885191318),(1230,115462613680263),(1231,806211407468380186),(1232,4722911480554212614192),(1233,1058442130840731787),(1234,8965991420965225054342),(1235,71939720343210412343918790),(1236,40377896820013243709394736621514317862),(1237,1094477526070509718),(1238,69517957539321729878720542),(1239,16241868923),(1240,1094477526070542490),(1241,136905507045596),(1242,508958440845213713),(1243,71939277553793147855814795),(1244,133603213631638),(1245,553978492321464352),(1246,136905573867689),(1247,66524816048153),(1248,113255871938590),(1249,1094498968359362743),(1250,100617461874835),(1251,576527830633832542),(1252,1071983718934585510),(1253,1099011915513651410),(1254,15503966415),(1255,549504033309311041),(1256,133055471313042),(1257,12953297049),(1258,508950193568473105),(1259,3948017612972643049501),(1260,4501487493027436552234),(1261,134702725243050),(1262,549710664971540744981271240730),(1263,127008090218643),(1264,127007687565462),(1265,8781650092566124912779),(1266,1071985919098740941),(1267,14765629613),(1268,423381800648318990),(1269,423381800648433681),(1270,4722659247085215547417),(1271,16376479921),(1272,1892559),(1273,16712098005),(1274,544997684567400527),(1275,3948026620171965292558),(1276,73451062121197132072804526),(1277,1094496769738727571),(1278,1581105),(1279,8966176068551893532811),(1280,41210246422078672349311687918361108511),(1281,105563317084191),(1282,4722911470106905747488),(1283,75264635254961033997729862),(1284,100617260589203),(1285,5903647236803349586055),(1286,12282380423),(1287,15772401871),(1288,544997684231815238),(1289,8191327261707488919698),(1290,73450914385104509913620614),(1291,4722789871818059030553),(1292,12282380441),(1293,69521425955102886645530818),(1294,4722875449006468112431),(1295,9187577548521060679760),(1296,1035928531555958952),(1297,8744815162209313816770),(1298,36875705900513246224801823),(1299,127007485812883),(1300,62129655578703),(1301,4722789871817521881117),(1302,4722875441310759321679),(1303,14161469587),(1304,15772475614),(1305,136904701575337),(1306,8781690634858375987335),(1307,1949903),(1308,36875705900513244144156691),(1309,4929214862968606165671941969109056),(1310,48383880863775),(1311,36876185511337968712146975),(1312,12282150963),(1313,133602944925843),(1314,128108541313191),(1315,74961592125354319019557047),(1316,8634004073578532175919),(1317,576527830231081054),(1318,66498779112442267255906444),(1319,136355684122803),(1320,75264561531089015583203502),(1321,360331405596811281),(1322,16711917781),(1323,423388948413816864),(1324,576522880616620064),(1325,128655075270710),(1326,8707791023487574589472),(1327,549489738181656602),(1328,999917878022160519),(1329,100617260769449),(1330,122055857741895),(1331,4169446095851568226321),(1332,126456924520550),(1333,133056343490679),(1334,576525631207751771),(1335,16711876789),(1336,576527280475193435),(1337,13758734493),(1338,71938244396500788295458962),(1339,13318999627365622546498),(1340,1089999761275011166),(1341,7084126249934266040379),(1342,584366338566186739272311259274),(1343,3948026620171965292614),(1344,121509726724252),(1345,16711876821),(1346,9187505490382368080066),(1347,1998941),(1348,66498742309027761852973196),(1349,122059884716167),(1350,50033685176349),(1351,614089292400864661346956189867),(1352,549497984988717133),(1353,1026942224498704541),(1354,5313171251669196079134),(1355,837755296490463263),(1356,122060286877767),(1357,1089993170111594694),(1358,7785075489943191248922),(1359,1121527164602958025),(1360,1049465722005545110),(1361,1040453574210502857),(1362,1076488417939357864),(1363,1094504467595583690),(1364,16309305557),(1365,999917877821104281),(1366,133605830860978),(1367,133605830877365),(1368,9150512902143969075257),(1369,6862873412939977310232),(1370,4722875438011351556121),(1371,1103448436743397464),(1372,1071983720075436198),(1373,4722875441310490812448),(1374,9187523510829668098217),(1375,73450951463264434129584322),(1376,133606502326451),(1377,1040453574210011271),(1378,8412670172896100368519),(1379,977351494192463904),(1380,133605830910133),(1381,1121521666105114818),(1382,16309256373),(1383,1103515514603757718),(1384,119302380855327),(1385,1040453574210281607),(1386,102815746990219),(1387,129205166907531),(1388,9187505488733100589209),(1389,136904701575369),(1390,15772385453),(1391,8597223191922861334678),(1392,9187519002281566986393),(1393,16712007861),(1394,16711909557),(1395,14462706746241732370438),(1396,3947895998188370518033),(1397,1089973926376145066),(1398,7674638247921580048399),(1399,1090000867967975594),(1400,842273746773524627),(1401,9150620988538381877342),(1402,102816619602074),(1403,7969754636150751019153),(1404,423388948413816857),(1405,1062974870412394690),(1406,133603213631642),(1407,53199119357155448965939336),(1408,136905506996401),(1409,127558852821199),(1410,576522881690361904),(1411,589330491504476598005464105154),(1412,9187451428493732511913),(1413,16376488109),(1414,133055404171465),(1415,71939277558301698439864459),(1416,8670987650219026014347),(1417,123616834470152191827386402),(1418,8295822474699434306437581642154016),(1419,8781650092012006416459),(1420,819750800968704143),(1421,12953297041),(1422,1026942225639629000),(1423,74962366992199753001402566),(1424,116009685147786),(1425,999917878424813703),(1426,2150183023526277184971203076702218),(1427,508956790973792285),(1428,102816082509963),(1429,94011465785358),(1430,1116992773347090489),(1431,450646747774265468561526218784),(1432,36574175430885540693925920),(1433,4722789871267766075421),(1434,873792346357121158),(1435,74958123605972226062663705),(1436,8966189605742276329642),(1437,8781677113610308010119),(1438,4722875425365692776465),(1439,355810761995796511),(1440,10201079841),(1441,4722875425365692899360),(1442,4722659249284574347289),(1443,122105197422654854925770786),(1444,819754099772031030),(1445,508958440845205521),(1446,4722911454161906434073),(1447,133605831155925),(1448,8781442908838572466311),(1449,129205167055002),(1450,1094503917571219669),(1451,58034195414786414059061384),(1452,71939277553795349765021835),(1453,8781695141208057569449),(1454,589330189051575192122328989834),(1455,136354877857822),(1456,67078129066063),(1457,67078128910401),(1458,62871485144761566481203340),(1459,990879889489027212),(1460,14765400237),(1461,7637771781922016583734),(1462,1040428282691272873),(1463,12550750355),(1464,3948026620722459303962),(1465,486447590205251631),(1466,936862535503716487),(1467,1071971074416189575),(1468,91812442529806),(1469,1103514961828012178),(1470,508963937799643153),(1471,8191327255111224582282),(1472,4464643520832861364249),(1473,8929224046804464746642),(1474,873796744135131270),(1475,8966135548799832473746),(1476,517972787932479526),(1477,8486502188486216564870),(1478,127005875363990),(1479,71938244391981243870298246),(1480,71939609680754869359984774),(1481,98967590600816),(1482,83568924041249),(1483,127008761307302),(1484,71939609680756518627426438),(1485,824241198402494506),(1486,100617260753031),(1487,896281203945783334),(1488,8523422699330777702594),(1489,8523413689381267292294),(1490,599232499111764944048062873734),(1491,1089987120784113843),(1492,1116994972370542650),(1493,16376299676),(1494,837748699420827695),(1495,9187451396603197095984),(1496,1876088),(1497,11031603344631304355874),(1498,4169256924873861890073),(1499,15369625702),(1500,8928800657305221160990),(1501,1071984270166843558),(1502,1071983720074961031),(1503,1040453574210429078),(1504,508942495175229454),(1505,1121529913449144499),(1506,4722659249833927507985),(1507,4501523527323087593514),(1508,927827290380312609),(1509,136905507037410),(1510,1121521666105172172),(1511,1071985919098724522),(1512,4722875446807444717585),(1513,62128313196576),(1514,12886081569),(1515,6040068121),(1516,927843781712404495),(1517,102264782938136),(1518,50583575322656),(1519,927847080649941007),(1520,8929021365024385925136),(1521,1089970077414260850),(1522,71939498851661743459262606),(1523,564559297937638673671957897362),(1524,98967590600734),(1525,98967590600794),(1526,71939498793112749145948328),(1527,508965587872505870),(1528,100061799694365),(1529,8781523980229606236330),(1530,8781523980229606236333),(1531,133055739748507),(1532,136355684122804),(1533,864790096045736000),(1534,864749957629435968),(1535,4722789871817454780433),(1536,8966189605742343676070),(1537,614087779582941778578738987064),(1538,16376479916),(1539,1071985919098577069),(1540,129207784300717),(1541,13825605713),(1542,7084094716488523907097),(1543,56220806572743689259925536),(1544,1116978479696125980),(1545,136349643128921),(1546,15503966383),(1547,329431716816501001809819241474472077025312),(1548,837755298839748666),(1549,1076475771407745158),(1550,62128581632032),(1551,8670987641421523443850),(1552,7600927823471470903328),(1553,1058473471284658342),(1554,129207851794603),(1555,102815948292235),(1556,16712098028),(1557,8486321992267675230262),(1558,8781708649256550097071),(1559,8781690634856295686279),(1560,8781442908838773792903),(1561,6494042137350181625991),(1562,1071953480082710663),(1563,1004399485672153223),(1564,71939314388726255191449766),(1565,136905574105255),(1566,9135377725378476221837874714749569226125850320910),(1567,1067475718978773158),(1568,589330187723269991831885406374),(1569,4464621031976145002543),(1570,65289410570967669760229521),(1571,16241352734),(1572,35737886392352),(1573,16712040629),(1574,50583440990233),(1575,4908922549539825965447585699610654),(1576,292764215570333721),(1577,927820691297132586),(1578,9150404786069051260958),(1579,599232500440079157037668876488),(1580,1094503917571219657),(1581,9187550532427431927977),(1582,136905507037415),(1583,133602945179798),(1584,134704335896755),(1585,133605830836371),(1586,15772401839),(1587,134702456807590),(1588,70428415494743934446977218),(1589,1094503367748239538),(1590,12953444525),(1591,1071953480082833547),(1592,1089973376687440038),(1593,972870438983245959),(1594,586850075887736166076705276042),(1595,8117342099539577962640),(1596,129208119345182),(1597,33853022344527157685223464),(1598,864776894657339423),(1599,136904097546441),(1600,589330189235921020824535269543),(1601,7158178969947227742342),(1602,544987237864570912),(1603,136351656632432),(1604,8633652752127076556879),(1605,4722789871268302938141),(1606,113261912137782),(1607,62129386946608),(1608,7969808679346547925128),(1609,35738087718941),(1610,136905439699145),(1611,576525630670856271),(1612,508942495779250208),(1613,128656552321179),(1614,18112759891526742782501747786997104674),(1615,1035927980054863896),(1616,71939831077705953421156518),(1617,8781708650907428307148),(1618,133051108515864),(1619,130857656164558),(1620,599232499111751435999570624679),(1621,69521425955100687219212422),(1622,12282093703),(1623,136905506996391),(1624,1121530459916198055),(1625,1094498966211616915),(1626,1121529913381994679),(1627,1121530459916198038),(1628,71938244396500787288752267),(1629,1695919),(1630,71939794188743396533059756),(1631,932341339932188702),(1632,8191291231260732743815),(1633,100617462005907),(1634,9150675058121249792105),(1635,1116991675178483832),(1636,4501492001574866247722),(1637,85772310077578),(1638,819740354534367366),(1639,1049431082355728518),(1640,62871780364736984255660168),(1641,102815746875531),(1642,102816283811987),(1643,1053945129424298158),(1644,130304678707373),(1645,8117382631936224346265),(1646,124806650757288),(1647,8412557571359201657000),(1648,136905506963607),(1649,8412526040113757872262),(1650,8929151952371149840465),(1651,12953444521),(1652,111612980969628),(1653,1058452577610760367),(1654,972878135564640392),(1655,7121253957703136583710),(1656,4722789871817522159645),(1657,50582836740126),(1658,68915893003520062491336849),(1659,106114617417873),(1660,133603213631623),(1661,8412557571358731853959),(1662,18777373889419200718953653516160606242),(1663,7121285484550198460446),(1664,136904634179752),(1665,8412715218238961189014),(1666,8596759261228663439377),(1667,8634121186415935275143),(1668,71939831041687053751648426),(1669,16711819465),(1670,1058470170803429546),(1671,8670987630975357599883),(1672,100615447625752),(1673,4722875446807444709393),(1674,1117025764199792817),(1675,79168125919262),(1676,12282380435),(1677,127005875388591),(1678,8523422685585472848022),(1679,133606165790750),(1680,1117025764199899316),(1681,810742502202212376),(1682,100617059377302),(1683,21269940099887927812431337643221180433),(1684,102816082665619),(1685,1026919682631098536),(1686,14966014030),(1687,927840490828922958),(1688,85765866643483),(1689,216198623187427345),(1690,16712098024),(1691,481918149437243418),(1692,3948017612972643278879),(1693,128655343706227),(1694,133056611958907),(1695,67078330433630),(1696,66498447125093785481150608),(1697,85768014356507),(1698,579418204780306353283685335054),(1699,1035926881885814886),(1700,9150620988537844391975),(1701,8590934134),(1702,3947868970543292342289),(1703,355825057190371342),(1704,8191291231260732776587),(1705,94011465785382),(1706,4722659249834464370713),(1707,873792346222944394),(1708,12483256350),(1709,355810761995763743),(1710,873798942822842502),(1711,106114617442449),(1712,1094477526070567051),(1713,1099011913835569335),(1714,1076485117055426698),(1715,3468402267055859392538),(1716,8744797145060078903469),(1717,75264229480686291741327529),(1718,720662262377971805),(1719,8781438401939000901767),(1720,8781708631663357329583),(1721,8255307835),(1722,4929214851785857893864218459160721),(1723,2373324208112046637570627813646370),(1724,837770148085809267),(1725,74960485185556822413262912),(1726,914281307998478367),(1727,4929214864178786508055403566620806),(1728,990850748470747183),(1729,6530723929370300702752),(1730,4501492001575336108111),(1731,2596450522604940927565540666638362),(1732,1035927981732978822),(1733,752167662586880050),(1734,69520318754093312647086144),(1735,121510196510876),(1736,508942495779258400),(1737,16712098012),(1738,130299712045135),(1739,15235530927),(1740,3984978655114472939567),(1741,1089998668676251814),(1742,297135835857880420980431011864),(1743,102266796204086),(1744,35738154827808),(1745,8781690617264579412143),(1746,1121529913180438685),(1747,16711991477),(1748,16712024245),(1749,1094503917570941109),(1750,8744301688622559010863),(1751,1053968764628787306),(1752,8929278076251399962718),(1753,508942496047685664),(1754,102265051127866),(1755,8929061901823508865193),(1756,73146875099738176099835918),(1757,8781708622316568699019),(1758,106106026541070),(1759,70728875710867016419557407),(1760,481935193209561117),(1761,102816082534539),(1762,292759816852725777),(1763,292759817121161233),(1764,819705715018350624),(1765,136351656632410),(1766,136355146326136),(1767,8781582520427289559175),(1768,99517682008208),(1769,73146727507769547103027344),(1770,106115020210320),(1771,927820693310414895),(1772,102816216883354),(1773,106115422855322),(1774,9187550532425552830630),(1775,4464643526331560509462),(1776,995398333932773533),(1777,8781492448434943303822),(1778,927841584702472224),(1779,35968457975834282608156703),(1780,1089933786348920879),(1781,927784408554283055),(1782,1117021362931589240),(1783,1089998115900416169),(1784,128655343706142),(1785,1062952327806460061),(1786,1572993),(1787,2596443082875446996613553537155103),(1788,16376479925),(1789,274745968703152142),(1790,128658296496230),(1792,508957340729597981),(1793,842270990074765326),(1794,74961001577297295834857504),(1795,8928908749195447091224),(1797,7084126249935675572288),(1798,1116958684460212256),(1799,128656685883470),(1800,9187518982488143069353),(1801,9150404794861318774800),(1802,136903694106736),(1803,1117025762320244814),(1804,8633652752125667172382),(1805,3948013102775341932558),(1806,3948013102775342063647),(1807,113262180917326),(1808,134702188167317),(1809,864741711292137504),(1810,85772310036623),(1811,69521204567150204940370054),(1812,247606446115904219445924741148),(1813,85772107784223),(1814,1053944575976980574),(1815,10470228001),(1816,576527280676577368),(1817,62265288096864245456830488),(1818,74961001559282895580528672),(1819,1117005967486820430),(1820,10201727009),(1821,129753177890971),(1822,810746350761476216),(1823,614080524773717556881561190432),(1824,75264598415575460902961320),(1825,1121529913918742696),(1826,1089973372995944542),(1827,1427412408979975027602812408804589003824832578),(1828,8965959893569615552647),(1829,569521333964278446515954237585),(1830,614091408131553801658416070824),(1831,1053968769125146726),(1832,8486502188486216835222),(1833,8818584120806973169814),(1834,8818584120806973300886),(1836,15906381997),(1837,1121527714358689959),(1838,66800715464475091397607563),(1839,1121523864725569715),(1840,614087778033415278584683757600),(1841,1117019163908300858),(1842,1117012018358452376),(1843,124806851911818),(1844,133056342990967),(1845,1116971880411881488),(1846,136355684073591),(1847,1116971880411979792),(1848,1089984369185931345),(1849,4169387542458738794527),(1850,614080523888165746706108579872),(1851,8412584595156257628305),(1852,1071983720276967622),(1853,310371750167755438656677109435903681167392),(1854,136347428741232),(1855,126451824091248),(1856,133056342974576),(1857,1089997567486255182),(1858,9039994589287791878342),(1859,1040453574210478230),(1860,1089999768120123498),(1863,571986635572726936274026749984),(1864,869297544702034070),(1865,12953395367),(1866,9150584976239540502678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fe50786e519c1 0x12d41918abb0eba 0x1da40ca88f5195e 0x1dac3188a4a832b) (w 0x25cc3428765032a 0x182c3aa811b06da 0x1d742278b37032b 0x25cc32887690b62)) (q (w 0x1a163cd860b06da 0x18046428e470a11 0x1d843ac8a4b8ac2 0x1d943b485c5097e) (w 0x182c0ca876d0d0a 0x18043aa8bb90f36 0x6543b686850eca 0x37459a41958c16))) (q (q (w 0x33e41ab8355063e 0x33fa342c75b05c2 0x12842ac831903e6 0x152425a861f1cf6) (w 0x335c4f7851d1a2a 0x25cc51889cd0ca2 0x5e41bd876306da 0x46c0ca868506fa)) (q (w 0x33ba2a4c60b04d2 0x190457286ef04c6 0x142428684e108b2 0x1da41be817906f6) (w 0xc6e18d81508ab3 0x39341aa83570486 0x2c6c15a82b71cee 0x1d8c2ac89b50dde)))) (q (q (q (w 0x1da41be817906f6 0x152413481950d0a 0x119c63f45598c16 0x179c31685cf154a) (w 0x1d9c3c085b7043e 0x19442f786290c4a 0x156425a84bf0eda 0x1dac2a487650c0a)) (q (w 0x25cc134837b0d0a 0x654305811b06da 0x97c0728a7c832b 0x229c4e1835704b6) (w 0xaea2a4c2e11ac2 0x1ac4223455984c6 0x182e0a187d88bdf 0x2712342c9c70e59))) (q (q (w 0x11644b246b18216 0x39c5d247818ac2 0x12c425683230076 0x802073c1131432) (w 0x12cc19189658782 0x8024e2c1131ca2 0x86448b49c78076 0x44c256832308de)) (q (w 0x28846548c70922f 0x2cd62658ae094fb 0x1c9451888bd0e4d 0x1c541b689730c02) (w 0x1c34042837b051a 0x36943968b1b0dd6 0x274c0ca871b0e46 0x2cde0ca89d31566))))) (q (q (q (q (w 0x2cdc5d2c0851b71 0x2c6c14686eb1ba2 0x274c386826906f6 0xbe41914b37832a) (w 0x17b465a84b51876 0x38ac1b6897311ea 0xbe659b81950e1a 0x16c43938a010e39)) (q (w 0x18043928a311d1e 0x1ca43868b371c56 0x1cb41b689730ca2 0x2aca17cc19505f2) (w 0x38ca17cc2f9032a 0x189425a84c310ce 0x2e415a8d230bf2 0x25cc1be837b0346))) (q (q (w 0x1c34715872306da 0x18143928def166e 0x193417c81950e56 0x1c5417c872b0c62) (w 0x1cac3188685032a 0x2e60ca871505f2 0x2c0465786ed0701 0x28c45078e0511ea)) (q (w 0x286217cc36d12e6 0x9a417c895d133e 0x1f9c3a581410c96 0xf643a5817f07b2) (w 0x1a166f6864c85f3 0x5fc376ca0f1c09 0xbe41ec86850e96 0xdb44b980b9166e)))) (q (q (q (w 0x113c599883085f3 0x283c3a1884f1046 0x18041b689731462 0x11bc6308baa8d0b) (w 0x19440898a191caa 0x267e116899e8e47 0x1f7c498884d1432 0x2e459b86850e46)) (q (w 0x1804325836d12e6 0x1c8a342c79b05f2 0xdb44b980b9166e 0xadc02282008e47) (w 0x7fc0d083810266 0x39440ee846f1252 0x9a40898a190646 0xdb44b98a0f03ff))) (q (q (w 0xbe430680b9166e 0x259425842f98e46 0x1c8e0898323122e 0x1e6c34282f91c59) (w 0x31844f7837a85f3 0x227c0898a191caa 0x2e41b689731462 0x39b42658a508d0b)) (q (w 0x39c25a8c20913f 0xdb44b98269141e 0x36c434280b905f2 0x2e41348685113e) (w 0x7fa073c79b05f2 0x292c13484b50e46 0x17141ec876d0ed2 0x2e459b836d12e6)))))) (q (q (q (q (q (w 0x1a143b287610eb2 0x2ee43aa41ff81ce 0x2e434281ff113e 0xdf2073c0e704d2) (w 0x64407341ff8342 0x2e659b80b903fe 0x39e42d8a6d1069 0xbe60f9821f0aad)) (q (w 0x153c55688f71a55 0xb8449d88a70e66 0xf661bd88ef0ca2 0xaec2ac825b1be5) (w 0x153e1be81a306f6 0xdb44b989cd182d 0x1a1605c837d02f2 0xdf40bc8ac70c51))) (q (q (w 0x1c8c3c0872c8e47 0x1ca422c86850e4a 0x153c10b821f1276 0xdec0ca82690dd6) (w 0x156452e454f8172 0xdb44b98269139a 0x1a161be817906f6 0x2712391cd0b15f5)) (q (w 0x96c320835917ee 0xf6434282bb0ab2 0xdec1b6897304d2 0x22aa15dc0b90a9e) (w 0x283c605850b0b82 0x18a45fc8d150b36 0x5e41468e91025a 0x73c0e889d306fa)))) (q (q (q (w 0x153c10b893b043e 0xdec15d836d12e6 0x28c418d42bb8172 0xd541ab8cd70486) (w 0xad415b8cf51a46 0xdf415d8b1b0342 0xdb44b9826906f6 0x2e605c88ef032a)) (q (w 0xdf4314812d1d21 0xaee300883c832b 0x20e218dc9990e29 0x1cf21ecc8310c02) (w 0x153e39f87451b32 0x142342c60110b1 0xfa606180c907d2 0x333a399c41f1935))) (q (q (w 0xc0c06c47818442 0x10e27a804281b3 0x2ce227ac2690de5 0x53c61346f38b56) (w 0x24c627e8a7e913f 0x118a43dc5ad10f5 0x16d46e744638a5a 0x26662b78abc92cb)) (q (w 0x27624c2c1d51309 0x37c66a49c58c66 0x13e627c8a049403 0x2682502c5b31b45) (w 0x193c61c49a18ca6 0xd2644f834894a3 0x1b32433c50310cd 0x1b9c64046cd8a42))))) (q (q (q (q (w 0x168629185a08dcf 0x322a332c52d0cc9 0x200c2764a5d89ee 0x29b60c38bc489db) (w 0x28fa53fc18710dd 0x195430d4a3f8c66 0x1406280864c955b 0x1e72559c4f71665)) (q (w 0x6b461e479d8a06 0x13de27b8a70957b 0x2dc227cc65509f1 0x196c50e4ac789fa) (w 0x2c260e88b08943b 0x258a599c1d11c21 0x5fc5594b378cae 0x13f627e8d269567))) (q (q (w 0x164c1aa852b0f21 0xd45c14b39926a 0x268441a4b719516 0x2ee612f8d2a9707) (w 0x91a5e2c5110da5 0x2e9c7284c1784b6 0x8946de4ba7863e 0x1bdc31b86fe9843)) (q (w 0x30e61c885de984f 0x8b405f829b0e05 0x2f465e88828987b 0x23f2640c0e10bc9) (w 0x6da47ec1eb0b5e 0x16cc2bc4c8b85be 0x8fc59c4c9b83f2 0x24945024b398b5e)))) (q (q (q (w 0x2f42654c1f90b66 0x1c025e8c707198a 0x291a657c84f0536 0x237265ac38d0742) (w 0x23722b1c5650ac6 0x7446db41e183c2 0x1e762d8879c8acb 0x2812551caa3075d)) (q (w 0xc0f44cc5855e 0x6bc33e82cf0d16 0x147c2918b7283d3 0x94c178820703d2) (w 0x22f451f8d3704ea 0x34820f4c14b045a 0x2e0c41c42cf99ae 0x2dce5e8885a8a3f))) (q (q (w 0x2dcc317851f1061 0x2fe42cd8e6d0c9a 0x23bc1468e4b1baa 0xdec32882cf0b5a) (w 0x270c1c88548859f 0x19450786e5048e 0xb8445389f906ae 0x24d2167c2cf0ca2)) (q (w 0x23f213dcd1504f6 0x147e4c28b39055e 0x147c328827b06f5 0xc7213dc2cf0a36) (w 0x194417088a70502 0x391213dc2cf04f6 0x2882140c27b1cda 0x18dc41842cf94c6))))))) (q (q (q (q (q (q (w 0x9522a4c7df0a3f 0x1e442f048fd8172 0x2c2c31e8cdd0a56 0x26164458830926b) (w 0x1f9a4fccc410509 0x246a531c85f0c62 0x38b259cc64d18ca 0x2dce47e8c6504f6)) (q (w 0x19442da8abb1045 0x39d255dc8fd02f2 0x19442da8abb0c02 0x2aee5b988fd02f2) (w 0x1434605819f1155 0x19442da8abb0a12 0x2aee1be88fd02f2 0x245c5b9cc6d0f21))) (q (q (w 0x20f4439819d1432 0x27543b64917896a 0x2c9c3a5819f0e12 0x2164415883907f2) (w 0x16d448b8b390c02 0x9ec1408651155e 0x2aec47e8c650dca 0x2abc42d427b82f2)) (q (w 0x7740f58b891726 0x12c463683230762 0x213c42a88770226 0xdf2140c4b50dca) (w 0x319455d828104f6 0x299c415427b91fa 0x21643b687091072 0x245e04981e88503)))) (q (q (q (w 0x9ee13d8c1511f9 0x225247ec2df1a31 0x9dc1aa48958a1e 0xe4465a49d5863a) (w 0x337c4ea4a67873a 0x2aee2cd88d093ab 0x24fa59cc2e31a31 0x122c74a493f812a)) (q (w 0x27ec17181150bc6 0xcf464c448b88e6 0x1de436f870f1707 0x280c5a087569713) (w 0x31c03981a49407 0x8641004bd18196 0x1e2e19e878a9883 0x215265ac18b0ed1))) (q (q (w 0x113c4984ccf98ca 0x370c179877899ab 0x33be0f5893a85e7 0xc6a67fc23d114d) (w 0x382a18dc715067a 0x1fc43f48a4b0c02 0x34563fa8717097e 0x3452690c4f70fdd)) (q (w 0x34843fd4d159406 0x1b0a690c1131372 0x34a361c359046e 0x1d5c0bf8739029a) (w 0x9ec6908d1481a7 0x34863008e069a2b 0x349e64c833d15fa 0x349c69bcb830e49))))) (q (q (q (q (w 0x310c2cd86429a4f 0x345469382548c87 0x1c2c52e871e9887 0x1caa693cb830e1a) (w 0x21426b0c71f09ee 0x349a6ccc83109ee 0x349a6d1c255029e 0x310c6d18b89029a)) (q (w 0x2e2668a825504f6 0x27fc3938633139d 0x180425f8c131ac2 0x1944538d609887) (w 0x23f438784bf1886 0x34545c484bf10e6 0x44c5c4c27b1406 0xd641218a789887))) (q (q (w 0x29e662189b91cda 0x6d41708a71102d 0x42c3c2835906ae 0xd5c16f86ba94e3) (w 0x6d235dca711372 0x29c61ac835705be 0x1aee5c48a790d75 0x14242f384e10c85)) (q (w 0x26e46cc825512ce 0x259e5c48d150226 0x29e6414862f1039 0x190a621c01914e1) (w 0xc7c2568bf70dd2 0x95408989b91b32 0x34544b384b50d76 0x53c39746439712)))) (q (q (q (w 0x1cbc0a686c08dd3 0x64c0c586bb0dd2 0x1932321cd150c86 0x29743a38ad71306) (w 0x21dc3b48601106a 0x215235dc643109e 0x26e407346e98c5a 0x180435d811312cf)) (q (w 0x1b7a35dc643109e 0x190c35d8b899886 0x297408988768d77 0x1d1c41a80e71372) (w 0x259a073c14f0ed2 0x1aec07386df01ba 0x39e321884f0c02 0xcf439087191495))) (q (q (w 0x180453d46439932 0x1c663fa86bb8fa2 0x190c19e85c51a41 0x26143ef46439932) (w 0x2ea44458c128e43 0x34da321c7210c86 0x1c64321c6430c02 0x1c86073825504f6)) (q (w 0x259e3eb888b1039 0x952390c1130e41 0x16b422146438c86 0x387c4c2c097080e) (w 0x246c2e18449089e 0xa644da89cf184e 0x273a525c5610c02 0x26146134a7b8c02)))))) (q (q (q (q (q (w 0x345648d844908b2 0x39cc70f4d21917e 0xec453d8d591a42 0xa6452584b50962) (w 0x13454985989a43 0x1cc693c0c51312 0x112444680970336 0x113c411883d002a)) (q (w 0x34de54687430a1a 0x2cc43ef86370101 0x34dc25a84ad08ce 0x1f7c3b288310296) (w 0x9ec38c86431a42 0x206073872104aa 0x116c5498a4d075d 0x5404b8d2708ba))) (q (q (w 0x113c4d6472180e6 0x1cbc3b187210eba 0x64c0c58a0317aa 0x5e412a87190532) (w 0x206073827b0102 0x9ec3fa827b0d75 0x18dc3c246bb81ce 0x66c09949ad8eee)) (q (w 0x18dc43a4a4d81e2 0xc846208a4d181e 0x2f6c4d682e30216 0x26d419e89af184e) (w 0x29ec14c88759932 0x27ec4d64c0f84aa 0x29ec60784b5135e 0x122c17187a8981f)))) (q (q (q (w 0x1f7c4458e69022a 0x12d44fd448b9062 0x1d0c4e78a8d1cd2 0x1b4c28f88310916) (w 0x2040738c0f0fbe 0x2a4c0b8448b8d76 0x42c52680f1009a 0x280c5ea87630e5e)) (q (w 0x62c0bc86c10032 0x20435d848b0326 0x18dc3f7408184f6 0x147e25a84ac8917) (w 0x2ea35dcc7d0ead 0x262454983af04c6 0x10fc1db80c9018a 0x113c44688230336))) (q (q (w 0x39a428684950892 0x2a343a18643139e 0x16403380151062 0x1c6453d883d00be) (w 0x2ee073827b0102 0x2614426899f063d 0x1124227888d1046 0x2ec4398b310226)) (q (w 0x4fc12a8a7b0fbe 0x9ec07380810e32 0x2f6c0898d208177 0x2ec2a48a4b097e) (w 0x9ec073871904aa 0x190e0718a088177 0x20438c8a7b0da6 0x1ea605d827b01ce))))) (q (q (q (q (w 0x374072851f10e9 0x1ea412a8299135a 0x39c04087190176 0x62c037408184f6) (w 0x9ec07387190102 0x1c64040818b1ab2 0x1c82037c0e704f6 0x35cc44840818336)) (q (w 0x1bc42780e70fc6 0x2ee3c58bda80df 0x164c0f5852b0d85 0x39e11e85af1a1e) (w 0x146c736864d09d2 0x1c6611e835d05c2 0x115c3558b451629 0x4a390c33d110e))) (q (q (w 0x166406287a98096 0x112404a80730336 0x30a43ac8871cc2 0x1cc0cd85990f52) (w 0x20f414682a50e02 0x1c944a388748f53 0x139c27187430e42 0x20c428484e109ca)) (q (w 0x20ec40487891cd2 0x1c02390c601107a 0xddc15287a9012a 0x289427084e70e86) (w 0x44c4a3851f08ce 0x20c4390861310e6 0x39a4731860116be 0x1c6413d8d8d0c9a)))) (q (q (q (w 0x18d463287f68a3f 0x345470f47218fa2 0xa3455d47a9889e 0x37c243ac5c30b7a) (w 0x158443a499f98ca 0x1ea648d85490f52 0x147e03787190a3e 0x11242278d511045)) (q (w 0x33fc7368d3e8e33 0x27ee2da844690eb 0x18461bb86110b85 0x66c1e388c90191) (w 0xa9453a87010b6a 0x184c1bb8153051a 0x21cc08984b10c9a 0x224438c8c85096a))) (q (q (w 0x1bc13d88751b1a 0x17c02c8011002a 0x178a38cc51f00ca 0x146c686487588de) (w 0x1940338cff09d2 0x1bc38c87a91193 0x454578451f8a3e 0x193459c8e688e33)) (q (w 0x28260cd816c8f53 0x147c44887a90da5 0x292e5338d5c8f53 0x2ea245c48b0fa1) (w 0xb8c245831f0216 0x393a05dcc43135e 0x292c05d8c4318ca 0x147c037827b0f52)))))))) (q (q (q (q (q (q (q (w 0x42e26787ee8177 0x133e274823f16dd 0x3942678d971385 0xc9444a85e4899f) (w 0x192c2b089af112b 0x37407284cf0a92 0x2ec3d48a4b01c6 0x1cba05dc06f0a3e)) (q (w 0x147e35d81930316 0x370c35dc18b0d81 0x1d72179c51f05e6 0x1d923d4c7ed0316) (w 0x2244533c7f50316 0x2aee35d877894f7 0x29ee05d827b14f5 0x1aea578c14f0a3d))) (q (q (w 0x34e28f80d3029a 0x26bc2a485611129 0x1aee07180dd01ca 0x1c86390818b133d) (w 0x1c82179c01105e6 0xbcc525801914e2 0x35640c5848a85e7 0x2aea44acaf10e43)) (q (w 0xbcc44a80d30d76 0x9ec05d8a7b0c96 0x35cc3f140bb80de 0x1aee02680c485e7) (w 0x224605d8891109d 0x146c42d80e70dd1 0x39e11e835d05c2 0x1ba63f18635199d)))) (q (q (q (w 0x2e2437440e781ce 0x2ec037889101ce 0x232426786de81cf 0x1bc073889105e6) (w 0x2bf4736406f8176 0x324a05dc85d139e 0x39e3f387b50532 0xedc22e8d7d087d)) (q (w 0x3ec0ba84e11526 0x1c2404180730102 0x2aa45578d4d04e2 0x212c372885912ba) (w 0x21743da82991036 0x1f9c73680110ffa 0x39c3a5876d141e 0x217413d87fd0c9a))) (q (q (w 0x113c04985328103 0x39c040882a81cf 0x1ed432682990eda 0x1ff405d883910a6) (w 0x206037885d04f6 0x1b843268b391cd9 0x20603780810177 0x8f432689b11cd9)) (q (w 0x23f437044cf8102 0x133e03784cf0a67 0x1db427f8b1711b1 0x158a374c8390fce) (w 0xdd42e1836106be 0x224647080808ac7 0x225625e8b4519f9 0x12c406483dd078d))))) (q (q (q (q (w 0x225439681130336 0xa34152870900e6 0x212440c87970ac6 0x12d4415844f10a6) (w 0x9ec3fe850d112b 0x1d2c27184e5089e 0x22444158c1d09ce 0x20e442e84cf0fce)) (q (w 0xa942b1499f80de 0x138c4cf80950e12 0x20ac2278c1d09ca 0x20643cb88391122) (w 0x1ff4429885d1092 0x20426787e704f6 0x113c46c408180de 0x1bc04080ba899f))) (q (q (w 0x2ee2d7893e8103 0x217a448cc1d1055 0x18dc31787e713fe 0x20e24cfc8391b9a) (w 0x23f44d8c7e70c6e 0x1bc040899f0dc2 0x267e54e89c28103 0x267c3728a0f1121)) (q (w 0x20e4273864d1cda 0x1bc42e814f0e96 0x28fa4cfc081027e 0x12e435580071472) (w 0x169c4c4819b0e5a 0xedc54983af085e 0x112422a8457087e 0x212c42488190f2e)))) (q (q (q (w 0x20e43f3885d1036 0x20ac46c87b50eda 0x39c554808f0e12 0x257414c827110da) (w 0x17c02c80670f6a 0x54c3b686e51cda 0x4fc32688590a12 0x14c42e808110a6)) (q (w 0x1bc13d87fd133e 0x22442da86e881cf 0x2044cf805f01ce 0x1ba2073c06f10ba) (w 0x17c07388910b5a 0x1bc42e8081133e 0xd841af81e081cf 0x158c136845704de))) (q (q (w 0x257414c82710532 0x212440c87970f6a 0x138c3f3813f10a6 0x267c41c80e709ca) (w 0x217413d87fd0102 0x11242b141e180de 0xa1c4f1828d0dd3 0x212440c87970b6a)) (q (w 0x19402f827b0ffa 0x225444348918fce 0x20ac227876d0fce 0x214c0f08891112b) (w 0x9ec3fe899f00be 0x1d2c27284e310ba 0x20e4073808109ce 0x1ba44f141e180de)))))) (q (q (q (q (q (w 0x212440c87970b5a 0x113c2b146e98fce 0x1e5c14c86e91056 0x22463f388491032) (w 0xa1c14686e91129 0x78444887b50b5e 0x138c27384e50e96 0x17c429883901ce)) (q (w 0x1ff4040899f00ca 0x39e037885d04f6 0x1bc07386430dc1 0x53c37640e78102) (w 0x20407385331b9a 0x1bc07389b100de 0x39e0c5876c8103 0x9ec03787fd0102))) (q (q (w 0xe942418caa80df 0x69c09a408188ea 0x14ce0348b0e83c3 0x2772040c0811715) (w 0x2ca453846438296 0x1bb60718cb28dd3 0x65e0cc81970dd5 0x1ed63b38ac70eb9)) (q (w 0x34a448c18b17f5 0x1fca069c51f029e 0xd2a3b1c7630316 0x16c451a48959482) (w 0x45c191499f83fa 0x1b6c23a899c93ff 0x2c5b84a358016 0x2e5c2ee83209473)))) (q (q (q (w 0x21d62f988748643 0x23965f288e50025 0x318a520c0fb02e9 0xe342554a4b85c6) (w 0xf841e34a718722 0x1eae73c87aa94f7 0x2a761ce838d1131 0x277c5bf81b9172d)) (q (w 0xa642df4aaf877e 0x2c3e28e879c95e3 0x164246ec59f11b9 0x213a58ac41f0852) (w 0x15e258bc7cb09f6 0x1ec2594c1b30392 0x2cb41bb47b1962e 0x25fe11e897e9673))) (q (q (w 0x2dc64218813075d 0xe4c1c88019170d 0x303e30187c89713 0x12c24adc95b0f71) (w 0x1cda620c0350062 0x1f643eb87e113ae 0x1d7c70c875c9887 0x289645d8a2498fb)) (q (w 0x208a649c603192d 0x20c2655c82b0c02 0x119c5124cb38c02 0x33fe3048c96999f) (w 0x1fba687c18b0fed 0x22ec2854d158316 0x345668a875e8a17 0x1d5a687cd0f0ecd))))) (q (q (q (q (w 0x5ee39c871702f6 0x1fba690c1830e15 0x22ec2844b95972a 0x303e60788589a4f) (w 0x307269bc8bb04f6 0x149c6514d518316 0x35863048d4a9947 0x1d9a5ffc8bb17fd)) (q (w 0xb8c0da47998f32 0x18243e04d738132 0x2a8e4958aa29afb 0x18043fa4ccf999e) (w 0x34e46074d8d8ffa 0x31f26ccc8f31b2f 0xa6c4bc4da3944a 0x67c5ff87009b4b))) (q (q (w 0x1f226d8c37d02f2 0x30726dbc84d0c12 0x28943ae4dcf830a 0x213c30487ca9bdb) (w 0x381630486f49be7 0x3482703cdcf0e3d 0x1804427417d82fa 0x1fb450b871c9a43)) (q (w 0x3826471864c942f 0x382e6e58b611069 0x384638e88850eb9 0x386640e844f1069) (w 0x1da2708c8bb1c21 0x14245b08729030a 0x35f44184e2b9176 0xd8c300874a9afb)))) (q (q (q (w 0xd0471649219242 0x2072722c8bb1c67 0x34e44794ded9bda 0x1a16342884c9c8f) (w 0x572426c3bd1161 0x35ea725c9050326 0x304c2844d7b9176 0x2be438e4e4d9176)) (q (w 0x321c593815c95f3 0x393e60e8c86964f 0x190a5cacb951c99 0x26fc471871d0226) (w 0x1cf43ae83630c9a 0x22ec48a87ed1056 0x26fe45d8e348c87 0x22ec4df811313b9))) (q (q (w 0x350c1a0891b164e 0x246c32189151c8a 0x2072321c51f0682 0x147c32189dd97ba) (w 0x37c2f2464389c2 0x39562568e51970e 0x1a1272bc9151c65 0x368a730cb5f1a72)) (q (w 0x37b26d1c3411236 0x28943cc4ded89c2 0x2a8c2338ded1176 0x13c427783411236) (w 0x3984655479989c2 0x24542708e450f32 0x345460e46438c86 0x190c3ccc81d106a))))))) (q (q (q (q (q (q (w 0x370439c464389c2 0x35a431e47398fee 0x326c66e83250bb2 0x251c0898d2503f2) (w 0x22ec72b4aa38086 0x349c5518e369bdb 0x395e2708cab11c6 0x14a449584a30aa9)) (q (w 0x38d2294c64f0a4e 0x13846798d971546 0x24ae45d89151cae 0x3982679cd2110b9) (w 0x13846f68e571256 0x3372495c643122a 0x30c15682b106ca 0x2e1c55d8073012a))) (q (q (w 0x119c257810d0222 0xd041dd8aa31b46 0x134021851f02f2 0x34865ea89151406) (w 0x365e078810d0269 0x119c6cb8ced170d 0x13469086e51b46 0x13843b18a031526)) (q (w 0x2f540bc89150682 0x33b6321892b0a3e 0x3632690caa31b31 0x280c6908b5f0316) (w 0x138449587a919da 0x190e27087990c86 0x24543ccc8bb1115 0x18dc667823a9257)))) (q (q (q (w 0x2afc28b84291552 0x18dc52f4ccf89c2 0x24861a0892099db 0x145c2148aa909e5) (w 0xe8c5404d21957e 0x27746a18cec9503 0x34845408a1b08ce 0x2772676c64309c2)) (q (w 0x1da2667c4e1199e 0x27726ccc75d089e 0x368e48a84e10f32 0x298215dc2bb1095) (w 0xaec549806f022e 0x33b46678da3116e 0x212e45d89150c86 0x38343008c1d109d))) (q (q (w 0x34846d18cab14c3 0x18dc5124ccf89c2 0xbfc09c8e34944b 0x86c1f784a50f22) (w 0x2ae444089cb0bc2 0x145c1dd85a50c72 0xebc48a84e1157e 0x13c43278ca309de)) (q (w 0x22ec321884b199e 0x24ac5308e56999f 0x333c425891509c2 0x2aea425c4e113ba) (w 0x179c31e492b812a 0x170c2cd83710c32 0x1da46cc85611452 0x1ea40c5876d16be))))) (q (q (q (q (w 0x3634326437194ce 0xdc44eec8bb0c6e 0x190c4258a31122a 0xf21b8c84b1a2a) (w 0x355c1de809903ba 0x143c12081b50a76 0x298602680a90b2a 0x2a8c31c8c910589)) (q (w 0x1022551cabf0a2e 0x166c1468a61127e 0x36642b08a290b86 0x62c3b68b5f0ed2) (w 0x365c5518a6713ba 0x34545018043009a 0x13c42778ca3075e 0x24543d48bd50a3e))) (q (q (w 0x212c0bc83710c9e 0x1e621b8c3410c86 0x23d41b846439be6 0x20e46e58d3e86e3) (w 0x391c471484b9176 0x212c7228d37127f 0x9ec27083411236 0x27761b889331176)) (q (w 0x209a530c22d1389 0x3822551c82b0ca6 0x38043af4c919176 0x9ea651c73f106a) (w 0xdc5c84ccf9266 0x145c1dd8ab90962 0x24cc3cc4ced8b56 0x113c515875e9b47)))) (q (q (q (w 0x368c40e873f106a 0x13846908933116e 0x24d2515c8bb13ba 0x74e0ec81d30a5a) (w 0x222e45b89331115 0x274c38f49359176 0x207441a875f1b9e 0x74c1d78ced126a)) (q (w 0x138451584f109de 0x333c1b889dd18ca 0x23ca49ac8bb06e2 0x303c0ae88e31b82) (w 0x246c4258e4513bb 0x222a425c9330682 0x222e45d884b1a42 0x13844458ca31039))) (q (q (w 0x5e46af8e389117 0x22ec4998e351457 0x22ec4998e329947 0x333c49f8c0e999f) (w 0x24fc705881c927f 0x24fe1a084e11236 0x333e4e984e11945 0x357e1bd8b1b1ba1)) (q (w 0x2afc28b8639058a 0xd046678da3116e 0x37464e98ca29b47 0x1d7c6e880431c0d) (w 0x24fc6d1881d106a 0x24d41b884e11116 0x37467178e34927f 0x251c6928b73063d)))))) (q (q (q (q (q (w 0x13846e889478226 0xeb645d8933075a 0xeb45b9c97304a9 0x24fc45d893306da) (w 0xdc4667893506e2 0x24fc1b8836d16e6 0xdc645d89351266 0xeb628b8cc51935)) (q (w 0x32ac6d88bff1cd5 0x28ac67b83ad0c9a 0x18dc49989d309c2 0xdc21d6cb731176) (w 0x2f243f6437191ea 0x24fe28f8508926b 0x28ae3f68c4d0e39 0x2dce4108c97107d))) (q (q (w 0x2e5641788831729 0x1fe45e4c1930e8d 0x22ec284893516c2 0x22b645687f8926b) (w 0x245425a84e1127d 0x32aa49fc8bb06e2 0x1fb2626ccf3145a 0x21064208b6115f2)) (q (w 0x12d45b985091106 0x28b46434af99176 0x285a516c8bb11c6 0x398250bc8bb122a) (w 0x2d042844b73923a 0x331645d891509c2 0x1fe41fc8bdf0df5 0x2dcc12a8cc50fee)))) (q (q (q (w 0xfac1ef8a2d142e 0x122425a84e109a2 0x14221efc8bb122a 0x2be41ef88830ec6) (w 0x24541b884b509c2 0x22ec31b893f09e2 0x12d4420850887bf 0x210a420c8bb122a)) (q (w 0x2104441882116c2 0x134462c8c4c9043 0x245424484b509c2 0x2afc15d48419176) (w 0x208442088830a56 0xdc4270863707be 0x13c45ca893f09e2 0xdc42708915127e))) (q (q (w 0x1cf45b087468577 0x14246a187b502fe 0x9ec4ee88bb0c6e 0x212a1efc8bb1266) (w 0xeac1ef8043128e 0x138454084f309a2 0xaec1b88489096a 0x18dc516864c87bf)) (q (w 0x9523dac8bb1266 0x1ed413d89731946 0x13c447788831266 0xdc425a84e107be) (w 0xf7e45d82bb06da 0x22ec499827b15e5 0x10c4a3888a8f6b 0x13cc26883ab0f6a))))) (q (q (q (q (w 0xdc42448d211502 0xeae1ef86370576 0x9ec45b8e2b1c21 0x368a3dac8bb1266) (w 0x220c62c87b5075a 0x13c40e989331526 0x138431b83df0756 0xaec1b68371096a)) (q (w 0x5fc3af41d39176 0x195425a84e10a12 0xdc40e9873f1072 0x2f5c72642bb9176) (w 0x220c38f88390caa 0x20bc27082bb09e2 0x2eaa0e9c1d306e2 0x74c2f682bb8912))) (q (q (w 0x23bc54943ab86e2 0x74c26383ab075b 0x2b1c40741d386e2 0x17b4523864f0b22) (w 0x177c3ad814b0c72 0xe3c40288011712 0xe741c8838d0742 0x13841a081d30726)) (q (w 0x1c340c6872e83a7 0xc7a0bdc17b02fa 0x1d0413a417d8936 0x370c4d2418d8f96) (w 0xeae71b8a2a86e3 0x27aa1efc8bb18a9 0x7ec5a845099176 0x7f408b89aa8e83)))) (q (q (q (w 0x1940a681b48f6b 0x1d52410c8a715fa 0x352a420c7d10316 0x22ec26c484b916e) (w 0x222e0a681b889b3 0x215249fcbd3190d 0x7bc6ee49eb889e 0x7ec2ae4a178b66)) (q (w 0xd52515c5b3078a 0xdc4460814d036a 0x16cc62d4a2d9b86 0x15362a68650948f) (w 0x27aa445c14f1115 0x22ec21c843707f2 0x222e445835693d7 0x4a55fc5db0c49))) (q (q (w 0x302c2854af3913e 0x1f446a8875495f3 0x2d463f187d709c2 0x2fca5b9c23d0369) (w 0x107c4804b95851a 0xcbc4d44bd78852 0x12142448a1a9353 0x90c73389b8989b)) (q (w 0x123c6b14c558b2a 0x7943e54c5b890a 0x354c2cb4ca3909e 0x333e1208e66998b) (w 0x1f7a6a9cdc10ea9 0x1f5a67fc7e119fe 0x180c7164d539aa6 0x74c3f386550f6e))))))))) (q (q (q (q (q (q (q (q (w 0x373c38a4da39176 0x1f646a987e09b63 0x33fa6a9c1d30e6e 0x13c45498acb0f5e) (w 0x17b43f186591aa6 0x1f5c3ec87dd1b46 0x2d423d7c1d30f6e 0x5fc3364b5183a6)) (q (w 0x1f5c27087370eaa 0x3164676466d83a6 0x6741bc827299db 0x1d545ec8dcf0e2a) (w 0x1f8c67687df03ca 0x1f5c2708c6504aa 0x1f7454987af0f6e 0x22ec5a8866d03a6))) (q (q (w 0x1ebe0c48bfe86f3 0x10c6d84bff8caa 0x1f8c5ff86f719ee 0x2d4433683790eaa) (w 0x74c3eb84e10fce 0x19b656588f486f3 0x113c32c85ed143d 0x1f5c1bc88bb0fc6)) (q (w 0x325c3fb437983a6 0x22ec69f4a1f8fde 0x354e71b8a5c99ff 0x77a6d1cc6f1181) (w 0x21520efc8bb1c1e 0x24542708c97183a 0x325c0c987449b63 0x19320c9c9151b62)))) (q (q (q (w 0x113c678464d9b9a 0x13840c9873f106a 0x245450f88bb122a 0x64c7258e4e8327) (w 0x1e520c9c4e103be 0x325c3e447959176 0x2ac464c8826943f 0xbc620842a99e3)) (q (w 0x186a017c4b1078e 0xbc25a89350e9e 0x2c5c18a80ff01a2 0xa3427a8293051e) (w 0x213c19781e512c6 0x245445b84e110ba 0x2a040e984e1183a 0x9546788dc919e2))) (q (q (w 0x13846268c6509e6 0x22ec54081931a42 0x362c11f8958805f 0x2f5c27988750586) (w 0x1efc3ae8d530086 0x2074415873d1562 0x2e541bb40d18c9e 0x2aca3a7c23f065e)) (q (w 0x21743b68959889e 0x193c3a788390e96 0x1da443b8a5c8e9f 0x10c60e88350e8e) (w 0x1d3e48a84e10e9e 0x1cd43e589590ea5 0xbc068874f0f82 0x147c48a819306f2))))) (q (q (q (q (w 0x1fb42708e22805f 0xbe017851f01a3 0x30740c9cc891069 0x77c70686030e9f) (w 0x1f3a4b1c91509c2 0x9544b187bf165e 0x28b24b1c8bb182a 0x33c41d587a5109a)) (q (w 0x24542708e348757 0xbbc0c947a59176 0x213451682550c9a 0x13c427083ab0f4a) (w 0xde44778a93122a 0x22ec4b188b7005e 0x1f0450f87be8327 0x24544b188b70326))) (q (q (w 0xd6c1618b168327 0x213436f8243029e 0x414681872908e6 0x1da40f2831501fe) (w 0x22dc19782ef109e 0x33b46788e0d1b92 0x13840c98c6504aa 0xde44778a9309e2)) (q (w 0x31f20c9c8bb005e 0x1d4a1adc6030316 0x24541ad43ab8316 0xd6e0c983ab01ce) (w 0x299c6cc896d0ed1 0x319412a8ced0316 0x2a4c0c980e706b6 0x22ec017891511de)))) (q (q (q (w 0x1fda068c0d10327 0x365c3bc8c9715ae 0x280c264884d009a 0x2a4c068817917aa) (w 0x1fcc3f787ed120a 0x24541bc84f10326 0x30fc32e40d1805e 0x15c41b2800d0462)) (q (w 0x28b40fd8a2b1a0e 0x10c4df419391de 0x20aa1adc9150326 0x193645d8e0f1a7e) (w 0x22dc32689150e9d 0x3444778a9306b6 0xd6e2708379005e 0x378c5648d6f0019))) (q (q (w 0x28b40c980990dca 0x2d020c9c8ef0c9e 0xd6c5ea81930086 0xde406888ef1526) (w 0x132459c435b805e 0x8742308bd507e2 0xb6c3c882b1043e 0x2fcc1aa83bd051a)) (q (w 0x193648a823f145a 0x22045648571049d 0x26fa2b8c3bb0a2e 0xd2432680431682) (w 0x193c48a84e106b6 0xde406888ef1526 0x280c71a435b805e 0x142437c81930086)))))) (q (q (q (q (q (w 0x1fb448a87f707f2 0x1be20c9c8bb0eae 0xb6c3c882b117fe 0x142611f8bf306aa) (w 0x7944ad894b0e2d 0x1fd428482550086 0x64c56b83490ae2 0x1ff43dc89050eae)) (q (w 0x2a4c1ad87ef0fda 0x1384068864f11de 0xbe45d8379005e 0x34639386330e3d) (w 0x64e45d89331c69 0x1d143b3895910a9 0x77c5ee89dd0f2a 0xbc270879b1266))) (q (q (w 0x163c2c3865c83bf 0xa3415b8c5286b7 0x89411c8d2b06f6 0x13cc214841f0b2e) (w 0x9541ad8ac91552 0x194447781df18ca 0xd6e45d802f06f2 0xdf40bc819f1c7d)) (q (w 0xd6c4e985099266 0xd6e45d802f09c2 0x15c615582af0e61 0xbc0ef84e10a11) (w 0xbc0ef89d31176 0x2fcc16d857083bf 0x193c477823f06aa 0x11cc5008e268a13)))) (q (q (q (w 0xd5c33584d10ce6 0xad4398457190ea 0x162c31e458f856e 0x2c5427945978bb2) (w 0x163c1bd464d9552 0x15c416d837d0346 0x14240218a8111de 0xd6c1bc802f1a42)) (q (w 0xabc3c8450983be 0xd545f982db0ae3 0xdf22c7c8ef047e 0x86c01e465d9bc2) (w 0x177c24b84a507e2 0x29c2cb80a90c72 0x5840cf835908c2 0x1e441be83bd0092))) (q (q (w 0x13c432e82db1182 0x163c56b88ef1526 0x193c0ef85090692 0xbe1bc802f06b6) (w 0x19b2024ccdd1c81 0x17b431e88ef0852 0x398c601402f805e 0x2bf444988a683bf)) (q (w 0x19445343499496 0x4540a8435b95fa 0x1ed41ad89a51372 0xde4372834886f3) (w 0x20821a4c02f16a2 0x2d441a4837999f2 0x45c0374349805e 0x348445d89151372))))) (q (q (q (q (w 0xde40178b510692 0x3152284c02f16a2 0x19342798429083e 0xde4327802f18b6) (w 0xbc1a48b510a12 0x1c545d488848693 0x19544b98255128e 0x9ec32987e286f3)) (q (w 0x1f9a284c8bb0fce 0x1d543ee836d06f2 0x74c01783490a12 0x12ba1bcc8bb09c2) (w 0x23f4335450989a2 0xb841a4865d05c2 0x23d21a4c02f06f2 0x17b41708d6302fa))) (q (q (w 0xde62148c2882fb 0x5f43ee86251596 0x74c01783490bda 0x29a427d87a2805f) (w 0x324c4078aa71202 0x1dcc1c787eb0cae 0x3c00a80191386 0xe4c1c885e50586)) (q (w 0x274c268417d9036 0xe841ce8a7109e6 0x19546494349873e 0x13ec2c8880e89f7) (w 0x206c0be83490c9e 0x177c3b986390bda 0x201440087d51386 0xe4400a8019071e)))) (q (q (q (w 0x74c0178393001e 0x286c6268c56805f 0x181c42f417d805e 0x17fc3e741d38c06) (w 0x6d21a4c1d30f9a 0x163e1928b9d022a 0x22ba286c8bb0a19 0x22ec26e45979176)) (q (w 0x137e45d84de89bb 0x10d2326c8bb117d 0x22ec21b44359176 0x10e645d8438886f) (w 0x26d232ec8bb14ad 0x22ec012466d9176 0x10ce45d8432804b 0x321212ac8bb04a9))) (q (q (w 0x22ec6a247319176 0x1e5645d8d668e9f 0x25ca3d1c8bb16c5 0x22ec4e747a59176) (w 0x2e645d80b89043 0x27a2442c8bb13ed 0x22ec13d48939176 0x22be45d8a9484f7)) (q (w 0x259a037c8bb00dd 0x22ec59848bf9176 0x22ee45d8b4a9203 0xc640db80310515) (w 0x4fc26f491585be 0x252e3278bf2928f 0x256641b8dc11051 0x30e24b1c65910b5))))))) (q (q (q (q (q (q (w 0xcc10149678726 0x25b660a85768407 0x464344844911b1 0x188432489df0962) (w 0xc1c53583bf0a06 0x12d452e88368d13 0xc1c31086490d12 0x1a2426788288d13)) (q (w 0x67c0d086210e92 0x133e0bc83070c92 0x29aa344c0311471 0x2aba4b9c30713e2) (w 0x1fea4d2c5031882 0x26d614682990702 0x1924310818b1bed 0x1ecc4da89731052))) (q (q (w 0xc1c535885b0b66 0x10da4dac37d0ff6 0x235c0e949bf8762 0xa646f38c98939f) (w 0x684689870693bb 0x273c2af89dd0ff6 0x1ecc4da81790c42 0x29ac32485b310b6)) (q (w 0x26d64b98829060e 0x18843a48ab3106d 0xdf40d0819d19ca 0x25cc183864910b6) (w 0x192c3248d86939f 0x1f943a489230282 0x277e4ee885a8283 0x29aa4f4c7b30c42)))) (q (q (q (w 0x74c265830715b6 0x287e1188aea93ef 0x29bc310841b0282 0x273c3fd88470086) (w 0x132c1838a6b1466 0x3054535414183a6 0x27dc5498141060e 0xc1c4f48817108e)) (q (w 0x273c3fd89731052 0x2a124f4c6410283 0x50440b89e90b4e 0x29ac5198a6f0836) (w 0x211c0e984cb060e 0x2a7c56e851c93d3 0x106c0a089b513d2 0xc1c5358a3314de))) (q (q (w 0x50642381d30996 0x1fec0a0818b0c41 0x20a20a0c307139e 0x1cac0c1897313be) (w 0x12f435549b58282 0x192444349cf8972 0x29cc519841a93bf 0x2c4c17683670e92)) (q (w 0x35544ef84b5139e 0x1e4c40a8845108e 0x1cac0c181d30c92 0x113c1838a6b0282) (w 0xddc20789731052 0x1cac0c1832d0c92 0x19241bb49df8282 0x291c20d49e98306))))) (q (q (q (q (w 0x2bac11f82310a3a 0x2c4c176835f0fca 0x19243c989cf1aaa 0x27a44da825514d6) (w 0x504395832d108e 0x211440a830703a6 0xc1c5198a6a93ef 0x205c0e988471596)) (q (w 0x3074208802483a7 0x1f92012c44f0d66 0x74c1af841b143e 0x26d412a86491aaa) (w 0x60c0128b1305da 0x216c42389e90f26 0x20a40a0872b065a 0x2114183860912e6))) (q (q (w 0x1cac4ef84bd13ee 0x113c286885b0282 0x25cc414864910b6 0x18840a0872b0306) (w 0x2f841c04025860e 0x1fec04981d384aa 0x67c26d84ce8d67 0x133e01287fb10b6)) (q (w 0x15ac514857d10c1 0x356c13a82950522 0x1abc1da802703a6 0x1aa434186cb0da2) (w 0x143420884b9097a 0x61421b8435183a 0x2114267844f0d66 0x180c3048649102a)))) (q (q (q (w 0x50439589731052 0x188401287fb10b6 0x1c20e9c707060e 0x8405980af0542) (w 0x19d435783b50002 0x12f420886ab0d06 0x143460e81590972 0x1cac40a88450346)) (q (w 0x19241be8453015a 0x60421b84350c12 0x114c04381410e56 0x943fd885b03a6) (w 0x25cc41483070c42 0xa345028254804b 0x18920a0c3751686 0x121c23a418198ce))) (q (q (w 0xa462138afa83a7 0x157214ac4270c81 0x44c5c642a18a3a 0x136e04b8444899f) (w 0x20c049890b1051 0x188616a8d188afb 0x192405c82990ff5 0x18a2357c0250f9a)) (q (w 0x1ec0d243ef87de 0x10642e046b3818e 0xe6c20cc4550a16 0x211408d84c10d7a) (w 0x2e43fd818b102a 0x1dac01287cd0c92 0x45c59144c18c1a 0x291431446bd8a06)))))) (q (q (q (q (q (w 0x2eba430c3230da3 0xcd419c81c704b2 0x106464c8b430d52 0x1fec3c98815108a) (w 0x943e686490172 0x62c25a84c10e56 0x1f3432480b90ff6 0x3a1a260c76b004a)) (q (w 0x1cac41481130086 0x217c48084bf089e 0x9a425a84c11cda 0x192405c87fb0316) (w 0x13063b580250f9a 0x142a485c093086d 0x216a4b9c44b09ca 0x28640d144c18982))) (q (q (w 0x12fc307872a936b 0x1f34736885f03f2 0x32742e0460f804a 0xdd419a83390832) (w 0x20a24efc18b06ee 0x9542e1844f1976 0x18a42af86490172 0x27a601287cd0ff6)) (q (w 0x9541bd859717c1 0x1f3432487fb0172 0x12d4265872b004a 0xdec14689e893ef) (w 0x1df24f4c9f70ff6 0x39b45028be10c1e 0x20a440b80b904aa 0x1fec13d876b0a06)))) (q (q (q (w 0x27a401287cd0c92 0x205c4a5460f90b6 0x27a608a86d69297 0x21f4059811f0a19) (w 0x27c3838e71054a 0x183c3248083012a 0x10cc29b8a90823f 0x2c4c2b144338c96)) (q (w 0x19242858433139e 0x18a2219c44f0972 0x10cc4148503087a 0x1e4c40a8845096a) (w 0x1a442d88510c1e 0x1c4429942ed85da 0x2f8c17686490a06 0x1f9412088570466))) (q (q (w 0x31bc0f58287047a 0x45436b885b023e 0x183c1b68a03022e 0x28143b581130e56) (w 0x10ce40b80250f9a 0x20a4299c44f1479 0x215c5f182ed0866 0x8f412082330fca)) (q (w 0x47c63781eb050e 0x280c08b81150dae 0x44c395860f06da 0x943e68a050ed6) (w 0x216a08fc85b102e 0x47c2da88290a66 0x3a12119c60f0ed6 0x18a43128c69094e))))) (q (q (q (q (w 0x193c2da8233096a 0x943e68a05023e 0xc0461d411f902e 0xc8c176c2eb0467) (w 0x205c502811f063e 0x10ce00880250f9a 0x8f4143864f0101 0x205c5028433125a)) (q (w 0x1f3408f832303ee 0x202219c011004a 0x27c17680111296 0xc7c008843300c2) (w 0xc8c0fb8817140a 0xbb601287cd023e 0x6cc5178c1b146d 0xc8c40b81f705da))) (q (q (w 0x10ce01287cd023e 0x1e3441b8bef10ad 0x9fc2198829174e 0xb5442d851b0106) (w 0xbb40d988fd063e 0x281408f832303ee 0x9fe40b80250f9a 0x190441b84e11a71)) (q (w 0x1c1a219c7e51052 0x1434336844919a2 0x12d426583e30c92 0x10cc28184ad0966) (w 0x2ee411a825d10ae 0x306c5f1827f050e 0x6cc47e8a2f05aa 0x183c423818b05da)))) (q (q (q (w 0xc8c0fb81eb10b6 0x1f3440b811f063e 0x301208fc76b004a 0x8f412082eb0602) (w 0x7e448f831d04b6 0x4408f80250f9a 0x1284312427f813e 0x1a417589fb0602)) (q (w 0x16d418e828b047a 0xbb6281809f0022 0x110c13080bd0581 0x2b2c36843e380d6) (w 0x211c1f18403192a 0x16d4307836d102e 0x1f340f58503013e 0xf8e08f8277004a))) (q (q (w 0x27ec21e84a10c51 0xbb40f583e300ce 0x1f3404f827f0a06 0x27a213fc5b5004a) (w 0x1f3413f82ed822e 0x113c444427f804a 0x12e425e89de87c7 0x2054422844f07c6)) (q (w 0x47c14686490f26 0x1cac414860f0ed6 0x943e6827f0226 0x8cc191427f90b6) (w 0x1f3413f831f171a 0x140c4ac4233804a 0x53c32888570e92 0x4417586c312be)))))))) (q (q (q (q (q (q (w 0x146c13e831f108e 0x2e3419181eb0466 0x47c01287cd04fe 0xfbc54942eb8ed6) (w 0x5d40d484cb0272 0x38c06d892302da 0xdd417581b311fa 0x8cc5f182ad04c2)) (q (w 0xc8c18f81eb03ee 0xa343b5818b04fe 0x192440b8847023e 0x943e6860f06da) (w 0x8ce0808006823f 0x19240898a0306ed 0x183c1b680250f9a 0x47c5c68e6c84ff))) (q (q (w 0x1daa175c0250f9a 0xa345a643e38316 0x44c637872b1406 0x16cc0fc82eb05da) (w 0x192408f8e6d10be 0x183c1b680250f9a 0xbae357885a823f 0x11dc28684bd0981)) (q (w 0x116c42d83af0d5e 0x10ce1f1860e87df 0xfba137c20904dd 0x205c423844908ba) (w 0x44c39584330c92 0x24c41480250f9a 0xfbe3b5811f0f66 0x1ecc25e84b90981)))) (q (q (q (w 0x1924286443d823e 0x167c298858088ef 0x8a632586490452 0x10602080ed0245) (w 0x71c33781e30d52 0x8a41bb83350672 0x10f423b845708aa 0x1e4c40a88450d5e)) (q (w 0x10cc07f860f0c92 0x23c089872b015a 0x140c1f7898510ae 0x20a401287cd05da) (w 0x1dac08f87b30126 0x15f2076c85110b6 0x140c1f780ed0b62 0x47c3d980931052))) (q (q (w 0xbec5a340ed8ed6 0x138c41b4123824a 0x8a621986491a4e 0x2d1c0e38dfb06e9) (w 0xdca176c3350672 0x2114176827f0246 0x1ecc30786490f26 0x1f34089872b023e)) (q (w 0x10cc07f80ed004a 0x1aa422b885a81db 0x349c209822901da 0x192440a88450a1a) (w 0xbac21e40ed8866 0x1f34089872b01da 0x3b608f87b3004a 0x19b422c843d1579))))) (q (q (q (q (w 0x29b417b886d108a 0x29fc14b82730412 0x1c1c04286490c1e 0x10cc08f87b301da) (w 0x39a2076c85b0ed6 0x1a64080833f113a 0x211c333867d0cbe 0x943c98815108a)) (q (w 0x9345cd412381da 0x47c3d980250f9a 0x1acc065422981da 0x12c41d8890a84ff) (w 0x3b421e872b0086 0x1dac08f87b3096a 0xbb62818e8685d7 0x19a435584e31a4d))) (q (q (w 0x10c4f186c2867f 0x211c19f83390e56 0x19243c98815108a 0x943e6811f0c1e) (w 0xfbe10a86cc867f 0xb7c36b833f106d 0xc8c18f81cf03fa 0x211c17b82291a3a)) (q (w 0x47c3d986af01da 0x16c422a84570892 0x216c23b844f1052 0x260219fc0250f9a) (w 0xcfc64c441389c2 0x216c08f87b30c1e 0xc7c4be8be2867f 0x3b401287cd1bde)))) (q (q (q (w 0x215c1168b9a8867 0x943e6843315ba 0x47c3d986af01da 0x138419f885b0fca) (w 0x8e1378022867f 0x2d0c324833f1a4d 0x1ecc42d860f0c92 0x113c175426f823e)) (q (w 0x47c3d9885b0d5e 0xbb441442eb84de 0x3b413784b505d6 0x12c41db886084df) (w 0x943e684b505d7 0x9bc2818e6d01da 0x9417587cc867f 0x9bc2818e6d01da))) (q (q (w 0x115c02086aa8867 0x71c091866f08ee 0x77411489490cd2 0xdd419a83390646) (w 0x1e4c40a884506ee 0x183c01287cd0c92 0x22c047840f01da 0x1abc19f872b0b2e)) (q (w 0x2b2c08f87b310b6 0x39b440b88470866 0x1063b5826f0106 0x9cc20985350b7d) (w 0x1ecc42d86af0c92 0x349c1378851023e 0x1060208649067e 0x140c02084cb05d5)))))) (q (q (q (q (q (w 0x39b407680250f9a 0x2914191404184de 0x132c258862907c2 0x10f428641238086) (w 0x113c3d986af0c92 0x1cac42d80411052 0x3b41378e6d0246 0xf8c01287cd023e)) (q (w 0x1066a580258c1e 0x1d22076c8690279 0x3b40b7411f9636 0x5fc08f870681db) (w 0xf8c3fd876b0312 0x4d443480cc823f 0x59e0b380c4827b 0xc2205ec0bd02ed))) (q (q (w 0x4465c4229812e 0xbae323896884df 0x9cc1bb8e2906e9 0x191c14c809304e2) (w 0xcfe63282548613 0x26ba1f1c5a315dd 0x3ea207c4e915ae 0x5cc24682ff025e)) (q (w 0xd641ab805b02ea 0x353a219c14f0022 0x10041f1443d8126 0xc7448a832287c7) (w 0x11de2d7823f03d6 0x13064238cdf06a9 0x10e2298cce915dd 0x21c3ab45338106)))) (q (q (q (w 0x158e04a8de28a6f 0x15f64b2809f036d 0x10da2c0cb5d13f5 0x2ff421a459f88a6) (w 0xa146dd828a8c1f 0x16bc11e831919be 0x19be08b87788ccf 0x137a34cc5b30ab9)) (q (w 0x16b439946af87e6 0x137a359c445087e 0x107c20446cd87f2 0x1b4613982548813) (w 0x1c22242c4850c7d 0x2cb44ad4711966e 0x1cce2a086e48e57 0x10d23c9c27104a9))) (q (q (w 0x52c26f47b3810e 0x205669e8d4a8fcb 0x352a414c62d1a95 0x60c4f648459bea) (w 0x215e0f58a5090a3 0xa2230ac61506ed 0x1902430c64f17ca 0x27541bd487d9cb2)) (q (w 0x7660ec8c6d19ce 0x222604c80450195 0x32c0b180310269 0x1432065c045019a) (w 0x4d630e83770b76 0xae20b1cdb51885 0x142a2ddc1d103aa 0xaac5f9492388b2))))) (q (q (q (q (w 0x26fc2ad492d8462 0x2db4145821f0106 0xa124a4c1ef0b66 0x2142101c2870406) (w 0x84c2b4494b8532 0x18ae56c862a8ad3 0x33222fdc5fb0c79 0x30f45d649598c66)) (q (w 0x1fea4adc27304ea 0x37d4286476f8ede 0x25963188d4a8ff7 0x1eca4b4c5170f19) (w 0x21544138c0b07f2 0x306c5f949818e0a 0x17542f3846713de 0x343442a85110ba2))) (q (q (w 0x3a0428d80671192 0x229c36f82c310b6 0x7e44278b6f06aa 0x17460fb88130dd2) (w 0x37d467989831a95 0x9dc695837b1b52 0x210c2e8823f0462 0x174619181f903d6)) (q (w 0x247a2eacbe706f5 0xb02464c5b3177a 0x26fe637828b012a 0xc64145805f1229) (w 0xa0c5f38844922b 0xd54421881300be 0x45c36f484386b2 0x277e2e889d5822a)))) (q (q (q (w 0x8f40088e811085 0x305442d88550c5a 0x24ec4ef868718ca 0xd52421c31d05a6) (w 0x174418c89df047a 0xcbc3e845d19086 0xddc3ab48438fce 0x52c3f1493b9bea)) (q (w 0x24cc6a549df906a 0x25e6041897893c7 0x11924f4c6071a95 0x15fc406446587ca) (w 0x924fbc3870716 0xd7c5894a058c0a 0x28e60428da4943f 0x291e20382411a19))) (w 0x24c138834306e9 0x3438c8e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,16949685328359529442341665865445228578),(18,16241320050),(23,16309264590),(32,133049497895026),(33,14966702233),(36,9187573048773214306472),(42,90068884532268669761585190),(55,9150621010532305518720),(64,73148498588871348504903814),(68,113259361722383),(83,113261375783055),(84,8781713157805590560972),(92,106115154051119),(93,1058442681200550027),(94,66498631615052520713519249),(95,1053944574902657067),(101,4381515510643743258064598974210183),(104,128653062004760),(105,864793943195303969),(108,134700644655253),(115,136347495440417),(118,37887237383846363645360515631344091272),(121,64383048328715367900954771),(129,1012654900665982928595003260938),(133,105563586011200),(143,16241279009),(145,9187514477238644056214),(154,316949224417041249442931867680),(158,310374242490502703344517289643383903584392),(160,571986937804181850375137493024),(169,12483526811),(170,125903880405126),(173,113260166905886),(174,1116992773615968284),(177,8634004070284359319583),(178,121508115734677),(179,547232367410423296172934414472),(189,105563586494497),(190,69521425977624183317266626),(192,1121515066753458342),(198,5050770654682537489074651494957070),(199,85772108431393),(200,10470162465),(201,1117005967486844960),(202,75264192429558412059443353),(203,83572547919905),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(233,134706416476306),(236,869297544702107823),(237,1026919682631073959),(239,74961887156120822445719608),(240,534848131166699065170480726152),(241,122406174417886809864421391),(243,10847144907794660253702),(244,2312459644815663473045342135771150),(255,12953264273),(256,1035923583082487942),(257,71939572589096243238879400),(258,1035927981531652230),(261,1116994974384054330),(262,13282196230454150496295),(276,62871780292669494613074056),(279,10994736881380184383498),(281,1012654900665982928595003195398),(285,133606435250206),(290,837765199746654346),(291,1053937981860438154),(292,1053944578930204810),(295,71032620078056829302931594),(298,1425454),(310,2596450506284257890817111471898639),(311,8781523974182225010827),(316,71939498851661743459262635),(317,1117014766332076160),(319,515041091276092816812334497928),(320,9150639016132104618097),(328,1026935627764531394),(330,14765662413),(336,8929296117045101379750),(349,134155251425436),(350,105564995960976),(351,1049403591276150822),(354,9003105606937009897652),(357,36876591447815424003498039),(359,1035928531555983534),(360,11289920815357093109778),(371,837769598330101906),(372,1089971177462849682),(373,8117121401714742329400),(374,127008090218646),(375,4464621008333423632416),(377,12483256432),(380,8781690634856765464745),(382,1026919682966642856),(388,167437701898978760499243808347466338918428),(397,74961887156134016920854586),(400,73450766887724109287178390),(415,15772401710),(417,304557128347483404903075020831),(420,136355683680375),(429,133603213631627),(434,16309371061),(440,73449401720558669792493702),(444,136905506922701),(449,80273610948675),(461,14794739153262386675778),(469,100059920646177),(470,121509458231453),(474,1468229558448218118),(481,8781695141206782566535),(483,1035941177416278150),(487,15704481822),(488,8929282580404407533741),(492,136354877857882),(495,1116992771736944670),(497,1090000316333138090),(500,435805674616520401644369838214),(503,297137347494716231541116469282),(506,1026921332435419304),(510,12175328513094859710474),(511,12175328519691929477130),(516,121509860958346),(517,128656552321162),(518,128656686538890),(519,133051444191355),(521,893021),(523,1067482319538315442),(524,576522879878168608),(525,73148424621736776397291639),(529,62871706699349633019265160),(533,8154384215269987958920),(537,990911227583766667),(538,43985767317518),(539,43985767284750),(540,43435675926542),(542,355825057190502431),(543,936862535504150670),(544,127557845319710),(559,584374197137547169209099985036),(560,14027440272),(561,1103484724587069579),(562,119311039037584),(566,4827792911429812183138106617438374),(570,133055135768722),(571,71031550081333810697674890),(572,35737886392351),(578,16376307923),(581,105565599522880),(584,927821796849270862),(586,133604958249113),(608,73146911993221933660700786),(615,127005875363993),(620,549489738181656650),(621,71939277558301698171216011),(622,549489738181591066),(623,549489187821797402),(628,16242262139),(629,3947959048583220944927),(630,3431499767861029175324),(634,105562780344367),(635,70376865292379),(636,66525755678752),(637,544994384891469879),(638,2596428234849489828522301130530833),(639,414381198463688735),(640,576527830432210975),(643,1071983720074649671),(644,74961223181460147881050262),(645,70374918848544),(646,70374650413088),(649,194620672491619),(650,194621209395299),(652,68613440138143526198296711),(653,16242229475),(654,16242262243),(655,12886179873),(660,133606166798559),(664,8929287110392649433244),(665,78620383592518),(667,864734563459538959),(670,16711876713),(676,126456320450662),(678,127008828539079),(679,70729761208635094513082396),(684,1067450430144184464),(689,8781492448434943303819),(690,1089973376687399081),(691,14161502355),(692,2271889873848535090615370587144226),(693,13282196222757367775272),(696,68915892971992665942253740),(698,136355080093896),(699,128108541313192),(700,9150657044280012767398),(702,512565815771121345115649622159),(704,589330189051575189372006416522),(705,486447588594638895),(706,100063545024542),(711,58639654561377445085495434),(715,62128312754193),(716,8117346603139205382289),(719,508950193299922958),(720,32947139713123221101887532),(724,130307833036972),(733,105565264421038),(739,1819521877275213875),(744,102816619552880),(746,68915929924028158407205010),(756,1675403390463148084),(757,1675405039931916340),(759,589328375662890811123247399054),(760,136905506881717),(765,15839436981),(766,1117027414004367540),(773,837701418608730139),(775,7084031653450363699214),(776,316949224453934733192304394272),(778,316949224232465717916732882976),(784,12282405011),(789,75264635327079107953967257),(801,8486321999414836289595),(802,9003074067446503940253),(806,4464621016580431937568),(814,50583440990240),(815,14351864145614343323654),(816,576522881958543377),(817,2312442300355490579888528234397714),(818,74055672636498179599646886),(819,4766930814040091064588401508540555),(820,15089887040847405711394),(821,102816283852946),(822,62128312811537),(823,7084373966059203543104),(824,133056611442718),(825,10470252679),(826,3350797),(829,3318037),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,1117021365884346474),(835,1004405532986228875),(836,133055806300295),(838,3186987),(839,3350827),(841,3350833),(842,3186995),(843,14315123807345938333762),(844,1040455772025512102),(845,247606446115881701997610811420),(846,3350845),(847,130307833077937),(848,1933405),(849,15053083661530871676982),(850,14647165200672710262850),(851,3187043),(852,14942313105852063088706),(853,15052993570294320398402),(854,3187015),(855,914297800673083418),(856,100617461899411),(857,67103537386355034053369998),(859,3318091),(860,1067450427056726096),(861,62871558931738411075223692),(862,118761148833927),(863,1040453573807628423),(864,80273610948638),(865,8412557571358463312011),(866,133055806841033),(870,4501487489178541875226),(871,1058448728514674830),(872,95660733153294),(873,1035908187906162790),(875,1089951383434608754),(877,117111881121927),(879,80273610948720),(880,1116972981198831736),(881,1053922586415644778),(882,15705358563),(883,70730536080009972552138919),(884,7158178974346683564166),(886,133605830647955),(888,544971292731129894),(889,1094503917571096746),(893,62127709175822),(903,684627416971264024),(904,74958713771164452752982032),(908,102816619479187),(912,105565599522849),(913,1121526064889864386),(917,1116998272919207993),(920,66526359715872),(921,131407344902371),(924,70729244699791686139117599),(925,510087820219908679208912601166),(928,8781690607368437637255),(935,70729761325719340385222670),(936,7084031659497677651982),(945,15369502753),(951,133053792870464),(953,819735405792378934),(955,837749804301860922),(956,864771402066083904),(957,8929296118144344219787),(958,576509136116899857),(960,128103306305670),(962,80273610948698),(963,1876188),(965,544997684231544857),(966,8670987650768647307402),(968,1026919683100868776),(969,95660733186062),(970,414381198463688730),(972,70376663769147),(973,1581089),(974,1117025763998843087),(977,8188248129),(978,1004403330808021039),(979,1094493470600011923),(980,113262583201825),(981,9150657044280013168838),(982,1117025764199792812),(983,576511335140155409),(984,69519950026376870955065394),(985,360331405865246737),(986,1094501715594895495),(1010,4501415426636164587551),(1021,105559022501920),(1027,1053945129088696492),(1034,1089999765167407222),(1040,67078129066049),(1044,70376663965803),(1056,105565598990369),(1057,9150449853946866901047),(1058,12885901430),(1061,1117019163639939194),(1062,8412715208892507955335),(1064,4722659247085215539225),(1067,8228121655819296432297),(1072,68916999835184433292689550),(1073,43985767317574),(1074,62127709175878),(1075,8523422702080093708430),(1076,1026942225639678146),(1077,127008090243279),(1078,216198623455862801),(1079,4722659247634904252433),(1080,4353895526037841174575),(1081,1117019161626460249),(1082,16309199026),(1083,136349643309145),(1084,783720353071489158),(1085,8670969627573977489550),(1086,14765531309),(1087,1117012018828288152),(1088,1094503917638443206),(1089,1026940025743884441),(1090,481935193277063182),(1091,576509136184016927),(1092,62870636662092568835793031),(1093,1022419931696963718),(1094,126453501706321),(1095,9664339998),(1096,7084360466806669058079),(1097,43435675492366),(1098,6752183937996037775386),(1099,130857723322563),(1100,74962182506742967994745030),(1101,1071975472530317447),(1102,1040456872140914830),(1103,102815948316811),(1104,8412670175645416308881),(1105,269902968788123804504984715298),(1106,100617059246215),(1107,133603213631658),(1108,105561371533376),(1109,10469900381),(1110,864776897878794299),(1111,648580474654162974),(1112,8412715208892306628743),(1113,12483256427),(1114,126456051998839),(1115,136354878374007),(1116,761200153763561526),(1117,62128312803345),(1118,481917598943272974),(1119,927843786410606670),(1120,8965991420966902775942),(1121,1058470715122966618),(1122,508942495175229478),(1123,109962371203209),(1124,8523413676186657964167),(1125,12483518599),(1126,4464643552723060965414),(1127,38690090871220856651710520),(1128,1062978716488294539),(1129,8523395679930627276950),(1130,16376479915),(1131,16712007833),(1132,576511335207272479),(1133,707150362641645626),(1134,153825742750172195953045889649568328777762),(1135,127007553347786),(1136,14899863727),(1137,1117005969500332110),(1138,589328374592813001318297878667),(1139,106114617548960),(1140,1040432131183337622),(1141,16712106137),(1142,6863008500583537827867),(1143,229),(1144,136347428249630),(1145,136351656632350),(1146,16712098008),(1147,106115422896301),(1148,16309330098),(1149,12550815883),(1150,12550856851),(1151,14899765398),(1152,4464621016580431929376),(1153,1117025761380720704),(1154,1116998272918937664),(1155,136905506963634),(1156,1094504467595583658),(1157,360331405596942367),(1158,8781650092566125289614),(1159,136905507012824),(1160,1056798),(1161,16644055070),(1162,4827693862928374670001550256201879),(1163,2312459644815663563120083932143647),(1164,589326561757607511420547760262),(1165,15704998011),(1166,1044962120432017583),(1167,1040432130981970062),(1168,74961887021007882399752251),(1169,576522880884670481),(1170,130857387450534),(1171,783706608773414958),(1172,116560246309013),(1173,58034896359533268515733537),(1174,8781523983528879317165),(1175,122060086124691),(1176,481935193277063238),(1177,2031745),(1178,510089330380878854286637498456),(1179,2040037),(1180,126456051982451),(1181,864721918002200606),(1182,14295900304),(1183,9150404781118967111712),(1184,1035927975893524519),(1185,66528238559257),(1186,544971293066715168),(1187,698125018559299658),(1188,8523183985458433097807),(1189,38689795484593007452479513),(1190,97309933486094),(1191,54407565543407564495143048),(1192,100616455241779),(1193,71939277558301695017074823),(1194,941322698448797744),(1195,4353724365610353369110),(1196,486447589735653418),(1197,8633913975194752696334),(1198,9150639005139001606187),(1199,1071985919098314891),(1200,1071985919098216587),(1201,16241401970),(1202,70376663965755),(1203,16376553667),(1204,73450914551757489147560074),(1205,4722875446807511965743),(1206,1049460772391215272),(1207,864757652734271518),(1208,78618302996522),(1209,576510785384718368),(1210,508932599234945041),(1211,1117027414004408500),(1212,644071375254192175),(1213,4353683833214512390169),(1214,14765433011),(1215,569514986882342018429739950214),(1216,8634004047191662616607),(1217,15704481904),(1218,8670969628123867521163),(1219,66498483964537087903039633),(1220,515041091202301341315915432076),(1221,8781474434036165386382),(1222,1076474122610204806),(1223,999917878425231510),(1224,127007486197902),(1225,38690090871222506590363704),(1226,122059884912775),(1227,8412710712439907877058),(1228,1121523315976691881),(1229,122059885191318),(1230,115462613680263),(1231,1040455772629557383),(1232,544997684567400496),(1233,1058442130840731787),(1234,8523368653385798639754),(1235,71939720343210412343918790),(1236,4928942482911772913744474685235238),(1237,1094477526070509718),(1238,837749804301860987),(1239,16241868923),(1240,136351925100664),(1241,136905507045596),(1242,824256599149478032),(1243,71939277553793147855814795),(1244,133603213631638),(1245,553978492321464352),(1246,136905573867689),(1247,589317493596317651456383828107),(1248,113255871938590),(1249,1094498968359362743),(1250,481939042305957930),(1251,1035937327380496551),(1252,1071983718934585510),(1253,1099011915513651410),(1254,15503966415),(1255,15052993573043099418649),(1256,133055471313042),(1257,12953297049),(1258,100615448510576),(1259,3948017612972643049501),(1260,4501487493027436552234),(1261,134702725243050),(1262,294663884419202946561789394975),(1263,102262097829915),(1264,127007687565462),(1265,16643997814),(1266,1071985919098740941),(1267,14765629613),(1268,70376932401207),(1269,1053892345885933582),(1270,4722659247085215547417),(1271,16376479921),(1272,1892559),(1273,16712098005),(1274,544997684567400527),(1275,128651048616003),(1276,71939720181063231424790694),(1277,8191286724913870004366),(1278,1581105),(1279,12282282119),(1280,12550594707),(1281,12886147105),(1282,16241320039),(1283,75264635254961033997729862),(1284,5792971277609987088524),(1285,5903647236803349586055),(1286,12282380423),(1287,15772401871),(1288,544997684231815238),(1289,8191327261707488919698),(1290,73450914385104509913620614),(1291,1121523314097250473),(1292,12282380441),(1293,69521425955102886645530818),(1294,508966136822898735),(1295,1012669107979486760398422941730),(1296,1035928531555958952),(1297,8744815162209313816770),(1298,414381199000559647),(1299,127007485812883),(1300,62129655578703),(1301,127008761045127),(1302,8965991420966634496134),(1303,14161469587),(1304,15772475614),(1305,136904701575337),(1306,133054799724679),(1307,1949903),(1308,4169428061659701960721),(1309,4929214862968606165671941969109056),(1310,48383880863775),(1311,3948013091778883608607),(1312,544757696995541912651406917772),(1313,133602944925843),(1314,128108541313191),(1315,1058470171138973835),(1316,8634004073578532175919),(1317,133605830877331),(1318,5792966772361025167496),(1319,136355684122803),(1321,360331405596811281),(1322,16711917781),(1324,576522880616620064),(1325,128655075270710),(1326,576510785988321309),(1327,549489738181656602),(1328,3948044634570407501871),(1329,1117025760978100344),(1330,122055857741895),(1331,126456722931745),(1332,126456924520550),(1334,4722659249833927499793),(1335,16711876789),(1336,14899937475),(1337,13758734493),(1338,71938244396500788295458962),(1339,13318999627365622546498),(1340,133054732394574),(1341,1049465170840576134),(1342,73148498426729119549341864),(1343,4722659247634904244241),(1344,14832705692),(1345,16711876821),(1346,9187505490382368080066),(1347,1998941),(1348,66498742309027761852973196),(1349,122059884716167),(1350,50033685176349),(1351,614089292400864661346956189867),(1353,1026942224498704541),(1355,837755296490463263),(1356,122060286877767),(1357,1089993170111594694),(1358,9150657044280147460291),(1359,1121527164602958025),(1360,1049465722005545110),(1361,136353267327054),(1362,1076488417939357864),(1363,1094504467595583690),(1364,16309305557),(1365,999917877821104281),(1366,545000433883217976),(1367,69823657410004893865951366),(1369,576510785451450397),(1370,4722875438011351556121),(1371,1103448436743397464),(1372,1071983720075436198),(1373,864771402066083873),(1375,1121529912375271603),(1376,133606502326451),(1377,1040453574210011271),(1378,8412670172896100368519),(1379,481935743771074586),(1380,133605830910133),(1381,1121521666105114818),(1382,16309256373),(1383,1103515514603757718),(1384,119302380855327),(1385,1040453574210281607),(1386,102815746990219),(1387,129205166907531),(1388,9187505488733100589209),(1390,15772385453),(1391,8597223191922861334678),(1392,9187519002281566986393),(1393,16712007861),(1394,16711909557),(1395,14462706746241732370438),(1396,3947895998188370518033),(1397,1089973926376145066),(1398,7674638247921580048399),(1399,1090000867967975594),(1400,4722875449008145834031),(1401,8412557569709195894923),(1402,102816619602074),(1403,7969754636150751019153),(1404,927820696666210336),(1405,1062974870412394690),(1407,53199119357155448965939336),(1408,136905506996401),(1409,127558852821199),(1410,576522881690361904),(1411,589330491504476598005464105154),(1412,1121515066954801321),(1413,16376488109),(1414,133055404171465),(1415,1117025764200210639),(1416,8670987650219026014347),(1417,123616834470152191827386402),(1420,819750800968704143),(1421,12953297041),(1422,1026942225639629000),(1423,74962366992199753001402566),(1424,116009685147786),(1426,2150183023526277184971203076702218),(1427,74960116133576808027775008),(1428,614090199095229369017886130310),(1429,94011465785358),(1433,1121523313292009641),(1434,1121523315707928729),(1435,544971292731113504),(1436,74960116115567355575533600),(1437,8781677113610308010119),(1438,4722875425365692776465),(1439,355810761995796511),(1442,4722659249284574347289),(1443,122105197422654854925770786),(1444,819754099772031030),(1447,133605831155925),(1449,129205167055002),(1450,1094503917571219669),(1451,58034195414786414059061384),(1452,71939277553795349765021835),(1453,8781695141208057569449),(1455,136354877857822),(1456,67078129066063),(1458,62871485144761566481203340),(1459,990879889489027212),(1460,14765400237),(1461,7637771781922016583734),(1462,1040428282691272873),(1463,12550750355),(1464,116561924391024),(1465,7158178969948368552070),(1466,936862535503716487),(1467,1071971074416189575),(1468,91812442529806),(1469,1103514961828012178),(1470,508963937799643153),(1471,8191327255111224582282),(1472,4464643520832861364249),(1473,4464621008332886638617),(1474,873796744135131270),(1475,8966135548799832473746),(1476,133603750527158),(1477,8486502188486216564870),(1478,127005875363990),(1479,71938244391981243870298246),(1480,71939609680754869359984774),(1481,98967590600816),(1483,127008761307302),(1484,71939609680756518627426438),(1487,896281203945783334),(1488,8523422699330777702594),(1489,8523413689381267292294),(1490,599219200817055138609855979537),(1492,1116994972370542650),(1493,16376299676),(1496,1876088),(1497,11031603344631304355874),(1498,4169256924873861890073),(1499,15369625702),(1500,1067478468093370536),(1501,1071984270166843558),(1502,1071983720074961031),(1503,1040453574210429078),(1504,508942495175229454),(1505,1121529913449144499),(1506,69518621698681124309262435),(1507,4501523527323087593514),(1508,85769423691809),(1509,136905507037410),(1510,1121521666105172172),(1511,1071985919098724522),(1512,515041091275998237371667669128),(1513,62128313196576),(1514,12886081569),(1516,927843781712404495),(1517,102264782938136),(1519,927847080649941007),(1521,1089970077414260850),(1523,564559297937638673671957897362),(1524,98967590600734),(1525,98967590600794),(1526,71939498793112749145948328),(1527,508965587872505870),(1528,100061799694365),(1529,8781523980229606236330),(1530,8781523980229606236333),(1531,133055739748507),(1532,136355684122804),(1533,864790096045736000),(1534,864749957629435968),(1535,544986137748561937),(1536,8966189605742343676070),(1538,16376479916),(1539,1071985919098577069),(1540,129207784300717),(1541,13825605713),(1542,7084094716488523907097),(1543,1117021362663121002),(1544,1116978479696125980),(1545,136349643128921),(1546,15503966383),(1547,1053939631262097546),(1548,837755298839748666),(1550,62128581632032),(1551,8670987641421523443850),(1552,106114348081166),(1553,1058473471284658342),(1554,129207851794603),(1555,102264246067216),(1556,16712098028),(1557,8486321992267675230262),(1558,8781708649256550097071),(1559,8781690634856295686279),(1560,8781442908838773792903),(1561,6494042137350181625991),(1562,1071953480082710663),(1563,1004399485672153223),(1566,70729023284802011896602667),(1567,1067475718978773158),(1570,65289410570967669760229521),(1571,16241352734),(1572,35737886392352),(1573,16712040629),(1575,4908922549539825965447585699610654),(1576,292764215570333721),(1579,599232500440079157037668876488),(1580,1094503917571219657),(1582,136905507037415),(1583,133602945179798),(1584,134704335896755),(1585,133605830836371),(1586,15772401839),(1589,1094503367748239538),(1590,12953444525),(1591,1071953480082833547),(1592,1089973376687440038),(1593,972870438983245959),(1594,586850075887736166076705276042),(1595,8117342099539577962640),(1596,129208119345182),(1597,33853022344527157685223464),(1599,136904097546441),(1600,1094498966211584147),(1601,7158178969947227742342),(1603,136351656632432),(1605,7158178974346951868550),(1606,113261912137782),(1607,62129386946608),(1608,9150512902147324985422),(1610,136905439699145),(1612,508942495779250208),(1613,9150625516330956480680),(1615,1035927980054863896),(1616,71939831077705953421156518),(1617,1035927977369919527),(1618,133051108515864),(1619,130857656164558),(1620,127005875372207),(1621,1117019165250478158),(1622,12282093703),(1623,1035907085977919535),(1624,1121530459916198055),(1625,126451958341722),(1626,7516725281),(1627,1121530459916198038),(1629,1695919),(1630,71939794188743396533059756),(1631,932341339932188702),(1632,8191291231260732743815),(1633,100617462005907),(1634,71335294344902334478671910),(1635,1116991675178483832),(1637,85772310077578),(1638,819740354534367366),(1639,8670992132375961755799),(1641,102815746875531),(1642,508965587872505926),(1643,1053945129424298158),(1644,130304678707373),(1645,8117382631936224346265),(1646,124806650757288),(1647,8412557571359201657000),(1648,136905506963607),(1649,8412526040113757872262),(1651,12953444521),(1653,1058452577610760367),(1655,1094477526070583465),(1657,136354877857904),(1658,68915893003520062491336849),(1659,106114617417873),(1660,133603213631623),(1661,8412557571358731853959),(1662,18777373889419200718953653516160606242),(1663,8188272758),(1664,136904634179752),(1666,8596759261228663439377),(1667,8634121186415935275143),(1668,71939831041687053751648426),(1669,16711819465),(1670,1058470170803429546),(1671,128655746220065),(1672,100615447625752),(1674,12885639201),(1675,79168125919262),(1676,12282380435),(1677,127005875388591),(1678,8523422685585472848022),(1679,133606165790750),(1681,810742502202212376),(1682,100617059377302),(1683,70374918914080),(1684,102816082665619),(1685,1026919682631098536),(1686,14966014030),(1687,927840490828922958),(1688,85765866643483),(1689,216198623187427345),(1690,16712098024),(1691,74962034892238733641179242),(1693,128655343706227),(1694,133056611958907),(1696,66498447125093785481150608),(1697,85768014356507),(1699,1035926881885814886),(1700,9150620988537844391975),(1701,8590934134),(1702,3947868970543292342289),(1704,508957340729876511),(1706,4722659249834464370713),(1707,873792346222944394),(1708,12483256350),(1709,355810761995763743),(1710,873798942822842502),(1711,106115020210333),(1712,70376932302903),(1714,1076485117055426698),(1716,8744797145060078903469),(1717,75264229480686291741327529),(1718,720662262377971805),(1720,8781708631663357329583),(1721,4929105909737559610537468450955402),(1722,4929214851785857893864218459160721),(1723,2373324208112046637570627813646370),(1724,837770148085809267),(1725,9150449851752541798464),(1726,126456051982426),(1727,4929214864178786508055403566620806),(1728,990850748470747183),(1729,6530723929370300702752),(1730,4501492001575336108111),(1732,1035927981732978822),(1734,1117019164310954048),(1735,121510196510876),(1736,508942495779258400),(1737,16712098012),(1738,130299712045135),(1739,7969714102104837218440),(1740,13825089566),(1741,1089998668676251814),(1742,297135835857880420980431011864),(1743,102266796204086),(1744,35738154827808),(1745,4929214851785857893864218459160710),(1747,16711991477),(1748,16712024245),(1749,1094503917570941109),(1750,8744301688622559010863),(1751,1053968764628787306),(1753,508942496047685664),(1755,1053968768856678506),(1756,73146875099738176099835918),(1758,106106026541070),(1759,70728875710867016419557407),(1760,481935193209561117),(1761,102816082534539),(1762,292759816852725777),(1763,292759817121161233),(1765,136351656632410),(1766,136355146326136),(1769,73146727507769547103027344),(1770,106115020210320),(1771,927820693310414895),(1772,102816216883354),(1773,106115422855322),(1775,4464643526331560509462),(1777,8781492448434943303822),(1778,927841584702472224),(1780,1089933786348920879),(1781,927784408554283055),(1783,1089998115900416169),(1784,128655343706142),(1785,126456051982448),(1786,1572993),(1788,16376479925),(1790,128658296496230),(1791,9187573049875544793239),(1793,842270990074765326),(1794,819734305005428752),(1799,128656685883470),(1801,9150404794861318774800),(1802,136903694106736),(1803,1117025762320244814),(1804,13825163345),(1805,3948013102775341932558),(1806,3948013102775342063647),(1807,113262180917326),(1808,134702188167317),(1810,85772310036623),(1815,10470228001),(1816,576527280676577368),(1819,1117005967486820430),(1820,10201727009),(1821,129753177890971),(1822,810746350761476216),(1825,1121529913918742696),(1828,8965959893569615552647),(1830,9150269678078216847392),(1832,8966135548799832473751),(1833,8818584120806973169814),(1834,73450582469827917707165878),(1837,1121527714358689959),(1838,66800715464475091397607563),(1839,1121523864725569715),(1841,1117019163908300858),(1842,1117012018358452376),(1843,124806851911818),(1844,133056342990967),(1846,136355684073591),(1847,1116971880411979792),(1851,8412584595156257628305),(1854,136347428741232),(1855,126451824091248),(1856,133056342974576),(1857,1089997567486255182),(1860,1089999768120123498),(1864,869297544702034070),(1865,12953395367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a4abc10512ad 0x107421143438532 0x29460cd8c448847 0x213252bc2990b81) (w 0x2ea452c484d8746 0x2f8c3178bea94d7 0x142c26a84349523 0x2e45bd4a958c8e)) (q (w 0x2af65da8ca49563 0x13a2175c64b05d5 0x283c53c4adb941e 0xa1c10b86ce95fb) (w 0x1dba58ac23f0b5e 0x276c5754b1786fa 0x205c6b849db8c7e 0x2c8e4d784e90b5e))) (q (q (w 0x1d24207847715d5 0x216c38384591566 0x205c3238be30562 0x26bc274823f106e) (w 0x1f32207cb2316d2 0x13046b8885f1b06 0x103c0e881d515ca 0x8fc2d788170c8e)) (q (w 0x1dac0c589af09d2 0x166c2e0885a881f 0x140c56d44778c8e 0x130642d844f14f2) (w 0x9546f484770c81 0x28da207c4c1081e 0x113c53c84778b5a 0x19042cd86470b82)))) (q (q (q (w 0x1dbc4fe84e910b6 0x1304285440f881e 0x47c20784e10c8e 0x18bc1b68d14823f) (w 0xdb60bc8b17023e 0x25f4207c4e11245 0x20d41598be70dfe 0x191c1aa8d7116de)) (q (w 0x8fc2d78805105e 0x103e323840e8983 0x2dec10b89150645 0x103c56e863f0582) (w 0xd545a9836d0982 0x35c441a823f16de 0x26bc40284e90b5e 0x2b6056811f0c5e))) (q (q (w 0x2364632844f1a59 0x138441a8647188e 0xab4548897d06da 0x35c405686ff0562) (w 0x47c31788050b5e 0x26bc274823f06aa 0xdb60718e24815b 0x1e4a207c0b91ba5)) (q (w 0xd641128083015a 0xd62260c9af06da 0x26bc05682551656 0x584558863e8e0f) (w 0x130438380e306fa 0x20c05682550c8e 0x30841aa40e393fa 0x26bc04180ad04aa))))) (q (q (q (q (w 0x345464c40e381c6 0x38c3b780ad04aa 0x20d2260c11f0c5e 0x32b43c247079932) (w 0x47c317835900be 0x6d23a4c9af05be 0xb7c4028243195a 0x13a408f862f0e92)) (q (w 0x22ec37f4749935e 0xdb41ac47938336 0x4cc09c84b50f26 0x26bc32389ed194a) (w 0x311c08f862f0f82 0xc43a482e905fe 0x38c3b782990052 0x3292014c0ad04aa))) (q (q (w 0xdb60bc81830266 0x265a3c9c32d12f5 0x1f36099813707da 0x5e40148cd30f09) (w 0x201441789af0f9a 0x1f046238793194a 0x20d417f82c30c96 0x38c3b7811f0c5e)) (q (w 0x18f42d182e912fa 0xa6274874916f6 0x220c3128ddf1071 0x18f42d1802901fe) (w 0x3294402882f09d2 0x18bc3e08c470f26 0x1dbc161864b023e 0xa63a48b7b01c6)))) (q (q (q (w 0x2de09c80b7026d 0x20d441c832f0981 0x2ac1f180b715b2 0x4406f80db0146) (w 0x1e4c65280290016 0x20bc274864b188e 0x38c3b780ad100a 0x18bc3a487c10586)) (q (w 0x2f0441a4029823e 0xa411280ad04aa 0x38c3b7811f0c5e 0x380c4d740298106) (w 0x1dbc14c80290106 0x20d4056825501c6 0x5b2014c11f0c5e 0xa6470140b7829a))) (q (q (w 0x191c0c28e4c81c7 0x19042fd84f285ff 0x16b4221887b0b1a 0x30453c8beb1a5a) (w 0x1bfc0498b1b056e 0x47c317886d04e2 0x311c01480ad04aa 0xa342748239044a)) (q (w 0x110e4d7837d06f6 0x103a260ca551755 0xd5405682550c8e 0x103e4d7844316de) (w 0x13842448a6f05fd 0x2bac5bd897d1756 0x2c6c0d08cf5194a 0x2dbc1bd837d081e)))))) (q (q (q (q (q (w 0x20bc4d7844306aa 0x103e623811f0c5e 0xba2221c5bb15d5 0x293415d42e98b76) (w 0xaf45da8ca50272 0x47c317863f106a 0x311c1b680ad04aa 0x29e215dc40f0ede)) (q (w 0x2b64021887b14b2 0x329409c84b512ee 0x191c41a82bd176a 0x954402882f09d2) (w 0x18bc3e08029015a 0x1dbc623836d023e 0x87415d836d881e 0x280416c80db05fa))) (q (q (w 0x18bc3e0882f05d2 0x2b42078443023e 0x5840b342e9935e 0x59c665836c82cf) (w 0x380c0498a791142 0x18f4320848f02ca 0xa412a8805105e 0xd5c121828d188e)) (q (w 0xae410e82bd0b76 0x8e408f862f05d2 0x13a44d780ad0886 0x332c15d4489881e) (w 0x13a44d7824302a2 0x13bc45081668577 0x380c0498a790576 0x2014417863902ca)))) (q (q (q (w 0xa412a811f0c5e 0x16ec1ab828d188e 0x2b415c821d057a 0x103c27489af0472) (w 0x124c06080bc82cb 0x20144178b771142 0x2f459f8a78817b 0x9544d7834111b6)) (q (w 0x47c3178c47015a 0xdb205ec63f051a 0x18fc05e8ccb01b2 0x874244858902ca) (w 0xd5c2dd82bd0572 0x47c31787c105d2 0x110c11c8243044a 0x13a44d780ad081e))) (q (q (w 0x12c69986fe817b 0x168c31540c18446 0x329206ccc4b0bf2 0x191c41a894b11ae) (w 0x954207876f188e 0x47c31787c1015a 0x59e325895682cb 0x192c18b85cd0a75)) (q (w 0x10c25842bb83ca 0x329415d80ff0996 0x311c0b2855f02ce 0x9540f2840f0ede) (w 0x47c31787c1015a 0x59e2b0883482cb 0x20e468a832f0e0d 0x1dbc056825502ca))))) (q (q (q (q (w 0x47c31787c1081e 0x28cc5728a9082cb 0x2b7464c832f1072 0x2b412a84e909c2) (w 0x18bc2078d150ede 0x191c28584b5023e 0x18bc2078d151062 0x10c55e42bb823e)) (q (w 0x11242278a79088a 0x1dbc01480ad04aa 0x59441885ab0f82 0x18bc2078d1509d2) (w 0xaec28642e9823e 0x103c3238d1505d2 0x47c31787c102ca 0x59608f862f106a))) (q (q (w 0xaee41c8dad17f1 0x2a0a174c5ad160d 0x20bc15d82e9099a 0x20c428d8835100a) (w 0xafc06042bb83a2 0x13a415d83c70076 0xa640b283b1017a 0x9540f2894b194a)) (q (w 0x20d4623864b015a 0x1f04207876f0c8e 0xaee08f862f1062 0x233215fc3d117d5) (w 0x9540f281650762 0x1f0441a864b015a 0xafa174c11f0c5e 0xee406c82050182)))) (q (q (q (w 0x20bc27489af07c2 0x32940b280bd100a 0xba441c86471296 0x20c40f28d5b14f2) (w 0x18bc41a82990f82 0x954207876f023e 0xafa05ecc47015a 0x26bc15d857701b2)) (q (w 0x3294402882f09d2 0x311c05682551296 0x103c3b78647106a 0x20c417488390f82) (w 0x2f605e811f0c5e 0xec4623844f1215 0x2b412a883502ca 0x29e2060c11f0c5e))) (q (q (w 0x59405e80c1077e 0x29e414c8b04817b 0x191c0218a0f106a 0x95408f862f09d2) (w 0x157c207876f015a 0x2c12060c4cb0c52 0x158457e82990c8e 0x20e40218a311062)) (q (w 0x18bc41a84e90182 0x954207876f023e 0xbdc59240c1815a 0xdd41bb8209049a) (w 0x366323827104e6 0xd6434d815902a1 0x82412682f700a6 0xdd41bb80d9044a))))))) (q (q (q (q (q (q (w 0xd04323827104e6 0xa6404980e305be 0x954207876f0306 0x15ec4168783015a) (w 0x329462389af09d2 0x2f408f862f0182 0x29e46968a0e80a7 0x47c31784e900a6)) (q (w 0x14e08f862f106a 0x2cf2056c4b517a5 0x28a05ec65b030e 0x96c67a80a399a6) (w 0xb4c3c8837b18da 0x28a060c9370062 0x24dc1bd8cf510f2 0x28e0608ce70062))) (q (q (w 0x3063698a051a95 0x20a206cc5af1859 0x14bc06040e39bea 0x16c42d980aa823f) (w 0x37d408f8a69124a 0x6dc18c82e10146 0x364055411f85be 0x6e431686e3141e)) (q (w 0xb8436b811f071e 0x302055c2df036e 0x193c4928df50052 0xc6417080a30156) (w 0x204a014c2df036e 0x14c28080a38cb2 0x281436085030922 0x193c49282e10da6)))) (q (q (q (w 0x2ae16f8319036e 0x31942d98bc50dc5 0x211405180b88183 0x47e16f81b7124e) (w 0x59611289d90f09 0xa0c0718c6d0ae1 0x124432880c102ca 0x47c36789fb0dc6)) (q (w 0xb8436b831905a6 0x6dc1c7838d02aa 0x306055802905be 0x12d436f8ab50921) (w 0x44c53889910e1e 0x3043248a0514d2 0xb8436080ab00a6 0xa416f81b7071e))) (q (q (w 0x3140b081a48053 0x98c13083590c82 0xb4c73b827f05fa 0x156471d81a28157) (w 0x3066ed837b06fa 0x38e45018cf50701 0x14c6a540e382f2 0xdec67a80c0823f)) (q (w 0x31c12e82468183 0xa608b802882ab 0x5960298e831089 0x87c31484b514b2) (w 0x28143b241839bea 0x113c25a893511b2 0x2fdc54081651436 0x1e44131864109c2))))) (q (q (q (q (w 0x193c6418dc30306 0x247c14582831bea 0xc6416982df0baa 0x174449b80150012) (w 0xb840298029047a 0x60c02f86e88307 0x38c01480150012 0x60e0898255126e)) (q (w 0x38e49b811301c5 0x19440ba804301f5 0x28cc2b985b71526 0x10ca0c3c9370c52) (w 0x61c565820989e2 0x73c02d8c050bee 0x2b5c0a786c306b2 0x2bba0c3c937002a))) (q (q (w 0x187c6cd85b70486 0xea420f84291756 0x168c6cd85b684bb 0x97431f86410c3e) (w 0x2b2c250849f0ca2 0x37043a1425d802a 0x281474488310eca 0x14c0b28d4b0507)) (q (w 0x87c15dc37b1bea 0x169c3c882bf9466 0x18a449b82d305c2 0x594141884485d3) (w 0x98c2b682ba82cb 0x5417485a9075e 0x97431486250bee 0x60c13482d3030e)))) (q (q (q (w 0xb7c18c8029126e 0x35ac3c8428385c2 0x19041418add0b46 0x18942fb8629002a) (w 0x9a4169818704ba 0xc6401489370306 0x14c2141c2e105be 0xdec0b242bb8486)) (q (w 0x14c3148a33043e 0x2154563883482cb 0x1e0405542e9983a 0xaf408982d30f22) (w 0xdb632c80b88157 0x99c17488270156 0x13cc21281650f22 0xd6409f805f00b2))) (q (q (w 0x18a42fb80e30012 0x189431c82bb09c2 0xa0c18c893704ba 0xb4c0c18269030e) (w 0x2ae170802905be 0x2ac1a882bf0d85 0x18a414186390576 0xb840c3825d0c4a)) (q (w 0xa418c82d305be 0x2ae0c18269126e 0x59632784a90ab9 0x60e4e881d30c49) (w 0x30e0bc80c317a9 0x2e5c4c884070a39 0x18a45528650830f 0x190409680431502)))))) (q (q (q (q (q (w 0xbf456a85590346 0x4b61be837b126e 0x65456582090345 0x4b40e7821f0c52) (w 0xdf41bd8937002a 0xb7c2ea837b19ea 0x2ac014801505a6 0x1acc361412d926e)) (q (w 0x24dc685857307c2 0x1d9444688d8832b 0x82450288448413 0x87c110842b1bea) (w 0x65455283af00a6 0x24dc00a8651139a 0x138431285f70c52 0x1dac3388c4e832b))) (q (q (w 0x1c0465786608413 0x2814740821f17a2 0x2a6c4228aa50876 0x37d40048781161a) (w 0x14c2cd85b504aa 0x17dc0ca86410226 0x273407186250c52 0xb8409685030ca2)) (q (w 0x10fa071c0290156 0xe8c20184a10522 0x24dc00a80e31596 0xd62055c0290156) (w 0xa4055805f00c2 0x2403a83e88053 0x2ae014832280eb 0x302071cdf50f49)))) (q (q (q (w 0x31b402181d7039e 0xe8408b8b848183 0x39b46a541958bfa 0xd642c582f904bb) (w 0x14c0ca863f02c2 0x293c3d6893315ae 0x3a4467a812d0346 0x339c021837d06f6)) (q (w 0xb8432788ef0f22 0xfd2060c0c105a6 0x249a096c1d903d6 0x23ec50086df06da) (w 0x23dc18f8a0d025a 0x304306831d1762 0x1b8432a80b8832b 0x65447d8a01124e))) (q (q (w 0x4b40608a0d063e 0x23bc060831d11ee 0x164c69e8cfe8183 0x346c13b8e690a36) (w 0x17d41bd8301063a 0xfd2096c63d0c9e 0x28dc017419598da 0x4b40ca41d98c9e)) (q (w 0x4b606088ef19ce 0x35744d1809f15f1 0xacc0bc865513fe 0x37e41be8cc306f6) (w 0xc744be84e10602 0x29a44d08812832b 0x193c0ca800f124a 0xdec146812d0b36))))) (q (q (q (q (w 0xe3c1cf8d08832b 0x31d2141c64f0726 0x37406b83050c72 0xb54358831f0346) (w 0x302c2e042919aba 0xacc14686550a06 0xafe096859b06f6 0x257c02e81751369)) (q (w 0x17d4181851b1a1a 0x68a174c64f0c7e 0x18e418281690252 0x216a094c31f05d2) (w 0x4a609482d712ca 0x33cc09483651029 0xa0c14882bf0fc6 0x6540fb81f904ee))) (q (q (w 0xfd41be837b0566 0x4b4673852b0caa 0x1c22094cc6d0182 0xacc499885d1246) (w 0x4a41be837b02f2 0x346c2fa825c825b 0x4b4270897d0c7e 0x31b46738cc71266)) (q (w 0x2b3453141698252 0x331c096816909c2 0x3040948c6d19ce 0x4b60bc8d268253) (w 0xc7c1808cb70251 0x4a424f8a6e82d3 0x24dc1fa416982d2 0x2ec467383f4832b)))) (q (q (q (w 0x5a463681290c1a 0x85c5808c708253 0xfd41bd8b3302d3 0x68e3068bb10182) (w 0x1c1212ec2b506f5 0x98c15a8c29174a 0x9541b6837b051a 0x68e0d180c10252)) (q (w 0x4a412a836d0ed1 0x24cc05c41a38346 0x68e09482550346 0x2c6c2d18a5509e5) (w 0x36a46ea863d0c7e 0x68c09489330bf2 0x1bd42d98de28347 0x20c049808704aa))) (q (q (w 0xa0e1e983ee84ef 0xa4612a855f15e1 0x194215fce370a19 0x38f2174c5b50252) (w 0x32dc0f5830118da 0x9ec3068323063e 0x32c42fc8d2e86db 0xe7e636827b03d6)) (q (w 0xc0431183eb12d9 0x24dc1578be70302 0x9ec18e80df1002 0xdb61b6839f06f6) (w 0xe7e5f681eb13f1 0x111a1b6c2e906d9 0x11121d0c38d071e 0x27ba1dcc447083a)))))))) (q (q (q (q (q (q (q (w 0x2e412a43d18bda 0x3e21b6c36d0173 0x29bc182848d01ae 0xad467140d78bf2) (w 0x68406b837b056e 0xc7c01b8b1b06fa 0x36a206bc937063a 0x29bc1f585771462)) (q (w 0x1e441b6893315c6 0x24cc06b825d126e 0xadc1bd40d786da 0x19641b640d781ae) (w 0x34d42b78dfe81f3 0x3a4c0e8832318e2 0x25d207cc0f9104e 0x24ca182c25512ba))) (q (q (w 0x36f207cc36d01f2 0x1c140428a0f017e 0xc1438443d384aa 0xba450783d30ca6) (w 0x35c1b68aa31226 0x16c47218a7c860b 0x29f21b6cdd50ca2 0x8b461488251462)) (q (w 0x2241bd82710ab2 0x37541b687d71bae 0xc1407c80d704aa 0x31b46d48d2e81af) (w 0x35c63288e106db 0x2e206bc30501f2 0x35e06b81290346 0x30466b8a31059d)))) (q (q (q (w 0xdb207cc37b05a6 0xba432c827b19ce 0x35c06085d118ca 0x1aca174c0b905a7) (w 0x376c65686410e46 0x85c4e3820104c6 0xb3c01483231d22 0x19644138813139a)) (q (w 0xb4c174893306f6 0x35e06b80c111de 0x12ca055c0ab0639 0xb3e1df8473022a) (w 0xe601d80391355 0x270a019c0331c91 0xb4e0da81b90722 0x20aa174c8a71402))) (q (q (w 0x33e417443059706 0x28821b6c9b906b6 0x7c405543d38ae6 0x33e4174831e83e3) (w 0xba21f4c4e906b6 0x14ac5dc42e986b6 0x107664c8768881f 0x246a215c4db1231)) (q (w 0x18cc68743e987d2 0x5e41be84339a2a 0x68e0d18df48877 0x3002221c5ed0bbd) (w 0x16d45ac44898b56 0x123e2d98740891b 0x248a137c01504dd 0x16cc5ad44938cb2))))) (q (q (q (q (w 0x13be5388b7e899b 0x34da279c65500dd 0xd0461e45318c92 0x106632c84188ae3) (w 0x1d22b9c6370fc9 0x29c450d4075839e 0x16364778afa8aef 0x16022c9c503155d)) (q (w 0x14842b445818b6a 0x32e0cd80ca8ad3 0x10aa1e9c56d07a5 0x29c40be442b8012) (w 0x50632d814082fb 0x35ea190c32113c1 0x195c09a45bb9bea 0xbfe08d82fe826b))) (q (q (w 0x24d215dcad70575 0x195c4d445cd9bea 0xc261a183088bf7 0x13ca2fec6571a95) (w 0xe9c42644f38c1a 0x48e0898122874f 0x15d22fdc6090bf5 0x22a43fb46238746)) (q (w 0x102e210840a8c57 0x96c60b8d6504f1 0x18cc407427986f6 0xde431f462d900a) (w 0x17b42b68379875e 0x29c01e462f9a6a 0x18e64b78752814f 0xbc412982070d35)))) (q (q (q (w 0x11fc69342f186ee 0x84c33486dd0bd2 0x1714325861d0c36 0x191c21d837709d2) (w 0x191c1b9836706d2 0x192c3238e310876 0x326400181e688ff 0x19f42b486630d16)) (q (w 0xf5c109836706d2 0xc4c1b983770a42 0xc42001c3150c32 0x198c33e8c9915ce) (w 0x14841eb82130ad2 0xc30c81070212 0xdcc1b4836706ee 0x1bc408382d08007))) (q (q (w 0x1a543408207062a 0x11f42f486d50db2 0xd9c1b480030a4a 0x191c297837306ee) (w 0x10ec27485c50c96 0x246c1a083e914b6 0x15844c1400388fe 0x192c32381e78c32)) (q (w 0x1b942f085e71bfa 0x1dc2001c4e90006 0xc0d781ab0de2 0xcbc52d400387d2) (w 0xc1e741ab87d2 0x18cc39f40038356 0x222c2f241af8e8a 0xd5a103c91b09d2)))))) (q (q (q (q (q (w 0x81c23986e3029e 0x1902103c91b09d2 0x260a109c24704be 0x13543d74247889e) (w 0x20c04c84350e06 0x3122188c6330c8e 0x109c0654367851a 0xd9c52983af0e06)) (q (w 0xc4401e83b1077a 0x12fc0688111008e 0x192c1238aad096a 0x383c0f68633101e) (w 0x179c2fa800d1976 0x8c41ab86410c7e 0x23e443a843b0426 0x2448d81ab09d2))) (q (q (w 0xf3c0d78633040e 0x22845bb40cb8006 0x246c06583548427 0x12fc09a89828197) (w 0x2a4c0ec83a701a2 0x18cc40782070196 0x13a447c843b0c96 0x32e00181af0356)) (q (w 0x2a4c1d382ff01a1 0xc4a09ac80509c2 0x4146aa831505e2 0x12c425a82ea840f) (w 0x23e428183c1026a 0x4440d7860d09d2 0x1e0c416820701a2 0xf3c48d83410196)))) (q (q (q (w 0x10ec0d5800314b6 0x4d61f486470c96 0x28ac2f381e71bf9 0x192c32385190bc2) (w 0x13b20f3c91b09d2 0x224c27c84b707ee 0x26437f87af0efa 0x20cc1aa81e70106)) (q (w 0x4d47078377051a 0x246c00183cf0196 0x6ae0d586470876 0x6ac12a83091305) (w 0x1e0c41681351c1e 0x10ec00183cf0196 0x4d446d8356826b 0x246c1a081af0196))) (q (q (w 0x17d413c40038006 0x32e23986ed0bc6 0x19427488f90f0a 0x18ac48d835506ae) (w 0x179c4a141358006 0x6be06888d50357 0x6bc0f3c9d30cd5 0xfa452d81350016)) (q (w 0x246c001862b06aa 0x6be4e98672826b 0x23e40d780cb0dc5 0xd541ab806509d2) (w 0x6ac2f140cb9236 0x296c27486e308e6 0xd541ab806507d2 0x18cc06580d11236))))) (q (q (q (q (w 0x6ae001862b026a 0x67c38184bf0ef9 0x383c32383cf0ce6 0xd5c12f88071976) (w 0x4d431980cb01a2 0x246c1aa837d0356 0xbc32080030c56 0x18ac47b88071976)) (q (w 0xe00184e91236 0x241c1c9862f0dc9 0x23e443a80031b9a 0x219c277400389d2) (w 0x2e5c5de83bf0012 0x31b42d440cb9746 0x6ae2548322826b 0x24cc13d81290171))) (q (q (w 0x81e1e78d4a835f 0x14ac423802f0c75 0x2de418e42478a5a 0xfa4170891a84f3) (w 0x93c653801284f7 0x136409f8d6c849f 0x193c12742f189be 0xbfe48d8d4a849f)) (q (w 0x6ba184cd310c15 0x9520b4c1d102d2 0x7ac12a431196f2 0xda659981ae86cf) (w 0x5a20cac195035d 0x2de4055416986d2 0x9546148db887d3 0x6bc0ea8c6d04c6)))) (q (q (q (w 0x338419143f7851a 0x35c043876888ff 0x15940f5847e896f 0xacc1bd447f8dca) (w 0x1c143b4809304aa 0x11fa25bc0d7096e 0x31b4632819506d2 0xbc4d9447f835e)) (q (w 0x16dc670858709b3 0x10c41918c710ca2 0xda61b481af01ae 0x13b60ca816906f5) (w 0x12dc27683f706f5 0xfe426e43f78cb2 0x215441a88ab028a 0xfdc0e88d011462))) (q (q (w 0x191c0d780d70346 0x51632c87e302b2 0xdec0ee894d04a9 0x12dc0a280ab0ba2) (w 0x1b420a2c659035e 0x37521fbc28d0556 0x12de0d785f91962 0xdec10b83f70329)) (q (w 0x1da43828087096e 0xdf432c8747033e 0xfde0a280d703ba 0x31c41bd85591851) (w 0x7540e78c6d04ba 0x65212ec1af0156 0x6bc055825d06d2 0x12d45e9874684bb))))))) (q (q (q (q (q (q (w 0x35c12e8a6f1abe 0xdf40bc81a3028a 0xa820a2c1af07ee 0x340416b84a10b66) (w 0xc8c18e81d114de 0x319423f81d1835e 0xfdc05581a3028a 0xa346544145835e)) (q (w 0x6546368a7c84bb 0x6bc58081691a02 0x31940e881948543 0x5a463681f90252) (w 0x51405c837b0542 0x19045fb8e528173 0x229c1ac819504c6 0x3e417e83550052))) (q (q (w 0x2ec4060865104fa 0xdec05582170c1a 0x1022094c0b9035e 0x4a42db8aef0576) (w 0x65445382630c82 0x194413e80f905fa 0x2e405580c1042e 0x2ec406b843106f6)) (q (w 0x1fec05cc1af0c1a 0x45c08a81ca8183 0x216419e872681af 0xdcc24f822d11ea) (w 0x9ec0d18895069a 0x153a07cc0b901c6 0x3e41b186410b36 0xfe4273879481f3)))) (q (q (q (w 0x1d9c39787551a86 0x3e2094c75d0ebe 0x38c09481631a62 0x147c0ec850304aa) (w 0x30445e940f98172 0xd8c6c987470e7a 0x179465486e48253 0xdd416184a5051a)) (q (w 0x140c094834b112a 0x2e428f81a303b2 0x1ce43f6412984f6 0x34c409481458fde) (w 0x147c281815b02c6 0x2702094c0f90172 0x1cbc2818e2f09ce 0x258458a415b8ebe))) (q (q (w 0x5a60fc869882c7 0x5ea0b1c163183d 0x1f020bdc17902e2 0xd620cac71f020a) (w 0x6be327878d12be 0x193c3438d8917e5 0x1640bb41cb847a 0x2e3202cc15702a6)) (q (w 0x7460fc816582ca 0x9f638a833d0fcd 0x352c6e58b2711c5 0xaee6e58d4a8543) (w 0xd360bc837d1405 0x133410f89251b45 0x193c6bf436983de 0xd34281819287ef))))) (q (q (q (q (w 0x12de25f8bd288ff 0x3446e689831c1e 0xebc0b18b9889db 0x193c60383f7049e) (w 0xb842948aa90a06 0xeec3d584ae87ef 0x193c31f83af0bb6 0x352a27cc52903b2)) (q (w 0x12fc6f285198c06 0x20e470e88588a4b 0x14b6292876d1056 0x1c9c38e8cd50e51) (w 0x28b43a5454f8e3e 0x954292883909ce 0x22641d8854f0a5a 0x24cc27684f90746))) (q (q (w 0x46429485030c9e 0x2aa41fb82e505c2 0x14221fbc47f069a 0xfdc1ce8391071a) (w 0xb9417081191552 0x177c30f84ae87ef 0x11fc24b8abe88ff 0x464327855508ff)) (q (w 0x110a284c2e505c2 0xfde1fb85090946 0x158c494804f03c1 0x1294460892d15e6) (w 0x132c3c884430722 0x2aa43278999153e 0x13e1fb80430a52 0x54320826317e9)))) (q (q (q (w 0x1e4402181d90c9e 0x78454e88c083c3 0x13c1fb85290c9e 0x193c1fb804306d2) (w 0x133410f8b6c809f 0x1bec44982a883c3 0x1fc433f8a3b0d22 0xca4198837b0fde)) (q (w 0xa340d6830f065a 0xb0c0498d5b04ea 0x238a154c1050496 0xb0c281831708fe) (w 0x155417081050552 0xaa6327855d03ba 0x1cd4063c07b018d 0x11242288dc10dea))) (q (q (w 0x8944b4874f0f92 0x1efc1398275051a 0xaa43df82770f82 0x15740ee82e10a06) (w 0x31c37542778c9e 0x10d4449870b0892 0x25a439383f91b82 0x9cc13a828d044a)) (q (w 0x9dc38f871d0126 0xdc0168bbd0012 0x77429481f50f22 0x95432783c50aba) (w 0x140c0278a2b0086 0x352c6c988f2805b 0xb411d83cf1222 0x1902016c1d905c2)))))) (q (q (q (q (q (w 0x86c0ed804f99b2 0x179425185550aba 0x14a40ec864f005a 0x20740a587d6805b) (w 0x260441a40c78eba 0x8ee0a586cc83eb 0x238c6438d950c81 0x157c281800313c6)) (q (w 0x193c2518555063e 0x76c4838add094a 0x128c2aa855d0436 0x14a40ec864f0bca) (w 0x215448b87e284ef 0x318431f42a9906a 0x9dc01681d90653 0xc6454e84f88663))) (q (q (w 0x14a432785a70af2 0x7642f68641039e 0x7cc0d5855c86d3 0x2aa432783690f22) (w 0xcc42ef82770a52 0x5e41c08a028357 0x78412a854f0a5a 0x926499891b0492)) (q (w 0x1f5c3f18ba917a5 0x924332864086d3 0x1e4410f82210272 0xec42ab85ed1712) (w 0x73c2bc43cf8aba 0x157424e85ed079e 0x14a40ec85030c9e 0x2e1c06f80db0022)))) (q (q (q (w 0x177c13b802d0356 0x25a412443cf8662 0x155402182450762 0x73c10d821703de) (w 0x279c27c42458c9e 0x17b41e782450f22 0x14a455481d90a06 0x37c0088b890bbe)) (q (w 0xb419881ab170e 0x190c3f1402d84ee 0x8d410140df906a 0x3f20d5c64f049e) (w 0x1c0207ece2118c6 0x113c06f42459c0a 0x9de4af81568493 0xcc623982e50bc9))) (q (q (w 0x55a1e7c2170645 0x12942f243f780be 0x1bb41fb447f8632 0x2c00880a4899b) (w 0x3ec06d8c6289f3 0x14963a787c08a13 0xdc2294cdf31a95 0x52c1ec437182be)) (q (w 0x2d7c14c84ea87b3 0x33cc7318cab0d0a 0x68c48d80e31a96 0xdd46c644eb8172) (w 0xac41468e391a96 0x193c2758255073e 0x73c05c81a31236 0x10c0898d2486eb))))) (q (q (q (q (w 0x36344908e628a5b 0xac40d48c771a96 0xdd42758255073e 0x91c01681d90c9e) (w 0x68c48d85030b8a 0x14b428481cf0172 0x125c58443759552 0x22521bac3750886)) (q (w 0xe7e0d18d4b07b2 0x1d7c3b38d991109 0x2fbc3f143d98eba 0x1f643f087d70a9f) (w 0x5e40b9851e8aaf 0xf641cf85568ab3 0x9521cfc91b0106 0xe7c14384eb89d6))) (q (q (w 0x5d407c439f8c9e 0x10c10085091196 0xb4554864f050e 0x19041318265081e) (w 0x91c1ba81d907ea 0x4a207cc5030b8a 0x994554850902ea 0xdd40ec83f50c82)) (q (w 0x133428185c5048e 0x32ac70d86848253 0xa9430a42019a96 0x113c5e987ef0abb) (w 0x207441a88390dfe 0x176c25783b10402 0x5cc097819b1432 0x140c0d183d902ea)))) (q (q (q (w 0x4be0ec80b90ab2 0x4bc0a289211a95 0x13341ec85570252 0x2e40d1891b0106) (w 0x994131839f0c7e 0x364c1fa8641081e 0xb42e2824706ea 0xc8a094c50303b2)) (q (w 0x13aa07cc12901f2 0x98c07c847f1942 0xdd46c983f50c82 0x91c01681d90c9e) (w 0x394207cc5030b8a 0x1e6441c4129894a 0x516499884a825f 0x24cc48d802d1095))) (q (q (w 0x3e607c82c50bda 0x1db2073c0e70ff9 0x210c3db41a38c72 0x190435c837a8403) (w 0x24cc45b88be86eb 0x3024673824e873f 0x304c44343d98086 0x38bc0ad82490f32)) (q (w 0xe7c49988b707b2 0x926281802d01f2 0x12d45d481a1026d 0x2ffc0bf87310dee) (w 0x1f8c60c8737089e 0x3f412487550fb2 0xb141cf81291552 0x37a094c503005a))))))))) (q (q (q (q (q (q (q (q (w 0x24cc58d8c0b06ea 0x92409487e68343 0xb40ec85030342 0x68609787e68253) (w 0x152431b89931071 0x24cc45b81df1a96 0x1f8c3cc883483bf 0x77e49988b703be)) (q (w 0x22dc124c48b1a95 0xcbc6cf8d4a873f 0x80409788b7073e 0x179c49988b703be) (w 0x4a60168129058a 0x4be40e89f51069 0x1f4413e8ba9119d 0x24cc09787990fc6))) (q (q (w 0x21cc5e9412f8172 0x280c0978823109e 0x21cc286412f8172 0x33cc6558601089e) (w 0x2e44998a03025e 0x2d144b98cfc825f 0x296425c844f0b82 0x217439683af0792)) (q (w 0x206442488390ffa 0x206c3cb882b0fce 0x93c2968a03025e 0x24cc054859b0b4a) (w 0x2a605c864f0a06 0x4a405485a30c81 0x3e40168aa903b2 0x2f2c28185c5048e)))) (q (q (q (w 0x125c31240a981f2 0x18fa07cc5ed0886 0xc422412983b2 0x140c054804302c6) (w 0x79c09485db0c9e 0x4a42ed80a90662 0x2a4198866a825f 0x1ff4606871683bf)) (q (w 0x21dc17541e78fea 0x79c64c885d0a52 0x352a13ec72b1bea 0x9f412a81630006) (w 0x1da2162cdf5116e 0xe7e3b6870d096e 0x29a162c34d0589 0xdec1578217043a))) (q (q (w 0x724162837d033e 0x22dc09781df11f6 0x140c01681d90c9e 0xe4407c80a90662) (w 0x4a42ed84a3094a 0x129409485db063e 0x4be3278d74814f 0xe8c2d48243035d)) (q (w 0x1b8a0efc009078e 0x1e14248877309f6 0x3e419885030dc2 0x72a162c0a91386) (w 0x58c16281cb802a 0x140c32780430222 0x2a405389c3005a 0x73c31185a887b3))))) (q (q (q (q (w 0x1f2c4bd872888ff 0x5ec0f38c990ed2 0x190423f81af06a2 0xa24111872b04aa) (w 0x140c0ec864f06f6 0x3e445b85e50586 0xdc5548509005a 0xf6408c802b0062)) (q (w 0x2a419880a71386 0x5ec62481e688ff 0x140c01681af06a2 0xa3455485090152) (w 0x128e07c872b03b2 0x5e4252c37703cd 0xebc21682bd1312 0x1cac251869f07e2))) (q (q (w 0x17141238aa91bea 0xa3401680f90a06 0x13b2251c1d90c82 0xfc46a583af0b46) (w 0xadc0bc893308c2 0x76432084a306fa 0x140c2e282471552 0xb407c88b7039e)) (q (w 0xac018800f0952 0xcc44e183d90232 0x179423f821f0152 0x38e425244a3814e) (w 0x21841588df50e56 0xc423f828d0946 0x91c1ec8119006e 0x270c19885030b8a)))) (q (q (q (w 0xb407c80a9014e 0x11fe0688d4a87b3 0x81a251ca5b1a95 0x1cac23f84a312f6) (w 0x2852103c8b71bea 0x2aa40d785a3158a 0x2a428185c5048e 0x128e0ec8641071a)) (q (w 0x5e449984ed1a95 0x140c251820706fa 0x270c45b85e50586 0x12bc01680f90152) (w 0x296a251c0a707b2 0x12963158dcd166e 0x1f2c3fc8b3710b9 0xa341588c0b0b82))) (q (q (w 0xd4639828902f2 0x166c0ef88c10076 0x270c0e781d90c82 0x17546fa864f005a) (w 0x12bc1c684a30086 0x3e405385e507b2 0x171412380a90662 0x19cc0e540358a06)) (q (w 0x125c16240a782a2 0x20ac5e9885c8397 0xf404c8b5683bf 0x127c0e5804703da) (w 0x193c2818163093a 0x8f455485df01fa 0x125c4e180a706b2 0x2a40168331006a)))))) (q (q (q (q (q (w 0xa342528d4a814f 0x88c5ea8df5116e 0x7b401e80990aea 0x29c6e181cb008e) (w 0x3e401684c919ce 0x125c4e1849d093e 0x140c0548163006a 0xe8c2d440a78c9e)) (q (w 0x193c0b180a709a2 0x3e40548aa90a06 0x7643208035039e 0x10c0bd827c814f) (w 0x6bc1a8837b04aa 0x270c0e785030b52 0x764320802d0152 0xe8c28484970bca))) (q (q (w 0x2aa4053804309a2 0xf207ec03501f2 0x6bc1128a1512e2 0xa3412a81cf0b52) (w 0xe8c1f680fd042e 0x29c02184d1073a 0x127c24e85e50c82 0x2aa40ec8035092e)) (q (w 0xd607c80a90a06 0x1e4201ec2fd06a9 0x81a01ec03d16d2 0xb843c88add06f6) (w 0x195428c40a78586 0xfd45a4800301fb 0x29c027824f198e 0xd5201ec043007a)))) (q (q (q (w 0x80a053c7911a56 0x8c4170864104c6 0xd401e80a7009e 0xb412380a901f2) (w 0x764281864f0b8a 0xd62ec863e805b 0x764027802d03b2 0x6aa01ec02d19ba)) (q (w 0x18243ef404f8a2e 0x76443e40a78f6e 0xa82054c02d19ba 0x11841f8812b02ea) (w 0x6e453a80950ab2 0x15440fd84af021a 0x220c1d782870a8a 0x99461f85d70be6))) (q (q (w 0x190431f85a7081e 0x149c1c985030c9e 0x246c02180a91bea 0x33746c986e5007a) (w 0x7645b481d9005a 0x303a07cc02d19ba 0x58e6e588e31b0a 0x10c07c8b69009d)) (q (w 0xb466e81d90a06 0x76456e86e4809f 0x1f5c471879881f3 0x25744e2417b903a) (w 0x14046e58c0f0c06 0x7a43e441ab9236 0x24c0d587c10f6e 0x2f4c3fc41ab84aa))))) (q (q (q (q (w 0x37d40d084bf0bfa 0x19042cd81628343 0x246c0d081639236 0x1cb430187a28343) (w 0x246c0d087170e26 0x5ec28780f90a2e 0x364c2818df51406 0x2a4027802d19ba)) (q (w 0x1902027c1d9007a 0x240407140f99ad2 0x95448b8855089e 0xc1c2e286e501f2) (w 0x68630081d91406 0x3e44128d8104a9 0x143c56e86e50342 0x9520d7c50303b2))) (q (q (w 0x216429780f9122e 0x20ac56e83070dca 0x7646c985c5035e 0x364c50183690a06) (w 0xaa20d7c50303b2 0x180407c82551932 0x20e419e8cb31186 0x17140d7881d0fde)) (q (w 0x364c50183070a06 0x240412a41af83b2 0x2d7c07c8d990ed2 0x280c0d787570eda) (w 0x3e628181d91b26 0x1d7c3aa8a611a3d 0x169417f41af8eba 0x72e0ec86411bea)))) (q (q (q (w 0x68430085170e49 0x1c7438f87150e5a 0x364c0e580f90e1a 0x1bba07cc1d90a06) (w 0x6863ab8769054a 0x3e40898acf0c7d 0x337401e80a9009e 0xa1201ec02d03b2)) (q (w 0x262c73383251ae6 0xb41c9864f03d6 0x30c2027c03d0562 0x1902054c2b10c9e) (w 0x76432782850b16 0x3e601e82b1005a 0x367c45b895717b5 0x43452641cb8916))) (q (q (w 0x72e0e5814483db 0x220c2a48b9f095d 0x43432085a31a96 0x143c1c981cb1bea) (w 0x17ea0e5c8b70a4e 0x1d943b687690ac2 0x7640e587530eae 0xe4c05481c908e6)) (q (w 0x3e410d8d3503ba 0x2ec027802d0a2e 0xe4c675803d0562 0x13e01e82b1005a) (w 0x364205dc8831b2d 0x288a07cc7570346 0x17b44d989f3137a 0xb4293839303b2))))))) (q (q (q (q (q (q (w 0x37d412441cb807a 0x8041528c4883f7 0xcbc6c842038fc6 0x1f0441a8839054a) (w 0x7ec6fa82030f32 0x384c4c94203916e 0x80c38487010e0a 0x37d42c5835503f6)) (q (w 0x17642f38517116e 0x7640e5863f0c82 0x80e0278bd5005a 0x13f43be81cb10e5) (w 0x81e01685171bea 0x140c10381cb057d 0x2f0a103c2a51bea 0xe4c42b831d043e))) (q (q (w 0x1e2c41c41eb83d6 0x1baa123c8310e3e 0x92638487010f16 0x81c3b6855d115d) (w 0x145c6fa82470492 0x7ea103cbd5005a 0x21dc39842479b1a 0x302c5ea820710ba)) (q (w 0xc6c3f342078a06 0x33bc0f58247040e 0x145c01e82030a5a 0x1c72027c04f005a) (w 0x3e20f5c827060a 0x72c13e40f98532 0x954016851703b2 0x80e02780431406)))) (q (q (q (w 0x21dc19e82eb0bf9 0x81e394885d19e6 0x18ec124c59b1439 0x81c14c82790bb2) (w 0x76428181eb0126 0xb428b80e31406 0x13c12a82030086 0x1e2c3b641eb8396)) (q (w 0x7ac3b287690e1a 0x10c01685170396 0x13c12a820301c6 0x7cc01a831c809f) (w 0x13c372803d03b2 0x245c3db4035805a 0x1efc3a987c10f92 0x156c24e890e83d7))) (q (q (w 0x193c2e281ab0ade 0x1b942978df5007a 0x143c0278269006a 0x1b9428781af005a) (w 0x6be281804f005a 0x209c101cbb50e39 0x1c344ee87a2840f 0x24c0c64265976a)) (q (w 0x9943b480bf0356 0x81c0d782170432 0x9a448d8df5007a 0xd450181eb0a1e) (w 0x13c01686e50a5e 0x1fba0c6c5c50a06 0x13c281818d1492 0x285c24e8628831b))))) (q (q (q (q (w 0x352a0f5c56f035f 0x7ac48d8df502c6 0x764281818d04aa 0x13c372803d0a1e) (w 0x5ea0b1c035005a 0x1c4437a418d9bea 0x21c144828d0562 0x2fbc60742078106)) (q (w 0x37d415d8799190e 0x1f642a787e08433 0x246c0c682070432 0x63648d8df507be) (w 0x6340fdc90503f5 0x2db40f681b4831b 0xac4247804b18de 0x6345ea851f040f))) (q (q (w 0x58c02181ef03d6 0xf41c985030c9e 0xd4016804f0dca 0x147c1038a0282c7) (w 0x6360f7864f17aa 0x1732103cbd31155 0x12d46488207127e 0x11cc0f68543095e)) (q (w 0x4bc0da82230006 0x37d4281848f0096 0x355c0c68163006a 0x7bc1c98c6f16da) (w 0xb402786e5007a 0x69c4a742078c9e 0x88e60587fa8433 0x4e40af85dd06ad)))) (q (q (q (w 0x88c25a8c73095e 0x13e41e280470432 0xa246ab8207014a 0x140c3278c6f16da) (w 0x1b940c681ef02c6 0xb41c9803d009e 0x4e41b881a6808f 0x341c254849d0276)) (q (w 0x87c10e82b10ab6 0x58c1c9864f008e 0x13c372803d03de 0x2ce40854047805a) (w 0x341c5168df50326 0x58c01a828d043e 0x13c372818d03de 0x11c0168393007a))) (q (q (w 0x175c31f410b8a06 0x2941e28c37095e 0x193c0858c6f0512 0x1b940f781d90a06) (w 0x296016803d009e 0x372a085c3931459 0x238c607815d1b82 0x42c0ad80031a96)) (q (w 0x140c158848f025e 0x1b940f781631bea 0xb41c9803d009e 0x88a023c035008e) (w 0x63402380a5096a 0x1b9401e83930a06 0xf40f5802d009e 0x11e016804f0dca)))))) (q (q (q (q (q (w 0x2963f787510fed 0xa6442889dd08fd 0x3144386410b8a4a 0xa64085812f8ea6) (w 0x2946fa8503089e 0xb0c403410b9406 0xcb44e2826b061e 0x1ca43e5810510a2)) (q (w 0x42c3b4883510aa 0xf40e7850f014a 0x58c016804f1bea 0xd4023804304aa) (w 0x209c4a5871c809f 0x13c3ae87bf0fda 0x10c01a8df50a06 0x1efa027c04704aa))) (q (q (w 0x24c09740a58406 0x2f7c5018299014a 0x24c413410b8a06 0x13c085812f8ed2) (w 0x140c023804304aa 0x17644034035806a 0x1b9c23640478c7e 0x13e0e7864f0dca)) (q (w 0xd401e8ce70085 0x29ac31b8c128217 0x37c0bd8d4b17a6 0x42c281837d02f2) (w 0x145c0e588b71266 0x37e01a80b9005a 0x18fc32085d9082d 0x37e01681d901be)))) (q (q (q (w 0x73c0ec8ce7008d 0xb406f8035007a 0x13e157804e808f 0x5e40bd81ab073d) (w 0x17146c9837d1266 0x14bc023804f0172 0x76428180df0dca 0xd401e802d0a1e)) (q (w 0xb5c68d402d8216 0xb42fa8128806b 0x11e08680e8807b 0x37f2027c05902e1) (w 0x1660ee81e5172e 0x37e4178633107d 0x14c00185db0c7d 0x194409a85b681d3))) (q (q (w 0xb8452d832f0c56 0xc4c48d80530006 0xf844878dcd0c82 0xb0c32583bb076e) (w 0x12b407f82e114b6 0xb6c01680e90956 0x42e029891b0006 0xebc554854d0dc9)) (q (w 0x18b407484ab0216 0x246c00182db005a 0xc5a074c0df00a6 0x15dc65d825500b2) (w 0xb8452d82c30c96 0xb6c01684ad01fe 0x42e029891b0006 0xc4c19783750c55))))) (q (q (q (q (w 0x42c46f8e0f089e 0x109c256898301fe 0x37342ed85d90842 0xe8c6c9863f0c82) (w 0xb0c325864701d2 0xb8452d82db005a 0x3a648d80530006 0x42e37285dd10d5)) (q (w 0x1602094c57d0515 0x8f446080a10782 0xb4172862d0252 0x14c48d800305b6) (w 0xebc214863c826b 0x12b425885db076e 0x18b4325831701fe 0x296c16d802d0586))) (q (q (w 0x2aa406f891b05c2 0xc074802f0216 0x16d409a40df80a6 0x37c0ee805904aa) (w 0x296c074802f0216 0x246c029800305c2 0x260c1778dcc80b3 0x383c056805881bf)) (q (w 0x18fc55b8dcc815b 0xdf2074c0531b26 0x191c07484e1025a 0x342074cdfd1306) (w 0xcbc1968dcd0996 0x296c31584331932 0x246c029800305c2 0x16d412a40d180b2)))) (q (q (q (w 0x2b621980d1015a 0x383c227843b0a19 0x260c05680e90b62 0x194402c84b50c8e) (w 0x246c00182db005a 0xce41bb400380a6 0x1664e98190805b 0x22946ae40ad9c72)) (q (w 0x18dc3ee40d18d62 0x2a4c26040e9905e 0x14c2f6896701d2 0x34d41f588f48217) (w 0x1fb2085c0530216 0x1f8a096c7f9089e 0xf40294135889e 0x1e1c56586248273))) (q (q (w 0x246c2d185ed12ce 0x42e08580531366 0x9044df415b9362 0x3400b89ac82bf) (w 0xcf43b641638026 0xac45f441718e1a 0x3c405b417b855a 0x2640228afe831b)) (q (w 0x11cc1678c6a8323 0x1db20c9c03d05c6 0x44c56f41a78c4a 0x72e03184088357) (w 0x1f640a18d430e6d 0x18ac2dd41cf9a62 0x1cf41b187ec83b3 0x80e05c884483d7)))))))) (q (q (q (q (q (w 0x2aa103c8ed0f81 0x244c28c421983e6 0x31415e42238eda 0x18c2c9423d84c2) (w 0x98644d88df088a 0xfba132c3d70b85 0x374474426b8a6a 0x145c37640dd85c6)) (q (w 0x11bc26284ac84f3 0x13bc55c427d807a 0x145c01e83bb18b2 0x30ac3e442a18b56) (w 0x18fc6c785de8553 0xaee01e8650855f 0x31641d742bd8b5e 0x16c41e142bf96aa))) (q (q (w 0x55660b8154858b 0x14a167c0b917a9 0x80e101827b84f6 0x2473383211469) (w 0x254a16dc99f03fa 0x291472f42eb8062 0x26742638323063e 0x28d217fc6bd022e)) (q (w 0xb6c17f4305822e 0xb6c67c830485b7 0x22842118b7485b7 0xf04281800f1162) (w 0x2e43b180450136 0xb3c08786db02f2 0xb3e14c8c8e821f 0x120c17fc1171339)))) (q (q (q (w 0x1522182c2db10fe 0xb162af8561058a 0x12d4182810f0181 0xb1417940c18892) (w 0x30435e410f82b6 0x31944b582548183 0x2e424582f31bea 0xc8a087c27b021e)) (q (w 0x309c04d84450076 0x16b4175810f08b2 0xf413d80c105e6 0xdb423a403b80a6) (w 0xec08b899d0db6 0xdb4029403b8016 0x26b452180528137 0x2f6a060c09b0076))) (q (q (w 0x56c0218a031706 0x95405c809b0916 0x43c4aa8b10821f 0x9542cd82f30532) (w 0x122c6fa8a470b22 0x101c2d6809b0172 0x13ca087c0c104f6 0x145c162c15b0076)) (q (w 0x26c13d8053021e 0x2f6c5c182f2821f 0xbae0ad82550086 0x16541318c5f0025) (w 0x27c6928241050e 0x101c087872105d6 0x9ec24580e90b5a 0x26c05c80c100a6))))) (q (q (q (q (w 0x122465482908183 0x36ac0b181f305f2 0x2e42458df50a2e 0x166c2d6805301d2) (w 0x26c13d82f30b4a 0x26c0ad803b09e6 0x26c16240e98272 0x2e14640410f8272)) (q (w 0x145c5538407135a 0x16b40748897021e 0x26c01d805304f6 0x27c4bf403b8182) (w 0x834139409b8012 0x306324829b0b86 0x3a638182a50fed 0x192414d82650181))) (q (q (w 0x2c6401b8b3a821f 0xeba106cb971746 0x130c1bc427b8772 0x1824405883d098e) (w 0x22dc30380250bda 0x942f68625060e 0x9618388b70c0e 0x32a148c03d1399)) (q (w 0x9ea162cbb70b62 0x11bc13dc3bf176e 0x27fa175c03d10d6 0x258c020430583ee) (w 0xa4c016404180a6 0xf5c10a88dc805b 0x19b423d85c314ae 0xa5c22c84190926)))) (q (q (q (w 0x1054451429390de 0x8ce11989ce861f 0x199c37c84531291 0x2e346568d5d012a) (w 0x1fac16f81290fda 0x7e436785b30fe6 0x346c05c823f0ff2 0x2fec13189088253)) (q (w 0xb5c654821f05fa 0x7e405c87f30912 0x57c5c242df9a36 0x7e43f58323195a) (w 0xc4e05c8d1b0b66 0x247c18981d518e1 0x4a416f856503f2 0xb5433783228627))) (q (w 0x1594189824105fa 0x4a40fc80b90fe6 0x1e7c65482df1a36 0x2ff421c41298172) (w 0xec409487f70fda 0x2e5c05c879f02d2 0x4a428e81f90106 0x16ac0b90f3e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917051),(3,15089733908562725388294),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(17,16949685328359529442341665865445228578),(18,15436013623),(20,1121499123834839191),(22,4722659242686699274265),(23,16309264590),(25,1094477526070321287),(26,1094501715326443695),(28,1094484123408851079),(29,13893034107),(30,1990879),(32,1982578),(33,14966702233),(35,7748434236364347834515),(36,9187573048773214306472),(39,8117405149934361149586),(41,1982587),(42,90068884532268669761585190),(44,106113140916257),(55,9150621010532305518720),(58,53199119357152700186869899),(64,73148498588871348504903814),(68,113259361722383),(77,8486434621845811880075),(81,1597569),(82,510086307918688286936800813088),(83,1035930181091385402),(84,1004398935513636999),(85,136901748514982),(86,12953190433),(91,6899802945829347680396),(92,1581239),(93,564562320288991114303527608456),(94,508942496047554577),(95,1053944574902657067),(96,7301964598893742301910418321448974),(97,7084342435913606955041),(99,113262180548635),(101,4827785482884358052857308278866094),(104,7158160958848662446218),(105,864793943195303969),(107,873798944634888330),(108,1058470170803527855),(110,8966158051953823932563),(111,74962034446311996887785504),(113,1004408282301333551),(115,136352327729185),(116,8633940996796946661425),(118,37887237383846363645360515631344091272),(121,64383048328715367900954771),(124,614076294640013903875803447326),(126,8188272695),(129,1012654900665982928595003260938),(133,16711630971),(135,7301964598893742342447213014294542),(143,16241393782),(145,1121522763334795417),(148,1058472918306521134),(150,113262583226432),(151,113257214238735),(154,102260017848378),(156,1826939),(158,310374242490502703344517289643383903584392),(160,69822624243666292723646496),(162,136354878374010),(169,12483526811),(170,579418808948415062281202778248),(173,12483256440),(174,1116992773615968284),(175,589330490176081319124530413707),(177,8412553066109837049979),(178,8523413698177427431590),(179,66527500755034),(180,1040455772025577647),(184,1116976274834137118),(189,810745251450986526),(190,8486502194534202065096),(192,1121515066753458342),(193,136905439731858),(195,8929264576999940276363),(198,6899802945829683224716),(199,85772108431393),(200,435807790716356108556700885127),(201,1094503366204514451),(202,819738701105192983),(203,83572547919905),(208,105562780344350),(209,1116998272918429726),(211,134154915086366),(213,8597223191922861334681),(215,9187523510829466378409),(217,873790146729820294),(218,873792345753075846),(219,873796743799586950),(220,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,121509860958351),(230,873797843311214726),(231,102265050619931),(232,1040455773703299247),(233,134706416476306),(236,1117021363334725696),(237,1026919682631073959),(239,1117005965339328544),(240,1040455770481967273),(241,122406174417886809864421391),(243,9150620994037550153784),(244,2312459644815663473045342135771150),(245,7600923335263932358715),(246,707149264002883720),(248,1121499123834757255),(250,1053955572166950943),(253,1116998273187889216),(255,12953264273),(256,9150449853955188408377),(257,15704973430),(258,1035927981531652230),(259,837769589873172507),(260,73148646198804354406170654),(261,1116994974384054330),(262,589329282578656980625832394920),(265,71939498937244980926881927),(268,1121523313359118505),(273,136347629576222),(276,62871780292669494613074056),(279,10994736881380184383498),(281,16617155269953007911884985071055224838),(285,36876185511350615042121759),(286,515041091312990820105259696264),(290,1035927979517992976),(291,1117019164311502912),(292,1067415239395909679),(295,8670974130622171545768),(298,1425454),(302,127005875363889),(304,589329282357251016296477802690),(306,4722875438561174822960),(309,2434183813904509724143495172907042),(310,2596450506284257890817111471898639),(311,1071953480082743435),(315,8781708649255476093074),(316,1094503917570711699),(317,4827785481070452747040708296294502),(318,133604958216342),(319,515041091276092816812334497928),(320,9150639016132104618097),(321,297137347494756763937762803746),(328,16309346511),(329,174243349379426390778212711281112549425169),(330,14765662413),(336,1094503917571088522),(340,8634112154473641828406),(343,1099011914909450396),(349,1990894),(350,16309379247),(351,73450914551760238665105602),(354,571996610649963159211478466662),(357,36876591447815424003498039),(359,508963937866752047),(360,11289920815357093109778),(361,73449143448125039587704966),(362,8929264563804256600110),(365,136903090692231),(371,837769598330101906),(372,1094477526070386822),(373,4929214862969491762569798459965542),(374,127008090218646),(375,4464621008333423632416),(376,48362825692795335936196682),(377,12483256432),(380,8781690634856765464745),(382,1026919682966642856),(383,115462613950599),(386,12282355847),(388,837755294678491163),(391,269902968788146322503121567778),(392,95668719190030),(404,120960440549555),(408,133605830910099),(415,15772401710),(417,304567404733485990960005644319),(420,136355683680375),(422,1245217),(429,133603213631627),(434,16309371061),(435,100616656707630),(438,16308986039),(449,80273610948675),(461,14794739153262386675778),(464,1071978770997993614),(467,122059280818311),(469,100059920646177),(470,121509458231453),(474,1468229558448218118),(476,8781650092016235233422),(483,1035941177416278150),(487,100617193595030),(488,136905507029169),(489,9187527997933735002286),(497,1090000316333138090),(500,9187320822446210539534),(503,297137347494716231541116469282),(507,102264984453263),(510,12175328513094859710474),(511,12175328519691929477130),(516,121509860958346),(517,130307833028746),(518,128656686538890),(521,893021),(524,62127574745120),(525,73148424621736776397291639),(526,292764765259038750),(533,71939277558301698171453579),(538,43985767317518),(539,43985767284750),(540,43435675926542),(542,355825057190502431),(543,936862535504150670),(544,127557845319710),(545,136905506963666),(559,584374197137547169209099985036),(561,1103484724587069579),(562,119311039037584),(570,133055135768722),(571,1925327),(572,35737886392351),(578,16376307923),(580,1094503917638443174),(582,8191286724913870004363),(584,927821796849270862),(585,62128581246993),(586,133604958249113),(615,127005875363993),(620,136905507045582),(621,71939277558301698171216011),(622,549489738181591066),(623,549489187821797402),(628,16242262139),(631,999917877820973194),(633,1035949972367917177),(634,105562780344367),(635,70376865292379),(636,113259563843727),(639,414381198463688735),(640,576527830432210975),(643,1071983720074649671),(645,70374918848544),(646,70374650413088),(649,194620672491619),(650,194621209395299),(653,16242229475),(654,16242262243),(655,12886179873),(662,122607828803737),(664,9150639024931485966442),(665,78620383592518),(667,864734563459538959),(670,16711876713),(676,126456320450662),(684,990897481473687585),(691,14161502355),(693,13282196222757367775272),(696,8633724777281293246507),(697,409872651033993247),(700,9150657044280012767398),(704,70730351734178520023285898),(705,486447588594638895),(706,100063545024542),(710,129756399468738),(711,58639654561377445085495434),(713,8523368653385798598790),(715,62128312754193),(716,8117346603139205382289),(719,508950193299922958),(720,32947139713123221101887532),(739,1819521877275213875),(744,102816619552880),(757,1675405039931916340),(759,589328375662890811123247399054),(760,136905506881717),(766,67078330433601),(775,7084031653450363699214),(776,316949224453934733192304394272),(784,12282405011),(790,15705071739),(802,9003074067446503940253),(806,4464621016580431937568),(814,50583440990240),(815,14351864145614343323654),(820,15089887040847405711394),(822,62128312811537),(825,10470252679),(826,3350797),(829,3318037),(833,14499591248083033849922),(834,1117021365884346474),(835,1004405532986228875),(836,133055806300295),(838,3186987),(839,3350827),(841,3350833),(842,3186995),(843,14315123807345938333762),(846,3350845),(848,1933405),(849,15053083661530871676982),(850,14647165200672710262850),(851,3187043),(852,14942313105852063088706),(853,15052993570294320398402),(854,3187015),(855,914297800673083418),(859,3318091),(861,62871558931738411075223692),(862,118761148833927),(863,1040453573807628423),(864,80273610948638),(866,133055806841033),(871,1058448728514674830),(873,1035908187906162790),(879,80273610948720),(880,1116972981198831736),(882,15705358563),(889,1094503917571096746),(893,62127709175822),(908,102816619479187),(912,105565599522849),(917,1116998272919207993),(920,66526359715872),(921,131407344902371),(925,510087820219908679208912601166),(935,70729761325719340385222670),(953,819735405792378934),(955,837749804301860922),(956,864771402066083904),(957,8929296118144344219787),(960,128103306305670),(962,80273610948698),(972,70376663769147),(973,1581089),(974,1117025763998843087),(977,8188248129),(978,1004403330808021039),(979,1094493470600011923),(980,113262583201825),(981,9150657044280013168838),(984,69519950026376870955065394),(985,360331405865246737),(986,1094501715594895495),(1010,4501415426636164587551),(1027,1053945129088696492),(1040,67078129066049),(1056,105565598990369),(1058,12885901430),(1073,43985767317574),(1074,62127709175878),(1075,8523422702080093708430),(1076,1026942225639678146),(1077,127008090243279),(1078,216198623455862801),(1080,4353895526037841174575),(1084,783720353071489158),(1085,8670969627573977489550),(1088,1094503917638443206),(1089,1026940025743884441),(1090,481935193277063182),(1091,576509136184016927),(1092,62870636662092568835793031),(1094,126453501706321),(1095,9664339998),(1096,7084360466806669058079),(1097,43435675492366),(1102,1040456872140914830),(1103,102815948316811),(1104,8412670175645416308881),(1106,100617059246215),(1108,105561371533376),(1109,10469900381),(1110,864776897878794299),(1113,12483256427),(1114,126456051998839),(1115,136354878374007),(1116,761200153763561526),(1118,481917598943272974),(1120,8965991420966902775942),(1122,508942495175229478),(1123,109962371203209),(1124,8523413676186657964167),(1128,1062978716488294539),(1129,8523395679930627276950),(1131,16712007833),(1132,576511335207272479),(1135,127007553347786),(1136,14899863727),(1137,1117005969500332110),(1138,589328374592813001318297878667),(1139,106114617548960),(1140,1040432131183337622),(1141,16712106137),(1143,229),(1144,136347428249630),(1145,136351656632350),(1146,16712098008),(1147,106115422896301),(1150,12550856851),(1151,14899765398),(1152,4464621016580431929376),(1153,1117025761380720704),(1155,136905506963634),(1156,1094504467595583658),(1157,360331405596942367),(1158,8781650092566125289614),(1159,136905507012824),(1160,1056798),(1163,2312459644815663563120083932143647),(1165,15704998011),(1166,1044962120432017583),(1167,1040432130981970062),(1173,58034896359533268515733537),(1175,122060086124691),(1176,481935193277063238),(1177,2031745),(1179,2040037),(1180,126456051982451),(1181,864721918002200606),(1182,14295900304),(1184,1035927975893524519),(1185,66528238559257),(1186,544971293066715168),(1187,698125018559299658),(1192,100616455241779),(1196,486447589735653418),(1197,8633913975194752696334),(1200,1071985919098216587),(1203,16376553667),(1208,78618302996522),(1209,576510785384718368),(1210,508932599234945041),(1211,1117027414004408500),(1212,644071375254192175),(1213,4353683833214512390169),(1214,14765433011),(1217,15704481904),(1218,8670969628123867521163),(1219,66498483964537087903039633),(1222,1076474122610204806),(1223,999917878425231510),(1224,127007486197902),(1226,122059884912775),(1229,122059885191318),(1231,1040455772629557383),(1232,544997684567400496),(1234,8523368653385798639754),(1235,71939720343210412343918790),(1238,837749804301860987),(1241,136905507045596),(1243,71939277553793147855814795),(1244,133603213631638),(1245,553978492321464352),(1248,113255871938590),(1249,1094498968359362743),(1252,1071983718934585510),(1253,1099011915513651410),(1254,15503966415),(1255,15052993573043099418649),(1256,133055471313042),(1257,12953297049),(1258,100615448510576),(1259,3948017612972643049501),(1261,1089992068653564074),(1262,294663884419202946561789394975),(1263,102262097829915),(1264,127007687565462),(1266,1071985919098740941),(1267,14765629613),(1268,70376932401207),(1269,1053892345885933582),(1271,16376479921),(1272,1892559),(1275,128651048616003),(1277,8191286724913870004366),(1281,12886147105),(1283,75264635254961033997729862),(1284,5792971277609987088524),(1285,5903647236803349586055),(1287,15772401871),(1288,544997684231815238),(1289,8191327261707488919698),(1292,12282380441),(1294,508966136822898735),(1295,1012669107979486760398422941730),(1298,414381199000559647),(1299,127007485812883),(1300,62129655578703),(1303,14161469587),(1304,15772475614),(1305,136904701575337),(1306,133054799724679),(1308,4169428061659701960721),(1310,48383880863775),(1311,3948013091778883608607),(1312,544757696995541912651406917772),(1314,128108541313191),(1317,133605830877331),(1320,65289410557456870878118033),(1321,360331405596811281),(1323,4722875449006535221295),(1326,576510785988321309),(1327,549489738181656602),(1330,122055857741895),(1331,126456722931745),(1334,4722659249833927499793),(1335,16711876789),(1336,14899937475),(1337,13758734493),(1339,13318999627365622546498),(1341,1049465170840576134),(1343,4722659247634904244241),(1345,16711876821),(1346,9187505490382368080066),(1347,1998941),(1348,66498742309027761852973196),(1349,122059884716167),(1350,50033685176349),(1351,614089292400864661346956189867),(1354,4538308913684407386126),(1355,837755296490463263),(1356,122060286877767),(1357,1089993170111594694),(1359,1121527164602958025),(1360,1049465722005545110),(1363,1094504467595583690),(1364,16309305557),(1365,999917877821104281),(1369,576510785451450397),(1373,864771402066083873),(1376,133606502326451),(1377,1040453574210011271),(1379,481935743771074586),(1380,133605830910133),(1381,1121521666105114818),(1384,119302380855327),(1385,1040453574210281607),(1387,129205166907531),(1388,9187505488733100589209),(1390,15772385453),(1392,9187519002281566986393),(1393,16712007861),(1394,16711909557),(1396,3947895998188370518033),(1397,1089973926376145066),(1398,7674638247921580048399),(1399,1090000867967975594),(1401,8412557569709195894923),(1402,102816619602074),(1403,7969754636150751019153),(1409,127558852821199),(1413,16376488109),(1415,1117025764200210639),(1417,123616834470152191827386402),(1422,1026942225639629000),(1423,74962366992199753001402566),(1424,116009685147786),(1428,614090199095229369017886130310),(1433,1121523313292009641),(1434,1121523315707928729),(1437,8781677113610308010119),(1442,4722659249284574347289),(1443,122105197422654854925770786),(1444,819754099772031030),(1447,133605831155925),(1455,136354877857822),(1456,67078129066063),(1458,62871485144761566481203340),(1459,990879889489027212),(1461,7637771781922016583734),(1463,12550750355),(1464,116561924391024),(1465,7158178969948368552070),(1466,936862535503716487),(1467,1071971074416189575),(1468,91812442529806),(1470,508963937799643153),(1472,4464643520832861364249),(1477,8486502188486216564870),(1478,127005875363990),(1479,71938244391981243870298246),(1480,71939609680754869359984774),(1481,98967590600816),(1483,127008761307302),(1488,8523422699330777702594),(1489,8523413689381267292294),(1492,1116994972370542650),(1497,11031603344631304355874),(1501,1071984270166843558),(1502,1071983720074961031),(1503,1040453574210429078),(1507,4501523527323087593514),(1508,85769423691809),(1509,136905507037410),(1510,1121521666105172172),(1511,1071985919098724522),(1513,62128313196576),(1514,12886081569),(1516,927843781712404495),(1519,927847080649941007),(1524,98967590600734),(1525,98967590600794),(1526,71939498793112749145948328),(1527,508965587872505870),(1528,100061799694365),(1533,864790096045736000),(1539,1071985919098577069),(1541,13825605713),(1543,1117021362663121002),(1545,136349643128921),(1546,15503966383),(1550,62128581632032),(1551,8670987641421523443850),(1553,1058473471284658342),(1554,129207851794603),(1555,102264246067216),(1556,16712098028),(1559,8781690634856295686279),(1561,6494042137350181625991),(1562,1071953480082710663),(1567,1067475718978773158),(1572,35737886392352),(1579,599232500440079157037668876488),(1582,136905507037415),(1584,134704335896755),(1586,15772401839),(1591,1071953480082833547),(1596,129208119345182),(1597,33853022344527157685223464),(1599,136904097546441),(1601,7158178969947227742342),(1603,136351656632432),(1605,7158178974346951868550),(1606,113261912137782),(1607,62129386946608),(1610,136905439699145),(1612,508942495779250208),(1613,9150625516330956480680),(1615,1035927980054863896),(1616,71939831077705953421156518),(1617,1035927977369919527),(1620,127005875372207),(1621,1117019165250478158),(1622,12282093703),(1623,1035907085977919535),(1626,7516725281),(1629,1695919),(1630,71939794188743396533059756),(1631,932341339932188702),(1632,8191291231260732743815),(1634,71335294344902334478671910),(1638,819740354534367366),(1639,8670992132375961755799),(1642,508965587872505926),(1645,8117382631936224346265),(1647,8412557571359201657000),(1648,136905506963607),(1651,12953444521),(1657,136354877857904),(1659,106114617417873),(1660,133603213631623),(1661,8412557571358731853959),(1666,8596759261228663439377),(1669,16711819465),(1671,128655746220065),(1672,100615447625752),(1674,12885639201),(1675,79168125919262),(1676,12282380435),(1677,127005875388591),(1678,8523422685585472848022),(1681,810742502202212376),(1683,70374918914080),(1684,102816082665619),(1685,1026919682631098536),(1686,14966014030),(1687,927840490828922958),(1689,216198623187427345),(1690,16712098024),(1693,128655343706227),(1696,66498447125093785481150608),(1699,1035926881885814886),(1700,9150620988537844391975),(1701,8590934134),(1702,3947868970543292342289),(1704,508957340729876511),(1707,873792346222944394),(1708,12483256350),(1710,873798942822842502),(1712,70376932302903),(1723,2373324208112046637570627813646370),(1724,837770148085809267),(1726,126456051982426),(1737,16712098012),(1740,13825089566),(1742,297135835857880420980431011864),(1743,102266796204086),(1744,35738154827808),(1747,16711991477),(1748,16712024245),(1751,1053968764628787306),(1753,508942496047685664),(1755,1053968768856678506),(1759,70728875710867016419557407),(1760,481935193209561117),(1761,102816082534539),(1762,292759816852725777),(1763,292759817121161233),(1765,136351656632410),(1770,106115020210320),(1772,102816216883354),(1781,927784408554283055),(1783,1089998115900416169),(1784,128655343706142),(1785,126456051982448),(1786,1572993),(1788,16376479925),(1802,136903694106736),(1803,1117025762320244814),(1804,13825163345),(1807,113262180917326),(1820,10201727009),(1834,73450582469827917707165878),(1837,1121527714358689959),(1838,66800715464475091397607563),(1841,1117019163908300858),(1842,1117012018358452376),(1843,124806851911818),(1846,136355684073591),(1847,1116971880411979792),(1854,136347428741232),(1855,126451824091248),(1857,1089997567486255182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a40fc84a10301 0x2e43cf81290a3a 0xa2417e83230af2 0x7e43f98def05aa) (w 0x1e7c094851d0b66 0xbe461a42d58172 0xd4466f83231906 0x1fcc3f582d50462)) (q (w 0x4a428e85b303f2 0x1e7c68d80b90f3e 0x167c37c42d58172 0x1de404f80950fda) (w 0x5a41d887f9022a 0x20c094851d1192 0x2e43cf82d5123e 0xb5605c879f171a))) (q (q (w 0x27c3bc82e31a35 0x2e43cf82d50142 0x23a46508ac085bf 0x1de461a8c2f0066) (w 0x1e7c2d981f918de 0xce05c82d50252 0x1be43fc8df51a09 0xbe61d8859e8253)) (q (w 0x1e7c1468129123a 0x1be416f87ed0ff2 0xb7c27c80330172 0xbe41df87ec8067) (w 0x1fe4160821f123a 0xa2448f825b0df2 0x1e7c2d981f90066 0x1a44c840338172)))) (q (q (q (w 0xefc04387ec8253 0x2e410f891d0eae 0x16cc0fc80830512 0x4a429b87ec85bf) (w 0xb7c5fd82d70b1e 0x20c48f828904b6 0x7e43f586f90066 0xb5405c879f0b66)) (q (w 0xac401a8bfa8067 0xb5405c879f055a 0x2e43cf8ca90066 0xd62d88bba8067) (w 0x2e408b81150ef1 0xb562e28b0e8253 0x982148c2910081 0x1a5a16bc5b1077e))) (q (q (w 0x10216fc4e309ca 0x21c3df42f99796 0xe3c06c43138dea 0x19643e540d98726) (w 0xc7e32c88348637 0xc8605c8dd515d5 0x2fa192c66d0f95 0x196438243518cb2)) (q (w 0xf44575436390da 0xd444998da906fe 0xda61128df50172 0x2b2c1578733121d) (w 0x364c4b3842902c2 0x2bac15d85ed1852 0x24cc1ac8da911de 0xda41128df50172))))) (q (q (q (q (w 0x1794020416186a2 0xd4632c87e2855f 0xadc1b4c6591725 0x213a15acdf5056a) (w 0xd8c48842b78cb2 0xa340b085f9056a 0x24cc6fa837b13de 0xd8e1bd8df482c3)) (q (w 0x29bc314821f06d1 0x16942d18acb06e3 0xdd605181610a56 0x131c3208b1d1989) (w 0x7940b0893706e2 0xa346fa80b90636 0x74c63f431b86ea 0x102420f8011075e))) (q (q (w 0x96c32085f715de 0x146c18d81d71616 0xadc1b1837509b2 0x5840518a0f1462) (w 0xfcc27f835083af 0x9c41128aef0642 0x17e427082b50112 0x584134863d0c82)) (q (w 0xdd41468df51222 0x75c281803d063e 0x5864998df506f6 0xaac6738da906d1) (w 0x37d4499816104aa 0xda20ebcdf506f6 0x37d40b0825519ce 0xad65658a6e84b7)))) (q (q (q (w 0x17e431e85a30146 0x75c477893304b6 0x2d420f807e8147 0x23442ca864102d6) (w 0x8d42d2828704ce 0x16bc05188e70556 0x37d40b0825503ae 0x352a051cd4b00ff)) (q (w 0xa2a05ac07f0076 0xcc3fa4161932a 0x22440bd416b81c6 0x1d3a0bdc2ad0562) (w 0x1fc28041d78626 0x99e03f89e884b7 0x102143c9090081 0x145c02042ab85ba))) (q (q (w 0xade46080408563 0x10216ec5c50a39 0x171423a43138bba 0xc7e03f850c8637) (w 0x102190c07f1a4d 0x17cc02043518bda 0xda603f861c86c7 0x18621b8c07f0c2d)) (q (w 0x11bc020437580fe 0xde6239804086ef 0x17021c6c5db0081 0x1fc2de439d80fe) (w 0xf0603f85be873f 0x1021e1c07f0a15 0xb9402042e185c2 0xb8e171804085cb)))))) (q (q (q (q (q (w 0x23621b9c07f06e5 0x171448143d180fe 0xf7e2e2877a87b3 0x1021f0c5c512ed) (w 0x26cc02043eb9386 0xfd603f888687e3 0x102207c5c51535 0x220402044159552)) (q (w 0x108e24a8040882f 0x102219c07f09ed 0x1714362443b954e 0x11b62f8804088c3) (w 0x102237cb1f0081 0x1e9c0204473969e 0x11fe2e28c9488eb 0x102241c07f1689))) (q (q (w 0x33e4020448b920e 0x12566148040891f 0x10224bcd350081 0x1714577449d9592) (w 0x12966c980408947 0x10225bc8f50081 0x1fc3cc44c198ba 0x13463798040899b)) (q (w 0x2972136c07f04d9 0x1fc53644eb80fe 0x13de03f8a7e89db 0x106a27cc5c515d5) (w 0x1fc3d2441b8b8a 0x13f603f8ab289f7 0x1e72280c5c51cd9 0x171474145098b8a)))) (q (q (q (w 0x14362e28e168a17 0x10228bc9cb0081 0x26e4020451999c2 0x1be03f806e8a37) (w 0x184228eca4b0081 0x1714344452580fe 0x14a62e28a348a4f 0x37ba040c5c50101)) (q (w 0x17141a4452b8b8a 0xbe01780408693 0x10229bc7b50081 0xd6c02045439caa) (w 0x151603f897286b7 0x315a1f1c5c507c5 0x110c020454d8b8a 0x153e4b380408887))) (q (q (w 0x276a2a8c90f0081 0x122402045578b8a 0xdb61b680408913 0x60a029c5c500a5) (w 0xb4c02041838b8a 0xba6174804085a7 0x13a22aec5c513a1 0x171410444e98b8a)) (q (w 0x61e2e281868413 0x1020e9c5c503a5 0x12402040398072 0xf601e80408093) (w 0x1020c9c1930081 0x1fc13243318662 0xaee15d804084cb 0x102016c07f0059))))) (q (q (q (q (w 0x9e402042a18542 0xafe15f804084f3 0x1022b1c07f1ac1 0xbac02042bd857a) (w 0x9f613e804085d7 0x102149c07f0525 0x1fc52b40dd81ba 0x1fc2e2811e8acb)) (q (w 0x47e1b2804080ff 0x56a020c4d90081 0xf2197cd9f065e 0x22b43f143658a02) (w 0x1d94302820889b3 0x1f4451f87f68413 0x48a2b4c7ef0eae 0x24e40514123966a))) (q (q (w 0x15de2b186d28aeb 0x28a2bec9590f7d 0x15f43e445878692 0x2d9c0ab81728afb) (w 0xe7414183c082af 0xf0630280a28507 0x19122c7c4e10641 0x33543df45918b4e)) (q (w 0x1f3a2cfc7c90f96 0x12d42c745a98866 0x5fe0bf87528b77 0xc822dec3a31cc9) (w 0x1cd425a8bf102fe 0x16fe029858682ff 0x16a2098c1310189 0x2a222d4c7c10996)))) (q (q (q (w 0xea42de807d15ca 0x1f3c21987c08b83 0x170c2e08aca8b87 0x5fc3de87c509c2) (w 0x1c4c0c284b50642 0x2b942168a888b83 0x2b2c26184f10c82 0xc0c0ea8d40885b)) (q (w 0x16f42dd863f07c2 0x1ef43e285c1085a 0x16a4389818502fe 0xdf43dc43038ea6) (w 0xe021d5c1790756 0xd24017438182f2 0x10b649c807e87c3 0x22da2d4c4cd0f81))) (q (q (w 0x2b45ea45c185ae 0x3c00a8aba815b 0x2ee00c80ba8b87 0xba00dc1890035) (w 0x28a0c4c03d141e 0x2e845c845c59ab2 0x1fa2e6c009002a 0x175e1d585d58c0e)) (q (w 0x3145b283ed0955 0x176622483f487db 0x1f143de8acb0691 0x24e22edc0530146) (w 0x2f4a162c605058a 0x134c2bf45dd8756 0xeac3e083210b9e 0x1f242cd85e700a6))))))) (q (q (q (q (q (q (w 0xaa428182dd058a 0x18fc2ee87bf11be 0x108425a83a90f96 0x13c432085a3084e) (w 0x15f2154c5db02fe 0x155c2cd85a3044a 0x140c3e084f10c82 0x2f1a162c5db02fe)) (q (w 0x1f242cd87c7044a 0x31943208c1509f2 0x16f416284f115ca 0xaa402985db02fe) (w 0xeac25a8324858b 0x5fc162819b0dea 0x274433417f8606 0x113c22c87bf0dea))) (q (q (w 0x133449c831f0f96 0xea43e283ab096a 0x5fc3db82a90bb6 0x38c019417f8f82) (w 0xaa608b852881c7 0xb165ea80971575 0xec24d83c1096d 0x140c279876d0eca)) (q (w 0xc0e28189cd0062 0x1e8a0d3c5ff034d 0x69c05c87570076 0x69e24d8377090e) (w 0x228412a85b509b5 0x1d5c3b481a10532 0x12dc03741a191de 0x140c45082d7064b)))) (q (q (q (w 0x1db2213c8ef0d7a 0xf9c12a85511202 0x223c19282d7123e 0x18c1d7831b084e) (w 0x140c3ab840300d2 0x1da408980b91406 0x126c35e86c1034e 0x109e477839101c2)) (q (w 0x1d9c49d83350525 0x1bbc18184470b5a 0x1d5c3a687590ec2 0x1da40898a031a22) (w 0xe4405c81a70342 0x140c213848d04aa 0x38424d86bd0d82 0x228421f41a1894e))) (q (q (w 0x109c0d08293812e 0x1af425386c1034e 0x23bc07083910936 0x228424384848343) (w 0x69e4778391087e 0x181430080490dc1 0x164c0e686d30146 0x69c04b81c901ae)) (q (w 0x1af401d80e10722 0xa12024c8ef0936 0x6d40e480d70582 0xe442da809f1642) (w 0x126c35e80b901c2 0x140c35e8324834f 0x1be46a687f6839b 0x385467942858fa2))))) (q (q (q (q (w 0x157c64742c18146 0x77405f80350607 0x1344224827304e2 0x20c1b681cd05ae) (w 0x13d424d86bd10f2 0x12405c81a704aa 0x140c20785030722 0x12449e81a78936)) (q (w 0xb5c3128500839b 0xec1c880a3039a 0x69c24383770936 0xdb40a941a78a06) (w 0xca20a9c93d0636 0xf0a0a9c153029e 0x1b4035815309c2 0x8940ee831d0162))) (q (q (w 0x11240428dc71a66 0x1af46ae80b909ea 0x3182036c1970722 0x18a4522831d0156) (w 0xcf438486251a16 0x31244c8806d0dd6 0x126c0d080e1032e 0x1b605c84f50226)) (q (w 0x54e3e8860506d9 0x1fdc4ba822d0146 0x1b43fc86f90fea 0x111c4fd85ad04aa) (w 0x1240d3843f1322 0x140c0d0803b0172 0x1b61e0836c8093 0x65e05c87f5050a)))) (q (q (q (w 0x1894731822d0d09 0x77418e835918c2 0x69e6e38d330146 0x73637f87e50ded) (w 0x69c036c70100da 0x35740348067032e 0x16c42d6825509ea 0x2e423383910b6a)) (q (w 0x1b20cbc3f30076 0x1402036c3f30076 0x1f7a0d3c36d0156 0xa166d78605117a) (w 0x2fc647852504d5 0xa141bb83af0792 0x23bc0d684490722 0x1ddc2b98784817f))) (q (q (w 0x7740d380bf080e 0x119c6e38d330146 0x13dc17b83f30076 0x112404280b104ae) (w 0x119c03684ed052e 0x28c2b9815280db 0x119c03687f50fde 0x1b61f9803b0172)) (q (w 0x1f441b6893d081d 0xfcc23387ef0ae6 0x140c0cb84450172 0x126c35e80e10342) (w 0x272417540b18092 0x28a05fc52f030e 0x7341b681831cde 0x2c405f81dd1b8a)))))) (q (q (q (q (q (w 0x119c1c8806d0b26 0x2e45ea83f30076 0x1240cb83b9088a 0x3840d0849b0d7a) (w 0x6a4178406d8a06 0xec23384df039e 0x146441c40b18172 0x20c405186050c02)) (q (w 0x2c20a9c6e50076 0xc6402e815306a6 0x1a4033891f0516 0x65c1c88b8f080e) (w 0x954070849b0d7a 0x1241f9811300da 0x18c6ae40678342 0x1af4070839100ce))) (q (q (w 0x1f7a033c0490936 0x18140d388310fca 0x119c1c880bf0146 0x1b61bb849b0076) (w 0x2c6522862700dd 0x1b405886250a11 0x121c24d86bd0a06 0x228422e837705ba)) (q (w 0x140c0d08391088a 0x101c033809707e6 0x1212033c8ef0092 0x140c207806d83a6) (w 0x18a41c683d28163 0xddc1d7806f0c4a 0x1af428183910162 0x19c2da85b111de)))) (q (q (q (w 0x12424d80e10806 0xe4424d86bd1aba 0x23bc149404981c2 0x126253804880cf) (w 0x2c63aa81850e29 0x1d4c05fc5630ec9 0x54e23b80030092 0x2c844d289c904f5)) (q (w 0x129c24d82610a5e 0x61e28183910b62 0xf9c051862911e1 0x16c4297850304f6) (w 0x156a0cbc39106ee 0x95468b83110606 0x1da40cb8083197e 0xc07083771142))) (q (q (w 0x112423b80490ea6 0x16c4253849b04c2 0x23bc281839102a6 0x29bc4728844832f) (w 0xb742d880030a12 0x86c5d18cbf11de 0x2e5c2aa84ef006e 0x16c40cb82dd0b0a)) (q (w 0x140c02480e102a6 0x54e23b84a70936 0x65e3e087e50f6d 0x2e8c10241a184ce) (w 0x26c4758508834f 0xfcc0d08037034e 0x269c49e8097088e 0x13bc01b8119131a))))) (q (q (q (q (w 0x54c001804908ce 0x11dc16e80e103a6 0x126c253840f0752 0xc05140378a06) (w 0xdc5cb89390137 0xde024847705ba 0x28c0d0c4b7116d 0x6a6189835c834f)) (q (w 0xbac03483e71606 0x16c4130852f088e 0x2e8a034c5030722 0x2404f80610352) (w 0x17c4db406980d2 0x140c0d385b100d2 0xdc23b80030936 0x372a02fc049094e))) (q (q (w 0x12424d8037096e 0xd3c18686f480d3 0x69e64785710536 0x1f2c42a830d147d) (w 0x77401a855f034e 0x52c4c8808312b6 0xfcc24682550342 0x82a0d0c5030fca)) (q (w 0xfcc03341a7896e 0x1a40d387e50342 0xe441bb800308ce 0x11dc0a9803700be) (w 0x17e024849b094e 0x17c22484b70b81 0x126c01b85030722 0x11dc00180a30092)))) (q (q (q (w 0x17435d83ae80bf 0x228404b80670806 0x44471c405d91de 0x15dc3b9401b8036) (w 0x30425c8a7680d3 0x223420c859704ca 0x30641d8809195e 0x1f0c3dd84e514ed)) (q (w 0x124c25e84b9021e 0x3042cb84591472 0x35f412280851be6 0x9540518c9f116a) (w 0x1a401881110b02 0x140c02480e10036 0x54c23b8003094e 0xdc1bb805f030e))) (q (q (w 0x65c1c683548037 0x119c45b86090c4a 0x18940a240c18146 0x1f7c4a3835d071a) (w 0xfcc06088310fca 0xc45ba8cc102aa 0x140c02484670056 0x54c23b80030936)) (q (w 0x6c450805f030e 0x23bc01b83770722 0xc02480e100d2 0xddc02f818708ee) (w 0x158c3ef401b806e 0x128426285ee8057 0x5ca01bc8ef0a06 0xeba024c0791cba)))))))) (q (q (q (q (q (q (q (w 0x23bc441405f91de 0x30647785ee80d3 0x4a00bc8ef002d 0x23bc006401391de) (w 0x3864778aca801b 0x21a2087c8ef1509 0x23bc56c415391de 0x61e477846e82ab)) (q (w 0x22720cbc8ef1675 0x23bc5e641a191de 0x6a64778b1c834f 0x33ea0d6c8ef17d9) (w 0x23bc68e41cd91de 0x9164778d2a840b 0x2bca12bc8ef0835 0x23bc09e426191de))) (q (q (w 0x3b647780ec827b 0x2282132c8ef05f9 0x23bc109426b91de 0x76e47781da8427) (w 0x58a065c8ef0195 0x23bc15f416391de 0x836477820c850b 0x2ea149c8ef0569)) (q (w 0x23bc2e640bb91de 0xa6e01e8c14852f 0x7540e6c1cd0155 0xafe20181a6856b) (w 0xe241c384df1005 0x18cc40142d7827e 0x1f4c1ac82d705d7 0xb5e1388225117a)))) (q (q (q (w 0xe1c3ac87e51005 0x6c17642f18712 0x181c01e42ed90d6 0xe1421e875885fb) (w 0x3841764303870e 0xc4621e87a0861b 0xe241c586310595 0xe241c387e48597)) (q (w 0xe1c1c2843c8633 0x18dc18c43258ffe 0xe1443843198eb2 0xca640486090716) (w 0x19421a9ca111031 0x16c4194435d85fa 0x140c32883030ffe 0xe1443243298f42))) (q (q (w 0xe263ff8811070e 0x18dc40143298652 0xee665d8328875f 0x27da1a9c10b06a5) (w 0x14e443185b9057a 0xca41c58387070a 0x202416583b90ffe 0xe143e983531022)) (q (w 0xaf640888090716 0x20c2dc86cf13ed 0x14fc21c886303ba 0xe2c1c383850a72) (w 0x1ffc40888090652 0x2032165c2bd0772 0x14cc36742eb85d6 0xee43ff8329070e))))) (q (q (q (q (w 0xe2c29f81dd057a 0xb2c1758809070a 0xaf409c8a30857b 0x76c2bc42cb89d2) (w 0x130424e8c0703c2 0x76e15885b3047e 0xca40ed83af0fa5 0x28c15e82cb05d6)) (q (w 0x20242d9835c83c3 0x78619481e10c12 0x12da15ec8650ffd 0x45c17442cb896a) (w 0x7841b687ba85d3 0xbac18c87d285d7 0xf0440442eb9006 0x13a218cc13905d6))) (q (q (w 0x1ffc18882eb18ca 0x1d641c383850076 0x28c18c81e10f76 0xc4617588090c0a) (w 0x237a178c2f10fa5 0x157218cc2ed02a6 0xbac17689e111fa 0x1ffc0f087bb0622)) (q (w 0x1192194c2f10606 0xf8c223842b012e 0xbb41df8503080e 0x90c18885ab05d6) (w 0x1eec08b81150706 0x1ffc178826903c2 0x2042178c3290606 0x10ac2af8449059e)))) (q (q (q (w 0xefc2818b030706 0x9a405c87e9022a 0x7843dd899f0b62 0xbac17882dd0622) (w 0x1fa414c82d68607 0x20440f087bb0172 0xc4440681a10106 0x1d6419282f10606)) (q (w 0xaf615e881085af 0x5a41c38385077e 0x1eec175857b05ba 0xc4416b87a103c2) (w 0xbae7338aa082d3 0x20c04f84390ffd 0xe1c1c28241123e 0xd204fc1e10f76))) (q (q (w 0xaf40fc8b9705d6 0x1eec1c38385013e 0xc4416b87a103c2 0xe2201ac169101a) (w 0x7843dd80350076 0xad40f88244806b 0x19402d8a08813f 0x1ee4302816a80b7)) (q (w 0x40a032c2fd007a 0xb4a080c0350202 0x30ca081c053091e 0x17443f14169855a) (w 0x78609c865082d7 0x168c2c5841500bd 0x40e47e8102855b 0xad6112812f04e9)))))) (q (q (q (q (q (w 0x12b415ec3790369 0xe8c0348d57074e 0x14c612833085a7 0x30450942d78272) (w 0x328c15a85ad0036 0x8fc12a81170062 0x14c16982a1074a 0xb5c0da83bd0272)) (q (w 0x65a018c8130486 0xad413a85ad0106 0xb5c0da8031044a 0x8fc12a8ca31026) (w 0x40c12180530542 0xbc32040318486 0x204c0188053055a 0x30609c8a0e8063))) (q (q (w 0x11c407940318062 0x40e00c85c281e7 0x2efa0ccc1990925 0xf447f805f050a) (w 0x12b456182bc847f 0x61a142c03d11fe 0x241e282a105f2 0x7bc12241878562)) (q (w 0x7be2d58a8f197a 0x77a150c3a3151d 0x2f4c47141df86e2 0x4cc0bc81df190e) (w 0x157c15082450442 0x36c2f381ef0912 0x147415785170556 0x16f425a83790662)))) (q (q (q (w 0x10140208285036a 0x2f3c2d1843b0802 0x23fc20a823f0746 0x61c2d582b1007a) (w 0x36e01e8a308083 0x273a099c10b0145 0xd4418883b0a8a 0x6d45e9884e836b)) (q (w 0x10c00e8725000e 0x9841ab82311916 0x1e244058d4706b2 0x290200ec03515ea) (w 0x38426184f100f2 0x23f4369821b0c52 0x202c29681f10156 0x1f7c3a1801d15ea))) (q (q (w 0x52c0a18149028e 0x2e43b2883114ce 0x7609f85011272 0x2754029835b05e5) (w 0x1e602982f30a36 0x26120dac03106a9 0x3044c141df84d6 0x168c20a82968183)) (q (w 0x16ac0ed82870562 0x3fc1c68b8a83b7 0x4e432583170c7e 0x1e465182c30f96) (w 0x76c0f085af04aa 0xc403c8813036e 0x3040da82e5005e 0x1ca20edc0531306))))) (q (q (q (q (w 0x544651819d1702 0x31941ac837d04aa 0x1ec20a8c7690f96 0x21740da82c300f2) (w 0x2a2c0b0419d894a 0x242d78c1f0626 0x5440ce87f882c3 0x1e432584a510ba)) (q (w 0x58400482e5005e 0xc406081b503b6 0x61c09c898300a6 0xc64c1805303b6) (w 0xbc2528c870145 0x10c429b80798062 0x3044e688268183 0xefc3d540c1807a))) (q (q (w 0x22ac0c7832082a3 0x63e6f980a282c3 0x28a0cec2e31a31 0xc417941b59cfa) (w 0x12920edc0a30063 0x11a0f7c32109c2 0xd4003404786f2 0x7c601a86a4800f)) (q (w 0x1aa2110c0350735 0xd434b423f806a 0xa1601a86aa84c3 0x197a143c0350d05) (w 0xd40f14297806a 0xa8601a85a083c7 0x3672155c035139d 0xd416f42ad806a)))) (q (q (q (w 0xd601a8232855f 0x5e45e4837d0ff1 0x8cc16581ee8467 0x12d41c081ee8467) (w 0xf450942b5896e 0x2dbc1c6823313a6 0x87c5c9826511ee 0x12d423686250c52)) (q (w 0x2e415a879b03de 0x76e6f981da8467 0x2e40518233190d 0x146c64342338062) (w 0x63a132c0310146 0x1fe201cc0c10072 0xdb40c740c1996a 0x234a0c7c03105da))) (q (q (w 0x28c01e8c8705c2 0x63c01883c7096e 0xb020c7c03d0962 0x12c4018818f0776) (w 0xf42588039007a 0x7bc13240318062 0x8cc0608031096a 0xa441b681da8063)) (q (w 0xc601882e900f2 0x38a01cc1590611 0xf42a140798172 0x32e28180ca81c7) (w 0x9ea0acc5af02bd 0x1394155415f8b62 0x1bda0c7ca3d0786 0x140405141db88b2))))))) (q (q (q (q (q (q (w 0x8ce13383aa83df 0x65a132cdf10145 0x9ca050c0a10b6a 0x28a0cbcc8f0a6a) (w 0x8fc365427b8c02 0xd9405142918ad6 0x13942e48a5e856b 0x8842e382d10292)) (q (w 0x19e433d8695052e 0x33c24080ef0cee 0x49c09283db003e 0xda418a82f5030a) (w 0x12fc082897b1286 0x13942718c7a819f 0x312419082530422 0xfd41b983d505f6))) (q (q (w 0x1da40c28127024a 0x3be05c87f9097e 0x2aea082c0991255 0x5e4064888900e6) (w 0x2f54082851f1406 0x26b406c862c820b 0x49603280a281b3 0x952093c5031381)) (q (w 0x98c3504185971a 0xb0c56b82088423 0xc746bc81c90ab6 0x87c08a81170952) (w 0x193c5f483cf042e 0x31220e4c75b007a 0x25f45728a1902e2 0x2e43ab828d0392)))) (q (q (q (w 0x1cbc108863f0bce 0x49c270875f09ce 0x5c62c280a2824f 0x49e09c803d024e) (w 0x72657284f10525 0x193425a855f0881 0xfba104cbd3191e 0x31245e982f707ae)) (q (w 0x2a7c08742119b42 0x3664104410f85ba 0x85e281875d0ed2 0x5c63ab80b902e1) (w 0x85e09c803d042e 0x1d920b8c1710079 0x28c30285851952 0xf43b4829904aa))) (q (q (w 0x4e4093821702e2 0x5c610f81ae824f 0x399a0d7c1f91af1 0x13ac067415982b2) (w 0x7e416e8164842f 0xf428586070f7e 0x72c32041658a06 0x30fc48f85950397)) (q (w 0x7e4281864f046a 0x2e340b88158843f 0x5940e8821f1952 0x14343df80b903f2) (w 0x140c01e850b0c0e 0x35e434380d682b3 0x35e0ea803d0646 0x56609c81590145))))) (q (q (q (q (w 0x120c1b0802d038d 0x1efc27d877f103e 0x1c743eb84cd0c0e 0x95401e8d2d0086) (w 0xff2016c50302b2 0x289426f8a3f09ca 0x1adc0f1846b059a 0x1dfc045826d005a)) (q (w 0x133430387bf09f6 0x49c69687d7018e 0x56412a803d0272 0x7246bc402d8a06) (w 0x9cc6d081dd03d6 0x2e427d802d1bd6 0x1334303850d0f7e 0x34b4400803d0fae))) (q (q (w 0xb6281815904aa 0x5960ac825507d2 0x5942818deb09f5 0x1cea0b2c15904aa) (w 0x2ac47e81fd03e6 0x8f20b8c02d0a06 0xf7c54f88c70b1a 0x193c03a82631bb2)) (q (w 0xb42818801007a 0x1d60ac8043034a 0x814231849f0c49 0x7f40f9849100ea) (w 0x2e401680ab11fa 0x140c0b280890106 0xb60b8815904aa 0xb403ac50b0145)))) (q (q (q (w 0xb62818139007a 0xb428685fd1055 0x95409c803d09f6 0x1efa016c50302b2) (w 0xf4016808984ce 0x602016c1390a06 0x28a0accd79093e 0x51c14b41658272)) (q (w 0x2b74539810e82e3 0x2cca087c03d0c9e 0x7245c941818432 0x39fc0b0810f0302) (w 0xf42ff881310ba 0x59408d832109c2 0x1c208dc02d17a6 0xfc05980af053a))) (q (q (w 0x98433a86ad076a 0x10dc2a2818f07f6 0x114404384fd1126 0xf4302802d024e) (w 0x12e40b280b900ca 0x28a201fc11b097a 0xa8c14f856b0542 0xe7412c821080e3)) (q (w 0x140388da1191e 0xa1c35686c9076a 0x22142a283c304c2 0x113c25e84b9086e) (w 0x24c4150839c800b 0x6ec2b58c8e80e3 0x1ab436483b500e2 0x12e427282af050e)))))) (q (q (q (q (q (w 0x14048844f097a 0x21e22783c300e3 0xb1c057c0eb01a9 0xd414b866908d6) (w 0xf0c27282af0556 0xa240fc8789003a 0x21c14682a3053e 0x24c046809104aa)) (q (w 0x193c22780050106 0x7625e85ff0c0a 0x47468d82c301a9 0x7e4144828d1892) (w 0xd414b846b109e 0x20c049808d04aa 0x10dc25e82af09ca 0x21c0a48170810f))) (q (q (w 0x12f415786ad076a 0x17ac16185d2810f 0x312412a83351a36 0x120c11740b384e6) (w 0x9541478275168e 0x213c059828d1952 0x221401384d30a26 0x40488437086a)) (q (w 0x181409c864f010e 0x2e4032801d0bfe 0xf4093802d02ca 0xabc34686a7047e) (w 0x12f427282210db2 0x743c7811b0972 0x59405c80650236 0xf0c01e8127005a)))) (q (q (q (w 0x8e41a787e28003 0x93c2d28595044a 0x217442a8a3314de 0x2b1c26e85cb07e6) (w 0x12d42ff864f14be 0x7400085051cfe 0x59408d80b900ca 0xf409c8127005a)) (q (w 0x9d415340278a06 0x6f419a822f1892 0x7c21c83f90382 0xdac17d81210042) (w 0x7e624837304a6 0xa345a38ca904a9 0x9c40b582548043 0x71c0108da1049a))) (q (q (w 0x24400f83350672 0x51c0a18101000e 0x39fc013814b0292 0x2e4032801d007e) (w 0x8fc01e812702ca 0x1a4c34784bd0972 0x422582ab0d3a 0x743c7811b005a)) (q (w 0x49c05c80650236 0x601e8165005a 0x17c53984fd0e69 0x15bc53785f71692) (w 0x113c31286290ada 0x24e401681270f96 0x40bf87bd0692 0x601e81650c0e))))) (q (q (q (q (w 0x287425c84bd0541 0x762278bd30786 0x8d448f81cb0945 0x15ec2d2801d04aa) (w 0x7e406b401d8496 0x10dc2838c8e803f 0x7c12a80930532 0x49c327801d05ba)) (q (w 0x18144188079100a 0x59430380010f82 0xb42278503007a 0x2e341678254803b) (w 0x29bc571849f0abe 0xb4227801d17d6 0x181c3e0818100f2 0x441c86051062))) (q (q (w 0x20d401e81650bfe 0x2ac0ac40018002 0x7601e81f9171a 0x14840168a2918f5) (w 0x6fc0e183970a46 0x41cc8395038a 0x7600e80428003 0xf0c69184e1021d)) (q (w 0x113c27e870b0392 0xb4000871b0e3e 0x740c08729024e 0xf04392401d8002) (w 0x12bc5178182803f 0x229446b84cb14f6 0x7400f80430226 0x409c8503007a)))) (q (q (q (w 0x27ac70c8436803b 0x7409c82b4803f 0x860898043171a 0x8438f84330e59) (w 0x6000803d003a 0x1cd4537810f1691 0x1f043de84e109ce 0x181c0bf89391466)) (q (w 0x5941e1803d0692 0x43e5401d8002 0x99c016801d089e 0xd5a000c139007a) (w 0x5e41be82d901a6 0x1f405d400b8016 0x2f5402580f1016e 0x2c1be82450a3e))) (q (q (w 0x40bc8b6f1a52 0x644006400b8086 0x2f5455d817b0152 0x3602181790a3e) (w 0x282a00ec17906fa 0x147c55d80f50222 0x5e400e80ad06fa 0x147a005c00b0002)) (q (w 0x5e40058dc306fa 0x162005c0430002 0x760bc837f0566 0x2d82010c0450275) (w 0x4e401e80d10b0a 0x1ea45ea80c102f6 0x42818043003a 0x18145b040278eb6))))))))) (q (q (q (q (q (q (q (q (w 0x99c3a981f90eca 0x9c02d80950516 0x3d409c803d0c9e 0x2f54060851f02f6) (w 0x140c021801d0f52 0x62c09240278002 0x10c00e8139004e 0x2d8406040278002)) (q (w 0x4e40c58065005b 0x140c021801d0f52 0x4e4016403f8002 0x1614000801d0f52) (w 0xfc021875b01a2 0x2ea016c503007a 0x1ec03e81ad0096 0x2f5428f81790c9e))) (q (q (w 0x74016800d004e 0xeb201ec0010086 0x43409e803f809a 0x55c5ea80f1004e) (w 0x640bc800b007a 0x7428f802d001a 0x17a005c0010086 0x1564212804d01ee)) (q (w 0x9bc08280c302da 0x540088073012a 0x147c5ea80270016 0x40bc864f003a) (w 0x2a5c3aa400b8086 0x2c1a68000801b 0x29ba005ca710003 0xdc176401d8996)))) (q (q (q (w 0x3f41d540278342 0xde0008a30805b 0x28a01ece630145 0x36c0014043804a) (w 0x4440108bd480b3 0x863cd8179069a 0x1f40bc8cad0189 0x28a02dcbd50a3e)) (q (w 0x180c4bc8a6700b2 0x4293805b0756 0x33414684cb01ce 0x114062809904aa) (w 0x3c034807d02f2 0x843cd8bd50a3e 0xa52022c79b1406 0x3c02cc06902a6))) (q (q (w 0x1e6c5018021008a 0x32410e80508043 0x266c02f4045818a 0x12da028c00111fe) (w 0x180c30380e70996 0x343a02dc79b1406 0x11241d88931006e 0x841e38d150f52)) (q (w 0x12ca032c79b07ba 0x403740798002 0x1e6c02c8a02810f 0x2560008aaa80b3) (w 0x2541d5805b0145 0x1e6c08180591406 0x44c13e405980ca 0x28c30486050756))))) (q (q (q (q (w 0x9ac03482ed14ce 0x280c5ea810308b6 0x12aa02cc0590f36 0xde4256401b8036) (w 0x299c13d80e680b7 0xfc11440658f36 0x2f5428f8a0302f2 0x43402d403f8206)) (q (w 0x4017803f1576 0x1e6c50184cb0042 0x147c23f83ac807f 0x16e01f879b0206) (w 0x25604081130bad 0x5f41d1804d0176 0x84000803f00b6 0x280c2658bd50a3e))) (q (q (w 0x25201fc79b02f2 0x153202dc0210002 0x3c44978b8b14a2 0x84000805b021a) (w 0x280c2658bd50a3e 0x3944c3405b8f36 0x3c449784ad00be 0x281a04ac001021a)) (q (w 0x12b425881d30762 0x13a04cc6050002 0x343c28880990256 0x25455d89850452) (w 0x84000805b08fe 0x299c0818bd50a3e 0x5e401f8a030996 0x12dc02c80650f36)))) (q (q (q (w 0x1943cd8a030996 0x4340bc8136807f 0x17fc051405b81e2 0xbc02d84cb01ce) (w 0x1e6c02f841f0632 0x401f892f0032 0x1962648a5080b7 0x160c12a80dd0059)) (q (w 0x10341fc842f0b36 0x345400882791a1e 0x345407384330f52 0x5bc2658a271082) (w 0x17c02d807d012a 0x1643cd817900ca 0xfc497810d0032 0x1e6c5ea80f10002))) (q (q (w 0x39a016c79b0a3e 0x8ca02dc79b0866 0xbc02d86290356 0xbb43cd8d150002) (w 0x4570405b807e 0xb40bc804e80cb 0x13e02d879b0a3e 0x4c02f826308bd)) (q (w 0x314064804b009a 0x3d407b855907ee 0x2aec039805b009e 0x4538851f17aa) (w 0x164010879b02f2 0xfdc098404d805a 0x147c0bc855902ee 0x10cc017404f97aa)))))) (q (q (q (q (q (w 0x16402781a90632 0x40c68a84c9007e 0x2aec03984cb01ce 0x2f5428f8021005a) (w 0x1e6c501879b009a 0x11a016c79b0e42 0x2aec15b814d01e2 0x147c501802d0042)) (q (w 0x156201fc79b0206 0x1ac1628047805e 0x1cc0a780110042 0x147c0168bd5007e) (w 0x3d40b640118f36 0x3dc1358046809b 0x4c02580c501da 0x134081823700c2))) (q (q (w 0xfc0a78bd500e6 0xb43cd8a030a3e 0xedc02f404782f2 0x12401780f700ba) (w 0x44031817302da 0xfc0a78073008e 0x147c501802d02f2 0x463cd810317aa)) (q (w 0x1ec0c6889f1575 0x280c016802102f2 0xfe3cd8bd50a3e 0x2bda023c3590059) (w 0x53c02340498226 0x11e016879b0a3e 0x5e41f280490465 0x443cd8bd51406)))) (q (q (q (w 0x17c21285588093 0x31407680f70092 0x11c121806109d2 0x53c02680130096) (w 0x147c501802d02f2 0x443cd810317aa 0x12c0f64011807e 0x2aec0a6804d002e)) (q (w 0xb401081790022 0x1e6c5ea851f1406 0xb640794011807e 0x2944025805f002e) (w 0x2ec0a6810d01e2 0x1cc03e8abb00d2 0x2f54081803f0022 0x1e6c0bc8a030a3e))) (q (q (w 0xfc2008c02d0042 0xfb402240138b46 0x118401740218002 0x1094000826b00be) (w 0xfe3368702805b 0x26c303829b1b6d 0xfc2022c0b90f92 0x138422488df0842)) (q (w 0x32c16e8321063e 0xbb418684b50986 0x11405c8011101e 0x36dc0f080a2808b) (w 0x28a022c0b9008a 0x2e402285b11b6e 0xb2c5e940458006 0x215402288250022))))) (q (q (q (q (w 0x28c05c87c90c0e 0x303c05140458006 0x11600180b9008a 0x952023c4e90781) (w 0x174412a40498462 0x13e1b08da0809b 0x326a02cc55f059d 0x1c363405b8a56)) (q (w 0x463240078a2a 0x18621987e680bb 0x1f6203dc1b3172d 0x1434051406180c2) (w 0x2e34667891e812b 0x16c02e82dc8133 0x9c4128821080b7 0x113c14c8a1d191e))) (q (q (w 0x28c2ff8e7d0f2e 0x14bc02d82550126 0x14c2c38053012a 0x2df41e683ee80b7) (w 0x2f4624836106be 0x1c24152845314a6 0x19b438440958f2e 0x27404c40a9896a)) (q (w 0xa0c27182a08133 0xa6418f84570642 0x26442038e66813b 0xd7c0a040ad8342) (w 0x9c46248227013a 0x95414c80ad0106 0xb742bd80a90132 0x206c1768509096a)))) (q (q (q (w 0x17fc73e87971072 0x16e030805b0a5e 0x1fa030c0ad0a11 0x16e00885bf00b6) (w 0x1fa04cc083004d 0x61202dc05b07b2 0x1060208855122e 0x1ca419e80ef01fe)) (q (w 0x20d43f1805b0a5e 0x2b642e8603190e 0x180c05681130081 0x1f8c413852f190e) (w 0x28c02d885d106a 0x460a404185e6 0x2404059c255015b 0x2de3eb87e7089e))) (q (q (w 0x2f62278211191d 0xd7c05e8b130d45 0xc1c297814106c2 0x21243cb881b1056) (w 0x193412e82548183 0x2dc060844f1202 0x71c271823e8187 0x115c309833b0642)) (q (w 0x9544808c9908aa 0x5041b0835f015a 0x30c3bf881f1002 0x1aa05bc0b70182) (w 0xfcc039824112c2 0xde43f286e104ee 0xac40c380e308ce 0x2a64498406b8b66))))))) (q (q (q (q (q (q (w 0x57403588590476 0xf441fa84e7096a 0x954000820b0c96 0x14bc3e7809513ba) (w 0x1ae10588e3089e 0x19341b98a1f0509 0x138c27286130976 0x1f0c3b883d107ea)) (q (w 0x82c227806b0c06 0x2f4a035c0b711c6 0x240412a84cf1826 0x207441c8dcb1c32) (w 0xdc48d406b80d6 0x16c020806b0146 0x1ae0a882ec8083 0x102011c0231931))) (q (q (w 0x16c4035404193e2 0x245c06d87f680d7 0x1fbc29783070066 0x16c3f681fb0fa2) (w 0x176422240738082 0xac43fb81e90106 0xbb41df806b096a 0xcc18385b10a5e)) (q (w 0x1f443f7805b0002 0x1040fd80730082 0x17412a40418022 0x1ae000865080b7) (w 0x13e14c804f0179 0x1ce29085231451 0x256029804103dd 0x26846478259061d)))) (q (q (q (w 0x158419b833b06de 0xf6020803c816f 0x52c41c827b1061 0x1f5a05ec041007a) (w 0x26b2060c03b1aa2 0x2ddc0ef84c908ea 0xbc1d6802d0b5a 0xb600084231236)) (q (w 0x1ddc07889870175 0x1f5c2d6821303be 0x16640b1804b183a 0x108c0cd802d19b6) (w 0x33c0cc8715184e 0x25406087b70402 0xe448d864b027e 0x277c3ba87db0faa))) (q (q (w 0x56c0e787d909ae 0xcfa016c001017a 0xcbc4dd40398686 0x31c01c88348097) (w 0x18dc1a2804b0076 0x405e891b005a 0x408b84f2805b 0xae01587b68097)) (q (w 0xa6462480b71b41 0x1f8c6328255016f 0x1f7c3f387750fb6 0x2ee00088b31236) (w 0x4135890d00bd 0x10405d803c817b 0xa640498196807b 0x2ee415885d0146))))) (q (q (q (q (w 0x113c05d830504a9 0x20ac42e885300de 0x84c05440bb8002 0x1902054c85d1036) (w 0x1c241358b750816 0x2a42d6885915d2 0x28452f825509c2 0x1af408b846706ee)) (q (w 0x206c037800905fe 0x51405d80011072 0xf401680950082 0x418284f280df) (w 0xa6422785248153 0x2a412a40bb99e6 0x1040518cab0176 0x2a6020814500de))) (q (q (w 0x112444686af16e9 0x28423382551202 0x33cc279804b05fe 0x180441880010c02) (w 0xb403780410146 0xb602081450152 0x387c48d803905e5 0xbca01cc0010076)) (q (w 0xdd423e835f1aee 0x31240b38369128a 0x20b43c1815b0c96 0xe46cf832f0c6e) (w 0xf401680410a92 0x263c02f402d812a 0xb4123403980d2 0x17a016c0110082)))) (q (q (q (w 0x24c437e403d8bee 0x323c15280e90dfe 0x42af840f0762 0x10601686250bee) (w 0x7d2025c6070f45 0x302c01b86290082 0x99c0bf4041805a 0x302c568804080df)) (q (w 0x25653781ae8083 0x28626c83ad0c81 0x31ec054c4e314bd 0x36841a5820f0b96) (w 0x169424180a106e6 0x1ca4225844d0496 0x277c41387e31726 0x2ee70c802d0216))) (q (q (w 0xcd433482ab0139 0x92c14c8c490672 0x207c3bf8d2f0e3a 0x14bc306844f08aa) (w 0x15ec12a8e190ade 0x2ec051409d805a 0x15bc2b6810b013a 0x172c51f409d805a)) (q (w 0x1f8c42a83f90ae6 0x152c6bc40c1904e 0x98c32285f7081e 0x368404181eb04fe) (w 0x34bc412822d04e2 0x112422782990fae 0x1e0404e82550ada 0x1942b7809515a6)))))) (q (q (q (q (q (w 0x1041338c8d14de 0x40168a710216 0x30c06080a28187 0x19404a8255013a) (w 0x38641338c8d14de 0x40168a710216 0x168c2c7863a80cb 0x113c5b880a30182)) (q (w 0x2bb413840959c32 0x209435f822d0f02 0x34bc3108a310aba 0x1cf42c8807d0572) (w 0x1f5c6f580e1151a 0x42c70c80951002 0x12d42b7856d0892 0x95426584c30c3e))) (q (q (w 0x104000802d015a 0xb4085806f00ca 0x2ec060404180ca 0x10431440659c32) (w 0x25441a5407d805a 0x168c61180a10942 0x2dc403280c11172 0x42c40989df0fc6)) (q (w 0xb457183070a5e 0x11a405440659c32 0x36841b08669050a 0x1c7464c8339066a) (w 0x207c3eb877f018e 0x113c22a84570532 0x25403280a2812b 0x954016810b1c32)))) (q (q (q (w 0x131c2618041015a 0x1bc016807d0996 0x106016810b00fa 0xec4032ca83081d) (w 0x1f60008093086e 0x14f403e82cf104d 0x2b4453781af04aa 0x42c02587ca80fb)) (q (w 0x99c3db404b805a 0x2761338206812b 0x2c4c23582cd015d 0xabc1428035052e) (w 0x2441e1807109ca 0x12f400284b9011a 0xf2c56e859e800b 0x138427184e5055a))) (q (q (w 0x1c4c00e825707a2 0x18343038771000a 0xc7c051856f0a5e 0x99c3e0401d80e6) (w 0x42c04a809d003a 0x1f4025862900fa 0x42c044802d0082 0x1bc016804100fa)) (q (w 0xb4020807d0216 0xd61518c48803b 0x1292020c1350fad 0xcac01a404b805e) (w 0xb400e804a806b 0x1be02387de803b 0x1c608583c10fbd 0x181473f8789009d))))) (q (q (q (q (w 0x183402d804f8146 0x1332039c0710216 0x1c603880730a16 0xab41e483c700c9) (w 0x13945e984b5000a 0x113c1fc84ff09c6 0x39fc6d7883b0f12 0x40a5860d0c0a)) (q (w 0xb4085806f0146 0xb4085830500ea 0x209c2858820800b 0x1bc0028255009e) (w 0x74085860d00e2 0xf044184005805a 0xb400e810b000a 0x4c07084b6800b))) (q (q (w 0x14025802c8027 0x10dc1d981f0800b 0x13e37d83ff0d6a 0x15d2032c02f0025) (w 0x1400e802d0216 0x18a2002c02d0096 0x169c697401d898e 0x462037cda90c82)) (q (w 0x6447f8a710996 0x105a038c001001e 0xec41cf85310abe 0x24c485859b110a) (w 0x372c60a82550c82 0x321c000844f0172 0x12c05c88e307c2 0x28c518800280e7)))) (q (q (q (w 0x1ce2ea800100e6 0x75a03ac0b91919 0x405c8c6519ee 0x24c518874e80fb) (w 0x139c39a807d04aa 0x1f043df807507a2 0x1ce00080b900e6 0x1d613a8347062d)) (q (w 0x57a03dc1b900f5 0xe8429782ed0986 0x1ca03ec0010b62 0x1ea039c001139a) (w 0x1ca03dc10d0222 0x18d402240738022 0x1cc05c85748113 0x122c1bc82e6811b))) (q (q (w 0x2e42d440918886 0x27608f8090812b 0x1f1c04a8605116e 0x10c03986e50172) (w 0x3194044c08900e6 0x1cc02140958002 0x1e0d880068087 0x12da050c87b0179)) (q (w 0x28c45b80130b76 0x2e402187bd011a 0xc7a009c0730112 0x3864049843714ca) (w 0x1a021c001103a 0x23629d82750456 0x20c04280a1184d 0x9f402185ad011a)))))))) (q (q (q (q (q (q (w 0x56c0ca89410ac2 0x42447f854905e6 0x192c2bd80ff020e 0x95400986370c62) (w 0x2e40398089012a 0xb2400340438002 0xc5c29d808f0116 0x56c4a0856100ea)) (q (w 0x2e4021854905e6 0x25412a80890af6 0x18dc318864b00e6 0x2e40098d9f0026) (w 0x2e401580078022 0x174001401380e6 0x401c402b8026 0x17c1db80690036))) (q (q (w 0xccc10b401b8002 0x1dd43ed87151752 0x105400d40398fce 0x14ec28785ad13ca) (w 0x14c3ec80390037 0x9540f2810b0faa 0x135402740398fbe 0x1bec23d841100ae)) (q (w 0x2f6460e8bd304ea 0x15ec01c87d70082 0x1f8c2b080a70fb6 0x794009810b0fce) (w 0x2e43db802b04aa 0xc03980070fbe 0x274c05840138026 0x1e0038013001a)))) (q (q (q (w 0x363e08dbf0f7d 0x23c2009c4e904cd 0x37c400380a30096 0x238412a402b800e) (w 0x130447840398002 0x1712020c007004a 0x1062ea8041000e 0x10e00388f104ca)) (q (w 0x24437289f10055 0x10c02080b9023e 0x4255402b8baa 0x10e00088fe8083) (w 0x284a027c001081d 0x404040578002 0x6000812280bb 0x952034c1b91651))) (q (q (w 0x9a42db407383ee 0x2061348b9080eb 0x952044c2691745 0x9a4106408b9a52) (w 0x23e1348806811b 0x2048cb7304a9 0x5a412a400184d2 0x28606c8254812b)) (q (w 0x15b401ec03d0c49 0x2e40158752814f 0xb405f4007800e 0x1c0168d59000e) (w 0xf2012c0250266 0x92015c47f01c2 0x29c3144025806e 0x143aa403d82aa))))) (q (q (q (q (w 0x1c42080070fa2 0x9469d8266814f 0x94183809c8153 0x92424a40ad8152) (w 0x1c0168222815f 0x2c4012891a8163 0x1ac2a084968163 0x2c405686e50152)) (q (w 0x2bc3ae4025804a 0x1f2054c7570ed2 0x211203ec30d0746 0x1c01288b71b3e) (w 0x1d5c5af8820815b 0xec003802d0ed2 0x272056c9f1015a 0x2b408586e50aea))) (q (q (w 0x1fd204ec47713e2 0x2b408580070782 0x2ee09980ac8163 0x2082023c0470fe9) (w 0x42c3f187df0c0a 0xd8401140bd815a 0x1e2441d8da106be 0x36bc3028299045a)) (q (w 0x11dc01280bb1cfe 0x8e05880bd0072 0x2a0a058c3c10ec9 0xb0c2b440bb88e6) (w 0x8c37280390916 0x2f600380ad08ee 0xafc18f806703b5 0x2ec25b84b50932)))) (q (q (q (w 0x1f8c3ea86e50886 0x2b416d81930eee 0x11244b8843e817f 0xfc1168039063e) (w 0x126415f80670072 0xb8c0db84b7096a 0x110c24580bb0a9e 0x1b9405682db06a2)) (q (w 0x27423b8023017e 0xfe01c80bd0532 0x12dc24c82bf00cd 0x1b7c033c4430176) (w 0x2154574819d0e0a 0x2f405f803f1026 0x2b404e82db0072 0xfe01184770dca))) (q (q (w 0x19c25a888f063d 0x122c17181b7096e 0x1b94011803f0eb6 0x11dc056809d05b6) (w 0x1d4a011c01113e2 0x9400387b9000a 0x18c41e040258046 0xfc01b87f4807f)) (q (w 0xfe01180a7000e 0x113c033c2990411 0xfc00287690eba 0xfe003802300b6) (w 0x1c3f5802300c9 0xfc0038757005a 0x1db42b08c8e813b 0x1da4011875d089e)))))) (q (q (q (q (q (w 0x31e414c80a90eca 0xfc04e80050ed2 0xfe011800700b6 0xce0038033008d) (w 0x1fb200ec56d0039 0x2f7c00380230c1e 0x1c3fb812d0066 0x96011803f004a)) (q (w 0x1d92019cd3b0145 0x1401986050166 0xfc0038023004a 0x1d743b4844f00ce) (w 0x8c0038025000a 0xb4011804a800b 0x2d7a012c005000e 0xfc6f880a30166))) (q (q (w 0x14011804b004a 0x2404054876c805b 0x1d5c3ae8769089e 0x1c002802d004a) (w 0x140403f40058046 0x8e0298820800f 0xd04002c0110009 0xb6146839c804b)) (q (w 0x12019c2390009 0x53c002403f8486 0x19e1aa8004808f 0x1204ec2e10009) (w 0xfac00240498092 0x2a62b38004814f 0x12056cb6f0009 0x9402a40bb86b2)))) (q (q (q (w 0x1560458004804b 0x12045c8fd0009 0x13e400240bd8e32 0x1360268004817f) (w 0x12060c36d0009 0xa400240ab8156 0x30e19880048053 0x12062c48f0009)) (q (w 0x244002408f811e 0x27e04f80048123 0x12063c1cd0009 0xd9c05540058062) (w 0x32602d82028063 0xa039c0730129 0x12a04ac14500b6 0x16c00180390aea))) (q (q (w 0xeb40ba4095812a 0x140406480948197 0x242064c0950182 0x5a024c049013e) (w 0x1cc02e401780aa 0x19c3d980290e02 0x20c46a3844f07f2 0x18142858daf0eca)) (q (w 0x124026805b00fe 0xe40188da7002e 0x122a00bc0950192 0x5c04e805b0dca) (w 0x5e05980950192 0x961268bb30049 0x75404783011bf1 0x23140128db28063))))) (q (q (q (w 0x961938299006a 0x22201ac07d0a11 0x5c2d88035177a 0x1f044eb8734806b) (w 0x97c32084e1075a 0xc45198b49017e 0x1efc0518349003a 0x1f240bf84e9002e)) (q (w 0x1d4c16e842d006a 0x4e21680370026 0x232018c0f90ead 0x16c45cb8b030436) (w 0xe62868820806b 0x96a024cb790155 0x13624886d30c0a 0x2b742d284090945))) (q (w 0x22c02680c70066 0x17401480668067 0x22c0198009007e 0x1c009803700a6) (w 0x8c3ab4007806e 0x18143b480130172 0x1e00380370eca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136901479833647),(1,1917051),(2,934000),(3,129206442279027),(5,1769667),(6,8634004068084530724895),(8,33),(9,13020610675),(11,1589294),(13,4766878822672954183544917558353958),(14,16711999689),(15,1053955567804530702),(16,519997686546122406629257347206),(18,18777495623487578786652554062477934624),(19,1071983718799974542),(21,1121510120360525939),(22,97314363244624),(23,14832746610),(24,74960485185548571042381854),(26,1040455772629549103),(27,1925351),(28,74961001424167761208787009),(29,13893034107),(30,1121523314500059289),(31,15771984011),(32,14497235142),(33,1597590),(34,15705055338),(35,10537361547),(36,1121496915750805518),(37,16711794802),(39,118761484501107),(40,116562327077014),(43,972892980448002194),(44,1049400840953536559),(47,116561924391106),(48,74962071826266977979187315),(50,1121525513657532530),(51,1458346),(52,74962182506724270927855750),(53,238),(54,117112149524595),(55,75264266338142343673479246),(56,16711704758),(58,1076488969238724655),(60,14094483606),(61,8523328113839575326858),(62,1121523314701385870),(64,71939609680754869359657007),(67,136354878382214),(69,1499283),(76,1071983718799974415),(77,1917046),(80,7194887790167617134638),(81,999542),(82,510086307918688286936800813088),(83,124258908299378),(84,1728659),(85,16711606438),(86,1392787),(87,9186992021192586043439),(88,126452025417758),(89,1892398),(90,13893034102),(91,2454451368531065316702301924376608),(92,1581239),(93,1392794),(94,12282282131),(96,1499250),(97,15167807602),(98,12282028146),(101,7379571414133529280652),(109,15772475506),(111,74962034446311996887785504),(112,136903761952962),(126,8188272695),(148,100615448510528),(150,113262583226432),(151,113257214238735),(162,136354878374010),(192,136904701305001),(195,129208119517298),(196,15772393586),(209,1116998272918429726),(211,136903762010316),(218,136347630067824),(236,1117021363334725696),(243,9150620994037550153784),(247,136354877882483),(255,12953264273),(320,9150639016132104618097),(328,297137347494842347175700660264),(340,113811735502963),(344,129208120270962),(349,1949810),(362,1117021365952176243),(365,136903090692231),(374,15503917263),(375,4464621008333423632416),(397,116562393710707),(399,5906235424),(400,6174736416),(424,16712114290),(433,16443416690),(444,14161174642),(454,134704335839346),(470,121509458231453),(481,6174670880),(521,893021),(522,15168348274),(526,292764765259038750),(545,136904365981810),(571,1925327),(572,35737886392351),(575,136903090839667),(586,16712040562),(594,16711909490),(603,16711876722),(628,15704481907),(689,8188125239),(690,508966136890007599),(737,107215269806113),(775,7084031653450363699214),(790,15705071739),(814,50583440990240),(822,62128312811537),(825,10470252679),(873,1035908187906162790),(879,80273610948720),(880,1116972981198831736),(882,15705358563),(917,1116998272919207993),(920,66526359715872),(956,864771402066083904),(977,8188248129),(1108,105561371533376),(1115,136354878374007),(1135,127007553347786),(1137,1117005969500332110),(1145,136351656632350),(1152,4464621016580431929376),(1262,294663884419202946561789394975),(1264,127007687565462),(1267,14765629613),(1272,1892559),(1281,12886147105),(1294,508966136822898735),(1347,1998941),(1354,4538308913684407386126),(1409,127558852821199),(1461,7637771781922016583734),(1481,98967590600816),(1511,1071985919098724522),(1513,62128313196576),(1519,927847080649941007),(1527,508965587872505870),(1541,13825605713),(1550,62128581632032),(1572,35737886392352),(1603,136351656632432),(1606,113261912137782),(1607,62129386946608),(1612,508942495779250208),(1638,819740354534367366),(1700,9150620988537844391975),(1748,16712024245),(1760,481935193209561117),(1765,136351656632410),(1837,1121527714358689959),(1847,1116971880411979792),(1854,136347428741232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4b405c860f0fed 0x2605c87ed17be 0x2f4c25a8e5b0155 0x104036804e8047) (w 0x1ac01180748053 0x151c3144023802e 0x1ba019c06b0052 0x12d4070832109c2)) (q (w 0x1d40c0808b0066 0x1e2019c01700d6 0x45405480bd0aa6 0x4c01180328083) (w 0xf5c1484023800e 0x323c23d859d042a 0x326418f83c30aca 0x17fc42c8849089e))) (q (q (w 0x14bc14c84e90146 0x8c0f784e90072 0x13a400b80130012 0x279c0704009800e) (w 0xec43a38029075a 0x2154413801f1b82 0x2e4c020801d106a 0x1ac03a81811b52)) (q (w 0x4bc0038013002e 0x240da8009002e 0x122003c00709d2 0x2872004c2990126) (w 0x2e43ab8c1d0826 0x1d740098769002e 0x7623b8007800e 0x840d280470195)))) (q (q (q (w 0x4c05a8006803f 0x1de404b86f88043 0x1fe425a808b0cda 0x2e43fa82ed00fa) (w 0x1a011c60505b6 0xa64024402993e2 0xc6c00f4033909e 0xea403b845b01f6)) (q (w 0x2e40158da90002 0x5c009808b05b6 0x214380800708fe 0x7401180330106) (w 0x181400b808b0da6 0xa4003801305b6 0x25c73740018042 0x12d415486e10cda))) (q (q (w 0x39f403082ed0116 0x400380210bfe 0x400382d50026 0x4c003803b03de) (w 0xa405840018002 0x4c003803b0002 0x1e03280018022 0x16ac15883bb0101)) (q (w 0x79a009c001002e 0x400280db1932 0x5c50180070e56 0x7e0628086803b) (w 0x7a010cc99002d 0x1c00e80370002 0x760108768800f 0x1c3fb812d0c1d))))) (q (q (q (q (w 0x7e00b87ed17be 0x5c00080af0009 0x1e003809a8043 0x27743e78c8d1201) (w 0x400280170042 0x400b8005014a 0x1e00f8a03000e 0x1c343a9832d0839)) (q (w 0x5c501801f000e 0x7e00080c0800f 0x40024007800e 0x8e23b80068043) (w 0x1fd2003c9f1000d 0x406087b90ac6 0xa4543865c8053 0xd4400184b7096a))) (q (q (w 0xae0008023000e 0x8c3fb88a90051 0x1c015872b1932 0x40608017000a) (w 0x302c18f40079406 0x12d46668673033e 0x2b41c6805700a2 0xd8c1be80bb00ce)) (q (w 0x190431f85a30b12 0x2e400082bb005e 0x40254023800e 0x372c0498bee8053) (w 0x2e405188f311c6 0x140148003008a 0x8c0038001002e 0x3f400687528047)))) (q (q (q (w 0x27c4011400d8502 0x10a40d384b68053 0x1b9425284950886 0xae00082bb0b5a) (w 0x415d85ad0005 0x2e40a2402f8046 0x1c011802b005e 0x12da003c0110052)) (q (w 0x8e00384cb0002 0x3122014c44f1529 0x2f3a015c2730616 0x4c034805f007e) (w 0xac40c380c3082a 0x8c009c5ab0002 0x2f7c01487ec805f 0x28c2b080070036))) (q (q (w 0x5c00087f503ca 0x22dc3dc87fd0fde 0x11e200dc023005e 0x21243cb8d49004a) (w 0x15ec17780170532 0x5c00d8023005e 0x5c2bd80b6804b 0x1f1c3e787c30ee2)) (q (w 0x8c017801b004a 0x8400b80230062 0xf200dc011003e 0x1c25284950852) (w 0x8c0ec40218002 0x16c404c40258036 0x277414c88e30056 0x9406f87a3190e)))))) (q (q (q (q (w 0x6c00b8023000e 0x1ec1bc89e0804b 0x237c013806316d6 0x1bd42d880070002) (w 0x24042248c8d08b2 0x943dc87cf0f96 0x26a012c0170046 0x8c01288b70036)) (q (w 0x68c00e87568037 0x4400f80230036 0x14001800c8037 0x7fc05c80210026) (w 0x3600d8001000e 0x19042cd802d06f5 0x460580050312 0x1d4003801b03fe))) (q (q (w 0x415d8017001a 0x2e401181448003 0x423b89f10006 0x12d439840018036) (w 0x161c980008007 0x2003c00f0001 0x54000400d8722 0x4e00c8000801f)) (q (w 0x206a00ac38f0001 0x44038800b0006 0xe000844f060e 0x1fac48080091035) (w 0xc3de80b90b86 0x1d6c36f8801089e 0x1c00780130002 0x1ef2004c0b30007)))) (q (q (w 0x343028609014e 0x28a005c001000a 0x202c00580030142 0x4c00080070012) (w 0x18b423b8003801e 0x16409440098002 0x237c01a8b030892 0x28c00580431016)) (q (w 0xc00786df0012 0x4c0008015000a 0x2c0514003800e 0x2400080b31016) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h79 h92 h94 h95 h107 h109 h112 h120 h123 h125 h126 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4080,(R u1 Z8 1),(R u1 Z8 1)⟩,Z966,Z1881,(R u63 Z3023 63)⟩,⟨(R Z296 u66 66),Z1168,(R u34 Z2137 34),Z3491⟩,⟨Z513,(R u82 Z1323 82),(R u63 Z2402 63),Z3912⟩,⟨Z782,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u181 181),Z3994⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4107,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z345,Z1198,(R u107 Z2205 107),Z3632⟩,⟨(R Z586 u140 140),(R (R Z1391 u92 92) u123 123),(R u34 (R u18 Z2557 18) 34),Z3932⟩,⟨Z820,(R u98 Z1732 98),(R Z2778 u62 62),Z4020⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4145 u120 120),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1065,Z2007,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z399,(R Z1234 u120 120),(R Z2247 u43 43),Z3756⟩,⟨Z621,Z1447,Z2621,Z3953⟩,⟨(R u18 Z894 18),(R u107 Z1790 107),(R (R Z2883 u55 55) u184 184),(R Z4040 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),(R (R Z2061 u112 112) u120 120),Z3318⟩,⟨(R u65 Z447 65),Z1274,Z2329,Z3854⟩,⟨Z701,Z1502,Z2652,(R Z3973 u79 79)⟩,⟨Z924,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4091,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R Z1900 u109 109),(R u63 Z3036 63)⟩,⟨Z310,(R Z1180 u95 95),(R u98 Z2154 98),Z3498⟩,⟨Z529,Z1345,(R (R u48 Z2458 48) u176 176),Z3916⟩,⟨(R u48 Z786 48),(R u34 (R u1 Z1668 1) 34),Z2730,Z4005⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u98 Z1948 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z351 u79 79),Z1208,(R u107 Z2214 107),Z3639⟩,⟨Z592,Z1397,(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1739 98),(R Z2802 u120 120),Z4026⟩⟩,⟨⟨⟨Z177,Z4149,Z177,Z177⟩,Z1074,Z2011,(R u63 Z3233 63)⟩,⟨Z403,Z1247,(R u107 Z2258 107),Z3794⟩,⟨Z633,(R (R Z1468 u31 31) u157 157),Z2627,Z3958⟩,⟨(R u82 Z901 82),Z1799,Z2922,Z4045⟩⟩,⟨⟨(R u65 Z239 65),Z1129,Z2070,Z3328⟩,⟨Z455,Z1285,(R u48 Z2342 48),Z3868⟩,⟨Z710,Z1514,Z2670,(R (R Z3977 u79 79) u120 120)⟩,⟨Z941,(R u98 Z1838 98),(R Z2990 u62 62),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4095 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z982 18),(R u34 Z1910 34),Z3080⟩,⟨Z318,Z1186,(R u98 Z2161 98),Z3547⟩,⟨(R u107 Z547 107),(R (R Z1363 u31 31) u155 155),Z2499,Z3922⟩,⟨(R u48 Z792 48),(R u98 (R u65 Z1694 65) 98),(R Z2747 u125 125),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4127 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1051,Z1958,(R u63 Z3137 63)⟩,⟨(R Z377 u136 136),Z1214,(R (R u107 Z2221 107) u123 123),Z3649⟩,⟨Z606,Z1402,Z2596,Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u127 Z2849 127),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4155,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u48 Z2020 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z420 1),Z1260,(R Z2275 u112 112),Z3816⟩,⟨(R (R Z666 u79 79) u109 109),Z1490,Z2636,(R Z3963 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R Z2934 u185 185),Z4050⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u107 Z2094 107),Z3375⟩,⟨Z486,(R u18 Z1293 18),(R u126 Z2375 126),Z3899⟩,⟨(R Z720 u94 94),Z1623,Z2683,Z3983⟩,⟨Z951,Z1850,Z2995,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R Z3093 u188 188)⟩,⟨Z332,Z1191,(R u107 Z2198 107),Z3582⟩,⟨(R Z559 u79 79),Z1381,Z2537,Z3926⟩,⟨(R u48 Z797 48),(R u34 Z1726 34),(R Z2752 u125 125),Z4014⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4131 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R (R Z1984 u55 55) u167 167),(R u126 Z3220 126)⟩,⟨Z387,(R Z1230 u120 120),(R u48 Z2236 48),Z3697⟩,⟨(R Z615 u92 92),Z1411,(R (R Z2615 u55 55) u179 179),Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,Z2871,Z4035⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),(R u48 Z2031 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z437 65),Z1267,(R Z2297 u173 173),Z3847⟩,⟨Z671,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2644 u123 123),(R Z3967 u79 79)⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),Z2947,(R Z4055 u109 109)⟩⟩,⟨⟨Z282,Z1158,(R u34 Z2119 34),Z3417⟩,⟨(R Z507 u66 66),(R u18 Z1303 18),(R u63 (R u48 Z2390 48) 63),Z3903⟩,⟨Z777,(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z2699 u120 120),Z3988⟩,⟨Z961,Z1866,(R u126 Z3004 126),(R Z4075 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4083 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,Z1882,(R u63 Z3025 63)⟩,⟨Z300,(R Z1176 u95 95),(R u98 Z2145 98),Z3493⟩,⟨Z517,(R u82 Z1334 82),(R u127 (R u107 Z2425 107) 127),Z3913⟩,⟨Z783,Z1659,(R (R Z2724 u55 55) u181 181),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),(R u98 Z1938 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z347 u79 79),Z1200,(R u107 Z2207 107),Z3633⟩,⟨(R Z587 u140 140),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1735 98),(R u126 Z2787 126),Z4021⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4146 u120 120),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1069,Z2008,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z400,Z1235,(R u107 Z2252 107),Z3765⟩,⟨Z622,Z1456,Z2623,Z3955⟩,⟨(R u18 Z896 18),Z1791,(R (R Z2884 u55 55) u184 184),Z4042⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),(R (R Z2062 u112 112) u120 120),Z3324⟩,⟨(R u65 Z449 65),Z1277,(R u48 Z2330 48),Z3856⟩,⟨Z702,Z1503,Z2653,(R Z3974 u79 79)⟩,⟨Z934,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z973 18),(R Z1903 u109 109),(R Z3042 u43 43)⟩,⟨Z314,(R Z1181 u95 95),(R u98 Z2157 98),Z3500⟩,⟨Z541,Z1350,(R (R u48 Z2459 48) u176 176),Z3918⟩,⟨(R u48 Z787 48),(R u34 (R u1 Z1669 1) 34),Z2733,Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u98 Z1949 98),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z352 u79 79),Z1210,(R (R u107 Z2217 107) u123 123),Z3641⟩,⟨Z593,Z1399,(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R u127 Z2843 127),Z4027⟩⟩,⟨⟨⟨Z184,Z4150,Z184,Z184⟩,Z1076,(R u48 Z2013 48),(R u63 Z3237 63)⟩,⟨Z404,Z1248,(R u107 Z2259 107),Z3799⟩,⟨Z634,(R (R Z1470 u31 31) u157 157),Z2630,Z3959⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2928,(R Z4046 u120 120)⟩⟩,⟨⟨Z244,Z1130,Z2083,Z3352⟩,⟨Z462,Z1286,(R u48 Z2344 48),Z3895⟩,⟨Z712,(R Z1525 u62 62),Z2671,(R Z3978 u79 79)⟩,⟨Z948,(R u98 Z1839 98),(R Z2991 u62 62),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4096 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),(R u34 Z1916 34),Z3081⟩,⟨Z320,Z1187,(R u98 Z2163 98),Z3551⟩,⟨(R u107 Z548 107),(R (R Z1364 u31 31) u155 155),Z2511,Z3923⟩,⟨(R u48 Z793 48),(R u98 (R u65 Z1695 65) 98),(R Z2748 u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4128 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1052,(R (R Z1979 u55 55) u167 167),(R u63 Z3138 63)⟩,⟨(R Z378 u136 136),Z1216,(R (R u107 Z2222 107) u123 123),Z3651⟩,⟨(R Z612 u92 92),Z1404,Z2602,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,(R u127 Z2850 127),Z4031⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R u18 Z1087 18),Z2021,(R u63 Z3269 63)⟩,⟨(R u1 Z426 1),Z1262,Z2281,Z3823⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1494 u94 94) u95 95),Z2639,(R Z3964 u79 79)⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R Z2937 u185 185),Z4051⟩⟩,⟨⟨Z275,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u107 Z2106 107),Z3378⟩,⟨Z489,(R u18 Z1296 18),(R (R Z2377 u109 109) u112 112),Z3900⟩,⟨(R Z721 u94 94),(R (R Z1629 u31 31) u160 160),Z2693,Z3984⟩,⟨Z952,Z1852,(R u126 Z2997 126),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),(R u34 Z1923 34),(R Z3094 u188 188)⟩,⟨Z333,Z1192,(R u107 Z2200 107),Z3602⟩,⟨Z565,(R (R Z1388 u92 92) u95 95),Z2538,Z3927⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),Z2753,Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z1990,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z391,(R Z1231 u120 120),(R u48 Z2240 48),Z3726⟩,⟨(R Z616 u92 92),Z1412,(R (R Z2616 u55 55) u179 179),Z3947⟩,⟨(R u18 Z890 18),(R u107 Z1780 107),Z2878,Z4036⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4162 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2041,(R u63 Z3273 63)⟩,⟨(R u65 Z440 65),Z1268,(R Z2299 u173 173),Z3848⟩,⟨(R Z694 u142 142),(R (R Z1498 u94 94) u125 125),(R Z2645 u123 123),(R Z3968 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),Z2948,Z4057⟩⟩,⟨⟨Z287,Z1159,(R u34 Z2128 34),Z3418⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),(R u63 (R u48 Z2392 48) 63),Z3905⟩,⟨Z778,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2700,Z3991⟩,⟨Z962,Z1867,(R u126 Z3010 126),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4084 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,Z1888,(R u63 Z3029 63)⟩,⟨Z308,(R Z1177 u95 95),(R u98 Z2148 98),Z3495⟩,⟨Z518,(R (R Z1337 u92 92) u94 94),(R u48 Z2446 48),(R Z3914 u120 120)⟩,⟨(R u48 Z784 48),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u181 181),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u98 Z1942 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z348 u79 79),Z1202,(R u107 Z2209 107),Z3635⟩,⟨(R Z588 u140 140),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1736 98),(R u126 Z2788 126),Z4022⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,Z1070,Z2009,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z401,Z1236,(R u107 Z2253 107),Z3773⟩,⟨Z628,Z1457,Z2624,Z3956⟩,⟨(R u18 Z898 18),(R u107 Z1792 107),Z2912,Z4043⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R (R Z2063 u112 112) u120 120),Z3325⟩,⟨(R u65 Z450 65),Z1280,(R u48 Z2331 48),Z3857⟩,⟨Z704,Z1506,Z2654,(R Z3975 u79 79)⟩,⟨Z935,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R Z1904 u109 109),Z3071⟩,⟨Z315,Z1182,(R u98 Z2158 98),Z3517⟩,⟨(R u107 Z542 107),Z1356,(R (R u48 Z2460 48) u176 176),(R Z3919 u79 79)⟩,⟨Z789,(R u98 (R u65 Z1689 65) 98),Z2736,Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4125 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1950 98),(R u63 Z3135 63)⟩,⟨Z353,Z1211,(R (R u107 Z2219 107) u123 123),Z3642⟩,⟨Z598,Z1400,(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R u127 Z2846 127),Z4028⟩⟩,⟨⟨⟨Z185,Z4153,Z185,Z185⟩,(R u18 Z1081 18),(R u48 Z2016 48),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨Z405,Z1254,Z2265,Z3800⟩,⟨Z650,(R (R Z1471 u31 31) u157 157),Z2632,(R Z3961 u79 79)⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z2930,Z4047⟩⟩,⟨⟨Z247,Z1132,(R Z2088 u43 43),Z3353⟩,⟨Z463,Z1288,(R Z2354 u62 62),Z3896⟩,⟨(R Z718 u94 94),Z1606,Z2681,(R Z3979 u79 79)⟩,⟨Z949,(R u98 Z1840 98),(R u126 Z2992 126),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4097,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z985 18),(R u34 Z1917 34),Z3091⟩,⟨Z329,Z1189,Z2166,Z3553⟩,⟨(R u107 Z554 107),(R (R Z1366 u31 31) u155 155),Z2513,Z3924⟩,⟨(R u48 Z795 48),(R u34 Z1721 34),(R Z2750 u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4129 u109 109) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R (R Z1982 u55 55) u167 167),(R u63 Z3139 63)⟩,⟨Z381,Z1222,Z2223,Z3665⟩,⟨Z613,Z1406,Z2603,Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1770 u43 43),(R u127 Z2852 127),Z4032⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4158 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R u48 Z2025 48),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R Z429 u137 137),Z1264,Z2284,Z3842⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2641 u123 123),(R Z3965 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R Z2938 u185 185),Z4052⟩⟩,⟨⟨Z276,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2115 u109 109),Z3380⟩,⟨Z497,(R u18 Z1297 18),Z2382,Z3901⟩,⟨(R Z722 u94 94),(R (R Z1630 u31 31) u160 160),(R Z2694 u120 120),Z3985⟩,⟨Z953,Z1854,(R u126 Z2998 126),Z4073⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4104 u109 109),Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R Z3096 u188 188)⟩,⟨Z336,Z1196,(R u107 Z2201 107),Z3604⟩,⟨Z581,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2539,Z3928⟩,⟨Z815,(R u98 Z1730 98),Z2756,Z4018⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,Z1063,Z2005,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z395,(R Z1232 u120 120),(R u48 Z2241 48),Z3729⟩,⟨(R Z617 u92 92),Z1413,(R (R Z2619 u55 55) u179 179),Z3949⟩,⟨(R u18 Z891 18),(R u107 Z1781 107),(R (R Z2880 u55 55) u184 184),Z4037⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4163 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),Z2044,(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z443 65),Z1271,(R Z2300 u173 173),Z3849⟩,⟨(R Z695 u142 142),(R (R Z1499 u95 95) u125 125),(R Z2646 u123 123),(R Z3969 u79 79)⟩,⟨Z917,(R u98 Z1826 98),Z2958,Z4058⟩⟩,⟨⟨Z288,Z1162,(R u34 Z2131 34),Z3488⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),(R u63 Z2396 63),Z3906⟩,⟨Z780,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2710,Z3992⟩,⟨Z963,Z1875,Z3015,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4090,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),Z1894,(R u63 Z3031 63)⟩,⟨Z309,(R Z1179 u95 95),(R u98 Z2151 98),Z3496⟩,⟨Z524,Z1341,(R (R u48 Z2456 48) u176 176),Z3915⟩,⟨Z785,(R u34 (R u1 Z1666 1) 34),Z2727,Z4004⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4110 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u98 Z1943 98),(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z350 u79 79),Z1205,(R u107 Z2211 107),Z3637⟩,⟨(R Z590 u140 140),Z1395,(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1737 98),(R u126 Z2799 126),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z175,Z4148,Z175,Z175⟩,Z1072,Z2010,(R u63 Z3232 63)⟩,⟨Z402,Z1245,(R u107 Z2257 107),Z3774⟩,⟨Z631,Z1465,Z2626,(R Z3957 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1795,Z2919,Z4044⟩⟩,⟨⟨(R u65 Z238 65),(R Z1126 u94 94),Z2064,Z3327⟩,⟨(R u65 Z452 65),Z1282,(R u48 Z2333 48),Z3866⟩,⟨Z706,Z1512,Z2664,(R Z3976 u79 79)⟩,⟨Z940,(R u98 Z1837 98),Z2965,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),Z1905,Z3079⟩,⟨Z317,Z1184,(R u98 Z2160 98),Z3525⟩,⟨Z546,(R (R Z1362 u31 31) u155 155),Z2488,Z3921⟩,⟨(R u48 Z790 48),(R u98 (R u65 Z1692 65) 98),Z2739,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4126 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1048,Z1955,(R u63 Z3136 63)⟩,⟨(R Z375 u136 136),Z1213,(R (R u107 Z2220 107) u123 123),Z3644⟩,⟨Z604,Z1401,Z2594,(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R Z1745 u66 66) 98),(R u127 Z2847 127),Z4029⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4154 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),(R u48 Z2019 48),(R u127 Z3260 127)⟩,⟨(R u1 Z414 1),Z1259,Z2269,Z3813⟩,⟨Z652,(R (R Z1473 u31 31) u157 157),Z2633,(R Z3962 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),(R Z2933 u185 185),Z4048⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u107 Z2093 107),Z3357⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),(R u126 Z2374 126),(R Z3897 u79 79)⟩,⟨Z719,Z1617,Z2682,Z3982⟩,⟨Z950,(R u98 Z1841 98),Z2994,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u34 Z1918 34),(R Z3092 u188 188)⟩,⟨Z330,Z1190,(R u107 Z2197 107),Z3559⟩,⟨(R u107 Z558 107),(R (R Z1367 u31 31) u155 155),Z2525,Z3925⟩,⟨(R u48 Z796 48),(R u34 Z1724 34),(R Z2751 u125 125),Z4013⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,(R (R Z1983 u55 55) u167 167),(R u63 Z3140 63)⟩,⟨Z384,Z1225,(R u48 Z2235 48),Z3668⟩,⟨(R Z614 u92 92),Z1407,Z2608,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1777 107),(R Z2855 u120 120),Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4159,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1093 18),(R u48 Z2028 48),(R u63 Z3271 63)⟩,⟨(R u65 Z434 65),Z1265,Z2286,Z3843⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2642 u123 123),(R Z3966 u79 79)⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2946,Z4053⟩⟩,⟨⟨Z277,Z1156,Z2117,Z3412⟩,⟨Z498,(R u18 Z1299 18),(R u63 (R u48 Z2385 48) 63),Z3902⟩,⟨(R Z723 u94 94),(R (R Z1631 u31 31) u160 160),(R Z2696 u120 120),Z3986⟩,⟨Z960,Z1855,(R u126 Z3003 126),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),(R u98 Z1936 98),Z3111⟩,⟨Z342,Z1197,(R u107 Z2203 107),Z3613⟩,⟨Z585,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z3930 u109 109)⟩,⟨Z817,(R u98 Z1731 98),Z2757,Z4019⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,Z1064,Z2006,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z398,(R Z1233 u120 120),(R u48 Z2242 48),Z3745⟩,⟨Z618,Z1418,(R (R Z2620 u55 55) u179 179),(R Z3951 u109 109)⟩,⟨(R u18 Z893 18),(R u107 Z1789 107),(R (R Z2881 u55 55) u184 184),Z4038⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),(R (R Z2058 u112 112) u120 120),Z3317⟩,⟨(R u65 Z446 65),Z1273,(R Z2302 u173 173),Z3850⟩,⟨Z698,Z1501,Z2647,(R (R Z3971 u79 79) u109 109)⟩,⟨Z922,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4059⟩⟩,⟨⟨(R Z295 u66 66),Z1167,(R u34 Z2134 34),Z3489⟩,⟨Z512,(R u82 Z1322 82),(R u63 Z2398 63),(R Z3908 u109 109)⟩,⟨(R u48 Z781 48),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2721 u55 55) u181 181),Z3993⟩,⟨Z964,Z1877,(R u63 Z3019 63),Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
