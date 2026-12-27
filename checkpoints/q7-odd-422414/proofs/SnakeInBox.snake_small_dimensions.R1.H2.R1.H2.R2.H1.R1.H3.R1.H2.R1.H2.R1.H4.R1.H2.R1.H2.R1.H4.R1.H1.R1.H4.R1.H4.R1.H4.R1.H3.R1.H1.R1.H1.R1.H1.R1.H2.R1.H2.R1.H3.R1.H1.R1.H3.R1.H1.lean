import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2460170 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13825064995) (lf 548871) (lf 548871)) (lf 97318457409680) (lf 16443482325) (lf 7852630109)) (node (node (lf 116560313417877) (lf 119861129461846) (lf 116560313417877) (lf 116560313417877)) (lf 101717107875993) (lf 51133398212635) (lf 3408183)) (node (lf 1288081172555022350) (lf 5973286983) (lf 15101272273) (lf 3490145)) (node (lf 15637749897) (lf 113813078204559) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 1400973) (lf 11677769774) (lf 1400973) (lf 1400973)) (lf 133603213631667) (lf 119311441748167) (lf 3416479)) (node (node (lf 118209782161559) (lf 15369764960) (lf 118209782161559) (lf 118209782161559)) (lf 103366643826858) (lf 53332555817037) (lf 3473729)) (node (lf 15100747921) (lf 58829174317131) (lf 958565) (lf 3359083)) (node (lf 129205167055019) (lf 6510223437) (lf 7047094321) (lf 95667712540696))) (node (node (node (lf 43432789794823) (lf 133053121708086) (lf 43432789794823) (lf 43432789794823)) (lf 1499191) (lf 66526426882073) (lf 3522845)) (node (node (lf 32437673631771) (lf 133056611369066) (lf 32437673631771) (lf 32437673631771)) (lf 614467) (lf 123709890977949) (lf 3244363)) (node (lf 1368103) (lf 1679437) (lf 127558852821190) (lf 3424627)) (node (lf 8707709976289488486540) (lf 1728595) (lf 133605898215603) (lf 95667980976156))) (node (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 101167352037526) (lf 136903762043081) (lf 3326247)) (node (lf 12550660251) (lf 56629748359175) (lf 6376087631) (lf 3424599)) (node (lf 126456052383911) (lf 8707854109071898132620) (lf 1049465172316979368) (lf 3416479)) (node (lf 96218677297294) (lf 133055538430163) (lf 134706483601589) (lf 100066161770526)))) (node (node (node (node (lf 4764852231) (lf 1876003) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 52232775721043) (lf 25502253148)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 136901614182553) (lf 12765570287955624935450) (lf 3522871)) (node (lf 10671546511) (lf 7047159881) (lf 63229100089443) (lf 3309923)) (node (lf 58827831877675) (lf 114363102445710) (lf 7315742765) (lf 117657408552976))) (node (node (node (lf 1663119) (lf 133052584837166) (lf 1663119) (lf 1663119)) (lf 3825639475) (lf 118761685926086) (lf 3547567)) (node (node (lf 117659959230615) (lf 136354475212896) (lf 117659959230615) (lf 117659959230615)) (lf 103916399665309) (lf 6241869901) (lf 3178821)) (node (lf 352291) (lf 12175328513094859710530) (lf 2007269) (lf 3506539)) (node (lf 1417261) (lf 6510223377) (lf 202317119488048) (lf 113259898847256))) (node (node (node (lf 10671497359) (lf 117660227125306) (lf 10671497359) (lf 10671497359)) (lf 1396146674501828646) (lf 66526963769417) (lf 3473695)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 123709890863261) (lf 3408207)) (node (lf 56628540203047) (lf 6241787981) (lf 127008761233574) (lf 3252619)) (node (lf 26941189316623) (lf 63228026216531) (lf 1099011914909499570) (lf 113260167282716))) (node (node (node (lf 1812127763) (lf 15704342595) (lf 1812127763) (lf 1812127763)) (lf 3825655849) (lf 123709622493337) (lf 3309867)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 6375989279) (lf 3359067)) (node (lf 7046766631) (lf 44535523139599) (lf 59930564976683) (lf 3539325)) (node (lf 3288719401) (lf 6241820755) (lf 66528306077785) (lf 117658348077086)))) (node (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 32439284424723) (lf 52232775720983) (lf 3162371)) (node (node (lf 47830836371475) (lf 123159932829786) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 120960977617098) (lf 3440955)) (node (lf 10671595665) (lf 15638012103) (lf 133606435250403) (lf 3424615)) (node (lf 10994736881380184383522) (lf 5436465229) (lf 7315497005) (lf 15369109520))) (node (node (node (lf 909820593553129612) (lf 113261912113206) (lf 909820593553129612) (lf 909820593553129612)) (lf 11363716797751741530132) (lf 118211594469526) (lf 3244303)) (node (node (lf 10330428896601853558792) (lf 15705350250) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916332482716) (lf 6510321741) (lf 3293509)) (node (lf 10773348927599370633250) (lf 13893214411) (lf 57731273252903) (lf 3408241)) (node (lf 7315267629) (lf 123709085573321) (lf 64329148424243) (lf 10201374744))) (node (node (node (lf 113810124972175) (lf 15369453626) (lf 113810124972175) (lf 113810124972175)) (lf 101717107957927) (lf 103971162662587912732344344) (lf 3195173)) (node (lf 10404368998033204142098) (lf 1745101) (lf 1008927827197264028) (lf 3539279)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 7047274537) (lf 3449251)) (node (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 8121131123) (lf 10469810204))) (node (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 3825639449) (lf 136903761928345) (lf 3457327)) (node (lf 14832345243) (lf 127007486189767) (lf 12986944728738600517712) (lf 3244381)) (node (lf 89464347826477860678582280) (lf 52232104534031) (lf 1630362445917274154) (lf 3441023)) (node (lf 3288702993) (lf 5973385237) (lf 1693419988130267224) (lf 15369224222)))) (node (node (node (node (lf 109961364504713) (lf 113261375242286) (lf 109961364504713) (lf 109961364504713)) (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3260675)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 172627285327898) (lf 990912328639266970) (lf 3350935)) (node (lf 15100797073) (lf 15638143177) (lf 1876069) (lf 3178857)) (node (lf 12550774955) (lf 44535523123217) (lf 130307430383788) (lf 136349106503696))) (node (node (node (lf 25840603766799) (lf 12214640694) (lf 25840603766799) (lf 25840603766799)) (lf 12685090997) (lf 53332287348809) (lf 3244315)) (node (node (lf 12416393367) (lf 16644874360) (lf 12416393367) (lf 12416393367)) (lf 2621488) (lf 6241755165) (lf 3342663)) (node (lf 1482925) (lf 129207314800843) (lf 1612345298024710182) (lf 3506545)) (node (lf 12685025453) (lf 123709085524113) (lf 1666395090623021106) (lf 133051108442136))) (node (node (node (lf 13892968591) (lf 136351925076026) (lf 13892968591) (lf 13892968591)) (lf 828762948696850582) (lf 119311441764505) (lf 3326245)) (node (lf 120407194837147) (lf 1630279) (lf 6510338135) (lf 3277139)) (node (lf 127005875314855) (lf 15906513101) (lf 8121032745) (lf 3187075)) (node (lf 96768768688294) (lf 133605361361107) (lf 8121131061) (lf 133051376877596))) (node (node (node (lf 46731190542357) (lf 126457662455886) (lf 46731190542357) (lf 46731190542357)) (lf 8120639513) (lf 1794139) (lf 3277107)) (node (lf 17044242358287) (lf 126457663258823) (lf 1585320401457315920) (lf 3375457)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 129207851638955) (lf 83572547584016)) (node (lf 401425) (lf 14832804051) (lf 16712114361) (lf 136350046027806))))) (node (node (node (node (node (lf 1161964990027153414) (lf 14362001443) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 97318457376912) (lf 16443416725) (lf 208914994790492)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 136901614297257) (lf 52232909905995) (lf 3424567)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 1843417) (lf 3514795)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 1663117) (lf 15369355310) (lf 1663117) (lf 1663117)) (lf 102266796671155) (lf 119311441748119) (lf 3449251)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 103366643826842) (lf 6510321755) (lf 3506497)) (node (lf 123155906789520) (lf 58829979623499) (lf 1876195) (lf 3391851)) (node (lf 15772016811) (lf 5436448785) (lf 202317388120144) (lf 100065759117336))) (node (node (node (lf 43433863667727) (lf 136351656640566) (lf 43433863667727) (lf 43433863667727)) (lf 31339772796967) (lf 66526963769429) (lf 3359007)) (node (node (lf 50029859676187) (lf 136355146301546) (lf 50029859676187) (lf 50029859676187)) (lf 680003) (lf 121510733455517) (lf 3293515)) (node (lf 30239724216359) (lf 5436448843) (lf 127558852821158) (lf 3539315)) (node (lf 1433647) (lf 50033618231379) (lf 134156727894226) (lf 100066027552796))) (node (node (node (lf 7674638247921714299016) (lf 827459) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617260679318) (lf 119311441666201) (lf 3424553)) (node (lf 14698143899) (lf 56630687948871) (lf 6376087583) (lf 3490135)) (node (lf 126456052433063) (lf 1695823) (lf 1117020815994978472) (lf 3441021)) (node (lf 1450033) (lf 133055538446547) (lf 1103514964915290292) (lf 102265185058846)))) (node (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 63225610018867) (lf 48934106587207) (lf 3129438)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 833265998702641304) (lf 12765570287405265141786) (lf 3211577)) (node (lf 87421577519247) (lf 99135754527527676485877768) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 58827831894059) (lf 113813011087502) (lf 7315742765) (lf 119856431841296))) (node (node (node (lf 1400987) (lf 136351119769646) (lf 1400987) (lf 1400987)) (lf 7852171315) (lf 118761685926038) (lf 3383707)) (node (node (lf 117659959279767) (lf 15435874405) (lf 117659959279767) (lf 117659959279767)) (lf 103916399599773) (lf 6241869853) (lf 3195205)) (node (lf 417827) (lf 12175328519691929477186) (lf 1892455) (lf 3539307)) (node (lf 3288703019) (lf 101553310987325458780586000) (lf 1990771) (lf 117657945423896))) (node (node (node (lf 11745239183) (lf 119859250413626) (lf 11745239183) (lf 11745239183)) (lf 1396146674501828630) (lf 53332287234073) (lf 3490079)) (node (lf 50031738740763) (lf 1679561) (lf 1008927827197329612) (lf 3440975)) (node (lf 56628003266567) (lf 7315529805) (lf 1908841) (lf 3375481)) (node (lf 1360113478899417126) (lf 50033618214931) (lf 1099011914909499570) (lf 117658213859356))) (node (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 3825655833) (lf 136903762026649) (lf 3326251)) (node (lf 1279072873654468628) (lf 98531217785703672605851654) (lf 105784551419033653416149022) (lf 3391835)) (node (lf 3825606697) (lf 52232238784583) (lf 58830516477995) (lf 3359103)) (node (lf 3288719377) (lf 7852433491) (lf 66528306077753) (lf 119857371365406)))) (node (node (node (node (lf 22541666230281) (lf 100067235512366) (lf 22541666230281) (lf 22541666230281)) (lf 63225878470707) (lf 48934106488855) (lf 3187075)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 32439015923739) (lf 990912328639266970) (lf 3473723)) (node (lf 15100797085) (lf 13490512009) (lf 128658297356515) (lf 3457383)) (node (lf 102816082665643) (lf 44535523155985) (lf 130307900154029) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 117659958689846) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 1777753) (lf 3277077)) (node (node (lf 10330573028832560988180) (lf 16241279077) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103915929829532) (lf 53332555702301) (lf 3342661)) (node (lf 1417385) (lf 129207314784459) (lf 1612345848116297798) (lf 3441009)) (node (lf 11879686315) (lf 114912858284177) (lf 1666395641519816786) (lf 15369175064))) (node (node (node (lf 113811198713999) (lf 126456320278586) (lf 113811198713999) (lf 113811198713999)) (lf 101717107957911) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 10404369013426366930962) (lf 1876173) (lf 995415378645057692) (lf 3244369)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 66527500755017) (lf 3473785)) (node (lf 97318524477583) (lf 102158438020455122562727954) (lf 7852679253) (lf 15369207836))) (node (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 8120639541) (lf 9150593986187843240088) (lf 3506479)) (node (lf 14832607389) (lf 127008023060679) (lf 12986944728738600517712) (lf 3342685)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 1630361895557480490) (lf 3473791)) (node (lf 401453) (lf 7852499029) (lf 1693419988130267192) (lf 126454441230366)))) (node (node (node (node (lf 109962438312073) (lf 117659421818926) (lf 109962438312073) (lf 109962438312073)) (lf 102816619602099) (lf 12617996333166656897046) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 133055537627226) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1414162721943142426) (lf 120410617757850) (lf 3375425)) (node (lf 10537345169) (lf 15638012041) (lf 827491) (lf 3211625)) (node (lf 129205167038635) (lf 6510223439) (lf 7315726417) (lf 85772107743256))) (node (node (node (lf 43432789811215) (lf 15369420854) (lf 43432789811215) (lf 43432789811215)) (lf 16443187381) (lf 66526963769431) (lf 3277083)) (node (node (lf 14563877015) (lf 128658296356966) (lf 14563877015) (lf 14563877015)) (lf 21475295280) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 1876141) (lf 14698537163) (lf 128108608643271) (lf 3539313)) (node (lf 15906250925) (lf 1008921229322190992) (lf 134706483716307) (lf 136349643374616))) (node (node (node (lf 113811198828687) (lf 13825065027) (lf 113811198828687) (lf 113811198828687)) (lf 101167352135846) (lf 123709622509769) (lf 3162407)) (node (lf 12550643867) (lf 47834058006599) (lf 6510338127) (lf 3342675)) (node (lf 127005875364007) (lf 14027432077) (lf 108807751456828358694338600) (lf 3219847)) (node (lf 792729753094504590) (lf 133605361377491) (lf 112434528969722038816768052) (lf 136349911810076))) (node (node (node (lf 10182981059645284720658) (lf 128656685744206) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524279021593) (lf 52233044189267) (lf 3309875)) (node (lf 1288046537603203086) (lf 126458200129735) (lf 15101305049) (lf 3408225)) (node (lf 12416589993) (lf 114912858300615) (lf 129758144512202) (lf 85771570872336)) (node (lf 97318524526737) (lf 16443416787) (lf 16712016057) (lf 11677319203))))) (node (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 97318323159184) (lf 9003002018649834406036) (lf 25502318700)) (node (node (lf 17044108140563) (lf 14362124374) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297241) (lf 12765570287955625001034) (lf 3473719)) (node (lf 10671579287) (lf 5973352521) (lf 1843409) (lf 3539297)) (node (lf 1400875) (lf 936862535504150670) (lf 1941613) (lf 9664225296))) (node (node (node (lf 1269903) (lf 126455514972206) (lf 1269903) (lf 1269903)) (lf 133053122248883) (lf 119311441649815) (lf 3482023)) (node (node (lf 100066162573463) (lf 128657893703776) (lf 100066162573463) (lf 100066162573463)) (lf 103366643761306) (lf 53332555816989) (lf 3522881)) (node (lf 123155772539024) (lf 58829979639883) (lf 1908965) (lf 3441003)) (node (lf 15772115115) (lf 6510223433) (lf 202317388120112) (lf 102264782405656))) (node (node (node (lf 9961593097067841052678) (lf 12482797626) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 31339772796951) (lf 53332287332377) (lf 3408159)) (node (node (lf 50031738724379) (lf 136355683172466) (lf 50031738724379) (lf 50031738724379)) (lf 811075) (lf 121510733389981) (lf 3342667)) (node (lf 56628003282983) (lf 6241755211) (lf 1044962122311188646) (lf 3309941)) (node (lf 26941189349415) (lf 63227757764691) (lf 134156727894194) (lf 102265050841116))) (node (node (node (lf 1543675923) (lf 1876035) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 136903762043033) (lf 3162411)) (node (lf 120409073901723) (lf 47834057990151) (lf 6376054863) (lf 3178841)) (node (lf 1384489) (lf 44535523139655) (lf 1925227) (lf 3473789)) (node (lf 3288719405) (lf 1744981) (lf 1117027413064843444) (lf 10603749406)))) (node (node (node (node (lf 4764917767) (lf 15704342563) (lf 4764917767) (lf 4764917767)) (lf 32439150206995) (lf 48934106587159) (lf 2040033)) (node (node (lf 47832447000599) (lf 133055269191766) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628740264) (lf 121510733439179) (lf 3359035)) (node (lf 87421510402190) (lf 14027399367) (lf 106994141352965631956762658) (lf 3359079)) (node (lf 10994520702001000833058) (lf 1712209) (lf 893005) (lf 123154966773776))) (node (node (node (lf 1663131) (lf 102266795671606) (lf 1663131) (lf 1663131)) (lf 3825639445) (lf 972895731106496662) (lf 3178761)) (node (node (lf 1253401) (lf 15436914790) (lf 1253401) (lf 1253401)) (lf 103916332548268) (lf 6510321749) (lf 3227973)) (node (lf 811043) (lf 120410416455883) (lf 57731273482311) (lf 3285391)) (node (lf 7315234859) (lf 123709085573325) (lf 64329148555347) (lf 119856968712216))) (node (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (lf 1396146674501730326) (lf 66526963769369) (lf 3522847)) (node (lf 50031738707987) (lf 1745097) (lf 8265136760400524181660) (lf 3457359)) (node (lf 56628540137479) (lf 5436448781) (lf 8121032807) (lf 3408249)) (node (lf 1360113478899417102) (lf 63227757748243) (lf 133605831098546) (lf 119857237147676))) (node (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 8120639543) (lf 136904298930377) (lf 3359023)) (node (lf 1279072873654468620) (lf 98531217821732469624815622) (lf 1843297) (lf 3473755)) (node (lf 7046832169) (lf 44535523106831) (lf 1630362445917470794) (lf 3383707)) (node (lf 401455) (lf 6241853525) (lf 66528305946681) (lf 123155906297886)))) (node (node (node (node (lf 40133852274697) (lf 102266258800686) (lf 40133852274697) (lf 40133852274697)) (lf 63225878437907) (lf 52232641470535) (lf 3195139)) (node (node (lf 30238650327047) (lf 15369715802) (lf 30238650327047) (lf 30238650327047)) (lf 172627285393450) (lf 120960977617050) (lf 3506491)) (node (lf 10671562897) (lf 14564335817) (lf 133056343867619) (lf 3506535)) (node (lf 11745468587) (lf 53331750412361) (lf 130307833233612) (lf 128652524994576))) (node (node (node (lf 17043571204103) (lf 119858981978166) (lf 17043571204103) (lf 17043571204103)) (lf 12685058227) (lf 53332287348821) (lf 3211543)) (node (node (lf 10330573028832560988168) (lf 16242221170) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 21475295280) (lf 6510321693) (lf 3162439)) (node (lf 1482921) (lf 14698520779) (lf 1612345848116297766) (lf 3457393)) (node (lf 12684992683) (lf 123709085573265) (lf 1666395641519816754) (lf 126454038577176))) (node (node (node (lf 11745353871) (lf 128655343566906) (lf 11745353871) (lf 11745353871)) (lf 101717107859607) (lf 123709622509781) (lf 3260709)) (node (lf 10671595675) (lf 1876181) (lf 1008927826794610844) (lf 3162451)) (node (lf 100617059377319) (lf 15906480331) (lf 66527500754985) (lf 3506553)) (node (lf 96218744414351) (lf 120410953392339) (lf 7852679221) (lf 126454307012636))) (node (node (node (lf 15944596496403) (lf 13825253454) (lf 15944596496403) (lf 15944596496403)) (lf 3825541145) (lf 9150593986187843141784) (lf 3522863)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 1585320401457348696) (lf 3211615)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 130307900334283) (lf 3506559)) (node (lf 3288670225) (lf 7852433429) (lf 1693419988130136120) (lf 128653464518686)))) (node (node (node (node (lf 1171597) (lf 119858445107246) (lf 1171597) (lf 1171597)) (lf 133602945179827) (lf 12617996333166656798742) (lf 3326211)) (node (node (lf 100615985504407) (lf 136354072559706) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 1810525) (lf 3408193)) (node (lf 15100780697) (lf 1663051) (lf 860261) (lf 3309929)) (node (lf 15772000427) (lf 53331750412305) (lf 7315726385) (lf 86871619387416))) (node (node (node (lf 43433863553039) (lf 126456051843126) (lf 43433863553039) (lf 43433863553039)) (lf 16443220149) (lf 53332287348761) (lf 3375389)) (node (node (lf 7969822186296669536392) (lf 133056342933606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 21475295280) (lf 123709890978005) (lf 3162443)) (node (lf 1876149) (lf 15772278987) (lf 128108608413863) (lf 3359091)) (node (lf 15906349229) (lf 1008921229322158224) (lf 134706483716275) (lf 86871887822876))) (node (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 101167352135830) (lf 136904298930391) (lf 3211559)) (node (lf 14698127515) (lf 56630151028807) (lf 6510338079) (lf 3359063)) (node (lf 100067236446375) (lf 15906611405) (lf 136904835915977) (lf 3375485)) (node (lf 96768768688270) (lf 119861130461395) (lf 136905641320661) (lf 10603487262))) (node (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 94300641405253634983526424) (lf 52233044189259) (lf 3391797)) (node (lf 1288081172555055126) (lf 1646665) (lf 15101305041) (lf 3440993)) (node (lf 15637815465) (lf 114912858300559) (lf 129758144512170) (lf 86871082516496)) (node (lf 97318524493969) (lf 14832836821) (lf 16711884985) (lf 12214255651))))) (node (node (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 1761367) (lf 25502318684)) (node (node (lf 17044108140551) (lf 15369683030) (lf 17044108140551) (lf 17044108140551)) (lf 136901614280857) (lf 12765570287955625000986) (lf 3506487)) (node (lf 10671579279) (lf 7047094345) (lf 1859683) (lf 3162467)) (node (lf 58827026571307) (lf 114363102478478) (lf 893035) (lf 113259361976336))) (node (node (node (lf 1400975) (lf 128654538260526) (lf 1400975) (lf 1400975)) (lf 133053390684339) (lf 118211661586583) (lf 3514795)) (node (node (lf 117658348617879) (lf 133055940280416) (lf 117658348617879) (lf 117658348617879)) (lf 102816283967642) (lf 6241869909) (lf 3547567)) (node (lf 319523) (lf 12175256455500821782594) (lf 1941733) (lf 3457387)) (node (lf 1053944579064430763) (lf 5436416017) (lf 202317387923504) (lf 10201096216))) (node (node (node (lf 9961593105863934074886) (lf 113262180548666) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 31339772698647) (lf 66526426865689) (lf 3440927)) (node (lf 32437673615379) (lf 630857) (lf 123709890928797) (lf 3359055)) (node (lf 56628540153895) (lf 7315497035) (lf 127558852591782) (lf 3342709)) (node (lf 26941189349391) (lf 63228026200147) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 5570207763) (lf 15435874371) (lf 5570207763) (lf 5570207763)) (lf 3825655861) (lf 136904298930389) (lf 3244331)) (node (lf 14698373275) (lf 56630151012359) (lf 6376054815) (lf 3211609)) (node (lf 3825541159) (lf 52232238784587) (lf 59930565173323) (lf 3506557)) (node (lf 3288719401) (lf 5973385299) (lf 2039929) (lf 113260301500446)))) (node (node (node (node (lf 4765048839) (lf 16241279011) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 52232775721031) (lf 2031840)) (node (node (lf 30238650327059) (lf 136353804124246) (lf 30238650327059) (lf 30238650327059)) (lf 1116994424494424216) (lf 121510733373595) (lf 3391803)) (node (lf 10671595673) (lf 14564270279) (lf 106994141370980030466244642) (lf 3408231)) (node (lf 10994736874783114616866) (lf 53331750412365) (lf 892973) (lf 9664503824))) (node (node (node (lf 1663147) (lf 12214362166) (lf 1663147) (lf 1663147)) (lf 7852204085) (lf 118761685827734) (lf 3211535)) (node (node (lf 48932092846101) (lf 15704342629) (lf 48932092846101) (lf 48932092846101)) (lf 103916332548252) (lf 53332555767837) (lf 3260741)) (node (lf 434217) (lf 129206509478091) (lf 57731273482279) (lf 3375473)) (node (lf 3288702989) (lf 114912858316945) (lf 64329148555315) (lf 123155503644696))) (node (node (node (lf 96217938927759) (lf 12483076154) (lf 96217938927759) (lf 96217938927759)) (lf 1396146124410372118) (lf 66526426767385) (lf 3178789)) (node (lf 10404224882845128286226) (lf 1876169) (lf 1008927827197329564) (lf 3490127)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 7047274569) (lf 3424633)) (node (lf 1360113478899384334) (lf 102157552558725185994768402) (lf 2007157) (lf 123155772080156))) (node (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 66524279136281) (lf 136904298930329) (lf 3408175)) (node (lf 12684861595) (lf 118211393167559) (lf 53332555800657) (lf 3490139)) (node (lf 7046897705) (lf 43435743043599) (lf 1630362445917470762) (lf 3408255)) (node (lf 3288719377) (lf 7852466261) (lf 66527500640313) (lf 10604027934)))) (node (node (node (node (lf 9740061028098951421958) (lf 11677491246) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 92487031301390908245950482) (lf 52232641470487) (lf 3227907)) (node (node (lf 47830836371463) (lf 126458467762266) (lf 47830836371463) (lf 47830836371463)) (lf 172627285393434) (lf 120960977551514) (lf 3522875)) (node (lf 15100797081) (lf 15638077641) (lf 133056612303075) (lf 3539303)) (node (lf 129204361732267) (lf 5436465225) (lf 130307833233580) (lf 133050571571216))) (node (node (node (lf 43431850270727) (lf 123157516910646) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 66526426882133) (lf 3424537)) (node (node (lf 10268893333) (lf 16643981413) (lf 10268893333) (lf 10268893333)) (lf 2621496) (lf 6241820701) (lf 3211591)) (node (lf 1876137) (lf 15772262603) (lf 1612345848116068390) (lf 3482023)) (node (lf 15906218155) (lf 123709085556881) (lf 1666395641519685682) (lf 128653061865496))) (node (node (node (lf 13892837519) (lf 133053390143546) (lf 13892837519) (lf 13892837519)) (lf 100617327796375) (lf 136903762043093) (lf 3309861)) (node (lf 102815008792731) (lf 125358554317000) (lf 6510338139) (lf 3195219)) (node (lf 127005338443943) (lf 14832771277) (lf 8121032777) (lf 3539321)) (node (lf 792729753094504590) (lf 133605092925651) (lf 8121131093) (lf 128653330300956))) (node (node (node (lf 29139004497941) (lf 15369617486) (lf 29139004497941) (lf 29139004497941)) (lf 8120639529) (lf 9150593986187708924056) (lf 3162419)) (node (lf 1302559) (lf 117661570236615) (lf 1585320401457348688) (lf 3318163)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 130307900137643) (lf 3539327)) (node (lf 401449) (lf 14564368595) (lf 1693419987324829752) (lf 133051511095326)))) (node (node (node (node (lf 1269901) (lf 123156980039726) (lf 1269901) (lf 1269901)) (lf 133603213615283) (lf 12617996332616565440534) (lf 3350935)) (node (node (lf 118208171548823) (lf 15033213024) (lf 118208171548823) (lf 118208171548823)) (lf 846779546229620890) (lf 53332555817045) (lf 3440961)) (node (lf 15100780689) (lf 50033081294923) (lf 893029) (lf 3342697)) (node (lf 12550791339) (lf 5436465169) (lf 7315529777) (lf 10200834072))) (node (node (node (lf 25840603750407) (lf 128655075131446) (lf 25840603750407) (lf 25840603750407)) (lf 16443154581) (lf 66526426882121) (lf 3490077)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 581699) (lf 123709890977997) (lf 3195211)) (node (lf 125356406571176) (lf 15772377291) (lf 127008828350631) (lf 3391859)) (node (lf 15906218125) (lf 1008921229187940496) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 44533509398543) (lf 14630469699) (lf 44533509398543) (lf 44533509398543)) (lf 828762948696850582) (lf 123709622509721) (lf 3309863)) (node (lf 120409073885339) (lf 56630687899719) (lf 6376087639) (lf 3408215)) (node (lf 126455515512999) (lf 14832738445) (lf 136904835915945) (lf 3391869)) (node (lf 96768768655502) (lf 133055269994707) (lf 136905641320629) (lf 95668115193886))) (node (node (node (lf 116560313385109) (lf 136353267253326) (lf 116560313385109) (lf 116560313385109)) (lf 136901614297269) (lf 51133398278219) (lf 3359031)) (node (lf 1288081172555055118) (lf 5436416071) (lf 1843421) (lf 3473761)) (node (lf 15637881001) (lf 114912858267791) (lf 129758144315562) (lf 95667175669776)) (node (lf 97318457409704) (lf 16443449557) (lf 1121530463204868280) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a463c3db0851 0x1dfa464c78d03de 0xdca465c1f903da 0x14ca466c39b09b6) (w 0x10aa467c2bf058a 0x14d2468c25d0b7e 0xb5a469c127025a 0xc341c348d5862a)) (q (w 0x232c2d448d78716 0x236e01c81cc91b3 0x1a6c46ec76d0e19 0x1db432148df8a72) (w 0x22a2470c69b0c87 0x1a6a471c8a30a9a 0x238415c48e58eda 0x23a606580fc91cf))) (q (q (w 0x23ae02983af070d 0xaec476c6290d49 0xaec31386a291df 0x1d443a748f18c96) (w 0x17cc47ac69f11e7 0x1d3c3a8873291ef 0x23ee0fc82ba91f3 0x150247ec0cb1099)) (q (w 0x118c16b48ff8a22 0x24063b6866c88c7 0x1bf63a787510df9 0x137427c474f89f2) (w 0x24162a685f09207 0x241e44b80cb10a5 0x182a484c6430df1 0x2436313890b8eea)))) (q (q (q (w 0x2446080890f8c96 0x244e315876b0c15 0x1db43a549158e96 0x24663b686f8922f) (w 0x1daa48dc9091205 0x182c37c891d8eda 0x1d2a490c4f9123f 0x2414299892391ba)) (q (w 0x1db434649258a9a 0x24a61d4877c924f 0x4c435886f70cad 0x1c4a496c2c91257) (w 0x24c629c892f8c4a 0x3f2499c17504b9 0x2454482491b9236 0x24de48e874a926b))) (q (q (w 0x19b249cc74b0be5 0x245c33f466d91ca 0x24ee19c8490922f 0x97249ec9150be5) (w 0x5e42b1493f84ca 0x250e1ed84909283 0xe244a2c35111a9 0x25263b6872e928f)) (q (w 0x153430585a90ed6 0xebc1d982d69297 0x253e314864c929b 0x9724a8c1a103c1) (w 0x240439749538442 0x255e11082a092ab 0x19224acc1ed0575 0x182a4adc6710e6e))))) (q (q (q (q (w 0xb6420c495d89b2 0x2586041825c92bf 0x258e29c814104c5 0x22024b2c3a909f1) (w 0x22424b3c4d709b2 0x259e4b3888309be 0xe2a4b4c0cb01fd 0x9424b4947928e)) (q (w 0xcec4b6c38b12d7 0x151c0bf825a92df 0x153446c497182b2 0x135c26e87ea91b3) (w 0x224427187ec92e7 0x62c0e6497392e6 0x17be2f785a892eb 0x1be439782bb09f2))) (q (q (w 0xbd444b49778d36 0xed41c449799102 0x19de3ac867692f7 0x25f609882170c9e) (w 0x9224bfc0a30219 0xffc2e1498184da 0x17924c1c3d70856 0x1764302423b8476)) (q (w 0x7a42ac85a4930b 0xc3418a842e83d3 0x26264a4870c930f 0x23e42d2498b8b46) (w 0xa42bf498d8bee 0x224080498f83ba 0x264e11982229323 0x73a4cac9270d35)))) (q (q (q (w 0x19244cbc6250ce2 0x1d2435649998202 0x1bc625d82c90de2 0x4024cdc15b0a85) (w 0x1bea4cec2b911c2 0x267e27b875f0ec2 0x1d724d0c0551025 0x1c0c38049a38c56)) (q (w 0x13dc4d3c6a3134b 0x26ae39b86cc9353 0x19cc367c7030d9d 0x188e31186828ce7) (w 0x1a72341c90909ed 0xae4484c75f0ec2 0x26be26f87ea935b 0x1be44d8c76d0dd1))) (q (q (w 0x26d63b0868e9367 0x26c43ae49b78c8a 0x26a64d482b89373 0x4c4319872d0ca9) (w 0x187c359407b80f6 0x26ee17a83828c67 0x118a4dec7710c15 0x16c438446388b2)) (q (w 0x139444049bf903a 0x189433849c189c2 0x265e4cb86a09387 0x21ba4e2c05710e5) (w 0x271e4e284d900ae 0x272626d84e51105 0x99412649c7938e 0x21cc19d80309397)))))) (q (q (q (q (q (w 0x206c26c881e939b 0x27461d682d6939f 0x274e3f384e710dd 0x274c27484e50fd1) (w 0x228426b889493a7 0x275e3b6867e93ab 0x1a6a4ecc8f50be9 0x277612689db93ae)) (q (w 0x1a1a4efc207052d 0x1d4437046878c4e 0x278e3b686dc93c3 0x1cea323c6230c8d) (w 0x1a9635285a90c52 0x1a1e3258687049d 0xae44f2c9130d35 0x27a639b877293cf))) (q (q (w 0x73c338c60b0ce2 0x19d6314867493d7 0x9b444749ed839e 0x56c13149ef9066) (w 0x20cc21d884293e3 0x278c37c49f3906e 0x27de3b0875e93eb 0xa5a313c6270c95)) (q (w 0x27e634d862b0d1a 0x9b445449fb8572 0x1d6c32849fd906e 0x972345c1310d16) (w 0x16c0ee49ff850a 0x280e443813e9403 0x1962502c6a90591 0x24aa30fc1310c3e)))) (q (q (q (w 0x78232cc2c9045a 0x281e0cf892b80b2 0x125a504c6c706ed 0x13643f64a0b8676) (w 0x14a42e24a0d89ce 0xe2a508c523141f 0x285624d8a13884e 0x285e151802b0541)) (q (w 0xa9a50cc91f09ed 0x269c15c4a1b804e 0x213426c8848943b 0x28860cf881e943f) (w 0x2822511c0550219 0x6842bf4a098c56 0x282650486f8944b 0x15f2513c05b0219))) (q (q (w 0x265c15c4a298a22 0x28ae26c84f6932f 0x1be4516c76d0d8d 0x28c63b086ea945f) (w 0xbbc1c446df8dbe 0x28d64d586489467 0x28de3ef84e71035 0x28e61c480290705)) (q (w 0x28ee3f884e7110d 0x28f640c84e90fbd 0x22024d7c9af0fd1 0x26be4d784e709c6) (w 0x151a51fc33b0921 0x56c0f04a4182b6 0xbec522c02f1487 0x291e02c8389070e))))) (q (q (q (q (w 0x2272503ca070fc5 0x14da524c7f909c6 0x13a443f4a4b8a9a 0x139c4474a4d8ff2) (w 0x23c40804a4f8ff2 0x22dc345827c91e3 0x220c26e87e884fb 0x13743f9468b941a)) (q (w 0x14243fa4a519146 0x229252ac7f714a7 0x13744538a578a12 0x13744504a5994aa) (w 0x14a42e14a5b8fe2 0x67c0ee4a5d8a46 0x1f52530c05914bf 0x298e42987f30182))) (q (q (w 0x192c532c7030ee9 0x299e31287348c97 0x29a640d843b1055 0x29ae3e784ab1121) (w 0x29b60da81bd0afd 0x29be29383590b31 0x29c616682d1077d 0x1d2c539c76d0e41)) (q (w 0x29de0c5829894eb 0x126a53cc1eb0575 0x25542d24a7b8782 0x1d063a8874094fb) (w 0x1cf253fc9490e41 0x23943904a818eda 0x2a0e2b782b70e43 0xada542c6290e85)))) (q (q (q (w 0x2a263038a879212 0x2a2e2b68a730eb9 0x1cf2546ca810e5d 0x8e415149a39346) (w 0x27dc3a64a8f8466 0x2a4634d82b68e9b 0x22424fcc9f9056d 0x1842549c87309c2)) (q (w 0xc3278a958eb2 0x2a660c38a978262 0x1cfa54dc5d10ff1 0x2a043a54a9d8ec2) (w 0x17d4208824a953f 0x18ac310874b0d02 0x17d2208c73d0e7e 0x105c204824b122e))) (q (q (w 0x14e2208c4110b6e 0x1d8438744178282 0x1a6c15c46818e7e 0x1cfe13688c28e7b) (w 0x245e0e6866d0571 0x81c12c4aa183d6 0x184c308800284b3 0x184e18682fa8c23)) (q (w 0x1cc2387c9b50e1d 0x2a963048aa393ee 0xe1a553c5d10b6d 0x2a42309c38b0c26) (w 0x934548c67f0c56 0x1a3c3b0866e9553 0x9ac13687ba9557 0x2abe4ca8298955b))))))) (q (q (q (q (q (q (w 0x21f2558c26d1025 0x20c2559c8a709b6 0x21fa55ac83709b6 0x21c255bc8a909b6) (w 0x2a4e54984d709b6 0xa6a55cc1490499 0x5240e84abb8426 0x18a63148696957b)) (q (w 0x43255fc5d10c0d 0x52429c4ac18106 0x145629185149587 0xa5c562c9270eb9) (w 0x2b263128684958f 0x2b2e015802d0b05 0xe2a566c1850531 0xa42c14acf8672))) (q (q (w 0x1042569c02715a3 0x21ba208c2130ba2 0xce456ac87309b2 0xaea56bc9c912ce) (w 0x15342fb4ad984da 0x1b1e4a486c695b7 0x1f9a4a4c6250d41 0x1fb256ec4db09ba)) (q (w 0x2b7656e887309d2 0x1cd256fc9730672 0x2b8615d89499292 0x1f82571c0330399) (w 0x16e2572c83709ba 0x38c24d4ae78426 0x2b564e48ad495d3 0x92a575ca7d0399)))) (q (q (q (w 0x193a576c2b713b6 0x2bbe09886d50eb2 0x2bc640f84dd0fbd 0x2bce45284dd0fe9) (w 0x1a4c57ac7370e4d 0x6d40dc81dc95ef 0x2bee0b981dc95f3 0x2aea564cac90e25)) (q (w 0x5240c585390e1e 0x84c14b470f8a12 0x2bf60c585709577 0x15ba391c7610e45) (w 0x15ca57bc29915ee 0x18a414a4aff8a12 0x25564aa81cc9603 0x2132581c0571569))) (q (q (w 0xa9a582c84709b6 0x5241244b0781ca 0x212c26b884c9613 0x228c26b88969617) (w 0x229426b8898961b 0x228c26d8878961f 0x2c4e1368ab69623 0x1aa436ac7590da9)) (q (w 0x2c5e16483cf162b 0x1aa435ec7590d79 0x126a58cc2c9064e 0x161c3044b1b8672) (w 0x2c7e46585a4963b 0xb5a590c9e30e5d 0x10c421582ef08aa 0x116c177842e9647))))) (q (q (q (q (w 0x2c9e1ed849a964b 0x1c42594c5870b4d 0x29f40e74b2b8ea2 0x24ce499815e94fb) (w 0xe2a596c505070d 0x941c34b2f85ea 0x2cce25f82d69663 0xb5a59ac4bf0921)) (q (w 0x261c2158b3787fa 0x16c1c34b3986ae 0x1a2454285b89677 0x10aa542c24f0a12) (w 0xd4c24a4b3d861e 0x2d0609c8204967f 0x2d0e22a845b05ad 0xa3a236c46d05ad))) (q (q (w 0xfe416b428f8266 0x2d1e02888ca968b 0x16940e5852f0add 0x1894397866f0e4e) (w 0x1a3c349862b0c42 0x62c2c382990d1a 0x189625e8b328c43 0x80610181330401)) (q (w 0x14da101c37b0851 0x782337c5a91312 0x2a2c30447278346 0x27461d889d09517) (w 0xe2a5a4c9550b4d 0x5d40af4b4b80b6 0x2d3e4998262969b 0x2d4643b84e11129)))) (q (q (q (w 0x18ac5a9c75d0c11 0xc54a86a896ab 0x540088a958592 0x2cc05a807900ea) (w 0x8241088a96802b 0x2d5e11e85e480f3 0x2d6643f84e11139 0x2d6e41a84e11061)) (q (w 0x1eb257bc18b15ed 0x98a5aec7a909c2 0x137c4374b5f8442 0xa9a5b0c9c110e2) (w 0x175c4964b638442 0x13944454b658bb2 0x13943c34b6790f6 0x139440d4b698f12))) (q (q (w 0x5244144b6b9032 0x92c1268213117a 0xaec34d862b0cfe 0x206c26f881c8c57) (w 0x1eac26f87ac96db 0x204c13587a096df 0x9ac0a487b496e3 0x2dc6125824f16e2)) (q (w 0x161c5b9c4ab0c11 0x144e291851296eb 0x2dde43d84db1149 0x2de640c84db103d) (w 0x13d25bdc30f05ed 0xb442684b7d943a 0x1c0c39c44cf899e 0x2dfe1ed842a89a3)))))) (q (q (q (q (q (w 0x12545c0c4010b85 0xce41c14b8387b2 0xb8c40c89d1170b 0xb644118511104a) (w 0x2cf659e8430970f 0x276e12589db0575 0x2e2640980390f01 0xd7e1ab835f00c5)) (q (w 0x2e2e0f181dd1195 0x3f259fcb3f0935 0x17325c6c4e70116 0x14fc28a4b8f8442) (w 0x2e4e3b086449723 0x1dba5cac91f09e9 0x182c2428b979462 0x2e6e26b84a31733))) (q (q (w 0x2e76009827b0169 0x151a5cfc31f1529 0x12425d0c317061a 0x4025d1c495005a) (w 0xada323c24b0c8e 0x2d5437449d993b2 0x15e41534b55890a 0x15b25d2c0e50936)) (q (w 0xc4c00d4ba78b0e 0x27d64fa84f89753 0x2e4c3754bab883a 0xf2c1e18a949727) (w 0x14cc2a8814e8787 0x119c2364bad8a72 0xc94061848888cf 0x243648686ee88db)))) (q (q (q (w 0x2ebe11b823d0541 0x17da5d8c0c101f9 0x1d3e2a6844d0e9e 0xac5d9c357092d) (w 0xcec02c81dd070e 0x2ede17a8430976b 0x7825dcc4a30911 0xb45984afb95f6)) (q (w 0x121c4d984f49663 0x182c32580fe9367 0x187434c86c48c97 0x17da5ddc0030652) (w 0x2efe3d08bbd84f2 0x17da5e0c0510711 0x13443804915922a 0x2f0e11085c489a3))) (q (q (w 0xe1a5e2c22f056d 0x2f143024bc78676 0x153c1d285a2978b 0x2f2e2ee85629793) (w 0x2f3627c8a2f06e5 0x2442487c90f01f9 0xe6c2d14bcf8076 0x2f4e2528b9497a3)) (q (w 0x13e25eac1a516c5 0x1db437c8bd78736 0x243a5ecc60b0ed6 0x29943714bdb8196) (w 0x2f7620e8a658c16 0x2e525efc76f0c15 0x2f6c40a4be1896a 0x2e525f2c7df17c7))))) (q (q (q (q (w 0x13442d14be78946 0x1d843b74be989ea 0x180c3afc60b0ebe 0x1ace35982c897d7) (w 0x15825f6c1210efd 0x94c2ff85990266 0x177422b85c70856 0x138c5f24bef85a2)) (q (w 0x29b42cc4be58fbe 0x138c5f18221142e 0x10ac04180a30fbe 0x2f8e168882307fe) (w 0x12845dd890d0915 0x1a6436d83d11366 0x21c04280030c3a 0x10ac22c87a117ca))) (q (q (w 0xf942b287fb102e 0x1f7c06584d7080e 0x20c5f2490d902a 0x9e43a7490d921a) (w 0x10ac1c684590f42 0x243402b80a3070e 0x1d3e412836309ae 0x243630589e90e25)) (q (w 0x27a62a689b38a66 0x28c16c87df09c6 0x208c5a18b230852 0x2843d04be5904a) (w 0x10cc226842b17e3 0x8845f2881f0e9e 0x2f8c2e185c70a0e 0x16ac4118bef1056)))) (q (q (q (w 0x135c5f3474f85a2 0x4d42b085fe97c7 0xa2a5f2c2231326 0x4cc2b085ff0172) (w 0x10ac5f2821f0b32 0xb442ee84570b8e 0x1d2c55885f297df 0x141c299870d0eda)) (q (w 0x16642a681b70b06 0x173c1ff842905b2 0x2fce41282d11046 0x153429989230bed) (w 0x246433f4923904a 0x2fd602b810c9233 0x248a5fbc9090c11 0x2fe6137843105b2))) (q (q (w 0x109405280570715 0x10cc22c87a117f2 0x2fcc2e185071026 0x2fee3b9860a97f3) (w 0x27a44124bfd8e6e 0x10a416c84d713d3 0x1be41c684f697ff 0x19fc019876d070e)) (q (w 0x204c558824b0c8e 0x141c5fc8bfe8c8f 0x2fbc4158bf30b86 0x19fe40e874f1046) (w 0x1cdc3428ab10495 0x204c2a685330e26 0x14ca5fcc083104a 0xb645fc498b9316)))))))) (q (q (q (q (q (q (q (w 0x207c5a18b230852 0x171c28382070cfe 0x2fbc4158bf30b86 0x207416888230e9e) (w 0x183402683be8cff 0xbec1c1838b05a2 0x2fbe04c81008e9f 0x168c39acbfd0e69)) (q (w 0x1d3c415854d17e7 0x2db417d8383071a 0x19fe41285850cfe 0x207c3a7c4e117b1) (w 0x208c21484331686 0x24745a94bf985a2 0x2ffe37c84f6923b 0xe6c600c4a31431))) (q (q (w 0x207a602c4e11807 0x30166028c078c1a 0x2f72604c7030dc5 0x24743054bdd8132) (w 0x302e25587c0923b 0x170c606c50713d1 0x160c28389b2981f 0x208c2cc854d036e)) (q (w 0x304640c84e105a2 0x168c5f6c39f17d9 0x14cc386876d0e5e 0xb8c6084c138a9a) (w 0x2fe440d8c051056 0x207433f881905f2 0x45c054467f904a 0xa6c314877697f3)))) (q (q (q (w 0x2b143044c058c16 0x205460ac2971823 0x171c05f820701ce 0x126c248849d0802) (w 0xbe233fc5850cfe 0x209260bc429067a 0x1d845ef4c19926a 0x30763af86049837)) (q (w 0x170c2e7858516da 0xffc60b833f0aea 0x15d633f85750b86 0x19fe48288f90b45) (w 0x1a2247cc8ed056d 0x92c3bb8c1f8d4e 0xa142ff4c218c16 0x309648f84f09847))) (q (q (w 0x161448e4c27871a 0x24f6558893c9853 0x2f2c2a1825702b9 0x4cc2cc4c2b8a22) (w 0x208c168842b1856 0x14442e185cd07fe 0xcf417b4c2b8aea 0x2f2c616c5830a82)) (q (w 0x16642888133036e 0x170c41182d11856 0x10a22bac5750a22 0xe6c27b4bcb85f2) (w 0x30be21984289857 0x2472618c2fb0705 0x30ce2c284a309ae 0x1f7a61ac39b0b4d))))) (q (q (q (q (w 0x169430584e3168e 0x1db439b872f0ee6 0x1534299870d0e26 0x160c283860d1056) (w 0xe1c16c8825004e 0x44c3ef470d8706 0x18342f247138f82 0x206a5a3c823046e)) (q (w 0x14cc21982e30856 0x1d443a587110bee 0x1dac3b880830eda 0x204c558860b1842) (w 0x4443ef4c218a9a 0x232c25580cb0f82 0x1a5c2d28609052e 0x1db4353872f0eba))) (q (q (w 0x2054305876b0eee 0x20ac2a68c210442 0x2d1c2e185070c1a 0x20642708825040e) (w 0xd64619881f0e1a 0x15d441182d706aa 0x173c49e4b478b0a 0x57c12d493d8a9a)) (q (w 0x179409a893d1843 0x171c306882b0476 0x1c3440c84e1168e 0x20941ac83550b0a) (w 0x207c411857505ae 0x4d40af470d9866 0x124440e493d84b6 0xd741aa870d168f)))) (q (q (q (w 0x1c36411857505ae 0x150c0ac81a50445 0x8dc09f85e50abe 0x14442e185cd0b06) (w 0xb5c1aa85930e1a 0xa522bac8230aea 0x267c30445939822 0x267e619881e8e1b)) (q (w 0xb8c2d18b210831 0x27d420c4b218736 0x160a4fac39b09b2 0xd7424b85bb0056) (w 0x208c1ec82d706aa 0x30462ba899f103a 0x1f7c619c09901f9 0x1f0435380d90c9a))) (q (q (w 0x30a430584b50eee 0x125c05f84d91026 0xf6c40d835506ba 0x20741ec82d7103e) (w 0x308c4118575133e 0x10f43d084331822 0x1c24287898b0a96 0x10d416486b10dee)) (q (w 0x205c1e089f50872 0x20843fd85ab0aca 0x30c440c839b05c6 0x207c1aa83590682) (w 0x206c41183d905ae 0x15d44cf881d07b6 0x2062326c585104a 0x29a42a68b211862)))))) (q (q (q (q (q (w 0xd541ac864d1056 0xf6440d82d709b2 0x207c4cf881d07b6 0x15d41e085851046) (w 0x267e306864d904a 0x27d6409826f1229 0x1f7c2d284e30e69 0xe1c02680571196)) (q (w 0x304609087a09643 0x17dc611c8cb04f2 0x30a6397874b0b4a 0x232c5a9811f1815) (w 0x1dac3b6872f0b4a 0x2c8440c84e10c16 0x20942a683db103a 0x1c1c3ac86a89643))) (q (q (w 0x175c2878c0b8592 0x168c4828533072e 0x1c0c397874b0e2a 0x106436e86e30eda) (w 0x262a36ec2e30a9a 0x1bdc1cf87090a1e 0x1e8409086b10efe 0x10fc21b84410592)) (q (w 0x20645b582e30dba 0xd64590881b1862 0x1fec40b834106aa 0x16142b285ab1042) (w 0x153432685750782 0x1b76412899f1056 0xb5c1eb833d1861 0x1b8e41186dd0aea)))) (q (q (q (w 0x2c8620c89e31851 0x12ac5aac31d16a9 0x47428387c10b06 0x2c8422087a11826) (w 0x6dc371881905c6 0x2db440d854d0b32 0xb5c1ec881d07ae 0x267c41586dd1046)) (q (w 0x15d41e088250c9a 0xe345f9464d8b0a 0x2db432685850a9a 0x1b7416b83d907ae) (w 0x267c41585751046 0x1534299464d904a 0x1b8e0ac85428dbb 0x8742e2499f8abe))) (q (q (w 0xac24b4b218bbe 0x6dc5aa85829827 0x160a5aac2d10b32 0xd541ae8c139826) (w 0xb2261bc3d905ae 0xe6c50c46ad8d5a 0xd644dd88191873 0x193416b83dd06aa)) (q (w 0x208c25184d708f2 0x135c2518b550aea 0x193428883c10b0a 0x2d5660388230aea) (w 0x2d5461bcc371039 0x193428885751046 0x6dc2b18c2c96ab 0x25042a44c2d8266))))) (q (q (q (q (w 0x306c34749418a82 0x32c60dc2990d1f 0xac40a810d0fbe 0x160c0c28027034a) (w 0xb5c40c835509c2 0x208c1eb82f5084e 0xa8a61dc5110aea 0xf742ba4c3d847a)) (q (w 0x14444a08c3b08f2 0x30fe5aa864d1046 0x30fc1688c2d0b31 0x208c28889411876) (w 0x208c61b8b550c9a 0x15d632685110aea 0x19363b684a317fd 0xcc02889110fbd))) (q (q (w 0xe341d483870efe 0x1dac3b686f909ee 0xcbc26b84a30c16 0x2f8c219842b0106) (w 0x10cc3a7881896ab 0x208c16b8b551796 0x13b45bc860a8e9f 0x13c438087030eea)) (q (w 0x2de45e5839b0866 0x12741ab8b311032 0x207459f83330922 0x208c16b84ed0e9e) (w 0xb64216474f980e 0x1db437c8a2a885b 0x182c1c687758ed6 0x206c26c832f1862)))) (q (q (q (w 0x2e7c049841e9457 0x143c29c814d0786 0xb2435886f70e12 0x13c44668439086a) (w 0x1be437087110d9a 0x1dcc3b687510e6e 0xb8c26c876b0ee2 0x2064049c60b0736)) (q (w 0x20843fd88171456 0x208c16b83410aca 0x206c26c8813104a 0x1dd43054b558946) (w 0xd5c61888190736 0x20741998491093a 0x208c16b84d916aa 0xcbc61847759036))) (q (q (w 0x301a5aac2d713a2 0x1dd63a785ab0eea 0x207459ac3331669 0x2eb40038538973f) (w 0x1bdc384865f0a1e 0x10e421a82c90d62 0x1c4436684f106ee 0x1db43a887370df2)) (q (w 0x205c3b587710ee6 0xb8c26c88210ff6 0x5e42b04bad8736 0x20645d6860a97ff) (w 0xd042b285ab1456 0x206c26c8241104a 0x257440d4a2b8946 0xd5c6188819175a))))))) (q (q (q (q (q (q (w 0x20741998491093a 0xd042b285ab1456 0x1d3c40d882305ae 0x1d3e3ba8241104a) (w 0x1dd62ef821d0b8d 0x204a3a7c74f180d 0x20843fd88170126 0x257606584888127)) (q (w 0xb642148027128d 0x1dc43a887110a66 0x141c2bf88230c16 0x208c16b832f0af6) (w 0x20ac2a684d70aea 0xac59f4a2b903e 0xcbc2bf8a2b103a 0x28ae41182d70aea))) (q (q (w 0xb74358c6b10591 0x141c32b85330dee 0x17640b585c30262 0x17dc2d485cf0bae) (w 0x1d5438a8739120a 0x13c42c787010e06 0x1c561cd854d17d2 0x128c40e83330921)) (q (w 0x2f2c2198715093a 0x207c515881916f2 0x209441087fb102e 0x20ac41182d70682) (w 0x138c30547398e9e 0x28ae01383868eab 0x2eb619783ad0afe 0x9bc3aa89370bed)))) (q (q (q (w 0x24de28385c284df 0x170c2e682370bc9 0x20ac13c892297d3 0x248e4118be90a0e) (w 0x53c16486330cc1 0x17dc29a85d704f6 0x1d443a58711120a 0x1d543b587710eda)) (q (w 0x1fec40b87df04de 0x141c415854d1042 0x27d2137c82317d2 0xb9c218826f0146) (w 0x138449182d905ba 0x2e7c412882b0a9a 0x2f2c219845f0f42 0x15d439c8bad1032))) (q (q (w 0x1d3c41182d70682 0xcbc6138c3084df 0x29a425187151032 0xd0441087fb102e) (w 0x206c26f88251056 0x206417189b284f7 0x137c13d881f16aa 0x2094415854d05ae)) (q (w 0x208c3a78be90a0e 0x1c5213dc26f1036 0x207c40c8b6b14d2 0x12741ab84bf1862) (w 0x9ec40e83330922 0x20843fd881704de 0x208c16b8341104a 0xada137c74f1056))))) (q (q (q (q (w 0x1bf42f8427b84f2 0xf4c58a82c88c67 0x1c5650484f88cc3 0xa6c40f864d0d19) (w 0x1f7c27180cb0c1a 0x2f941c380a3071a 0x6940138185102a 0x10ac5e58c170afe)) (q (w 0xa6e103882308ae 0x3002326c7030ddd 0x11e45b68c31071a 0xc7c049468d903e) (w 0x1a3440c82e3119a 0x61414a88150442 0x15d42b285ab0afe 0x1a5c40f84a3040e))) (q (q (w 0x1cdc36687770d4e 0x209440d860b0ee6 0x2d4a049c47916da 0x13dc20585330b36) (w 0x1dac3b686f9172a 0x182c3b887510e22 0x1bac049831d090a 0x128c305876f0ec2)) (q (w 0x206c23c8b6d103e 0x15d414d860d104a 0x17742e385c30a0e 0x39c24d409384de) (w 0x1a36015849a8537 0x1bbe22b8c170afe 0xa7614e8c051029 0x15fc24d8185017e)))) (q (q (q (w 0x2ff43664739840e 0x206417188cd0e9f 0x171c39c831d0672 0x1bbc40d84d90bba) (w 0x24c40e860d103e 0x24e13788250aea 0x92a374c8e50dd1 0x305c2bd46ef8132)) (q (w 0x1f603e84048eab 0x2f2a202c68f052d 0x23965bc8b6b08aa 0x2ac412584130bed) (w 0x32c38949239026 0x88440a8297018a 0x1d2c34486971246 0x1dac3bb876d0d4e))) (q (q (w 0x20944f4854d0c16 0x29a45f34689840e 0x20ac3448697903e 0x141c2e3881b0126) (w 0xbc2bd47138b86 0x180a4d9c57d1247 0x1aa4164858d0952 0x1c1c3b687590eba)) (q (w 0x182c287843f0ed6 0x1fec40b86891832 0x12a62b285ab1042 0x994558814104b5) (w 0x1d2c38885f30a6a 0x1dac3b8876d0ea2 0x12a42e685070c16 0x24c41583e50a9a)))))) (q (q (q (q (q (w 0x1a5c13785cf104a 0x1a2640d80930e26 0x173234bc5bd0ea9 0xb646078697181a) (w 0x9bc2ba84550852 0x1f7a354c0931056 0x20c04f80a10c8e 0x1c0c34a82948c8f)) (q (w 0x1e8422684f10e02 0x20541c3838d0c8e 0x15fc0c281a5004e 0x15d45e5842b182e) (w 0x1aa440f80931056 0x2f9a323c5c7040e 0x207c25186470866 0x2fc2323c6890d52))) (q (q (w 0x3032354cab104f2 0x1a5c21485cd05b2 0x9bc2ba864707fe 0x191e34480931056) (w 0x24ec40c82e3181d 0x1982344c825097a 0xdcc0368553071e 0x1b3420e84190a66)) (q (w 0x1d4439b86e10e22 0x182c17187710ee6 0x205c39c831d0cc3 0x20741f285ab1042) (w 0x1b8619c87388d2f 0x207c53486971032 0x170c2e385070d12 0x24c415826f0aea)))) (q (q (q (w 0x206c323881d104a 0x1a5e3a783728d13 0x1104380c27913b1 0xb8c34b8bed0f42) (w 0x205c3304697904a 0x9bc1f285ab1042 0x209418e80931056 0x61414e46618c8e)) (q (w 0x141c2e6857d040e 0x1a5c40f8a690cc2 0x24ec18e80bf1032 0x173c2008491092a) (w 0x20ac13785750d12 0x206c323881d0126 0xa7649d8bca8127 0x2f2c1fe833f0921))) (q (q (w 0x9bc323881d0126 0x191c40e85750dc2 0x100414e46618b8e 0x2074049866107fe) (w 0x207a049c26f0c8e 0x2db426c893b097a 0x9c596429d9036 0xa7422a8c170afe)) (q (w 0xce4574429d91ca 0x207c57884d7103a 0x15d404988e5053a 0x127450c409384de) (w 0x182c5cb848684df 0x191e4f4882a853b 0x10a2330c2e31199 0x1444491468985ea))))) (q (q (q (q (w 0x15d404986979452 0x1b8601d80fe8127 0x10bc36682d906ed 0x24443b980830e6e) (w 0x9ac15d46cd8c16 0x180408f8b1e8e23 0x121425584a90f82 0x1db43b0872f0dd6)) (q (w 0x1534305876b0ede 0x15ec18e860d1056 0x20941e085750b82 0x208c16b83e5103a) (w 0x183432344a98126 0x1bae41282e30c8f 0x1c4e1c683b511b1 0x30c439bc0290711))) (q (q (w 0x1db416c872f0e26 0x182c415876b13d2 0x206c37588190c1a 0x17142838b6d104a) (w 0x208c16b83fb0952 0x12a65b6881b0126 0x178a00dc1770035 0x14a411d45e38a52)) (q (w 0x179629485e48477 0x158a2b0c5250ac1 0x149c2cc45638a4a 0x165629385948b33) (w 0x2d5a2cbc5270b2d 0x4a40c746eb8802 0xbb615f82ec831f 0xca2195c2c10655)))) (q (q (q (w 0xb0419343298582 0x6460948190864f 0x176a2adc51d0ab5 0x4ac10c45db8a42) (w 0x85e09582168433 0xf4a0a7c127029d 0xb0c1e743d38586 0xf4616183d0879f)) (q (w 0x54a0c6c1290319 0x49c0a84153824e 0xbae15f82ea82a3 0x1432174c2bf05d1) (w 0x4b4285450d825a 0x143e096850e8a17 0x1a2a389c4dd1321 0x2c0c5724739938e))) (q (q (w 0x1dae27188e88eab 0x2ee23b6c0550e4d 0x13744b4476f89ae 0x1dce095897c8ee3) (w 0x2eea13ec81104f9 0x4a454c48158582 0x23a626c8baa91cb 0xf0a491c4db1799)) (q (w 0x137448d43c38586 0x186e30d80029237 0xa30ec61d0005 0x185c00146158c2a) (w 0xe30c80028c2f 0x4c230cc64f0261 0x194c098464f8ca2 0x194e32a81308ca3))))))))) (q (q (q (q (q (q (q (q (w 0x5c2098c6570261 0x19f411841718cc6 0x195635582c88463 0xc2a164c6af0591) (w 0x1bd4275430b8d76 0x182e3bb860a89d7 0x18da118c7610461 0x1d440b846378ea2)) (q (w 0xc2e3a8830a82e3 0x190231fc7030c7d 0x1d6438346418d4e 0x198e3ac86b48caf) (w 0x199232dc7590cb5 0x1d6c35f46658eb2 0x1a9e3ad86d68cfb 0x193a30ac75b0c29))) (q (q (w 0x1d6c32a464f8eb6 0x185e3a486168cab 0x1ab2328c7490ca1 0x1cb400146ab8e92) (w 0x194e39686528007 0x1b0a164c72d0591 0x1bdc30d46ad8dee 0x1abe37b86b08c37)) (q (w 0x1872335c6990cd5 0xb14286461d8d32 0x142e162850a8a1b 0x1432287c2c50a1d) (w 0x146c285450d8a36 0x143e28d850e8a17 0x1baa28bc5230a2d 0x139c61946998a52)))) (q (q (q (w 0x1ad62738bdc8d63 0xb5c1eb83d90951 0x1aba254c8230126 0x106435dc43f086e) (w 0x26f428789e10e12 0x2084306882b13d2 0xf042b285ab102e 0xb8c04984a90682)) (q (w 0x2db440d8b551032 0x12a416888251046 0x1b0e02b83868d7f 0x20643ef83ad065e) (w 0x236236bc4e109c6 0x15ea375c38d076e 0xada37ac5c1066e 0x27a416c842f0d52))) (q (q (w 0x23b437a85c50a0e 0x2efa37ac6d70c16 0xe0a37bc43308be 0x1bdc37a470385b2) (w 0x20942a689bd11e6 0x234455846f58dae 0x173c11d85f30d52 0x26f447986f70dea)) (q (w 0x2094306882b0a9a 0x24c36b857505a2 0x1afe40e86bf0952 0xccc2bd85070c8d) (w 0x2d542bd8b8716d6 0x1afc1ed83331036 0xb4404985751046 0x15d434b44a98952))))) (q (q (q (q (w 0x31414b44a98952 0x1afe12989928c8f 0x204c3ab8c1f16e1 0x1aa4051809f0be6) (w 0x138c4c187df0106 0x15342c38c1d16da 0x170c41582070b9e 0x2094289860d0b9a)) (q (w 0x209c40e882305ae 0x304446546d78952 0x299c61485a50882 0x161c2a68bfb1226) (w 0x206c5b6860d1056 0x209c41286d707ae 0x1b5e41182d70952 0x1bd614b8ac50c09))) (q (q (w 0x1b5c1ec84bd1745 0x2e6236bc82305ae 0x155449646f7864a 0x1cd42d347078aa6) (w 0x1d264a485a68e5b 0x9823a8c61b0cf5 0x99455886a90282 0xc1417f85f70a6e)) (q (w 0x7dc30f83dd0d66 0x175c2d185a503e6 0x1cbc3a5892f0bb2 0x20844898bfb183a) (w 0x1aa62a687fb102e 0xeb402b8331070d 0x138427188190fbe 0x20ac5f485870d52)))) (q (q (q (w 0x144c411881d0c1a 0xb442548827104a 0x125a354c6d70682 0x2dac39a4759866a) (w 0x4c2375c3ad0dd6 0x169435d81f303ee 0x30743978c290bb2 0x1fec40b88211226)) (q (w 0x1d6e1968c308e6b 0x1bac3ad8b6b0e69 0x161c1ed854d1036 0x1aa43068be91056) (w 0x208c36b82d10682 0x12a441388250a26 0x1b5e1fc8b808d53 0x1bae2e283fb0b99))) (q (q (w 0x209c5d38af517f5 0xf5c5d1881c8ec3 0x1dde40c8b6b09c2 0x23461ec83d716d9) (w 0x207428383251515 0x161c24e84bd0dae 0x170c2e78c1c92fb 0x161c3b089838a0e)) (q (w 0x2e8c40e8325104e 0x208c16b881912fa 0x1d824c8c4a9104e 0xbdc4a049c78a0e) (w 0xf5c40e8325138e 0x2064306882307b2 0x264425488270d52 0x24724c8c82305ae)))))) (q (q (q (q (q (w 0x232c2d349e9893a 0x18724fac38d076a 0x282608080970122 0x1acc50480570fbd) (w 0xe1c39a80330aae 0x205c410831d0646 0x183441583e50ff6 0x1cbc4fa890b0c4e)) (q (w 0xc745a385871226 0x1a2440d89830ec2 0x260e413858713d2 0x10743ef80970785) (w 0x15c2ab83230832 0xe1c2fb881d05b2 0x1d2c4f084910706 0x1d8448989bd063a))) (q (q (w 0x1e842e182790a0e 0x140423483ff1036 0x27a44c1843308aa 0x183441587fb1042) (w 0xada1e1c8270b0e 0xc8c39a86050bd6 0x1d7434d8587138e 0xae2191c8271226)) (q (w 0x1e8409084699196 0x250416c84190882 0x26f434d89e10646 0xf5c40e881b1226) (w 0x26441e183c107b2 0x20ac41182d70d52 0x1dda191c4a90c1a 0xf0e413881912fa)))) (q (q (q (w 0xff425e868916d9 0x1cd651f8b6c8a03 0x140439a84550d11 0x12a419188d10786) (w 0xc8e41182d70d52 0x31430489b90911 0xb6c54a43c38956 0x252415c42e585ca)) (q (w 0x11b6255846c8a03 0x169a39ac3c1126d 0x12ac48e477794ce 0x279415d48d18f82) (w 0x1e844658279126f 0x20ac468811d023e 0x25f65fb82b891a3 0x209c306858711a1))) (q (q (w 0x1d3c1ba48d18952 0x1d263a482b88e9f 0x257a4c1caa30c09 0x141c5f489410782) (w 0x26460f182b892bf 0x23d615d88f50bed 0x171a4f4c61d0db5 0x5042a349f58782)) (q (w 0x2a8e0c4892c9533 0x209c558c5871239 0x24fe103893e95cb 0xedc46585870e59) (w 0xc8c2548827071a 0x2ba6193856c8e5b 0x1b14359850d072e 0x7cc2d1861f0e16))))) (q (q (q (q (w 0x9dc13984b70bd6 0xadc30486050572 0x1fec40b88210f82 0x2d9430244b78b0e) (w 0xd942d381f703e6 0x206428382db0ada 0x106416c83831282 0x208441184910782)) (q (w 0x161c41587fb102e 0xc744af87609607 0x1c8c40d88231606 0x244c3978bdf13ee) (w 0x257e413890b1812 0x11043d0811d096d 0x27dc34d872f12be 0x206c5ef89130e46))) (q (q (w 0xb44354852b0b56 0x234440e84bf0682 0x209c396882b0646 0xc744e344b78952) (w 0x12dc1ed849117d2 0x12fc16884a91046 0x12a619188d1103a 0x12a225bc3f31259)) (q (w 0x15c1c444a98c1a 0x20643ef83ad05ea 0x20745b684e109c6 0x12441ed8b6a8e5b) (w 0x234625f8351075a 0x28dc5b5832d0d85 0xf6c19a849092bf 0x1cb425f88d112be)))) (q (q (q (w 0xc8e35483230952 0xde2254c9e5056d 0x23bc3b446a99356 0xa417d83888e5b) (w 0x191c2d8848685f7 0x26b430345b18c0e 0x1662468c5d10956 0x271e2c1895f836e)) (q (w 0xdec28a8b038af6 0x1e8258ac4290d12 0x1da409088ed04f6 0x12ac46886071196) (w 0x20c2174b1f8ba2 0x2d4e046841a968f 0x1c725aac20712c1 0xec3254b578d5e))) (q (q (w 0x241453a8ba68c97 0x2e8a53ac5d10a12 0x308c4f34b6587aa 0x20ac489869b056e) (w 0x44c58f87c096e3 0x2c7e40e84e30fbe 0x2e0602b8505178d 0x2c7c5b28a3716d6)) (q (w 0xb5c1918b711052 0x2c7e41584ff1046 0x2e1e2c7858d1259 0xbaa5cbc5870b45) (w 0x2c7a5ccc61d0d72 0xc742484b1f8c1a 0xce45814b9f8782 0x2eae1e0842a9607))))))) (q (q (q (q (q (q (w 0x16c625580c50b61 0x2dd25d6c6a50575 0x1a9415c4b75935a 0x30c25584868d4b) (w 0x2eee00482ec9773 0x30925dfc1410a85 0x1adc5dd4bc78736 0x13bc32a837506e6)) (q (w 0x161c3014bbb8892 0x46c4658976979b 0x129422687c10f42 0x244c4d284f709f2) (w 0x2f76415839b1216 0x15025f2c3e10851 0x27c2174be785e6 0x2fc62888be897db))) (q (q (w 0x10ba5fec5110af5 0xd141b94c018142 0x1430e4c078692 0xb642a04c0d86ee) (w 0x107403683d2981f 0x303436d4c178832 0x106420e806d07a6 0x308e1ca82db1833)) (q (w 0x1b6404982fd0591 0x208420c8c170782 0x24a60bc829102e 0x24e41182d707b2) (w 0xf3a534ca6917b1 0x30962da85b300e6 0x37424b4c279502 0x30b619583729853)))) (q (q (q (w 0x30a2619c3db1745 0x205c4108bbb063a 0x2eee24e8443080e 0x209c614c33f1851) (w 0x207424e8bbb0a12 0x309425a87c10962 0x26f448587410d9e 0x12c42e88a050daa)) (q (w 0x112420388171042 0xb642174bbb8886 0xd3c1a2856c986f 0x2f745dd8a689877) (w 0x30cc414882b17b2 0x2f7440e849d14d2 0x1c7e30f871e94d3 0x13d2049c3330125))) (q (q (w 0x1cc4f44bbb934e 0x2f762d985b5184a 0x2c9a5e6c5d11799 0x29a461c4c3f81ba) (w 0x310619f849694d3 0xb2c2cc4c4381ce 0x2ff42c18575036e 0xc442a145758a22)) (q (w 0x8f42f24c458a92 0xa9411a8224988f 0x1a0c07e4c49854e 0x23de47b82b68d07) (w 0xa92625c69b0575 0x1d7c3034c4d81b6 0x7dc13b82b4989f 0x314e2ce85f298a3))))) (q (q (q (q (w 0x304262ac2e30831 0x2092234c46904f6 0x7dc15a4c1191fe 0x175c6288b8698af) (w 0x316630486070bb2 0x29a440f84691055 0x168a234c60b11da 0x2f92534c3910b1a)) (q (w 0x2eaa62dc2cd05e6 0x88412d4bab8106 0x317e0c2829498bb 0x318626284c305ad) (w 0x15ec2c1835d12bd 0x1944333818e92bf 0x1f0406c8c4098c7 0x242c4d284f7096a))) (q (q (w 0x30e2632c7df0736 0x207c6328c67893a 0x30b435e8a0498cb 0x10e4171834518d3) (w 0x31ae1f6839b0cc2 0x156a632cc651039 0x12b42588b5796ae 0x13dc27c816d0612)) (q (w 0x299c4d285a30b4e 0x169a636cbfb1216 0x161c63646c78d8e 0x205c410852b0736) (w 0x31be41384690bce 0xc742d986010ad9 0x36424a84970782 0x269461584b50f82)))) (q (q (q (w 0x2f7c48587410e46 0x31bc4128509137a 0x31c641387df103a 0x20a2386c4b50e19) (w 0x3196632881f18e2 0x89a638c15d0a85 0x31ce13182610466 0x319640f8c6718c9)) (q (w 0x107a4a2c3f71289 0xb5a63ac3cd0122 0x16ca230c46108ae 0x1af42858c2d0816) (w 0x10e43008a050cae 0x163448184f7086a 0x31b43a089ab134a 0xe6c4de8bfb1216))) (q (q (w 0x31de2ae85408817 0xccc46682d705b2 0x2f7263cc57b063a 0x12b43008c790a0e) (w 0x26942c2804109ee 0x31b436687411356 0x179c4de8bfb1216 0x2f9a366c39b0a56)) (q (w 0x2d943664bdd8aba 0x1fec40b88211046 0x11a440e8c651052 0xae2366c81b103e) (w 0x21c30d813103e6 0x3f413a8271010a 0x23b44a780bf056e 0xccc3d08705092e)))))) (q (q (q (q (q (w 0x10cc23084651206 0xe6c205881b0d9a 0x1fec40b88211046 0x319440f88290bce) (w 0x11a4295881d0aca 0x12b421a84f08817 0x11c423582d68d9b 0x15440f9861e88e3)) (q (w 0x2f142d185a70d66 0x1fec40b88211792 0x161419f857a9047 0x13dc25684b11046) (w 0x2fec5338bdf13ee 0x182c476890b134a 0x145440e881f0736 0x2352205c40b104a))) (q (q (w 0x207a46ac3fd06ae 0x1242205c40b18ce 0x5b45ab4b6587be 0x168c2d3830902db) (w 0x175410785b496af 0x2084335861f031a 0x174c3014bc58ff6 0x15445e286b3095a)) (q (w 0x15bc2d185a70356 0xe6c2c383211792 0x142440b88210ec2 0x1d04489875d0e5e) (w 0x209c5ef8723137a 0x207c4148c6f104a 0x167c304440b8816 0x10430e86c48ec3)))) (q (q (q (w 0xb8c63a8377185a 0x1864332818c978b 0x26f43a085b297cf 0x319e2a5854098cb) (w 0x300c234860d0815 0x8f42f1440b903e 0xb341688b1e847b 0x102c3068468963f)) (q (w 0x29941e48c548817 0x1574049857494cb 0xd741aa84908127 0x315604184308aeb) (w 0xb5a636cc0b0a19 0x8841514c6f86ae 0x31ee1cd8b9698f3 0x1b3c60484ad1831))) (q (q (w 0xe6c171890b178e 0x177c10f85c69833 0x12c4611816c98fb 0x30645e386cd0b4e) (w 0x1be41cd858718f6 0x302436789130e5e 0x394152416d9216 0x300e601881e8d9b)) (q (w 0x244c37c8c2b103d 0xb641718c109847 0x20946358c189823 0x208463d88270126) (w 0x207c2d587fb102e 0x242c36789130e5e 0x308c24e8c331036 0x102c601881d08d2))))) (q (q (q (q (w 0x10e435540938a96 0x30446168c170d82 0x16ac40b88210aca 0x5b44118b569823) (w 0xe6c60888270b0e 0x179c3fd88171042 0x1d74397869b0b56 0x242c60486cf1226)) (q (w 0x206c40f84b1095a 0x11a4611849d1866 0x24c2058c03103a 0x5b6605850e8127) (w 0x2f72205c3dd0b85 0x6ec03147fb8a22 0x143c32b86189043 0x11a430680929047))) (q (q (w 0x11a618e87028127 0x2c0c4af82d116c9 0x2d5e17a85408e07 0x2d92601c3f71275) (w 0x1341c54c0b865a 0x281435e83289823 0x10041fd893a982f 0x2d4e21e8b529833)) (q (w 0x302a611c04d070d 0x1cdc4dd4c0b85a2 0x17fa635c2f50e6f 0x32062e78c7f84ca) (w 0x125a381c3390e05 0x341754c8398c2 0x160a175c41b0832 0x300a515c33d1456)))) (q (q (q (w 0xcec4dd4c0387fa 0x1bf637e84f4990b 0x187a35bc6550d6d 0x14d2643c1f303ee) (w 0x1dca644c555028e 0xc741c34c8b8452 0x1abc3a285da991b 0x323e2a585468e8b)) (q (w 0xe1a648c0e717a9 0x32560268c93867a 0x13dc1c683a90efe 0x325e2ee85c28eff) (w 0x1dfc40c4c9987ae 0x2b9448f881f0126 0x247e1778a388eff 0x2d12572c5cf0b8d))) (q (q (w 0x81c2e24b4586a6 0x32761098aec9937 0x3740498a0b1031 0x128c25a881d0f82) (w 0x24e3bf849d103e 0x11da3bfc3f707c1 0xc644a04477821e 0x18cc27c4c9f8a82)) (q (w 0x31de1788c768c67 0x13e42fb85a10575 0x244c4d288f30d36 0x106a650c90b137a) (w 0x118c5f64ca38792 0x1062652c2f517db 0x17444ec4ca78792 0x24c3068b709953)))))))) (q (q (q (q (q (q (q (w 0xf6c17784288127 0x32ae103825a96e3 0x198233bc6770431 0x141c29a4661863a) (w 0x175c5c34cad8282 0x3142434caf8bb2 0x32ce28889409963 0x32d62f281390b31)) (q (w 0x38c3e18bd31069 0x2f644184bd381aa 0x2f4c24e84970676 0x26840ee4bd3972a) (w 0x32de0f181ed1026 0x25943e181110f01 0x244c5ca86f9094a 0x4325e9cbd3106a))) (q (q (w 0x20cc071833b142a 0x2ad426b84d9106a 0x2df265cc4ed0eaa 0x68c2bf4cbb8946) (w 0x2f4e65c8bd2997b 0x1ea65fc19f0549 0x2bc1f8822d00ce 0x3ac243816b035e)) (q (w 0x26c415b82b901da 0x1c1437c88ed0c82 0x1ee1cd883080cf 0x19c27b838d1662) (w 0x1f0c41a84a517a6 0x1ff405f80d501c6 0x1962033ccb91072 0x5ac0d7834d07e2)))) (q (q (q (w 0x20fa057c0ed01d6 0x6be2c285870afe 0x10ba116c1850399 0x23b415c43f188be) (w 0x128c24b88348c83 0x9e44214659893a 0x6bc1cf85a69983 0x140402b80291062)) (q (w 0x7b408c8781004e 0x1c1432c84f69987 0x27c3d146418c82 0xa43aa86408cb3) (w 0x20c41ce81eb004a 0x1e04661883700ae 0xb6438a46418092 0x136c21584310866))) (q (q (w 0x1d560d082a68e2b 0x2682661c4a309ed 0x128c4d446418c82 0x27cc22686589343) (w 0x160a32cc4ed1086 0x19c41b4cc58a22 0x2e1a033c7810232 0x25f2663c5570ab2)) (q (w 0x7e4015802d035e 0x38c41a84ab00ce 0x169a033c0d50f86 0x69415341af8b1a) (w 0x81c30e820d105a 0x1dc05882310022 0x169c2d485e9198e 0x5422784470d66))))) (q (q (q (q (w 0x20bc594883f035e 0x1a7404188390ffa 0x1a84533869f0c6e 0x18344218279057a) (w 0x1e040fc81170f46 0x43408987c30232 0x20d2058c64100ce 0x324c19d883f16ea)) (q (w 0x2c41cf8831070e 0x44c3c087c303f2 0x2c632081190a0a 0x32e40178cb713cd) (w 0x19041c380b1106e 0x2c45e98836835f 0x7e425a89a8841b 0x45408787810f86))) (q (q (w 0x9c45c38608857b 0x27dc15b82b902d6 0x13dc38286fb11da 0x1e8c41c87fd105e) (w 0x19060588837057a 0x12742518a0b1069 0x26a6058883700ce 0x1e8c22584450c81)) (q (w 0xaf60588837057a 0x6bc1c6820d1352 0x2c465c8836835f 0x2ca20d7c1af041b) (w 0x26a615c86419292 0x1e0419f81f9107e 0x1f0c41a8111092e 0xaf424e84b50946)))) (q (q (q (w 0xe6c0338bd3041a 0x2c441b81af1062 0x6be02c838680cf 0x83615582a9027d) (w 0xada15ec0c70c39 0x8bc3034a0b84e6 0x79c30c4bd3856e 0x32430d41e583ca)) (q (w 0x132426382d6996f 0x32e613882b6898f 0xa9a475c32f11d5 0x4fa664c2a5046a) (w 0x141c6334ccb9076 0xffc1fb85c298cf 0x33360d082a487ff 0xffa667c1eb1341))) (q (q (w 0x1641c543ff8a22 0x334e1fb83dc99a3 0x335657d816103c1 0x2cca66bc5ab1721) (w 0x16c1c44b3387fa 0x122c36f841899b3 0x11cc16684748dbf 0x11d62a688f488e7)) (q (w 0x271e5fe8511138d 0x336e10f85df0b89 0x76239ac735174d 0x138c07f4cdd82ae) (w 0xbc416b4cdf8186 0x2f4c03788e499c3 0x27dc0e680fb0b72 0x23b433a894f1502)))))) (q (q (q (q (q (w 0x2ca439d872f0e62 0x20c2c18af314b2 0x14541e081450296 0x126c40f842f114e) (w 0x16424e88d5164e 0x21844b78027004a 0x1fb4295889f1142 0xe3401989730d16)) (q (w 0x126a07dcadd0706 0x1a2c4b98427004a 0x48a0a5cadd0702 0x134012849718c2) (w 0xe04177897314b6 0x1eba1c0c68b15ba 0x338e13589fd08ca 0xe2a672c14103c1))) (q (q (w 0x2b7434582f5004a 0x39c31087e299cf 0x15ec24b8af3017e 0x261c1df835906ae) (w 0x145402e89730d16 0xe1a674c5ab0a56 0x33a41c0c3830702 0x2ecc1df4ce995ba)) (q (w 0x1a2c4dd8ce7130e 0x2cc25d9c97315ba 0x33ae248849b1672 0x33ac1ed8ce90fed) (w 0x296c02e8bb314a2 0x2ece4b98add0d16 0x171c3048207158d 0x15fc58a8ac78b0a)))) (q (q (q (w 0x5040f181da962b 0x29dc29c8b2915e2 0x296449388dd14ce 0x2c7436b875d0eca) (w 0x1f8c58a8af30a26 0xb641bf80e70056 0x2fc673842914a2 0x126c24e83fd0802)) (q (w 0xb5c1ea838d0922 0x296c3458add12e6 0xecc4b98add0676 0x2c721bfcadd075e) (w 0x2b72562ca77158a 0x25ca1bfc37f1846 0xcec1bf4b158936 0x124a1bfc97315ba))) (q (q (w 0xe0c1c588d5004a 0x296c2148c238676 0x33a64b98add0d16 0x2cc4675c357077d) (w 0x33a4177837f162a 0x2b7451f868b15ba 0x2b744b9833b12e6 0x33b610985b4962b)) (q (w 0x16cc546ca8d0b45 0x33be3fc8a9b0a9a 0x6242ea85d31259 0x29cc540856f0b66) (w 0x1a0634085b2925b 0x16ca678c5cf0bfd 0x23b454088fb1902 0x7e4594873b0e5e))))) (q (q (q (q (w 0xea416b8461062e 0x25cc4b78adc99e7 0x1fb452d8cf306ae 0xf541e0837f0efa) (w 0x1a2c4b983db0fee 0x25bc19d838292df 0x1df41d48cef15ba 0x2bcc2c387ed06fe)) (q (w 0x25cc1ed87f714b2 0x25be58a83c10d16 0x24b429c8141140d 0x2ca4578872f11ba) (w 0xcc41a081f91766 0x262c16b85510a9e 0x25bc16c82ef084e 0x1fdc52c83a90b0e))) (q (q (w 0x2c541e083db07aa 0x2b743458a5b15e6 0x1fbc3f287dd12e6 0x25be1bf877d0fda) (w 0xb5c503c3591455 0x15ec3458a5b05de 0x2e1258acadf15ba 0x160c0db8b1514de)) (q (w 0xf6c1ea85150af6 0x2b7c4b98add0d16 0x2e1446a84289767 0x2b1c28a4cef9276) (w 0x39c2c1857f0fc6 0xd5c16b8c190056 0x2b7c24d80bf093a 0x24ec3458cef05de)))) (q (q (q (w 0x2cc452d897315ba 0x25bc56f8bb30936 0x25be295897315ba 0x169a563c6510d81) (w 0x24042bf872f0b0a 0x7bc0e7851719e7 0xcec4b94cf596ae 0x318426a4cf795ba)) (q (w 0x15fc24b83d506ba 0x2e842a4851719de 0x339c59389bb14b6 0x33dc1c5802712e6) (w 0x25bc3f9868b05ea 0x33cc0e74cef95ba 0xb5c18b8cf499e7 0x26ec1c6849706ae))) (q (q (w 0x2c9c17a838b0066 0x339c1bf877d14b6 0x164578802712e6 0x1a2c17a8cf70716) (w 0x50456e896f0fe6 0x308c344437f99de 0xbd41bf83d51847 0x1a2c52d896f0fe6)) (q (w 0x308a1bfc97315ba 0x2b743458a5b05ea 0xd5c598496f92e6 0x308e1968b3f0922) (w 0x3052673c97315ba 0x39c2bf884d0b0a 0x171c05f82070056 0x24ec60c8b27093a))))))) (q (q (q (q (q (q (w 0x339c16b897315be 0x1a2c56e8ce905de 0x30561bf84dd14b6 0x305428986d7147d) (w 0x25cc52d8ce705ae 0x2b7467482ef12de 0x2b2429c4c158d16 0x17fc2008a3e9593)) (q (w 0x339e24e86069833 0x52c1c3838d172d 0x152c29988dd0e5e 0x296457982d91832) (w 0xcec4b78a51182a 0x10ac4b98add19d2 0x1f3a0a5c68b08ae 0x2fc06084930986))) (q (q (w 0x12745438b1c9833 0x9944b98add147e 0x2bba0a5caf30296 0x30940c4820f0aaa) (w 0x2a0414c82970a66 0x1da43ae862911ba 0x25cc23c8a0d19ce 0xdfc26e8807113e)) (q (w 0x22a451f85d107ca 0xa6c4268c190296 0x25cc5798a590676 0x33a416c896f14a2) (w 0x137460a88a715ba 0x1a342c1414b86fe 0x14544b9814b15be 0xb5a0a5c96f182a)))) (q (q (q (w 0x33a4177814b1846 0x2b744b98a5b0d16 0x241454f85b28297 0x14d40e2856e8aab) (w 0x299c4978af50b4a 0x2ca40c58954838b 0x2b744b689728d1b 0x2ed434d899092ab)) (q (w 0x15442a78af1125a 0x2b742c3898b15ee 0xf04403889f10c2 0x25cc0a583db114e) (w 0xd041bf84dd0d16 0x2fc073884d14a2 0x2c545798a59092e 0xb6417a8a510a2a))) (q (q (w 0xf6c56e838d12aa 0x1a2c0a583d505ae 0xdfc26e8a5b12e6 0x25564b58386925b) (w 0x24b64b98add125a 0x2b7449682ef12d9 0x2b7419d89730d16 0xe0456e492d92e6)) (q (w 0x25cc0a5892d091a 0x1cec07d89ec8703 0x2324177838d1652 0xecc3c68af10072) (w 0xb5c56e848d11ae 0x296c1ea892d06ae 0x294434589730702 0x13740a58bb315e6))))) (q (q (q (q (w 0x50467940fb86fe 0xe342a08ba10a2e 0x235c01380fb062e 0x2324177848d07b6) (w 0xecc3c68af10072 0xf54496835705ae 0x296c4b9868b0296 0xdfc26e8add0702)) (q (w 0xd5c16b82ef19a2 0xf54496848d0702 0x1a2c56e89730296 0x52e02a80fb94b6) (w 0x27ea1bfcaaf0571 0x9ac3d7438183c6 0x3ec0718a928d17 0x25ae1358aec925b))) (q (q (w 0x6e44b6c2350565 0x2ad4041896a92df 0x43404f87af0146 0x3ec56a814b125a) (w 0x12741358a8892e7 0xf6c2e384950b9e 0x25cc1038213114e 0x1ebc54980a3156a)) (q (w 0x52c496810d013e 0x25aa4b9c0fb15aa 0x28844f6c2a7040e 0x1ebc4b9884d141b) (w 0x20c051809f156a 0x70c56a892d021a 0xefa4b9c14b01f6 0x273459d88d706b6)))) (q (q (q (w 0x70c08a8a210676 0x15c21adc0e506c6 0x70c50649cd8b0e 0x4341ad87af0106) (w 0x52c4b9884d01ca 0x95c153435b81f6 0xd6c0338a2103c2 0x52c0e180e5021a)) (q (w 0x1eba1adc0fb109a 0x27c41b8a2113da 0x70c04181050146 0x3840864a0d81f6) (w 0x52c1ad8967141a 0x276a1adc0fb109a 0x277415d49db84d6 0x125c1fc8c6e93bb))) (q (q (w 0x28861868a0d8936 0xcec0718b4b1676 0x29464b988a101f6 0x17342e182370445) (w 0x296e0158cd494b3 0x81c09289ff11c5 0x78c03083810cde 0xe345a581dd05b2)) (q (w 0xd6c598802d0056 0x25cc07d810d017e 0x296c5288b0d0296 0x19bc0168b2e8cdf) (w 0x259c0a080fb021a 0x3540a5897314a2 0x19be0a580fb021a 0x78252dc2850249)))))) (q (q (w 0x4343378a9f8056 0x10ba337c14b01f6 0x2abe1c48945928a 0x229a56ec58b0c09) (w 0x92c10382130b9a 0x9ac15d869b13ae 0x2d2c17a84270a26 0x7843b681e3005e)) (w 0x27c3d7808303be 0x259c07d80a3106e 0x25cc1ad866f14a2 0x14b8296))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(10,381132868086438622484051445136945460723729),(13,109962371203209),(51,12215115830),(60,2028404386284037923462673126932486),(61,927841585306673206),(62,73752592536779443454320793),(73,11677712430),(87,3166841946426044148032764345832170247262806042),(88,123707273240630),(125,15033679967),(152,14905419600110310195234),(165,1008902534939279455),(167,10846928735012546469894),(168,10847144907794660253702),(169,10847144912192706764806),(182,282282369181081207639739269186),(184,127243279689435022388150280),(198,1342104577880981547),(199,1342130966160048171),(200,1342130966965354539),(215,114363102478511),(226,128452353312716612721983535),(242,14315123789751940145186),(244,1657391190573965353),(256,11879694480),(257,7969961829225159319755),(262,1026924631440031901),(267,11289920813158069854226),(268,11289920815357093109778),(278,1360181098931675150),(280,15385107005820423782420),(285,136355885252793),(286,134706416484541),(300,828762947891413043),(311,121502545199184),(317,21475827737),(318,614054529363309102598229131288),(327,1116994424494465176),(333,120410617757883),(334,423388948615282714),(350,123615100291544634567647238),(356,14794739153262386675778),(370,2028456387322359838346025126608914),(372,12027664488512367419398),(373,6937391252185562137352696987500616),(374,12027736550504451858438),(381,8486466158589753516232),(389,127243279833567804797796360),(401,1094498417932353582),(403,1486237360290627659),(404,1486246156383649867),(405,1486246157188956235),(431,8154384215269987958920),(447,32438814588954),(448,97310738890778),(481,3984920108318981578781),(487,12470404365078758055954),(488,12470512451469814947858),(489,12470512453668838203410),(504,1013428126947156118),(511,1094503917571219669),(514,51681006338074),(517,9003105606939157643476),(520,36574249222369283047620663),(523,1612380482732572742),(534,972895731106103367),(560,1121521666105204940),(561,1026940026482163865),(563,1121521666642092236),(564,114363101438023),(566,104576031423285595509874717),(568,1121521666105114777),(569,1117015867454570648),(570,544992185666699312),(571,74961665934849711505924253),(596,770104),(603,19441987909594579362542394847122489378),(611,1026944424931295389),(615,123160135155868),(616,3023201),(629,118478272524987259750563870),(640,3022896),(645,194620672491619),(646,194621209362531),(647,194621209395299),(649,15705358563),(650,16242229475),(651,16242262243),(682,36574286205938221724663890),(685,13282196222757367775272),(688,128108541313192),(689,136355079848104),(698,130306826453197),(713,486439341250723882),(714,15906717900),(715,15906717868),(716,15906472108),(728,940939013525358918276846411805),(749,13724918087124272185396),(753,134706416484532),(754,136355885252788),(759,13577348622738778431536),(773,3539038),(776,1751936541212688390),(777,1035945575932575886),(778,1769950939722170374),(779,1787965338231652358),(780,14315123789751604543522),(781,1823994135250616326),(782,1842008533760098310),(783,15089887040847405711394),(784,3948067134974277836826),(785,3449143),(786,1026944424931451080),(787,3514655),(788,3547451),(789,599232498668484575047677509654),(793,36574286156395327020269648),(795,3449113),(799,3514653),(800,176478797561904),(801,3383583),(803,1414180314733232157),(805,423381797762711569),(806,3514715),(807,14499591230488700059682),(808,14647165183078376472610),(809,14794739135668052885538),(810,14499591248083033849922),(811,3187043),(812,74960116147105199498666038),(813,3186983),(816,12323339328593695793231),(817,3187015),(818,3186987),(821,3350827),(822,2629935),(823,1008902533865537631),(824,2482270),(825,2744623),(826,3547439),(827,14352080331592878678034),(830,3219787),(831,36574286174413574424428624),(832,1616856045618741330),(833,29319919527915763146113046),(835,1292563332980850710),(836,1040450275608510671),(837,1008889885857620023),(838,3947963552182848315406),(839,2580574),(843,133606502392039),(844,136355885326525),(850,6979977264),(851,3219795),(852,15680155844453767626766),(853,14647165200672710262850),(854,3318091),(855,14942313105852063088706),(856,1288077325875011610),(857,15052993570294320398402),(858,396364600662482975),(859,12064621030353373036610),(861,122408203798455938494070850),(862,3187019),(863,102266997989527),(865,114363102478495),(867,184175446065200),(870,986391685037899935),(871,3514703),(874,3187027),(875,133605831188693),(878,1612355193965133894),(879,232760233695066539720165605402),(880,10551960991959626235921),(881,1044962122311065769),(884,2842945),(885,133605831123122),(887,11437373169657520209951),(888,2028478672963555933725056765018140),(890,522476934362710042),(891,3948026620722459328591),(894,1697910392141611096),(896,66528238829593),(897,8929282601847367581903),(899,20106703344301110340738612848971055138),(902,486442092378849309),(903,284758551601656718154589921306),(904,175925551824921),(905,10551974489564368805902),(906,64987511112390551941013518),(911,13318999609771288756258),(912,2974017),(913,3416427),(915,129204361674894),(918,25568935984),(922,13356541721272637874250),(923,1040449725382910150),(924,123159664779359),(926,3375152),(927,1117021357562339383),(928,3449203),(930,2434178864865468816033824912195636),(932,7248412720),(934,3121529),(935,423382350740144142),(936,1382641371768307718),(938,1058448728716075162),(940,120960977576090),(941,69521315265630145689002184),(943,3121246),(944,208913383956529),(949,1288079525166702614),(951,1558298803491651610),(952,10551974509357457203214),(953,282280554095039643588122443794),(954,1121529911972389045),(955,233653469315120),(959,133055538471123),(1021,9187573052624927908041),(1034,32039412254177977467813894),(1040,71636529436903901433528456),(1041,282282369181081190045405478946),(1123,1094495120471548102),(1124,1008901983707070513),(1125,11678122033),(1126,1504255607157899334),(1127,196819561537603),(1128,544998782937727005),(1129,196819561537571),(1130,125359158403281),(1131,113813011112078),(1132,13577587343758350671952),(1133,11142049619144025038865),(1134,3383655),(1135,1445712111812001830),(1136,2629919),(1137,1117019166458323040),(1138,2170465435547780508135207559380998),(1139,2351152),(1140,3579064714900986707990),(1141,1058459725644292241),(1142,3547457),(1143,29058596912),(1144,3468240113826888073230),(1145,3449209),(1146,544992735422513200),(1147,66528238960696),(1148,3547192),(1149,21475295249),(1150,8264979067335235330075),(1151,1094503917638443206),(1152,3383599),(1153,1585320401054597151),(1154,1693419988130259032),(1155,8486484160886587252763),(1156,3121473),(1157,3506270),(1158,2941022),(1159,51679127093270),(1160,51679127060494),(1161,3383390),(1162,544992735825428536),(1163,26391433527310),(1164,2892087),(1165,3579064711049407315990),(1166,7248527452),(1167,118211460325577),(1168,53332622901328),(1169,3579064711052628934726),(1170,4464634540025912688710),(1171,3383611),(1172,711647912471961630),(1173,113811198918822),(1174,123159128006751),(1175,3481959),(1176,1914086473058533414),(1177,8486326530506415726742),(1178,544999333499224152),(1179,6308692016),(1180,1855549574715605048),(1181,1058466873409683663),(1182,8486331036855292018862),(1183,100615380738099),(1184,9150625517433353994438),(1185,1094495670428688586),(1186,68916704768359992030445718),(1187,8412692695292820635790),(1188,3023169),(1189,544992186069549104),(1190,1026937277300465809),(1191,3547423),(1192,1058448728514674830),(1193,1094477526137757846),(1194,990912328505090250),(1195,1094478076094898346),(1196,21475295279),(1197,2482463),(1198,104575551798932479471476767),(1199,129207784677578),(1200,101167352135703),(1201,108205613165563492789141574),(1202,1585320401457315857),(1203,123159933796447),(1204,10551960998558575091726),(1205,30239925411862),(1206,103915862720668),(1207,103915862761628),(1208,1040440377856114857),(1210,11142315338119512449038),(1211,15200662105624205197360),(1212,8043712770668483002454),(1213,1013423728900579470),(1214,7248511024),(1215,968374535870169230),(1216,1396182408629731366),(1217,24764121196),(1218,208915330334773),(1219,118211527385238),(1220,3023207),(1221,3984965150913935835206),(1222,4464598511777978187824),(1223,1062978716488294570),(1224,2621617),(1225,102266998014131),(1226,2629947),(1227,26391433494542),(1228,28411527860064937010446350),(1229,1044962122311065775),(1230,423364755332448270),(1231,1121523315976364201),(1232,436900847009005616),(1233,3121523),(1234,3514721),(1235,2892097),(1236,7181303856),(1237,3481935),(1238,3121200),(1239,119861130018911),(1240,3383643),(1241,15839617250),(1242,3416379),(1243,2580767),(1244,3121499),(1245,1040449725382910154),(1246,3440734),(1247,8043496567099238236206),(1248,119861129502799),(1249,3481903),(1250,1008893737302753358),(1251,1094503917571113162),(1252,123159664386127),(1253,1396217593001721878),(1254,199018785882154),(1255,1008923975952883758),(1256,1026944424327389391),(1257,117661569892447),(1258,125909115551839),(1259,3383607),(1260,66528238829624),(1261,247725470517501974),(1262,252231818924048406),(1263,172635338530842),(1264,3449175),(1265,3383639),(1266,2629726),(1267,770096),(1268,1526756559844163590),(1269,423364756406321166),(1270,6899847980170111819798),(1271,1117010367546572857),(1272,1040432131183337622),(1273,9150593984536427307062),(1274,134156727500883),(1275,3416445),(1276,32439351525402),(1277,32438948855834),(1278,1117015865104793657),(1279,1121496924475826326),(1280,932341891634380959),(1281,963869287847886934),(1282,14315123807345938333762),(1283,1067482319471370445),(1284,1012721393799923246164617715726),(1285,21475827765),(1286,8412701700842472407194),(1287,133606032556210),(1288,16309330098),(1289,7933050325029493072014),(1290,66196621656208826298458254),(1291,12617998514),(1292,53332622934096),(1293,102816283836559),(1294,2891824),(1295,1008923976758190138),(1296,8412701700842472399002),(1297,96217939001494),(1298,1062978718233223343),(1299,932341340804694166),(1300,1094504467595583658),(1301,129207784571087),(1302,3383631),(1303,2892111),(1304,3416411),(1305,968388282987126926),(1306,2744607),(1307,963865988372881454),(1308,13960339654),(1309,125908443971679),(1310,927837191353917486),(1311,120960977617103),(1312,1044962120432017583),(1313,1040432130981970062),(1314,1040443126635159694),(1315,7896143326083057901743),(1316,1117012564959494239),(1317,1612355193964904486),(1318,1117005967889727583),(1319,1117010365936238687),(1320,1008926724799070303),(1321,8633787858466026315806),(1322,8929278060856559296542),(1323,8634085096041432768608),(1324,1094498968359354550),(1325,9187487456740995465360),(1326,16309330130),(1327,102816149790862),(1328,113812004274351),(1329,8486340030308973068315),(1330,34760417766588171598618703),(1331,3481969),(1332,202317119479885),(1333,1008926173768187997),(1334,129206173802669),(1335,15906513068),(1336,123159598211216),(1337,3383659),(1338,4464630038625644118090),(1339,1414189110826229786),(1340,175925618925585),(1341,120410080493651),(1342,3984965120673943175182),(1343,3023211),(1344,3383667),(1345,486447590205227050),(1346,284758551601710759150759493654),(1347,3121208),(1348,7785381944),(1349,486447590205521994),(1350,203966655561808),(1351,102816753819802),(1352,2547768),(1353,123159933730911),(1354,247613398103517356855681761286),(1355,247607957051759260403119570950),(1356,127558852591655),(1357,1116979576859156510),(1358,3416435),(1359,96218408771726),(1360,25841341964302),(1361,145657470096019569166547312004427082432546),(1362,24764055644),(1363,1666398390298755122),(1364,30790016876566),(1365,2580783),(1366,136349642858551),(1367,564565645462396047514156581006),(1368,7181418588),(1369,1089994268951330911),(1370,1008919578443243574),(1371,1117015866715603039),(1372,11437445227251558113302),(1373,1414193508872806426),(1374,11142297321521912561678),(1375,208915330392156),(1376,87421510336535),(1377,13208332681418425950255),(1378,481935741623328794),(1379,12212194965348715659298),(1380,1400676115538296870),(1381,15772434587),(1382,172634801659930),(1383,1058466322848465038),(1384,129207784259727),(1385,15772434575),(1386,123159665295455),(1387,1058469072097337439),(1388,175929981067312),(1389,1693419987257720888),(1390,208914994782253),(1392,24763629616),(1393,1360165705768886314),(1394,133604757094517),(1395,13651108582383788974135),(1396,896368328807712184897381187660),(1397,3984965120673943207950),(1398,30790016974870),(1402,3481963),(1404,103915594293390),(1405,96218677321870),(1406,13355929156954310008879),(1407,13355960682153647882282),(1408,238048227246122),(1409,1058470171944542412),(1410,1008919578711679034),(1411,986391134678106271),(1412,11437445227251558137903),(1413,1008926175781445690),(1414,1035951074228093023),(1415,1053965472737607775),(1416,1035951073422786655),(1417,9150593980132542062647),(1419,2028463815567242959403672777801746),(1420,247615211787421711076870914114),(1421,1058466323049865370),(1422,25502244956),(1423,123709353738286),(1424,1121529913046130869),(1425,68917073721256414755258518),(1426,1013428127551529110),(1427,1094495120404332698),(1428,202317320814640),(1429,3449191),(1430,123708951314574),(1431,1040449725315760270),(1432,13960339611),(1433,8412728729038447386824),(1434,1058469622188753101),(1435,1026942225639637192),(1436,8412710711340798976150),(1437,936862535503962271),(1438,118211594494102),(1439,120410617782426),(1440,99517681959056),(1441,1026944424662982860),(1442,1026942225236975816),(1443,118761685827607),(1444,3984857034282886316046),(1445,932356186829086879),(1446,126456253759655),(1447,1035928531555958934),(1448,125908712800351),(1449,103366736668787293322403865),(1450,101167351095319),(1451,1044962122311327951),(1452,1117012568180719711),(1453,981897980679020598),(1454,981897978665754648),(1455,1094477526070509718),(1456,119861130412127),(1457,1094477526070542490),(1458,8929215044004330766538),(1459,1053959974374162527),(1460,963883579619401744),(1461,963883581632667694),(1462,981902378188660782),(1463,981902376712265752),(1464,8966104026902922125513),(1465,208914457780253),(1466,58829979385885),(1467,1053965471932301407),(1468,1008919577906372654),(1469,119311374598343),(1470,436900847076180016),(1471,1094495120471548054),(1472,123709756661919),(1473,1094498968963555482),(1474,1058466322915647686),(1475,269901154809080565501125787682),(1476,6715398548333900587023),(1477,93468153200689),(1478,1288077324264357913),(1479,1094498968359362743),(1480,133056142303399),(1481,2842911),(1482,53332622934104),(1483,202317321011280),(1484,252563344724350999822212415494),(1485,53332421525578),(1486,84629271881429188815798289),(1487,120960976576587),(1488,127007620407462),(1489,14765744338),(1490,71032767710572707816292511),(1491,199018786078794),(1492,109412682498185),(1493,118761684885527),(1494,57179973812272),(1495,134702725243050),(1496,10551960980964509982742),(1499,1040449725517127830),(1500,12765570287405264789533),(1501,1445708813008863320),(1502,1693419987324829721),(1503,127558852821031),(1504,936862535235395729),(1505,1099011914909311159),(1506,255945292832306852942358054504686526229012144997023775),(1507,436900847076180047),(1508,1657384043413250121),(1509,8486475169637500305608),(1510,1711434386572664924),(1511,423381797762678801),(1512,1657384043480358991),(1513,208928684867637),(1514,1094503914618151066),(1515,1585320401457315919),(1516,53332622901327),(1517,423388396711567382),(1518,1121523315976626377),(1519,3407966),(1520,53332622901277),(1521,6510305368),(1522,8929206035155875692742),(1523,247605539200129040543652315170),(1524,9150679560628882538706),(1525,63778922938460),(1526,8412683683694915084441),(1527,10551960996359283400718),(1528,74962366992199753001500882),(1529,59380607991888),(1530,113810125045910),(1531,21542830172),(1532,1013427576117649559),(1533,3473502),(1534,1094504467595583690),(1535,1049465172316979367),(1536,972895730301067417),(1537,1058466323519676623),(1538,423370803921633306),(1539,12322848430735546228806),(1540,3514711),(1541,8929215044004330725581),(1542,67963555842068352477073370509482319890),(1543,127558852821063),(1544,113813011087505),(1545,1058470172011749578),(1547,262473514573395310948597170242),(1549,51681006272538),(1550,7785513054),(1551,3547447),(1552,8486331036855090659496),(1554,916177787583101432530488442964),(1555,1022640630961644136171813126228),(1556,129207382007965),(1557,1585320401457348687),(1558,6775141880085588885621298107613254),(1559,118211594469465),(1560,8486466158589753508040),(1561,133605428519127),(1562,1657384043010449456),(1563,118761685434439),(1564,53332622934095),(1565,1630361895557636173),(1566,1103484725191131290),(1567,1094495120404332701),(1568,129207382007962),(1569,129207382007995),(1570,127008761258150),(1571,136355885252797),(1572,1089973926376063130),(1573,27649310768),(1574,103366643761309),(1575,7785398364),(1576,21475827753),(1577,13872496542763484381233),(1578,118211594469399),(1579,21475295273),(1580,940931148387020655640126701602),(1581,8929264583050610270409),(1582,1094477526137757862),(1583,172634801659954),(1584,1026942225773822109),(1585,262473513392659557448776220706),(1586,522480785271013458),(1587,127006881423459),(1588,3724368744495445259213762556098501381221564482),(1589,127008023118031),(1590,282281160255261593010564563010),(1592,8560329705972183711912),(1593,1089973376687325334),(1594,103367400751573946060759059),(1595,1121523315976560841),(1596,1094478076094898330),(1597,1657383493724545103),(1598,1121529911972421813),(1599,1121530463204868153),(1600,1121523865060548665),(1601,8412701696994047139994),(1602,1040451924875935951),(1603,1842027226665984034),(1604,13208413748962376736809),(1605,282280554205729115229634494482),(1606,114363101986891),(1607,127006881923177),(1608,1094503916765667511),(1609,129206576603278),(1610,129206576603281),(1611,1121529913046376658),(1612,1121529913046393045),(1613,134156727894067),(1614,517946396499173398),(1615,9150625517433354133702),(1616,544988887534731320),(1617,103367400751576146292432918),(1618,69823878766430179424460953),(1619,103367400751576146292432966),(1620,66528171720760),(1621,101167352037427),(1622,1612413472376422503),(1623,299616854609126362047215632418),(1624,104575551798932480008347677),(1625,74962366992199753001402566),(1626,1117027413668823244),(1627,122407096840658888262115334),(1628,21475270681),(1629,436900847009071152),(1630,129758144315567),(1631,103366643802266),(1632,1116992766971658265),(1633,1585320401457340496),(1634,1094503917571096746),(1635,299614436609913186796259672098),(1636,102816485294234),(1637,819754099772031030),(1638,1058449279075868826),(1639,3579091738697773998097),(1640,113813011087535),(1641,119861331804371),(1642,1035927981598785678),(1643,124807925784691),(1644,936862535235526815),(1645,1121529913046163637),(1646,1040428282691272873),(1647,1288079523287638030),(1648,8523422699330979070151),(1649,67707852753721205614649399),(1650,96218677100583),(1651,25503178868),(1653,1008927826593251472),(1654,13651113095330338922551),(1656,1121523865061097589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460170,get4 s2460170 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460170 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c1adc26b1551 0x28c41b809f0f5e 0x5044b380fb0cde 0xbe20a5ca510296) (w 0x19be218842b061e 0x17323b6c3db0b99 0x25ce1ed85c3046e 0xf6c4b982230b99)) (q (w 0x2b7e0cf8c4894a3 0x20c04f89db0f51 0x7840f1802b021a 0x136c43780fb03be) (w 0x84c02a814b09b2 0x2b7a577cab301f6 0x3ec577884701ca 0x904549814b09b6))) (q (q (w 0xa401781e095df 0x21bc5498aef164e 0x2bbe0a584d909b6 0x1ea2578c1f91351) (w 0x1364437809f06b6 0x50402a810d0106 0x136c07d892d15de 0x1544bf435b8296)) (q (w 0xd6c55a892d15df 0x136426d886f01f6 0x56c130435b8296 0x2bde4438a0c95e7) (w 0x126a58acaad1551 0x16c0868bb3884e 0xc3457b833b1696 0x136419d8b4b1676)))) (q (q (q (w 0x38c07d835b0296 0xb40864af781f6 0x2ed607d835b00b6 0x212c05f82070701) (w 0x43401581dd01c2 0x2bdc07d835b00b6 0x292a1c0c14b09ae 0x227415d869b11ba)) (q (w 0xe0412e826514b6 0x7740a081e300c2 0x35401581e119aa 0x2cec16c897905ea) (w 0x16c0868bb51696 0x135c57b84d91102 0xe0607d835b0296 0xe1c17a802f19a9))) (q (q (w 0x173444d4a5b8712 0x20c4ed82070426 0x212c41a809f0f5a 0x109c0d18513033e) (w 0x28c66a802f1696 0xe0407d835b00b6 0x136426b8af71102 0x27725dac1e30296)) (q (w 0x7840a08c1584d6 0x2ed417a8b4b005e 0x1eb4041805b03c6 0xe040518835013e) (w 0x135c57b84d91102 0x2ed607d835b0296 0x84c2848ac9049d 0x4d411185cd1136))))) (q (q (q (q (w 0xbd421381610a26 0x22645a582d912f2 0x212c0a081a3005e 0x2ed453081df03ba) (w 0x28c41a808300b6 0x2bdc26c88810702 0x3ec1ad814b09ae 0x15240bc815c8297)) (q (w 0x2aac14c435b8a82 0x2b2667188368703 0xa5257bc35d0b31 0x2d2e0e68aab9556) (w 0x14e25dac2f50a91 0x28841c34c1985b2 0xbcc16b4a218716 0x31be17a835a9847))) (q (q (w 0x207438785831131 0x972387c14b09ae 0x57c09a8175044e 0x1c3c41a8ce398e6) (w 0xb644bc82f50a2a 0xac05f84070716 0x38426b884b005a 0x3ec0a5810501c6)) (q (w 0x7b40e5470f8b56 0x207434989c319d3 0x62c14c84d70296 0x135c40e80bf1132) (w 0x115c44e4cef8296 0x262c1eb854d0856 0x141c2c2835905ae 0x33bc4c5c5830afe)))) (q (q (q (w 0x261c16c89790292 0x101c598838b071a 0x2074016802b13aa 0x41407184d71096) (w 0x33ce07d80e10296 0x262e4c3838d1315 0x984103826513f1 0x262c677814104c6)) (q (w 0x2cc41c582d912f2 0xac4ea80bf080e 0x20d4070884b005a 0x3ec08280e319e6) (w 0x135c387889b09ae 0x207a387c0fb01c6 0x18824bcc14b03da 0x384426881f017e))) (q (q (w 0x1c3c4bc80fb0296 0x141c46f82b88c43 0x52c40f81490b06 0x1ddc34948df92f2) (w 0x81c2bf86470b0a 0x52c46f8837169e 0x2244016802b020a 0x38442680d50f9e)) (q (w 0xe34295897901f6 0x22941c582d91662 0x3ec071802d0c42 0xb45978b0d0e1e) (w 0x16ca310c0fb01c6 0x16142bf46478a12 0xafc35b82e88e1f 0x1ade074812485d3)))))) (q (q (q (q (q (w 0x19a46fc1ed1829 0x262e07d862112fe 0x28524eaca9d0b6d 0x237a4fcc6210676) (w 0x237e4c581490106 0x262e3d784d70f59 0x207e40f84d71039 0x52c4fc898b11be)) (q (w 0x92246fc0fb013e 0x237c08649f98426 0x22b246fc62101f6 0x2856291852516ae) (w 0x18aa60ac33b165d 0xa6c42981ed04d6 0x20f4041838b084e 0x2c9c04f87b5104a))) (q (q (w 0x52c4bf8c150676 0x188407d88df021a 0x1c460f687108c57 0x15cc3958c1591da) (w 0xc744f68b0b0316 0xe241a88ca51316 0x141c0178083142a 0x25fc1ad833d161e)) (q (w 0x52c17a80fb0c42 0x237c3158b0d165e 0x20dc26b88349317 0x207e0a5881e9617) (w 0x207c4c58945176d 0xbd459783891616 0x237c50a862b161a 0x188607d862112fe)))) (q (q (q (w 0xbd45978aaf176d 0xfdc21089468c57 0x19b633681ca8843 0x207e162851b152d) (w 0x228246fc2f50a8d 0x10ba4a2c87709b6 0x73a4a3c3190622 0x7b41bf498b807a)) (q (w 0x24b40864aaf8316 0x231a496c62101f6 0x17d416b843305e6 0x81c2e385cf0802) (w 0x251455b8b130496 0x12540518ab50106 0x4143108a93167e 0x17fa585c0fb125a))) (q (q (w 0xb5c20085c71326 0x1184463853b05e6 0x1c9460f88f31616 0x141c28985730e56) (w 0x1254051894514a2 0x62c148831d167e 0xcfc5bb814b16f2 0x3ec49681050936)) (q (w 0x1eba200c6211526 0x2732392c7a909b6 0x9ac125868515ea 0x62c04f87250106) (w 0x2acc109814b16f2 0x3ec49680a3156a 0xbcc1ad46858c42 0xc7420086849327))))) (q (q (q (q (w 0x41424d833f16ee 0x188454980fb125a 0x10044f68b048803 0x20c549849b005e) (w 0x1c940518ab5020a 0x188407d892d013e 0x1a160a48a848803 0x145c342835b1621)) (q (w 0x8d415281a516ee 0x52c5bc8207044a 0x28c55a81050106 0x24b421383c101f6) (w 0x2a4c20083db1566 0x1d342f942258c42 0x15142a585d1157e 0x2c4c548824d0282))) (q (q (w 0x2c4211ac49d156e 0x2c4c11a8a911572 0x17fa11ac14b16f2 0xacc09a82390ac2) (w 0x1354165823506b6 0x145c24b80f3047a 0xa8c0d2802f0332 0x20c0a58225054e)) (q (w 0x3ec0518ab5020a 0xf5449684270846 0x2a4c20083db1566 0x6fc01842258c42) (w 0x84c4b54235836e 0xf6c5598225160a 0x2ad40418a930802 0x24b404f87250146)))) (q (q (q (w 0x2ada112c62101f6 0x1744130842b0bfa 0x16e42da81410782 0x1a444e1874103a2) (w 0x42401982950d26 0x2de40c580fb044a 0x81c5a7423d8296 0x894084814b047a)) (q (w 0x8f6588850901f6 0x2ad455e82131555 0x894019818b047a 0x8f6588814b16f2) (w 0x100624b849d1639 0x89407d81070052 0x16e4540875d1526 0x3ec084866f0782))) (q (q (w 0x2acc5888509044a 0x17f41038a1a8bfb 0x41c559823d160a 0x125a11ec0fb044a) (w 0x9c11245fd92be 0x125c1ae85808c43 0x6f42cc45818666 0x188415285810afa)) (q (w 0x8f45bb8515020e 0x3ec084866f07b6 0x2dda2c0ca93044a 0xf6c28a823d15a2) (w 0x8940848a930cde 0x2aac0e8423d81f6 0x524109823d030a 0x16045828ce3156a))))))) (q (q (q (q (q (q (w 0x2c440a58b790066 0x42433783db1566 0x8f6549822501f6 0x1e1a2c0c433186d) (w 0xae2310c78d09b6 0x124310868583d6 0x1c960a58b7901f6 0x161c2a1854b0b49)) (q (w 0x10ba496cb770a2e 0xb5c23089cd85e6 0x504496857f06ba 0x1a844808a67039e) (w 0xcc30787250d36 0x9c11e89450212 0x12431081ef164e 0xf5424b814b16f2))) (q (q (w 0x2a4c01481070936 0x245a083c0fb044a 0x261c48f423d830a 0x8f611e82a68c43) (w 0x3ec1128057020d 0x41c0a589ce820f 0x2b5c38785a68297 0x1a840c2888b14ce)) (q (w 0x41c3428aa115e2 0xea426c814b03de 0x161c5528b28844b 0x1c3e1c685a68d0b) (w 0x2b5c2bf83870b0a 0x6140c58a671116 0x2b5415c89170d42 0x1c960a581ed020e)))) (q (q (q (w 0x24b656a8ad71441 0x81c480822d054d 0x7b438889db0d36 0xf7c110823c845b) (w 0xcec14d849707f2 0x434041822d1066 0x7b4392884901ca 0x1e2402881150f56)) (q (w 0x259c56a80fb044a 0x14626c814b020e 0x125a112c33b1441 0x8b614d83df07f2) (w 0x259a11ec3a91651 0x1c9608380fb01c6 0x24b6083892d12cd 0x1c944b3822515a9))) (q (q (w 0x136444380510066 0x17435b4051820e 0x18bc31d804501a2 0x11630a8003013a) (w 0x2882068c38d1919 0x259c56a80fb01c6 0x2b8a31dc8a1020e 0x15fc31d86b7830a)) (q (w 0x16142c388a515ae 0x1444bc814b020e 0x50c4fc87448c77 0x1c742ad812f04d2) (w 0xfcc1a483070d5e 0x182430285a70b4a 0x21840a5852b0c76 0x1a6c4eb8901113e))))) (q (q (q (q (w 0x1a84533869d13ee 0x50e02889790572 0xcc45280e31259 0x3ec0e581cf0316) (w 0x22840a5810712ce 0x25e415c869b1202 0x50c451463b80a2 0x1440a5863b0292)) (q (w 0x14441b860f0bce 0x1bc022810c8287 0xa640198007017e 0x3dc0e682950396) (w 0x41c4b384791392 0x50c40388610296 0x1a6c493890101f6 0x11602889790572))) (q (q (w 0x169c1c68739070d 0x229456b857f0b0a 0x299c02281850316 0x41c56a82b90d42) (w 0x11602889790296 0x72c14a81411955 0x18120a1c6750c52 0x271407d414b8e9a)) (q (w 0x18ee02881071392 0x89238ec5871515 0x1444508ad501ca 0x3ec0228a1f0c76) (w 0xa52022c10712ce 0x174444d40518412 0x41e306804481f7 0x169c30885910c31)))) (q (q (q (w 0xe8c008807700ea 0x4600a80b50166 0x181200ac1c1027d 0x2e7400840758b0e) (w 0x20144498b311582 0x110402b84df10be 0x18dc08987cd16c2 0xaec34f86a114ce)) (q (w 0x9e408c878b03d6 0x2dbc26f8107113a 0x14144d78045022e 0x2b9444d4011808a) (w 0x22742208ca913b2 0x2ce26f80450c1a 0x183405982791139 0xb341ee84df008a))) (q (q (w 0x7840548257148e 0xe1c016802f021a 0x445b689c1137e 0x45c5b784df16c2) (w 0x11d2008c9af008a 0x42059c2790882 0x16d2008c0450a0a 0xd542c140b58a12)) (q (w 0x7b457541c18afa 0xf4021877c8413 0x1f9c01c878688eb 0x28f4049459188ea) (w 0x18ee17183768c6f 0x16a2392c39b0f0d 0x10c4884739873e 0x24b60a489ea8e9b)))))) (q (q (q (q (q (w 0x1f224a2cb090125 0x259e42387e70182 0x1fb2478c08911e1 0xe6c1ba49799736) (w 0xc5418b85fe930f 0x2706580860a937f 0xc742c286c71199 0x1b1e1cd85830afa)) (q (w 0x27160c6861b0cd1 0xa944e4c02503b9 0x1fc409f8193139f 0x276e3f8813e93af) (w 0x1cb6255872d1639 0x8ea0a5c14b0be5 0x17d211dc5c50dd6 0x311417b46fd8dfa))) (q (q (w 0x27b6288854893d7 0xa8250dc5110a85 0x5d40ec4a1f8472 0x2be41524a8582f6) (w 0x8cc50f4a918326 0x5ec0ba81d6943f 0x2a86385850c9527 0xc941b94aa58c3e)) (q (w 0xb6435486ec9557 0x2a042db46a9890a 0x128c25a87cc8b6f 0x2ad62e8887c9567) (w 0x1e5a55bc5d11181 0x142441e4ab98ba2 0x2b060148b26957b 0x27d2568c1a10b05)))) (q (q (q (w 0xb3426949f58b9e 0x2acc5354ad58596 0x2b5e2c387f494d7 0x275a571c0a50855) (w 0x6f40dd81330272 0x1fac61487bc93af 0x2b9624e84a3096a 0xeee1dd82cb0779)) (q (w 0x7b41dec54d0b49 0x1384192874e95d7 0x13b40228b948e9f 0x2f7c391856e9603) (w 0x2c2619287ea960b 0x14ca585c3250911 0xbe45f246818d02 0x2c3e2c38bf2961b))) (q (q (w 0x2c4627680451975 0x19ec0a9812f042d 0x1c037861b0cbe 0x72c0e682950532) (w 0xad434d8901124e 0x62c2b7412f8316 0x2db625187ea9627 0x2dbe18c830f11fd)) (q (w 0x281a5bbc1590445 0x271c19e8bfd0a22 0x157c2a14b79867a 0x6f407a87bc973b) (w 0x16142cc83c3037e 0x2fce2b18c708787 0xf7261bc17f04c1 0x7b43634c8d867e))))) (q (q (q (q (w 0x32345f446c78fda 0x14443f882cd05e6 0x275c1108c70994b 0x276c2b183c30fc6) (w 0xb5c37586d70afa 0xf0e28887f10382 0x100c1e181330b31 0xbdc1eb85c30bc2)) (q (w 0xcfc3f584e1005a 0x15f40e08ca505ae 0x14443f8831d005e 0x271a1e1cb790fce) (w 0x8ec12e440385a2 0x158c638821d0bc3 0x30dc2a14ca5826a 0x276c2e2822302b2))) (q (q (w 0x2fa42138ca50bca 0x68c0d282f70806 0x2ff40db8b790fe2 0x100e28883c30b06) (w 0x72c2c881e300c5 0xe7c1bb4c3783a2 0x11d6031877d08ea 0x843ef8671186d)) (q (w 0x160c0c28ad30346 0x274c189830d0786 0x31140a082f316f2 0x88a186c5110806) (w 0x17ec13043c384c2 0x1f7c30686c68807 0x2b4c3f382d903ba 0xc340ce857d0376)))) (q (q (q (w 0x1f8a338cb790a22 0x2b940c281a50b26 0x16643f685850382 0x81c338860d1366) (w 0x30da2c9c30d0a22 0x5cc0bb84750ce6 0x844ed8a6f0fbe 0x1f9c0c281b70346)) (q (w 0xbcc64644758282 0x1fc42c181c105ae 0x14442c986eb0b9a 0xb6408384748ce3) (w 0xbc5fe8ad316f2 0x6744ed855f0a86 0x164c2e285df0ce2 0x271a186c511061a))) (q (q (w 0x17142ef85630596 0x6741ad89db043a 0x15240bc802f0346 0x11d618688ff0a22) (w 0x4e40ad89d70445 0x16440f78a7c8b27 0x2b4c19e80630efa 0x15240a088ff0a96)) (q (w 0x15f42c28583061a 0x164c3ef851108ea 0xc5c18d85e50b8a 0x15240bc8563059a) (w 0x6ec09c830d11fe 0x15f40e08599037e 0x25e20dfc51108ea 0xf042c1831d0c1a)))))))) (q (q (q (q (q (q (q (w 0x17742e183d90fd6 0xc3447f855d05ae 0x1fc428884750382 0xce41c341bf837e) (w 0xed40298386861b 0xabc09c82b08637 0x14244988bfa855f 0x216422087a48563)) (q (w 0x164e18b856288eb 0x19c621d84410f5d 0x19c43dd843d1151 0x220c22687aa8d8f) (w 0x8dc2df82269263 0x275e18b856092f3 0x29f63638931111d 0x2b963d4843d10dd))) (q (q (w 0x7624d1c9a30c09 0x2b1c1944b79804e 0x30de113825a958f 0x263a52dc05914b5) (w 0x2de40ef498f8346 0x32360df87f696f3 0x32960be817903bd 0x297a655c0e112fd)) (q (w 0x40a94cbb80aa 0x1c6438d865b0caa 0x628e81690ab6 0x420b4c45b1665) (w 0x108c6694011880e 0x2cce2928bfe8e33 0x2572338c6711261 0x137c651493189c6)))) (q (q (q (w 0x2ee62718bb892bb 0x11b2370c4e90dc1 0x138c4b4446d89c2 0x2ffe2738c7492d3) (w 0x242a5f7c4e717dd 0x4b440f4c7589ba 0x2fa652e8be8903f 0x305a3a2c5210e89)) (q (w 0x13845324c178582 0x271609489c494cb 0x1d6a651c4d7199d 0x147c5c3475b8596) (w 0x268626b89a0970f 0x331a36fc4df0dbd 0x147c6574cc78a3a 0x1c1e28e8706995f))) (q (q (w 0x2f5a504c4e71411 0x13a45e24bd789b6 0x136626c8b52978b 0x261a26fc4df194d) (w 0x136c615498789b6 0x2f1e26d8bc696a7 0x1cb237bc4e10ded 0x18c4023472d83f2)) (q (w 0x17942e246318c2e 0xce418d4c2b8dd6 0x333e24e8494994f 0x14d2677c2f711fd) (w 0x3c0a74cf38a12 0xcc0a081de99eb 0x148c29389b299ef 0x33ee17c842e99f3))))) (q (q (q (q (w 0x33f637d89f71639 0x272267fc02f0c25 0x31142b14d018056 0x170428a4d038a86) (w 0x341e02983889a0b 0x156a0a7c65d029d 0x57c130465d8e3e 0x1e341cf88728e3f)) (q (w 0x15f40e085989a13 0x22f42a688c49a17 0x22ec2a688c29a1b 0x344645c813e9a1f) (w 0x184a4f5c9eb0a91 0x25744414d13867a 0x223268ac8a71122 0xc942b94d178ba2))) (q (q (w 0x17262e785c89a33 0x8ea68dc0a104b9 0xf242d94d1d8442 0x22e42e888b49a3f) (w 0x4fa691c13f1a43 0x86c09f4d258a46 0x178e1fd85e29a4f 0x34a63cb839f10f9)) (q (w 0xa92695c5d11085 0x15342f94d2d805a 0x34c61ed85c29a5f 0x1872699ccfd16a5) (w 0xcfc14d4d35810e 0x349c15582a49a6f 0x86c14f4d39854e 0x321c359429f8552)))) (q (q (q (w 0x10c41878b369a77 0x9457c4b378856 0x36c14f4d3d854e 0x34f669e82a0853f) (w 0x16d269fc0a10f39 0x6ec2be4d41953a 0x7bc3be4d439a16 0x351e0ad825a9a8b)) (q (w 0xe1a667c3c1199d 0x2afa6a4c027005e 0x27d43034d4b8ebe 0x19343ae89f5890e) (w 0x1f9a6a6c90b1226 0x6fc3fa4d4f85c6 0x10fc2f84d518fee 0x168a6a9cb87198e))) (q (q (w 0x237453386dd06d6 0x1534302875d0eca 0x28c5794d558ba2 0x3566109824a9aaf) (w 0x34924d1c9a30b69 0x349250fca1f150a 0x268a6adc27f0506 0x30f45e149a38426)) (q (w 0xac0178b26987b 0x357e27f80449abb 0x4fa6b0c1f90d49 0x21dc09f4d639162) (w 0x21e40a488309acb 0x35a606087cc9acf 0x22426b5c0ff12d2 0x35a26b6c873064a)))))) (q (q (q (q (q (w 0xf443e4d698196 0x26404487aa9adf 0x31406587bc9ae3 0x138427187e69ae7) (w 0x35de06187c49aeb 0x1e943f1808b1091 0x1e8c04588329af3 0x228409f4d7b9ae2)) (q (w 0x35fe456813e9afb 0x19ce0e6867306e9 0x22fa6c0c31d0ae1 0x12526c1c8430292) (w 0x2cde1ed8b3f166e 0xc661888319118d 0xa9a6c2c0990499 0x39c0d285831a0a))) (q (q (w 0x2b845754d058536 0x17e45e14d8783da 0x7b415c45f99a3a 0x36260c782949a3b) (w 0x14840b3822f0261 0x363602188729b17 0x4026c7c0431331 0x302468a4d918086)) (q (w 0x9c00e80149a2b 0x2fde5fb82b4802b 0x24da589c5871625 0x45c4e9493784da) (w 0x4e41474d93808a 0xdc4596886e851f 0x153410480331226 0x1144894209863a)))) (q (q (q (w 0x30aa104c20906e3 0x2baa49ec23b127a 0x8262b582090e5e 0x16142b3857b1115) (w 0x2c0a2b3c31d0a0e 0xe341cd886f0eb6 0x365660f8980965b 0x24f642482211279)) (q (w 0x208e2e885d91045 0x5b26cbc4ad0d5d 0x17442eb83050b1a 0x299c2f985a90b4a) (w 0xad434f86a111e6 0x36661828b8682db 0x181c30285a907da 0x1a7435089f714ce))) (q (q (w 0x9dc2f682730572 0x200c442885d02da 0x163c411416d911e 0x23cc53389050b4a) (w 0xae42a6869f0d42 0x22140b688f504ee 0x5b6447854d1006 0x17b60d08d43139d)) (q (w 0x23da47ac04513cd 0x223c40188851046 0x1eac090860e9b37 0x7e43c48d9b04f2) (w 0x223c2a681f303ee 0x6f44e7416d82da 0x6842be8d0b1a86 0x173c5e18d16939f))))) (q (q (q (q (w 0x140628085a49b37 0x1da40ee862918bd 0xd244378b1d009a 0xbec18d4d9d8722) (w 0x1abc17e839710de 0x171409882071b3a 0x52c2e785d90bae 0x200c442885d1092)) (q (w 0xe342c3854d0a56 0x367608c89d285f7 0xbee17d84a914c2 0x1cea530c14116f1) (w 0x153417d85a311f2 0x6142b842fb8b0e 0x14c539831d03ba 0x274c3978d9f8636))) (q (q (w 0x36862c38b0f0b46 0x368e13c81210f55 0x7cc0fb878905f6 0x153428081e303f2) (w 0xbee3078587111e 0x15c44f7818b1279 0x1cbc4768a730576 0x7b457582090e76)) (q (w 0x14ac28382fb1036 0x161c4478509111a 0x6146c0416d82da 0x82602981dd070e) (w 0x182a49ecc870e8d 0x23b40b6860d008a 0x369602289e49b03 0x16946d3c5851365)))) (q (q (q (w 0x36ae6c082b89b53 0x1d743b0c7611431 0x83c5c34dad9226 0x23340c283011382) (w 0x21742c285670afa 0x26ac44185071006 0x5b4306804517f6 0x2f242968c688acf)) (q (w 0x1c0c43785670b46 0x299c442885d111a 0x2cb40228bfb1356 0x1834441888b1102) (w 0x159e283852b02da 0x19ac64382291b11 0x159c2d5850f0e16 0x12b44408b2d1242))) (q (q (w 0x18a46d684a30962 0x14ac40188850c16 0x21240fb81f3008a 0x220c6c082b7139e) (w 0x36ac0f6881b0c1a 0x159e283888b02da 0x1d12596c60d11e9 0xadc25884ad045e)) (q (w 0x36062c38b1d0c0a 0x36ae25884ad0d65 0x1cbc3ae8bc91b01 0x36062c389130d36) (w 0x24f6117893d0bb5 0x21742b385091b01 0x183444180450bce 0x614685416d82da))))))) (q (q (q (q (q (q (w 0x155c1a486ae8acf 0x18242d285a70bae 0x299c4d985850c0a 0x360634e86a113ee) (w 0x141c442885d0572 0x5b428587091116 0x160a6d7c60d111e 0x6945d74db1867e)) (q (w 0x2ebe5e182211856 0x23d26cbc4b11b2d 0x4e468548f59b5e 0x81c14a8223030a) (w 0x314c4c24daf8b8a 0x7dc643882304e6 0x3694306888f03e6 0x142c3858803110a))) (q (q (w 0x1a744fb88f502da 0x206a411c69f11e6 0x36226d2c9cf03da 0x321c15b82290d1e) (w 0x183402281ed03e6 0x1a3e3358803110a 0x27bc6d9c15b16f1 0x22246dac81b056e)) (q (w 0x23d4411868f03c6 0x36de0b6850b0e16 0x223c6db8a0b03c9 0x1c2c40188850d1e) (w 0x23d40b6850b0cae 0x369442448239046 0x23d444585071046 0x23d62d58c369047)))) (q (q (q (w 0x31b26d2c60d06e1 0xc1c1a483f30ba2 0x2ca458e86050b4a 0x17445504c6d8b0e) (w 0x31b44c28605190e 0x200c442885d0b0e 0x299c34e89f702da 0x1a6c6d2888f0d42)) (q (w 0xc244904aa19046 0x321c6d583a5161e 0x2c7430282b7045e 0x369402288830eba) (w 0x200c442885d0c1a 0xae2636c2b90b0e 0x7b46da4db79542 0x5b44448db703c6))) (q (q (w 0x5b64118aa118da 0x92c32d800b02a1 0x152c6d4400b9302 0x67c69e48238a86) (w 0x340c0be8b789543 0x140269ec99b02b6 0x22242a689b30b0a 0x1406596888f1a7a)) (q (w 0xc7424e84911101 0x2e9c5e683c10906 0x29cc54089f70c8e 0x345c3978731183a) (w 0x161c17d85a5111a 0x15340b685011116 0x2cb44478d3d1112 0x173c6d78d168907))))) (q (q (q (q (w 0x61402845019092 0x16141f68b870afa 0x181c2fa85570ab2 0x23cc28085f30c0a) (w 0x1a7434f892713ee 0x273c42482b50d36 0x223c419880310ba 0x155c58c4731965a)) (q (w 0x11f41a285d706ce 0x2c743028b290b4a 0x244c4fb8a67174e 0x1a6c34e86a114e6) (w 0x15ba1b3c587056a 0x222a23ec58717ce 0x221442e873106ce 0x27bc596888f02da))) (q (q (w 0x4c2241c483165a 0x1a744fb89851b02 0x6a43508a6703d2 0x5040e581851a16) (w 0x299c57588891046 0x200c442885d0d42 0x369c15c888f1036 0x1812398cb2d1202)) (q (w 0x1cc439e48238bd6 0x1812398c88b0906 0x21246cd8587135a 0x223c0b68a731626) (w 0x208c1b349ad965a 0x1cbc3ae85a50b0e 0x2174596888f135a 0x120c40d816d110a)))) (q (q (q (w 0x31b2241c7310b0e 0xd9a411cda50d36 0x2174411888f13de 0x120c398816d110a) (w 0x1cc61ec82d68907 0x22242a681490a69 0x2c6602c8950935b 0x331a596c1a31255)) (q (w 0x31b630285f307d2 0x1a7c4fb88f3157e 0x96c13282b50d3a 0x16cc2da8207041e) (w 0x14440ad888d1a2e 0x342e0b6880310ba 0x21bc66c8b85135d 0x336616c838d06d6))) (q (q (w 0x22242a686dd0d4a 0x23740b689131a16 0x342e6d2888f1502 0x2d841e082071749) (w 0x2c642d985b513a6 0x14440ad888d1a2e 0x42c4e94ba582da 0x5045af8b1912a2)) (q (w 0x153411085350eaa 0x244c5d288890a2a 0x223c54088dd02da 0x222c68588491b4a) (w 0x345c676410b9036 0x14c1864b19911a 0xe6c1d4886f0f12 0x31b4303430d871a)))))) (q (q (q (q (q (w 0x1a7434f89f711e6 0x16cc2da820b056a 0x200c42e888d1a2e 0x33645d64ba582da) (w 0x1444444854d0dba 0x23740b68913174a 0xdc4306888f1502 0x120c1b8860d13de)) (q (w 0x120c40d810b1066 0xe5c164410b9116 0x24ec36c85a910de 0xfa444083cf198e) (w 0x181c2c6849d08f6 0x1a844fb8a670c0a 0x200c442885d0d3a 0x83c15c82c98782))) (q (q (w 0x345c2d985b500e6 0x223c540816d111a 0xdc648980450c1a 0xba42f883ed0c0d) (w 0x163417f836b195e 0x23cc5338aeb0b52 0x1a7434f86a113ee 0x1534401888510ba)) (q (w 0xba6022860d111e 0x14d400781450572 0x1444444854d0dba 0x223c46e816d06e2) (w 0xdae48980450c1a 0xdc623d83e9162d 0x169c2ab858d157e 0x1a744fb80730b52)))) (q (q (q (w 0x2e1a23dc6a114ce 0xf9c182827304ee 0x2afe2f885f30b4a 0x166c301834906e1) (w 0x299c23d8abf0aae 0x1a7c35089f711e6 0x26ba1b8c0730d3a 0x9743d5809d1a6e)) (q (w 0x1834447826504f2 0x81c1b882b5008a 0x345c2d985b50782 0x200c442885d111a) (w 0x114306888f02da 0x99415a43719092 0x5040a28c5d05d2 0x153436e8535001e))) (q (q (w 0x21241b885111112 0x114306888f06d6 0x2a0446e816d1226 0x82c16482b485d3) (w 0x345c2d985b500e6 0x1834447816d111a 0x14444d642c9808a 0x183444789ef0592)) (q (w 0x23740b68913008a 0x120c17488331502 0xd9a085c88b0216 0x223c0b6888510ba) (w 0x1644e942c99b4a 0xba65798a43013a 0xa9c04e80e7135d 0x2c4c424822112a6))))) (q (q (q (q (w 0x9e43d582e91036 0x614164826513de 0x244c6d2856f111e 0x145c539816d0b0e) (w 0x120c08585650a26 0xb2601983888217 0x2232085c10b0e79 0x3094475893b0e62)) (q (w 0x168c616860110de 0xbf449083090602 0x1acc36286db061a 0x12c4256868f1102) (w 0x23b454e849d0946 0x2f7c6d68a671356 0x221442e8bfb0c16 0x7e43c4816d110e))) (q (q (w 0x206c3068883008a 0xba6445810b03da 0x21240d0804b03b9 0x7b440d81e305d2) (w 0x222c08581f90f12 0x2a042ce893885d3 0x20cc4f78b191346 0x223c68b888d02da)) (q (w 0x223c6d3814a861b 0x22242a683679b46 0x206c68b830d1a7a 0x42c0fc878903da) (w 0x2a1b5c60f111e 0x17642e28619040e 0x23cc31185f30b9e 0x2c34f82b68017)))) (q (q (q (w 0x20cc2958803110a 0x81c311898086e3 0x173c28085c50d22 0x2a1c302447b9066) (w 0x150c0a0847b0907 0x27bc1b8854b0b3a 0x206c0fb81f31a7a 0xdac447810b03da)) (q (w 0x33d429a43719092 0x1a4c49785018dba 0x81c333865b1b12 0x17642e286510c32) (w 0x14022cdc54d0b9e 0x166c1b345018a9a 0x5b440188850482 0x1e240f681f703e6))) (q (q (w 0xdac307810b03f2 0xba4447854d1116 0x23dc530847a86cf 0x22242a6836713de) (w 0x206c0f1836b06e2 0x223c445810b03da 0x1c5a1b3c84905d2 0x186432d850111f2)) (q (w 0x7b40fb82e9111e 0x200c0b6810b03e6 0x176447b436b910a 0xba4447854d06d6) (w 0x9046d988891b46 0x1e240f6881b03c6 0x183c447810b03f2 0xd242d1436b85d2))))))))) (q (q (q (q (q (q (q (q (w 0x321c6578c590d66 0x17dc2ec85d70602 0x27dc47986dd0be6 0x26f4533892f11da) (w 0x7dc5fd860b17be 0x32bc2d143718a9a 0x1b7456d8cd90602 0x1a8446e88f314ce)) (q (w 0x200c42e869b0d3e 0x274a23dc54d02da 0x11ec15b4501809e 0xdc40f6881b03ee) (w 0x222c18685111112 0x21241b589ef06ce 0x5b408582e9111e 0x23dc42e88851006))) (q (q (w 0xc3428888890a9a 0x21241b3836b13de 0xba4447888b0216 0x23cc629860486cf) (w 0x345c5ef89bd13ee 0x206c0ad851113de 0x14d21b5c88f03da 0xdac444854d121a)) (q (w 0x504029804f13a6 0x273c0d081d903ba 0x206c0f1816d06ce 0x42c0fc878903da) (w 0xba6174888f1116 0xba21b3c1a303b9 0x367c437436b9046 0x30743028d550eba)))) (q (q (q (w 0x183c17d888d1a2e 0x206c0f1816d0b0e 0x42c0fc878903da 0xbee174836b111e) (w 0x7b440d8d3d1112 0x12da1b8c36b0216 0x26143028557068a 0x27dc0058ba70c12)) (q (w 0x2fec5ef89bd15ea 0x14c280400b8b0e 0x7740c28a8288f7 0x161c186800b08f6) (w 0x5b4401888510ba 0x206c0fb81f303c6 0x42c0fc878903da 0xdc44f78833111e))) (q (q (w 0x2e17d82e906d6 0x2bd44fb898508f9 0xbee2c38bfb17be 0x221417d847b14bd) (w 0x7dc0f9816d1006 0x21241b5888f05d2 0x78c0fc87890016 0x2e08581ed1036)) (q (w 0x13c2ab83971b41 0xc6c0ee86b310de 0xd140c28c8707e6 0x26143048605063a) (w 0x2bd44fb8ba70ade 0x221442e8bfb17be 0x206c0f1816d1006 0x42c0fc878903da))))) (q (q (q (q (w 0x183c1748587111e 0x25ec6ce416d86d6 0x5b423d81df0a7e 0x7b440d81e30c1e) (w 0xdac08581f90f12 0xba42b2800b0a26 0x42e0258a5e8017 0x7720b6caf50add)) (q (w 0x1ae417642e980b2 0x11245c342ed8c3a 0xcfc68242fb8886 0xdae0268d12861b) (w 0xdc60aa805503c1 0x2c12221c1571739 0x1374254447b8b0e 0x12de180853288fb))) (q (q (w 0x1ce2280c0bf144d 0x1bac1ee459b83f2 0x15a424446518b9a 0x28c44fa45698c12) (w 0xeb43ad465b93ee 0x75e0a081d68ccf 0x1842347c3a91985 0x6140ed4691812a)) (q (w 0x141828a9483b7 0x181c1a683f500ca 0x3fc07e84f509ee 0x26943ae80ed01d6) (w 0x1a54493863f0c4e 0x137406084b5052e 0x32c251868280cb 0xe8469d40ed89ba)))) (q (q (q (w 0x12962528cb0869b 0xe1a349c2130809 0x279a35cc8d719d6 0x31c308473183da) (w 0x23e04786908e73 0x181a224c44909e1 0x62c4e044f18946 0x1d6e6bd87e88d23)) (q (w 0x1eae25180cb0cb5 0x2882401c51113d5 0x206e2c18ad30056 0x1eae06589df0f55) (w 0x208e32a86e708a5 0x235e0d981bb0afd 0x322a47cc18b0529 0x243614c829500de))) (q (q (w 0xcac16e839506e5 0x362249cc6c50d66 0x19ac6438953841e 0x1dac5aa829692f7) (w 0xae434d8643124e 0x5fc37149818196 0x268e4f289588dc7 0x25a24d6c2dd0a65)) (q (w 0xc9457e49df8086 0x27be0aa8c3693cb 0xe060c5838112e9 0x1f0a4bac5d10fb1) (w 0x1d4410c49f584da 0x1d460cf8c4c8433 0x34e30b863901a5 0x297e15f82c3083d)))))) (q (q (q (q (q (w 0x5040e481df0125 0x862541c1e30066 0x2bea10cc12b00de 0x8407a4a8780b2) (w 0x267601c899c957f 0x34a57ec2670c31 0x7ac4ce40d38082 0x1c961d48724933b)) (q (w 0x151a582c3c91771 0x3c415145478abe 0x1e32589c0f301e3 0x128c6274b178236) (w 0x2e760fd81dc9633 0x33043d141938326 0x2343ce4ba5955a 0x77a627c4071af6))) (q (q (w 0x121a629c1fd02aa 0x2052206c64d081a 0x10344874815868a 0x2862206cb951216) (w 0x9b43c04c6d8e4a 0x9b42544cb18f32 0x30d60f68c349983 0x2d4a661c33f0afd)) (q (w 0x1e2a66ccc3509a2 0x269c4ac4ceb8946 0x12bc35949a796a6 0x1bdc43444af8966) (w 0x1fe2259c2c310be 0x1032660c7e11982 0x81c202440d8196 0x30de0ac8c3699db)))) (q (q (q (w 0x33d60a0826504c1 0x341644080991069 0x286451883430911 0x20b2685c4a117be) (w 0x18d404d4d3b8196 0x18d618387448137 0x16a26aac1ed126d 0x16642bf4d81998e)) (q (w 0x36762c28aea9b37 0x33a6cfc1750a85 0x33e03886170c72 0x1122146c17b0519) (w 0xb8c29c4449872a 0x36862c3887a8c73 0x34424fac9f50fb5 0x2262665cccb04da))) (q (q (w 0x33430d4da38946 0xc7424e84989b4b 0x12661e084989b4f 0x4fa6d4c3c51529) (w 0x52467941b38366 0x36be0ae8d029b5b 0x1e1a346c68d0fc5 0x5040c14db583de)) (q (w 0x6142c28b488307 0x113622688589693 0x2ff26dbc791027d 0x1e926dcccc5036e) (w 0x12d43e4444d889a 0x36f621e87b49b77 0x36fe438803d0f15 0x1e2c6df81ef039d))))) (q (q (q (q (w 0x9461288d029b7f 0x344a6e0cda10c11 0x14445d74dc395a6 0x3716537857e975f) (w 0xe43c580cb0f05 0x124a6e3c10101fa 0xcf46084dc981ba 0x164c6428c5a9823)) (q (w 0x28545ab8c9f1282 0x30da2c9c52b05ea 0xbd42174c37826a 0x327e0d28582990b) (w 0x8ea6e5c54d1229 0x30c425423b84a2 0x36042d342518f8a 0x37362c383bc9b03))) (q (q (w 0x1d255bc587156d 0x1d645e88bb0ba2 0x373e5d8876b0f99 0x150a5f5c58717d5) (w 0x1b0a6e8c15902fa 0xea43bd46c38676 0x4fc0168db89ba7 0x26cc569852712fe)) (q (w 0x974130821d02b2 0x324a6eac5110146 0x144411d4dd780ae 0x35be6b787968477) (w 0x313a6c5c1271b15 0x139431d4c4f8482 0x2aae2708aaa8c77 0x2ec2252c4d70949)))) (q (q (q (w 0x13a46c74dd989ba 0x30f610d8c3c9b1f 0x1972347c4d70d1d 0x4a45f3465d8a3a) (w 0x137626e868297cf 0x1d3203cc12b00f1 0x13a4325468389d2 0x1d3626b87aa8c97)) (q (w 0x2c2a224c4db0891 0x135c58c47ab89c2 0x136e26d893889af 0x4fa49cc0290459) (w 0x161c45241b7836e 0x2c666a787f29617 0x353e3c1839f108d 0x21726edc39f0c75))) (q (q (w 0x3145624a5f94be 0x15562848554958b 0x21326eec15b1a05 0x344a6efc8490876) (w 0x175c3594de180b2 0x37961d386ae9bc7 0x161c2e889830b49 0x209441488270a9a)) (q (w 0x15346bf48259056 0x2d1a413cd230be6 0xe8c6f2498385b2 0x27be09a89ee968f) (w 0x2d5c5da81790b25 0x1f9c1cf868c8b27 0x16443fa8d450efa 0x348e06082968d1b))))))) (q (q (q (q (q (q (w 0x1ef43f584ab1589 0x21c2562c7e30fea 0x1b5c5f44de58956 0x35f26f3c3db1746) (w 0x37a65018d110876 0x8c26efcddf10b1 0x3714649407780ee 0xbc0ee4231867a)) (q (w 0x2b026f5c3871b8b 0x2b066ae81dd1392 0x125a6f6c04b06cd 0x25626f7c33b01c6) (w 0x30f46154df191da 0x37ce1108bd50a26 0x24ce110893316bd 0x29ba6fac0e11be5))) (q (q (w 0x7742bf83870376 0x6ee0d1833d00b2 0x37de4068869170d 0x183a6fcc0dd1905) (w 0xe6c3f34dfb89da 0x38406d87bc9bfb 0x19b633682b89bff 0x122424383eb182d)) (q (w 0x29e613c8a788913 0x81260bc1a31b61 0x128c3b04db191ae 0x1d86489875d13ce) (w 0x33ea700c3390c25 0x380e1f082cd07ee 0x3816095812d0b71 0x381e5698d4303b9)))) (q (q (q (w 0x381a701ce030cdd 0xbc1164e078346 0xc4c05e4e098d9a 0x6ac3b940bd861e) (w 0x382e0f189c88627 0x383601680250c25 0x2d3a707c49d0921 0x1eac3f34e118b82)) (q (w 0xcb42494e138fea 0x385636b84ca8927 0x3824366802712fd 0xf361e68da88d9b) (w 0xcec02c8b270c25 0xadc49f82969b53 0x274234ac6a30d2a 0x81c47c493f87b2))) (q (q (w 0x1fd4273888a91f3 0x1fac27488709c13 0xce45104d759aea 0x2d2e0c58b4a9c2f) (w 0x1026204840f0d01 0x103e3f884e910ed 0x38663f984e910f1 0x1ea270dc5030089)) (q (w 0x2a70ec79d09d2 0x138c3f94e1f8022 0x138c44a4e21912e 0x138443c4e238fe2) (w 0x13843c54e25912e 0x2ad427080fa9c4f 0xae44ca829481f7 0x7b427387e30316))))) (q (q (q (q (w 0x317412d82070016 0x4d43068c2a932b 0x2e44ca815f04ae 0x2e651b8045014e) (w 0x2e44cace0d1b51 0x11205cc5131c12 0x2e605c8b819702 0x1344658b4b0fc5)) (q (w 0x2c30984e70066 0x2d3c103833b146e 0x2e470489951266 0x26540718bf4932b) (w 0x11044c640b98172 0x1ea42a68da104f2 0x2c272887f10f2 0x1145b581ed0c1a))) (q (q (w 0x2d2e0cf82a6932b 0x1ea4059860d10fd 0x7e400584e510f2 0x11404e811916d2) (w 0x26525b5c0b913a6 0x288a4cac0b91b26 0x274c5b5899501c6 0x7b45fb40b98172)) (q (w 0x127451b8c2104ca 0x16142cc813300ae 0x126c24b85c10afe 0x1647068dc3004e) (w 0x2e433383391c02 0x357c24b4667808a 0x199c4e9833f01c6 0x18345f440b98172)))) (q (q (q (w 0x1143068de68ccf 0x179409c8d9a932b 0x12f46ae85c7020e 0x144c59a833f0922) (w 0x2e41ed8045132a 0x38646ce857e820f 0x78431b413985de 0x1b7446e872f0272)) (q (w 0x95c12985ff149a 0xb6428381070b7a 0xc6459380251aba 0x12f416b82ef1c32) (w 0x28c463833f0922 0x144c59a8b430856 0xf6c52e8045132a 0x138c3ef40b98172))) (q (q (w 0x27441c14107903a 0x11422a84250273 0x115438c8be884a7 0x274451c431988ba) (w 0x109602283d7084e 0x138c4258d6913f5 0x36623efc1ed158a 0x17c42d4814504e6)) (q (w 0x233c52586050be6 0x27dc4798a6711a6 0x1a7434f86a111ba 0x7b42a682b90d36) (w 0x35d46a4892b020e 0x1eb4271879c828b 0x23640f18b78903b 0x17cc3a98a670b52)))))) (q (q (q (q (q (w 0x153413c838d076a 0xf9464c8a49028a 0x199c12b85cf05b2 0x10942e685c30852) (w 0x35d471080450632 0x28c050881d1c46 0x4e20a2c0b91c3e 0x4e602283d7084e)) (q (w 0x9e436e88ef0e2d 0x18340838a4903da 0x35d471080450376 0x153413c8bac8633) (w 0x10a416c8318884b 0x144c19e82530272 0x388c6ba81450a0e 0x387c05180a1103a))) (q (q (w 0x1fc07a41398172 0x4742cb81bd028b 0x11427f87df06c2 0x41c103821d003a) (w 0x2d3c59883871266 0xf5c16b8331035e 0x4e47118045164a 0x1792129c0b91c3e)) (q (w 0x10ac10e845d08aa 0x28ac12985cd0b86 0x2e470f8139008a 0x27441eb8b2284a7) (w 0xc6440e4455875a 0x164708842b08be 0xcf41c1838705b2 0x115412985070a26)))) (q (q (q (w 0x2e470f81391c46 0x2cc44bf4253808a 0x94c05c8e1f00ae 0xc66282804484a7) (w 0x353c212425384a6 0xac5ae8b8b13f6 0x25fc08b8119017e 0x1143068b591aea)) (q (w 0x17cc65783bc884b 0x23cc53388d3119e 0x1a6c34f86a111ba 0x9e400a82bb02ca) (w 0x45c0898b5d055e 0x12402a82011196 0x81c10e854d084a 0x17846fa859516b2))) (q (q (w 0xbe416582fd0c1a 0x2d440228e1b085e 0x35d409c8e1f1c4a 0x25fa00ac0b904a6) (w 0x54157cad31596 0x2e41298d751c3e 0x7740168db0802b 0x46451181a306e2)) (q (w 0x144c2e08b4f00aa 0x387c3378045002a 0x2e41298d750272 0x222427387f2802b) (w 0x4e62c38d868173 0x1d2c20a8a810c8d 0x2a6c2048905124a 0x139c2a687f714aa))))) (q (q (q (q (w 0x18340058253949e 0x382405c8015008a 0x26bc00a85150e06 0x39c116437193a6) (w 0x94e1298e08845b 0x126c24b84bd07bd 0xf046174409808a 0x1b7432385f105b2)) (q (w 0x1d8c46e8a8111e6 0x10562a685090eba 0x1fd2101c2030921 0x1e2a212c89909c6) (w 0x4ec102459589c6 0x6bc18d89c913a2 0xac5098ce315f6 0x125c1ea80e7004a))) (q (q (w 0xdc400a8045147e 0x2ecc1c141af8676 0xdc402284fd1662 0x180a27ec1af0676) (w 0x22d469088b9082a 0x22c430686038b0e 0x13f459282d7115a 0x6bc24e84bf097a)) (q (w 0x6be1b88015008a 0x21ea27ec4e910f9 0x1fda333c7f509d2 0x78c53044fd89fa) (w 0x71415d85350c6e 0x1d2c3a988ed11ba 0x174413c85f30eae 0x38743068a4d0a9a)))) (q (q (q (w 0x161c1b880450142 0x199c00a84fd0a12 0x15520e2c1af1c32 0x10cc22e8a4d0ba2) (w 0x17443404555808a 0xb643068a4d0a9a 0x19bc1e08555085e 0x14241b88045038a)) (q (w 0x3864333801509fa 0x145460941af835e 0x257c0d78015067e 0x5428a81af067e) (w 0x7164768d1c835f 0x38840838aeb0e76 0x292c4c483bc86e3 0x77416c814103c6))) (q (q (w 0x1646a4838903c2 0x1146ba83710a0a 0x10942c38e211492 0x138c3fb4371835e) (w 0x18341b845559136 0x8d42cc4371808a 0x2b4c565857b075a 0x35d41b8833d1456)) (q (w 0x5428a8045035e 0x29d42348924835f 0x22d44588d210a12 0x34842c3867e86e3) (w 0x168a234c54d1162 0x191a31bc56d14fe 0x3512323c587151a 0x2d922cac1ef0b2a)))))))) (q (q (q (q (q (q (w 0x1ea233fc2d106aa 0x13943d446818166 0x1d8e272887e8e2f 0xa424b47df911e) (w 0x28c40ec0e3021a 0x357c6f781ae9113 0x21e4340887e91b3 0x7e4005868189ca)) (q (w 0x4645b4810d013a 0x236402281af01c6 0x2364014840891b3 0x10260d7801501c6) (w 0x25b4099828f0e3d 0x2bbc6718b4f0d9a 0x28c07181170226 0x6bc00a80450812))) (q (q (w 0x387c147c0450c1a 0x338c2828b3a8813 0x15c4bf8cab005a 0x5402284090146) (w 0x160456d4409835e 0x1a6c46e854d0a6e 0x380a2c0c69f11e6 0xa3c2048b610146)) (q (w 0x1d6200ac015035e 0x174438041af81c6 0x139443e887f0f52 0x274c02281170016) (w 0x2c2208762851f 0x45c0058717051e 0x125a147c04513a6 0x1f22204c33501ce)))) (q (q (q (w 0x2552366c87116e6 0x274c4d787018676 0x1c7e0f681ce8e2f 0x311433a8a370282) (w 0x182428387691a7a 0xcc2c3860d1516 0xe0c1c48e09063a 0x12f416b82f1170a)) (q (w 0x11438b849d097e 0x544e98a3b135e 0x387c6af8def05e3 0x1b042868ae88e2f) (w 0x12e45a386ab0e12 0x27dc5338dc11652 0x1a842ab85d714e6 0x26344ec869b0d3a))) (q (q (w 0x11040fc88fb1952 0x1ea43e48b6904f2 0x11408b81130232 0x216c43a8b6108f2) (w 0x12e62728da116ce 0x12e42abc0e31881 0x13fc5b080150a56 0x183400584e510fe)) (q (w 0xbc638b82f1008a 0x1c5e1788c6b0029 0x259c6da8381108d 0x1644333868d09d2) (w 0x211c27487e28703 0x1cec13c8df08d1b 0x152c05085a51c3a 0xbc400a8541085e))))) (q (q (q (q (w 0x20823acc1ed0e2e 0xd8409085970036 0x374012801f0702 0x102419a8c73092e) (w 0x1d64179842705ae 0xf5428b8d3d147a 0x542818ba307b6 0x161c526840f05e2)) (q (w 0x6e38b80450cce 0x16cc51e81c50e85 0x13f42838a430ba2 0xf6c56580250056) (w 0xcfc24884970782 0x6c38b82f1002a 0x169200dc717149a 0x152c53381c583da))) (q (q (w 0x34f42a08765147a 0x199c28b8587179a 0xe0627e8a4d002a 0x16cc540875d0c0d) (w 0x17441c0895f0a0e 0x10a427e83c1091a 0x2d0c16b82f3118e 0x6c24e84bf097a)) (q (w 0x54022840f149a 0xbc200dc71705e2 0x11427f801b1112 0x4c200dc0450c1a) (w 0x1e2a0c3c6af030e 0x1e1a1c0c4e1073e 0x368436644099c4e 0xe7c5788898891b)))) (q (q (q (w 0x1f22246c48d09c2 0x36fc6b7803d11a2 0x5041f08b1f039e 0x44c28b8d3d0a86) (w 0x5405185030856 0x152c34d890103f2 0x23ec34f88f30be6 0x2d7413c81190812)) (q (w 0x2d6407d8d75022e 0x1c5c00d82f10c1a 0x6f415946af808a 0xa9c152857f0436) (w 0x32ac0d280e10052 0x31cc5c882ae837b 0x140c21786af037a 0x35d405180450226))) (q (q (w 0x6f617887170036 0x14446ea86e30475 0x23ec484848c8437 0x4645ae840904f2) (w 0x6f410d8113022e 0x54022860d16b2 0x1c5c00d8d7505e2 0x1f2427087cc802b)) (q (w 0x5618c80148037 0x6f642484e70fc5 0x20c210dc6e3186d 0x8ee00a87e109d2) (w 0x9b4157c5d10905 0x8ec022860d149a 0xbc627e86670b0e 0x2cd43a583c10b6d)))))) (q (q (q (q (q (w 0x1142198b430bea 0x2a041e08aa6891b 0xadc041869b0856 0x1744109848d193a) (w 0x310c346448d84da 0x183452682f1091a 0x13f420789d3008a 0xcb45a1423b8476)) (q (w 0x1f84136841085e3 0x22b2207c01509ce 0x5244ee441188d2 0x1c0411d446984da) (w 0x1f842738832891b 0x139c3fb44e9802a 0x139c20787f689fb 0x10420dec00b037a))) (q (q (w 0x148c45c8b030b26 0x114219845d1686 0x161c2848636881f 0x22b42a686468823) (w 0x22d445c8d211162 0x16de1e083d513a2 0x2c0c1ea852313a1 0x80a2fac3ad1276)) (q (w 0x145c30685930b6e 0xeb41c6840f0bea 0x80e022823b091a 0x103e68b85d109f9) (w 0x8b21bdc37b0459 0xec44a0422d8676 0x145c1bd80451476 0xdee11d8203091a)))) (q (q (q (w 0x22342088b9f0c8d 0x12341c682530a9a 0x80c7048a4f081e 0x2e41bd81bc84a7) (w 0x2e61018a4f04a6 0x16cc0fc88ef0e85 0x139c13687f70efa 0x1c0c1e085070016)) (q (w 0x293c20780b91276 0x11424684e9076a 0x1df205cc2030476 0x2eb20dec78909ce) (w 0x183405c420383f2 0x138c41a40b9808a 0x181211dc0150fc2 0x164c2c38e21082a))) (q (q (w 0x29242e88d75135e 0x145c05c84250aaa 0xdee19e89ba84a7 0xec642584e30fc5) (w 0x1534207c26d11ed 0x35d44d7837b1c42 0x155452485d10476 0x112208c0b904a6)) (q (w 0x105671189af1686 0x8ec02c88cb15b1 0x23b419e8b2f1aea 0x141c1e085b30e86) (w 0x15544d785930d12 0x2e420a8d751492 0x139e136823a891b 0x77c0a089f90761))))) (q (q (q (q (w 0x15ec1be857d0342 0x16140f18595020e 0x307c53385a30b52 0x139c2f987570ea6) (w 0x38842a685150476 0xe341da83ad091a 0x29242aa85d104a6 0x2e46ba80450822)) (q (w 0x1e2c271877c8173 0x11430680b884a7 0x274a1becc330173 0x23b447d43b18e02) (w 0x6f40fc8b290e76 0x9b41d8838d076a 0x274c2748e09149e 0x1d6a0dec04506fa))) (q (q (w 0x18340de4411989e 0x24fc1d841bd808a 0xdf44e98a3b1276 0x6f605c8045037a) (w 0x388409c8a5b020d 0x183452484e718d6 0x26bc6ba8015008a 0x172209cc1bd084a)) (q (w 0x139c12585f3040e 0x1cec3998c1f11e6 0x161c524854d0b46 0x1a2471085130c1a) (w 0x11545a183d70106 0x4e41c683ad13a2 0x388c6ba8045084a 0x2e40de89af0476)))) (q (q (q (w 0x41c2c28d868273 0x546a48a5b0afe 0x1143068a4909ce 0x35d409c837b1c42) (w 0x4e419e81bd135e 0x2922083c1bd1aea 0x6f4022860d09ce 0x41c1da82528273)) (q (w 0x80c0de8d75008a 0x1834524854d0272 0x10541eb86891c42 0x41c1c683ad13a2) (w 0x6f44d78d751c46 0x11427f80450172 0x2fa45a2895e8173 0x3ec4ec41078dae))) (q (q (w 0x18241c08de48273 0x161c6fb41bd8b4e 0xe7c0fc87768407 0xadc55a8ab90d42) (w 0x138444c423b93b2 0x2e92125cda10b0e 0x540228253822e 0x2adc11d437b8172)) (q (w 0x11405c811913b2 0x142c61288c086fb 0x120c32b86d50b0e 0x14742f4854d140a) (w 0x75b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805979736741134342),(5,1753174),(8,14630510679),(10,1499231),(13,981897978934190108),(34,1835103),(40,1414162722278776874),(50,247617326743437667335059791901),(51,12215115830),(58,14020615495787379368038),(59,126034796591680911625658393),(60,247607957310063223078939590662),(61,927841585306673206),(62,73752592536779443454320793),(71,14351864157160289329175),(73,11677712430),(77,118477903405421912725274630),(87,3166841946426044148032764345832170247262806042),(88,123707273240630),(89,544992185599524889),(90,13651113095330943262770),(92,1294431),(94,7416487435122425118868),(103,205517995937372218446829543430),(104,113808983597131),(105,14955417426364607916704153666395979791),(118,3579078221850168516630),(120,995398884292706461),(125,8929206029652008542303),(131,74962366992198103599915208),(133,102816149790865),(151,18943669410322359384823862392581906466),(152,14905419600110310195234),(156,73148055794909252502093880),(161,130873009199293903900368938),(162,544757697290793402271590973580),(165,544999333834850360),(167,14462490573459618586630),(168,10847144907794660253702),(169,10847144912192706764806),(180,8412728729038447386839),(182,1914089222441812010),(184,127243279689435022388150280),(193,8560118009301033877543),(195,145657470096019569166547280476480911769634),(198,1342104577880981547),(199,1342130966160048171),(200,1342130966965354539),(201,842269349196734606),(215,120960977576095),(217,1026919682966642856),(219,1067478468093370536),(221,15772278959),(222,7708226839150606677115665945853981),(223,1094503917570736158),(224,129207784546474),(226,202317388120111),(235,792729753094307879),(237,792729752825872427),(242,14315123789751940145186),(244,1657391190573965353),(256,11879694480),(257,8633567165039774171176),(260,896331460222980056011221336171),(262,1026924631440031901),(267,11289920813158069854226),(268,34456821090472030252523526),(269,8929264587446643253417),(274,1026941125456511118),(278,1089991520709894331),(280,1058459723429658766),(282,1067464173972308110),(285,73147612793828307448299576),(286,1657383493254381585),(293,1053962173397442655),(296,8043618171433854951451),(297,1117016414861123641),(300,828762947891413043),(311,121502545199184),(317,21475827737),(318,614054529363309102598229131288),(326,1116994424628740273),(327,1117025762857828447),(333,120410617757883),(334,423388948615282714),(335,842273747780321437),(343,66528171884600),(344,4243233078744483151910),(350,123615100291544634567647238),(356,114363102445583),(370,2028456387322359838346025126608914),(372,113811266068650),(373,6937391252185562137352696987500616),(374,252565762575990229080561827846),(376,68917073739274662092333259),(381,299614436314715732124461498402),(389,127243279833567804797796360),(390,129208053096635),(393,2312442299146564760276648040136722),(396,1712223),(397,1013423729169260689),(401,1094498417932353582),(403,1486237360290627659),(404,1486246156383649867),(405,1486246157188956235),(422,2028481146123219314910669719347234),(429,1040455772025569454),(431,8154384215269987958920),(435,129204428857486),(437,1058472370632253585),(440,5030636815415238382296065257562200),(445,16643776569),(446,73148646090719611207745592),(447,32438814588954),(448,981863889979973711),(470,33799924071970554330170850725040805633482830659640),(477,123159329751184),(478,1657391190574424112),(481,6863017556719449718934),(486,2332724718724998253256492586385414),(487,12470404365078758055954),(488,12470512451469814947858),(489,12470512453668838203410),(504,1013428126947156118),(511,1094503917571219669),(512,1711488268481282155),(513,1121524412602171542),(514,51681006338074),(516,981897978128883728),(517,9003105606939157643476),(518,29319919527921814218432543),(519,66528238960695),(520,7896026205551489114135),(523,1612380482732572742),(528,8412692696942356586638),(534,972895731106103367),(545,1121523315976298665),(548,12987052816778924777545),(550,9150422813660022513722),(554,73450656270314461604733078),(560,1121521666105204940),(561,1026940026482163865),(563,1121521666642092236),(564,4464575966839122026518),(566,12765628834200219279389),(568,1121521666105114777),(569,1117015867454570648),(570,9150422813659485626426),(571,74961665934849711505924253),(573,58830449524778),(574,6510018591),(577,7785513016),(580,470970237928200222236037187581012574011418),(585,8117553796213210980506),(588,990912328102002771),(594,12765583798204147130397),(596,770104),(599,123314123386407213708361757),(601,1053962165746786371),(603,13208337187768711716937),(604,579420623517682048550023454807),(611,1026944424931295389),(615,123160135155868),(616,3023201),(619,7785422939),(620,12618009843415447429145),(621,555396320233986056471815510634630555992130),(622,3579082725447916797974),(623,12618090910408166268998),(629,118478272524987259750563870),(632,208914994700379),(640,932341340804661275),(646,194621209362531),(647,194621209395299),(649,15705358563),(650,16242229475),(651,16242262243),(675,1121523314097201318),(683,129207382007967),(685,13282196222757367775272),(688,128108541313192),(689,136355079848104),(691,129207784276011),(692,940939005888312295069405503514),(698,130306826453197),(704,97024229799632157849092134),(712,927828394320977935),(713,9150675058678522634447),(715,15906717868),(716,15906472108),(717,202317119479825),(728,940939013525358918276846411805),(749,13724918087124272185396),(752,9150679559526484951190),(753,134706416476340),(754,136355885252788),(758,1058470169864003759),(759,13577348622738778431536),(764,1094498966815842487),(766,1058470171944501402),(769,74962330071681203604086876),(773,3539038),(776,1751936541212688390),(777,1035945575932575886),(778,1769950939722170374),(779,1787965338231652358),(780,14315123789751604543522),(781,1823994135250616326),(782,1842008533760098310),(783,15089887040847405711394),(784,118211393167510),(785,3449143),(786,1026944424931451080),(787,3514655),(788,3547451),(789,8523422700980246069390),(792,193138595101796551330933891078),(793,36574286156395327020269648),(794,2434178864865653283477311055216692),(796,13208332681419566997542),(797,12322888959833724805134),(799,3514653),(800,176478797561904),(801,3383583),(805,43432789884945),(806,3514715),(807,14499591230488700059682),(808,1094498968896454834),(809,14794739135668052885538),(810,14499591248083033849922),(812,74960116147105199498666038),(813,126039482614137331198418970),(814,297137347494716228791800496162),(816,12323339328593695793231),(817,3187015),(818,3186987),(821,3350827),(822,26391433527334),(823,1035946125889749142),(824,1008923974476701785),(825,232756908816962640674497576974),(826,3547439),(827,14352080331592878678034),(830,3219787),(831,8929291605748087439565),(832,74961887246206007723614256),(833,43433863667734),(834,58830046756912),(835,1292563332980850710),(836,1040450275608510671),(837,1008889885857620023),(839,193520556793873),(840,481936841134981167),(841,517965638153986074),(842,1927641255895326746),(843,133606502392039),(844,136355885326525),(850,6979977264),(851,3219795),(852,492728548786953075409384194062),(853,14647165200672710262850),(854,3318091),(856,1288077325875011610),(857,15052993570294320398402),(858,396364600662482975),(859,1360181105307025455),(860,8265136754352538648718),(861,122408203798455938494070850),(862,3187019),(863,102266997989527),(865,120410483581087),(867,1117015863091470423),(871,3514703),(874,3187027),(875,133605831188693),(878,1612355193965133894),(879,27506309415048039130251290),(880,1288072926217846801),(884,2842945),(885,133605831123122),(887,11437373169657520209951),(888,2028478672963555933725056765018140),(890,522476934362710042),(891,481935743771099215),(894,36574286124868480227016760),(899,2454431560583041301546289728946210),(902,486442092378849309),(903,202324166148144),(904,175925551816729),(905,10551974489564368805902),(906,64987511112390551941013518),(908,119861331779735),(910,58830449508426),(911,166029410222094),(912,2974017),(913,3416427),(914,113259362132049),(915,129204361674894),(918,481935191666040849),(920,770095),(922,13356541721272637874250),(923,1040449725382910150),(924,117570471193471488694116358),(926,3375152),(927,1117021357562339383),(928,3449203),(930,297140974714950986839901093940),(932,7248412720),(934,126042102344531422933901343),(935,481935193277063182),(936,103366643802269),(938,1058448728716075162),(943,3121246),(944,6510329947),(949,1288079525166702614),(950,1094498968963571890),(951,1558298803491651610),(952,10551974509357457203214),(953,282280554095039643588122443794),(954,1121529911972389045),(959,133055538471123),(981,12765628834750780792858),(1007,1117010369157464159),(1021,9187573052624927908041),(1025,8966176092743230144678),(1034,32039965665507388009103366),(1037,8670996659618042208458),(1038,120960977199254),(1039,3652689537967054798854),(1041,2434136767347830231678982132613144),(1042,74962330094207452573990958),(1043,7626800102381012027721990114582584),(1123,1094495120471548102),(1124,1008901983707070513),(1125,11678122033),(1126,1504255607157899334),(1127,196819561537603),(1129,196819561537571),(1130,125359158403281),(1131,129206173704365),(1133,11142049619144025038865),(1134,3383655),(1135,1044962121573064870),(1136,2629919),(1137,1117019166458323040),(1138,2170465435547780508135207559380998),(1139,2351152),(1140,3579064714900986707990),(1141,1058459725644292241),(1142,3547457),(1144,28411823044004410940399630),(1145,3449209),(1146,6863017558368784269427),(1148,1414228696466153519),(1149,21475295249),(1150,8264979067335235330075),(1151,1094503917638443206),(1152,3383599),(1153,1585320401054597151),(1154,1693419988130259032),(1155,8486484160886587252763),(1156,3121473),(1157,3506270),(1158,6368958896100904042723409526079528),(1159,51679127093270),(1160,51679127060494),(1161,3383390),(1162,544992735825428536),(1163,26391433527310),(1164,2892087),(1165,3579064711049407315990),(1166,7248527452),(1167,118211460325577),(1168,53332622901328),(1169,3579064711052628934726),(1171,3383611),(1172,711647912471961630),(1173,113811198918822),(1174,3800452647788931833870),(1175,3481959),(1176,12765561280205473407007),(1178,544999333499224152),(1179,66526762164272),(1180,8929210537654111912079),(1181,1058466873409683663),(1182,297140974715023048830978760738),(1185,1094495670428688586),(1186,93698170950993854387904562),(1187,128107534688406),(1188,3023169),(1189,544992186069549104),(1190,1026937277300465809),(1191,3547423),(1192,1058448728514674830),(1193,777516413888008653463013933100),(1195,1094478076094898346),(1196,21475295279),(1197,2482463),(1198,12618090910408166268950),(1200,101167352135703),(1201,108205613165563492789141574),(1202,1585320401457315857),(1204,1288079525166702606),(1205,30239925411862),(1206,103915862720668),(1207,103915862761628),(1208,1040440377856114857),(1209,1094498968963571893),(1210,1089956879851757596),(1211,15200662105624205197360),(1212,134704335896755),(1213,67963150245877619886192060354712141858),(1214,7248511024),(1215,968374535870169230),(1216,6789226027888662675487),(1217,118761684787223),(1218,208915330334773),(1219,1504255607157899278),(1220,3023207),(1221,11142189231282564939793),(1223,129758144102575),(1224,2621617),(1225,8523413693780588937390),(1227,26391433494542),(1228,28411527860064937010446350),(1229,1044962122311065775),(1230,423364205576634385),(1231,1121523315976364201),(1232,53332421509168),(1233,6308692015),(1234,3514721),(1235,436899746691874863),(1236,7181303856),(1237,3481935),(1238,13208337187768711635017),(1240,3383643),(1241,15839617250),(1242,3416379),(1243,2580767),(1244,3121499),(1245,1040449725382910154),(1246,3440734),(1247,1121530461661241528),(1248,51681006338090),(1249,3481903),(1250,19949416053143706691321862),(1251,1094503917571113162),(1252,96768768688283),(1253,1396217593001721878),(1254,1040450275608436886),(1255,129207784399023),(1256,1026944424327389391),(1258,1878064824006098994),(1259,128108541386920),(1260,66528238829624),(1261,810742502202261534),(1262,252231818924048406),(1263,10551947481162623344671),(1264,3449175),(1265,3383639),(1266,109411771653779054783848495),(1267,770096),(1268,1526756559844163590),(1269,1040455773099507878),(1270,1094503917571063974),(1271,8929061902373466005673),(1272,1040432131183337622),(1273,9150593984536427307062),(1274,1116992773615460380),(1275,3416445),(1276,11437499272096421175334),(1278,1117015865104793657),(1279,1121496924475826326),(1280,932341891634380959),(1281,963869287847886934),(1282,14315123807345938333762),(1283,1067482319471370445),(1284,123623216985055448724135950),(1285,21475827765),(1286,8412701700842472407194),(1287,133606032556210),(1288,16309330098),(1290,125908511481958),(1291,12617998514),(1292,53332622934096),(1293,1094503917638443174),(1294,2891824),(1295,8375664084311025746090),(1296,8412701699742960402574),(1297,96217939001494),(1298,1062978718233223343),(1299,932341340804694166),(1300,1094504467595583658),(1301,129207784571087),(1302,3383631),(1303,2892111),(1304,3416411),(1305,968388282987126926),(1306,2744607),(1308,13960339654),(1312,1044962120432017583),(1313,1040432130981970062),(1314,1040443126635159694),(1315,7896143326083057901743),(1317,1612355193964904486),(1320,8966135553749580988598),(1321,8633787858466026315806),(1322,8929278060856559296542),(1323,8634085096041432768608),(1324,1094498968359354550),(1325,968388282986971311),(1326,16309330130),(1327,1540348726613663766),(1329,8486340030308973068315),(1330,4243215057748501389391),(1331,3481969),(1332,202317119479885),(1333,123159933321309),(1334,129206173802669),(1335,15906513068),(1336,123159598211216),(1337,3383659),(1339,1414189110826229786),(1340,1441218404366360593),(1341,120410080493651),(1342,1117015867252736089),(1344,3383667),(1345,51680335159311),(1346,101716571013289),(1347,113811198918825),(1348,7785381944),(1351,102816753819802),(1352,842269349196808334),(1353,833262149740863630),(1354,247613398103517356855681761286),(1355,247607957051759260403119570950),(1356,127558852591655),(1357,1116979576859156510),(1358,3416435),(1359,96218408771726),(1360,102816284008621),(1361,145657470096019569166547312004427082432546),(1362,282281160255261575416230772770),(1363,1666398390298755122),(1364,30790016876566),(1365,12322906976431257542726),(1366,136349642858551),(1367,58827831894042),(1368,7181418588),(1369,119857237205085),(1370,1089984367642452046),(1371,1089999760805240941),(1372,1089950282781990928),(1373,1414193508872806426),(1374,8486321992267675230262),(1375,8117414163180929892500),(1376,1094495120404119727),(1377,13208332681418425950255),(1379,2150183029571791866376423528005666),(1380,8265118744350733107257),(1381,15772434587),(1382,172634801659930),(1383,1058466322848465038),(1384,1058470170803527855),(1385,15772434575),(1386,121510666248348),(1387,128653464543262),(1390,208914994782253),(1391,1089973926376104090),(1392,24763629616),(1393,7969961829223346978968),(1394,7896134288640320413774),(1395,13651108582383788974135),(1396,896368328807712184897381187660),(1397,1657391190574424111),(1398,30790016974870),(1399,968374536943952026),(1401,1040432681274695830),(1402,3481963),(1403,15906611372),(1404,103915594293390),(1405,96218677321870),(1406,117269494108169190139822114),(1407,13355960682153647882282),(1408,6510313560),(1409,1058470171944542412),(1410,12765664862997775114269),(1411,986391134678106271),(1412,8043492043707663343646),(1413,128657893728352),(1414,599232500292505206097327014088),(1415,58830852178000),(1416,53332421574704),(1417,121508585685149),(1418,1116976274162892822),(1419,1008892638462214160),(1420,8486430102296889712670),(1421,1058466323049865370),(1422,25502244956),(1424,1121529913046130869),(1427,1094495120404332698),(1428,202317320814640),(1429,3449191),(1430,129206509232294),(1431,1040449725315760270),(1432,13960339611),(1433,128108541313191),(1435,8966144560948835467414),(1436,8412710711340798976150),(1437,936862535503962271),(1438,118211594494102),(1439,120410617782426),(1440,99517681959056),(1441,1026944424662982860),(1443,14942313105852398583825),(1444,8744526850458294542350),(1445,102816284008602),(1446,126456253759655),(1447,1035928531555958934),(1449,193520556802127),(1450,101167351095319),(1451,1044962122311327951),(1452,1117012568180719711),(1453,981897980679020598),(1454,981897978665754648),(1455,1094477526070509718),(1456,119861130412127),(1457,1094477526070542490),(1460,963883579619401744),(1462,981871586695684126),(1463,1094503917571219657),(1464,8966104026902922125513),(1466,58829979385885),(1467,8523233530552564129959),(1468,11812593830),(1469,119311374598343),(1470,436900847076180016),(1471,1094495120471548054),(1472,120410416078943),(1473,1094498968963555482),(1474,1058466322915647686),(1475,32946327961798488759795746),(1476,6715398548333900587023),(1477,93468153200689),(1478,1288077324264357913),(1479,1094498968359362743),(1481,2842911),(1482,53332622934104),(1483,202317321011280),(1484,252563344724350999822212415494),(1485,53332421525578),(1486,788225053955334286),(1488,127007620407462),(1489,14765744338),(1490,136351656902713),(1491,199018786078794),(1492,109412682498185),(1493,118761684885527),(1495,9150679564477508575415),(1496,10551960980964509982742),(1498,1040455773166624934),(1499,1040449725517127830),(1500,1558295504352436253),(1501,1445708813008863320),(1502,1693419987324829721),(1503,127558852821031),(1504,936862535235395729),(1505,1099011914909311159),(1506,31243321878943707634555287773012210295862385197087),(1507,53332488683599),(1508,1657384043413250121),(1509,8486475169637500305608),(1511,423381797762678801),(1512,1657384043480358991),(1513,208928684867637),(1514,1094503914618151066),(1515,193520556769359),(1516,53332622901327),(1517,423388396711567382),(1518,1121523315976626377),(1519,3407966),(1520,53332622901277),(1521,6510305368),(1522,8929206035155875692742),(1523,30225285546890752019488808),(1524,1117026313418997970),(1525,63778855829596),(1526,8412683683694915084441),(1527,1288077325875011598),(1528,74962366992199753001500882),(1529,74961924229792541808378024),(1530,113810125045910),(1532,1013427576117649559),(1533,3473502),(1534,1094504467595583690),(1535,12618090908207934595091),(1536,972895730301067417),(1537,1058466323519676623),(1538,423370803921633306),(1539,12322848430735546228806),(1540,3514711),(1541,8929215044004330725581),(1542,67963555842068352477073370509482319890),(1543,127558852821063),(1544,129206509420689),(1545,1058470172011749578),(1546,238047958786073),(1547,129207784661167),(1548,1612398074918617126),(1549,51681006272538),(1550,7785513054),(1551,3547447),(1553,8523422700980582056135),(1555,1022640630961644136171813126228),(1556,129207382007965),(1557,1117026313418735794),(1558,6775141880085588885621298107613254),(1560,8486466158589753508040),(1561,133605428519127),(1562,1657384043010449455),(1564,53332622934095),(1565,1630361895557636173),(1566,8966135536155247419546),(1567,1094495120404332701),(1570,127008761258150),(1571,136355885252797),(1572,1089973926376063130),(1573,27649310768),(1574,103366643761309),(1576,21475827753),(1577,824254950418817166),(1578,118211594469399),(1579,21475295273),(1580,940931148387020655640126701602),(1581,8929264583050610270409),(1582,1094477526137757862),(1583,172634801659954),(1584,1026942225773822109),(1585,262473513392659557448776220706),(1586,522480785271013458),(1587,127006881423459),(1588,3724368744495445259213762556098501381221564482),(1589,127008023118031),(1590,927820694585851996),(1591,8523413693780991590574),(1592,8560329705972183711912),(1593,1089973376687325334),(1594,28723388447),(1595,1121523315976560841),(1596,1094478076094898330),(1597,1657383493724545103),(1598,1121529911972421813),(1599,1121530463204868153),(1600,1121523865060548665),(1601,8412701696994047139994),(1602,1040450275608486038),(1603,1842027226665984034),(1604,13208413748962376736809),(1605,282280554205729115229634494482),(1606,1058472916629209118),(1607,127006881923177),(1608,1094503916765667511),(1609,129206576603278),(1610,129206576603281),(1611,1121529913046376658),(1613,134156727894067),(1614,517946396499173398),(1615,129207784521915),(1616,544988887534731320),(1617,436899197003096081),(1618,128104850071694),(1619,8670983144970063831185),(1620,66528171720760),(1622,1612413472376422503),(1623,36574323072387726801436706),(1624,1116992772810154000),(1625,74962366992199753001402566),(1626,1117027413668823244),(1627,122407096840658888262115334),(1628,21475270681),(1629,102816149790879),(1630,129758144315567),(1631,103366643802266),(1632,1116992773749981214),(1633,129758144454826),(1634,1094503917571096746),(1635,36574027906474746008993826),(1636,102816485294234),(1637,9150404814659709632569),(1638,1058449279075868826),(1639,120406858768467),(1640,113813011087535),(1641,119861331804371),(1642,1035927981598785678),(1643,124807925784691),(1644,486442092244623407),(1645,1121529913046163637),(1646,1040428282691272873),(1647,1288079523287638030),(1648,8523422699330979070151),(1650,96218677100583),(1651,25503178868),(1652,166029410254886),(1653,981863890114289680),(1654,98412599402522),(1655,73450914556265487358607560),(1656,1121523865061097589),(1657,13208386729564038815782),(1658,100615380738087),(1659,96768767614991),(1660,1925349),(1661,8486475169637231820950),(1662,23690305628),(1663,1035945575932321934),(1664,11812593819),(1665,1117019716348870822),(1666,8043744286519219970071),(1667,936862535235526801),(1668,1008919575893114961),(1669,436900847008981018),(1670,1117025763930816617),(1671,1117021365884239977),(1672,1116991675178483832),(1673,1058472370632253582),(1674,1062225701984066208323351543830),(1676,13355924648408021327914),(1677,968375087236792473),(1678,2621487),(1679,13651113095330339184727),(1680,136355684065397),(1681,1414162721943052317),(1682,124806650757288),(1683,8412557571359201657000),(1684,1089984369185931345),(1685,1116992770998689846),(1686,111613048217770),(1687,1693419988130259000),(1688,1099011914909573335),(1689,58830382399567),(1690,123615100178952994213257234),(1691,129207314825403),(1692,68915671624569631903293594),(1693,6863008500583537827867),(1694,1117019716348993711),(1695,7932924197298468274200),(1696,1878064824006230066),(1697,129207784317098),(1698,711647909250457630),(1699,1040432681274720431),(1700,13960339627),(1701,66528171769948),(1702,8965919312239735300122),(1704,1040418382992457758),(1705,62476170260688123431504759353724174370),(1706,66526762164271),(1707,8523364137141049614495),(1708,11437499272096421175318),(1709,1121521114201645228),(1710,133605361377451),(1712,6979977233),(1713,1053941280395296874),(1714,927840490828922958),(1715,8486430115490425069607),(1716,981870484633411611),(1717,86446239585475346231975950),(1718,8265123242997524987979),(1720,963853886832238615),(1721,711654509138894875),(1723,6862891406993494630427),(1724,7896044219949998620695),(1725,963870386016215063),(1726,1008905284121591904),(1727,1035926881885814886),(1728,911160442019496553499058372642),(1729,9150620988537844391975),(1730,11437373169657520111647),(1732,94911671576630320557309996),(1733,1819518574713471015),(1734,8265069139324829949967),(1735,2914801762269296582678),(1736,10551960991960700018710),(1738,1950125162796302374),(1739,14942313113000029519938),(1743,1044962122311082153),(1744,128656685768782),(1745,1053962166686457949),(1746,122407096840672632358789126),(1747,986403777450582091),(1749,15052993577442286829634),(1750,108203104088588605979025455),(1751,9150625516330889363624),(1753,127005875372207),(1755,810742502202146832),(1756,1094503917571096749),(1757,927827291655610446),(1758,8486186877131357364311),(1760,1711496515086417998),(1762,111612242813070),(1763,708167595791243879978815971350),(1764,990912328639266973),(1765,544992186069614648),(1766,1657391190507315248),(1767,86446239585475346231975958),(1768,1040455771018895529),(1769,702640713217220636),(1771,129206576603295),(1772,10551974491763392094230),(1773,12322888959833657188366),(1774,9150625516330956480680),(1775,9150593984536695742522),(1776,1058472370632253615),(1777,123314898239734150616121410),(1780,74961665921321318558793817),(1781,936862533759131790),(1782,129204428857489),(1783,120960977592479),(1785,9150679561725776683162),(1788,1026941125121343645),(1789,2031713),(1790,927828391167139870),(1791,102814739316764),(1792,8671005662968670707854),(1793,8929260079450915717270),(1794,203417369329699),(1795,15772434607),(1797,96218677207089),(1798,126458200187035),(1799,120410617757789),(1801,856725236946700783730016108570),(1802,8966135556498762973388),(1803,8670996655768945770638),(1805,1777759),(1810,1035947774887903327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460170 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2adc2e88d290b45 0x21a41d643b18be6 0x17a424185870b1a 0x2a044798a670762) (w 0xadc34d869f0d42 0x111c2278479080e 0x11405c811906fa 0x1ee42c382ae86fb)) (q (w 0x2e408b837d0f6e 0xe7c32042af808a 0x12521bec1f911f6 0xf6c5bf83ad820a) (w 0x386c1bd80b9055e 0xec66908a88855f 0xb5c29185291a62 0xabc24e84bf097a))) (q (q (w 0x1e62157c37b008a 0x2e4022811906fa 0xabc43f88c306f6 0x2ad42cd8ab8855f) (w 0x46411d84830bd2 0x2e211dc0450172 0xeb421541af835e 0x148c4d9437d8172)) (q (w 0x8ec2c281af05ae 0xdec15b86a114ce 0x386c157837d07aa 0x8ee70d837d07b6) (w 0x2f2a1d6c3b105ad 0xeb41ed8a5d17e2 0x8ec24e84bf097a 0x386c1bd82af008a)))) (q (q (q (w 0xf540d782d68477 0x22e431288b906fa 0x6be70d80450476 0x226c5c3820b00ed) (w 0x12ac2ac885f100a 0x181c2f98447089e 0x1a744fb80fb0272 0x9b415b869f11e6)) (q (w 0x326a03bc01516b6 0x286c71240fb8a22 0x158c0b88c890282 0x1c240b280130a1e) (w 0x35842278b47170e 0x216c4008cc70bee 0x7e400a8b5b04da 0x92c2c3851f11e6))) (q (q (w 0x2d642ec85d70b56 0x217c4028cc68273 0x176409c84e10b36 0x389209ccb590bae) (w 0x4e42f9854d0d2e 0x6f42c2824b00ee 0x23744fb88f314ce 0x1a6c34e869f0d42)) (q (w 0x2d7420482b703f2 0x44c08b81190036 0x2d6c13680b9008a 0x1de0d78b59002a) (w 0x1ea45b481f90165 0x11408b81190972 0x2ce00584e50172 0x173c07d413980ee))))) (q (q (q (q (w 0x7e44ec896b0d02 0x1ea45b4808d0882 0x2e402281170232 0x2c033826d09ca) (w 0x2e400a813901f7 0x4e603b87df00ee 0x45c4ec84410f51 0x19c272826d156a)) (q (w 0x1dc3ef81390016 0x1de05c8015008a 0x160209cc72d0f25 0x226a0d7c4690106) (w 0x174455c88c10e5a 0xabe544823b92ea 0x4e644b81390fa9 0x540228a5b0645))) (q (q (w 0x7b40d789588647 0x5405c80670292 0x6bc09c88ba835f 0x45c55681190226) (w 0x31ac00a80b900ce 0x2dd43ed41af808a 0x7b40d7889d1186 0x11405c81130646)) (q (w 0x12ac15741af80ee 0x161c11d814a855f 0x226209cc1390a9a 0x4e609c87d7055e) (w 0x230c3ed872d0f31 0x31ac0d78139113a 0x44c08b8119155a 0x5405c806700ee)))) (q (q (q (w 0x375c05c4139808a 0x37ba09cc0770272 0x4e405c814b8c4a 0x309a0d7c077008a) (w 0x34843a583ed0a12 0x209c3018371116a 0x332c6988d6316ae 0x149445c8a151606)) (q (w 0x4dc294813b05a6 0x1a9c00a813d0a46 0x13b41b1847909d6 0x2e407b8407008a) (w 0x4e603b8139035e 0x4e009814702e1 0x2c008814b0089 0x51e05c80770272))) (q (q (w 0x54638833b1675 0x2c00880770172 0x149409b85230272 0xcec6184147828e) (w 0x4e40058011028e 0x1444125407780ee 0x299c0a081bd188a 0x1a743508b1513ee)) (q (w 0x6c20482b703f2 0x10bc04181130232 0x2e462d82f317da 0x545ad82cf0596) (w 0x1dc5b0845b06f6 0x4c6574139808a 0x216c40085f3037a 0xe044fb88f314ce)))))) (q (q (q (q (q (w 0x7e434e869f0d42 0x2d7420482b71ac2 0x44c08b81190036 0x545ad80b9008a) (w 0xbf409c8e250a9a 0x4e03b8b5906f6 0x4403b891f0015 0x360c4ee40118026)) (q (w 0x4e00a88431056 0x1d200dc1f90d09 0x784009882508d2 0x1a740a089f7188a) (w 0xbc5c582bb13ba 0x20c0828109092e 0x19c08b8ba50232 0x11427f80150172))) (q (q (w 0xf6c05c881d0a2e 0x11422d84ff06fa 0x4405c84ff0aae 0x3ea009c04500ee) (w 0x2cc05c87df002a 0x4c14780130fbe 0x4c5c080108027 0x308c46340118172)) (q (w 0x11430680108027 0x1e0c2cd88468023 0x20c42cd8780802b 0x4618c8010808b) (w 0x1e0a03ac19f19a9 0x2c7444c407783f2 0x27dc51884870167 0x4466040b98022)))) (q (q (q (w 0x1b640b5865281f7 0xae45e981ab0a42 0xadc30383eb07a2 0x2e414b812900e6) (w 0x1ce4fb89b50532 0x4e641d80890f65 0x51e00880cb090d 0x13da0a5c0a319f5)) (q (w 0x342400d41718022 0x1dca00dc8a50f1a 0x26e458e41af80d6 0x22946b687ed1262) (w 0x4455841bd9122 0x4467e84f48477 0x7e408887948497 0xabe01e8672851f))) (q (q (w 0x353203bc11100ed 0x134a167c01119da 0x1a5c288835d0dae 0xc8e06282ce8633) (w 0x132a1b8c01113cd 0xb3a1bdc2cb059a 0x78c1b8437d8196 0x14441ae8e148703)) (q (w 0x2f4c3a243ad8d2e 0x27dc1f7838f072a 0x135c5f18a1911da 0xec6008860b17be) (w 0x3141328d5713e9 0x279c03982b71196 0x182c4768bdf080e 0x16ac08c81130022))))) (q (q (q (q (w 0x8ec3eb4073893a 0x105611d87f48813 0x12741be849d00e6 0x131c17e8c5880e7) (w 0x203445788c3084b 0x102416083251162 0x27dc06284851b82 0x2f7c16788ed1462)) (q (w 0x111e008849d0c16 0x113e0898ad50295 0x1b5c5f483c1088d 0x2ca039c0730a26) (w 0x127403980b38ebe 0x31b400d40738022 0x112462c44478022 0x147c452880d1186))) (q (q (w 0x12cc30485870c12 0x23b44fb89a51b82 0x443058bdf1216 0x1f22039c073093a) (w 0xc8c47689f7084a 0x21d424e860b17be 0x4443b880110b6 0x53440f442590fe)) (q (w 0x113c29985370f86 0x35cc2c785d905ba 0x181c62c854d019a 0x31443ea82cf0c12) (w 0xc643e887bf0f8e 0x12741918073084a 0x2f7c4fb860b11da 0x33600889bd1656)))) (q (q (q (w 0x202c26382fd170d 0x1b72227c8ad10ce 0x187c16e870b0a1e 0x153446988cf18b2) (w 0x147c24e8c51089e 0x44c066444f8b1e 0x175c0df844e88b7 0x182430380cb0bb2)) (q (w 0x15942d5849d059e 0x2f7c4fb860b11da 0x116c00889bd1656 0x3360398425019a) (w 0xb3c06581130ff1 0x127419180cd0fb6 0x6fe4008ac6819b 0x202c212c449195d))) (q (q (w 0x534525444f9146 0x112416e8da5106e 0x15344698caf0262 0x121416081bf089e) (w 0x147c0a58bcb0782 0x442c6858f0bb2 0x1f943ee8424837f 0x32c0df87e70fda)) (q (w 0xb3c304860718a2 0x27dc518860b11da 0x2cac48589a517be 0x1d820dfc011137a) (w 0x1bec5a944258022 0x6fc21288a88893 0x1274066837b075a 0x30b2066c0730aca))))))) (q (q (q (q (q (q (w 0x4c444b86ad05ba 0x16142c785d90d2e 0x182430382c7072e 0x27dc3678c5118b2) (w 0x182c5ef890b11da 0x224c42f8565093a 0x22740088871100a 0x1052039c0cd00e6)) (q (w 0x102430684470222 0x127416783230196 0x149c26340cd80e6 0x1a5c3fd8319075a) (w 0x1f9a0dfc073019a 0x1d8443942cf86fa 0x1a2c15b43198022 0x182c476810f0762))) (q (q (w 0x179c03383190022 0xf040a584850582 0x445ef8a311796 0xdec26785ab093a) (w 0x52e03981bf0c1a 0x8ac3a283091359 0x15fc2838185052a 0x2f1c26b83ef0af6)) (q (w 0x1fb418e831f06ba 0x121426587f30fca 0x12741e083f9028e 0xb3c5e580110bce) (w 0x334306837b0296 0x26f43148a311656 0x12740df860b17be 0x33600880730b56)))) (q (q (q (w 0x15b463d82d918cd 0x28b45398a671556 0x161c1cd875d0eca 0x346a0a3c325163a) (w 0x26945a9414b850a 0xb3e4da874c837f 0x4413743198c8a 0x1834039426f8736)) (q (w 0xc7e0088a1880e7 0x21c4039826f1121 0x33627d8073819a 0x6a0decb010379) (w 0xff423b401b8222 0x2f8c1be87ec84df 0x9be219849d04de 0x9bc191cb951121))) (q (q (w 0xdec2678433093a 0x9be00880cd00e6 0x1274125828f16f9 0x133c00d80110866) (w 0x6f424e8073019a 0x1cc0668433093a 0xadc135890c8037 0x26d447681f703e6)) (q (w 0x445ef860b13ce 0x227c2d5857f030a 0x2f8a0dec4650f5e 0x9bc00d81bd0866) (w 0x334265835d06a6 0x1274191807307fa 0x4403980cd0866 0x1ce2c389e48037))))) (q (q (q (q (w 0x2e9a066c39b10e1 0x15342cd41bd864a 0x9be00889128497 0x148c09b852518e1) (w 0xc8e2888992851f 0x13d21becba50575 0x4425443b18022 0x105627f84ce8813)) (q (w 0x1bdc39185cf0e69 0x111e1928bdf17d6 0x111a227c0110e61 0x2ee43f344478022) (w 0x242468e445b8f92 0x1e4c0a4878088d3 0x1eac01b80ce88ef 0x28b44d88375090a))) (q (q (w 0xc941ce84f70df2 0x1f943ee877d0022 0xf0421640378fea 0x10bc1e086a8819f) (w 0x31e2216c0110856 0x2292241c9570056 0x81c4a2448d8dee 0x2f2c2e686231592)) (q (w 0x20dc24683c1137a 0x123600885131146 0x1ca2254c4ff0c1d 0x51c42644b3837e) (w 0x1d420a3c84710aa 0x18340a384b981e6 0x36842b74147893a 0x55c2a344bd90f6)))) (q (q (q (w 0x12a400d8146898f 0x12cc0de4147882a 0x12ce4238855109a 0xa243958c150f51) (w 0x16f40c285ff097a 0x141c06d8a17054a 0x66462644bd9a4a 0x14ec63e8831097a)) (q (w 0x4424180930852 0xf44d3878c897b 0xaec34d8901039a 0xa24571811103da) (w 0x285c2de85ff04ca 0x6140498c7d1a4a 0x120c62681990022 0x12cc214853b097a))) (q (q (w 0x105430681470a0e 0x12f6254849d0036 0x20c43d48bbb0e21 0x2562267c01110e6) (w 0x229456481bd0e42 0x20fc38887b689a7 0x1be44768a731a32 0x61426984f50e0a)) (q (w 0x10cc28380db054a 0x120c04984cf0022 0x1194219860d093a 0x141c25984bd0022) (w 0x1054254860d028e 0x182225ec49d0036 0x170407844d393ee 0x183428384b3097a)))))) (q (q (q (q (q (w 0x127400d84150952 0x3362078c41501e6 0x215442680930b0e 0x2c72259c011108e) (w 0x127440c887b08d2 0xc9468482ae88d3 0xabe00888a50f1a 0xaec0e582650305)) (q (w 0x5c438288ed0cea 0x4fc2af82af0e4a 0x7b400c81850332 0x43c08882a50402) (w 0x66008809301ae 0x2940c2811b055d 0x24c0f680db054a 0xc94021842d0022))) (q (q (w 0x4404988a50fda 0x16fc6cf85fe81af 0xda0c1c55f15c6 0xd7c04181ed1b1e) (w 0x5040b981770856 0xa242ff85430b7e 0x66409f855f0306 0x36c15182a5004e)) (q (w 0x336c16980e9093a 0x11a466d801901ae 0xb4c24e860d0966 0x12cc24180110126) (w 0xde079849d0c1a 0x1ebc0f6804311e1 0x4441b8ac90fda 0x10cc04984cf1602)))) (q (q (q (w 0x6400884650906 0x336c2418093099e 0x127400884650866 0xdc07982d30c1a) (w 0x3c436b84cb0966 0x12a4306837b028e 0x6620a801b093a 0xde008849d0165)) (q (w 0x127422340198032 0x12a2059c84710aa 0x368448e40d78c1a 0x12e405940e98022) (w 0x30e2078c4150036 0x3c424681478022 0x35c1bd849d01d2 0x88458940198032))) (q (q (w 0x6c20a80b30032 0x12c6724019806e 0x1cbc59580150a6a 0x214c2a68913137a) (w 0x68c70385070a22 0x4400d801910b2 0xde61c884c802b 0x1e943c1869b14f1)) (q (w 0x216408e811f1226 0x6c04984150022 0x252a059c011002a 0x213442981ed0736) (w 0x216400c80b3075a 0x6c42380150126 0xff45e540158022 0xd4c51240b387f2))))) (q (q (q (q (w 0x2cc26540d786ba 0x13fc1bd83ad01ae 0x41a06bc0150032 0x3a6288828f0646) (w 0x20f408d854d0089 0x1cbc34d8d5506fa 0x11600881ed1226 0x1fe46c180430e3d)) (q (w 0x2fec4e1804510fe 0x3a404981130022 0x4420a801901ae 0x2ebc06d8df2808b) (w 0x5400c8415008a 0x11600889a2802b 0x5630680150c1d 0x6c24e8037108d))) (q (q (w 0x15fa00dc011002a 0xd4c1ae801b034a 0x641d680b30996 0x26f200ac01506f6) (w 0x4449b40198022 0xde0088d548037 0x1fd206bc0110539 0x2cc58640e99612)) (q (w 0x4437e40b3802a 0x3f600880fc81e3 0x1062080c0110201 0x4427c41078022) (w 0x3fe00880fe8307 0x2592081c0110205 0x4424341998022 0x80600884848397)))) (q (q (q (w 0x1072147c01109e5 0x4420f429d8022 0xabe008841a8547 0x25da191c0110915) (w 0x441ba43538022 0xdd6008837686bf 0xde21b9c01106e5 0x4448843778022)) (q (w 0xdee008899886f3 0x30721d6c0111761 0x4430543fd8022 0x10660088bde882b) (w 0x2fea20dc0111215 0x44616441d8022 0x10b60088c0c883f 0x243a223c0111809))) (q (q (w 0x442d844698022 0x121e0088c06890b 0x31a2245c0110e19 0x44049448d8022) (w 0xbae00882ea8127 0x2702254c0111241 0x4458744b38022 0xac600882b08973)) (q (w 0x18ca25ec01118c9 0x4449a44cf8022 0x1386008867289af 0x352a271c0111ad5) (w 0x4420244e58022 0x11ee008847a880b 0x1a42273c0110ad1 0x4432d44e98022)))))))) (q (q (q (q (q (q (q (w 0x1036008840c89d7 0x2a0a279c0111259 0x4468544f58022 0x13e60088c1a89ef) (w 0x2f3a27dc0111339 0x4434944fd8022 0x142e0088dca89ff 0x373a2a3c01117d5)) (q (w 0x446e345558022 0x160600889148ad3 0x297a2cac01117c1 0x445ec45b18022) (w 0x16fe0088ca08b6f 0x12222e4c0111295 0x445ed44898022 0x460088d908bd3))) (q (q (w 0x106a2fac0bf0645 0x189405946038c9a 0x182e0ee80928167 0x1f82319cc090539) (w 0x24a208cd7b0822 0xf2422d463783be 0x35da22dc86f10e2 0x402320c0fd0ed6)) (q (w 0xcb44dd46478076 0x195e4c183748ca7 0x1116222844b0d65 0x24a32dc2d906e9) (w 0x34740f186679b66 0x1341c446738572 0x1a1602183748d03 0x1a2e1c784a102e1)))) (q (q (q (w 0x97421582370bc5 0x178e51a8986846f 0x3fa2b0c9470ac1 0x21430e468d8182) (w 0x1a4e06f8d388d23 0x60a34bc17b13dd 0xe6c34fc6430df2 0x1c454a46a78022)) (q (w 0x28bc0b846a987d2 0x1abe0b7865c8d5b 0xa3a11bc2370bfd 0xa3e21d841b134a) (w 0x1062366c94f0829 0x23b420a46d993ee 0x1bf609a85628dc7 0xdd2380c6f30975))) (q (q (w 0x1c0e1cd8183145e 0x20a2386c1190fed 0xde43fb4717889e 0xc541878b848e3f) (w 0xc560f788da861f 0x3352395c4a30401 0x2a4409f472d8342 0x1522398c19f15f6)) (q (w 0x1841df454982b6 0x1cd64b781dc8e67 0xc8a3a1c3c901ad 0x2e4c191474d8792) (w 0x1b444a780fe8ea7 0x69c02c8cfe8eaf 0xa24143813e834f 0x352402c8030850f))))) (q (q (q (q (w 0x1382018c33b1662 0x28d43704289807a 0x1d5c1af44e186be 0x32c3a989688eaf) (w 0x1d6e1378c4a8eb3 0xa623afc3c90395 0xf241514761936e 0x1d96132875a8ec7)) (q (w 0x212a3bbc0390125 0x622aac5550c82 0x12740b846418e82 0x1ee6533841c8f13) (w 0x17ba3efcc090835 0x17be20e875b14ce 0x13aa3fdc11d0f91 0x65c5ce44eb8956))) (q (q (w 0x20763ef82a29033 0x3fa40fcc1f0829 0x10c410c41b0c4e 0x209e4ea8418904b) (w 0x20ae094812d0ae5 0xc8c081836f0545 0x20ce4d5841c8207 0x1072424c4a30761)) (q (w 0x161c1fe488995ea 0x22d60b081d8911b 0x14d4467c92f0839 0xe241968ce091a3) (w 0x5c2196c94d070e 0x48420848d98752 0x8f60fc823c91b7 0x234246ec26d0811)))) (q (q (q (w 0x128c18f48ef8a0e 0xf24192832291e3 0x23de41a8831107e 0x2a5a47dc6d90c11) (w 0x3fc14c80050312 0x26d420d862708d2 0x10e4359490b8832 0xec270490f886a)) (q (w 0xe5c1c886b289c3 0x244e01988209223 0x13e248ac4b5063d 0x7e41b8491d818a) (w 0x18ce319841a923f 0x142425e492185c6 0x2a4c01282a6924b 0x12ac3eb492d833e))) (q (q (w 0x222644485729263 0x265a499c26d10b1 0x113c04949358282 0x111e1098446926f) (w 0xb04162856d10d1 0x18141f985da927f 0x176e137875d11f6 0x25a24a0c9491869)) (q (w 0x3e414b49458d9a 0x2bb439c8afc928f 0x18a403c894708d2 0x68c2c14947882a) (w 0xce440d4949867a 0x196e32d842e9037 0x34724a5c0890bd1 0x5cc4a849419282)))))) (q (q (q (q (q (w 0xdda4aac1a103ba 0xe41bd495f8086 0x974103840492cb 0x25ae1c08b7892cf) (w 0xe6c4d4497584ae 0x260e52b88a292ef 0x13c615c890909e1 0x24263fa8c7b0fcd)) (q (w 0x27845808ccf055d 0x7b459449878032 0x264e56b85a4931b 0x29a4cac2e30ec5) (w 0x1e4a4ccc46108e2 0x2d444c499d89f6 0x71658581c4816b 0xf822c4c58917cd))) (q (q (w 0x2db43f649a387f6 0x4451a895e934f 0x21c40f684f0935b 0x25d449b49af90e6) (w 0x1c963928d0892eb 0x29aa4dbc9a7063d 0x145a4dcc0e701b6 0x26ee5da8b2f067a)) (q (w 0x1fcc52a8d410831 0x78c3ad49bd8fee 0x274e0d0857c9383 0xb5a4b3c08312cd) (w 0xee61dc83b510ee 0x10324eac1ed0b51 0x7b433649d98946 0x5d4547813e93bb)))) (q (q (q (w 0x17fc38c825e93cb 0x2e9a12fc5bb0b82 0x56c4f54719863a 0xbfc18185a293cf) (w 0x37840d18a4293f7 0x3832509c05b0146 0x2cc250cc02b1486 0x2de2512cd0100c2)) (q (w 0xe22517c13f02aa 0x1fb21a8c38b06a2 0x2c721bdc8c906f6 0x259c2344a3594d6) (w 0x14f629e8b3292cf 0x17e24bac97504c1 0x21e443f854d11de 0x9fc550813e91df))) (q (q (w 0x21dc1108b4d11de 0x24a477c1750282 0x8844f88a37808a 0x23be132825511de) (w 0x347415c8e0b0125 0x1f9c07e86430d36 0x88415380bf01c2 0x27740494a3b8106)) (q (w 0x50451d8185033e 0x23be11088ef04ba 0x3f46ae8cb710e1 0x200442d87e7014e) (w 0x110414e49dd8106 0x197c4ee80a310de 0x190c4f1815305b2 0x245c003852b12e2))))) (q (q (q (q (w 0x7b433685130d36 0x69404985f91a3a 0xa0c3d4887f125a 0x6d46b281650502) (w 0x285c11c8a3b030a 0x23bc5af8c5d0106 0x10220a9c2210482 0x21be62e828184ca)) (q (w 0x78c68081ed0125 0x245e34d88ef8572 0x1fac47784eb0d39 0x245c32180fd1bfe) (w 0x39c07080bf0442 0x109c5c749178106 0x24b61c586130a26 0x171461e8529027d))) (q (q (w 0xe2c49681590a7e 0x2f540da8027005e 0x884437891716c6 0x3494507486f8906) (w 0x8845b181b513ca 0x2d320dac23902ea 0x17e429f8d251542 0x6d401680250716)) (q (w 0x98c12e81750472 0x54c110848310de 0x98c0da8c7882a7 0xec20dac22104ba) (w 0x25d412d42398876 0x6de29381b68907 0xee22fcc3db014d 0xd7433f43b7876e)))) (q (q (q (w 0x19fe0948c628773 0x1aa2437c0251431 0x38439846a98586 0xf3616183cc8e63) (w 0x37ea244c5210911 0x39c49c49178bce 0x1cc602a8730925b 0x24a49cc1150f05)) (q (w 0x25d60f189719402 0x2d2a4acc2bb12b2 0x178c08049dd81ce 0x278e13687e08bc7) (w 0x276a4f2c0c50f9d 0x14f2507cdb70076 0x26a43fa43118622 0x1e34464898a8a7b))) (q (q (w 0x285e2c3848a9317 0x228c453898311a1 0x940148a0c91a3 0x1afe35f85c6941b) (w 0x5c421e84a30f59 0xf5c2154a198306 0x9ac2044a3b8146 0x72e1e081ca947b)) (q (w 0x5c218cc3190ee1 0x9e442c47718df2 0x64c0494a3f8f4a 0x29264d087ea8327) (w 0x1f9c43880cb108d 0x1ebc4a5884c949b 0x252e3f68891106e 0x3fa527c1971169))))))) (q (q (q (q (q (q (w 0x862128c4e304a2 0x138e127824d0452 0x1fe22f7c1f90bdd 0x24cc4164a5593c6) (w 0x1fcc69787f89267 0x1e3468484e094af 0x229419287ed10e6 0x321a270c89110e6)) (q (w 0x9b415b4a5b84ce 0x37b252fc89d14bb 0x7e43be4a6183f6 0x3fa524ca4914eb) (w 0x36343f6469f8d3e 0x1c4e019871294f3 0x41a53fc4a310e1 0x2cac29c4a8185c6))) (q (q (w 0x6dc2c14a838032 0xcec6fc41b78af6 0x1dc64d887709513 0x250a545c33f187d) (w 0xb042464a8d867e 0x1b721a2c373068a 0xdc24c4c3bd1312 0xe546d548cb9196)) (q (w 0x1862547c3b10306 0x5ac3048bd30362 0x19fa549c2b9056e 0x2a5e14a8a958356) (w 0x2a863ce82790ff1 0x99412e8d1b0146 0x2ad60518d3e9563 0x276a057c305015d)))) (q (q (q (w 0x248255bc1fb03fa 0x1e743f484110882 0x2b1653a83709573 0xd7a563c6030f55) (w 0x142436e4ad5864a 0x941524ad985c6 0x30c6b987c495b7 0x1e02571cd691096)) (q (w 0x26431388310dc2 0xdc2578c4690836 0x1dac3d64b0983d6 0x2c3e13587ac961b) (w 0x20d2589c11f0f05 0x2c643b14b159a76 0x169a3b1c7eb0fee 0x7b42d34ae195c2))) (q (q (w 0x220456c8896963f 0x1e72440c89d1132 0x11a2591c7f90882 0x10e42574b2595c6) (w 0x52257c1711206 0x59c29a4903964e 0x1164215416f82de 0x2ab415b445987ae)) (q (w 0x215428488528a6b 0x2af655e883e966b 0x335259dc43b0951 0xc3c16b4b4580b6) (w 0x2cc45fa430f9806 0x2d2e3678376968f 0x160e2bd8b490b05 0xb5a5a4c33d19a1))))) (q (q (q (q (w 0xa3a1ffc3ff16de 0x32c191428f8946 0x16e25a8c3c9169b 0x2d6e1038b598c82) (w 0x2d764528983174d 0x22122fdc5fb0905 0x146c44988b31a3e 0x10ec08348858a42)) (q (w 0x1ed408e87d496bf 0x2d9654d8a5696c3 0x22f44628dcd1181 0x106c2548d1496cf) (w 0xadc470876a96d3 0x2dbe19e8cbc96d7 0x1f5a03ac05900e9 0x167c47d4b738972))) (q (q (w 0x24a5bac371063e 0x1540494b7d9a02 0x2e46284847a9703 0x1f5a5c9c38103b9) (w 0x29ac11d4b959352 0x1f5c1c3833b173b 0xe346e98c95009a 0x1f5a5cfc60d0f9e)) (q (w 0x183419e833b173a 0x34045108a34973b 0x1d74049877b0096 0x9bc0f181ed03f2) (w 0x2e7c30687d31352 0x125c5594a35973a 0x182a5d6c31f093a 0x8c42c288d7163e)))) (q (q (q (w 0x2eb401580250afe 0x28d43eb826f0e5e 0x2e7c30687cf173a 0x28d40a387c8946b) (w 0x182a58fc60d0f9e 0x26a45cec1e303da 0x2c7c559833f0fae 0x1f241cd802f0052)) (q (w 0x2c7e30687cf146a 0x127455988ef092d 0x1054476860d0f9e 0x1f241cd831f163e) (w 0x23be30687cf146a 0x102251ac1f90eb5 0x2c7e4778ab393ea 0x161c2d183650ae1))) (q (q (w 0x1f5c2a68a4b030a 0x12c6f687d5173a 0x2de43bd814102b6 0x23bc3ed81e303f2) (w 0x1064391826f0e5e 0x2c7c1b8841d125e 0x2d021b2c44f0126 0x2e743a445a3826a)) (q (w 0xe1c0158b1f871a 0xd943e487d31442 0x61c18a4b418b0e 0xe8c2ec85d703d2) (w 0x151c39789c3074e 0x7bc137841d1352 0x24c3bd87bd093a 0x1640268057092e)))))) (q (q (q (q (q (w 0x1f442c38b41004a 0x23bc3ed87c70f7e 0x1dea0c3c3650f92 0x16402680931612) (w 0x2c7a0f4c3650f92 0xe1c015857f0b0a 0x1f243e981e91442 0x61e0c387d706ca)) (q (w 0x14fc28389890fa9 0x2cb44a48b9d0b0a 0x23bc3ed81a316de 0xe8e16c83650f92) (w 0x23bc3ed81ed0b91 0x360413982b48bb3 0x1cbc4e881ed07ca 0xa3c13787cf0d36))) (q (q (w 0x17643ea8b2f0f96 0x1f6c3e387bf0fa6 0x17661c3838d11de 0x1dec1d181f91729) (w 0x1f2c14787cf076a 0xe1c1c688ef0fb6 0x7a41c585d90f82 0xd943e481870f9a)) (q (w 0x6ec2a68b72851f 0x1f0414782f50faa 0xe1c1c5838d0bb2 0x1f6c0c387cd03d2) (w 0x61e1b287c911de 0xa40f4cb9d06e1 0x340a0c3c187005e 0x142a0bfc54302fe)))) (q (q (q (w 0x1674302428f8866 0x20e4417890a86cb 0x8a4094806b048a 0x13e4202846903ea) (w 0xa920fac3710812 0x125452c8d310d32 0x4643cc43a387b6 0x1a660fc87948bb3)) (q (w 0x2f2a1a8c35105ad 0x1f06166845707ae 0x1f2e37c8a2d06e5 0xd4617a8a1506a1) (w 0x17fa3e6c68907ae 0x36f445146bf8d7e 0x4b468c880c91df 0x2b1c43949898252))) (q (q (w 0x1d1c2ed4b1f914a 0x12cc64385af0bb7 0x2bd42c380510ade 0x223420a8629083a) (w 0x176e64385da8e8f 0x23b4596c267056d 0x32c25d4b41882a 0x84c55d83a51a46)) (q (w 0x321c2ed86f30d66 0x23ec1a484150c52 0x18d42d24b419682 0x15bc25987470b5e) (w 0x107457a8a6700a2 0x22341f984150c52 0x1462c388fb0692 0xd2402883071545))))) (q (q (q (q (w 0xad44d485a504d2 0x1054476841d14ce 0x161c47d888d07e6 0x21fc2c9800a80a3) (w 0x15ac2d68373020e 0xad62d58c090d9e 0x186c1ba80050539 0x11fc0388327079e)) (q (w 0x22fc15a85b9174e 0x1acc18183090a9e 0x1b3c45b886d1022 0x107457a841b1812) (w 0x22341f98419153a 0x1b6c362858711f6 0x30ec284865c856b 0x2bd42d082b5058e))) (q (q (w 0x176c64388fb083a 0x20440f981310b0e 0x21fa15ac8b703ee 0x2d0448887f91402) (w 0x2aec28b82b50972 0x24c0c285ab0426 0x7b43a38c870bb6 0x21b4408805103c6)) (q (w 0xfcc20a8629116e 0x230c2c388fb111a 0x10544768b2d10b2 0x3f401a8738856b) (w 0xbec26740358202 0x2102163c59d0b3e 0x3434414899b11ba 0x26a425c81ed0a96)))) (q (q (q (w 0xbee46285650a2e 0x8242eb891110f9 0x321c414879707fa 0x203c0f181ed03f2) (w 0xe342c388b310d6 0xc1e16c8a988413 0x79e0f382750eb5 0xc8a13ac60d1189)) (q (w 0x1934064846900da 0x1ab41af406d8836 0x126c24a831d093a 0x1be43c48490864f) (w 0x3fc3ab8643063a 0x2ba193c327017e 0x165448a84090c7e 0x1fda057c4b50836))) (q (q (w 0x32ec3cb887d0c8e 0x1c5c0cf810b05d2 0x20c20d86270702 0xda41bc870c88ff) (w 0x12c5c981850ae2 0x1c5c1cd8d29114e 0x161c20e8af50106 0x9b4126449190fa)) (q (w 0x2de44cd81411082 0x2e5c0f1854b1a1a 0x299c46287171652 0x133e4608517083a) (w 0x105460f80830922 0x156455244919182 0x7740f185a5077a 0x15c45d381850312))))))))) (q (q (q (q (q (q (q (q (w 0x22cc4078387063a 0x261420e8af514ce 0x1c5c137875d0b0e 0xcc02d871e83bb) (w 0xe3426745598e2e 0x2304248855903ba 0x105460f88c50106 0xd9a0eec47f10ae)) (q (w 0x1c5c1b8836783c6 0xde402a87f688ff 0x1c5c0ee847f0066 0x36cc42041dd8106) (w 0xdc420481e304da 0xe6c48a447f8e2e 0xf2c04881028923 0xe6c20983748207))) (q (q (w 0x8cc4f843cb8b6e 0x133e04e8af28467 0x11122acc02f0715 0x8bc204456b8d22) (w 0x36ac2d6cc87111a 0xc7c25485af8612 0x1cbc59484b910d6 0x203c45988c104de)) (q (w 0x245461487d88c6b 0x226c31a831f093a 0x341c3cb463591e2 0x1c5c1cd83a910fa) (w 0x11fc2ed463f871a 0x56c15b884104ce 0x77c0a08537117a 0x21f43cb82d900a6)))) (q (q (q (w 0xea42cf85a10c7e 0x203c1b881e30736 0x6459587171166 0x168631a826f0d36) (w 0x18d615c86e90edd 0x229c306847f1189 0x6e450f447f8b42 0x229c30682fa8c7f)) (q (w 0x237413a42fb8b42 0xbea13ac5a1114e 0x81c6c482098412 0x99430c825d0cca) (w 0xdc415b8c5103e6 0x1c5c0e188b3101e 0x107457a84150c52 0x18344628a0b03ba))) (q (q (w 0x9bc34d85a1114e 0x2d9a0eec2751082 0x215c4e788c10412 0x18344628a0b03ba) (w 0x14542d088a70e2e 0x2bd4137872f0d36 0x10220eec47f083a 0x18fc15042098bd6)) (q (w 0x9d60ad81d91a8e 0xbee5d3831d0801 0x2aaa200c5d11119 0x247c3bc447f9066) (w 0x263a2f5c1190b43 0x113c1b8809303c6 0x1d7430285850f6e 0x1eec20085d104de))))) (q (q (q (q (w 0x1de231fc1dd0c1a 0x2e94204465d83f2 0x161c28887b68d23 0x78c0be85a51bba) (w 0x56c3508b7914ce 0x5f62a586910ce6 0x1eb2356c60d0c7e 0x2e9c0de831d1286)) (q (w 0x141c53987b70f52 0x266c34d8a1b11be 0x1ab4348867302b6 0x52356c60d0c7e) (w 0x290446f82f30c4a 0x1ecc0be869102b6 0x5f6356860d0c7e 0x443d6808316fd))) (q (q (w 0x17e4586401193be 0x1ea464286890106 0xae434d86430022 0x1e740be87a103da) (w 0x140c31f87a50bd6 0xed40298dea8023 0xdc448f81e30ef2 0x378a0bec44f0126)) (q (w 0x282c1cb888d190e 0x15341b88b9714d2 0x1e9c3cf860d0f76 0x1a6c00887b50f62) (w 0x9bc0be87a90e5e 0x7cc33f82988bf3 0xdc45058c51136a 0x1ec43dd844f0832)))) (q (q (q (w 0x1eb4065826f0d36 0x18fc2fc87b7151a 0x18343d285eb0f3a 0x31641fa893c8bf3) (w 0xadc30380c101d6 0xbf4260879b0572 0x17e424e80b3002a 0x1a6c31e875d02fa)) (q (w 0x18fc2d5801104de 0x1ec43d3879f0f4a 0x17ac3ce85030f66 0x2ce28481bc8023) (w 0x7b4075cded0125 0x16920bec37103c6 0x1a843028a670412 0x24a0dec2b90db2))) (q (q (w 0x78c0f682098216 0x5f43db8587037a 0x168430687bb0022 0xec32b86468023) (w 0x6f64f681dc82fb 0x28121fac06f0b71 0x2f02250c49f0942 0x140e4a682d705de)) (q (w 0x7722f5c76d03b9 0xec43f42cf859e 0x35b414445f98f32 0x22943c688731192) (w 0x42144c0930e4a 0x17340ee463d8112 0x1e603c82948b9b 0x376a31ec63d1ae1)))))) (q (q (q (q (q (w 0x30ac0ee463f8076 0x17162e281dc8d23 0x1ab617a802d19a1 0x223c42188e70d61) (w 0x38435687f910de 0x1ab64e481e3017e 0x14541588ad11185 0x54c0a082d903ba)) (q (w 0xb403a81e119a2 0x1ab445f836300b2 0x34440dc82e88d5b 0x1ab45438cc9054a) (w 0x1b661c081d88d5b 0xdc420481f115f9 0x204445b886d011e 0x1a1c323416582ca))) (q (q (w 0xa9c103887f02ca 0x22e466487310ff2 0x42c3cc81411086 0x1b645b1816102e6) (w 0x1d3c44e410b8d5a 0x47c3ed41619186 0x107457a80b282cb 0x2cc4e788c28167)) (q (w 0x145444e86ad10fe 0x2ce08588bf03ba 0xf0458e8da7174d 0x1d043ae8af50b72) (w 0x142400c826f083a 0x81c0598c171186 0x42c28a81dd117e 0x1bdc30084bc8167)))) (q (q (q (w 0xc9420e8af50ada 0x2ce05982a68217 0x7c6059838119b9 0x33244aa8a911a21) (w 0xa453646018342 0x68466482a51a22 0x7c60d081f10c02 0x244a300c0bf1041)) (q (w 0x7c407087f9017e 0x1a1e192837683e3 0x1b661ed80290535 0x2fc28b8d3d15bd) (w 0x1b6420d86270dc2 0x1543fc887f03e2 0x2a4a36cc04b0f32 0x67c05946e9893a))) (q (q (w 0x189c37080bf0db2 0x1e6443f87f90836 0x24b436cc0550096 0x2640da88428e1b) (w 0x1c3430084fd0106 0x12c3cc86d9111e 0x21fc02a87f90066 0x1b6608e863c8c03)) (q (w 0x1bdc45f83f31249 0x77428b83c70a92 0x281436c8843036a 0x343ed80bf0c22) (w 0xddc66f86e105b2 0x26ac31380831152 0x1b41cc839d0726 0x58420e841b09fa))))) (q (q (q (q (w 0xc9440888b710da 0x1fe401988c3113a 0x18040f8887f00aa 0x584025879882c3) (w 0x87455b416180b2 0x12f20f8cd471b66 0xe661e483938ba2 0x40a2a4c0cb052d)) (q (w 0x1b7442941038192 0x84c1338a968c03 0x31846e446d982d6 0x28a40ee46e18676) (w 0xf6e1ed81dc8e1b 0x772113c5ab044d 0x87c0ee421d843a 0x177e2ef81dc843f))) (q (q (w 0x7722e1c5c303b9 0x172c0ee45c78b8e 0x144628881dc8b97 0x77228bc5ab0a2d) (w 0x17040ee45bd8b7a 0x16ee2dd81dc8b83 0x7721f0c5ab07c1 0xf640ee43d787ae)) (q (w 0xf7e2d583de87b3 0x7721f1c5ab07c5 0x17740ee42218442 0x1c5e59381dc8bbb) (w 0x77228ac5ab0a29 0x2e0c0ee471f971e 0x1d1e5f481dc8e63 0x7723a7c77503b9)))) (q (q (q (w 0x16ac5f2475797e2 0x1dbe47f81dc8edb 0x77236bc6d703b9 0x2ff40ee46eb8dd6) (w 0x1e2646381dc8eeb 0x772205c40b03b9 0x2dc40ee47979966 0x1e7652881dc8f37)) (q (w 0x31ca3d0c97303b9 0x271c0ee47bb8b56 0x1fde66d81dc8fb3 0x772407c5ab15bd) (w 0x34c40ee482199de 0x21062d58d209053 0x77242bcbc303b9 0x31f40ee486b92ae))) (q (q (w 0x223e52c81dc90fb 0x77244dcd5d03b9 0x2cdc0ee48a796fe 0x22f659081dc9167) (w 0x772328c65103b9 0x17840ee48c1998a 0x23166dc81dc8bc3 0x27ba2c9c5ab0b25)) (q (w 0x16ac1dc48c78b56 0x115622a81dc8773 0x772464c5ab1c05 0x16ac10d48df9582) (w 0x8b62d5822c8437 0x77200ac01503b9 0x4c0ee48e79286 0x23fe5b181dc8027))))))) (q (q (q (q (q (q (w 0x8da34bc5ab0d2d 0x286c0ee42378b56 0x244e2d58c0a9223 0x7720a9c15303b9) (w 0x13ac0ee425f84be 0x6d60da81dc89d7 0x1dfa492c5ab1891 0x16ac468477f8b56)) (q (w 0x24b651d81dc91a3 0x26ea4a1c5ab1379 0x28440ee49578b56 0x26162d589a292e7) (w 0x7724d1cc9703b9 0x240c0ee49bb951a 0x26f654581dc9207 0x7723b1c5ab0ec5))) (q (q (w 0x30cc0ee43198632 0xffe1ff81dc938f 0x772442c5ab1109 0x1f340ee46bf8d7e) (w 0x277e64881dc8f9b 0x77222cc45903b9 0x16ac5b447c18f82 0xe8e1d181dc8b57)) (q (w 0x772401c80303b9 0x62c67441dd83e2 0x166a0f8c84b1132 0x2c2c57049ed91c6) (w 0x28466b68b5c93df 0x17ca50dc4ab158d 0x10cc2ff4a1f8ba2 0x32ec57d82049453)))) (q (q (q (w 0x38415282ab0222 0x15439a819f00aa 0x3840cf82a5054e 0x12ac27382988e6b) (w 0x7ec09f44e7818a 0x68c66a41fd83fa 0x3545114a3b80aa 0x29063148acc81ab)) (q (w 0x16c597802f1401 0x288c0418aa894a3 0x5043ad81e31a02 0x29644e08b7894b3) (w 0x29661c08d009383 0x207c127814112d5 0x20c13587a50426 0x25ae4e08735013e))) (q (q (w 0x5b24e0c02b157d 0x21ec0b6c41d0a12 0x24a42d34a6d90f2 0x15346794a738fda) (w 0x56c0f880929517 0xe941a641f18282 0x21342db8846869b 0x2a4e2db8830951b)) (q (w 0x20dc21985950f85 0x2e9422f88369533 0x1f0c2198ca90b2a 0x165441b4aa39086) (w 0x1f0c219845d0b2b 0x1e0417a8680954b 0xe342db83a91062 0x2a8e5528aa29553))))) (q (q (q (q (w 0x1acc1b88cb9190d 0x20e4489883105b6 0x9bc34d882f0ffa 0xd0415783c50c66) (w 0x119c25f846f0f46 0x30244ae88351076 0x2a8c00584330836 0xb6e3e184330b2a)) (q (w 0x10421a0c91f0f01 0xb6c54c846f0162 0xd941b840b19546 0x210c5d28ca885b7) (w 0x34ac16d85f086cb 0x1d2c3ae80b11086 0x474058c43304de 0x10cc2f38ca9174a))) (q (q (w 0x2fc249883085b7 0x47c3c08b8d0c8e 0x257415788350782 0x1e8c20d86271812) (w 0x11bc0058d7b0992 0xb6c421845d08ce 0x1f8405884331076 0x10463ef895c85b7)) (q (w 0xb6e058811305b5 0xab21b2c43306c9 0xf042e142ad8372 0x1e040fc82b888bb) (w 0x119e137869b023e 0x5f63218a2d02f9 0x13e4237c1851739 0x273c638449386e2)))) (q (q (q (w 0x132628889ce897f 0xba22cac03909e5 0x27944484647832a 0x244e64786a48f47) (w 0x7b43508a670b49 0x2e94078495d9a3a 0x11845a18843106e 0x20a42e7843308c6)) (q (w 0x127459f85131076 0x5c2078c3db092a 0x1d1a3e5c39b0f96 0x20c43e588370c1a) (w 0x3c43c4879b05b2 0x2cfc16b849d063a 0xf6c39884950e2e 0x1252078c83b0a26))) (q (q (w 0x1f2e1ed879d01ce 0x11840098d3701e1 0x20ec3ce83db167e 0x2796073879c81e3) (w 0x1b5c078889b0745 0x20da078c7cb13ca 0x20c40b483a38b6e 0x1f2e41d89c70866)) (q (w 0x1f2a4f2c0670fc1 0x2cc438b4a998676 0x271c41d88d51532 0x13743f047cb8f96) (w 0x2fc59880e3071a 0x189428988371636 0xf6c41d879b0d12 0x20c4e3849d01e2)))))) (q (q (q (q (q (w 0x191246ac7cb114e 0x15fc1d6858509a6 0x226c41687e10f86 0x123c69b80e3137a) (w 0x229c04189c7093a 0x1c5a247c3db0f96 0x1d9a247c48f067e 0x20c424e8607037e)) (q (w 0xbcc312883711aa 0x1f2c3c480f10a26 0x2c020dfc9c71076 0x81c03287e10cb2) (w 0x6fc2e785c70d7e 0x20bc3fe8839105a 0x14ec453849d07b6 0x189441b8c610f86))) (q (q (w 0x1e24078851305e6 0x123c4e3883b0f96 0x26b40f0881280cb 0xa6c44d831d0052) (w 0x14fc03280670fc2 0x3c41ed848f0a26 0x229c041878905b2 0x19646a88310f96)) (q (w 0x2c4165883b1511 0xb5c1fb86e081e3 0x2ba20dfc0b11076 0x1af42c3883f157a) (w 0x20e417e8c77140a 0x145c41f8831105e 0xd24418830f037e 0x20ec20c87230952)))) (q (q (q (w 0x2f8c41a8b01095a 0xe6c21982db106e 0xb6c41b84330952 0xf141f984bc837f) (w 0x8a456e87068537 0x34ac65485b50be2 0x1ff441e8abd0536 0x12a45808349105e)) (q (w 0x23cc16d88370866 0x10644fb80190e82 0xbaa1e2c83f1086 0x46c23942eb8792) (w 0x2c425483a90f02 0x2aa421982db106e 0x20dc21984a9037e 0x2f8c41a43f785b6))) (q (q (w 0x123e16d88370866 0x6fc41d846306c9 0xfdc18783c486cb 0x46c3c0839d1062) (w 0x20ec1b2800b08e6 0x10cc254848f0162 0x2c60df82db106e 0x20d405880f11525)) (q (w 0xb6c41b843317c6 0x3c6652813e8163 0x9320dfc3a31061 0x1f4a16dc835161e) (w 0x1e421b2cbb9023a 0xe621cec119123e 0xe8e45883998a12 0x14a442b852713a6))))) (q (q (q (q (w 0x14b42fb43c58a46 0x81c13085b904ca 0x20c26f8b4f02be 0x215c1e488b90822) (w 0x23cc50185230a52 0x35fc00c874113c2 0x57e09e81370276 0xeaa0c8c1ad0321)) (q (w 0x64418a81cd0086 0x1acc355866b0da6 0x14641de85c90696 0xe6414884ed10ca) (w 0x7b40af8437087e 0x299c4e183c50126 0x14a42918857083a 0x22e41ce89db112a))) (q (q (w 0x4ec5018d7f0c1a 0xe8a0afc137027a 0x6143a6831d0afe 0x149c20c84f91462) (w 0x280c42880cb1afe 0x64609b813d0276 0x172c3d983c106c9 0x28c43138207171a)) (q (w 0x106420d84050322 0x280c0af88510196 0x276c44a85290a46 0x4ec30688b9073a) (w 0x17120afc13d026e 0x14a42918405040e 0x100445841918196 0x13e40c2857d039b)))) (q (q (q (w 0x148c42880cb0322 0xe744ed88950a4e 0x4dc09d860d1172 0x274c49b4191827a) (w 0xc5629181910a4e 0x117c2fb82790f65 0x1b7416c876d0866 0x153418a88b10a12)) (q (w 0x57c30688b905aa 0x215c00c8b2b11e6 0x35fc29185290322 0x57e09e81370276) (w 0x1a1218acb090f21 0xedc02181cf060e 0x7b416a838d062a 0x148c292899b0126))) (q (q (w 0x10c5df81ce860f 0x2ea218ac5250a46 0x4dc0ff80630242 0xe1c6db80230276) (w 0x5040e780330072 0xc5443b85430a82 0x10744e189ab060e 0x57c4cd809303da)) (q (w 0x1494291839d13b6 0x57e09d813d026e 0x361413285ff1995 0x6435a86230866) (w 0x4f409b85250a52 0x2d5c501883b0276 0x57c09d813d026e 0x148c29285430282)))))))) (q (q (q (q (q (q (q (w 0x9340908138839f 0x4ec50780190c46 0x20ec09b80f7027a 0x73c43b860d1996) (w 0x50409d813d026e 0x148c292815f0a86 0x73e2928523181e 0x93404183f10271)) (q (w 0x4f409b860d1996 0x332a09cc83b0276 0x4ec09b813d0c1a 0x73c343887683ff) (w 0x73e44a88ad142a 0x292c0e78cf91161 0x6420e8b2b1356 0x3614443813905b2))) (q (q (w 0x183445c81ff103e 0x17ca09cc15f1076 0x15146bf85311082 0x4f41e482a305b2) (w 0x149409d81370a46 0x278447981411172 0xb5429485230816 0x4ec5018099112a)) (q (w 0x7fc00c8137027a 0x4e40af883b0c1a 0xc143728450839f 0x2244588b97011e) (w 0x81c1118aed13a6 0x24c42083ef12e6 0x142c0a4854d1a5e 0x148c09e85431afe)))) (q (q (q (w 0x149c292813b026e 0x50427688651012 0x299c00c88f3080e 0x73c41d88b9083a) (w 0x57c0ff860d0272 0x1cd401b80928273 0x183445c883b0322 0x4e609c87f102be)) (q (w 0x57e30688dd1171 0x9e43d982271a35 0x183445c840904ca 0x4e429185291052) (w 0x9944b34191827a 0x24c4e981cc839f 0x22e4293837103da 0x14a441481910c1a))) (q (q (w 0x10220c8c5230272 0xf7a0c8c19103fe 0x14a442b8ba305aa 0x8ec45841cd8a46) (w 0x1274227809313a6 0x4e42938523039a 0x7360af883b0322 0x21da0ffc60d1171)) (q (w 0x292c45882e3194e 0x7e46db81ff1516 0x99459588f50282 0x35fc204801906e2) (w 0x4e429285231336 0x644501815f1076 0x73409b813d0276 0x175c25d4191926e))))) (q (q (q (q (w 0x8ec44686f30692 0x22c46918c87172e 0x15f44ed82730a9a 0x299c0c2811903fe) (w 0x106420e84b3136a 0x7e46bf8db70812 0xdc40f680931336 0x21440c88973040e)) (q (w 0x148c0af883b039a 0x202429385250a32 0x13b409d813d026e 0x25ca09cc13908f2) (w 0x22820afc13d0446 0x20ea0c8c139084a 0x89c12e87b304d6 0x12542ff842308ca))) (q (q (w 0x2dd415b849d04ca 0x4f445085250a52 0x4e4307826f0d36 0x2fc0128492839b) (w 0x64444a8851039a 0x16b45e48daa8323 0x219440485190b0e 0x21da0e6c1391142)) (q (w 0x22c458181b70cc2 0xae42518895039a 0x2284169852316ea 0x4dc20d86cf0272) (w 0x64450181ff827a 0x35fc137869b0e5e 0x64609e813b026e 0x2144113c5670965)))) (q (q (q (w 0x20ec10985230276 0x149429189371336 0x60a169c19110a2 0x9241a682651452) (w 0x20ec0a0821300a2 0x14a4291899b0a86 0x219440485250a32 0x22e420d89a50322)) (q (w 0x22342ea84ad0802 0x22c411d8415183e 0x4e4450885105a6 0x7fc6bf4191926e) (w 0x81c27480931336 0x20a40af89731406 0x128c34d872f112a 0x14a4291823b04de))) (q (q (w 0x4dc09c88a10a4a 0x644428813b027a 0x25cc103822682bf 0x148c0c8815f1162) (w 0x31ea0afc8510276 0x25dc2db8b530b5e 0x228443288090a32 0x646137872f0272)) (q (w 0x9bc39781cd06e1 0x64443b8a150476 0x1cd44ed8c75134a 0x228409d813d026e) (w 0x148c4e988b10272 0x64649b815f0a4e 0xd34643890f0951 0x14642048371045e)))))) (q (q (q (q (q (w 0x64450188651012 0x4ec09b84b1095a 0x223409c88a1027a 0x149c29189d31162) (w 0x1d920afc93702be 0x10d45e985ff069a 0x1a6c3ae84331bd2 0x14a41378b01063e)) (q (w 0x219440485250a32 0x64450181391142 0x57c09b813d0276 0x4e60f78594826f) (w 0x1df402c8b090125 0x4f608e87bc8277 0x26a20afc04d0275 0x1fd41c4838d14ea))) (q (q (w 0x54c11683e28323 0xb640c841cd86c6 0x344c00c89e10546 0x20c1e087e90323) (w 0x152c25c41ef8242 0xe344a683fb0bfe 0xa8c21982d90d02 0x1fd400c89e1055e)) (q (w 0x4dc3f483c106d6 0x7fc09d819083ff 0x1fb448b87f9050a 0x6463f483c10106) (w 0x6460c8815f03dd 0x29a0f7c7df055d 0x10ec0f741918322 0x29c20f7c7e90ff2)))) (q (q (q (w 0x23a20ffc28503ba 0xb640ff87f90876 0x291c521838d0ab2 0xb343f687e90106) (w 0x7fe0c883e307ba 0x7b42d281430e75 0xa142ff854b0b0e 0x3544049818b03de)) (q (w 0x50c02c81fe8287 0x334c1ee83e307f6 0x1f8c0c883c10106 0x1fe20a1c7ed039a) (w 0xed4306877d0bde 0xa8c16c8a39071a 0x1fa400c89e1055e 0xe2a0c8c0830782))) (q (q (w 0x278415182d902be 0x6440a1833b0032 0x29c3f483c10106 0x1d6c3068aa08287) (w 0x109c51c83b514ea 0x14f20afc1430142 0x1a020c8c38b067a 0x7be0268191071a)) (q (w 0x7bc09d89290321 0x50c0af87ed084e 0x24c6e28cd08277 0x78c53a81ed009a) (w 0x4ee0a184270276 0xe120a1c94d0d01 0xde20afc04d129a 0xe2c019813b0106))))) (q (q (q (q (w 0x7be06587528323 0x7fe3c587830ad2 0x23940e382710575 0x1b4444803f0d36) (w 0x14241bc826f03ce 0x1e2c0ff879502a6 0x1de43c9833b067a 0xc741b1878f0f0a)) (q (w 0x1f320f3c3c109f6 0x89e29589571742 0x10220f5c1eb12c9 0xa9c0ff422d84f2) (w 0x89c0a0825703d6 0x79c19d802f005a 0x6441c4831d0782 0x20c09d84230142))) (q (q (w 0x7ae0f7876a83cf 0x79c049802f1725 0x79e0c880290322 0x95413281e1146d) (w 0x64401781e7009a 0x17fc2a589d483df 0x1d042dc89831bf6 0x81c13780190e5e)) (q (w 0x784113825b0126 0xf5c1c684230782 0x1534468422f87f6 0x17fc6fd88a91146) (w 0x2132124c1411666 0x7c40f582010946 0x1cec39786751362 0x24c2a582a713aa)))) (q (q (q (w 0x95c1248a4316ae 0x108c1e08083045e 0xf5c28b83fb071a 0xe241da894d0766) (w 0x1340f7831d0276 0xbc19e833b03ce 0x79e09b8191005a 0x19420f7c2c906f1)) (q (w 0x7ac42641f184ae 0x474592422f9122 0x9542ff8dfb045e 0x290c0f08a8713ae) (w 0x29c1e08083148e 0xfec1668cd30276 0xc740f381cd07ba 0x212a124c029005e))) (q (q (w 0x28c4191889914ee 0x15545718645136a 0x46c27d81fe84ab 0xcf4124809304aa) (w 0x29c1e08083063a 0x7fe0f381cd0276 0x92604986cd0ad1 0x7fc592811b19a2)) (q (w 0x79c0538083039a 0x4dc0af413b8276 0x4ec19d819082bf 0xb641e0881c8277) (w 0x64621380830016 0xe342e4413b8276 0x1e4c6d6879483cf 0x33ac0b841ff8f02))))))) (q (q (q (w 0x4ec05542558f1a 0xf5c21381428157 0x351215dc1370156 0x9bc39785a706f2) (w 0x24c1c6857f0b0a 0xcf402c80270706 0x32d42e242c98066 0xaec04182c885a7)) (q (w 0xe2a15dc0ab084e 0x2ac21382bb067a 0x212c01a8a048577 0x12c442f88051126) (w 0xfb467586270946 0xd618f841b0952 0x1db4164ca711471 0x2ac21184270576))) (q (q (w 0xaee05584271822 0x299c0808d4514e5 0x5c438286ff129e 0x12742c2814106f6) (w 0x24c24b857f1742 0x940138a0d0a2a 0xcc19c881b1692 0x4dc5c2838d159e)) (w 0xf6c1ea8b85129a 0x2ac21380830576 0x27826e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805979736741134342),(5,1753174),(8,123709487775768),(9,571997215002210520882378014834),(10,995415378846400626),(12,420),(13,8120623152),(19,8670978636972389810327),(24,986402681496395916),(26,539798077492137066490145005590),(27,8120623151),(34,458799),(40,2434154101832188248578575670050850),(50,986406528108871734),(51,12215115830),(54,50032745373715),(57,13355924644558925160495),(58,1035941726299537583),(59,837756952401887281),(60,6368924223503934576338667418484742),(61,927841585306673206),(62,73752592536779443454320793),(71,14351864157160289329175),(73,1425454),(77,118477903405421912725274630),(85,963886332626845847),(87,30226724455980544743940122),(88,119309226369078),(89,74961887160650264221007992),(90,916146359274931756155043266610),(92,15385638519639512858650),(94,7416487435122425118868),(102,981897974974726225),(103,972895727079022663),(104,113808983597131),(105,14955417426364607916704153666395979791),(106,96217939026070),(107,50583642456090),(116,8634058098081557733406),(117,129204428611630),(118,3579078221850168516630),(120,8597209658031483486350),(125,136351656951838),(126,157232243359766),(127,157232243359758),(128,157232243326990),(129,856757880895007686586643243027),(131,1540279456911474758),(133,4243233075995502854223),(151,18943669410322359384823862392581906466),(152,14905419600110310195234),(155,229),(156,463901001343295505),(157,950373333110866071),(158,1013396787844857884),(161,1026937277166174353),(162,544757697290793402271590973580),(163,6510313551),(165,1121514516997619865),(167,14462490573459618586630),(168,10847144907794660253702),(169,102816619053134),(175,954876934013632657),(176,1116995523670302840),(178,1117016412377776156),(180,8412728729038447386839),(182,517973337956999210),(183,1612345298024603689),(184,193520556802128),(190,124829560836968210466332689),(191,1117019716349010086),(193,193520556769360),(195,1277980),(198,1342104577880981547),(199,1342130966160048171),(200,14161600663),(201,842268247806033966),(204,193520556769297),(211,70730646913613845308473515),(215,282280554095039643588122443799),(217,1026919682966642856),(218,842273745968218226),(219,1058470170803470504),(221,15772278959),(222,1058472919313989746),(223,1008919578443186230),(224,129207784546474),(226,13577857603715317104687),(229,1558361475721682970),(230,963886332627083447),(231,824191171227279386),(235,792729753094307879),(237,792729752825872427),(238,571983915489844507729067917342),(242,14315123789751940145186),(243,114907086118960),(244,1392782),(245,3357676757270472679446),(247,936862535234347030),(248,68312352552513622515048562),(250,6715096760428079038481),(254,1026919682966675601),(255,7261682063565633461007351812579344),(256,1558296054712647754),(257,8633567165039774171176),(260,102816149545006),(262,1026924631440031901),(267,11289920813158069854226),(268,34456821090472030252523526),(269,8523413677836462268531),(270,100617462112370),(271,102816485367922),(272,102816619585650),(274,1026941125456511118),(275,69823436044573510108233870),(278,991257),(279,554663030919640546513952956438),(280,1058459723429658766),(281,8523229028602338467990),(282,1067464173972308110),(283,616564265231618840321659682931),(284,1585333595798208599),(285,876636),(286,202317320953873),(292,8043618181335230963734),(293,1657391190238683153),(296,10552519497145680912398),(297,1117016414861123641),(298,12987516754064487088144),(300,828762947891413043),(303,5050894464102078345917450520150130),(311,413),(314,69823841746828046554751146),(317,21475827737),(318,614054529363309102598229131288),(320,185),(323,1121521663957368985),(324,579423646275164641214352588842),(326,1116994424628740273),(327,119305132630072),(333,517967839459205205),(334,1540279456911376406),(335,842273747780321437),(337,1540278906820018198),(342,103916332548273),(343,1540279456911474710),(344,517972787932479526),(346,1117021362931564599),(350,123615100291544634567647238),(355,2454458797077773879636504663621666),(356,1008923428412506256),(359,15385098021163707621407),(361,74962145590728024869191794),(365,93699794620288599509483542),(370,2028456387322359838346025126608914),(372,113811266068650),(373,6937391256114866212516770131591240),(374,252565762575990229080561827846),(376,68917073739274662092333259),(381,14021155919491226230882),(389,127243279833567804797796360),(390,129208053096635),(391,8670996655769617293516),(392,15637995687),(393,2312442299146564760276648040136722),(396,4206294548001371447310),(397,1013423729169260689),(399,6510313552),(401,1558295504352788506),(403,66196436693305054948745230),(404,1486246156383649867),(405,1486246157188956235),(406,69823878784447326914224270),(416,12214992950),(418,55497419007054343473973257905663180870),(422,247617327407619541977706930210),(424,69823399137573463825432678),(425,1855549573440340016),(429,1040455772025569454),(431,1504246261309063182),(435,129204361478193),(440,48),(441,1504246261309063238),(442,1504246261309030414),(443,1504245711217672206),(444,2080555022),(446,1441288232415461424),(447,32438814588954),(448,177),(457,66528171802706),(470,1288061931101593622),(472,193520556802136),(476,1067473522573025395),(477,123159329751184),(478,1657391190574424112),(481,6863017556719449718934),(485,12322861938235893014542),(486,284756435391235138336973930502),(487,12470404365078758055954),(488,12470512451469814947858),(489,12470512453668838203410),(491,118211795902578),(492,120410819158130),(493,120410953375858),(496,119860996235379),(497,119861130453107),(504,1013428126947156118),(506,13651108582383788711955),(510,950380),(511,8671010171516301705330),(512,8121114731),(513,1121524412602171542),(514,3959832602),(516,56),(518,3579082731498989117471),(519,66528238960695),(520,517963990832963606),(522,432),(523,1612380482732572742),(524,416),(525,428),(526,424),(527,827043686533867342118183862342),(528,8412692696942356586638),(530,794715),(534,8296332496021207130562548075782162),(545,1121523315976298665),(546,123314123386405014953541657),(547,517946396431958042),(548,228704928890959),(550,9150422813660022513722),(551,47),(554,68917073721255864999002226),(556,968391028141899890),(557,856720401538786439463030382670),(558,134155586125907),(560,1121521666105204940),(563,123707273224246),(564,2080587798),(566,12765628834200219279389),(567,9529860139),(568,1121521666105114777),(570,9150422813659485626426),(571,8486322008206566809616),(573,7181451306),(574,6510018591),(575,481935193277063238),(577,12349530278),(578,114860719424482289627127837),(579,1504253408134668358),(580,7018003432872599576237763172302874),(581,59380138115101),(582,454634856505781752285016908601761049657410),(584,6510207005),(588,990912328102002771),(592,117269494288334069109948482),(594,12765583798204147130397),(596,6510280784),(599,8276094658304262991257189004599325),(601,3959832618),(603,13208337187768711716937),(604,7181500496),(606,63779392733266),(607,71032952232065436533309608),(611,1121523314097250473),(612,1058472918575865970),(615,8523224525002308313241),(616,3023201),(619,66528238952536),(620,12618009843415447429145),(621,555396320233986056471815510634630555992130),(622,3579082725447916797974),(623,12618090910408166268998),(624,579423646275164632418259566618),(625,6287829247410390991799128628051974),(626,8121114716),(627,114860719424477891580616733),(629,15385386260885707923482),(632,63778184716336),(633,463901001410535438),(634,3288653839),(635,53332421484570),(636,3959767066),(638,43432789852177),(639,63225878470682),(640,932341340804661275),(641,68916704772862492212977809),(645,66527366414392),(646,194621209362531),(647,194621209395299),(648,129208120270962),(649,15705358563),(650,15436898419),(651,15705333875),(666,175938504687671),(675,7785504860),(676,1414180314733232159),(682,10552519497145680912406),(683,129207382007967),(684,113812742430862),(685,13282196222757367775272),(688,1049465171444301974),(689,136355079848104),(691,129207784276011),(692,86446239720610822038478870),(693,16617317561419301641822435184342130694),(698,130306826453197),(704,66527433523256),(705,71032730740451889146880014),(708,269903271019497643369119965224),(712,927828394320977935),(713,9150625516333104226419),(715,15906717868),(716,15906472108),(717,202317119479825),(720,10201727000),(721,12148154512),(725,67707889642668919230169110),(726,1842031078177906722),(728,188030850195478),(731,6510280783),(733,134705409843314),(734,134705409581170),(735,66526963761208),(736,124808731189362),(737,134155586912370),(738,134155586650226),(739,134154512908402),(742,124258908258418),(748,1117016413317300240),(749,36271980932531419846418466),(750,136905641074802),(751,136905640812658),(752,9150602974692983881842),(753,3579024175354226065422),(754,136355885252788),(756,50031738740758),(757,1017933926738837618),(758,1058470169864003759),(762,1558330689328922698),(764,9150512881256066441231),(765,136904835522726),(766,1058470171944501402),(768,108207347195519275251580986),(769,347),(773,96768432914478),(776,1751936541212688390),(777,1035945575932575886),(778,1769950939722170374),(779,1787965338231652358),(780,14315123789751604543522),(781,1823994135250616326),(782,1842008533760098310),(783,15089887040847405711394),(784,118211393167510),(785,3449143),(786,1026944424931451080),(787,3514655),(788,3547451),(789,8523422700980246069390),(792,193138595101796551330933891078),(793,48384350666774),(794,436899196600451098),(795,96768164479022),(796,13208332681419566997542),(797,12322888959833724805134),(798,1013393482733314071),(799,12322888959833657303057),(800,371),(801,3383583),(803,113811266068653),(805,43432789884945),(806,3514715),(807,14499591230488700059682),(809,8523382168583667310797),(810,14499591248083033849922),(811,100953275899579284265820174),(813,100953275899617767240359950),(814,83572547788824),(817,3187015),(818,3186987),(819,127005875372078),(821,3350827),(822,26391433527334),(823,1035946125889749142),(824,1008923974476701785),(825,21476729015),(826,3547439),(827,14352080331592878678034),(830,3219787),(831,32040223802814887383883816),(833,43433863667734),(836,1040450275608510671),(837,1585320401255915597),(838,1288061931101593614),(839,193520556793873),(840,1117016964482875506),(841,68916852234211894783967389),(842,1927641255895326746),(843,6863013051470286495859),(844,128652524994609),(847,3579064711049407315982),(850,6979977264),(851,3579064710500725284886),(852,247616118444883924500303011846),(853,14647165200672710262850),(854,9150517408498885935224),(855,297137347494716231541116469282),(856,1288077325875011610),(857,15052993570294320398402),(859,1360181105307025455),(860,8265136754352538648718),(861,122408203798455938494070850),(863,616567892599378012461369319538),(865,120410483581087),(867,1117015863091470423),(870,287),(871,3514703),(874,3187027),(875,124259646742642),(876,6368961373795883984928796530057262),(878,1612355193965133894),(879,27506309415048039130251290),(881,321),(884,14316384944993705164834),(885,124259109585010),(887,11437373169657520209951),(888,2028478672963555933725056765018140),(890,522476934362710042),(891,481935743771099215),(894,136355079848117),(896,123313975794438577060413468),(897,436897547668733966),(902,1062978720179241074),(903,202324166148144),(904,175925551816729),(905,10552181678238582693913),(906,64987511112390551941013518),(907,986406529451376754),(908,199025228603490),(910,58830449508426),(911,1017928977057505394),(912,2974017),(913,3416427),(914,123159127916625),(915,129204361674894),(917,1558298803491717194),(918,8671005645374336917646),(920,1017933926604423282),(921,1008921229187940529),(922,12550791327),(923,1040449725382910150),(924,117570471193471488694116358),(926,3375152),(927,1117021357562339383),(928,3449203),(929,517964540790104090),(930,297140974714950986839901093940),(931,1117016966630621298),(932,7248412720),(934,12765664862997775466522),(935,1121511768218574962),(936,103366643802269),(938,1058448728716075162),(939,74962071826278524797993074),(940,3357676757270472679438),(941,458800),(943,12765664863547799822362),(944,157783878352922),(945,6937153602761000499104040775565334),(946,1515568),(949,1288079525166702614),(950,8043753311868605218931),(951,1058473471284658290),(952,190771777732688),(953,282280554095039643588122443794),(954,1062978720179503218),(955,95659592130575),(959,119861331779699),(964,986407080079966322),(971,74962071826278523992588402),(973,8080646800015688802418),(974,8338914727845095194738),(976,1017933926738862194),(977,8265123215508995792923),(981,12765628834750780792858),(988,369),(989,837770147146154099),(992,9187514494833447780466),(998,571993588077137183757495582822),(1004,1058472919716937842),(1007,343),(1019,1121520564580032626),(1021,1013423176124317724),(1025,8671010163818981802098),(1031,842273197621723251),(1034,32039965665507388009103366),(1036,1058442131310518414),(1037,1058471271926030543),(1038,47834259308566),(1040,71032952232058840738758770),(1041,2434136767347830231678982132613144),(1042,43433863667738),(1043,63779392602162),(1044,1099002568590942322),(1045,199018785882147),(1049,335),(1060,193520556793944),(1077,846779546565165170),(1079,963884131993116827),(1086,1121511768487010418),(1088,7261716727097430492021553269260367),(1090,1666451723256750181),(1092,58830449360938),(1094,950379),(1095,1017928976990388338),(1101,120410953048178),(1107,986407080079573106),(1113,8412701704137785655410),(1114,8486322025807343861928),(1118,1121520564311597170),(1120,1058472919582457970),(1122,1058472919582482546),(1123,6863017558368448749683),(1124,8486484176836486152307),(1125,1425552),(1126,1504255607157899334),(1127,359),(1129,196819561537571),(1131,129206173704365),(1132,193520556802065),(1133,8301998703555718029335),(1135,986406527706718322),(1136,2629919),(1137,1117019166458323040),(1139,990912328974811250),(1141,1058459725644292241),(1142,3547457),(1143,8486511163792654278743),(1144,6510305360),(1147,7018293144695921571928420030791706),(1148,1414228696466153519),(1149,884828),(1150,8264979067335235330075),(1151,842273747041992818),(1152,3383599),(1153,8154429267762761384050),(1154,1693419988130259032),(1155,8486484160886587252763),(1156,111229809408600771780157470),(1157,17780452848009533727281872568055971858),(1158,6368958896100904042723409526079528),(1159,123314123386405015691821122),(1160,1058473471284396146),(1161,1040440376714461232),(1162,6510215197),(1163,991329),(1164,2892087),(1165,3579064711049407315990),(1166,50031738830877),(1167,17),(1168,463919145969901590),(1169,3579064711052628934726),(1170,842273197286178931),(1171,3383611),(1172,711647912471961630),(1173,113811198918822),(1174,7969961830872681537650),(1175,3481959),(1176,1053928081825964123),(1177,1116994974383554617),(1178,91812442529806),(1179,174),(1180,837756952133451792),(1181,1058466873409683663),(1182,297140974715023048830978760738),(1183,199027308986435),(1184,59380138106927),(1185,70730646661362233630933022),(1186,50031738740750),(1187,16616688732438838410733783526651584518),(1188,129207784562863),(1189,67707889516604968001536096),(1190,1026937277300465809),(1191,3547423),(1192,1058448728514674830),(1193,777516413888008653463013933100),(1194,1058448728514699406),(1196,1441265691621843000),(1197,2482463),(1198,7248609327),(1199,12322780866295170981919),(1200,101167352135703),(1201,108205613165563492789141574),(1204,1288079525166702606),(1205,7932888169051205820471),(1206,103915862720668),(1207,103915862761628),(1208,932341891298746414),(1210,932338592024764462),(1211,58830382293040),(1212,134704335896755),(1213,67963150245877619886192060354712141858),(1214,7248511024),(1215,968374535870169230),(1216,6789226027888662675487),(1217,8634112177563386011744),(1218,134704805863539),(1219,8080367511959618904086),(1220,1630431714076123171),(1221,747783489994383614051980009510),(1222,202317320814639),(1223,129758144102575),(1224,2621617),(1225,13577857567431432994846),(1226,103367400792108542871592982),(1227,26391433494542),(1228,9187505488733100294295),(1229,1044962122311065775),(1230,8486150848330982481942),(1231,1121523315976364201),(1232,53332421509168),(1233,1121520566325100658),(1234,3514721),(1235,1008926173902381086),(1236,7181303856),(1237,3481935),(1238,2914918868504595914774),(1239,8265123242998128820271),(1240,3383643),(1241,15839617250),(1242,3416379),(1243,8265123216608574701598),(1244,123157852938333),(1245,1058466873409724530),(1246,1058466323385000050),(1247,1121530461661241528),(1248,990895283591422100),(1250,19949416053143706691321862),(1251,120960977657970),(1252,96768768688283),(1253,1396217593001721878),(1254,1040450275608436886),(1255,129207784399023),(1256,1026944424327389391),(1260,436899197472956447),(1262,120409074057391),(1263,1058466321506164850),(1264,3449175),(1265,819742001720664094),(1266,12214255646),(1267,8523413693231168676015),(1268,1526756559844163590),(1269,1040455773099507878),(1270,111230326025557510051192849),(1271,8634085085594528448560),(1272,1040432131183337622),(1273,9150593984536427307062),(1274,1116992773615460380),(1275,3416445),(1276,11437499272096421175334),(1277,202317387866183),(1278,1117015865104793657),(1279,1121496924475826326),(1280,932341891634380959),(1282,14315123807345938333762),(1283,1067482319471370445),(1284,123623216985055448724135950),(1285,21475827765),(1288,7342811701981790002521733363228768),(1289,8670902060383414247575),(1291,58830382301213),(1292,12987489696179685089360),(1293,481935193209544730),(1294,2891824),(1295,1693419988063158328),(1296,8412701699742960402574),(1297,96217939001494),(1298,113811198795921),(1299,932341340804694166),(1301,129207784571087),(1302,3383631),(1303,8412539555311223431340),(1304,3416411),(1305,968388282987126926),(1306,458769),(1308,13960339654),(1309,1058472368484507807),(1310,450585),(1311,1116994972370288697),(1312,238055743512602),(1313,1040432130981970062),(1314,1040443126635159694),(1315,7896143326083057901743),(1316,8043492064049836458014),(1317,1612355193964904486),(1318,8043708259925788049435),(1319,71032878224385271357874344),(1320,8523364149784963571871),(1321,8633787858466026315806),(1322,1116992773749678110),(1323,113648177664750485858877470),(1324,1433755),(1325,15089887043596923052066),(1326,21475827767),(1327,1441288234830872631),(1328,129204361732241),(1329,8486340030308973068315),(1330,4243215057748501389391),(1331,3481969),(1332,202317119479885),(1333,123159933321309),(1334,70730646877534465519370282),(1335,15906513068),(1336,123159598211216),(1338,86871082672158),(1340,8265069173412978876431),(1341,120410080493651),(1342,1117015867252736089),(1343,981897974974750798),(1344,12618036865563303231567),(1345,56631426072614),(1346,101716571013289),(1349,13208413755560050876454),(1350,1008919578711621690),(1351,123323420558933362301591618),(1352,842269349196808334),(1354,32040223802816536785543208),(1355,6368939089060275454118814315561000),(1357,1116979576859156510),(1358,3416435),(1359,96218408771726),(1360,1116979579207491614),(1363,1666398390298755122),(1366,136349642858551),(1367,58827831894042),(1368,9150553435097082044446),(1369,136351656935452),(1370,968374535332282392),(1372,529893348768790964247219265566),(1374,8634112154473641828406),(1377,13208332681418425950255),(1378,10604380190),(1380,8265118744350733107257),(1381,15772434587),(1385,15772434575),(1386,12322906976431257542670),(1387,128653464543262),(1388,108203325485547936780312655),(1389,103366643761295),(1390,208914994782253),(1393,8043618172539943247899),(1394,7896134288640320413774),(1395,13651108582383788974135),(1397,1657391190574424111),(1398,30790016974870),(1399,968374536943952026),(1400,7600878292671192621082),(1401,1040432681274695830),(1402,3481963),(1403,15906611372),(1404,103915594293390),(1405,96218677321870),(1407,13355960682153647882282),(1408,6510313560),(1410,12765664862997775114269),(1411,986391134678106271),(1413,128657893728352),(1416,53332421574704),(1417,1013412181276311568),(1418,8043618185727237677083),(1419,1008892638462214160),(1420,8486430102296889712670),(1421,1058466323049865370),(1422,25502244956),(1423,70730425516595134570651674),(1425,9150296712869919252510),(1426,8043618172539943247894),(1428,202317320814640),(1429,3449191),(1431,1040449725315760270),(1432,13960339611),(1433,128108541313191),(1434,8634112156672665083962),(1436,8412710711340798976150),(1437,66526963753040),(1438,118211594494102),(1439,120410617782426),(1442,8486434619096563007647),(1443,114363102126230),(1445,1932087675817869326),(1446,12765556771658043711519),(1448,104576326557677776622018591),(1449,193520556802127),(1450,101167351095319),(1451,1044962122311327951),(1452,63228495937586),(1453,98414009008210),(1454,109416420787301503696896074),(1455,12618117935304398225478),(1456,1035951616198672408),(1458,113648177664750485791768606),(1461,409860005442084886),(1462,981871586695684126),(1463,129758144356527),(1466,794716),(1467,8523233530552564129959),(1468,11812593830),(1469,119311374598343),(1470,11812429870),(1472,10671480878),(1475,32946327961798488759795746),(1476,6715398548333900587023),(1477,93468153200689),(1478,1288077324264357913),(1480,63229100089386),(1483,202317321011280),(1484,252563344724350999822212415494),(1485,53332421525578),(1486,11409670193),(1489,14765744338),(1490,136351656902713),(1491,199018786078794),(1493,118761684885527),(1499,1040449725517127830),(1500,1558295504352436253),(1502,1693419987324829721),(1506,31243321878943707634555287773012210295862385197087),(1508,1657384043413250121),(1512,1657384043480358991),(1513,208928684867637),(1515,193520556769359),(1518,1121523315976626377),(1521,6510305368),(1523,30225285546890752019488808),(1527,1288077325875011598),(1529,74961924229792541808378024),(1532,1013427576117649559),(1535,12618090908207934595091),(1536,972895730301067417),(1540,3514711),(1545,1058470172011749578),(1547,129207784661167),(1548,1612398074918617126),(1551,3547447),(1556,129207382007965),(1565,1630361895557636173),(1571,136355885252797),(1577,824254950418817166),(1578,118211594469399),(1579,21475295273),(1583,172634801659954),(1584,1026942225773822109),(1589,127008023118031),(1591,8523413693780991590574),(1592,8560329705972183711912),(1595,1121523315976560841),(1597,1657383493724545103),(1599,1121530463204868153),(1600,1121523865060548665),(1601,8412701696994047139994),(1602,1040450275608486038),(1603,1842027226665984034),(1605,282280554205729115229634494482),(1606,1058472916629209118),(1609,129206576603278),(1614,517946396499173398),(1615,129207784521915),(1617,436899197003096081),(1622,1612413472376422503),(1624,1116992772810154000),(1627,122407096840658888262115334),(1628,21475270681),(1631,103366643802266),(1633,129758144454826),(1636,102816485294234),(1638,1058449279075868826),(1640,113813011087535),(1642,1035927981598785678),(1643,124807925784691),(1647,1288079523287638030),(1651,25503178868),(1653,981863890114289680),(1656,1121523865061097589),(1657,13208386729564038815782),(1658,100615380738087),(1659,96768767614991),(1665,1117019716348870822),(1666,8043744286519219970071),(1671,1117021365884239977),(1673,1058472370632253582),(1676,13355924648408021327914),(1677,968375087236792473),(1678,2621487),(1681,1414162721943052317),(1683,8412557571359201657000),(1686,111613048217770),(1689,58830382399567),(1690,123615100178952994213257234),(1692,68915671624569631903293594),(1694,1117019716348993711),(1697,129207784317098),(1698,711647909250457630),(1699,1040432681274720431),(1700,13960339627),(1705,62476170260688123431504759353724174370),(1708,11437499272096421175318),(1709,1121521114201645228),(1715,8486430115490425069607),(1718,8265123242997524987979),(1724,7896044219949998620695),(1726,1008905284121591904),(1730,11437373169657520111647),(1733,1819518574713471015),(1738,1950125162796302374),(1739,14942313113000029519938),(1744,128656685768782),(1745,1053962166686457949),(1749,15052993577442286829634),(1750,108203104088588605979025455),(1751,9150625516330889363624),(1753,127005875372207),(1757,927827291655610446),(1760,1711496515086417998),(1768,1040455771018895529),(1772,10551974491763392094230),(1774,9150625516330956480680),(1775,9150593984536695742522),(1782,129204428857489),(1783,120960977592479),(1789,2031713),(1790,927828391167139870),(1792,8671005662968670707854),(1794,203417369329699),(1795,15772434607),(1798,126458200187035),(1799,120410617757789),(1801,856725236946700783730016108570),(1803,8670996655768945770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460170 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb44948d451351 0x33c43cc42bb8fea 0x1424545854b097a 0x2cac09c879503fe) (w 0x5244e581490032 0xde209cc415183e 0xaec4ce81391712 0x57c668809318de)) (q (w 0x108c09d83c10106 0xf6c28b83d5084e 0x4e619d80270156 0x295a0ffcb6d0a8d) (w 0x1fd215dc7f913c6 0x15640f041ff83fe 0x524183c09305ab 0xc56103824f0282))) (q (q (w 0x9c09c81ff0fd9 0x20c18a85c483ff 0x109c0ff85cf0fc2 0x1fcc20a8c1f0a26) (w 0x7fe05580270276 0x1340498d4509e5 0x1fe218ac03300b2 0x2a2c2a582650bfe)) (q (w 0x24c0a48dad049a 0x16e410987e300ea 0xc540ff898514a6 0x1fd421183c10106) (w 0x1d045958415183e 0x4ec3f087f30032 0x7fe01380ab0272 0x128411482930ced)))) (q (q (q (w 0x804126824f00de 0x22243268c1f0646 0x2d5c283841b082a 0x50418e82fd062e) (w 0xf041138b2f06a2 0x1fac3f687e50fde 0x24a18ac3d70a56 0x24c6a28913126a)) (q (w 0x253418a803300b2 0x1f8409c808307ae 0xe3401387f50276 0x7fc21384230e6e) (w 0x1fd218ac1370156 0x15042a5838d0972 0x7fc39b83150a2e 0x7fe01380ab084e))) (q (q (w 0x58a18ac55919a9 0x46c592880f18de 0x29c4026838b005a 0x4ec04180a51472) (w 0x1db4013851703fe 0x4e40558423084e 0x13602c82d4804f 0x189c2b4811b0aa9)) (q (w 0x29402680930836 0x4e421381ff0106 0x9e09d80ab004e 0x11a405f802f1249) (w 0x9c1bc80330716 0x2ac213813b0106 0x11dc271402783fe 0x2e2401c803f0f0a))))) (q (q (q (q (w 0xe614880750126 0x4fc12a81570eed 0x8c07a82a90556 0x1cdc597838d044e) (w 0x1be460f80330072 0x9bc20a846906f2 0x20c08d813701b6 0x109c0ff81390846)) (q (w 0x9c09d80a50156 0xde460f8038807f 0x50a01cc41508d2 0xf5c01f8123026e) (w 0x2dc0558427004e 0x232a01fc13b014a 0x132a026cc6b00ea 0x46c1eb804d06ae))) (q (q (w 0x57c6358038809b 0x134266833106ae 0x7fc09c8083007e 0x2ac213802707ae) (w 0x7ba01cc13b014a 0xc54049403f8106 0xde431380330ad2 0xd4117404d8836)) (q (w 0x33441a8831d05fa 0x13429583c100b2 0x4dc1eb838d129a 0xe401f894d0492) (w 0xf5c0ff81390106 0x4ec0558427004e 0x141451c4027826e 0x9e01380ab084e)))) (q (q (q (w 0x15c1c4842717f1 0x232a01ac505004e 0xf7408c82cd148e 0x9c01a80a30d86) (w 0x9c051800a806b 0x191c0ad81a68073 0x141401a403f83be 0x16c01f8a00806b)) (q (w 0x4dc11283dc807f 0xb443998a46809b 0x21bc01f804d059a 0xd402d8a13039a) (w 0x171201fc0270146 0x712055c2570a7e 0x1a8c53389a51432 0x150c2a58d1d0d42))) (q (q (w 0x7b44f740b7871a 0x347435189a51432 0x2dc29d825f04ca 0xe2c309860f0156) (w 0x28c1c680930072 0xfc04e803507f6 0x4dc013894d07b2 0x80450c88908157)) (q (w 0x1a6c35189b1134a 0xc741c68a6b1a3a 0x24c01c83c10156 0x9c04e80350222) (w 0x4dc4a683d9007e 0xfc6f783e2807f 0x9c4a683f90146 0xf8c3ec403f826e)))))) (q (q (q (q (q (w 0xfc70b833d1a26 0x4dc01383af0146 0x13201fc027020a 0xfc53883dd01c6) (w 0x15c01380a3006a 0xb6440e403f804e 0xe41e080830712 0xe6013803f00ae)) (q (w 0xfe535811119d5 0x9ac01786e312b1 0xd401388370f5e 0x2e6c16d404d8072) (w 0x1ed2055c3c10106 0x2ae05581490e22 0xf040558b9b1069 0x9bc34d80190c46))) (q (q (w 0x2de66a80928157 0x9c02b80390156 0xc5c3998a508157 0x5c2082cb5718de) (w 0x2ab424e824d1232 0x1fc57c89bf01ea 0x81409280670516 0x15c5288afb0b46)) (q (w 0xdf208dc3d7071a 0x9bc0ba869b137e 0x46c049815d03da 0x16ec1eb87cd0a06) (w 0x89c0a081050a2e 0x20c055852b18d6 0x15c2118039006a 0x1a3a055c137004e)))) (q (q (q (w 0x2aa082cb2909a2 0xb41988023005e 0x13418e833b067a 0xb22016c0390152) (w 0x4541e0881d05b2 0xf7400580350106 0xcec013802d013e 0x644084838a805b)) (q (w 0x412013c027005a 0xf8400a402d8752 0xb5a00ac2d1098a 0x4dc59c4035826e) (w 0x13609b89d08073 0x4fa04fc1370ead 0x4dc23040a9826e 0x41609b8c608157))) (q (q (w 0x1e5a084c13708e1 0x4dc315411b826e 0x4ee09b8a208273 0x349a09fc1370841) (w 0x4dc69c4143826e 0x57e09b88b282bb 0x11520b1c1371905 0x4dc1784175826e)) (q (w 0x4e09b80128323 0xa1a0d3c1370c49 0x4dc34941c5826e 0x7be09b820c839b) (w 0x25320d9c1370365 0x4dc40d41ff826e 0x89609b8a2e841b 0xcb2113c1371331))))) (q (q (q (q (w 0x4dc70b422f826e 0x93609b83fe8493 0x7f212ac137061d 0x4dc0b441fd826e) (w 0x3c609b80f082d3 0xf9c03889e907a5 0x1041718921103a 0x24f2038c37908d2)) (q (w 0x8ec204837107e6 0x29d415c4137911a 0xa1e419895e84bf 0xa2e42e80990b61) (w 0xaa616182c50725 0xb04049818b1111 0x3212164c845058a 0x2ac16ac689004e))) (q (q (w 0xadc36c82b885af 0xb0c1628ae685b7 0xb0c1608b4c85e3 0xb0415f8286861f) (w 0xbc632082f0850f 0x1caa18acb9b10bd 0x41a18bc2c30582 0xd5e21d832d8fbe)) (q (w 0xe601c808309b9 0x1f921b2c603061d 0xdae18783230a02 0xdaa178c2f11089) (w 0x2a0a1b5c2c30582 0x219c16282bf0292 0xb1415f8ac28293 0xdf601b886c86f7)))) (q (q (q (w 0xe1620e8af5174d 0x1e9a1c4c2c50582 0x219c16a84650e22 0x2cac42d828b06f6) (w 0x1a6c00c828713c2 0xe4e40b87e504de 0x39458386b70491 0xc5c466885f10b6)) (q (w 0x16e4103860d10c2 0x1d0433a89ab0c9a 0x6420a841d0836 0xb0c16282c1057e) (w 0x21a40f6837d0726 0x205a072c8170712 0x66c0544037806e 0x157c2d285850e1a))) (q (q (w 0x66e28887f70a96 0x50409985670cd9 0x21b40cd891118e2 0x904137872f006e) (w 0x21a4288881703da 0x205c1c480e50292 0x1e1408c8860806f 0x66e08c878481cb)) (q (w 0xddc466803d01c9 0x107414389ab0fca 0x39646786dc807b 0xa1e16182bf06ad) (w 0xb0415f88331199 0xb0415f803c86af 0xdc178403d902e 0x5242888c6e86fb))))))) (q (q (q (q (q (q (w 0x216c40b82410293 0xb24434837d007a 0x45c3d34389806e 0x21742d8808d811a) (w 0xc521c4c7df0712 0xdec4338511041a 0xb0c16080191656 0xdf401e885b102e)) (q (w 0x83601b82c910d2 0xc5616182bf16bd 0x8361c4820d10c1 0x1f7c43481490515) (w 0x8343f282c906fa 0x205c01b803d10b6 0xe3448a40378482 0x69c3e388611662))) (q (q (w 0x1e6c4dd8b1b020a 0xd9442f403d87b6 0x1d4422803d0293 0x1d201ec0370482) (w 0x5220d3c0370482 0x69c106c8450f3a 0xf6120803d0a26 0x90428980750419)) (q (w 0x15d45b7420d806e 0xd9442f825507b6 0xf410681a7108a 0x28ec434403d806e) (w 0x16c66a81851112 0xb14160803d0fca 0xada01ec0370482 0x2cac4768539048e)))) (q (q (q (w 0xafc00c8415103a 0x217443382c3058a 0x1624444403d807a 0x82c4e78869127e) (w 0x2bd429985b90aa2 0x6420e8b2b0e82 0xb1416082bf0522 0xdc0e182c310c6)) (q (w 0x219c01e851505e2 0x21b43068860807b 0x2cac4d586dd119a 0xb0415f8019083a) (w 0x219c01e885b058a 0xc8c073885e807b 0xb0c1608755017e 0x82e1c28868834f))) (q (q (w 0x193416282c1034e 0xb145ad80370836 0x21a20d3c2f10586 0x44c3e3420d974e) (w 0x9563f280c5818a 0xb0c160830f0646 0x16c404687e485e3 0x217c3ce885d0516)) (q (w 0x106c3268c0905e2 0x69c26488450a22 0x2361208037007a 0x69c2888949006d) (w 0x2344304037807a 0xafc01b885b119a 0x82c20d86cf0582 0x304a01bc2c50582))))) (q (q (q (q (w 0x23ea01ec511067e 0x127419f87750b0a 0x127438e403d807a 0x23643482c50582) (w 0x39c422818b06fd 0xb220d3c869017e 0x69c24b802f11fe 0xdc417808d03da)) (q (w 0xf601e8869102e 0x23616182bf0659 0x183469e85110415 0x20bc16282c1007a) (w 0xb045d3403d806e 0x21b2105c869058a 0xb1415f860d01ca 0x66a01ec03d10ce))) (q (q (w 0x3964d58373073e 0x56405488c510d1 0x874130833b174e 0x21b43d389ff050a) (w 0x20c0838315087a 0x6440e8af513c2 0xb1416082bf083a 0x20bc01e88610586)) (q (w 0xa143d34159806e 0x21b40a0843d04c2 0x20c36e8539020e 0x6440e892f13c2) (w 0x216c0ac8867083a 0xb0c16282bf06ae 0xf44308037105e 0xcfc0db415990ba)))) (q (q (q (w 0x1d3c288899f0337 0xa2e01b882f07b6 0x1f944228dd90f8d 0x20c05189df137a) (w 0xf6c01e88610cde 0xb141068037105e 0x1b444a7836302b2 0x218446686c90e46)) (q (w 0xbc615f82c1007a 0xb14178828b0419 0x2334364872302b2 0xafc160803d10c2) (w 0x1b24391820c8517 0xb0401e8861119a 0x2302106c2c5057e 0x219c106889b067e))) (q (q (w 0x2cac145886d0dba 0xb0415f88cd0d96 0x56401e8861058a 0x12741c68038841b) (w 0x38c3f28b310073 0x218449d8b1b017e 0x216c0ac83db007a 0x7b40d3428b841a)) (q (w 0x1f9401c8031102e 0x1c5c05f80e3003e 0x216c145833b1746 0x21840ac83db041a) (w 0x128c3b8401f807a 0x10f44914031862e 0xb0415f88610736 0xe6c01840398f4e)))))) (q (q (q (q (q (w 0x217c0a9860d10c2 0xc601b882f003e 0x20c51885f50369 0xb0415f881d0832) (w 0x217c01b882f0586 0x1444434403d803e 0x2bd436e8ba710ce 0x2fc19186ed125e)) (q (w 0xb0415f81b50bc2 0x20bc11082c3058a 0x217c018886d006e 0x8b43d34159803e) (w 0xf442e81590142 0xc44368037105e 0x1b7c06582548063 0x211416182c1057e))) (q (q (w 0x218400f885f0062 0x45c3f2403d850e 0xf422087a706ca 0xc4422828710c2) (w 0x218201ec01f10be 0x28c43068159862e 0x69e00f885f0832 0x21b20dac7590fc9)) (q (w 0xf642e803d034e 0x7fc4308ca30f09 0x217c1c3838d009a 0x6d2026c85b003e) (w 0xb0402bc03300ae 0x211400f885f0586 0x7aa0d3c85b0062 0x24b421587e50106)))) (q (q (q (w 0xb0c16083d708ae 0xc44228037105e 0x1320dac01f10be 0x6d442d81a7067a) (w 0x25fc3f2404d807a 0x1934191830f017e 0x62c2b981a70e52 0xb14160804d10d2)) (q (w 0x217c01888450586 0xdc417803d003e 0x2fc3268694809b 0x21140518aef06d6) (w 0x216c00f885f0062 0x69e01b882f007a 0x1bb457a81bb0415 0x21140d387e5061e))) (q (q (w 0x216c00f885f0062 0x1360268817034f 0x219a0dac0310591 0xcf4597838703ce) (w 0xf442d81b510d2 0x205c0f6804d10da 0xb0c1608057034e 0xc4422801f10be)) (q (w 0x7c0a4403d90b6 0xe2026c031108a 0x1f1c4bf885d021e 0x28c419184a5017e) (w 0xafc43088cd0d92 0xc442282c30582 0x1f9401e801f10be 0xe601b882f009a))))) (q (q (q (q (w 0x211400f80c510bd 0xe402687e50062 0xc8c07286ec80af 0x1343f2803900ae) (w 0x217c16182c1057e 0xc8a01cc03d003e 0xc3c3f282c3018a 0xcc1bb86c91462)) (q (w 0xb0415f803d0072 0xc4422801f10be 0xddc3648a3102b2 0x217c01e80390066) (w 0x7e16082bf003e 0x7c16182c516b1 0x27fc01cc2070063 0x10f443687a7013a))) (q (q (w 0xdc417808d0876 0xb1415f8a82807b 0x27c40228816809b 0x9940a0804d10ce) (w 0x28c01c825d04c6 0xdc417803d10ba 0x2cac4b1403990c2 0xc60188019040e)) (q (w 0x78c0e481df102d 0xcc29c814106e2 0xafc00c83791656 0x219c01c87e5058a) (w 0xafc43380310106 0xc601b882f058a 0xe620a88ed0ce5 0xc60188037105e)))) (q (q (q (w 0x7c30682a910d9 0x381c1ad401f8062 0xb3404f40318a22 0x46a01bc60d0236) (w 0xb4a01ec2cd0c1a 0xd4217855d04ae 0x93401b803d07ba 0x6f4288870d0382)) (q (w 0x1f6201bc0310ede 0x22f42b1803d8596 0x144401b802f036e 0xc40de876f02f2) (w 0xf74306809e8063 0x14440e0803505e6 0xcf441040378062 0x1362cc81330ac6))) (q (q (w 0x704460870d07ae 0x18342888037059a 0x95c25f888e80af 0x4cc2158d030ac6) (w 0x23043868599009a 0x1bac16681c1049a 0x15c3068511006e 0xdc0178774806f)) (q (w 0x15dc16887d8809b 0x31c202bc037009a 0x2362888135043a 0x24440468b77036d) (w 0x4d41e1408d8a22 0x234188856302fe 0x4d45f940c58a22 0x69406286910bc2)))))))) (q (q (q (q (q (q (q (w 0x27c17b84271c0e 0x15dc01885110c1a 0xc602b8037009a 0xdc02685770079) (w 0x14445038034806f 0x15c02680370062 0xde26a8ba28063 0xf600f80851a69)) (q (w 0x1a4006830305d9 0x10c35387030d3e 0x21aa006c01f0736 0x238415b404d81de) (w 0x33c2dc405781fa 0xf5401a40858a66 0x2a4466480a8813f 0x293a062c1a112aa))) (q (q (w 0x1d8407e40cf8266 0x3be35482ae81cb 0x1e3208dc55f1221 0x24a45244149923e) (w 0xd412689cc82b3 0x88c37e808c82f3 0x1a4409a8dae82ff 0x7041aa81a302fe)) (q (w 0x223c1eb81790596 0xf5c215417f8a22 0x5fa0bcc24d02f2 0x5e42888355193e) (w 0x7b42c8858282ff 0x604031c0630e4a 0x1a44054808d1ba2 0x24c2888ad30062)))) (q (q (q (w 0x7444ad8250811b 0x8fc4e089af0086 0x17140a085cf188e 0x23409a821d1a06) (w 0x24c0bf897f191a 0x28ac56980211206 0x6740d2877506b2 0xb44015802f0346)) (q (w 0x14440bc81c1030a 0x22f4054402b8062 0x18a046c511133e 0x46c0b98177021a) (w 0x2b4c56580310152 0x152c4ae40318a22 0x234018813518e2 0x15ec049858506b2))) (q (q (w 0xcdc0d1819d0272 0x5e40e08ad30042 0x70444d802b0a22 0x2e92015c51102f2) (w 0x245cc40318242 0x11a440e84390192 0x7c1e4841106f2 0x14cc18085f080c7)) (q (w 0x4643c1408d8aa6 0x4b431c880a8237 0x73c2044135824e 0x1284180847e8273) (w 0xb920b9c01f09de 0x2fc0624177803e 0x5e65f786b10066 0x164a0bfc3e70401))))) (q (q (q (q (w 0x24320c0c2d508ca 0x18a415c82b702d6 0xdb4254419d91da 0x53430d41a18c66) (w 0x264377824f1b16 0x22464e41a5803e 0x27fc6fd41a784d6 0x29744708bee836b)) (q (w 0x6f600f86ba836f 0xa0e0c01f0c2d 0x7c30d4003803e 0x73e00f861c8393) (w 0x1aaa0e8c01f1411 0x7c50241e7803e 0x82e00f86b283d7 0x1842106c01f0ca9))) (q (q (w 0x7c30a4223803e 0x93600f842c847f 0x2f12128c01f0e89 0x7c2464255803e) (w 0xa1e00f86f084c7 0x32da145c01f170d 0x7c15e42a9803e 0xafe00f89c4857b)) (q (w 0x354a097c01f025d 0x7c6cb42c1803e 0xb1600f8daa8587 0x23a164c01f09b5) (w 0x7c39c408f803e 0x86600f8218859b 0x1112069c01f01a5 0x7c48542d1803e)))) (q (q (q (w 0xb9600f894685a7 0x243a176c01f1045 0x7c31842f1803e 0xbde00f834c85e7) (w 0x12ba181c01f151d 0x7c028430f803e 0xb1e00f82c680a3 0x1e2057c01f015d)) (q (w 0x7c2504079803e 0xc5e00f856a862b 0x23fa00fc01f00e1 0x190c07f404d809a) (w 0x2b8a038c69b017e 0x1dfc5db432d81ee 0xcec09d433d85aa 0xcee52c89368277))) (q (q (w 0x8121a6c059126d 0x30427c42058d2e 0xcec1a6813a86ab 0xadc0fc8cb08277) (w 0xcee20a88ed06e2 0x20fc3e18a17106d 0x20fc52e88c2869b 0x1fb448a87bc86af)) (q (w 0xd6e1ed849486b3 0x34642b681ad057d 0x233c67941ad864a 0xd9624382f0857f) (w 0xdae17f83490d51 0x5ac1bdc1ab1915 0xe163b187e886fb 0x34a1c4c76504c1)))))) (q (q (q (q (q (w 0xe4e4ca82e317fe 0x381c283841703c1 0x173c22e43998346 0x11a21cec9051502) (w 0x1e1a1cfc405048a 0xc9a1d1c04f00b6 0x2bc1b843278736 0xeae0a082b0815f)) (q (w 0xebe1718b4b0835 0x2bda1d9c1a31985 0xcfc0718055046a 0x12a202ac5570766) (w 0xc2435742358866 0xede29785b4876b 0xc5a119c23315e5 0xb9c1bb4087810e))) (q (q (w 0x88c18a43178082 0xdcc1af80090602 0x26a1afc0c90902 0x1dac020809b847e) (w 0x443d7423f92d2 0xcd619a816286e7 0x4c219bc33711ad 0x1dfc21842c38586)) (q (w 0xdbc19143c3885e 0xf4e2898746878b 0x77c0f0817b0365 0x77e029809282f7) (w 0x1eea1eac61f0415 0x300414282370622 0x4fc21843118142 0x2eac06b413f885e)))) (q (q (q (w 0x1b0419540d788d2 0xbfc0c141c18382 0x12c416282f1053a 0xf7605f898687af) (w 0xac21efc0410579 0x1ea21f0c0070012 0x84c12743e38ff6 0x244209824c87cf)) (q (w 0xfde041869487df 0x24a1fcca910125 0x7c44b43fb898e 0x6841bc43ff900a) (w 0x5e60bc80928343 0x3ba062c0c50125 0x302417f80090692 0x18cc23483791602))) (q (q (w 0x224c2d588910836 0xdaa077c411100a 0x2c0425488751002 0x11a41bc80090342) (w 0xabe20d8c09055e 0xf644d1436b8c66 0x21cc157829c8817 0xa7620d89211812)) (q (w 0xa7443c81a11145 0xabe00482f2853b 0xbfc17586630629 0x2c042548c0909be) (w 0x29943f542eb8836 0x10463f487f30fce 0x7aa209c9e70125 0x2c6431944178daa))))) (q (q (q (q (w 0xf345404421853a 0x27844d58487072a 0x107458084a9012e 0xe5617189210032) (w 0x5460a881c90cbd 0x16cc10983c91095 0x23f444844238b6a 0x86e10d8ddc884f)) (q (w 0x9521f3c09907cd 0x2d4c1cd82e3090e 0x1fe452a85be84ab 0xbcc18a88d8885b) (w 0x269c5ba43158446 0x10f604b81ce886f 0x18c27b82f10122 0x127424c443f85d6))) (q (q (w 0x1ff41ca8830888b 0x114604c88390132 0x2d4a22ac5b710f1 0x10821b2c3ef06ca) (w 0x14740f5442188a2 0x142402085330446 0x9542438bff0c76 0x4d45a982e30736)) (q (w 0x1fd41e4810a88a3 0x42e3f48a530fd6 0x26d4137869b05b5 0x2c143e142db8832) (w 0xcb222ec467106a 0x113c16d445f823a 0x118e23387c288c3 0x381441b8b15087d)))) (q (q (q (w 0x10fe1e48419153a 0x2643588063084d 0x2a744428e05087e 0xf2420d84190c4e) (w 0x27cc0df443f8016 0x11ce35888f688e3 0x229223bc17b15e5 0x201c44f848d826e)) (q (w 0x124e09b8898891f 0xd6224cc285099d 0x4dc41f43599bfa 0x21fa250c8390ffa) (w 0x10ec40888bf003e 0xfbc178429d853a 0xe740de870887df 0x129653485070a1e))) (q (q (w 0x8ce0ad823308ed 0x1e0a23bc06d0445 0x20e454a44af8242 0x264015800a8977) (w 0x297441844bf8106 0x47423a44c590fe 0x1642ac8a4288eb 0x21346ef8848898f)) (q (w 0x13364ec88368993 0x2dd217ac2f5098d 0x23c30c44c794fe 0x7e41d48352811f) (w 0x10ec16a800a86a7 0x2132267c5bf0866 0x134642c89330b7e 0x19ea119c2330125))))))) (q (q (q (q (q (q (w 0x1022269c2170392 0x297441644db93fa 0x1054476885909c7 0xe3c258817089d3) (w 0x187c168830289df 0x9f4138c4ef04e2 0x63c0e486688607 0x86e10d8092831f)) (q (w 0x1be415e84ef05e1 0x68413784690082 0x10417241a186f2 0xdc41bc81f303ee) (w 0xb3413981e489e7 0x20941b88409012e 0xc420441e58d06 0x183c01c80318676))) (q (q (w 0x125419a809e89f7 0x147c5e8409f81ba 0x4ac25943358a3a 0x3041cf82b68a03) (w 0x402281c26f0d36 0xf74234450f812a 0xde41ef846887bb 0x8a403582d287bf)) (q (w 0x348c1d688390ffa 0x27d40b580c10a06 0x106c313840906e2 0x2a28cc4150c52) (w 0x143438c451d86b6 0xf7c05f870b092e 0x14c117450d88d2 0x6460c888e680a7)))) (q (q (q (w 0x8be42c840110a9 0x2242291c26d0569 0x75c0494525963e 0x18bc33e832883af) (w 0x11e179804700da 0x32c16688930c31 0x50427a83888653 0x2cac09f82d91496)) (q (w 0x20521c4c0330032 0x143a18b510122 0xc7403682f289eb 0xcc1b181c30716) (w 0x1a6c52e883c8a4f 0x78c0ed452984de 0xdbc04985a90ae6 0x1cbc439844f06da))) (q (q (w 0x2a1b6c03304de 0x1ebc103836f9a36 0x9cc13c8a970582 0x18a40fb83ed04ca) (w 0x139420488370e96 0x103c137841506e2 0x174426b854d07fa 0x227c45488a3089e)) (q (w 0x15946fd884d100e 0x162c2b7440f89f6 0x2f24162452d8312 0x14c62d685870a5f) (w 0x204445f88c3163a 0x9bc3ae872f116e 0x100440682c68a73 0x14e42e88a0b0c0a))))) (q (q (q (q (w 0x1d741b882b702d6 0x103c27d826f0d36 0x30ec1f483d4858f 0x282c0468add02d6) (w 0x2cac391840909ca 0x12f434d874b0eba 0x9bc00c841906e2 0x227c45488a30ba2)) (q (w 0xb1c4c188a5100e 0x15ba046c4fb081e 0x63a163c1890362 0x71c0d58005042a) (w 0xeb43468d230252 0x18a420d862706aa 0x3c0a7418f882a 0xb1c0f6864f0dba))) (q (q (w 0x1e7c3da85091516 0x61a0a7c7b70f62 0x1e642b2818f023e 0x47e42c8371123e) (w 0x82c2a789fb0a65 0x22342d68c3b0ba6 0x230c2c385090476 0x299c4978af5023e)) (q (w 0x204445f841d06e2 0x50412c411f916e 0xb641e08a4b154e 0x2c0508c010856) (w 0x16342c78131037a 0x9944998a3f04ee 0x1d042f983fd1416 0x10cc34d874b1656)))) (q (q (q (w 0x135c13780190a9a 0x174442787ff10a6 0x4c40de800a838f 0x1e7c3da8011120a) (w 0x81c0de836e842b 0x16740988a970be2 0x6c428f880b089e 0x81c160836e837b)) (q (w 0x241454b88d307da 0x119c0de844f0a9a 0x2cac3a5818f030e 0x5ac20a86290032) (w 0x1024139826d04ca 0x1814272834f0a3e 0x47c2e8826f0eba 0x6c410a858706e2))) (q (q (w 0x9e4302851f069e 0x1d2c3ae816b04e6 0x9bc1b8840909ca 0x23408f81c70ba2) (w 0x83c169408d89f6 0x47e234840500d6 0x63e1cd835f16a5 0x228a0d8c13b10fd)) (q (w 0x3e400f41bd96c2 0x28cc01a41c7875e 0x7cc17241ff83fe 0xbca107c37103ee) (w 0xf1210ac3630386 0xcc33783990782 0x64595841b0c9a 0xf440e786da84b3)))))) (q (q (q (q (q (w 0xb1e1ed866e8583 0x26ea169cdfb1151 0x19fa1a7cb53093a 0x347411481f303ee) (w 0x26d434d85490572 0x1dac07286450c86 0x5921aac0cb16d6 0x19bc32683c11772)) (q (w 0x1e641aa80830d2a 0x159427d82d30c96 0x216444e80cb116e 0xe7c204416586c6) (w 0x1ac1be436f9086 0x152414c82b70572 0x191432189b50d36 0x5d464942998196))) (q (q (w 0xa6407f803305a6 0x59443f83550106 0x90445b808d0aca 0x216444e80cb06de) (w 0x5ac048837a82cb 0x11a427c84050812 0x9040b2800b06e2 0x216444e80cb06de)) (q (w 0x7820b2c08d116e 0x68c703804b195a 0x1534049859b0f06 0x643978b2b089e) (w 0x109a14cc85304de 0x9e448b87ad023a 0xa64065840905a7 0x37b43c14299865a)))) (q (q (q (w 0x11451a81e30126 0xe240508a3f0eb6 0x6ee0dd8092808b 0x3dc14c8a4d089e) (w 0x24c12c80fe8533 0x11a441286270106 0xd8c429884b0836 0x13ec0b282990272)) (q (w 0x189c02280fe84b3 0xa6442988470836 0x13ec14c82590272 0x297458a404582ca) (w 0x138a12cc26f0d36 0x12ea14cc26f0d36 0xadc52e84f904ee 0x1594412829906e2))) (q (q (w 0x964137869b1416 0x213214cc04502ca 0xe1c1c6817511e2 0x1e9422c8035065e) (w 0xbbc425882d0112 0x26a01ac083027e 0x101413c87fd00d6 0x131401a82b714ba)) (q (w 0x3fc01980050532 0x1a6c313825908d2 0x101c022826f0836 0x129201ac165011a) (w 0x214c17186010a9a 0x9bc3a5872f109e 0x64595841b1812 0x134c54b40458016))))) (q (q (q (q (w 0x7c13b81e5012e 0xdc415b88971126 0x4d402280cb018e 0x2cac005808d0aca) (w 0x282c20a86290032 0x13ec01a826f0d36 0x344a022c24102ca 0x7dc1b8413f8066)) (q (w 0x40404b82a90262 0x106c313800b027e 0x1ffc427869b1416 0x7cc1b8425984de) (w 0xada12cc84b04b2 0x293412c80cb05a6 0x59407b832d008a 0x13ec01a826f0d36))) (q (q (w 0xb8c1cc8092808b 0xcc00c8b2b104a 0x96620d862701fe 0x214c12c813f108d) (w 0x2c20d862701fe 0x13ec01a80450272 0x1bbc0a68218808b 0x20b449986b11b0a)) (q (w 0x4fe04684fb10a6 0x101427c80910625 0x9dc58a883908d2 0x4fc1b882b714ba) (w 0x189c3118a0b008a 0x9bc20d80190d36 0x2340b280350016 0xef40fc8b12806b)))) (q (q (q (w 0xcb448b84270b0e 0x1cbc42a885310b2 0x129c160404584de 0xc943d5806d0646) (w 0x189c07f80050c9a 0x211a0b2c4690836 0x3fc04181650712 0x106c313804508d2)) (q (w 0x2164429884b10aa 0x23401a84fb0ffe 0x245c2134045880e 0x102413c87ad08be) (w 0x59609c80cb113a 0x11d44904045808a 0x86619283af01f2 0x1e0c2b8831d0635))) (q (q (w 0x7cc0fb81f917ce 0x161c57583bd0126 0x3dc1968219149a 0x282c425884f0e5e) (w 0x866137869b10b2 0x1e9450d811d0f89 0x7e410a4299971a 0x161c57583bd0126)) (q (w 0x24404b8299108e 0x132410c846901fe 0x2164429884b10aa 0x1cbc37c800b0ffe) (w 0x59420d862704de 0x13ec02284190e46 0x10cc06b4045806a 0x13a206bc4a317c6))))))))) (q (q (q (q (q (q (q (q (w 0x32c52f4165808a 0x8fc41a4215962a 0x4ac035800505e6 0x101407f8aaf073e) (w 0x2b410a81f508d2 0x101c0b282b7174a 0x1a6c1ab841b0c4e 0x596022803504de)) (q (w 0x4fe42c8a0b027d 0x1ac441a84670999 0x2c09f8519042a 0x189c311835702ca) (w 0x9bc20d80190d36 0x102201ac035008a 0x1160af80a1147e 0x25c24b82230dd1))) (q (q (w 0x71c00f831d00d2 0x9bc3ae869b08f2 0x4ec423413f817e 0x2fc022800b027e) (w 0x1ffc427808d006a 0xbe2022c4fb10a6 0xf6c59e84310276 0x9647008846827f)) (q (w 0x4fc005803310a6 0x106c31380ff0106 0x17c257416588d2 0x161c2a683bd0972) (w 0x59442a8917109a 0x3fc041813f1af2 0x1cbc313804508d2 0xd4046826f0836)))) (q (q (q (w 0x13ec429885901ee 0xddc1a181c0808b 0xcfc1e9405f8c76 0xdca09fc7db0986) (w 0x28409f8917045a 0xf6c0af871706b6 0x25c02f413f817e 0x21fc14e82e301f2)) (q (w 0x22fc408841b0d9e 0xd2c17841659152 0x74447d8b01063e 0x92424b8033093a) (w 0x11e42b281650672 0x106c31380c7017e 0x5964548811116e 0x2a0407c81d105e1))) (q (q (w 0x1be443f829d09de 0x106c604862704de 0x22a445f8811116e 0x1cc43a383c10276) (w 0x2fc23c81650a26 0x596060813f0016 0x125c18e81c70361 0x22fc3ed81650982)) (q (w 0x2c05f84791022 0x228a0b2c0c1027e 0x2cac09a801f053a 0x245c43941c18032) (w 0x4c448b889e838f 0x19e410b84b30356 0x70404b80030392 0xdc40b58241026a))))) (q (q (q (q (w 0x102413980191656 0x31c23c813b038e 0x30409f81650016 0x4d400f81bc8007) (w 0x1812098c0191656 0x2a5a0dec5210a3e 0x18a40b5813116aa 0x4c62048265082a)) (q (w 0x7c53184c10a19 0x2cac09a847901ee 0x6a405441c18032 0xb340aa821d0c32) (w 0x20c04b826104ba 0x79404981310382 0x5ac0608479026a 0x1c8c00c8b2b06e2))) (q (q (w 0x9e413982650832 0x1d740de84ed0812 0x4ec1f1413184de 0x59413c80030262) (w 0x30409f800b0812 0x11401a808d09f6 0x5ac0d583028007 0x1be414b82b90452)) (q (w 0x191432189b50d36 0x22dc07e805701ca 0x20c33740e59022 0xf6c120836301ca) (w 0x339c4dd40e58362 0x17ac2e385130b9e 0x26d44fb8297040e 0xd8c337413187b6)))) (q (q (q (w 0x4fc0c8887e827f 0x3f404188a702d2 0x39445481310c8a 0x6f43b940e587b6) (w 0x9cc03581318356 0x101427c816b0eba 0xdc4137840908d2 0x4c2072c24101ca)) (q (w 0x5ac3ae80910452 0x1024234840509f2 0x394005837104de 0x13ec12080450006) (w 0x34a001c035011a 0x116576837900de 0x27d2037c00309d1 0x1e742818513137a))) (q (q (w 0x148a069c40900ca 0x7c019887f0492 0x22fc421809917de 0x106c31384791022) (w 0x1bc20480d30016 0x23401a84fb0006 0xb1417f810681cb 0x3e424a81d10782)) (q (w 0x8e459d8987093a 0x1ff423384db13e6 0x30455980e514ba 0x189c37c869b017e) (w 0x1d740de841b1812 0x1bc069800b04de 0x13ec04680350006 0x9cc0358312806b)))))) (q (q (q (q (q (w 0xe7c20284f908d2 0x1d740de803506de 0xdc4137840902d6 0xe046800300de) (w 0x2a201ac2cf0d39 0x974130821d02aa 0x2514002820e80d7 0x21cc448883709e6)) (q (w 0x1be4268807113e 0x402046c7b90669 0x34e15e803d0082 0x18a442382130a91) (w 0x1ec06684150736 0x41e478884a81cb 0x1be421589b10395 0x2c0b880830162))) (q (q (w 0x276425180ed09fe 0x99c19441318196 0x10240fb81f3012a 0x20d427f837109e6) (w 0x41c0468131100a 0x4fc0988870827f 0xe403780e5020e 0x3961cd884680df)) (q (w 0xc041848b97083d 0x131a098c67d041a 0x9a462b413f8736 0x5a6020850e82cb) (w 0x13ca09fc13f11e1 0x6464258893100a 0x179c0c884bf0925 0x20d444988050006)))) (q (q (q (w 0xe4037813f10e2 0x17a425f848c827f 0x201c44f8891106e 0x1bc01c813f109a) (w 0x17a037c0030bce 0x394478405f8d9e 0x64617e82f8827f 0x3b40d4c9a507ed)) (q (w 0x35a076c39b16a6 0x70609f81b18196 0xc940b982e708ed 0x2154254847f063e) (w 0x1ffc429884701ca 0xbc426f41c7909e 0x24427a8177039e 0x251427b849f000a))) (q (q (w 0x4fc065840d0bd2 0x106c3268c090aca 0xf2400c87411c0a 0x115416f84de82ef) (w 0x2440e7820b05e2 0x251427b849f000a 0x71c065840d0bd2 0x1d044428e0502ee)) (q (w 0xf2420d80191812 0x1603781c10016 0xb24180824d07bd 0x1b9c063827108a6) (w 0x4c409c81f703e6 0x179c1b882b709de 0xc7c1f68893100a 0x159420d86cf0952))))) (q (q (q (q (w 0x1be434d856504aa 0x3024367826f0e5e 0x32020bbc8050836 0x70644682b70a96) (w 0x10e422841c78972 0x71c44c41c98016 0x12a434d843302ee 0x225c066887104de)) (q (w 0xc03780051096 0x253c32b8100800b 0x5de37c8a2d0e0a 0xcc34e83670571) (w 0xae20e5c319059e 0x72c04981ed006a 0x72e4ec800a806b 0xd60028035027d))) (q (q (w 0x4fc06584a301d9 0x152411481ae81db 0x253c31482b70ed6 0x1da40fb81f311da) (w 0x29fc6d08b1d12fa 0x904076887b10ea 0xd60028035027e 0x18240f18585131d)) (q (w 0x1bec47689f70572 0x1a92076cb530e0a 0x152c0d1804b173a 0x4fe2ef827f0bfe) (w 0x1b041ba82dd03cd 0x178c324832b1356 0x314c05441af8202 0x4fc0d780331032)))) (q (q (q (w 0x159444984fd0f16 0x6d404387ac827f 0x1c540bb85c117ae 0x201409f808301f2) (w 0x34c16440879126 0x1c1437c894f145a 0x10cc2328bd70f5a 0x15944498805010e)) (q (w 0x1b3c0c88262810f 0x20c217869505b2 0x15944498897027e 0x21c407684ad0962) (w 0x2f5c0d4891a81a7 0x225c04380d30866 0x3b425684b1019a 0x17a043ce0710e2))) (q (q (w 0xb8c048809701f2 0x2c1ff841b0272 0x24c4258565010e 0x225c4028871089e) (w 0x21e2f3813680bf 0x17c44c88051126 0x1bc00280350006 0x109c09c884c800b)) (q (w 0x3940834005800a 0xd40d881ca806b 0x3414107865a80bf 0x25421986cf0106) (w 0x20d4254841b09e6 0x201444980cd10e2 0x17e002803500be 0x140c01d8b170f9d))))))) (q (q (q (q (q (q (w 0x224441b894b128a 0x1402f884d10e6 0x7b4352400581ee 0x267c45e819a8077) (w 0x200409b405f8a22 0x4e2037c87b10ea 0x4d445581a101f2 0xe5204ac0191656)) (q (w 0xfd40e740d385e2 0x40423480410d52 0x2cd461d82d1007a 0x1e9460b844b10aa) (w 0x1ffc42785150622 0x3942548433063e 0x643a0841b0c4e 0x302459587230392))) (q (q (w 0x24c1f686f90d9e 0x9bc20d80190832 0x394227831f0952 0x3b623c800310a6) (w 0xb1209fc283118d 0x32e42258371190e 0xc440e3880d0f6e 0xe6c2db83350866)) (q (w 0x51c137872f0d36 0x1401c8515182e 0xde20a3c9370006 0x64620d86cf0796) (w 0x6f4069419b812a 0x64402081cf09de 0x1d7437c82e317fe 0x66c20d8c0904de)))) (q (q (q (w 0x2c00c8b2b026a 0xe400280ed028e 0x81c140825c81db 0x20c33783c10b72) (w 0x51e00c874106f2 0x247c09c80c705e5 0x21ec284814707c2 0x21e428a81c3182e)) (q (w 0x1449b8801108e 0x153c1d2830a8337 0xb1400b82f105be 0x247c5ba81f70962) (w 0xb3415e862d06e2 0xde407f80970116 0x2004423887510f2 0x5e20d86270032))) (q (q (w 0xbcc1eb83e112f5 0x4e40f980c701f2 0x5c1b8891f16ea 0x1be440088750386) (w 0x3024423887904de 0x2c20a86290836 0x24dc01c80ed0336 0x173c05f86f4802f)) (q (w 0x17342e18495040e 0x2d4c24e8ba281db 0x1be4002801707b6 0x93417840f984de) (w 0x16da0cdc4870122 0x394171801f06ca 0x9bc37c884f10a6 0x2cac09a841b0d9e))))) (q (q (q (q (w 0x66c00f41a98032 0x2d4c19a809505c6 0x6a40c8839b0b6e 0x2cac07c800b026a) (w 0x6437c872f0d9e 0xe423c826f0836 0x1e2204ac005002e 0x20c11389ad05b2)) (q (w 0x126c0af8b3f063a 0x36ea07cc3db01ee 0x2dd443d849d1852 0x25443a8801026e) (w 0xc00285e7002e 0xdc42378b90802f 0x260c0a38033012b 0x113c0498c17114a))) (q (q (w 0xe44518515000a 0x153c1434147802e 0x2c7429983210536 0x305c452898316ba) (w 0x113c04981390182 0x1c8c0a3800b05c6 0x1d7400c84191656 0xe4451851504de)) (q (w 0x227c426800508f2 0x348a09cc01710e6 0xe4412882870456 0x24a0a3c3f3072e) (w 0x2ca40f18db3131a 0x299c58e8605028e 0x1a74350892713ee 0x229458586730d36)))) (q (q (q (w 0x213423c85e700be 0x2bda0a3c873113e 0xecc5d184d5066e 0x6461ed89bd11be) (w 0x67412b804b03b5 0x7e40f9866f0f1a 0x18144be876903c6 0x17ac07685cf093a)) (q (w 0x6442898b0b1052 0x1f041ed889f0482 0x1c468e40ed909a 0x3b40498a7901f2) (w 0x1c60a3887301ee 0xa140358a610919 0x24c31f87af0f1a 0x113c36780830116))) (q (q (w 0x1c4005841b003e 0x21cc09c81471146 0x179c00b8807113e 0x5e00284790006) (w 0xc3a022c04508d1 0xe4c0e783cd071e 0x5a421c8bff103a 0xb8c04c8bef0d62)) (q (w 0x214c423882d0842 0x1be407b884f0ffe 0x106c604862704de 0x1c645782da80d7) (w 0x1d7404c81bd0341 0x2ffc21e408b84de 0xb8c27781a105e2 0x22c41e88390842)))))) (q (q (q (q (q (w 0x9bc37c80f7026a 0x64595841b1812 0x7e40be873c81db 0x83c15e80fe81ef) (w 0x3e620d862702d2 0x10a40198cd70e4d 0x166209cc517064e 0x29020a3c3b314c2)) (q (w 0x1f0c2bf87050182 0x127400a835d16a6 0x16141d940159062 0x125c06e87c30916) (w 0x4e40a38333002a 0x2c403d80f70f02 0x5628b882d1062 0x2d4c18484ad0001))) (q (q (w 0x5dc00689970b1a 0x10c01d81ed1282 0x41404f4001880e 0x545ee8c17069a) (w 0x2c403d80010126 0x142f388310ffa 0x600180170a56 0x2d4c3e2849d1851)) (q (w 0x145c13786f90922 0x14ec63f8408801b 0xccc70740158852 0x5421980ab0762) (w 0x16d42dc85cf0782 0x1d0413786f90426 0x5628b85070032 0x3600a800d108d)))) (q (q (q (w 0x215425c83090ab5 0x12b4098871b182e 0x13bc0b28b530126 0x213c54680e5089e) (w 0x1a6c29584790bce 0x1b3c137872f0df2 0xc002800d0836 0x234230400d8002)) (q (w 0x71c03840158aca 0xe6c137869b089e 0x4b423d880c8077 0x10cc01d40438252) (w 0x3400ac0150b6e 0x71a006c0030002 0x1ea4133846505ee 0x2dd41b882b7095a))) (q (q (w 0x211c40081a708c2 0x9bc34d800d10ea 0xfba000c0030002 0x6fc03d81a109de) (w 0x20c441c882d0ffa 0x106c367826f0df2 0x11452d82f0801b 0x1ffc24884ef06e2)) (q (w 0x26413786f9109e 0xf9c093808a8077 0xdac00c86230076 0x1c17940458132) (w 0xf9c22780c7123e 0x1ac402288471002 0x189c311800d17de 0x4005841b0032))))) (q (q (q (q (w 0x600b800508f2 0x1f0c24e8c29107d 0x1ec2488b75038e 0x9bc34d88310162) (w 0xfb451e82ec808b 0x12e461488548117 0x1f1424e808b0a9e 0x39424884ef16a6)) (q (w 0x179c4278853151a 0x114203826f0df2 0x1a6c0e38460811b 0x27e2db843304de) (w 0x5602280150119 0x2365ba853106e1 0x21d4423880108c2 0x1cbc022801510f2))) (q (q (w 0x247c179401584de 0x20040038d67018e 0x3b41f38bef0d62 0x54005806b001a) (w 0x106c00c86270c46 0x5c00280030002 0x137424e89c68003 0x17740098b3f017e)) (q (w 0x1e24041853b0d7e 0x4e3ce83db114e 0x2cfc04480bf1235 0x10cc23280ab0f4a) (w 0x1941ed80e50026 0x10c19a820e8027 0x1cbc3138169064e 0x14441ed826f0836)))) (q (q (q (w 0x1e74288801300de 0x5c00285e700ca 0x2a009c0030002 0x4a4280400d801a) (w 0x10401d8335041e 0x9bc397809906f2 0x2dd452d83d68077 0x21d4400840906e2)) (q (w 0x106c37c8c090076 0x3404c83dd04de 0x1423c80130016 0x1940064013802e) (w 0x59c0938150801b 0x60c42480cc8077 0x31c01d824e8083 0xd4201dc2131ab2))) (q (q (w 0x11629582d508ae 0xc742dc84451639 0x2af45c88ba70526 0x105a035c0bf107a) (w 0x69458e83cf0962 0x2d42dc852d07d6 0x188c3ae82130a12 0x106439180190e82)) (q (w 0x32c4498805018e 0x9bc39785871792 0x22606b889680df 0x188c1bc8cf7049d) (w 0x6a428e40b58032 0x2d4c0c7849d1096 0x1ffc42788470b6e 0x106c367826f0df2)))))))) (q (q (q (q (q (q (w 0xf245cd40c1817e 0x212c3478782818f 0xb8c19a834481bb 0x10e421a839b16a6) (w 0x3b66fe89b681cb 0x3de1a780e50015 0x1e0c3e283a91229 0x1dec273878a820b)) (q (w 0x27e41db85f2824f 0x212096c2130ba2 0x294c1098d590106 0x1d045958415183e) (w 0x121444e40858032 0x554049413190b2 0x51e0d180928273 0x24a0a8c1970125))) (q (q (w 0x784049415583b2 0x5a60cf809282cf 0x24a0adc15b0125 0x754049404f809e) (w 0x5f60e9809282ef 0x24a02cc0590125 0x12c049405b80b6 0x55e0ab80928097)) (q (w 0x24a0c7c1fb0125 0x2bec0494191832a 0x65e4758092832b 0x24a0cdc80f0125) (w 0x2a14049419d9392 0x6864a88092833f 0x24a0d1cb790125 0x290c04941a5944e)))) (q (q (q (w 0x6a64c78092834f 0x24a0d7c99b0125 0x32fc04941b19bba 0x6fe60b8092836b) (w 0x24a0e4ce070125 0x110c04941cb8ea2 0x7562f6809283a7 0x24a0eccccd0125)) (q (w 0x252404941db8eaa 0x79645a809283c3 0x24a0f3c9dd0125 0x89404941f5944a) (w 0x8366a3809283f7 0x24a107c1c31315 0x24ac04942159426 0x8660e188ca842f))) (q (q (w 0x24a112cb450125 0x1cd4049407580ea 0x8a61748092844f 0xa22115c9cf0125) (w 0x9d404941c38386 0x2ce0598092845b 0x24a0b0c1610125 0x77404942398d5a)) (q (w 0x8fe511809283bb 0x24a078c0f10125 0x7f4049425192d6 0x956323809283fb) (w 0x24a12cca3b0125 0x2a7c04940d581aa 0x9c6396809284c7 0x24a067c0cf0125))))) (q (q (q (q (w 0x12640494205840a 0x15602a809284eb 0x24a0bdc17b0125 0xe8c04942878766) (w 0x2d605a80928513 0x24a09fc13f0125 0x291404942938a4e 0xa6617a8092852f)) (q (w 0x2a029c0530125 0x90407d40938ebe 0x24e4226429b8006 0x45419d429d86a6) (w 0xaf649c87a48553 0xaa2160c18512e9 0x9bc34d85350482 0x7e408d429b8536))) (q (q (w 0x94e12984088237 0xc52154c1f90bb1 0x3241e4881d0012 0x924077884b0872) (w 0x2fbc04c80bf0066 0x213c3f1884d0d62 0x253c13786f90ffe 0x3be0058363082a)) (q (w 0xb26290851b0b69 0xb3613581170f49 0x212c1d483a1008d 0xcc05f8249020e) (w 0x91c0a6837908d2 0xd8c42987ff0aca 0x209c2a58cf0808f 0x10ac16c83c10a6e)))) (q (q (q (w 0x307c1278083085e 0xb3e00c8b2b082a 0x7fc5f183e505d9 0x212c1d283a1032e) (w 0x2fc124810701ba 0x9141bc84690066 0x1e942328047059e 0x101c23e826504d6)) (q (w 0x179c3f1800101de 0x106c4d2884d109e 0x1f12023c8530536 0x454082407780ee) (w 0x102413587a5021e 0xb6a023c84d008e 0x159400c87410592 0x113c02380ef8426))) (q (q (w 0x5fa023c29b0c1a 0xe1c304828b063a 0x128c1c683a517a6 0x212c0ef88f117c6) (w 0x19343ff813b01ba 0x5943ae841b134a 0x2a082c26f0d36 0x30401a86b1069e)) (q (w 0x189c4d28105108e 0x11c42687e30836 0x41600485368183 0x247c2ed82f30b3a) (w 0x2cac1bc839f120e 0x1d740de83710032 0x9bc34d82b704ce 0x7fe21b87ec82ff)))))) (q (q (q (q (w 0x90c122821102fe 0x5ac1338a970256 0x4ec1b882b7037a 0x11c2f3856506c6) (w 0x9bc3ae869b0182 0x5fe14d84150c52 0xbcc2ce810510f1 0x2cac48f85db09e6)) (q (w 0x1d740de83710032 0x1a6c15b837904ce 0x914121812b04de 0x18a41338a970422) (w 0xadc1b8816b082a 0x9bc3ae81bd0d36 0xd3c1eb800a820b 0x1fb43f38c8716ea))) (q (q (w 0x2a5c0958245020a 0xadc0de816b04ce 0x1be434d856506e2 0x1054314826f0eba) (w 0x1fb2082c41b1812 0x846002812b81da 0xa6c2f3817f020a 0x183422780c1008e)) (q (w 0x2fc05740478536 0x90412c80468183 0xd601a884c808f 0x212a023c44f008d) (w 0x7a063c84d018e 0x10ec216401f8132 0x1fb2082c7f90fda 0x13ec023417f885a)))) (q (q (q (w 0x6e08d801a8487 0x72206cc0d902c5 0x1d0421141638a22 0x16644d942458032) (w 0xccc56585fc8493 0x2fc53d42498492 0x1d0410984470b72 0x43f142598032)) (q (w 0x15e412c428b909a 0xa1a12cc507030a 0x1f12143c599089e 0x211c145849101b2) (w 0x15fc09d8259109a 0xa1c19982cb0492 0x84c071828a81b3 0x125c00c87410b72))) (w 0x15d41ae86530782 0x11c06c83b914de 0xa1c19982490a0e 0x1b3))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8265069188807417143327),(1,16644522015),(2,1008926177124368415),(5,1753174),(6,4543802031221723890191223409262623),(8,123709487775768),(9,8523404681632524541983),(10,41376886877677680649830562206285979745),(11,1008919578712399903),(12,420),(13,8301872590119284195383),(15,282281462117727569247950094367),(19,14161666199),(21,1058472920454709362),(22,481938492549890065),(24,16644841654),(26,1008926177124368442),(27,8265127749902600339612),(28,1892535),(29,51509917566327511716527200114661572614),(30,1841990941372784663),(31,8265123217158330621968),(32,1585386929427062872),(33,1916963),(34,9187518998432672448654),(35,129208052826167),(37,9731956782),(38,842273747042017394),(39,87420906364974),(40,297137951883780514666198204450),(41,8523382166934332252206),(42,129207314407470),(43,30788406165526),(44,13892706350),(45,113810124955694),(47,9187537021628080119922),(49,2332729673507765141262236760924182),(50,986406528108871734),(51,12215115830),(53,4237645265776174848451023481030303853744406555),(54,50032745373715),(55,38884340726760936948367092358509223963),(56,8633594198731293909038),(57,13355924644558925160495),(58,1035941726299537454),(59,837756945758035996),(60,777456569993672701235324846086),(61,927841585306673206),(62,73752592536779443454320793),(66,318540188954993883128265057253411095240734),(67,1121458986559504418),(68,69521278376587316397596698),(69,297135836005476897066070900791),(70,13577285580041919143970),(71,247604632505755320172889235479),(73,12766110732555360362522),(74,78073043968103),(77,25993897523210070901538822),(79,616528899871219005380069122103),(84,12081004712),(85,136903762043084),(87,450413291332935706),(88,119309226369078),(89,74961887160647514367918126),(90,6493501639416145502230),(91,1035927981263011886),(92,15385638519639512858650),(94,7416487435122425118868),(96,698112924333654045),(98,1058448727105191982),(99,67707889516568129596637242),(102,981897974974726225),(103,8671005642625155178542),(104,113808983597131),(105,67792960517181004277531823269826805791),(106,87421711728686),(107,968327252305764378),(108,71032657030095070412300343),(110,12987489714874536960058),(114,61151628041262602118884343343112446031),(116,8634058098081557733406),(117,129204428611630),(118,8265123243000947548190),(119,1058409138310537262),(120,1049437680767713326),(123,4103816289602295071928419933927379875192840271),(124,123616354760227384870584351),(125,136351656951838),(126,157232243359766),(127,157232243359758),(128,157232243326990),(129,856757880895007686586643243027),(130,9150593966942630633502),(131,981886979858366522),(132,136903761952921),(133,579421832738645061460455710750),(141,1013412181410529329),(143,284758551490926703669661655066),(147,7708172398803540567055427149717520),(149,1008926177124139038),(150,7627102180298314910977776543006775),(151,2312459644814482867913825909596194),(152,7708172398804647650946117236842525),(154,1612415116274950179),(155,540494634628710434),(156,100616656707630),(157,1794255),(158,1013396787844857884),(159,9187316318854703898670),(161,842273747646120104),(162,544757697290793402271590973580),(163,15771983918),(164,15033565280),(165,1121514516997619865),(167,33070466696544729332003798370196563796307902529560),(168,129204227498030),(169,102816619053134),(170,96768433111086),(171,127004935774254),(172,981871589849833502),(173,127005875298350),(174,6899906535768945041562),(175,986406526230118514),(176,1116995521522630702),(177,129208119345198),(178,21475287081),(179,93469629595694),(180,12550758446),(182,517973337956999210),(183,1612345298024603689),(184,193520556802128),(185,960673812940915499691307376719),(186,8302003222002040750194),(187,94019452526638),(188,86446866914381592246206495),(189,833264898251276334),(190,97317987409966),(191,9150593966942630641694),(192,8523413693780991352947),(193,193520556769360),(195,1277980),(198,1342104577880981547),(199,97318390079534),(200,11611234350),(201,842268247806033966),(202,93469830922286),(203,1058459725644046382),(204,193520556769297),(205,842273196212117550),(206,96768433020974),(207,101716235460654),(208,1058448727910498350),(209,11812519982),(210,932332544376094766),(211,1040432130646196270),(212,129758144102446),(214,7342497225312352008643822783447046),(215,1044962122311065646),(216,9150625516330956423214),(217,98967926169768),(218,103366643630126),(219,544983387358879758),(221,15772278830),(222,3113061),(223,129207784661038),(224,1441288784452608105),(225,579423646275164624718456545322),(226,136901614207129),(227,1441288784452608080),(228,15772434478),(229,103366643654702),(230,8080516178031825715357),(231,224852409729030),(232,15090724729618878947342),(233,1121523315976249390),(234,1058470169864003630),(235,792727002435403815),(236,1058449279075696686),(237,1058448728715903022),(238,571983915489767939386496106526),(239,113809185431598),(240,129207784562734),(242,8486322025807008301102),(243,120409074057262),(244,1392782),(245,1747451636638908488),(247,103916399558813),(248,68312352552513622515048562),(250,113809856536622),(253,824257699667869742),(254,98967925956654),(255,123159933337630),(256,1558296054712647754),(257,8633567165039774171176),(258,56221802917642936028913710),(260,102816149545006),(261,1837523629186318408),(262,1040432681274720302),(263,91282164170820652770910246),(264,1008926177124368542),(266,8670902060382340440110),(267,113810863341614),(268,1179695),(269,74961924229784845293609006),(270,100617462112370),(271,102816485367922),(272,102816619585650),(273,213857293451270),(274,8486434619096227373102),(275,12550660142),(276,113811266027566),(277,129207784398894),(278,69823841746828046554710062),(279,1117021362931523642),(280,1058459723429658766),(281,1040432129304018990),(282,14563418192),(283,616564265231618840321659682931),(284,9150517408498549981230),(285,876636),(286,202317320953873),(287,87421510402094),(289,136355213951031),(290,65893319880273495245643831),(293,1657391190238683153),(294,1012735900393213761052850970642),(296,7932816107056704970798),(297,136354542829727),(298,113811266052142),(303,175932464824350),(305,91269868142638),(311,413),(312,8671005645374336647214),(314,9187518980837264793646),(317,21475827737),(318,614054529363309102598229131288),(320,185),(324,716150961068163088),(325,8265069188810302971962),(326,1116994424628740273),(327,119305132630072),(329,4198949039716212438172966907404294),(331,1040443126634889262),(332,1040449725315604526),(333,16644522039),(334,1020137552634874387813379022906),(335,842273747780321437),(337,1540278906820018198),(340,1117016413317300273),(342,103916332548273),(343,23576673127328011427905551),(344,517972787932479526),(346,1117021362931564599),(349,113648177664763682817474590),(350,837756945757831184),(351,517972787999858726),(352,932332537328812075),(353,247617327739620395210714185762),(354,1837523630058872904),(355,8486488680436113522802),(356,203417369485362),(358,8301872590115056328759),(362,127008090284239),(363,1121523315238363340),(370,2028387053914156230609479691001862),(373,284757040333823350210204196942),(376,15052993577442018517068),(377,23575750736072334194630662),(379,30226724537062931430776866),(381,14021155919491226230882),(387,932353985658077230),(390,129208053096635),(395,12322888955435275247623),(399,6510313552),(401,1558295504352788506),(410,202316918300751),(414,8523377664983972364403),(416,12214992950),(428,8265069173417005817886),(429,990912328974418034),(431,454633859523945114543345161980447652306971),(438,60152110579100131778234574048766517263),(440,48),(441,118207701319704),(444,2080555022),(447,32438814588954),(448,177),(450,6937153602761295863205643621220374),(462,7627032830268672713271571842261071),(469,752164366870962246),(474,297137347494792792734781767714),(477,123159329751184),(481,981902929555538035),(485,12322861938235893014542),(492,120410819158130),(493,120410953375858),(496,517972787932028935),(499,93695994163116321102151711),(504,1013428126947156118),(508,842268248410013742),(509,1121523314097201198),(511,569518308734706944349917405206),(512,8121114731),(513,1121524412602171542),(516,56),(517,1121520566727778418),(520,569518312424578215683681878046),(521,8523413693231168675886),(522,432),(524,416),(525,428),(526,424),(527,827043686533867342118183862342),(530,794715),(531,8265123232001669980187),(543,37222805977165799085346668970703962143),(546,986399379404070995),(548,228704928890959),(551,47),(554,1035941170838773848),(556,968391028141899890),(557,856720401538786439463030382670),(558,856722517306436607618574630943),(561,123707272380444),(563,123707273224246),(564,2080587798),(566,12765628834200219279389),(567,9529860139),(568,9150593984538038681654),(569,57494912166266088324436146942078345242),(575,481935193277063238),(577,12349530278),(580,7018003432872599576237763172302874),(583,1053965466161004640),(584,6510207005),(592,1053942376416821302),(596,6510280784),(601,3959832618),(603,13208337187768711716937),(604,7181500496),(615,1040445321497026616),(616,9150593969143264510010),(620,12618009843415447429145),(624,579423646275164632418259566618),(629,15385386260885707923482),(631,193520556695629),(632,63778184716336),(633,30226060341671992343388182),(635,53332421484570),(636,3959767066),(637,2031847),(639,63225878470682),(641,32439284260893),(645,66527366414392),(648,129208120270962),(649,15705358563),(650,15436898419),(651,15705333875),(657,1117021362931048503),(658,70730425570698803507068954),(660,126456051998822),(662,1630361895557357613),(663,123324010890775817366544477),(676,1414180314733232159),(688,1049465171444301974),(704,66527433523256),(713,9150625516333104226419),(715,15906717868),(716,15906472108),(717,202317119479825),(720,10201727000),(721,12148154512),(726,1842031078177906722),(731,6510280783),(734,134705409581170),(736,124808731189362),(737,134155586912370),(738,134155586650226),(739,134154512908402),(749,36271980932531419846418466),(750,136905641074802),(754,136355885252788),(764,9150512881256066441231),(765,136904835522726),(773,96768432914478),(777,1035945575932575886),(783,15089887040847405711394),(784,118211393167510),(787,3514655),(788,3547451),(794,436899196600451098),(795,96768164479022),(798,1013393482733314071),(806,3514715),(814,83572547788824),(818,3186987),(819,127005875372078),(821,3350827),(822,26391433527334),(823,1035946125889749142),(824,1008923974476701785),(825,21476729015),(831,32040223802814887383883816),(837,1585320401255915597),(844,128652524994609),(856,1288077325875011610),(860,8265136754352538648718),(863,616567892599378012461369319538),(867,1117015863091470423),(870,287),(871,3514703),(875,124259646742642),(878,1612355193965133894),(885,124259109585010),(891,481935743771099215),(896,123313975794438577060413468),(903,202324166148144),(905,10552181678238582693913),(911,1017928977057505394),(912,2974017),(913,3416427),(914,123159127916625),(926,3375152),(927,1117021357562339383),(928,3449203),(929,517964540790104090),(932,7248412720),(934,12765664862997775466522),(941,458800),(976,1017933926738862194),(977,8265123215508995792923),(989,837770147146154099),(1019,1121520564580032626),(1025,8671010163818981802098),(1044,1099002568590942322),(1045,199018785882147),(1086,1121511768487010418),(1088,7261716727097430492021553269260367),(1090,1666451723256750181),(1107,986407080079573106),(1118,1121520564311597170),(1124,8486484176836486152307),(1133,8301998703555718029335),(1137,1117019166458323040),(1142,3547457),(1143,8486511163792654278743),(1144,6510305360),(1148,1414228696466153519),(1149,884828),(1151,842273747041992818),(1152,3383599),(1153,8154429267762761384050),(1155,8486484160886587252763),(1156,111229809408600771780157470),(1160,1058473471284396146),(1162,6510215197),(1166,50031738830877),(1167,17),(1168,463919145969901590),(1171,3383611),(1172,711647912471961630),(1175,3481959),(1176,1053928081825964123),(1185,70730646661362233630933022),(1191,3547423),(1193,777516413888008653463013933100),(1200,101167352135703),(1206,103915862720668),(1207,103915862761628),(1208,932341891298746414),(1211,58830382293040),(1212,134704335896755),(1214,7248511024),(1215,968374535870169230),(1216,6789226027888662675487),(1217,8634112177563386011744),(1220,1630431714076123171),(1224,2621617),(1225,13577857567431432994846),(1226,103367400792108542871592982),(1232,53332421509168),(1234,3514721),(1237,3481935),(1240,3383643),(1242,3416379),(1244,123157852938333),(1265,819742001720664094),(1266,12214255646),(1269,1040455773099507878),(1270,111230326025557510051192849),(1273,9150593984536427307062),(1275,3416445),(1288,7342811701981790002521733363228768),(1293,481935193209544730),(1294,2891824),(1295,1693419988063158328),(1304,3416411),(1310,450585),(1322,1116992773749678110),(1326,21475827767),(1331,3481969),(1333,123159933321309),(1334,70730646877534465519370282),(1336,123159598211216),(1342,1117015867252736089),(1343,981897974974750798),(1349,13208413755560050876454),(1357,1116979576859156510),(1360,1116979579207491614),(1368,9150553435097082044446),(1370,968374535332282392),(1372,529893348768790964247219265566),(1374,8634112154473641828406),(1378,10604380190),(1380,8265118744350733107257),(1381,15772434587),(1385,15772434575),(1386,12322906976431257542670),(1387,128653464543262),(1388,108203325485547936780312655),(1389,103366643761295),(1394,7896134288640320413774),(1400,7600878292671192621082),(1402,3481963),(1407,13355960682153647882282),(1413,128657893728352),(1416,53332421574704),(1422,25502244956),(1425,9150296712869919252510),(1429,3449191),(1433,128108541313191),(1434,8634112156672665083962),(1437,66526963753040),(1439,120410617782426),(1443,114363102126230),(1448,104576326557677776622018591),(1449,193520556802127),(1454,109416420787301503696896074),(1456,1035951616198672408),(1458,113648177664750485791768606),(1466,794716),(1469,119311374598343),(1470,11812429870),(1472,10671480878),(1477,93468153200689),(1480,63229100089386),(1485,53332421525578),(1486,11409670193),(1489,14765744338),(1491,199018786078794),(1502,1693419987324829721),(1508,1657384043413250121),(1513,208928684867637),(1515,193520556769359),(1518,1121523315976626377),(1527,1288077325875011598),(1540,3514711),(1548,1612398074918617126),(1551,3547447),(1571,136355885252797),(1578,118211594469399),(1583,172634801659954),(1595,1121523315976560841),(1597,1657383493724545103),(1603,1842027226665984034),(1606,1058472916629209118),(1636,102816485294234),(1643,124807925784691),(1647,1288079523287638030),(1657,13208386729564038815782),(1658,100615380738087),(1666,8043744286519219970071),(1671,1117021365884239977),(1678,2621487),(1686,111613048217770),(1689,58830382399567),(1697,129207784317098),(1700,13960339627),(1709,1121521114201645228),(1718,8265123242997524987979),(1726,1008905284121591904),(1738,1950125162796302374),(1744,128656685768782),(1745,1053962166686457949),(1757,927827291655610446),(1760,1711496515086417998),(1768,1040455771018895529),(1789,2031713),(1790,927828391167139870),(1792,8671005662968670707854),(1798,126458200187035),(1801,856725236946700783730016108570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2460170 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe0c1c581df077d 0x173c2ff855d0a76 0x141c08481c5048a 0xc7426c857b0f4a) (w 0x213442580c70792 0x36420d8c0901de 0x11c16b800b0b32 0x3bc01a40c78486)) (q (w 0x31e06380d9006b 0x1e0c06e81f91439 0x5643f64109909a 0x65c077810882b3) (w 0x36401a80d9018e 0x10fc3f14035889e 0x63c0cb897105ae 0x14ac120884b0212))) (q (q (w 0x5441b18243008e 0x113c077813b006a 0xa2c03b8370806b 0x1de42688470922) (w 0x1b141058301083d 0x1dc22780ee818f 0xd6121860d006a 0x1de166811b0eb5)) (q (w 0x58a06cc51103c1 0xd62278047006a 0x2c219854d0109 0x1f8c52a810502fe) (w 0x90400187f90fe6 0x62457f4047806a 0x184c172803b063a 0x1ac41f38033000e)))) (q (q (q (w 0x307c4a7809917de 0x2c20c8723082a 0x643a082130592 0x3be5e482c2810b) (w 0x16e419083e90e01 0x260c5ae88fb01f2 0x140c4038b0b10e6 0x10643918241002a)) (q (w 0x1d0410982c908f2 0x22a00ac0350032 0x2dd42db84ef0a9e 0x1fcc3f687e71212) (w 0x1cbc37c8407002a 0xb2402385e704de 0xa2c00c87410426 0x13cc4394015806a))) (q (q (w 0xb240008099100e 0x3e600c87410426 0x1fb43f38dfd013d 0x1c400a800b01f2) (w 0x4ec14582130592 0x11c01a80190e82 0x2e9c0ef80d0802b 0x215442680dd020e)) (q (w 0x1c8c13786f9166a 0x11e00a80350832 0x1be01a806f09fd 0x1bc044c9070111) (w 0x27e2a4889080df 0x59404f806f0109 0x9bc34d80710086 0x5401a84150c52))))) (q (q (q (q (w 0x540ff80470426 0x2da00ac0150422 0x2e443c18185009e 0x214c42a884d047a) (w 0xd4137872f0482 0x14a445f4047802a 0x21605f84fe80df 0x27e2dc831d0889)) (q (w 0x148c037812d0569 0x307c137874b0482 0xd400c8741082a 0x2dd42ea80ee80df) (w 0x14242da852d0b0e 0xb2420c87230e5e 0x59400c87410426 0xed2068c26f0d36))) (q (q (w 0x99c63d80dd83e6 0x102422a88790e7a 0x9bc397804301a2 0x4ec03785e700e2) (w 0x23ea037c047006a 0x2c2c4c18b5d013e 0x643a0808500de 0x84c01a84190e46)) (q (w 0x317c112406f808e 0x5420a86290482 0x2dd2042c0470426 0x9bc397823d007e) (w 0xd40378071002a 0x2140388a11008e 0x1064391804700de 0x18340014015806a)))) (q (q (q (w 0x5403b87e3007f 0x9ac2818b60808f 0x2a6a037c4090fe6 0x14242da860d0006) (w 0x1bc10980190e82 0x11c01a8071002a 0x1be48f8792808f 0x46408b8a3d0b41)) (q (w 0x562278047002a 0x2fbc35880070075 0x1e92003c3e70132 0xa2c0c080450e26) (w 0x253c00a85170fc6 0xee4268035082a 0x2b240ef81990ef1 0xb540c080450866))) (q (q (w 0x4ec425404597ba 0xec005809900c6 0x2134145836318ee 0xd43ff852b0a2e) (w 0xfc00a87e30006 0xc24162403b8fc6 0x13cc0f9808e808f 0x4c403887300a2)) (q (w 0x1d0410982c9002a 0x3745eb40138032 0x1f743f383711212 0x5429580130fda) (w 0xd4137872f0df2 0x4e134826704da 0xdc425981df08dd 0x114005800704be)))))) (q (q (q (q (q (w 0x1a6c28b82410026 0x307c4a7826f0df2 0xd40388213082a 0x13ec295840904d6) (w 0x13ec30680150076 0x9ac15e4007802a 0x1cbc4268409047a 0xd442a800704de)) (q (w 0x8fa009c00700ee 0xee12884ff017e 0xa2412783cb0f19 0x182c0a08033009e) (w 0x78c0fc818502aa 0x105460f83710966 0x2c109841b0d9e 0x1e00980070076))) (q (q (w 0x54003860d09f5 0xa743f14007889e 0x2134001885909a2 0x6c3f1401384de) (w 0x4a00ac00310b2 0x4e42787ff010e 0x90401a8855002a 0xd442a80130c1a)) (q (w 0x1f2009c241000e 0x1774261846b07b2 0xb8429b401580a6 0x80c2ce88bb029a) (w 0x4dc256867f00f2 0x10c5ba81f30bb6 0x6459584150c52 0x99c3ae81bd06e2)))) (q (q (q (w 0x9bc34d82b704d2 0x1c009829b0bce 0x31c6d0401b806a 0x1edc3ca84a9002a) (w 0x12c42cf8da30fae 0x4dc25a84ad0946 0x2dd448f85db190e 0x1b3c1b885e70086)) (q (w 0x9bc3ae81bd0836 0x1c51e840904ce 0x123c00d829b006a 0xa6c2f38035000e) (w 0x1efc09b4015889e 0x140c08e87d70fa2 0x179c00a8013000e 0x4da009c0350536))) (q (q (w 0x6e3fa87dd0fde 0x6f43db879f026d 0x1d74009803b947a 0xa6c2f3801b04de) (w 0xea009c035000e 0x5408b826f0eba 0x1c14d85e7006a 0x37ec3f640078026)) (q (w 0x109441a40138006 0xdc200ac007106e 0xd60c3891d08de 0x2134071889101aa) (w 0x19c10a81a51bf6 0xee003801300b6 0x1602022c00700cd 0x1ebc05182790ce2))))) (q (q (q (q (w 0x2242028c10f01aa 0x238c028813b006a 0x1146fd884d1152 0x20d201ac01300b6) (w 0x2c4f982eb0276 0x86c2c98839106e 0xd8c003803b0a2e 0x77201dc0350a56)) (q (w 0x2cec267892904ca 0x1fe43f682990016 0xc01a803b0fc2 0x146022803b800e) (w 0x269414a81831099 0xae434d86a3124e 0x168c0bd820d040e 0x78c53e838d00c2))) (q (q (w 0x28c04e81851a92 0x56c11981a70c6e 0xd401d805b00a2 0x1ac0b7811e806b) (w 0x1ff43f080150812 0x1d7455e883f1072 0x1c416883d04de 0x1c8c00c87411656)) (q (w 0x1c03381bb0832 0xe1c0f1870e8077 0xc743c181df0c16 0x2e445d3823d030a) (w 0x214c4268b350b0e 0x1c8c137872f10aa 0x368c5ba40518832 0x224031c09500a7)))) (q (q (q (w 0x228c04a88a480cf 0x1640dd813b00ce 0x4ec031889680cf 0x184c18e8b5d16a2) (w 0x1064391841b0c9a 0x19c00581bb00a2 0x1ae34c837080c7 0x161c5ba81bd0a5d)) (q (w 0x10c0e8806f00d6 0x253c137875d0e5e 0xcc0ef8149082a 0x6ec033800b00c6) (w 0x1fb404687f48087 0x10c3f987dd0fde 0x10e0dd826f0e5e 0x2fc1b882c109f1))) (q (q (w 0x8a2031c05b12fe 0x18c309802f0702 0x10c0dd805b00a2 0x194700403b8076) (w 0x1284003803b002a 0x1c01d80350bce 0x540ef8340802b 0xb43c14015800e)) (q (w 0x7ea016c1e303fa 0xb4425404384aa 0x17fa016c855109a 0x9842158b3312f2) (w 0x52c14280a108ca 0x226411e878a80a3 0xd1c182848880c7 0x2684278897d163a))))))) (q (q (q (q (q (q (w 0x128c06586351622 0x26c44fb8a6700c6 0xae434d869d0d42 0xdca033c15906c6) (w 0x129c1058057007a 0xe9c13282850692 0x1e344c0874912fa 0x227c4488b0b084e)) (q (w 0x5640168067100e 0x22f402181e303fa 0xec0dd85130276 0x4da016c015006a) (w 0x20ac137875d037a 0x123c02984190e46 0x4ec0168613063a 0xd401d85e70376))) (q (q (w 0x144092402d80b2 0x25fc06a862103ea 0x51201ec05b0146 0x171c09285dd0996) (w 0x59c013809d04ae 0xcc40d282ad03fa 0x3834021802f0046 0x144c45e803d0c26)) (q (w 0x16c00a813b0376 0x5601a803b005a 0xb5409d843f1069 0xd8c00380b10fc2) (w 0x812011c0150a56 0x18dc0c88d4900c2 0x164016c15b034e 0x114011c0150046)))) (q (q (q (w 0x54011805b005a 0x3642f384a08047 0x1c01a80150046 0x16f405d86be805b) (w 0x87405480f103a6 0x6440538285041a 0xa6411981a7004e 0xd40118015005a)) (q (w 0xab407a402380b2 0x168c35c812500fe 0x3524010806114e2 0x98c0b38637052e) (w 0x56c011805b04ea 0x5601a8015005a 0xfc00a40218c1a 0x2b12011c00713ca))) (q (q (w 0x50416c830703be 0x14245958cf30a66 0x1fd43f980190a9a 0x18340dd80030ff2) (w 0x45c0a74027802a 0xdc40b5827304f2 0x61c11784090262 0x19343ae8b2b0e46)) (q (w 0x9bc00c84190c52 0x4ec01084150836 0x5400380270226 0x48456240218376) (w 0x5400184091542 0x2d1a013c0150c1a 0x25c2016c0a302ea 0xb4309802f0702))))) (q (q (q (q (w 0x8c010802700b6 0x14146a44021802a 0x56c013805b02ce 0x113c01080150046) (w 0x1f840008836802b 0x254a000c015000e 0x7cc063861f0cd6 0x26d41f684b103ee)) (q (w 0xc7c1b888f11356 0xe6c20e84190952 0x1f743f787e70fda 0x159400a828b002e) (w 0x3400240218002 0x5400387e1106e 0x26ac37c80f6800b 0x107413785b714ce))) (q (q (w 0x543f384790aca 0x1fb40768c8d0fe6 0x840028015002e 0x16b4023400d889e) (w 0x1fbc3ee85b70972 0x2b5c69987490736 0x1fb43f3839b0fea 0x400a800d002e)) (q (w 0x1400a80168003 0x179c00d40058002 0x400680050026 0x1647888348003) (w 0x8da006c0450001 0x28c25484330502 0x28c6fd813f0ac2 0x1eea009c00d0002)))) (q (q (q (w 0x4051801302b6 0x3043e44013801a 0x21d4027811112fe 0x4c1cd87251002) (w 0x4e0068001002a 0x5e572810f1b75 0x3943ea810f11dd 0xc7c00b88f1122a)) (q (w 0x9bc39786f90952 0x36ea010c41b0d9e 0xe6c3928b750222 0x82011c001002a) (w 0x9bc34d80230ce6 0x4c0058001002a 0x8fa013c00d0aca 0xb646480a301c6))) (q (q (w 0x542548017063d 0x5e00980010046 0x844bb85ad0589 0x16dc5a983350872) (w 0x2cac00b839b026a 0x9bc00c86f90e5e 0x145c009800b0826 0x340008015004e)) (q (w 0x1eec0ad802c8027 0x1c41b80150146 0x1b1c5de87ae802f 0x27b4471878d022a) (w 0x1c41b86731152 0x1d2c397869b10e6 0x400b800b04de 0x1e32013c013002a)))))) (q (q (q (q (q (w 0xdc40f181f901d6 0x248421981c0805b 0x14cc0a087bb0106 0x228c17189830562) (w 0x9bc34d801510e6 0x1c41b80191656 0x145c209402f914a 0x2c013802d005e)) (q (w 0x1c0098837002e 0x4e2278001002a 0x28c45380230469 0x5e0008013001a) (w 0x8c18f80d514d5 0x400680a3002e 0x8421981c6802f 0x9bc011869b0952))) (q (q (w 0x5c6fd80150016 0x2e0411940218002 0x1afc5bd83fa8047 0x17042de81b301e2) (w 0x6446ad820d043a 0x27ac5c081a3034e 0x37ec010815b0046 0x400a8017001a)) (q (w 0x28c163400d8026 0x36227800c802f 0x8605180e302bd 0x9e0248acb0219) (w 0x144402f81f11005 0x45413d87ae805f 0x299c47689ed0f1a 0x21cc454841d082a)))) (q (q (q (w 0xb44524035802a 0x179c403889f026e 0x40068013006a 0x1c842b7402d889e) (w 0x78c0c28b0b0572 0x68c4528507034e 0x28c40189eb1702 0x400a815b0046)) (q (w 0x4c003800d106e 0x1e8c1bf4023805a 0x22940c581c30222 0x7b405180210056) (w 0x4bc67a866c8043 0x201c02f88a50316 0x83a015c52b106e 0x2442013c873004e))) (q (q (w 0x240401381410806 0x7b428882b90d36 0xae43908072804f 0x224401388a503da) (w 0x21cc42680130056 0x40038837002a 0x3401181ed005a 0x23e412d40278c1e)) (q (w 0x1a6c1328141124e 0x7b468e812f0cda 0x9c01788a50316 0x14ac01180210c1e) (w 0x20dc4268807005a 0x1c0008013001a 0x360188001802a 0x1eea009c515037d))))) (q (q (q (q (w 0x4c3fa82bf0282 0xc3f987f90a9a 0x4845914021801a 0x84464800b0822) (w 0x15342cd877d0002 0x9bc39787e70ff2 0x8600180150fe6 0x2c55a827916c9)) (q (w 0x1fe400987f515b2 0x1fcc137874b0fce 0x3420e892f0006 0x2ad2009c021002a) (w 0x20c009838504f6 0x106c34d8c090042 0xc00a87f904de 0xaa41b8400d801a))) (q (q (w 0xdc413d865c8027 0x9bc34d8001022e 0x46400680010026 0x1e0a006c00d0002) (w 0x216442388530496 0x247c3c34013802a 0x18340064021802a 0xfc3f9400d8002)) (q (w 0x48413d80108047 0x142a008c41511da 0x4843fc8aa11646 0x166c3be80110016) (w 0x1f9c20e854d14ce 0x5400080030ff2 0x9e30680008023 0x8c000860d0021)))) (q (q (q (w 0x5c03240118002 0x1e6200ac015000e 0x45c3bc4017923e 0x15341ce859b0882) (w 0x299c3a58c09002e 0x1074137841b0042 0x15408c800b0a26 0x4008800d002a)) (q (w 0x44000811900de 0x2e2a006c0010c1a 0x78c07581471702 0x464009401586e2) (w 0xae40fc81268027 0x105431488ed00d6 0x106c326826f0eba 0x107453380130232))) (q (q (w 0x44089800d002a 0x42006c0270002 0x3410c80010232 0x1c01c87e08003) (w 0x2001c0010006 0x9c00180450072 0x2001c2910003 0x1454115400780ea)) (q (w 0xe040aa400d8002 0x4e18680008023 0x287a00acb91117d 0x20fc4618d0f0e7e) (w 0x5b200bc26f0e96 0x2010c8a31616 0x5a400040238336 0x8601088a4804f)))))))) (q (q (q (q (q (q (q (w 0x2015c21f0001 0x37c000402d81ce 0xc60708000805f 0x201ac0db0001) (w 0xa9400040398542 0xf615380008077 0x201fc0030319 0xaac00040438442)) (q (w 0x11e38f8000808b 0x2024c7f70001 0xfe4000404f8342 0x14e0a1800080a3) (w 0x202ac15d0001 0x21f400040579a5a 0x17e14f800080b7 0x2030c2090001))) (q (q (w 0x6d400040658326 0x1be0e5800080cf 0x2038c8ff0001 0x764000407383aa) (w 0x1de0ed800080eb 0x203cc1cd0001 0x54c000407d83de 0x2160f3800080ff)) (q (w 0x2043c9b90001 0x89c000408995b6 0x23e1168000811b 0x204ac0b30001) (w 0x584000409d9992 0x28611c8000813f 0x2026c04d0001 0x31400040a384e2)))) (q (q (q (w 0x60bc8000814f 0x2a2001c0030359 0x27402880b1832a 0x3fc01981e880a3) (w 0x8c05f8415129e 0x2ee1ac87ec8167 0x4ec011802f0166 0xcc0eb40b3804e)) (q (w 0x179436b8ba28183 0x3163d0882907b6 0xd6c59f80f3006d 0x102c01683db0076) (w 0x2cc0098513018a 0x297404a4037804e 0x2ea062c26f0d36 0x31405f802f0d62))) (q (q (w 0x2c20a8471129e 0x2fbc060824e8177 0x128460f894f0132 0xf410389910036) (w 0x2bc3e1401b8bce 0xd62057c7fd1072 0x2fc01780af0d62 0x9bc34d800b0036)) (q (w 0x21ca00dc415129e 0x1fb44518807003e 0x2c23c801b106e 0x9c09d80370176) (w 0xa3a00dc0b30026 0x20c04d842f04f2 0xdb407f837900d2 0x504007888305b2))))) (q (q (q (q (w 0x260c5458ad90dba 0x201c43988a511c6 0x37ec3f688a91146 0x10744a7892f15ea) (w 0x212007c241082a 0x4ec007801f8086 0x120a007c0130036 0x1e1a017c2830272)) (q (w 0x7e403081870922 0x1e401d81b90572 0x1a6c01780530276 0x214013802d04de) (w 0xbea007c01b001e 0x10743ae8af5005a 0x3c452898304de 0x3e00d801f0026))) (q (q (w 0x12009c33510e9 0x2204438400580f6 0x13dc17881988037 0x25c3fe82f3039e) (w 0x1ac407f8d050122 0x10544a7800b01fa 0x1d04442826f0df2 0x26241af40198032)) (q (w 0x1be41cd85b716a6 0x2bd420d86cf04de 0x9bc3978013083a 0x3fc01980b6803f) (w 0xfa01bc415129e 0x2f240d581eb0cca 0x2e442c38977095a 0x225c44c84ef16a6)))) (q (q (q (w 0x1cbc37c88711126 0x3684536403f84de 0x7c6e040698736 0x9bc3ae85150392) (w 0xaba03cc0d70946 0x32410082a306d2 0x11cc1e4809917de 0x1a409480790016)) (q (w 0xfc47884a30752 0x144a78c090c9a 0x3b40e484150836 0xc2425b40698a2a) (w 0x225c2778b530116 0x107449786f910e2 0x1ee137872f0026 0x1c9405f804b014d))) (q (q (w 0x10403d88f101ae 0x724283826f0df2 0x1c00285e7080e 0x2020c60f001e) (w 0x14020800b0d9a 0x29a020c007001e 0x3f408080bf0066 0x161c5e4808a80f7)) (q (w 0x22642db8b5309de 0x1be42f38871112e 0x9bc3978013080e 0x128c1cd8dc0810b) (w 0x9bc3ae808511e2 0x22e1ff8870810b 0x1d7400f84a31b81 0x1ac404c808b04de)))))) (q (q (q (q (q (w 0x10544a780850016 0x1a40768041000a 0x16307800f000e 0x2b241238c19085d) (w 0x1ec15b800b0106 0x23b44a7892f0002 0x7242838415083a 0x1445187ed106e)) (q (w 0x2c7424080fe8003 0x2d740c280b70066 0x179c09b88a50042 0x201c44f87ed0c1e) (w 0x1d744a788a51122 0x105420e8af504de 0x6002800f0002 0xe2c0b382d90755))) (q (q (w 0x2e440ef831d030a 0x22642848063174e 0xbdc1b84005912e 0xe1c18e8b9b078e) (w 0xc7c5e981df071a 0x20344578da300d6 0x143ae841511da 0x9bc397841d15ea)) (q (w 0xa4a00fc5150392 0xb641f080c30f7e 0x17c158837908d2 0x97401381410106) (w 0x2a4029827f0906 0xbc02e81df00ca 0x14251823a8043 0x9bc397841d15ea)))) (q (q (q (w 0x1600f85150392 0x120a00fc1df00c9 0x6440bb80a904fe 0x3c0024041805e) (w 0x22940108148800b 0x143f688a31122 0x183c28a81c9001e 0x40c12640058002)) (q (w 0x1a2c171899501a6 0x226443d888b0736 0x10544a7880d1176 0x193460486cf0df2) (w 0x9bc39780130836 0x3b403c803e8043 0x17653f8dc080a7 0x1b44c480090445))) (q (q (w 0x11fc5a98ad502e6 0x1741cd85b7064a 0x1d743678af50026 0x8401f86f90e5e) (w 0x9bc20d841d00a6 0x724002800f01da 0xc5c00140098a2a 0x1b3c57a83250a12)) (q (w 0x21cc20d806d083a 0x228c44888a51ada 0x72400280090fda 0x2e72001c00f0a2a) (w 0x3fc15c80058066 0x23b44a784eb0fd6 0x29ac5a987050df6 0x1dc0268187017e))))) (q (q (q (q (w 0x26021807f028e 0x2fc53580b90891 0xf040138071009a 0x3c0048513008e) (w 0x26000800300fe 0x191415c800519bd 0x61c05f84eb0d3a 0x10c0a38077009a)) (q (w 0x1c404386f6800b 0x11c6be83c10322 0x1428988a50092 0x3c00487ed1122) (w 0x183c001807f005e 0x2d92000c08d0002 0x4cc0f2400393c6 0x125c26082b312de))) (q (q (w 0xf404e80510052 0x16000802700ce 0x52004cc470b89 0x3e0c280170802) (w 0x9c04a8401002d 0x30c231400d801a 0xde407f8bef1a0a 0x315420d86270016)) (q (w 0xb2c17c80fb016a 0x119c00381a90b32 0xec10380cf12da 0x7242e080a70066) (w 0x4013803d000a 0x4740524013801a 0x6dc07d40158cde 0x85c23380150016)))) (q (q (q (w 0x1704009817d12de 0x405380330392 0x9c01d803d012a 0x11b4418400d801a) (w 0x20d4233883f0f86 0x1c0008a5d0027 0x106c326826f0d36 0x254002800d01f6)) (q (w 0x51c0074005804e 0x14546a1819c801b 0x1fcc2a68992801f 0x78c137872f006e) (w 0x3c05f80a1033a 0x17e200ac005001a 0x3fc31e812114ba 0x210c200883e802f))) (q (q (w 0x2fc0008469002e 0x106c313826f0d36 0x14006800f002a 0x3400187f8801b) (w 0x11a2001c26f0e96 0x360058af111b6 0x28a007c02d0009 0xe200ac005004a)) (q (w 0xa3430540098012 0x47404082f9017a 0xfc422c80090056 0x20c01980130c7a) (w 0x189c000846901fe 0x1405f841b0c9a 0x144c003800f004e 0xaea009c003002a))))))) (q (q (q (q (q (w 0xc8c1e085c30b9e 0x4c3f387eb01d2 0x106c32685130006 0x2fc007826f0e96) (w 0xe0038015000a 0x1fac55c8a1b0279 0x1fcc3fc87f50fce 0x540078003001a)) (q (w 0x400280bf000e 0x1fcc08587e68007 0x1e3068000800b 0xe000860d0005) (w 0x183400182530001 0xc9449840038002 0x2b4a006c7430e9a 0xc05380710a2a))) (q (q (w 0xe045be400f828e 0x10043ca400f801e 0x4e056812104fa 0x7e400984010f6d) (w 0x9dc13c827303e6 0x1c404a840906e2 0x3c1208001004e 0x6000860d0006)) (q (w 0x3fc5624013805a 0x78c305803303be 0x2fc20d862706e2 0x1200ac0270002) (w 0x258423440059562 0x23b415b8265000a 0x5400080bf082a 0x16001800f0026)))) (q (q (q (w 0x222a009ca9b1285 0x6c22d800d1436 0xb401a81871192 0x193405f84690106) (w 0x420e892f0836 0x141038013002a 0x1bac0044005801e 0x144c00180050086)) (q (w 0xe0038027001e 0x2002c0270079 0xd02000c0030062 0x1410384151b2a) (w 0x1440308141013e 0x9c01d81b902aa 0x2a40ab80108007 0x8c002802b0006))) (q (q (w 0x286a001c0270002 0x20c441a87c30186 0x1d0a002c7e1107e 0xe2a003c7eb0956) (w 0x22402b821719ae 0x94118400980e6 0xa006c19d0372 0xe1c08027033a)) (q (w 0x3e0d88dd10ccd 0x3c28b81470021 0x46000800302b6 0x440218027011d) (w 0xe0008003001e 0x3e19e81810149 0x1ef2008c6b108b9 0x22003c011000e))))) (q (q (q (q (w 0x260118027001a 0x1d0c3f580191121 0x1934003800b14d6 0x3c005841b0c4e) (w 0xd401680090a2e 0x8c05f800106c6 0x1ef42558e12800f 0x335c1e140098fd6)) (q (w 0x20c07f8033009e 0x2fc20d84690c4e 0x28c40498d04801b 0x4ac20c8469001a) (w 0x183453581c9017e 0xc7c06b80cc801b 0x2fc3068a6b0a4a 0x193400486b10016))) (q (q (w 0x2fc002841b0c4e 0x1c0168035001a 0x2c2002c0030046 0xd82003c01f03be) (w 0x17fc5bd80ab1206 0xfec2af819f0b7a 0x11403e859703a6 0xeec00e80290076)) (q (w 0xf402c860d0096 0x12c091800100a2 0x1440b180030c1a 0x260028001004e) (w 0x1ba005c0250161 0x1c0058123008a 0x9c00480030c1a 0x138450e8170800f)))) (q (q (q (w 0x63c392802d010e 0x2c0ce80bf03c6 0x40b180030c1a 0x1400380270012) (w 0x2e434e82b8800f 0xb45be808703c6 0x16c05f83c10c1a 0x58c00180070012)) (q (w 0x25ba002c001000a 0x1e03b807500aa 0x1c28b85fb035d 0x104038802f02aa) (w 0x56c241827f02f6 0x9400280010006 0xc241827f02f6 0x234000800502b6))) (w 0x89e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h80 h95 h96 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2460170 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3993,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2160 98),(R u62 Z3194 62)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4114,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1428,Z2285,Z3574⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1801 34),(R u128 Z2478 128),Z3762⟩,⟨(R u82 Z1012 82),Z1997,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4026,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1274,Z2198,Z3331⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,(R (R Z1495 u95 95) u125 125),Z2331,Z3617⟩,⟨(R u80 Z821 80),Z1855,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z1064,(R u56 Z2025 56),(R u56 Z2878 56),Z3922⟩⟩,⟨⟨⟨Z318,Z4047,Z318,Z318⟩,Z1341,Z2233,Z3458⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,(R u34 (R u1 Z1666 1) 34),Z2359,Z3665⟩,⟨Z917,Z1905,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨Z1126,Z2064,Z2958,Z3943⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4085,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3506⟩,⟨(R u69 Z658 69),Z1756,(R u63 Z2396 63),Z3719⟩,⟨(R (R Z967 u67 67) u81 81),Z1955,(R Z2696 u120 120),Z3875⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3001,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4002,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,Z2171,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1440,(R Z2300 u61 61),Z3579⟩,⟨(R u80 Z755 80),(R u34 Z1813 34),Z2499,Z3773⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),(R u56 Z2757 56),Z3907⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4031,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3339⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4139,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1532,(R u62 Z2337 62),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1875 u5 5),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨Z1076,(R u56 Z2031 56),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3928⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4054,(R u69 Z328 69),(R u69 Z328 69)⟩,(R (R Z1363 u31 31) u59 59),Z2240,Z3464⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z2370,Z3682⟩,⟨Z935,(R u34 Z1916 34),(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨Z1135,Z2076,(R Z2962 u123 123),Z3949⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1399 32),Z2262,Z3524⟩,⟨Z671,Z1768,(R u63 Z2402 63),Z3733⟩,⟨(R u18 Z974 18),Z1962,Z2710,Z3879⟩,⟨(R u56 Z1189 56),(R u34 Z2122 34),Z3085,Z3970⟩⟩⟩,⟨⟨⟨⟨Z146,Z4013,Z146,Z146⟩,Z1247,Z2177,Z3317⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨(R u80 Z805 80),(R u98 Z1828 98),Z2525,Z3787⟩,⟨(R Z1048 u5 5),(R u56 Z2014 56),(R u56 Z2769 56),Z3911⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4038,(R u69 Z244 69),(R u69 Z244 69)⟩,(R Z1311 u30 30),(R (R Z2222 u111 111) u123 123),Z3385⟩,⟨⟨(R Z586 u16 16),Z4144,(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R Z1550 u96 96) u126 126),(R u62 Z2343 62),Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),(R u69 Z1882 69),Z2604,Z3827⟩,⟨(R u18 Z1089 18),Z2042,Z2922,Z3932⟩⟩,⟨⟨⟨Z335,Z4058,Z335,Z335⟩,Z1369,Z2245,Z3489⟩,⟨(R Z640 u5 5),(R u98 Z1739 98),(R Z2379 u126 126),Z3688⟩,⟨Z940,(R u98 Z1932 98),(R u56 Z2654 56),Z3861⟩,⟨(R (R Z1155 u31 31) u55 55),Z2088,(R u62 Z2966 62),Z3953⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1406 32),Z2269,Z3540⟩,⟨(R u80 Z701 80),Z1778,(R Z2456 u64 64),Z3745⟩,⟨Z995,Z1973,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u32 Z1196 32),(R u34 Z2132 34),(R (R Z3092 u59 59) u64 64),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4022,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1260,(R Z2191 u59 59),Z3323⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2327 u125 125),Z3613⟩,⟨(R u80 Z812 80),(R u98 Z1839 98),Z2541,Z3793⟩,⟨(R u69 Z1057 69),Z2018,(R (R Z2805 u120 120) u126 126),Z3916⟩⟩,⟨⟨⟨Z308,Z4042,Z308,Z308⟩,(R u82 Z1325 82),Z2228,Z3445⟩,⟨⟨(R u80 Z597 80),Z4150,(R u80 Z597 80),(R u80 Z597 80)⟩,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R u62 Z2349 62),Z3651⟩,⟨(R u82 Z910 82),Z1892,(R (R Z2620 u55 55) u59 59),Z3831⟩,⟨(R u82 Z1113 82),Z2055,(R (R Z2938 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4063,(R u69 Z342 69),(R u69 Z342 69)⟩,(R Z1388 u95 95),Z2253,Z3496⟩,⟨Z648,Z1746,(R u63 Z2388 63),Z3703⟩,⟨Z952,(R u98 Z1943 98),(R u56 Z2665 56),Z3866⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,(R u62 Z2978 62),Z3958⟩⟩,⟨⟨⟨Z472,Z4108,Z472,Z472⟩,(R u32 Z1413 32),Z2276,Z3559⟩,⟨Z735,(R (R Z1795 u67 67) u97 97),(R (R Z2460 u16 16) u64 64),Z3758⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z2745,Z3895⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u98 Z2148 98),(R u128 Z3110 128),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3995,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2163 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1429,Z2287,Z3575⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),(R u128 (R u80 Z2480 80) 128),Z3763⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4027,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1282 u73 73) u81 81),Z2200,Z3333⟩,⟨⟨Z557,Z4135,Z557,Z557⟩,(R (R Z1496 u95 95) u125 125),(R u62 Z2332 62),Z3618⟩,⟨(R (R u80 Z827 80) u96 96),Z1860,(R u98 (R u82 Z2577 82) 98),Z3803⟩,⟨(R u69 Z1065 69),(R u56 Z2027 56),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3923⟩⟩,⟨⟨⟨Z320,Z4048,Z320,Z320⟩,Z1343,Z2235,Z3460⟩,⟨⟨Z622,Z4160,Z622,Z622⟩,(R u34 (R u1 Z1668 1) 34),Z2362,Z3668⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨Z1129,Z2065,(R (R Z2959 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z402,Z4087,Z402,Z402⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3510⟩,⟨(R u69 Z659 69),Z1763,(R u63 Z2398 63),Z3722⟩,⟨(R (R Z969 u67 67) u81 81),Z1958,(R Z2699 u120 120),Z3876⟩,⟨Z1182,(R (R Z2116 u73 73) u97 97),(R Z3016 u126 126),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1239,Z2172,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R Z1441 u96 96),(R Z2302 u61 61),Z3582⟩,⟨Z761,Z1824,Z2511,Z3774⟩,⟨Z1038,(R (R Z2010 u111 111) u119 119),(R u62 Z2762 62),Z3908⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4032,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4141,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1534,(R u62 Z2339 62),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1877 u5 5),Z2594,Z3809⟩,⟨(R u18 Z1077 18),Z2033,Z2912,Z3929⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4055,(R u69 Z329 69),(R u69 Z329 69)⟩,(R (R Z1364 u31 31) u59 59),Z2241,Z3465⟩,⟨Z634,(R u98 Z1735 98),(R Z2376 u126 126),Z3683⟩,⟨Z936,(R u34 Z1917 34),Z2647,Z3858⟩,⟨(R (R Z1151 u31 31) u55 55),Z2077,(R Z2963 u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1400 32),Z2265,Z3525⟩,⟨(R (R Z694 u16 16) u30 30),Z1769,Z2404,Z3735⟩,⟨(R u18 Z981 18),Z1963,Z2719,Z3880⟩,⟨(R u32 Z1190 32),(R u34 Z2125 34),Z3086,Z3971⟩⟩⟩,⟨⟨⟨⟨Z158,Z4017,Z158,Z158⟩,Z1248,Z2179,Z3318⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,Z1464,(R Z2324 u111 111),Z3594⟩,⟨(R u80 Z807 80),(R u98 Z1829 98),(R (R Z2537 u81 81) u97 97),Z3789⟩,⟨Z1051,Z2015,Z2789,Z3912⟩⟩,⟨⟨⟨Z300,Z4039,Z300,Z300⟩,(R u82 Z1316 82),Z2223,Z3417⟩,⟨⟨(R Z588 u16 16),Z4147,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1552 u96 96) u126 126),Z2344,Z3641⟩,⟨(R u82 Z906 82),Z1886,(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R u82 Z1103 82),Z2044,(R (R Z2933 u59 59) u61 61),Z3933⟩⟩,⟨⟨⟨Z336,Z4059,Z336,Z336⟩,Z1370,Z2247,Z3491⟩,⟨(R Z643 u5 5),(R u98 Z1740 98),(R Z2380 u126 126),Z3691⟩,⟨Z941,(R u98 Z1936 98),Z2655,Z3862⟩,⟨Z1161,Z2089,(R u62 Z2971 62),Z3954⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1407 32),Z2272,Z3542⟩,⟨(R u80 Z713 80),Z1780,(R Z2457 u16 16),Z3749⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u34 Z2134 34),(R (R Z3093 u59 59) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4023,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1262,(R Z2193 u59 59),Z3325⟩,⟨⟨Z536,Z4130,Z536,Z536⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨(R u80 Z814 80),(R u98 Z1841 98),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z1058,(R u56 Z2019 56),(R u56 Z2871 56),Z3918⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,(R u82 Z1329 82),Z2229,Z3446⟩,⟨⟨(R u80 Z598 80),Z4153,(R u80 Z598 80),(R u80 Z598 80)⟩,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2351,Z3654⟩,⟨(R u82 Z912 82),(R u69 Z1893 69),Z2623,Z3832⟩,⟨(R u82 Z1115 82),(R Z2061 u120 120),Z2946,Z3938⟩⟩,⟨⟨⟨Z346,Z4079,Z346,Z346⟩,(R (R Z1389 u95 95) u123 123),Z2254,Z3498⟩,⟨(R u69 Z652 69),Z1751,(R u63 Z2390 63),Z3706⟩,⟨Z961,(R u98 Z1944 98),Z2671,Z3868⟩,⟨(R Z1178 u119 119),Z2102,Z2989,Z3959⟩⟩,⟨⟨⟨(R Z483 u2 2),Z4109,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1414,Z2277,Z3560⟩,⟨(R (R Z745 u16 16) u31 31),(R (R Z1796 u67 67) u97 97),(R u80 Z2474 80),Z3759⟩,⟨(R u82 Z1007 82),Z1985,(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨Z1211,(R u98 Z2151 98),(R u128 Z3115 128),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1234 u96 96) u120 120),Z2166,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z513,Z4116,Z513,Z513⟩,Z1430,(R Z2297 u61 61),Z3577⟩,⟨(R u80 Z751 80),(R u34 Z1810 34),(R u128 (R u80 Z2481 80) 128),Z3764⟩,⟨Z1023,(R Z2006 u111 111),Z2753,Z3904⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4028,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1285 u73 73) u81 81),Z2205,Z3335⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4136,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R Z1497 u95 95) u125 125),Z2333,Z3619⟩,⟨(R (R u80 Z829 80) u96 96),Z1866,(R u98 (R u82 Z2583 82) 98),Z3805⟩,⟨(R u69 Z1069 69),(R u56 Z2028 56),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3924⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4051,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1344,Z2236,Z3462⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,(R u34 (R u1 Z1669 1) 34),Z2364,Z3670⟩,⟨Z924,(R u34 Z1910 34),(R Z2644 u123 123),Z3848⟩,⟨Z1130,Z2067,(R (R Z2960 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1394,Z2259,Z3517⟩,⟨Z660,Z1764,(R u63 Z2399 63),Z3725⟩,⟨Z970,Z1959,Z2700,Z3877⟩,⟨(R u32 Z1184 32),Z2117,(R Z3017 u126 126),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1241,Z2174,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z522,Z4121,Z522,Z522⟩,(R Z1442 u96 96),Z2307,Z3589⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1826 98),Z2512,Z3784⟩,⟨(R Z1044 u5 5),Z2011,(R u62 (R u56 Z2767 56) 62),Z3909⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4034,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u18 Z1302 18),(R Z2220 u123 123),Z3351⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,(R (R Z1548 u96 96) u126 126),(R u62 Z2341 62),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2597,Z3823⟩,⟨(R u18 Z1083 18),Z2039,Z2920,Z3930⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4056,(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3467⟩,⟨Z637,(R u98 Z1736 98),Z2377,Z3684⟩,⟨Z937,(R u34 Z1918 34),(R u56 Z2652 56),Z3859⟩,⟨(R (R Z1153 u31 31) u55 55),Z2080,(R (R Z2964 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1401 32),Z2266,Z3536⟩,⟨(R (R Z695 u16 16) u30 30),Z1770,Z2435,Z3738⟩,⟨(R u18 Z983 18),Z1965,(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u34 Z2128 34),Z3087,Z3972⟩⟩⟩,⟨⟨⟨⟨Z159,Z4018,Z159,Z159⟩,Z1254,Z2181,Z3319⟩,⟨⟨Z529,Z4126,Z529,Z529⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3595⟩,⟨(R u80 Z808 80),(R u98 Z1836 98),(R (R Z2538 u81 81) u97 97),Z3791⟩,⟨(R u69 Z1052 69),Z2016,(R (R Z2800 u120 120) u126 126),Z3913⟩⟩,⟨⟨⟨Z305,Z4040,Z305,Z305⟩,(R u82 Z1319 82),Z2224,Z3424⟩,⟨⟨(R Z590 u16 16),Z4148,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R u62 Z2345 62),Z3642⟩,⟨(R u82 Z907 82),(R u69 Z1887 69),(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1107 82),Z2046,(R (R Z2934 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4060,(R u69 Z340 69),(R u69 Z340 69)⟩,Z1375,Z2250,Z3493⟩,⟨(R u69 Z646 69),(R u98 Z1742 98),(R Z2381 u126 126),Z3697⟩,⟨Z948,(R u98 Z1937 98),Z2656,Z3863⟩,⟨Z1167,Z2091,(R u62 Z2972 62),Z3955⟩⟩,⟨⟨⟨Z460,Z4106,Z460,Z460⟩,(R u32 Z1411 32),Z2274,Z3543⟩,⟨Z722,Z1789,(R (R Z2458 u16 16) u64 64),Z3752⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z2732,Z3885⟩,⟨(R u32 Z1199 32),(R u34 Z2137 34),(R (R Z3094 u59 59) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4024,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1265,(R Z2195 u59 59),Z3327⟩,⟨⟨Z544,Z4131,Z544,Z544⟩,Z1490,Z2329,Z3615⟩,⟨(R u80 Z816 80),Z1852,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨(R u69 Z1059 69),Z2020,(R u56 Z2872 56),Z3919⟩⟩,⟨⟨⟨Z310,Z4044,Z310,Z310⟩,(R u82 Z1332 82),Z2230,Z3451⟩,⟨⟨Z615,Z4155,Z615,Z615⟩,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z2356,Z3661⟩,⟨(R u82 Z914 82),(R u69 Z1894 69),Z2630,Z3833⟩,⟨(R u82 Z1120 82),(R Z2062 u120 120),Z2947,Z3940⟩⟩,⟨⟨⟨Z353,Z4081,Z353,Z353⟩,(R (R Z1390 u95 95) u123 123),Z2255,Z3500⟩,⟨(R u69 Z653 69),Z1752,(R u63 Z2392 63),Z3716⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1948 98),Z2681,Z3873⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z2994,Z3961⟩⟩,⟨⟨⟨Z498,Z4111,Z498,Z498⟩,Z1418,Z2278,Z3564⟩,⟨(R (R Z747 u16 16) u31 31),Z1799,(R u128 Z2475 128),Z3760⟩,⟨(R u82 Z1009 82),Z1988,(R (R Z2748 u119 119) u125 125),Z3897⟩,⟨Z1214,(R u98 Z2154 98),(R u128 Z3116 128),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z3999,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,Z2170,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,Z1436,(R Z2299 u61 61),Z3578⟩,⟨(R u80 Z752 80),(R u34 Z1811 34),Z2488,Z3765⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),(R u62 (R u56 Z2755 56) 62),Z3906⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4029,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1286 u73 73) u81 81),Z2211,Z3337⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4138,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R Z1499 u95 95) u125 125),(R u62 Z2335 62),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1874 u5 5),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨(R Z1071 u81 81),(R u56 Z2030 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3926⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4053,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1349,Z2239,Z3463⟩,⟨Z630,(R u34 Z1719 34),Z2368,Z3680⟩,⟨Z926,(R u34 Z1911 34),(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨Z1132,Z2070,(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4091,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1395 32),Z2261,Z3521⟩,⟨(R u69 Z664 69),Z1765,(R u63 Z2401 63),Z3726⟩,⟨(R u18 Z972 18),Z1960,Z2706,Z3878⟩,⟨(R u32 Z1187 32),(R u34 Z2119 34),Z3071,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,Z2175,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨⟨Z524,Z4122,Z524,Z524⟩,(R Z1446 u96 96),Z2311,Z3591⟩,⟨(R u80 Z804 80),(R u98 Z1827 98),Z2513,Z3786⟩,⟨(R Z1046 u5 5),Z2013,(R u62 (R u56 Z2768 56) 62),Z3910⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4036,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3384⟩,⟨⟨Z581,Z4143,Z581,Z581⟩,(R (R Z1549 u96 96) u126 126),Z2342,Z3637⟩,⟨(R u18 Z891 18),Z1881,Z2598,Z3826⟩,⟨(R u18 Z1088 18),Z2041,Z2921,Z3931⟩⟩,⟨⟨⟨Z334,Z4057,Z334,Z334⟩,(R (R Z1367 u31 31) u59 59),Z2243,Z3488⟩,⟨(R Z639 u5 5),(R u98 Z1737 98),(R Z2378 u126 126),Z3686⟩,⟨Z938,(R u34 Z1922 34),(R u56 Z2653 56),Z3860⟩,⟨(R (R Z1154 u31 31) u55 55),Z2086,Z2965,Z3952⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1404,Z2268,Z3538⟩,⟨(R u80 Z700 80),Z1777,Z2446,Z3739⟩,⟨(R u18 Z985 18),Z1971,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R u56 Z1192 56),(R u34 Z2131 34),Z3091,Z3973⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z4020,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1259,Z2183,Z3321⟩,⟨⟨Z530,Z4127,Z530,Z530⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3596⟩,⟨(R u80 Z810 80),(R u98 Z1837 98),(R (R Z2539 u81 81) u97 97),Z3792⟩,⟨Z1053,(R u56 Z2017 56),(R (R Z2801 u120 120) u126 126),Z3915⟩⟩,⟨⟨⟨Z307,Z4041,Z307,Z307⟩,(R u82 Z1323 82),Z2226,Z3434⟩,⟨⟨(R u80 Z592 80),Z4149,(R u80 Z592 80),(R u80 Z592 80)⟩,(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R u62 Z2348 62),Z3644⟩,⟨(R u82 Z909 82),(R u69 Z1888 69),(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1109 82),Z2052,(R (R Z2935 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4062,(R u69 Z341 69),(R u69 Z341 69)⟩,Z1381,Z2252,Z3495⟩,⟨Z647,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2385 63),Z3699⟩,⟨Z950,(R u98 Z1942 98),(R u56 Z2664 56),Z3864⟩,⟨(R Z1176 u95 95),Z2093,(R u62 Z2977 62),Z3956⟩⟩,⟨⟨⟨Z471,Z4107,Z471,Z471⟩,(R u32 Z1412 32),Z2275,Z3553⟩,⟨Z724,(R (R Z1794 u67 67) u97 97),(R (R Z2459 u16 16) u64 64),Z3756⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),Z2736,Z3886⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u98 Z2145 98),(R (R Z3096 u59 59) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4025,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1268,(R Z2196 u59 59),Z3328⟩,⟨⟨Z545,Z4133,Z545,Z545⟩,(R Z1494 u95 95),Z2330,Z3616⟩,⟨(R u80 Z818 80),Z1854,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨(R u69 Z1063 69),(R u56 Z2021 56),(R u56 Z2875 56),Z3920⟩⟩,⟨⟨⟨Z317,Z4045,Z317,Z317⟩,(R u82 Z1334 82),Z2231,Z3456⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,(R u34 (R u1 Z1663 1) 34),Z2357,Z3663⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1898 69),Z2636,Z3835⟩,⟨(R u82 Z1121 82),(R Z2063 u120 120),Z2948,Z3941⟩⟩,⟨⟨⟨Z363,Z4083,Z363,Z363⟩,(R Z1391 u123 123),Z2256,Z3505⟩,⟨Z654,Z1754,(R u63 Z2394 63),Z3718⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1949 98),Z2682,Z3874⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2114 u73 73) u97 97),Z2995,Z3963⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z4112,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1424,Z2281,Z3572⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1800 34),(R u128 (R u80 Z2477 80) 128),Z3761⟩,⟨(R u82 Z1011 82),Z1991,(R (R Z2750 u119 119) u125 125),Z3900⟩,⟨(R (R Z1230 u96 96) u120 120),(R u98 Z2157 98),(R Z3121 u123 123),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
