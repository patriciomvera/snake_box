import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107974297) (lf 66528037642343) (lf 3408249)) (node (lf 84628054252200188107210772) (lf 118210990497927) (lf 13577380161131920359472) (lf 133051376877596)) (node (lf 11879653543) (lf 14027432081) (lf 25636634718) (lf 14630469699)) (node (lf 63225610018867) (lf 119311441666201) (lf 3473729) (lf 63225610018867))) (node (node (lf 40133852274697) (lf 103366643826858) (lf 1080992019110232232) (lf 3539327)) (node (lf 1286173) (lf 14564335817) (lf 1099011914909499570) (lf 15436374118)) (node (lf 102816082665643) (lf 118211795902611) (lf 3482023) (lf 126458199326806)) (node (lf 6863008549520194945170) (lf 14698569931) (lf 3490127) (lf 6863008549520194945170))) (node (node (lf 1433735) (lf 1135011022429847708) (lf 62129722712109) (lf 136349106503696)) (node (lf 1466531) (lf 1679437) (lf 139104664576213) (lf 11677769774)) (node (lf 12685025453) (lf 1777877) (lf 3227941) (lf 16241279077)) (node (lf 12416622741) (lf 6376087631) (lf 3342691) (lf 12416622741))) (node (node (lf 1220755) (lf 11953940565911115726914) (lf 1974503) (lf 133051108442136)) (node (lf 56628003266567) (lf 1504253957957607494) (lf 136904835801273) (lf 133053121708086)) (node (lf 3288719401) (lf 14497276114) (lf 3391797) (lf 138554706460786)) (node (lf 12349530278) (lf 958565) (lf 3342701) (lf 12349530278)))) (node (node (node (lf 10872832134) (lf 136901614280857) (lf 66527500754985) (lf 3219847)) (node (lf 101165338624136) (lf 1035941177416278150) (lf 64329148424243) (lf 11678277678)) (node (lf 15637881001) (lf 132505178546321) (lf 8658034801) (lf 16912449603)) (node (lf 63225878470707) (lf 136903762026649) (lf 3178821) (lf 63225878470707))) (node (node (lf 92919001391241) (lf 4094124061) (lf 59930564976683) (lf 10939924496)) (node (lf 1548445) (lf 14564270217) (lf 66528306159701) (lf 16107462768)) (node (lf 3288703019) (lf 133605361344659) (lf 3522823) (lf 136353804124246)) (node (lf 4094074931) (lf 1794205) (lf 3473751) (lf 4094074931))) (node (node (lf 1187857) (lf 4094042145) (lf 68727060930605) (lf 10939990040)) (node (lf 1417379) (lf 7315496973) (lf 1117027414004367540) (lf 133052584837166)) (node (lf 8707709976289488486540) (lf 1761367) (lf 3162407) (lf 131956831289446)) (node (lf 31339772796967) (lf 1859683) (lf 3457383) (lf 31339772796967))) (node (node (lf 14161436819) (lf 14228750536) (lf 1925327) (lf 10940022812)) (node (lf 100616656707719) (lf 1712209) (lf 136904768684216) (lf 113262180548666)) (node (lf 62125695688721) (lf 66526426882133) (lf 3424567) (lf 62125695688721)) (node (lf 31339772813337) (lf 1612345848116297798) (lf 3441009) (lf 31339772813337)))) (node (node (node (lf 4765048839) (lf 33539064487979) (lf 108807751456828358694338600) (lf 3473789)) (node (lf 1286291) (lf 5973286983) (lf 1666395641519685682) (lf 12483584058)) (node (lf 58827026571307) (lf 50033618231379) (lf 3187075) (lf 126457662455886)) (node (lf 92487031319405306755432466) (lf 136903761928345) (lf 3342661) (lf 92487031319405306755432466))) (node (node (lf 900812294652502150) (lf 8389107765) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 2214797329) (lf 50033081294923) (lf 68727597867061) (lf 16912449571)) (node (lf 4094042157) (lf 1744981) (lf 3457297) (lf 128657491050586)) (node (lf 7852204085) (lf 1745053) (lf 3391835) (lf 7852204085))) (node (node (lf 10035389090458612408328) (lf 1441222253529727008) (lf 139104127639725) (lf 10201096216)) (node (lf 1482925) (lf 15906513101) (lf 66528306077753) (lf 12214362166)) (node (lf 166029477404714) (lf 47834326425623) (lf 3195179) (lf 131957099724906)) (node (lf 1396146674501828630) (lf 106994141370980030466244642) (lf 3342697) (lf 1396146674501828630))) (node (node (lf 46732801155093) (lf 56630687899719) (lf 1695919) (lf 10469531676)) (node (lf 127005875298439) (lf 44535523123217) (lf 1711438235534524524) (lf 126456320278586)) (node (lf 7583703057) (lf 66526426865689) (lf 3391803) (lf 7583703057)) (node (lf 8120639543) (lf 15638257891) (lf 3359091) (lf 8120639543)))) (node (node (node (lf 1368199) (lf 172627285393450) (lf 136904835915945) (lf 3408255)) (node (lf 1532051) (lf 14027399367) (lf 134156727894226) (lf 14362632278)) (node (lf 58827026554891) (lf 50033618214931) (lf 3293443) (lf 136353267253326)) (node (lf 102816619585683) (lf 190221820584018) (lf 3359055) (lf 102816619585683))) (node (node (lf 112160656195725) (lf 139100906021045) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 417827) (lf 58829174300683) (lf 112434676557187076642734132) (lf 11677491246)) (node (lf 7315234829) (lf 14564368595) (lf 3522845) (lf 138553095848026)) (node (lf 12685058227) (lf 16980287645) (lf 3318163) (lf 12685058227))) (node (node (lf 3422724115) (lf 581699) (lf 1080994218401956012) (lf 10201374744)) (node (lf 56628003282983) (lf 52232238784583) (lf 13872528070709319761976) (lf 12214640694)) (node (lf 1450159) (lf 12617996333166656798742) (lf 3506479) (lf 133057014022256)) (node (lf 101167352135846) (lf 133056612294818) (lf 3506539) (lf 101167352135846))) (node (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 62129722499121) (lf 10469810204)) (node (lf 3825606697) (lf 14027448521) (lf 16980549869) (lf 136351925076026)) (node (lf 1080961229026328720) (lf 14564384969) (lf 3350935) (lf 1080961229026328720)) (node (lf 8120639541) (lf 127008828350631) (lf 3277173) (lf 8120639541))))) (node (node (node (node (lf 1204359) (lf 136901614297269) (lf 62129454243913) (lf 3424633)) (node (lf 84628054252200188107210760) (lf 127007083520135) (lf 132506789224625) (lf 136349911810076)) (node (lf 12416524455) (lf 132505178579089) (lf 8658067577) (lf 15704342595)) (node (lf 32439150206995) (lf 136903762043033) (lf 3506497) (lf 32439150206995))) (node (node (lf 9740205152083657170950) (lf 1548349) (lf 1117020816129196200) (lf 83572547584016)) (node (lf 1279055281669775380) (lf 15638077641) (lf 133605831098546) (lf 15704342563)) (node (lf 129205167038635) (lf 133605361377491) (lf 3514795) (lf 128657222615126)) (node (lf 8929043885775664726162) (lf 1794261) (lf 3539279) (lf 8929043885775664726162))) (node (node (lf 1695879) (lf 1135011022027194524) (lf 68726792478797) (lf 138548129792016)) (node (lf 1859747) (lf 5436448843) (lf 139104664576181) (lf 126455514972206)) (node (lf 15906250925) (lf 16443449557) (lf 3260709) (lf 16643981413)) (node (lf 16443187381) (lf 6376054863) (lf 3359079) (lf 16443187381))) (node (node (lf 12013707411) (lf 1679561) (lf 1974479) (lf 136349643374616)) (node (lf 56628540137479) (lf 1504253957890457670) (lf 136905574121688) (lf 136351656640566)) (node (lf 62125695688745) (lf 14497276102) (lf 3424565) (lf 138555109113976)) (node (lf 12282380454) (lf 1892455) (lf 3285391) (lf 12282380454)))) (node (node (node (lf 1105927) (lf 833265998702641304) (lf 66528037642313) (lf 3375485)) (node (lf 118757524668552) (lf 1035945575865442438) (lf 63228563054643) (lf 12214255651)) (node (lf 15637749897) (lf 16174948497) (lf 1056889) (lf 117661569302606)) (node (lf 63225610002451) (lf 16711885001) (lf 3195205) (lf 63225610002451))) (node (node (lf 110512261243017) (lf 8389107771) (lf 58830516477995) (lf 95667175669776)) (node (lf 18143888220177) (lf 15638012041) (lf 66528306159669) (lf 16241279011)) (node (lf 4094009387) (lf 1089990970954121427) (lf 3211529) (lf 138552827412566)) (node (lf 3557187605) (lf 16980336845) (lf 3490135) (lf 3557187605))) (node (node (lf 44533509398537) (lf 3825606689) (lf 110016824868412175078228012) (lf 95667712540696)) (node (lf 1482915) (lf 14027432139) (lf 1135041812513849524) (lf 136351119769646)) (node (lf 1433647) (lf 48934106587159) (lf 3211559) (lf 133056342933606)) (node (lf 31339772698647) (lf 63229100089443) (lf 3506535) (lf 31339772698647))) (node (node (lf 15944596496403) (lf 1630279) (lf 1925295) (lf 95667980976156)) (node (lf 127005875314855) (lf 62127843434573) (lf 1121530463204868280) (lf 117660227125306)) (node (lf 7583703085) (lf 48934106603545) (lf 3473719) (lf 7583703085)) (node (lf 66524279136309) (lf 1612345848116297766) (lf 3457393) (lf 66524279136309)))) (node (node (node (lf 9666409167489918369799) (lf 1414163272303001642) (lf 108807751488355205353373736) (lf 3539325)) (node (lf 1532061) (lf 7047028807) (lf 1666395090623021106) (lf 13825064995)) (node (lf 58827831877675) (lf 63227757764691) (lf 3195139) (lf 128656685744206)) (node (lf 102816619602099) (lf 9150562459341049888920) (lf 3162439) (lf 102816619602099))) (node (node (lf 5033517067) (lf 8389107757) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 1297054836503805968) (lf 58829979623499) (lf 66528305913909) (lf 16912769148)) (node (lf 7315267629) (lf 5973385299) (lf 3490065) (lf 131956025983066)) (node (lf 7852236853) (lf 2072781) (lf 3440987) (lf 7852236853))) (node (node (lf 14026940553) (lf 1441222253529661472) (lf 139104396091597) (lf 113259898847256)) (node (lf 98967590600866) (lf 1941709) (lf 13872528070710125199448) (lf 113261912113206)) (node (lf 166029477404710) (lf 52232641372183) (lf 3359023) (lf 133056611369066)) (node (lf 1396146674501730326) (lf 133606435250403) (lf 3359083) (lf 1396146674501730326))) (node (node (lf 954862087519248530) (lf 56630687948871) (lf 1080992568866095278) (lf 113260167282716)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 14020102025498824900668) (lf 128655343566906)) (node (lf 132503030833297) (lf 14564384981) (lf 3506491) (lf 132503030833297)) (node (lf 66524279136297) (lf 128108608643271) (lf 3391859) (lf 66524279136297)))) (node (node (node (lf 1630343) (lf 103916399648939) (lf 136905372803273) (lf 3441023)) (node (lf 1794195) (lf 14564270279) (lf 134156727894194) (lf 14630469667)) (node (lf 58827831861259) (lf 63228026183699) (lf 3326211) (lf 138552290541646)) (node (lf 133603213631667) (lf 190221820584010) (lf 3408207) (lf 133603213631667))) (node (node (lf 1187975) (lf 139100906021037) (lf 1941613) (lf 128652524994576)) (node (lf 811043) (lf 58829979607051) (lf 139104933028083) (lf 113261375242286)) (node (lf 11879686315) (lf 1745107) (lf 3293473) (lf 15435874405)) (node (lf 12148170901) (lf 16980222109) (lf 3514795) (lf 12148170901))) (node (node (lf 3422740499) (lf 614467) (lf 1135037413930401964) (lf 126454038577176)) (node (lf 56628540153895) (lf 12322848423588720623686) (lf 136905641238745) (lf 126456051843126)) (node (lf 1433767) (lf 12617996332616565440534) (lf 3522863) (lf 136355548954736)) (node (lf 101167352135846) (lf 827491) (lf 3539307) (lf 101167352135846))) (node (node (lf 47832446984211) (lf 98531217821732469624815622) (lf 13577380161132188991568) (lf 126454307012636)) (node (lf 7046832169) (lf 16174948559) (lf 16980549821) (lf 138550948364346)) (node (lf 1080961229026295952) (lf 16711885015) (lf 3375425) (lf 1080961229026295952)) (node (lf 8120639529) (lf 15503777959) (lf 3342709) (lf 8120639529))))) (node (node (node (node (lf 1335431) (lf 136901614297257) (lf 62129454243881) (lf 3449251)) (node (lf 119309428007061) (lf 127008023109831) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 12416589993) (lf 16174948553) (lf 8658067569) (lf 16107044931)) (node (lf 63225878454323) (lf 16711885013) (lf 3522881) (lf 63225878454323))) (node (node (lf 84122371432583) (lf 4094124085) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 1279055281669775372) (lf 14027399305) (lf 2007157) (lf 15704809578)) (node (lf 1053937981860438178) (lf 120410953375891) (lf 3547567) (lf 131955757547606)) (node (lf 8929061900174174208146) (lf 1794253) (lf 3408215) (lf 8929061900174174208146))) (node (node (lf 1695919) (lf 4094107697) (lf 68726792478765) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 139104933028053) (lf 128654538260526)) (node (lf 15906349229) (lf 2007253) (lf 3309861) (lf 16912449637)) (node (lf 16443220149) (lf 1777873) (lf 3408231) (lf 16443220149))) (node (node (lf 1466515) (lf 1745097) (lf 1974447) (lf 138548666662936)) (node (lf 88858040197222780681601030) (lf 14027448519) (lf 136905574121656) (lf 138550679928886)) (node (lf 3288719377) (lf 14430126278) (lf 3359031) (lf 3288719377)) (node (lf 1515577) (lf 57731273252903) (lf 3375473) (lf 1515577)))) (node (node (node (lf 2617434119) (lf 1116994424494424216) (lf 66528037642281) (lf 3391869)) (node (lf 118759605084308) (lf 1646665) (lf 1666395641519816786) (lf 12215148598)) (node (lf 1400875) (lf 8855378520966094717072) (lf 1056881) (lf 119860592590926)) (node (lf 63225878437907) (lf 14564270233) (lf 3227973) (lf 63225878437907))) (node (node (lf 756688309946753158) (lf 68723570860061) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 68727329415253) (lf 16241680498)) (node (lf 3020251149) (lf 981902380739747986) (lf 3227913) (lf 14630559834)) (node (lf 7852171315) (lf 16980336797) (lf 3539287) (lf 7852171315))) (node (node (lf 44533509529617) (lf 1441184869865881632) (lf 110016824881924623227781164) (lf 100065759117336)) (node (lf 1417385) (lf 1679563) (lf 1135043461982617780) (lf 138550143057966)) (node (lf 26941189349415) (lf 52232775721031) (lf 3326247) (lf 136354877866086)) (node (lf 30239992635415) (lf 106993846205060452603936802) (lf 3539303) (lf 30239992635415))) (node (node (lf 46732801122323) (lf 47834058006599) (lf 1892559) (lf 100066027552796)) (node (lf 100617059360903) (lf 44535523155985) (lf 2072701) (lf 119859250413626)) (node (lf 3288670225) (lf 66526426882121) (lf 3522871) (lf 3288670225)) (node (lf 3825655849) (lf 1612345848116068390) (lf 3482023) (lf 3825655849)))) (node (node (node (lf 1122439) (lf 172627352576050) (lf 136905372803303) (lf 3359103)) (node (lf 1794205) (lf 5973352521) (lf 134706483585203) (lf 13825761358)) (node (lf 32438747488267) (lf 63228026200147) (lf 3227907) (lf 131955220676686)) (node (lf 133602945179827) (lf 1794139) (lf 3211591) (lf 133602945179827))) (node (node (lf 9887797121271134789642) (lf 8389107741) (lf 15906726115) (lf 119856431841296)) (node (lf 319523) (lf 58829979639883) (lf 68727329169461) (lf 100067235512366)) (node (lf 4094009357) (lf 7852433491) (lf 3522833) (lf 133055537627226)) (node (lf 93091568025198314593337364) (lf 1679517) (lf 3473755) (lf 93091568025198314593337364))) (node (node (lf 936845489248239752) (lf 1441222253261226016) (lf 139104396091565) (lf 117657945423896)) (node (lf 1368103) (lf 1679501) (lf 13872528070710125199416) (lf 117659958689846)) (node (lf 166029410254886) (lf 12617996333166656897094) (lf 3408175) (lf 136355146301546)) (node (lf 1396146124410372118) (lf 128658297348258) (lf 3391851) (lf 1396146124410372118))) (node (node (lf 47830433718291) (lf 47834057990151) (lf 1974385) (lf 117658213859356)) (node (lf 3288670247) (lf 62127843385361) (lf 1711438235534524476) (lf 131953878499386)) (node (lf 132503030800529) (lf 136903762043093) (lf 3522875) (lf 132503030800529)) (node (lf 66524279136281) (lf 15638257863) (lf 3424627) (lf 66524279136281)))) (node (node (node (lf 13356032135) (lf 12685107379) (lf 136905372803241) (lf 3473791)) (node (lf 1794235) (lf 15638012103) (lf 134156727763122) (lf 14631067738)) (node (lf 90067113590792198824411146) (lf 120410953392339) (lf 3350935) (lf 119861129461846)) (node (lf 133602945163411) (lf 1558297154224275530) (lf 3440975) (lf 133602945163411))) (node (node (lf 1433745) (lf 139100905906333) (lf 68727060930667) (lf 131951059927056)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 136905641320661) (lf 117659421818926)) (node (lf 12684992683) (lf 16443416787) (lf 3178789) (lf 15704342629)) (node (lf 16443154611) (lf 1135026967093543068) (lf 3162467) (lf 16443154611))) (node (node (lf 5570224147) (lf 680003) (lf 1135039063399170220) (lf 128653061865496)) (node (lf 30239724199943) (lf 1504246261309063238) (lf 136905641238713) (lf 128655075131446)) (node (lf 1450033) (lf 118761685926086) (lf 3162419) (lf 138554572243056)) (node (lf 12349530290) (lf 860261) (lf 3195245) (lf 12349530290))) (node (node (lf 47832446984199) (lf 118211393167559) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 3825541129) (lf 14027448465) (lf 139104597409980) (lf 13825065027)) (node (lf 1466419) (lf 14564384921) (lf 3408193) (lf 1466419)) (node (lf 8120639513) (lf 1044962122311188646) (lf 3252619) (lf 8120639513))))) (node (node (node (node (lf 1335443) (lf 136901614297241) (lf 66527500755017) (lf 3187075)) (node (lf 119309428007049) (lf 127008023044231) (lf 1990771) (lf 11677319203)) (node (lf 12416524425) (lf 14027399313) (lf 1056893) (lf 16241279043)) (node (lf 32439284424723) (lf 14564368537) (lf 3547567) (lf 32439284424723))) (node (node (lf 110511187370119) (lf 4094124077) (lf 1925227) (lf 9663963152)) (node (lf 1286293) (lf 15638143177) (lf 68727597867123) (lf 16107044899)) (node (lf 1417261) (lf 133605092909203) (lf 3383707) (lf 133055269191766)) (node (lf 3825639475) (lf 2072795) (lf 3424599) (lf 3825639475))) (node (node (lf 113261375783046) (lf 4094107681) (lf 68727060930637) (lf 10200834072)) (node (lf 1384611) (lf 7315529805) (lf 139104933028021) (lf 131953073193006)) (node (lf 15906218125) (lf 1745045) (lf 3326245) (lf 128658296356966)) (node (lf 1499191) (lf 1769680) (lf 3424615) (lf 1499191))) (node (node (lf 1728659) (lf 1745101) (lf 1925351) (lf 10469269532)) (node (lf 88859811084653856798556166) (lf 1695943) (lf 136905573990584) (lf 12482797626)) (node (lf 7583703087) (lf 1777753) (lf 3408183) (lf 7583703087)) (node (lf 3825655861) (lf 56631493189671) (lf 3408241) (lf 3825655861)))) (node (node (node (lf 4764917767) (lf 1531963) (lf 108807456308923179341512744) (lf 3416479)) (node (lf 118759605084296) (lf 5436416071) (lf 1666395641519816754) (lf 12482723875)) (node (lf 32438747504683) (lf 1728595) (lf 3162371) (lf 13825253454)) (node (lf 92487031301390908245950482) (lf 16711884953) (lf 3293509) (lf 92487031301390908245950482))) (node (node (lf 900812294115631238) (lf 4094074909) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 2214830097) (lf 1663051) (lf 68727597867093) (lf 16644333688)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3293453) (lf 126458467762266)) (node (lf 4094107701) (lf 2072789) (lf 3359067) (lf 4094107701))) (node (node (lf 10035389090458612408332) (lf 1441222253529727024) (lf 139104127639757) (lf 102264782405656)) (node (lf 1482921) (lf 1712333) (lf 2039929) (lf 102266795671606)) (node (lf 1360113478899417126) (lf 48934106488855) (lf 3162411) (lf 138553901154406)) (node (lf 1396146674501828646) (lf 106994141352965631956762658) (lf 3211625) (lf 1396146674501828646))) (node (node (lf 46731190542357) (lf 56630151028807) (lf 1892527) (lf 102265050841116)) (node (lf 127005875364007) (lf 62127843434569) (lf 68727329366077) (lf 12483076154)) (node (lf 7583703081) (lf 66526426882073) (lf 3359035) (lf 7583703081)) (node (lf 3825655833) (lf 1612345298024710182) (lf 3539313) (lf 3825655833)))) (node (node (node (lf 11208302727) (lf 172627352576042) (lf 136904835915977) (lf 3383707)) (node (lf 12550643859) (lf 7047094345) (lf 133605898215603) (lf 14362001443)) (node (lf 58827831894059) (lf 63228026216531) (lf 3285391) (lf 133054732320846)) (node (lf 133603213615283) (lf 1558297154224275530) (lf 3244363) (lf 133603213615283))) (node (node (lf 95118293082253) (lf 95509714816837451367415836) (lf 15772442795) (lf 9664503824)) (node (lf 352291) (lf 50033081278475) (lf 112434676543674628493180980) (lf 102266258800686)) (node (lf 7315365933) (lf 7852466261) (lf 3490073) (lf 136354072559706)) (node (lf 12416622771) (lf 2072733) (lf 3490139) (lf 12416622771))) (node (node (lf 1204243) (lf 11806492700915523780640) (lf 132507057627309) (lf 119856968712216)) (node (lf 30239724216359) (lf 1695823) (lf 13872528070710125068344) (lf 119858981978166)) (node (lf 11879702695) (lf 12617996333166656897046) (lf 3457327) (lf 138554169589866)) (node (lf 101717107957927) (lf 133056343859362) (lf 3457387) (lf 101717107957927))) (node (node (lf 47830433718279) (lf 56630687883271) (lf 62129722695729) (lf 119857237147676)) (node (lf 3825541159) (lf 14027448525) (lf 1711438235534458940) (lf 133053390143546)) (node (lf 797232803100295312) (lf 119311441764505) (lf 3277117) (lf 797232803100295312)) (node (lf 3825639449) (lf 15504007335) (lf 3506547) (lf 3825639449)))) (node (node (node (lf 13745036271623) (lf 12550824107) (lf 136904835670185) (lf 3506559)) (node (lf 119859250954386) (lf 13490512009) (lf 1099011914909499570) (lf 15435874339)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3449251) (lf 14362124374)) (node (lf 133603213598867) (lf 1794259) (lf 3457359) (lf 133603213598867))) (node (node (lf 1695889) (lf 1135011022429913244) (lf 62129722712141) (lf 133050571571216)) (node (lf 1400995) (lf 119860593524939) (lf 136905641320629) (lf 119858445107246)) (node (lf 15906218155) (lf 14295916693) (lf 3195173) (lf 16107044965)) (node (lf 12685090997) (lf 6376087639) (lf 3309923) (lf 12685090997))) (node (node (lf 5570453523) (lf 811075) (lf 1974507) (lf 131951596797976)) (node (lf 56628540203047) (lf 1504253957957607498) (lf 136905641107641) (lf 131953610063926)) (node (lf 3288719405) (lf 118761685926086) (lf 3277107) (lf 136355683172466)) (node (lf 101167352135846) (lf 893029) (lf 3244397) (lf 101167352135846))) (node (node (lf 1253401) (lf 127008023060679) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 7046897705) (lf 16174948557) (lf 1056863) (lf 14362001475)) (node (lf 32439284441139) (lf 136903762043081) (lf 3440961) (lf 32439284441139)) (node (lf 66524279021593) (lf 1908841) (lf 3375481) (lf 66524279021593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a3b2c32306b9 0x59c315444b87be 0x2ec1f5476782e2 0xa841344769816a) (w 0x1db63b384808ed7 0x15ec2e1c6170b85 0x1dc630b857a8edf 0x180a2c2c5250b09)) (q (w 0x1dd62bf87738c0a 0x180e30186050bd1 0x154a1c0c38104d1 0x100426947778c2e) (w 0x1dee30f85008ef3 0x1854280477d8a46 0x1e062ff877f8a4e 0x15ba3c1c5c30bfd))) (q (q (w 0x16e42a2456f8c2e 0x1e1613080c50b1e 0x17223c3c78109ad 0x1e2e1f787898a42) (w 0x1de23c6c10303b9 0x1dc42a9478f8f02 0x1e460f281dc8aa7 0x18543c9c6170bc9)) (q (w 0x100428084810f2b 0x14ce2dd85328f2f 0x7723ccc0df029d 0x1ddc2f2479b8336) (w 0x1e7e0cd82208f3b 0x18823d0c16704a9 0x1a0a3d1c5010a4a 0x8a433f47a58452)))) (q (q (q (w 0x1db6200876c8f4f 0x223d4c11702a1 0x15720cfc0c1033e 0x3140c7853d0c0e) (w 0x15760f881ce831f 0x13323d5c22b049d 0x154c3d547ad8386 0x11f23d7c167029e)) (q (w 0xd8a0b1c163081a 0x11f23d8c2990542 0x10f420084d90c06 0x6dc0d046038a06) (w 0x4f409f84fc8f67 0x1ed62b7857a827b 0x12723dbc38f09d1 0xe341e347b98976))) (q (q (w 0x1ef617d83c68f77 0x22a3dfc6990011 0x149c30547c186fa 0x1f162f6859e8f87) (w 0xf1a3e3c38f09d5 0x16ec2d047c9860a 0x15a23e5c5590b43 0x183c2be45698a3e)) (q (w 0x1f3e12987cd8c1a 0x15ca3e8c6170b5d 0x183c2b845238a46 0x148e29185b68fa7) (w 0x182a34ec69d0011 0xefc39547d58fa2 0x1acc00447d78e72 0x1a4634880088fb3))))) (q (q (q (q (w 0xebc3edc2f904d1 0x1f6a3eec3c70766 0x186c28047df874a 0x1f8e1d982688fc3) (w 0x1f743f2c38d070e 0x1e8e3d1856c8fcf 0x1fa61d983af04d1 0x1c721bbc3770701)) (q (w 0x155a1c0c3c10786 0x16040a987eb8a42 0x1fbe17b82688fdb 0x1fc636a83bf0dad) (w 0x135a2b2c6170ac9 0x15942bd47f38eea 0x1fde0be82148feb 0x223fcc6050b4d))) (q (q (w 0x17b430e468d8d1a 0x155e28085570ff7 0x14942ad47fd82a6 0x16b43ffc1530ab7) (w 0x1b540f887289003 0x2016307860c9007 0x201e36987e70dc9 0x150c0c885170abd)) (q (w 0x145e34c80d28323 0x34a2afc58904c1 0x14742a346998d66 0x12ec273451d818a) (w 0x78a359c38f0a8f 0x1a72404c0bd0182 0x159a405c09d0132 0x12ec24d45678fa6)))) (q (q (q (w 0x203e3f68252901b 0x1fa2408c6170b31 0x183c2d84813860a 0x1fa240bc5a5102b) (w 0x206e27488198836 0x1ca240ec5c707d9 0x204c36f481f8a16 0x12ec27148218dca)) (q (w 0x147e28f881c9047 0x207639284150e41 0x1d2c412c3170e5d 0x8ac1148684904f) (w 0x94c3b886149053 0x20ae11a87718a02 0x20b637882290cf5 0x20be34082290ded))) (q (q (w 0x20c633582350d99 0x20ce33e82350ead 0x2241ac40107d9 0x202400446898d12) (w 0xd1c05380729013 0x1a54004483780c2 0x6ee0dd80728d2b 0x3ca190c32106c1)) (q (w 0x16ec30f40f3817a 0x20e629085ea8c3f 0x174a22ec2d108b9 0x45c10b45d38c2e) (w 0x59412a483b845a 0x17d630285f4907b 0x942082c10502ed 0x1cba0bbc4f50f9a)))))) (q (q (q (q (q (w 0x13d241fc6d701be 0x1f0c2f848418f9a 0x1f0e2ff84d88be3 0x135427888050c01) (w 0x210e3da82148c03 0x181c287484584a2 0x314000853d108f 0x212e08881191093)) (q (w 0x274405803b0c69 0x213e30785f2909b 0x1712428c11702a9 0x1d522e2c5f30c1e) (w 0x154c12945f383e2 0x5f40ec485382a2 0x242bc0d510ab 0x179a287c5110a1e))) (q (q (w 0x129c2484511900a 0x15c4307855490b3 0x7bc0f886628aab 0x1ed63da821690b7) (w 0x217637c81170d95 0x15d242fc0df02a9 0x129c27a45258a4a 0x218606f83ee8aeb)) (q (w 0x15aa1ebc0c307ad 0x10ec279456b8a42 0x21960f8825490c7 0x13623e1c4010f85) (w 0x1e4c2cc48678802 0x14842c045998902 0x13fc11488448a43 0x148629085ea8f27)))) (q (q (q (w 0x17ae12887f503a1 0x175a2b3c5670425 0x15ac2e445d78bda 0x1fd60c482148ad7) (w 0x1752434c1170861 0x149410945d58c1e 0x1e763ce815090d7 0x1c6a436c4a509ad)) (q (w 0xe8c3ef486f894e 0x10c02286888fbf 0x21ce154805490e3 0x21d636381650c79) (w 0x21d243bc14b02ce 0x13fc43348758ece 0x21e621e84f690cf 0xd8443dc29b0511))) (q (q (w 0x9f41b1487d86ca 0x10f423f487f86f2 0x220e30285c69103 0x9a23c6c78d01e5) (w 0xd041344885874a 0xdcc1bc8268910f 0x222e033809e9113 0x11f2446c38b04d1)) (q (w 0x832447c4f70a22 0x22241b14891819a 0x10e423383d69127 0x13a40e184ca87af) (w 0xe8c442489589c6 0x5ec0668178912f 0xfb42b581d282f3 0x15ae25284e282f7))))) (q (q (q (q (w 0x79444cc3ff09d1 0x139c08484209137 0x175c218489d89c6 0x227e17c87ee8863) (w 0x228634e83bf0f7d 0x78a451c10301e5 0x229e03288a58f1a 0x13da324c6490011)) (q (w 0x1622293c5270c16 0x16261308001108e 0x1bc0358021003e 0x7e05580810106) (w 0x86237846b07a9 0x1ae0bf81871091 0x1be27d81c50999 0x20638c83c10e6d))) (q (q (w 0x22041c33b06c1 0xf0434a40c7818e 0xc1413448478d3a 0x1b5c1e086d29153) (w 0x194c1e086569157 0x22be1e4849a915b 0xf1a458c19b03c5 0x99c1c988b3859e)) (q (w 0xefc38548b584c6 0x1efa1c0c3810e1a 0x1c8a45bc6950786 0x18c245cc7130786) (w 0x1af245dc6330786 0x1c5245ec6bb0786 0x1bb245fc7250786 0x22f2460c6eb077e)))) (q (q (q (w 0x21d423188bb02ca 0x18c40b286ba9187 0x1cba462c87508c6 0x1afa463c721077e) (w 0x195a464c6bd077e 0x196a465c655077e 0x13fc43c48cd81be 0x1c941df8732919f)) (q (w 0x13ec0e2824291a3 0x234e191836089f7 0x94a46ac3450931 0x42427348d79086) (w 0x64406248d989c6 0x236e0cd84a28323 0x186246ec4a70f0d 0x14041cb88df902a))) (q (q (w 0xac415b858891c3 0x23961bd836091c7 0x239e283823504a1 0x1fce28587f304a1) (w 0x16ba474c2d308b5 0x10b2293c3970a4e 0xc442c445af887a 0xe1c13448eb8632)) (q (w 0xe1444648ed871a 0x22a617f88a8911b 0xc602a80150061 0x1402477c28506c9) (w 0x16ec2fb48f18c32 0x16da2fbc5b7091a 0x41c017477d8efa 0x23d60cd849a91e7))))))) (q (q (q (q (q (q (w 0x14023d1c7a303a1 0x187c2d548f78c3a 0x183c478461f8a02 0x13c447dc60d11f3) (w 0x1834307861891fb 0x16462c882608c1b 0xfa428087fb0b91 0x1fee36384010b93)) (q (w 0x10041f4878309b1 0x13da3c1c6c30d8e 0x22241ae48ff8f9a 0x16ae2dd85aa9203) (w 0x1836280860d09ed 0x140410c85250c41 0x24162c288e69207 0x19aa2b6c5870ad9))) (q (q (w 0x8b410a4907845a 0x242e1bd889c9213 0x9a23cac7950a01 0x10041f4490d8676) (w 0x16362c68260921f 0x85c2b8c8f90ae1 0x244620a84e291f3 0x1414489c7e90d99)) (q (w 0x245e1d286be922b 0xe6a48cc3b30d99 0xc64188807711c6 0xe3c1aa83590c96) (w 0xba417783c706ce 0x16c436086870d72 0x18142d386190c1e 0x167c17043198c36)))) (q (q (q (w 0x167e139861d0bda 0x167a2d3c4a509e9 0x1b0c28082730632 0x1aec45e86c7122a) (w 0x245c47286bd08d2 0x163c130431984d2 0x12941e484988b1f 0x17fc2e3877907d2)) (q (w 0x185430d86170c0a 0x13322cfc4010a12 0x16c624c84a3037a 0x1b2c28481fd0f05) (w 0x13b42d883c90d8e 0x171c13583648b8f 0xd841b3837d0c96 0x9cc2e445c78632))) (q (q (w 0x14241df84690d76 0x1b0c36386cb0802 0xc6427685b10792 0x9a448b85c70d7a) (w 0x7f405682508633 0xc6618c89128b8f 0xc622cfc59f0a01 0xe24273431988be)) (q (w 0x16de2dd85b68b93 0x99c446845f1139 0x1b1a30ac319097a 0x1fec36146178f1e) (w 0x185e30b86c28c33 0xc6230dc3450631 0x9cc2cf461d86e6 0x11a422f86bb0d8e))))) (q (q (q (q (w 0x187435e83670d86 0x1fea2cfc6150d96 0x1b2c36186bd04e6 0x1aec22f84990792) (w 0x186c30a836108d2 0x15c410a459f8b3e 0x186e1b983608ae3 0x2b43c9461d917a)) (q (w 0x167c234861c8f07 0xebc366459f8632 0x1854365859f0a06 0xba424043198632) (w 0x140446f83988b3f 0x1fee1a083c68c2b 0x1db230cc2730c31 0x9cc16d48df85fa))) (q (q (w 0xc6623383189227 0xc6248ac28506b9 0xf0430a491b8676 0x11a418786bb0d7e) (w 0x141448d8269074a 0x117c36387e90d9a 0x19c19643198632 0x247630b86ca9237)) (q (w 0x237a48fc1ef04a9 0x18c0dd48df85d2 0x6ee06183d480c7 0xf620d2c0c10349) (w 0x3040d143d58186 0x49605f81248347 0x1eca0d0c0c10341 0x30c01043d98182)))) (q (q (q (w 0x1be1a2806e8043 0x103a3bcc5090ef1 0xf8425b440f87ba 0x9ee12c827a896f) (w 0x47a15ec25b0579 0xf74208411f816e 0x104e1ee84128823 0x39225cc3e10971)) (q (w 0xf7c22640e5816a 0x47605b811c889b 0x9e2073c0b501cd 0x2ec1e7427984b2) (w 0xf3605d83cc879f 0x58a1e8c0bb07a1 0x2e40c741638a12 0x1ebe28687ae831f))) (q (q (w 0x238a3d9c0b71095 0x974475484b84b6 0x20ae283882a91c7 0x228cc5190001) (w 0x144c000451b8a36 0x628a80008a27 0x312009c5290025 0x14fc06245158a7a)) (q (w 0x14f62a080c48a53 0x31229fc5430189 0x15840da40c58a8a 0x6d62b181b48a83) (w 0x1402130c58b04c1 0x183c2a045018c42 0x6d630281b48a83 0x14da298c5ed0a61)))))) (q (q (q (q (q (w 0x161c29a45378b76 0x14e62c385388a6b 0x16f2009c5870025 0x181c2c945438c0e) (w 0x152630385488a8b 0x17722a7c6070a9d 0x18242a845618c12 0x144e30485128aa3)) (q (w 0x982294c6090a51 0x17f429642618c12 0x62fe80008a5b 0x163229ec5fd0a79) (w 0x178c29f45638bfa 0x14be2dc852e8a7f 0x146229dc5b90a75 0x16e42c745198b72))) (q (q (w 0x15362bc854c8b0f 0x2228dc5790a35 0x32c00440bd817a 0x30e06180088197) (w 0x2205fc0bf0011 0x32400440c18182 0x15e635080088193 0x222c5c6ad0011)) (q (w 0x19a4004458d8d52 0x164e35780088b1f 0x222dcc6a50011 0x1406940098c52) (w 0x1e00380d2800b 0xf32069c25f079d 0x97c1e843cd84be 0x34e1ed80d2879f)))) (q (q (q (w 0xf3a1e6c3db0799 0x141c3d543cf87b6 0x16ee284876c87a3 0x16f61b683690b0d) (w 0x1fa42eec5070d99 0x17b628586ca8bc7 0x1aec2fec2b51225 0xc640dd88d48c0b)) (q (w 0x166a303c2690676 0xbec3024609902a 0x6ec24c460585d2 0x91426a460f8632) (w 0x20142ff847d09e6 0x23dc478877f1072 0x18a600c81e28c43 0x19aa334c0050181))) (q (q (w 0x1f4c48486a1876a 0x21c435d46a591e2 0x1854354c6bf0782 0x1ab6034830f0d7e) (w 0x126a357c22904a1 0x183c18c81bb0d5a 0x1ab645986068c1f 0x126a2f1c5e30c1d)) (q (w 0x16c2307c32d00d2 0x181c0dd82670766 0x10243c2476d8632 0xd844644407880e) (w 0x13d23d5c60b0efe 0xed433587ab046a 0x1db425d86cd094a 0x10b23d5c6070bc6))))) (q (q (q (q (w 0x238c06282bb088a 0x38c1f382710b0e 0xd6418880f703d2 0x1e41ab87a303aa) (w 0x16ac2b6819b0d6a 0x1dec28086b70baa 0x232432586a511e2 0xd9c1bd838f0d7a)) (q (w 0x1b04251817d0f56 0x1b0c0dd86870d72 0x1b1435f86070582 0x1db425d86cd0632) (w 0x241c27a41e98bc6 0x34409243e7876a 0x1fa403784cd0442 0x1a9645181e2888b))) (q (q (w 0x15ea3b6c0031149 0x1e5423f47ab8efe 0x99c18c844490e3 0x181c2f181e9092a) (w 0x232419386a8888b 0x1b341f3860b0efe 0x181c22286b70fd2 0xf9e2f181e9094a)) (q (w 0xd5c03c876d0d69 0xcb4325877b0b56 0xdec1c786bd1192 0x1254356836707ce) (w 0x181c13381e9061e 0x12ec2ee41e98bc6 0x7a62f181e90bda 0x7a60f483a50c0d)))) (q (q (q (w 0x128a1f3c33b11a9 0xb7a222c49b067a 0x125615a88f70f8a 0x1b1a2eec17108fd) (w 0x175c2d785e388c2 0x1aea303c2b511ee 0x1b3430386a988da 0x181e36286bf0792)) (q (w 0xf0446489150d75 0xf9c35f86070d5b 0xd041d183af0676 0x16bc2eb88f68c0f) (w 0x181a35bc6c50d8e 0x181e13481e90632 0x94a46ac2330a39 0xe6a475c7671062))) (q (q (w 0x8b4483c4f70faa 0x245625e89109227 0x9d613a826d0b11 0x2486115852104a5) (w 0x952491c79508f5 0x146c2e049258f56 0x10f411a8906924f 0xad418c86c70d8a)) (q (w 0x181c35083190d8a 0x63a18cc1e90d52 0x1dd426c46a181f2 0x11840f4490784aa) (w 0xc3c24e43198632 0x27a495c17d1253 0xc6448c492d8006 0x5f445743198c0e)))))))) (q (q (q (q (q (q (q (w 0x1b1c21e860c915f 0x6740ee460d8d8a 0x24be0be87909233 0x22ca438c43d10e1) (w 0xc6448b4931871e 0xf0435443198c0e 0xa1c1b246a98d7e 0xc641d286a8922f)) (q (w 0x245218cc1e90c0e 0x143418c4607870a 0x1dfa0f4c1e90bc6 0x184441c88df0c3a) (w 0xec441884f50c16 0x7a436484a70676 0x1b1c13483af0d9a 0x201427a43198d86))) (q (q (w 0xc6e18d884a8bc7 0x1af422f86050d89 0x1aec1e086c306c2 0x13d4305881105f6) (w 0xcec1a083191062 0x129c1d186bf0762 0x1b340f486c90d96 0x9a218cc269075e)) (q (w 0x13d218cc3190ff6 0x1846418860591f6 0x1b2c25383b10d9a 0xebc36681e90d92) (w 0x1ab435f461d84d2 0xd0418c861d0d53 0xc6613483a30676 0x18761a283411139)))) (q (q (q (w 0x149a356c31904d2 0x1aec293c43d056a 0x20c4233846d0d8a 0xfd41ae48df862e) (w 0x237c36643f58d7a 0xd0435684e307ea 0xec41a2833b075e 0x1b2413483a30d7e)) (q (w 0xfd6363831903d2 0xfd446486a91215 0xd1419d83a30682 0x172a1fac31904d2) (w 0x9cc1f483970b6e 0x1aec1e586a9856a 0xc5c22f84630d8a 0x1ab447286bc8d5b))) (q (q (w 0x7a436484e307fe 0x1b0c1d186bf0676 0xd141a083f51222 0x9421fac31904d2) (w 0x239446446ad8f56 0xe8c19d831907ea 0x161412b431984d2 0x12241cc42578c26)) (q (w 0x23721fac4f51212 0x173c207461383fa 0x249c1e6440f8a52 0x1eae03a884a8b9f) (w 0x237e22484470f09 0x13d40f284a509cd 0x244611587709213 0x95448ac5210901))))) (q (q (q (q (w 0x8d43e788ce924f 0x233e48a82528f9f 0x1db248ac8b30631 0x17d42d9476d80d2) (w 0x17de2fb83968b67 0x192a499c01b06c9 0x2382309c37d0c26 0xeec13448e1856a)) (q (w 0x3e426a43b98772 0x13c21ddc40d0902 0xc3c1cc4935887a 0x130e261849a926f) (w 0xd7249cc51d0ba1 0x129c49a493b84fe 0x24fe07881e2927b 0xd8a4a0c7ad03b9))) (q (q (w 0xa041344943850e 0x251e2bd8254928b 0x18524a4c06503b9 0x253635f894b862e) (w 0x253e0b781fb07a1 0xe6a30cc6190d85 0x254e3628951856a 0x18424aac43b0909)) (q (w 0x1b2c36484a70752 0x1b2435e894d0d9a 0x253613983548c23 0x9cc2d8830f06a9) (w 0xd9c23086c30376 0x1fe41e382650d7a 0x7a4182845f0fc2 0x20c42e343058c22)))) (q (q (q (w 0xf1c1c6864b0cd6 0x7a428085850d96 0x23aa2e3c3a90c22 0xc1c315866b015e) (w 0x1b1c28085850b8e 0xea430881e9060a 0x1adc2a180d28b8f 0x1b1411982b50a2a)) (q (w 0x1b0c46f846709ee 0x100420684b1095e 0x192c0fe84d90f0e 0x1ae43608367071a) (w 0x1dcc36686cb0d0e 0x1b1c47888050fc2 0x18ae0f4828d090e 0x11fc233843d0d89))) (q (q (w 0xc1c2dd87670d86 0x1b2c31583c705d2 0x1b1c47b88390d9a 0x119c361462b83d2) (w 0x1844182862a8cd7 0x93a182c5c70d7e 0x12bc46f81fb02de 0x171e27b84f50962)) (q (w 0x1846175844708f5 0xd8a309c3670c25 0x9fc1b1462b8532 0x18ae31583c691d7) (w 0x13d441883b50632 0x129c4788613100a 0xc1436686cb0d92 0xc9c14086888c27)))))) (q (q (q (q (q (w 0x7a41bc836106c6 0x1242182c3050c26 0xde43154613861e 0xe9c35f894b0d7a) (w 0x255e36483050fd2 0xad447888150735 0x1afc22f86c512b3 0x1b0a4adc305074e)) (q (w 0x125436284670b76 0x1b2c1e382e9060e 0x255c0f483a70d7e 0x1b1c47b8839060a) (w 0x1534072449592b6 0x17040ff81f500ee 0xf3c26c83ed06b2 0x1b0c30c840104e6))) (q (q (w 0x121c365842708ce 0x1dcc44187f912ae 0x192c4a986c70fc2 0xd9c1bc838d0d7a) (w 0x1afc4788815092a 0xc144ab81e9074e 0xa041b141ff92b6 0x7840db81a4860b)) (q (w 0x1536078849583c6 0xdd61bf837504d1 0xdfe1c8838904d1 0x1daa1c4c3451129) (w 0x22521c8c341059e 0x9422ddc2650836 0x8ac12946198456 0x88403281a28ed7)))) (q (q (q (w 0x994151889492a7 0xe9418c83c712af 0x4724adc1ff0d7e 0x256a08ec5150a9e) (w 0x12324adc6bf074e 0x22324aec7e10bea 0x256c35f895f874a 0x6640f1495b83fe)) (q (w 0x258e10284e892c3 0xc6613282670631 0x1b224b2c2e9078d 0x12024a5c95b1296) (w 0x33c26549219242 0x18ac48a44cb8842 0xc6a315c94b0d7a 0xc5c4a6431b862a))) (q (q (w 0x19ac30fc61f122b 0x18ac1b3837b0d7a 0x252e0ff86c912b6 0xc5c4a588e10d89) (w 0x256c315837b0d7a 0x882315c1ff0d92 0x128a4a5c19b0246 0x5cc242494d8652)) (q (w 0x127222bc45702e7 0xdd24adc4bf032e 0x9cc33549678756 0x25a622a84fc8cd7) (w 0xf1a307c60f0931 0x7a41c5896b8546 0xd724b6c1ff0c56 0x7fc0f4838b126e))))) (q (q (q (q (w 0x18ac3bd85b70d7e 0x25c614c83c692df 0x18ac0f4838b12de 0x19ac170496f83fe) (w 0x1b144b7866b8d7a 0x182c2d084f1087a 0x1294366877f0ef6 0x7a41c5896d09c6)) (q (w 0x19aa4b7c1ff0c56 0x13c421e86c511a6 0x1dfc3bd860b0b42 0x138c25286cd12de) (w 0x18ac0f4838b12da 0xe2c1e3466b83fe 0x18ac4b6c1e911a7 0x19ae33582e903fe))) (q (q (w 0xe2c33587c90d8d 0x19ae0ff862b03d2 0x25be1e785430a29 0x12ec4b5c96b09c5) (w 0x18ac0f4838b12e7 0xfd20ffc66b03fe 0x3d43c243f5845a 0x994262889c8c57)) (q (w 0x107420a80f28cd7 0x25d622884fc8f0b 0x13e44bbc2a309c5 0x5ac0b7851c89f3) (w 0x102406d83ea92f3 0x25ee252860e81b7 0xf9a4bec32706c1 0x1e0426c497f8376)))) (q (q (q (w 0x46e08d84328f03 0x23ba4c0c339065d 0x12ec48e48ef80ce 0x99c22c491d894a) (w 0x26161bb83629307 0x1fca4c3c31706a9 0x182c2e34989894e 0x1f0a4c5c77f0af6)) (q (w 0x148c10b47c38efe 0x12b403a85888a47 0x12341ab800f04e2 0x1af43258317130e) (w 0x1b041b3837b071e 0x18aa03ac6870d72 0x6cc09584ad051e 0x11ec1f483eb08fa))) (q (q (w 0x22541ff860d09e2 0xaec159842f00ea 0x17d42ea88051072 0x23dc35b85ab1106) (w 0xf2c3bd87e111e2 0x1a1c35c86c10d92 0x10f423686c30632 0x118c36384690d8a)) (q (w 0x25b436681ff0d76 0x7fc35d8319113e 0x24f436340758d7e 0x1b2c478880508c6) (w 0x1aec23486c500ea 0x185a138c6cd03fe 0xc641b3837912f6 0x11a423681bb08c6))))))) (q (q (q (q (q (q (w 0x1d436581ff0d76 0xf1c13886c903d2 0x7fc35d8319113e 0xea4418860c80eb) (w 0x1b34234846300ea 0x1fa203ac1ff0d76 0xa3e03a82718716 0x1ad2159c7e900e9)) (q (w 0xc5c0fa849310aa 0xde41c686bd0c96 0x136406a81e50566 0x1dcc1e5840107d6) (w 0x1b1436188830bea 0x1b2c234846d0fc2 0x7fc35d86c7051e 0x118c1b386bf0d92))) (q (q (w 0x227c1e381ff0d76 0xa3e0ff86bb0632 0x11b40dd891d0c1d 0x1aec1b3837908d2) (w 0x7a403a831903fe 0xc6444f83c7051e 0x1aec23181ff0d76 0x1d603a83a703fe)) (q (w 0x9a20ffc4c709cd 0x141c03a428f868a 0xc6613883c68567 0x1b32256c50d0d8d) (w 0x1d42f682b30632 0x1b3440984ac8b13 0x1d603a85890566 0x13f2159c2f71119)))) (q (q (q (w 0xdf41b144ad8286 0x17b611487708b13 0x1b92306c1fd0dc5 0x8b427b4617846a) (w 0x102c20688de8c57 0x7e411882508d0f 0x8ac3da876a8d6f 0xed41d882688d73)) (q (w 0x57c0b080c48d77 0xecc30b866c8d83 0xce424c4617876a 0xce419646c38686) (w 0x1b1e02f818e8d8b 0xd523dac3411109 0x1a3240bc39d102e 0x100448348318132))) (q (q (w 0xaac018485582ce 0x126a085c0550216 0xd8a155c197097e 0x19411048858036) (w 0xe261c484e2920f 0x132e44a84cb1139 0x5422e2c5c50919 0x45c3ce48958ab6)) (q (w 0x7bc2f5479d9102 0xd8a2f5c22909fe 0x6f40d0491d9302 0x21f24b6c4a30932) (w 0xc8c2514325864a 0x12640de84a292f7 0x684251498d8646 0x221a4c6c323131a))))) (q (q (q (q (w 0x155410b429b8536 0x8a40578252931f 0x40c0d281dc9323 0x264e24a80f3019e) (w 0x21224cac167029d 0x18ba424c0e101b2 0x624248499782d2 0x266e42784909333)) (q (w 0x73a4cec55b029d 0x59c48f499f8312 0x154e2a9814e923f 0xa76153829d06c5) (w 0x26862bd8565039d 0xd941b0801b10f5 0x264c00c849490f7 0x26960b2876a9347))) (q (q (w 0x14940a788570425 0xec444f49a78ab6 0x26ae1c783c71353 0x1cc24d6c3b511d9) (w 0x18d24d7c11708d2 0xacc18c49b1807e 0x129c39c42b38fba 0x26bc42949b38e6a)) (q (w 0x230433b8229015e 0x10c34e880b0122 0x23060b2838109fe 0x23024d7c4690701) (w 0xefc1c089b1077e 0x17ae0c485ea9183 0x183a4d8c46d0701 0x13ca4dac4bb075e)))) (q (q (q (w 0x1dd443349b7887a 0x13fc0fe836f04aa 0x230423888c88eeb 0xf2c24748c18702) (w 0x10e410d81a09373 0x113c27e82cd0372 0xdd41cf860e8437 0x126c24c80690436)) (q (w 0x13f210dc6c30976 0x6dc33484510476 0x86c27388d907b2 0x12ec24d849900d2) (w 0xb3613982e08437 0x5521bac2f30901 0x14343ae444f8aae 0x1d2413982e28aaf))) (q (q (w 0x21ac28046c38e2a 0x162a4ddc22b10d7 0x182416f49bd800a 0x2bc12b88788c13) (w 0xd142644257846a 0x1eb24e0c4fd137f 0x78a4e1c49b088a 0x6fc11049c580ca)) (q (w 0x21b63b9886c938f 0xcb24e4c23b12a5 0x119c1ea49cb8676 0x6dc4e349cd87fa) (w 0x87c31480be938f 0xc8c04f421f8132 0x2746010849a939f 0x34e28e85c101a5)))))) (q (q (q (q (q (w 0xb7a16dc2b505b5 0xc9c43e49d3856a 0x10401e800893ab 0x276601d880893af) (w 0x18fa4edc86f0e2d 0x6ea4eec643094e 0x278622f89df88c2 0x13f24f1c8b30779)) (q (w 0xf2c36d49e58976 0x27a613986da93cf 0x238e15b82b111c5 0x88222cc2d308b1) (w 0xd9c1e349eb8472 0x24a6252892893db 0x27be13182650779 0x93a22cc45909f9))) (q (q (w 0xc1c13449a19342 0x141427849f18602 0x27d6200847c93e7 0x106c24249f782ce) (w 0x1214230842293f3 0x131c11c84fc8847 0x16b62ad85ac93f7 0x18124fec30904d1)) (q (w 0x17141f44605894a 0xd8c00182888b8b 0x10f449149ff865e 0xa9c21249238a0a) (w 0x542212c4e10212 0x93c2bd84e18eee 0x1382501c1171403 0x45c21744e1822e)))) (q (q (q (w 0x1f2e3e58152940b 0x902503c41704d1 0x23da11fc23f01a2 0x193a120c3cb0f16) (w 0x19323c5c6f906de 0xa3a504c6e306de 0xa3e1e388b30546 0x282e13282670619)) (q (w 0xd82506c1bd03b5 0x17c42794a0f80ce 0x98c47687c88be3 0x284e44483c69423) (w 0x1b5450ac3790f69 0x285e16b83c31156 0x1daa460c3491181 0xc0c22b476b8a0e))) (q (q (w 0x2206282888088af 0x15d2334c0070cd1 0x141443c45758a06 0x17f61e085fc90f3) (w 0x1ada48ac3c11229 0x14244fb46b78a06 0x1536001854c93ef 0x17aa30fc3c10c3d)) (q (w 0x14243c745eb815a 0x237628188dc8f1f 0xeea3e7c5050f9d 0x141c0bb43bb8a12) (w 0x2486282892082ef 0x205a46fc3df11bd 0xf743434817877e 0x212605a88488d0f))))) (q (q (q (q (w 0x95a203c3dd080d 0xf0c35442578a1a 0x188628186208d53 0x261a308c5050c21) (w 0x142449e4987877e 0x1ae628386b8927b 0x247a4d2c5071349 0xf04470491f8a1a)) (q (w 0x2446283891091c3 0x95a4ddc5071375 0x143442a425782e2 0x1e76282879c90ab) (w 0x133622284cd0935 0x5da50cc0ed0929 0xf2c1f54a1b846a 0x4600880e4943b))) (q (q (w 0xf3a50fc27307d9 0xb2c15f4a218b82 0x69400180f29447 0x1c6c139874e81e7) (w 0x28961448362834b 0x1632513c0670945 0x10043b14a298082 0x24e42084a2b8e9e)) (q (w 0x28be05e81e0945b 0x28c60f080ed0179 0x15d2519c1c509c9 0x10043af4a35845a) (w 0xad42194a378e96 0x28ee0cd89c29473 0x25a2246c3170919 0xed444449bf937e)))) (q (q (q (w 0x1400380c2947b 0x29060c98668947f 0x1d62521c0070179 0x472522c75d094e) (w 0x14fc2bb4a478256 0x29261ff84ea8aef 0x132a504ca090da9 0x100426a44cb868a)) (q (w 0x21e428888809497 0xabe15783d68a23 0x29360748a4103b9 0xd92527c9790b21) (w 0xcb214dc3610536 0x260c2644a51873e 0x782264c4591382 0xa8427449838032))) (q (q (w 0xc5c3544a538546 0x140c47d857494ab 0xe6449484f494af 0x1dfc2db860b1253) (w 0x6240e84a598ef6 0x6242f8848e94b7 0x223a2f8c5070456 0x100421e823502ce)) (q (w 0x11a432f865d111f 0x191432d864b08c6 0x22241da846d08e2 0x297628188ad1196) (w 0x11c432f888f0c95 0x197432d850308c6 0x19541e1865308d2 0x11b41e3888d0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x19941d283a90c8a 0xe94509488f874e 0xdec1e3488f911e 0x298644788cb14bf) (w 0x29843318a5d078d 0xde43ee4a5d911e 0x297433287e91196 0x5c4467488f911e)) (q (w 0x233e27f80af046a 0x242c32286630802 0xec431188cb0cca 0x1f7c3f4865f068a) (w 0xbe417d889f05fa 0x11b432d888f05d2 0xe7c48086548fbf 0xe941d182690532))) (q (q (w 0x1f7c32983c3115a 0xe9432a8889078e 0x1f7c32988ad0786 0x223e281898a8fbf) (w 0x16e23f6c7ed049d 0x1a52465c007000a 0x1b4a480c007000a 0x13924c5c71101be)) (q (w 0x37c0bd4a5d8976 0x1b3c08b86dc82f7 0x1b744e986d294c3 0x26f600389bc93a7) (w 0x1d324cec99d0a01 0x1d92531c6e301be 0x23da3b2c2990542 0x154c1274a658a0a)))) (q (q (q (w 0xfac25288ae94cf 0x15a444184d50aba 0x65c26148af8ee6 0xd0e1a187ac94d3) (w 0x7523d6c16704a5 0x6c40624a6b830e 0x2662536c3e101ee 0xa3c2744999862e)) (q (w 0x29be1c784e7051f 0xbe1528053005d 0xb7c13982b50e8d 0xf443ab405385c2) (w 0xf442ab824e94e3 0xf4428388fe94e7 0x1434285875a91ff 0x281621e8a0494eb))) (q (q (w 0x29de1be89ad0ce9 0x1272492c1f11249 0x3444484a798336 0x141417988709123) (w 0x148e291839a94f7 0x25be25384b112dd 0x25ba46ac23111a9 0x20e43bc847d0892)) (q (w 0x10042bf85810ee6 0x25be51d879a8ef3 0x34e25384b101a5 0x1472006c00d01cd) (w 0x1baa073c1f303d6 0x134427941eb9222 0x441f541f388fa 0x10ba008c401121e))))) (q (q (q (q (w 0x6445844d18bae 0x29f61c784e69477 0x299621e84d114c9 0x27c253fc2fd078d) (w 0x2a0e1e38a818762 0x852542c3b511da 0xdd2543c1890ade 0x24433a4a8982e2)) (q (w 0x2a2e31987bf015e 0x26da546c03d0082 0x27444028725094a 0x141c128857d08ca) (w 0x11ac39186eb0456 0xe3c14749b7951a 0x200c0f7865513a2 0x26de36a89b703ca))) (q (q (w 0x274625184450659 0x62411585071089 0x29f2422c6d50e4e 0x10f41e585f1094a) (w 0x119423587250e46 0x79440181ef0caa 0x1bac36a8727108a 0x26dc2378a8d0e42)) (q (w 0x21161c0877e8be3 0x26de27b84290735 0x24a640288151251 0x1efa547c9f1078d) (w 0x17c62f8804100ca 0x12e2548c815126d 0x152428a4335866a 0xf2c23787208973)))) (q (q (q (w 0x184e25286129527 0x1ace0f286b31005 0x2a5602080910f7d 0x1c9254bc1710bd9) (w 0x2a6e2868a9988ca 0x1caa54ec1890ae1 0x2a5a54fc5f1076e 0x119423887250702)) (q (w 0xe9c01e8633015e 0x1cac3758a9f0cea 0x2a1c2bd45f18be2 0x17c654d85f0950f) (w 0x1c8a54dc1671221 0x104a54fc72108ce 0x2a861f583ef0526 0x141c3fec0df0ff9))) (q (q (w 0x2a960b383d09547 0x37c11585070fd9 0x2aa622f8724954f 0x119c3904aab82ce) (w 0x200c5558aa7155b 0x1b542f886bd0e56 0x154c1e84aaf8dd6 0x13dc22184069563)) (q (w 0x182c0bf84af09b2 0x1dfc4dd87870bfe 0x23a2203c22b0a0e 0xaa42428055028e) (w 0xe04221c7b5054e 0xf1c1b3840708c6 0x5940af86330616 0x1ebc3928ab102ba)))))) (q (q (q (q (q (w 0x1cac34b86ff01be 0x15ea203c723022e 0x1c92270c3d109c2 0x13843d7c16708c2) (w 0x2abc39184070e42 0x1af436a87291006 0x101e37585f10e56 0x1ef445483a30701)) (q (w 0x292446747b5878e 0x227c3198675068a 0xba41c78a7f1356 0xe8c5298268919f) (w 0x1ed439288cf0702 0xe3c45983c71546 0x2a9c0f281ef0caa 0x29f23dacaab0e56))) (q (q (w 0x29bc32a428f851e 0x2ab2467c1e503de 0x12123dac6d50f6a 0xe3c16982d50216) (w 0x18cc18583c7111a 0x5740b381650e4a 0x42c46784e08217 0x1b5420387b50e46)) (q (w 0x1bac39585f10d7a 0x13862b381ce880f 0x1aa2b3c1170e45 0x43c08a80dd01ae) (w 0x21ae08b886a8f6b 0x36a467c3cf07dd 0x61c035851b1442 0x26ae44683c6830f)))) (q (q (q (w 0xec4510c3b5113e 0x2a8e06f81529493 0xf1c553c3b51119 0x2ac618583c6955f) (w 0xcd624783350925 0x14742a185fb079a 0xf4c10d4ab38a2a 0xfb42008aa8956b)) (q (w 0x12ac2474ab7801e 0x12ae2df80c5079a 0x10420d0c0690341 0x2adc0e94411852e) (w 0x43c2b285c3030e 0x93c533857b022a 0x1c7c37f87231556 0x61e06f850b0d2e))) (q (q (w 0x61c08b898f10bd 0x13845558566830f 0x6240c344e19342 0x61e06f850b09c2) (w 0x8a4270c3b70ce9 0x299a0c3c1870acf 0x119c39181170f5e 0x200c0c387210a16)) (q (w 0x17c435e84070e52 0x28022dfc6eb0daa 0x1bfc2df87b50f5e 0x1c8428586970e3e) (w 0x101c3948803030e 0x1bac36a85f10d7a 0x217e0c38a9e8b7f 0x15bc2bd87af049d))))) (q (q (q (q (w 0x16fc42f81170426 0x200c0c387210a16 0x17c435e84070e52 0x1bac2b386eb0daa) (w 0x1acc32a4187880e 0x1fa22dfc6d503de 0x1ace27183190546 0x1c8a3d7c4bb071e)) (q (w 0x1ed43f6485f956a 0x1a5c38f86ff1402 0x217c3904a018daa 0x84c42fc0df022e) (w 0x15bc36a8a011342 0x18ca4d0c24f0af6 0x280605883190616 0x1c940be89e11019))) (q (q (w 0x84c42f81ce94cf 0x15ec2b2856f14ce 0x14343928a01049a 0x16fc3d786551342) (w 0x101c36a86eb0ace 0x17c435e81870216 0x1ebe543824e8b7f 0x2a7a42fca110fd1)) (q (w 0x267c10980df022e 0x9342bd85650ade 0x1c9442f86551402 0x1af408587af0a1a) (w 0x1ebe2b386d50312 0xe9c28683810ae1 0x19543f3885f0e4a 0x6242b387af03de)))) (q (q (q (w 0x1b5437585bf0e4e 0x61e0c384070be2 0x27f2203ca9b0e49 0x45c10943038606) (w 0x17c654d86bc8b7f 0x77a3d7c3cb0925 0xcdc25b41df81aa 0x113225bc4d509b2)) (q (w 0xee433a42c5858a 0x59c3b843b98452 0x131e2638458889b 0x268628e85d11541) (w 0x10f43b5852113ed 0x7ac39549fd82ce 0x44c0d386c683d7 0x8520d3c217042a))) (q (q (w 0x1bac500c251125e 0x26d2533c50b030e 0xad443449df93be 0x277e22f89de90d3) (w 0x2a7e08b84ff10a5 0x1af255ac52113e9 0x101e2388463080e 0x45c55bc525042d)) (q (w 0x1af439185011573 0x8ac283846508be 0x14945334abb8dd6 0x101c42285010af6) (w 0x1ca4375822b0a0e 0x1c8c0b38a9e880f 0x299e23486bd0e4a 0x101c1c0847108c6))))))) (q (q (q (q (q (q (w 0x1c8a203c6eb0456 0x182c35e846b10f2 0x2aec392877f1536 0x2aee375822b0a0e) (w 0x230c1858443078d 0x1c8c08b86b902ba 0x1cac232845f0d7a 0x1c844fe87228887)) (q (w 0x11c423684690d7a 0x141c55a876a93fb 0x5c401e8632956b 0x1c8c21e8ab5157b) (w 0x1bac237846b0e42 0x3644f68778956b 0xba416c8153121e 0x119c39084011242))) (q (q (w 0x15ec39187770b86 0x59c35c876b022e 0x27f43858ab50d7a 0x101c55d84430e4a) (w 0x1bac34b871f0e52 0x1ae206cc72b0a0e 0x1af439181170216 0x2aba16cc46508be)) (q (w 0x5c431984079502 0x10f448986751222 0x11ac3858723056a 0xb64392850708e2) (w 0x1c7416c87250be2 0x17c606c86eb0e56 0x1bac39582d901b1 0x244e4af83c68ef3)))) (q (q (q (w 0x248648983a313e1 0xc0444649fd8c66 0x2aee0b889fc956b 0x17c43bc872503d6) (w 0x11c453341eb81b2 0xb66115838105b2 0x1c8c44082e91225 0x60c0da45f188d6)) (q (w 0x8c0fb84b500e2 0x14b429e85630002 0xb2416e82bd0b2e 0x100c20280e107ca) (w 0x54c028804f08fe 0x8ac28382f31512 0x15ec40887770afe 0x1dac2c085311072))) (q (q (w 0x1ae408a810f13fa 0x11a4233870b0e42 0x1a5c38f86ff0e46 0x20e42f886bd072a) (w 0x616c876b0b02 0x1af400081170d71 0x1dac2c088390be2 0x110c3928abb05b2)) (q (w 0x1cac06c81eb05b2 0x17b427040018dd6 0x4394850b00e3 0x143403840d98dd6) (w 0x6d623280718e4a 0x10cc2ed855b0f51 0xad408b87270796 0x1c2c390872313be))))) (q (q (q (q (w 0x4231846108be 0x1af403886eb0e3a 0x437580d9036a 0xf2c0d3839c80e3) (w 0x7e428a85490022 0x71c34b871f04a2 0x1c40b5816f030e 0x1dec2db85010a4a)) (q (w 0x1bac38e87e11106 0xad42bd85670a16 0x1c8438588450e46 0x11bc238846b0e4a) (w 0x1c74000814b08ca 0x46394850b0dd6 0x85c1e382a70771 0x1754434843b090a))) (q (q (w 0x1c2c28088f10a4a 0x18cc23181170616 0x2aac0b287250e46 0x142c00886bd02ce) (w 0x1bac38e80010e52 0xb7a008c07102ba 0x16842ea842d08f2 0xad4549877b11e2)) (q (w 0x1c2c391850d0e4e 0x11c42358725136a 0x36638e84650042 0x4406c810b0d79) (w 0x41d3800100e2 0x1c61d383808023 0x159c54f40d988c6 0x11c423486bd0e46)))) (q (q (q (w 0x437583a70702 0x11c4038410b8022 0x36439281670d7a 0x600080110216) (w 0x4608b898f0f51 0x195431989f10f75 0x19d413480ad015e 0x1c61d483a3074a)) (q (w 0x19d206cc3070f75 0xfc545410b815e 0x69e03883810086 0x9a40dac2a50115) (w 0xec41da80a7078e 0x1fb20f5c67514ee 0x1184285872502ce 0x81c06a88a30e52))) (q (q (w 0xc4a489c503ca 0x7ac0508229013e 0x61c3758a8d0d7a 0x1c920fbc00100e2) (w 0x1c9c2d889e1111e 0xa34557872914ae 0x9a419689f10456 0xed404883b10e56)) (q (w 0x2b43198675076e 0x1c40fb86550162 0x1bac34b871f0dfe 0x600081a70002) (w 0x1c634084a70d09 0x21920d3c1f10cd9 0x5b412a41f782ca 0x8de2bb823682db)))))) (q (q (q (q (q (w 0x218215ec2350ce5 0x12942f142c984e6 0x1dfc2bd883c85b3 0x18b40f7862285bb) (w 0x216c306864c872b 0xee625d860e873b 0x882201c52108f9 0x7c43164443824a)) (q (w 0x9440b284798c82 0x8d43ae44b584a6 0x238438144e18cfe 0x13a2296c25d0e02) (w 0x1f2c166454983ca 0x5f42b8456381be 0xf841ee84d28acf 0x3540f281e08aef))) (q (q (w 0x13822cbc15304aa 0x222edc2510f42 0x1d8a2f1c005000e 0x139a2f6c683046a) (w 0x21743aa45f1898a 0x114411e89e48c1b 0x142c0b38924847b 0x1136286844c8d73)) (q (w 0x1bfe0dd80f10185 0x82610484bf09cd 0x22a3bcc0df143d 0xfba3e5c341068e) (w 0x10f438a484584e6 0x69c341485d8e26 0x1b4c0f88718834f 0x14003858e90d3)))) (q (q (q (w 0x14003858c911f 0x62418b8492931f 0x126c03483d8936b 0x37c50e40698932) (w 0x1bd452586f887b3 0x45c3aa49df8de2 0x19a44e849fd8df2 0x7160e2849a94cf)) (q (w 0x2a2e37a81170ea1 0x18c24cbc9970de9 0x299a546c71502d2 0x1d22003c007147e) (w 0x5a40a94a6784e6 0x13da549c7330c6a 0x203254fc71b10ba 0x23743ac4aab8cd2))) (q (q (w 0x45c3ab4abb8eba 0x2aec3ad4abf8df6 0x19a400288a49577 0x290e0028a428cd3) (w 0xdd2256c4ad08b1 0x7823cac1690f2a 0x23f2079c1dd01e6 0x21e43994ac1887a)) (q (w 0x28bc07881e09587 0xff624b83fc958b 0x125e02388ef1011 0x29b2017c015005d) (w 0xf0c16648ef816a 0xb6e1e082da859b 0x1e82536c50d1511 0x14244fa47a18a1a))))) (q (q (q (q (w 0x2a262328a2893eb 0x26fa516c3dd1459 0x2dc08e49bf81a2 0x291e05b8a46823b) (w 0x1ed2069c0bb01a5 0xefc02947b58172 0x1ae05c806a80a7 0x25421dfc50d0b8d)) (q (w 0xa844ab45c78782 0x34e1f080d28543 0x7da47fc22b11fd 0x142c49241f78a16) (w 0x21c62828870924b 0x2476499801b1239 0x25464a489831011 0xe4a4abc9491589))) (q (q (w 0xc341c9c3c70ff6 0x11a415f4ac7916a 0x1e2c37542bf87ae 0x1e0446e8a2a8dd7) (w 0x2b26139872e8f17 0xb32565c43d13e9 0x1d3438c8acd85e6 0x21cc0184acf8c82)) (q (w 0x1e2c51b4031878e 0x269a3c5cabb0f02 0x24ac1cc4873822e 0x24ae2b787d1042a) (w 0x269e19183a50535 0xd9246fc8df13e5 0x27644e2806707f6 0x20a1fdc54d092e)))) (q (q (q (w 0x27ce18089f11112 0x273e00189cf1265 0xd941fc8343093d 0xc9c4e2897d033a) (w 0x78a1a1c9cf1012 0xa1c1fcc42507fa 0x2024499894301e2 0x9a21fec9510122)) (q (w 0xff41a144259276 0x7f442a434392a2 0x66c3c688b087fb 0x1e3652789f4893f) (w 0x24ee04c80930b1d 0x16322a9c55304a5 0x121c4c949cf8132 0x293e04d88089327))) (q (q (w 0x164a4a6c19d1299 0xce45124abb8132 0x124a512c32f04ca 0x1eba568c0b90176) (w 0x289443e47af862e 0x5b60fd816c944b 0x2b4e0ce876d0945 0xa2256ac20103b9)) (q (w 0x1a944a4429f853e 0x289a352c06508ca 0xf2c51c4a2780ca 0x77e0f281de9473) (w 0x160e2c185731401 0x26c4500c37b1285 0x1ba43c186529363 0x40be83c30ce6)))))))) (q (q (q (q (q (q (q (w 0x2540f2820703c6 0x26c404e846d158a 0x1e0e00180f11402 0x20a246bc4ff11ad) (w 0x268a4d8c8d7074e 0x10e2500c7830006 0x126c1d084a510c6 0x7a1d0c4ff0946)) (q (w 0xd341a980390582 0xf2421a83ef0292 0x22e422f81790742 0x45c08a823f0e36) (w 0x240432983a7021a 0x7941038203042e 0x170c40280d501d2 0x14dc0f181dd0ade))) (q (q (w 0x160c0be857b0afa 0x231405789b11322 0x1ba434982290c62 0x1c3c37e87110ce6) (w 0x22f450080010786 0xec04a878309fe 0x7e04e80410086 0x7c1bd839f06c1)) (q (w 0x5e60218380803f 0xdec442401f803e 0x5f42df401f803e 0x3542bd81e30ade) (w 0x45c27f855304a6 0x235c0be8628847f 0xd3601d846b1186 0x8fa1a9c04108e5)))) (q (q (q (w 0xd4c23288bd1186 0x8a4057834d1172 0x41e186730dd2 0x1e4a11fc03b1176) (w 0xf0c33986e9015e 0x78c0f2817d0002 0x25411f80f1158a 0x27401d88bb0006)) (q (w 0xc744a2423f8086 0xe94444836106c6 0xd3641488d6863b 0x5e411fc31d047d) (w 0xd8c18f894482f3 0x1c421d0c88906c2 0xd4a1f7c72f0782 0xc48e43538086))) (q (q (w 0x14de13187e8886b 0x154e39983c10e29 0x2c405683b50c49 0xd8c456836710aa) (w 0x260c00d81e50b12 0x7c040826303d2 0xe8423485530076 0xfbc020823f02f2)) (q (w 0x10d41a9823f08d2 0x18d21a9c179047e 0xb4c24245838782 0xec33481050212) (w 0x260c2c48891032a 0xbfc00c81e30036 0xd4c0bc801f0742 0xf044d9401f8082))))) (q (q (q (q (w 0x7c21a410593b6 0x2b1200fc179047e 0xcbc14380f107f2 0xc11f894306e6) (w 0x11840bc801f122e 0x304452401f803e 0x6ec4a68471003e 0x7c0dd894d116e)) (q (w 0x22920bcc4690213 0x22dc00f819d08d6 0x269c00f810902f2 0x11c424f80008213) (w 0x5e64608381003e 0x13fc20081fd124d 0x67419384a2847f 0x5e400f8809050f))) (q (q (w 0x11a40dd42ff8212 0xc9c40442ff85fe 0xbfc00f817910fa 0x59c30141098212) (w 0xbfe238876c82f3 0xd721a9c02d0559 0x1dd432942e585ca 0x1ca41e187188743)) (q (w 0x170e00f8a4e87f3 0xf0c38883a10e31 0x7c04d88b68743 0x281404e86908c07) (w 0x8d443c860b0ba6 0x11a42dc84710d12 0x15e42c5858f0796 0x11a43ec858d0b72)))) (q (q (q (w 0xa8418646698752 0x1efc04c80008d13 0x1dd62e188c1003e 0x202417f82e706c9) (w 0x2892173c775003e 0xb9c1c0887d00ce 0x42600f81090b86 0x1fca173c6030701)) (q (w 0xf0438d42ff846a 0x11b408446038e72 0x7f442e88fe8eeb 0xf0c38c86e90e36) (w 0x22f40b3809d0002 0x22fc084846f08ce 0x1eec3ef8381074e 0xe041d283a304d2))) (q (q (w 0xe8c13488d30eea 0x11843ba8381074a 0x160c31847758212 0x26407783fa8b07) (w 0x1dd400f8809138a 0x2641a143fb8212 0xdec1bc87e91012 0x1dd400f83fb078e)) (q (w 0x19c42343fb8212 0x19cc1e086768eeb 0xfec23081088783 0x3bc4e2884687f7) (w 0x7c1b989f1092e 0x1dd23c1c10907f6 0x170c3c18361003e 0xbdc1428892803f)))))) (q (q (q (q (q (w 0xb9c1fd8109003e 0x125a00fc10908da 0x5c4493410993b2 0x227419e82e4850b) (w 0xb9e11a887885cb 0x227219ec4ff0c01 0x41417f43fb8996 0x37c2ae41058c06)) (q (w 0x126c0f483ef02fa 0x1594232846113c2 0x239c3f9857b094a 0x7c4558603046a) (w 0x27437d42ff8782 0x188a24bc829046a 0x2b408244cb815e 0x219c23383ee820b))) (q (q (w 0x2b4473857f0ee6 0xdf445681f506ce 0x180c040801f1156 0x7c50b86d28b87) (w 0x13fc29686fc8c03 0x1a1c43c86a28a5b 0x1dd417f85528eeb 0x12c425781050a5a)) (q (w 0x15f440284f70fe6 0x15fc3b984d9046a 0xed41e080ad11ce 0xd9c3f486031112) (w 0x285404081f509fe 0x416300837d0fbe 0x4142e1845f0aa5 0x22241da83c10fd2)))) (q (q (q (w 0xe02082c3c7142a 0xe82082c105112e 0xf0c38d42ff82e2 0x2b405886248783) (w 0x30406584cc8a5b 0x6ec2d883270086 0x1fa408287fb08da 0x291412b87528b87)) (q (w 0x1c603884a713ba 0x19ec21e84010679 0x5dc11a84e10cfa 0x1f7c01f852d00e2) (w 0x1b34056885480e3 0x1c4342875d0e9e 0x11c43ef801f073a 0xdf423684630d76))) (q (q (w 0x170c08283c706ce 0x2ac0b487ce80e3 0x1a0c01f86cb0c82 0x1f7c35d875b08e2) (w 0x1d541e3837d08c6 0x1fa408280710ec6 0x5de265864480e3 0xcf631e80b10cbd)) (q (w 0x1c603884690209 0x231c391880302f1 0x118c236846911a2 0xd9c08284711192) (w 0x2304394801f078e 0x1fa43eb410580e2 0x1c644b8071020a 0xe04082c379078d))))) (q (q (q (q (w 0x414038417980e2 0x10c04c88a0820b 0x23040bc8105030e 0x5c42884105803e) (w 0x8fe0b8823e82f3 0x19ca1e0c3c10e55 0x1c5a265c6750786 0x1c82288c7270786)) (q (w 0x16c21d0c4670742 0xe9c4f085c3873e 0x219c1d088b88c03 0x180445f847710f2) (w 0x20143b984f709b2 0x26242be857f0a22 0xf04056849711ce 0xea43ef83f90996))) (q (q (w 0xf1c1b38379074e 0x7c27f87bb073a 0xe86082807104ca 0x118c1d043f988da) (w 0x6ec1d385c2892f 0xe84038826508d2 0x19a2038c3f9020a 0x41423680430136)) (q (w 0x1c603884970742 0x1c603883a70209 0x7c36a83c30da5 0xe86536863a820b) (w 0x18bc3748a6d0de9 0x18b453686de87f3 0x17ac37444978da6 0x7c0c383c300f2)))) (q (q (q (w 0xb9c37d44d9820a 0x170e33786f30dea 0x1c8c39282e70e55 0x1f3c46845eb8cea) (w 0x2ac1c084631186 0x19d4238803f0c66 0x1c8c1598a490fae 0x1f7c1bd88c10702)) (q (w 0x180603883c7071e 0x1806300891300e1 0x1c41e3837b135d 0xf1c1c588970c02) (w 0x20c134407180e2 0x1c416783c50702 0x180603883810f62 0x1f040468107005d))) (q (q (w 0x8fa301c071078a 0x239211fc07105d2 0xcec44f4669863e 0x180403883c506c2) (w 0x95c1d886748d97 0xebc39542579182 0x7c3f881f104ae 0x18cc17d88d10e46)) (q (w 0x2304300889f05fa 0x2304365872900e2 0xb94236860084af 0xdec44f82fb05f2) (w 0x95e038860104ae 0x1f3a172c9a900e1 0x23443918171015e 0x1c417e863305f6))))))) (q (q (q (q (q (q (w 0x230430082e50cea 0x1fa439542e584ae 0x180417c825705ca 0x225a12bc0711182) (w 0x95c172c0710f62 0x225c3b282a085f7 0x5e2365c071074e 0x22fc45d8179846a)) (q (w 0x22e41e088a913e2 0x1c417d82e90996 0x95c1d483a3074e 0xb3c12b83a30fb6) (w 0x1484127425780e2 0xf1404188a885f7 0xef2290c38100e2 0x1c416783c50106))) (q (q (w 0x8fc1f742cf8702 0xc1c2c184670162 0x95c03882cf0d76 0x20604085210aa6) (w 0x14b40c3846705fd 0x27c43b288bf1176 0x1c400f88971152 0xea41d187df04ae)) (q (w 0x132c26c8510847f 0x2041d4823f05ca 0x129450d40818fbe 0xa8c52984e303ca) (w 0x27c445d80ab00e2 0x1b2c1e084cb112e 0x20430083a30752 0x20603883c50fbe)))) (q (q (q (w 0x206040809d0c01 0x204055c46904ad 0x119c00d82888103 0x95c03885890f62) (w 0x32a038c0810702 0x180c1af88370036 0x2041be809b073e 0x8fe22f82568103)) (q (w 0xd3442987b5101d 0x22f404a84cb015e 0xec02087671176 0x1bf4387810509fe) (w 0xf0c37483c10456 0x8fc45f801f030e 0xf0c34a80710102 0x26c00f8081030e))) (q (q (w 0x70441b401f80e2 0x1ca040c08b011e 0x1ce045808f0382 0x11a4038809d003d) (w 0x97c2e7401f84ae 0x7c1d3860080e3 0x14b40bb401f8156 0x193c056866e8157)) (q (w 0x5de00f877e820b 0x8fe28485030eb9 0x1d5c38d85c70e71 0x95c283825084af) (w 0x15cc2b785b70af6 0x2b0c3984257842e 0x140c282875a8513 0x1f4440289b6859f))))) (q (q (q (q (w 0x95c30c857b0afa 0x141c38c865303fa 0x1c341bd837d0456 0x95e00f87130e36) (w 0x19ca172c01f1221 0xde435d8653015a 0x2b433e42ff86fa 0x7c3be434d8cba)) (q (w 0x195c056867686bf 0x7c11685228703 0x16dc2e343a3856a 0x7c28289588783) (w 0xfbe11582888787 0xd84265c30f0c29 0x13fe3e486ba89b3 0x144600f856714b1))) (q (q (w 0x14864f083e713c5 0x14822a9c66913c5 0x1fdc494452189fe 0x148e15a85228acf) (w 0x113e00f80df089d 0x15ec2be856f0acd 0x15be20e89628acf 0x14422b9c22b153d)) (q (w 0xf0c33e45838456 0x5c431d43c38cfe 0x148416785828b13 0x149e00f85268b07) (w 0xfba2e7c8851011 0x1484167858311f6 0x8b42884601803e 0xc1e18383c68a23)))) (q (q (q (w 0xb822b3c01f0acd 0xbbc233872f04de 0x161440285a1077e 0x1c0428088f10ef6) (w 0x8ac386869b0e5a 0x1cdc39982cf003e 0x9be29086010b06 0xec41da8a0709c5)) (q (w 0xf0c11584f5094a 0x23c428888050ae6 0x119c00f826f0a42 0x242c4bb8aae8787) (w 0x160e11585a68ae7 0x15ca2d3c9ef113a 0x7c47888050b06 0x7c47888050b4e))) (q (q (w 0xf0e290826f0786 0x1d4433f8a8b0745 0x23ac35d43a3841e 0xd8c4b886ba8ae7) (w 0x1f542e34583813e 0x141c1e145a790f2 0x138c1f984988787 0xfce19d834506ba)) (q (w 0x9bc1f9857313c5 0x27bc302889c87e7 0x8ac29087330a0a 0x7c13783c307e6) (w 0x12944208a7287e7 0x18d427181e502e2 0xf1c4f882a314a6 0x9bc1f983b10d76)))))) (q (q (q (q (q (w 0x8ac29087330a0a 0x136439c426f8786 0x9bc290875d0a1a 0x8fc3b1426f803e) (w 0x95e17f82568787 0x59c1ce856714e5 0x11841a183a30456 0x141c1be846f00ea)) (q (w 0x9bc233825706f6 0xfba12bc01f041e 0x239c2be880508c2 0x195c33b81fd015a) (w 0xdec23382570e6e 0x9bc51e826f06fa 0x21ec193809e84af 0x28f412b820f05ff))) (q (q (w 0x113403a425784de 0x23c454889328687 0x24ca1d1c01f0d2a 0x171c1cc85b9061e) (w 0xa402a43ef803e 0xad42d743f38846 0x15fc436892a8a43 0x7f405682510af6)) (q (w 0x1a1439c88290a16 0x28f43b18665003e 0x9bc1b3837b06fa 0x7c1cc425784ae) (w 0xe6600f861484df 0x159e1d788a9078d 0x2a5c318460184ae 0x180e00f86730e2a)))) (q (q (q (w 0x18d4302c40114d9 0x179439b872f0e66 0x185600f877f0732 0x19cc32980ad0c05) (w 0x19dc4c886348c07 0x7c28083990b0a 0x11bc30a46cb90ee 0xc3c30186cb00ea)) (q (w 0xf1c4f8829906ba 0xa644c24603803e 0x180430186158f76 0xedc3f483af0766) (w 0x142c38c460184ae 0x183411485228c07 0x83c28586830eaa 0x142c39b4523803e))) (q (q (w 0xedc23285228c1b 0x1804301860d14ea 0x7c26c452384ae 0x180622f8a7489b3) (w 0x1cca26cc52309b2 0x8a422f846b0686 0x7c12b83b70cee 0xd721a1c52309b2)) (q (w 0x7c1e382990996 0x18d21aec2570fd2 0x19dc4f884d9815e 0xd741d783b7078e) (w 0x95c29183430c02 0xd760b3824e8687 0x1aca291c2a30631 0x95c1a186018976))))) (q (q (q (q (w 0x1ace1bc87e88687 0x95212bc34304ae 0x7c3b84343873a 0x141c28587628d97) (w 0x23d40cd89408d9b 0x20e04189e28e1f 0x11840dd84cb0b61 0x7c36680830682)) (q (w 0x16c41e485208997 0x149c305830f0ba6 0x19bc37a82350b86 0x1b3437486f30df6) (w 0x170e00f86ac8a4f 0x174e00f839d0d59 0x1ae42f646ad8d9a 0x1ab400f84e10c2e))) (q (q (w 0x26449f81088bdb 0x7a41de85ed0336 0x27bc12b852708de 0x2b432441098996) (w 0x2aa3b2c58f0d5b 0x2643b287718076 0x132c29381090ecb 0xfbc1d1410984ae)) (q (w 0x16c419388f1102a 0x1b3408481bb003e 0xaf615e871a8213 0x16e434a82350b4d) (w 0x22144e7893b0fb2 0x149c084837d0132 0x186a084c4cb04ae 0x42608483278676)))) (q (q (q (w 0xe8e28081f11209 0xbfe084846705fd 0x20221f7c2f3124d 0x278c1be85ed1476) (w 0xef423581e90132 0xc9c17f845f13de 0xdf43b241098212 0xc9c17f810913c6)) (q (w 0x1c3c1d186d68213 0x1b3423081bb064e 0x1cdc12b86ed0e72 0xbfe00f81090cee) (w 0x2b432b837d0105 0x20e084867705fe 0xa2217fc0af1099 0x8d4366808311f6))) (q (q (w 0x7c08487390cee 0x7a417f844c8107 0x20c22f873308d6 0x1ce43768677046a) (w 0x7c4f782570212 0x42616783c28107 0x1ce20f4c1ef0cad 0xdec2a942898a0e)) (q (w 0xb642be40838106 0x197c0f786de859f 0xb6611a87ad11ce 0x18b217fc7cd0f59) (w 0x2fa1d1c63901be 0x1bca04bc79f012e 0x13fa1e1c6e911c2 0x15ca265c083147a)))))))))) (q (q (q (q (w 0x15ca293c083147a 0xbfc43c455386f6 0x24c08483c285ff 0x6ec1f385b1061e) (w 0x20c12b84cb0a4e 0x42404986ec8213 0x138a084c08304ae 0x182c27884a5053a)) (q (w 0xd8418783970fa2 0x141400f837b0d76 0x1bec37a82b5087a 0x95c04986e90de6) (w 0xa7604184cb0212 0x25aa1e1c5070aad 0xdec35d8ac1094a 0x132c39985050e62))) (q (q (w 0x20c084829d0e72 0x18442c84109803e 0x13bc20089f512f2 0x277c37881b3095e) (w 0x17942ff8467077e 0x23c43bf88050af6 0x1bbc34786cf03e2 0x1bec37c85030dce)) (q (w 0xa3422f801f0dea 0x25f42e741b38d76 0x4240418a3d0366 0x22ba0d9c2570dd2) (w 0x24c0d9429d83e2 0xd1453c41b38106 0x59c3fe44cb8676 0x11ac03a845f0dea)))) (w 0x1bc400f86cf0a0e 0x154c08482570df6 0x20c0d980930106 0x213)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362820694),(2,98967590600839),(3,8966099522201434030248),(4,80274013601808),(6,10847144907794660253719),(8,481918149437292591),(9,15975195640698585022471),(15,95),(16,1859759),(23,14027128969),(24,7674638260566769148044),(41,100953940049925980071526479),(49,116560246309013),(52,9003105606937009922230),(53,2028404386284037923462673126735878),(55,16645005501),(56,32040297801453765893636102),(57,7969948288735704662152),(58,11677712430),(64,14496768136),(65,9298253507720262566044),(75,8965964399369407144070),(85,85772108693537),(94,11208376454),(95,11476811910),(96,12013682822),(97,15234908294),(98,14905419600110310195234),(99,11342594182),(100,11611029638),(101,12147900550),(105,37783396502000237560561704),(108,13490135185),(109,13208413748962376736809),(114,10846928735012546469894),(115,123617129618052973334986786),(121,599232499111769452597506064552),(130,837755302798901281),(132,9298253507720262566070),(133,963856087935885329),(141,13355924648406880313355),(142,247605539200129040543652315146),(143,10994736881380184383498),(146,128654538801323),(158,139104596893867),(177,13577348635934796931113),(182,11806492734449621663761),(185,8892393620597372199057),(187,3383424),(188,4612194984014521802769),(189,31435871654542306642878486),(195,117660227911766),(199,282280554095039643588122443794),(200,2312442300355490579888528234397714),(207,133603213598854),(208,950361788171845811),(209,1089971177462849682),(210,9298194954321929101383),(211,1116992773615460380),(217,9298276039462496166094),(218,972892431967264916),(221,15705358563),(226,1094498966950027442),(239,100617259786279),(244,981868287690743863),(245,117658012532764),(249,63145794043468081231188187460934246448),(251,11806461172968749006865),(255,1139547609419415733),(260,1121529912375025817),(269,9335174031210683580598),(271,12550856875),(283,2515266397298923014271456770277404),(286,9335174031210683146397),(287,138554572284025),(288,38689869460746878073749542),(299,1094494570648551483),(304,14499591248083033849922),(311,23220412498),(312,16980582617),(314,16617114724944771795730637837180223498),(316,12027664488512367419398),(317,12027736550504451858438),(322,38689795660247137419264017),(323,1094498968694874259),(324,138553095888986),(327,136903694680217),(333,14430126284),(334,1042418960044743255793500348454),(335,1035941177348661382),(336,1135044011537080521),(341,1121529913046163637),(343,1090000867967713355),(345,16980582607),(350,1135020366264647741),(351,8929287110394730086570),(354,13429788193594314154028),(356,108202661326189092844003375),(358,1504258906229702735),(359,1445790179151290428),(364,6490965339399124697388582078513181),(365,12322906976431257542726),(366,4722789852024097996817),(370,68723436552224),(371,1711436585461702685),(381,1661898635270881328),(383,38690238422652146770370592),(385,132505379938449),(386,118761685852295),(387,14497161361),(396,16980582608),(397,2332724719933924086383570313297926),(398,14698602631),(400,118761685950611),(402,8486488680436113498246),(403,1761493),(410,921139219441970303187357696050),(414,1080947483117223969),(417,96723215973969597569564704),(422,1053928084913078305),(425,4706053881015717925517962442309766),(430,11806492730052850417711),(431,2842752),(442,111225898279992691517685777),(443,119311441690777),(447,136903761952921),(448,981870490875019297),(452,1135044011537268952),(456,1777873),(457,1117010369292337304),(458,819738704729284624),(460,8590680146),(462,136351656902713),(464,111229809129352856005836879),(465,8486322008206566809616),(476,76473745663672971553325268),(477,113652604392412726822567977),(479,63144820480378256494269469948987801634),(480,235852425551951),(481,16913399937),(486,194620672491619),(487,194621209395299),(488,1441220604195176496),(490,16242262243),(491,1090000867967975594),(492,108203104088588605979025455),(499,16309305557),(503,316946806048740046140057321489),(505,5030634340138847922045896944132236),(506,63145348290971402350547985950191345693),(508,111230030769545052141977658),(509,76171514204273412018995400),(510,36574175471422334178689049),(513,11843386218203491139632),(515,16711393425),(519,2271889873848535090615370251567138),(520,13282196222757367849000),(521,13282196226605859799080),(529,74962293209714411527602344),(530,8523368657785053659340),(536,1914089222441615402),(538,133055538454663),(545,8633923006042299809964),(546,133605831123122),(549,13429788191944845393964),(550,508958438966288416),(551,576517380843626538),(555,1085495067303846033),(556,9335151511563211866284),(558,1135039063399211180),(572,1116992772810154000),(582,13651113095330339184727),(586,1089973376687325330),(587,111230030769542853118722102),(591,8966153550553756844166),(597,549957784193497929607120731413282958934050),(598,9335151511563211866289),(602,792356585258722914493660520480),(603,7627107077052457967525339045756980),(604,10884029392041627942946),(609,1139544311555596466),(611,76473745650166568704188588),(612,626472622208523650349258932396),(613,133604958494903),(614,9298276039463032750258),(616,1914089222441812010),(620,981863889644036125),(624,1135039057962598461),(636,9335174027910873489609),(637,134702859387036),(639,16175005853),(640,28992077918),(647,14351864145614343323654),(648,8965694149300729634845),(649,14499438098204019736582),(650,14315123789751604543522),(651,963869287847886934),(652,14942159955973048975366),(653,15089733908562725388294),(654,15089887040847405711394),(655,1896072624640409638),(656,109412398870107956041179215),(657,139104932929737),(658,3547451),(660,14499591230488700059682),(662,85771570913305),(663,3318029),(664,3481873),(665,3514641),(666,3547409),(667,2072781),(668,3547421),(669,3318049),(670,14647165183078376472610),(671,14794739135668052885538),(672,126034796609696959604080660),(673,3187043),(674,3187015),(675,1139547611231617208),(676,136904768684089),(678,1089998115900416135),(679,3186987),(680,3219755),(682,2580783),(685,3547439),(686,1396182408629731366),(687,14315123807345938333762),(688,3219821),(689,255044061059643080644877484079),(690,3383607),(691,16980517080),(692,3449143),(693,136904768684149),(694,3547447),(695,1121528812863414441),(696,576512433376944178),(698,1711436585998639164),(699,1693423836756484184),(700,126453636186214),(705,981903480452497554),(706,3547457),(707,14942313105852063088706),(708,1053921485226065969),(709,133050705952882),(710,131951194325104),(711,85771705958428),(712,15052993570294320398402),(713,136349240836216),(715,96725208226819958320259104),(716,12359895052267089952816),(719,13577744960948678754352),(720,3514703),(725,3514711),(726,2810159),(727,13356005721448725102666),(728,9298276039463033012434),(729,3039579),(731,3514715),(732,128652659441770),(733,9298280542513911234761),(734,122408203798455938494070850),(735,11585037196439035723823),(737,70372771168288),(738,35063091988392191936053318),(739,190222692999247),(740,1121530461929537689),(745,9150404799263593168928),(746,3416427),(747,3481963),(749,792357796324418884868403224608),(750,13577380161132188794897),(753,810742502202146832),(757,114857251103395489003044950),(760,1139547609419653304),(761,1117021357562339383),(762,3449203),(763,35063091961365645899743306),(766,100949254004974105169363023),(768,139104933011672),(769,136353267327054),(770,13577348635934461648913),(771,1121529914053157077),(772,1562800753113423946),(774,136354072633434),(775,9003105606939157643476),(777,1666466566462398514),(778,118211191840921),(779,112712156160054),(780,11806492736649853075488),(782,1121528264047370440),(783,38689869442725882091987023),(784,37783396497502685851615326),(788,12282380423),(789,14020102025498287628317),(804,83572682702872),(820,136905506873557),(821,9335174029561080512725),(835,2535600816102142132265419658395682),(836,623997044361407779714067169424),(838,100065357119542),(840,102264380375098),(842,113259496652878),(844,1135006073687965820),(846,119856566419546),(848,2312442300053332916468614301057042),(850,1085493966315610246),(852,264950604278852041168223092815),(854,684627416702001181),(855,11806492700365767835677),(857,16980320471),(859,1441220608355901472),(860,4464621024276342235168),(861,1638557),(864,14905419600110645796898),(865,827016490278240978391689519178),(866,981904030141407378),(867,282280555164959807612756787240),(869,70372771102752),(870,16913465473),(885,9150548933144977547322),(895,1053967119656738962),(946,102814807425057),(947,95667176218673),(948,196819561537571),(949,1441220604195110944),(950,1035943925054292115),(951,2941249),(952,85772108619809),(953,3449209),(955,3383599),(956,108202698242195238399959087),(957,28723642462),(960,4722911475605470642232),(962,9187564044322335940742),(963,4722911482202540408888),(964,3481959),(965,41875712504042078660114793304267882552),(966,4103501831972760588003893858323376422833782818),(967,4464634545523806421080),(968,12282380345),(970,38689795660254835544285201),(971,38690090848697360352673840),(972,11142297321521979711530),(973,133603213639863),(974,37783101309046964621803567),(975,1094478076094898346),(976,1441214006924009504),(977,4722789852024635015190),(978,1116978477548412987),(979,1080949679992578107),(980,1360145915297792047),(981,136128068501605072126751667825461067702278),(982,11806492730052850343968),(983,111829881547431942942285874),(984,14430118089),(985,2170465435547780508135207559380998),(987,136904768422041),(988,1139547611231568050),(989,13960290457),(990,16175005903),(991,117657543163990),(993,38690090848697360352739384),(994,3481935),(995,1121530463204606105),(996,16175005897),(997,14295441544),(1001,3416379),(1004,138548264091772),(1006,16980312271),(1008,28186771550),(1009,16980279496),(1010,16980320409),(1011,16980238489),(1012,2072776),(1013,3481903),(1014,4722636729636834631718),(1015,116562259992776),(1018,1414193508939948087),(1020,3449175),(1021,1745104),(1022,4722830405312002261039),(1023,238047489024038),(1024,188569465774118),(1025,1117010367546572857),(1026,3416445),(1027,819739253143093302),(1028,12282118278),(1029,12550455386),(1030,1139547611231699122),(1032,3383631),(1033,16980517073),(1034,3416411),(1035,3357703786016606339142),(1036,139104932995305),(1037,1139547611097399480),(1038,9187528005075795230806),(1039,136353804197974),(1040,941352386000977974),(1041,1139547611231748312),(1042,8486484121853924925523),(1043,8929260079443331440723),(1044,138548934582331),(1045,563001633689305117),(1046,1035930179346415677),(1047,1089973374874959933),(1048,102816552108086),(1049,1135035759427665981),(1050,13208413754460270542886),(1051,1474709),(1052,3481969),(1053,11585118287070851620893),(1054,11806492698715896414225),(1055,8486484158686758821927),(1057,176475643273266),(1058,13208332681419566997542),(1060,2089335797133173826439968242941962),(1061,2028466290842674116885172300431366),(1063,3416435),(1064,1360145915297783846),(1067,101167351095335),(1068,13651153631026661179442),(1069,136349642858551),(1070,8855491110951476633678),(1071,16980517017),(1072,13208332681418425950255),(1074,11806492734450561318944),(1076,1117005969499996217),(1077,38689574254271261716135983),(1079,9298086821201158496334),(1080,4612194984015461744688),(1081,1072111691360831840131811246127),(1082,131953073455153),(1083,131951059410991),(1084,1711436585461702716),(1085,126458267320526),(1086,1035946125889749126),(1087,14430101705),(1088,13577366650333239574576),(1089,3449191),(1090,14497276039),(1091,14564294856),(1092,14564384972),(1093,119860928921756),(1094,16711885004),(1095,810742502202245148),(1096,136351858401432),(1098,238047489024042),(1099,1794248),(1100,136903694680169),(1101,136903694032953),(1102,9187577558973267247304),(1103,14228791503),(1105,1035929630799093894),(1106,1035928531555958918),(1107,1035928531287302278),(1108,16174973137),(1112,133603213631654),(1113,1769677),(1114,136353804820632),(1125,1053941280395296874),(1126,8486186851289478258712),(1127,108211921663782136048042022),(1130,15089999657227509891106),(1132,136905573990569),(1133,1094498968359362743),(1134,4612231017210527285304),(1135,63140865388220204789723465664258441250),(1136,576519582283087951),(1137,2028466291749516073564784185065478),(1138,16711868626),(1139,1441220603993653277),(1140,138554371817644),(1141,127008090284233),(1142,14564294809),(1143,1819518574713471015),(1144,27918336094),(1145,900821639964467334),(1146,1099011914909311159),(1147,28455207006),(1148,576512433376944170),(1150,576529479565672542),(1153,576512433309761578),(1155,103366643761299),(1156,114857140314786375599095865),(1157,9187577558973267239112),(1158,14161641672),(1159,13208413754460270772294),(1162,103367400792108542938767439),(1164,133603012305043),(1165,119861130461395),(1167,11806425144171730042905),(1168,16711901329),(1169,4612194984016132948048),(1170,544987235649716256),(1172,1032515441575166157706922516540),(1174,119859250954375),(1175,12281389107),(1176,16711786649),(1178,14020102025498824941675),(1179,190229672345691),(1180,13318999609771288756258),(1181,12550455324),(1182,14020088512500852465771),(1187,1855553418979311648),(1188,12349530259),(1189,8966176069101918019757),(1190,1094498968963309715),(1191,11806479223655571611689),(1192,1507511),(1193,8929070911221921120426),(1194,1085495067505197165),(1195,15503655095),(1197,1121529911972421813),(1198,4722888963654916227154),(1199,16711901401),(1200,102816619479187),(1202,1769553),(1203,1139547609621012695),(1204,1139544862318100653),(1206,8966135548799832473746),(1207,9298276039463032807607),(1209,1139547611231617225),(1210,1139544861915447469),(1213,1094498968963571890),(1214,133605160050835),(1215,133606368133333),(1216,1089990971155439762),(1217,12349530247),(1218,118211191816345),(1219,12618090910408166268998),(1221,8486430115490425069607),(1222,73450582456316567458594962),(1223,1080962878159519856),(1225,69520097640890996618215539),(1226,1360149213027319846),(1227,8855274904080005603375),(1228,111829918476942290041921591),(1229,1878064824006098994),(1230,4722789847626051567654),(1231,11437499272096421175334),(1232,487304290122605574901487157182466651111458),(1233,8929260061856581927058),(1234,11806479189566281744401),(1235,16309248215),(1237,16711811276),(1238,14563909785),(1242,111829881506892948957519927),(1243,7708172342585058639873589943697451),(1244,13651113095330943262770),(1245,563001634427650090),(1246,1089970077414260850),(1247,9335169527061702738093),(1248,9335169527061367193780),(1249,9298276039463032791218),(1250,12282282131),(1251,102816753819818),(1252,76473487157030168680571050),(1253,119861130453138),(1254,1089998668676251814),(1255,131953945788528),(1256,8966135553199758000274),(1257,827014676003959744623006056502),(1258,8966153565948462915718),(1259,11745247248),(1260,12282118289),(1261,9298248997517256466510),(1263,7626800101776549144912080545464376),(1264,1974499),(1265,1135026967362044060),(1266,1139547611231781052),(1267,8486321992267675230262),(1268,8486321976872633163830),(1269,1139513522210095274),(1270,1704025),(1271,138553096478876),(1272,14228791441),(1273,14430118033),(1274,13577348635934797389872),(1275,13577348635934797389871),(1276,9187564045973885362352),(1277,1139547610761617589),(1278,9150639005135377129515),(1279,4908912642396202648349303235002568),(1281,38689574101148324428382255),(1284,9150548930945954291766),(1285,1080981022584717456),(1286,1103483076057931942),(1287,14497276051),(1288,16174882969),(1289,14430109900),(1290,14698619095),(1292,8929061901823173083271),(1294,13208386729564038815782),(1295,13208337187767973437478),(1296,136903426433181),(1297,119860794867915),(1298,73148498570861901555843206),(1299,16309305491),(1300,131953140580464),(1301,9298276032309361516649),(1302,297137347494716228791800496162),(1303,101167351873670),(1304,101167352111250),(1305,1121523863249158325),(1306,14020088512500852023325),(1307,9150675058121249792105),(1308,109412029908202684592807978),(1309,133603213631623),(1310,14564384925),(1311,124806650757288),(1312,842273747646120104),(1313,98967590600871),(1315,247606446115881703097323814922),(1316,16711803037),(1317,113643749955257346237980728),(1318,6899911046515666509959),(1319,14698340486),(1320,117661972979858),(1321,136903225057464),(1322,284758551638698846532605239375),(1323,563016481593081916),(1325,11437499272096421175318),(1326,1139547611231748280),(1327,16711868624),(1328,8633913996085943459883),(1329,9150620988537844391975),(1330,4612194984015730294826),(1331,8855473044873370263623),(1332,1139544311555645621),(1333,11437247068317056942099),(1334,1657386792259280913),(1335,16711614617),(1336,96723363782084074471358512),(1338,16644964481),(1339,119307279974428),(1341,37783101309054662545375249),(1342,136905573728409),(1343,14497210513),(1344,14027038865),(1345,14496800913),(1346,10537345169),(1347,1445718706331541559),(1348,11745247344),(1349,8855491099955487432747),(1350,8855364976073895190575),(1351,14497251473),(1353,91282754799923772919242790),(1354,117659489509462),(1356,117659489140822),(1357,4612194976866287083552),(1358,4722884448507866341431),(1360,891425031574052344718489354278),(1361,1360143716006101039),(1362,11806479219253901197359),(1363,16711884957),(1364,129206978478166),(1365,76473745663672969002844328),(1366,129206978396246),(1367,16711811229),(1368,16175005841),(1369,4125806661722910743014263376384913609589063714),(1370,136903761993873),(1371,238048294428714),(1372,1950117466550525999),(1373,136351992299640),(1374,963866535108722737),(1375,9298212957725321977899),(1376,4722929496602325114974),(1379,74962256217145972794523792),(1380,8486484108109022879815),(1381,111225787635561995961163824),(1382,12322934004626561294353),(1383,827018908129880225243970019415),(1384,203417369329699),(1385,8966153571994233585811),(1386,100617462104217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc1bd897d0b05 0x13bc054809689df 0xdec35d8109060a 0x1b7a041c1b30106) (w 0x238204bc74901be 0x1bb430086f90a16 0x1acc1b0830f0de6 0x17a418383f88153)) (q (w 0x117c37a8401053a 0x1d423386f101be 0x1b3c37c850b08d6 0x1acc3f48973003e) (w 0x95c04186e90152 0x7c49b84248153 0x129449b84988213 0x6ec388840109aa))) (q (q (w 0x23c43b988150212 0x1acc3e487150fc2 0x1c6430188690fd2 0x20c1d783b30e1a) (w 0x7c3f04109803e 0x20c35985668367 0x1fa435988ea87f3 0xc3c14d44ef8106)) (q (w 0x2b4142452791c2 0x197431d840112ca 0xa1633e87470ea2 0x1004057817107dd) (w 0x19dc39787330c6a 0x1d52142c28511c2 0xc1c14287370a4e 0x185442d829b061e)))) (q (q (q (w 0x1acc3f48a750766 0x7c49242858106 0x4241fc82848a4f 0xc1c24b410989de) (w 0x1b7c20088f71072 0x1acc08486e30db6 0xfe453a80830fd2 0xf1a084c01f09de)) (q (w 0x262c14e85e90b3e 0x1c44359840102ce 0x29d438c86d30e2a 0xfe65518748850b) (w 0x9ec08f85510b29 0x54409780dd056e 0x11fc0a982df05c2 0x9ee00f863905e6))) (q (q (w 0x9ea14ec4010539 0x204441c83f91546 0x9542bd85810eee 0x1854183885b10ea) (w 0xa3403a8a750692 0x15fa13dc01f06f2 0x7c406f87a1053a 0x9ec39b872f0e66)) (q (w 0xecc21382570fd2 0x11ac03a828514ea 0x20c084846708be 0xfbc3164257803e) (w 0x59c30a8307073a 0x1b7c3f486b30802 0xecc12b86e30db6 0x11ac03a828514ea))))) (q (q (q (q (w 0x20c084846708be 0x18543b24109803e 0x42404183b30fd2 0x2a604183b70152) (w 0x2aaa084c37b0c01 0x4240544257947e 0x18241cb40a98106 0x2022084c01f056a)) (q (w 0x1fa4359897d060a 0x252a054c0a90106 0xc9c4ff427b8476 0x1c62142c0a906c2) (w 0x7c1aa429d93b6 0xd5600f839a864f 0xd621cbc01f072d 0x7c1ad4359803e))) (q (q (w 0xd5e00f835686b7 0xb8216fc01f05bd 0x7c17142e1803e 0xe6e00f882a85c7) (w 0x1e8a1f7c01f11b9 0x7c3c344ef803e 0x154e00f86208aa3 0x23c2280c01f0a01)) (q (w 0x7c3bd4557803e 0x15fe00f88f68ae7 0x240a2c1c01f0bed 0x7c1fa4595803e) (w 0x1d600f807487eb 0x26ea2cfc01f0d85 0x7c49145a7803e 0x90600f82408b9f)))) (q (q (q (w 0x1e3a2f4c01f12b9 0x7c4e945ed803e 0x180600f88fc8bef 0x15c2304c01f14ad) (w 0x7c53d4571803e 0x185600f8a648c23 0x21aa30dc01f136d 0x7c4384621803e)) (q (w 0x1c3e00f8a9a8d87 0x26723bac01f1251 0x7c3fe477b803e 0x158e00f85628efb) (w 0x1ae23bfc01f11f1 0x7c22646b9803e 0x1e0e00f8a9c889b 0x1f0a3c3c01f0f15))) (q (q (w 0x7c560478b803e 0x1e4e00f87948f1f 0xb723c0c01f0f01 0x7c3cb42dd803e) (w 0xa1644b8284803f 0x1d843cac8130631 0x7bc0bd47978a0e 0x16ac1ac47a380f2)) (q (w 0x1f06283872a8f6b 0x19923e1c5070dc9 0x141c3a747cd8a0e 0x37c40083588f9f) (w 0x20a400847d180f2 0x1c6a008c7570df6 0x119403a47d58a0e 0x1f6e28387568faf)))))) (q (q (q (q (q (w 0x1f44008879b0f85 0x141c0ae80750f9e 0x1f3c3ea827306ce 0x183c26d84df090a) (w 0x118c22f89e108ca 0xe3c3e684610f82 0x1e5c1c2838b0d76 0x461e3888d05a6)) (q (w 0x1e5c00884630105 0x181c22f897e8023 0x463cb80111152 0xd4a041c27306b5) (w 0x54156428b8516 0xe2c3e4401b8036 0x460088353912e 0xebc1d389e10c1d))) (q (q (w 0x206427146078976 0x181e25d860706f6 0x1c8a3e1c7970022 0x28b2029c2b500a6) (w 0x1f36240847f026e 0x82a3e8c1e514f9 0x11bc03a47df8386 0x80c50684e68fc3)) (q (w 0x1bdc3b587608fe3 0x1fde44c847c8fe7 0x1ff63b082350d01 0x2006001876d10f9) (w 0x165a407c0ff1459 0x162a2cbc5850ab6 0x93a409c03b0122 0x146406281e7044a)))) (q (q (q (w 0x35c06e810f022a 0x16142ad815302a2 0x20ae01d858a9033 0x2106045839100a9) (w 0xf5a41bc8370115 0xc1c31f42d185a2 0x1fa4340838d015e 0x182c1df4847876e)) (q (w 0x8ac28081770b0a 0x24c37b484d8a0e 0x1c1c3a0884d10a7 0x211c14687610d56) (w 0x1a0435d8a110eb2 0x1a243af4855815e 0xed43dd82f910aa 0x1a0435d8a11108e))) (q (q (w 0x1b82344c63f015e 0x2064127815303be 0x59c28085850ab6 0x26403286c90dee) (w 0x1d042c5803d00ae 0xec28386ab0e0e 0x1a244098681046a 0x1a920efc8470ec2)) (q (w 0x7c4370882b12ae 0xe3c3af803b03ca 0x77c3ac830b078e 0x5dc2bd46a58d12) (w 0x1c1e01484228d57 0x574409c6ab049d 0xb4c16a86a507e6 0x1a041c788ed046a))))) (q (q (q (q (w 0x28441858a85078e 0x141c34481df0eb2 0x155a0efc8470ec2 0xf444294689900a) (w 0x211e01e863e8d4b 0x214e0ef86610162 0x121422f803708b5 0x1aec15482a700aa)) (q (w 0x1d6418584ff076e 0x57442986c902ce 0x1a04058863f076a 0xde0ef8661015a) (w 0x198405683b70d01 0x7f4352445b83be 0xec44f88aaf0ebe 0x1d8428381770af6))) (q (q (w 0x18fc056868108b6 0xdc0ef86610162 0x77e08b8594806f 0x229222dc2350f59) (w 0xc5c1cc44ff8c52 0x1a9618b83968c53 0xf0a429c3cb0d51 0xc5c40b485588c6)) (q (w 0x6943ab8289056a 0x44230845f12be 0xdec3e083670786 0x141c42a87d50d9a) (w 0x16b62d6835a834b 0xe2240bc15300e9 0xf0c00881a5090e 0x295414443898d9a)))) (q (q (q (w 0xf2c1c483ff112e 0x117c2dd87cf0fb6 0x1f0442a87d508c2 0x1b341e18011090e) (w 0x11841424289834a 0x121c2dd838988c6 0x1b340d282890022 0x11b433540118786)) (q (w 0x1d7a0d2ca750022 0x14343ac42898a16 0x1c9418b87328787 0xee41e145bb8a1a) (w 0x1b36286898e8cd7 0x1bd23e0c7b90785 0x69413447cf8442 0x118c1e382f905ee))) (q (q (w 0xbde0c486f4834b 0x118c3eac38b14e9 0x142c3aa47db834a 0xe143f7831890ab) (w 0x694008846314ea 0x143437a41a58fb6 0x1fbe286867e8fb7 0x197a431c50d0e65)) (q (w 0x143439248678a1a 0xee418b83c290d7 0x21b6435801110c6 0xa22438c88d10a9) (w 0x22343a642898f2e 0x1e437147978a16 0x1902449c50b0cc6 0x20541cb48998a4e))))))) (q (q (q (q (q (q (w 0xad448a83170b4a 0x1e5c40f83a70c1a 0x180c1b380111112 0x117c2308855034a) (w 0xa2614480110766 0xa241e283190021 0xf16285874c8513 0x16a42d2c7c505c5)) (q (w 0x6943018273056a 0x2b4c46d809e8f2f 0xc9c1ac830f1126 0xf1413984650f2e) (w 0x21c440f84610376 0x1acc1c6845f0c1a 0x1fa41d383b3076e 0xa2424387c30c06))) (q (q (w 0xa261b381a50022 0x1f8a1acc50d0e91 0xa243ea8a75070a 0x143438a42898022) (w 0x11ac03a43c5834a 0xc1e18387e88c07 0x16a62d487c505c1 0xd6c03c80810cbd)) (q (w 0x208c1e185bb0b52 0x1fa453a82a50546 0x44144886b074e 0x16ec3e040818a1a) (w 0x7441ad817d061e 0x168c2ce856d0ff2 0x219c0f7807905c2 0x1fa453a80810f76)))) (q (q (q (w 0x206008886b074e 0x119c084c1090ea1 0x105c41183c30b76 0x1b7c040827306b2) (w 0xe9c43187e914ea 0x1434008828910d6 0xf5443681088103 0xd6420b84671046)) (q (w 0x1fa453a828904e6 0xe9c43183af0a1a 0x212a084c86b0022 0xd6c1b5805b00ee) (w 0x261c4338491072e 0xf0c10384a50b76 0xa2441184e909c6 0x1fa4146873f0d4e))) (q (q (w 0x441d388630a1a 0x9ba03bca7510d6 0x441d388630b76 0xd641f483c90cd6) (w 0x220c03b83ff082e 0x167440a884f0ff2 0x20408482e10b36 0xe9c1d787e914ea)) (q (w 0x1e7c3ed40778022 0x88c11486df021a 0x156c12683f902a2 0x1d443a85cd0b0a) (w 0x6ec1ac846b07d2 0xee41ff84170792 0x29d42a3882303ca 0x2bc1d783a70fd2))))) (q (q (q (q (w 0x143414483070c7a 0x20600883b70fde 0x934366822312e9 0x16140f2820310ea) (w 0x1d442e684e708d6 0x171435483e9094a 0x18f405783a710c6 0xedc3f78289060e)) (q (w 0x1fa453a841f07fe 0x1eaa084c50d0022 0x261c1ad80e106d6 0x16842d581530b3e) (w 0x1a9c2e685cb0ab6 0xecc15f40e18e7e 0x782126c011074e 0x1144126813d09ba))) (q (q (w 0xfb406a87f10d9a 0x11ac03a887501c2 0x69408483cb0ea2 0xc1c1d38863051a) (w 0xffc1ac83c30512 0x443f48a75083e 0x1e8c36f40e18a1a 0x1d4423580e100ea)) (q (w 0x218c28683ff10a6 0xd641e18011074e 0x81400d828a81c3 0x1eec144830714ea) (w 0x443f4807705d2 0x16b41fc401b834a 0x21d400d86df00f2 0x13a4183846b00ea)))) (q (q (q (w 0xe9c1e185bb01c2 0xba43dd88670102 0x21ac28687e900ee 0x6e008828914ea) (w 0x1d4415a83cb0b05 0x38427184a50036 0x218c53a828906b2 0xba43dd886710d6)) (q (w 0x16ec28687e900ee 0x441d380810786 0xe5c2d285b48037 0x6c2338751056a) (w 0x218c04083c30b76 0x6e2868011074e 0x273408380170059 0x105c41184e9055a))) (q (q (w 0x6c135827306b2 0xc1c03b82e90f76 0x443f48a750512 0x1ec418c401790d6) (w 0x4453a87e9002e 0xa242b38010802f 0x27fc1954017802e 0x16cc137401b898a)) (q (w 0x11a016c17d0922 0x159c1e240778006 0x460088289002e 0x9ba00bc177128d) (w 0xc5c1ad4081862e 0x41e008817681c3 0x170a084c0030929 0x5dc2f2413d8446)))))) (q (q (q (q (q (w 0x442ab41a58902 0x15ca137c815049b 0x4427742898022 0xd6a156c1890517) (w 0x15b4280432b8b56 0xdae34484f286b3 0xa221e1c0110bd1 0x59c00b43c58b56)) (q (w 0x14e02982de87ab 0x1b2a1fcc99b0aad 0x1f142bf44dd8022 0xd522c1c2df09df) (w 0xad416f859b102a 0x1c94179846b0e46 0x153c08f815100ea 0x6bc09a80fd0a2a))) (q (q (w 0x94c12a804f00a2 0x1c7c2c2855b0a6a 0x11d410780110d2e 0xad415b800105e6) (w 0xd422d844a81fb 0x31429e852f0bbe 0xd609c8255035e 0x47e0a983e51559)) (q (w 0x14cc07f8035009d 0x1ddc2bd825304aa 0x11ac35e811f0ab2 0x17bc170837508fe) (w 0x1a5c38f80fd0b46 0xadc15882f30022 0x19d201ac2b50e46 0xd4057804f8126)))) (q (q (q (w 0xbcc2c140358002 0xffc2e7872281fb 0x1ca444e84e308ce 0xd1426587270c12) (w 0x180a08fc2350e4a 0x200a09ac72502ce 0x93c1ff81e509d6 0x140441c85850902)) (q (w 0x1c9428281350afe 0x17aa09ac72b046a 0x19d408f81350d12 0x141413483450d76) (w 0x9943f4872b0e4a 0x47e174834104ce 0x401d80990f7d 0x4e6218857e826b))) (q (q (w 0x18cc08580930001 0x284435d410b826a 0x5a401a80fc826b 0xbe438e870b0a0a) (w 0xedc35d83a90e56 0x18cc54a86bd078e 0x29dc09a8725150a 0x6fc51940358142)) (q (w 0x1cac11d89e481fb 0x9520dfc43b087a 0xffc0f281bf0806 0x236427184e70a2e) (w 0x116444680d10216 0x99639284bb0766 0x6fc39589fb0a2d 0x19520dfc43b087a))))) (q (q (q (q (w 0x7bc2748375871e 0x1f7c274440383ca 0x175c2bf443189c6 0x1cac282842f0997) (w 0x11d41108459021a 0xf240cb84bf01a2 0xaac1e98723037e 0x3f2067c187019e)) (q (w 0x61c15580cf07e2 0x3f6085844c819f 0xaae21e850506d5 0x88c23780fd0d79) (w 0x59c201801681fb 0x443f084190216 0x1744208436b8daa 0x20e40f6851d08fa))) (q (q (w 0x11342bf80170462 0x1caa1f8c1670d86 0x1c8c0df83f104ca 0x1af4008816708ce) (w 0x42c34b871f030e 0x133c1f184750daa 0xdac28b812701fa 0x1af2067c46f019e)) (q (w 0x1b54085846f0d72 0x15fa067c0cf0e52 0x42c00b40fd8f12 0x440b3877c837f) (w 0xdae35e86d504cb 0xfba1f8c0110ef9 0x104639387291006 0x2abc1c782d90ce9)))) (q (q (q (w 0x42c1e383670822 0xb6628085850d7a 0x5a436184690e45 0x104617482fd0c66) (w 0x10ec391810d055d 0x11fc361815105be 0x20e4280855b02d2 0x27c2157c57f0f8a)) (q (w 0x1c2c1578633023e 0x61c16c82e90822 0xdac39080cf08ea 0xc62067c0110d7a) (w 0x1ae439487e914a6 0x1b5408580cf0e56 0x3643f440cf8d7a 0xabe28683d4823f))) (q (q (w 0x33c0f286bd0216 0xb6602d8190819f 0x1fda1b5c46b019d 0x139c25284f3048a) (w 0x441b58723087a 0x182c2f2880303ca 0x200c1c7872b020e 0xdae36a81ef0caa)) (q (w 0x13a438583ff14d9 0x33c08f863308e2 0xdac1c785e503ca 0x1b540f78655020e) (w 0x2af412a436b9006 0x441b5810b0af6 0x33e0088177019e 0x13721b5c0d1098d)))))))) (q (q (q (q (q (q (q (w 0x33c54c44118446 0x103e07d840e8833 0x1c9225fc1c91541 0x1952263c0cf0616) (w 0xe6c0f78675006a 0x57436a810b002e 0x1c8c07e83d8806b 0x5144a940fd8e4e)) (q (w 0x10bc08688e901a2 0x1c8c1e581870876 0x175c39384610e42 0x33c392845f0afe) (w 0xe6e0ae877c828b 0x3f41ff8145090a 0x1b5435e84610e42 0x1064067872508be))) (q (q (w 0x11841cd8720828b 0xad41d3871c8737 0xe6c242843b085a 0xf2c231870b028a) (w 0x3f41ff87270e46 0x1b5435e84610e42 0x1c9422f857f0bae 0x54a07ec419019e)) (q (w 0x3f4263863302ca 0x1c8406f85010ab6 0x33c39286d508c2 0x3f600884190d7a) (w 0x297209cc2b50271 0x1c940f28803083a 0x73a0a2c0fd019e 0x110c0be835986b2)))) (q (q (q (w 0x4f400881870daa 0x29a406f8517028a 0x118422f89e10e42 0x1b5408584190d7a) (w 0x61c07e80cf0e4a 0x289c528413d8022 0xc0c24241458946 0x57431983ff0737)) (q (w 0x17fc12a883d09aa 0x5f40e785650af6 0x278439080df028a 0x1af4394880308c2) (w 0x11944f284a50982 0x4f411d845512d2 0x33c39286d50216 0x4f6008818701fa))) (q (q (w 0x51619d839f1235 0x4408586ab11cd 0xdd4273439f8e56 0xdd636a880303de) (w 0x131e0bb860b09e9 0x24c33a813d073d 0x239c027439f830e 0xe7e401839e809f)) (q (w 0xdd2275c0cf1551 0x126c0be81cf03ca 0x131a1bac0fd0daa 0x8d40f544c7848a) (w 0x7bc32a84c704a6 0x1cac00886d50216 0xdd4252804f027a 0x5dc280857b0ada))))) (q (q (q (q (w 0x42c06f84eb0376 0x4f439580110daa 0x20743928415030e 0x1c943eb80cf073e) (w 0x4401a404f819e 0x1ca201ac13d0e56 0x15b42ae81cf0806 0x37c02780110a02)) (q (w 0x14020f5c17d0daa 0x129430043758022 0x12144f0843b0936 0x7ac39580110616) (w 0x3f409e804f006a 0xb7201ac0cf0e4a 0x42c4f084cd0806 0x3f40f580350c66))) (q (q (w 0x33c392813d0022 0x110a01ac6d5009e 0x34422f89e1038a 0x1c9401a804f832e) (w 0x52c0c380fd019e 0xd42308720806b 0x1af201ac0cf0e4a 0xe5a01ac0350832)) (q (w 0x1b4c36e8317056a 0x1a2427b40cf8dae 0x4f627785fc81fb 0x61e17782eb0b21) (w 0x1b2a0cbc2290efd 0x13720e2c01102e2 0xe7e05781eb8452 0x100e13987b50ae5)))) (q (q (q (w 0x6ca20ac17105c9 0x8ac07e44198022 0x131e253860081fb 0x5a275c0ed139d) (w 0x664544451782ba 0x10ca0ccc4eb03c6 0x7c437c44cb8996 0x14be008801689d7)) (q (w 0x45c265c0110995 0x14d600886208a67 0x1dea29ec1890b29 0xaa4443454f8022) (w 0x5ea2acc089011a 0x154321417b8802 0x1c2a2b2c15d02ca 0x1c5c38987110f5e))) (q (q (w 0x4420145738e1a 0x160e0b388808807 0x1fa2070c27301c1 0x166e4e68595882e) (w 0x1cc2165c2cb05a1 0x19f2168c7351372 0xc5c168459d9372 0x21d436542d18922)) (q (w 0xe161c285f08923 0x6ca2cfc2350c49 0x65456a45a38ee6 0x16a617982e0832b) (w 0x203a2d6ca210da5 0x81c3db4297852e 0x56c4b086948b67 0x2abc037415b8082)))))) (q (q (q (q (q (w 0x1332037c44309f6 0x77426f88910fca 0x111445483c700de 0x11944f0804f0936) (w 0x22c2037c19b08be 0x4440944fb803a 0x16ee00885c28b6b 0xfdc24f45c58446)) (q (w 0xc0f18a270042 0x274386449f8336 0x9ec2be871b0eea 0x59c1118a3f049e) (w 0x10dc38a879f138e 0xfdc03a81bb08d2 0x79403780110042 0x66c0f181dd0206))) (q (q (w 0xd8c04e89d080df 0x127c11d896f09be 0x126c0e1800509f6 0x66c0f181dd0206) (w 0x87e10f879e87ef 0x78c24f80bd07ee 0x5a037c19b00de 0xf543ac43f7815a)) (q (w 0x172e06889c88afb 0x5943a8839b0c75 0x8140f0439b82ce 0x59c54545df81d2) (w 0x126625d84988bd7 0xc92027c465009d 0x141c30c43258006 0x17c628687ac8bdf)))) (q (q (q (w 0x5b222dc50d08b5 0xc453416d8a16 0xbfe28282fe8a17 0x1e3a207c3dd081d) (w 0x142400f45058a0a 0x56e238815a803f 0x6a1cdc15d0735 0x8fc3c3401b89b6)) (q (w 0x17f60088252847f 0x131a300c5090f15 0x141c07e44c78a06 0x6e25d801a81fb) (w 0x1d211fc4cf047d 0x8e451f450788e2 0xf741f5460d8476 0xb84564871c87bb))) (q (q (w 0x2b34397405380a6 0xb8638e86350e66 0x209a30cc4ef1599 0xb461fc884f05a2) (w 0x19ae32781fd0df1 0x1b3a344c1f50aa1 0x7c43ad44eb89d6 0x37c1ac46a98dbe)) (q (w 0x17ba1acc65b0c9a 0x8d437d46ab83e2 0x1d8a35ec8290cde 0x4429e46cd8a4e) (w 0x1b5653387148a7b 0x225a390c027011d 0x2a04509472781b2 0x1664166472b876a))))) (q (q (q (q (w 0x158c31845998802 0x158a3bac62d0c72 0x120c210456382d2 0x21943aa44218546) (w 0x4447044838dba 0x165421083c68efb 0x443144421819a 0x1e2e008857e8f0f)) (q (w 0x5740f5478f8f12 0x27941db8681006e 0x254a3cbc1410286 0xfdc33047a3838e) (w 0x443d186e10b66 0x1bdc06884e903ca 0x1a0409d815d0f2e 0xedc0a0814313ca))) (q (q (w 0x79440947978842 0x8a4210815d09d2 0x6241fc47a38022 0x1e8c33b866d062e) (w 0x138c25283a7076e 0x5a3d1c0110842 0x57432283070a5a 0x7942d98011076e)) (q (w 0x14b621087a309d2 0x18a41fbc3f70cad 0x16cc27481e50a5a 0x10840ae80110f46) (w 0xfda296c3a70f2e 0x442d983a702ba 0xfde21084e903ca 0xfda1ccc0110731)))) (q (q (q (w 0xc5c01643f78f0e 0xfdc33786770442 0x12941d383b70276 0xb60a0842109c6) (w 0x172a1fbc5cb0cdd 0x5040a189e50276 0x18bc05780168b67 0xfdc2d9815d060e)) (q (w 0x4ec1db814313ca 0x1524008802d0282 0xb63cb852d0842 0x13a40f28011037d) (w 0xb6210815d005a 0xa6c51281590ed9 0x9f414087bb0862 0xd8c3f4829904fe))) (q (q (w 0x3344f28421005a 0xe9c1d981410286 0x9cc1e5890e805b 0x23c0e0808a8277) (w 0x6fe25d88d882b3 0x1c4a0e0c2290ce5 0x5941cf427f822e 0xfde08b877e8533)) (q (w 0x95a210c4ef00a5 0x29b431f4257837e 0x17c435444318eb2 0x19ea296c01104a2) (w 0x152633f86830bda 0x177217dc2fb08fd 0x1ebc3a445b385e6 0x1c943ac87330ea2))))))) (q (q (q (q (q (q (w 0x162c3d785788bbb 0x10c2dc869d0f7e 0x11b41d381b30bea 0x241c110817d0022) (w 0xecc14d813f0476 0x8ec48383af065e 0x1f722f8c3a7027e 0x3442f889c1111a)) (q (w 0x17c623483b30476 0xecc2288123057d 0x137c0f04123874e 0xe40a4802d02ae) (w 0x13f42398121007a 0x8ec1d980d11382 0xe62f88123076e 0x56c4eb82f30841))) (q (q (w 0x11cc0cc829b0022 0x4ec3974149920e 0x55e39b87310e3a 0x4fc483832f0291) (w 0xebc11d83b30072 0xe62f88123074e 0x1c2a09fc88911d5 0x1c5c3f4813f0c52)) (q (w 0x5261d383b30e1a 0x1c8c0adc35f0b8d 0xe40a486290022 0x66600885f10246) (w 0x1d4c14dc3c10511 0x48c01c81490332 0x542091c0110be2 0xa0c2cd4199821a)))) (q (q (q (w 0x105c27480c103ae 0xecc06889c1111a 0x75e3f480390476 0x18d4174811f0061) (w 0x50c0a385b308fe 0x88448381d70876 0x15fc41c87eb0332 0x48c39986bf02ce)) (q (w 0x11bc1d3823b019a 0x442f880390292 0xc409f87e88063 0x27e2018c3b30072) (w 0xb41d787e91152 0xc44df8455111a 0x8ec10f823b0766 0x198c08f8640805b))) (q (q (w 0x1a82018c0ad015e 0x94c09680590356 0x161405280a304a2 0xc4ea40398a72) (w 0x28e0fe864480b3 0x29aa052c115089d 0xb1c216412380f6 0xf4c513412d8586)) (q (w 0x15ec0e483d0827f 0x45c0bb86210ef6 0x1a427341438456 0x1bcc1e586f080d3) (w 0x6664f386dc8293 0x13ba0d5c1170f31 0x220c16441d78022 0xb8c22781b30856))))) (q (q (q (q (w 0x74a10fc27309de 0x17040738781069e 0x15fc3c483eb079e 0x151a073c5010ada) (w 0x18744f84253911a 0x2bc32d863901b2 0x138a141c475015a 0xa0c151845b059e)) (q (w 0x1d3c11a80111356 0x22341d4867b074e 0x1d22141c897074a 0x225c44682830f92) (w 0x7f43004283874a 0x22e19c808a857f 0xb0e3a782350cf5 0x1cb43a0848d0e3d))) (q (q (w 0x155a163c3e107b6 0x2b2c3a942cf85a2 0xb463a5875f0ec2 0xd3e31c87af0c75) (w 0xd5a1afc875002d 0xc50c43c18b56 0x10860b8839e87a7 0x2742045c33f0115)) (q (w 0x10b60cd88db00ce 0x23b221dc9f3078d 0x20d2246c3c705aa 0x12bc27844ef84e6) (w 0x15ec12788d50b22 0x11f420581770c16 0x13ca278c1770bca 0x237a29cc24f08ee)))) (q (q (q (w 0x12aa2abc1f903f6 0x292c20686870352 0x1124253850909aa 0x17d422385870aae) (w 0x6cc30484c70c16 0x19c4333867902ee 0x103625385050a12 0x19d41d283770849)) (q (w 0xc3c18a83130cee 0xcc42e083cd0bd2 0x6bc22486870a3a 0x199c33c8609098e) (w 0x129c28285090ce2 0x135c26980ff0146 0x168c25385ed0a12 0x129c28484750a92))) (q (q (w 0x91424040a38d06 0x1424205829509aa 0x150c30283cc852b 0x18941dd86730a2a) (w 0x278c39382e9113e 0x6a43338679078e 0xccc32283f90bd2 0xa54206833106e2)) (q (w 0x131c2f285ff0892 0x28c1b381770c12 0x129c27685090a0a 0x2442c940a38d06) (w 0xa561c183608353 0x1d5407ec43d01f9 0x5c436143138df2 0x101c557863f05d2)))))) (q (q (q (q (q (w 0xcce2328758862b 0xb721b8ca11112d 0xeee36482dd8022 0x14021e6c0b105b9) (w 0xeec0f786e10b2e 0x2c436481650022 0x15f21ddc6610c7e 0xdc00886c908be)) (q (w 0x1b844a4882a87f3 0xeec1fc81e503de 0x1ffc28043bb8cc2 0x78406a86c90022) (w 0x19840f786e103ca 0x1184285882a87f3 0x59c0b287590c7e 0x1b240f786e107f2))) (q (q (w 0x56c3a943f98cc2 0x1d620adc0110776 0x4401b83d508c6 0x25242c543bb8d92) (w 0x7940f786e10086 0x1cd40ad87170776 0xea4417415b8cc2 0x56c1fc85c3013a)) (q (w 0x1a020adc011006e 0x47c3b08235150a 0x1b2441e85c30c7e 0x440bb857b02b6) (w 0xb4c1de43bb806e 0x36424687fb07e6 0xc2c09a811f0e4e 0x59c0b287590c7e)))) (q (q (q (w 0xf560ad86c902ba 0x1a0411a885f0ec1 0x28da1f9c15b026a 0x1f9c38b843112ae) (w 0xfe63ac815b023e 0x8d437b80930d01 0xfcc1fc87610ed6 0x7c437083d50d96)) (q (w 0x15ec2bf88390ebe 0xeec0f2801102ee 0x1c843f443d5806e 0x8d404c87610b16) (w 0xfce0ad8681105e 0xfcc1db80930fe5 0x440bb857b0d96 0xe3c01b83bb03ca))) (q (q (w 0x18fa1ddc15b07aa 0x59c0b287591562 0xf541c786c90776 0xeee235815b82b6) (w 0x56a1eac1f503a5 0x443bf43f388de 0x48401685ca87f3 0x5c0b888468243)) (q (w 0x56a206c50d02b6 0x107c4de442588ca 0xb6a0ffc4e903fe 0x1aec3fe41d783ae) (w 0xe3c33042db8fd2 0x5c29381ef0ebe 0xb9a20fc011006e 0x1d8400881770c16))))) (q (q (q (q (w 0x1d4c3f486bb0d02 0x56a255c4250eb2 0xc5434044c7807a 0x4840ff4315846a) (w 0xc543b083b7105e 0x149c20f81e50ebe 0x18fc0b886cb002e 0x1d4c01b815b098e)) (q (w 0x440ad83330956 0x11c40ad41218776 0x1d7c15f8660862b 0xfcc3a5888d11da) (w 0xe410a42bf86ce 0x1d0437b882f032e 0x442808525006e 0x103201cc6810242))) (q (q (w 0x47c33043bb806e 0x1d2c20081fd0862 0x11d418a871707e6 0xc540ff875e862b) (w 0x10943ac83bb03ca 0x1fa41db8039005a 0x1b8400881770bca 0xecc15f40398242)) (q (w 0xe60ad83330072 0xb6c43c846b0ea5 0xafc0bb82630c16 0x440ad84250eb2) (w 0x1fda090c0390ec2 0x11ac3a982d1087a 0xdc0ad801703ca 0x179409080390ec2)))) (q (q (q (w 0xfcc212875902ee 0x4841e340178022 0xec41738680806f 0x18fc3a9803713e2) (w 0x182c00b817108d6 0x1d84212875902ee 0x5e0ad80110072 0x1ea201bc0110f01)) (q (w 0x156c0aa403990ee 0x11a432941218a02 0x11c40b3807482b7 0x118c32941ff88fa) (w 0x100421e81fe84c7 0x5dc2f282630cbe 0x194c35986650a06 0xdec331865b0cba))) (q (q (w 0x56e0ad865308da 0x269c0ad82d70151 0x199425385ec83ff 0x7fc33180170fd2) (w 0xdec32d837906ce 0x7fc22f865e83ff 0x34c28241ff88ce 0x58c29081390222)) (q (w 0x175c0bb85e5087a 0x285432b85090afe 0x192c32f86b30cca 0xdec331846f08c2) (w 0xf8c0ff865d02b6 0x4e625382aa81a7 0x17940d884af0f19 0x5dc3c085ed05de))))))))) (q (q (q (q (q (q (q (q (w 0x1944323843d0b9e 0x222416083670cb2 0x14240ff815b0cba 0x196c1bd86630802) (w 0x1fa4332415b81a6 0x56e32f837902b6 0x8ac10b81170fad 0x140c280852502b6)) (q (w 0x198c0ff865d0c9e 0xde43f4866506f6 0xf2c497848e82ef 0x17d40f2879b002e) (w 0x197432d81b30aa2 0x6c633186650a06 0x140c0d8839d0aa1 0x34c1b386630cca))) (q (q (w 0xdec35981ff02ee 0x192c1ce83588363 0x23d424d846502fa 0x6c425284a7002e) (w 0x5dc35986650a06 0x7fc06981bb02b6 0x188a069c37b0cc6 0x1f24142415b82ca)) (q (w 0x5de23080d308c6 0x19220d8c5951045 0x34e0698885141e 0x17ba0d9c0110ba5) (w 0x195a0ffc22b1212 0x117c1d3865d0536 0x1dea131c65f0ca6 0x5a142c77f0492)))) (q (q (q (w 0x534109421b8436 0x5a0a6c189133e 0x1e436f42ab92f6 0x22a455742bf8cbe) (w 0x128c00b42c18762 0xc3c1e4848b05a3 0xb9e3dc801685b7 0x5a177c2f30ac5)) (q (w 0x441ae405980b2 0x69600881a4862b 0x5a191c323002d 0x127400b43338936) (w 0xd76250801686b3 0x9520cfc19f002d 0x4412742558022 0x68e24381a2849f))) (q (q (w 0x5a197c487065d 0x130400b43798976 0xfce00884d48777 0x5a18fc31f002d) (w 0x4423f43298652 0x107e008847a881b 0x11f2212c01109ed 0x4427944318022)) (q (w 0x11f600884f488f7 0x5a0cdc19b002d 0x67400b447f897a 0x9460088250833b) (w 0x5a240c0110901 0x16c400b448b91b6 0x127645880168937 0x5a250c0110aa1))))) (q (q (q (q (w 0xf9c00b44a39232 0x1116222801687cf 0x15321fac01107e9 0x121c15044ab890e) (w 0x12be30780168543 0x5a25dc0110c3d 0x121c24a44bd931a 0x130624389a2892b)) (q (w 0x5a120c0110481 0x203400b44c79386 0x13560088a0289a7 0x26fa266c4cd002d) (w 0x23d400b44d7890e 0x13d63cf801689e7 0x5a27bc9e5002d 0x121c4e044c38986))) (q (q (w 0x132624384c88a03 0x5a281c0110fd9 0x25b400b450592b6 0x143600885708a13) (w 0x186a1ebc48707ad 0x151c00b45218022 0x15264e880168a8f 0x15da25bc011096d)) (q (w 0x4441e454d8022 0x155e00889de8aa3 0x8fa2b1c0110f05 0x44315423f890e) (w 0x3ce24380f28ae3 0x5a2bbc0110f25 0xa1c00b457d934e 0x15fe4a68016850f)))) (q (q (q (w 0x289221ac4870869 0x289c00b458b890e 0x2a605480168b23 0xd0a227c011089d) (w 0x8f400b43438022 0x9ee13d8016847b 0x144600b80110a21 0xa721fdc48707f5)) (q (w 0x121c084429d890e 0x164e00887cc8213 0x165a003c007002d 0x4440c45958022) (w 0xee61dc80168b2f 0x5a24cc499002d 0x181c00b459b9046 0x16c600886ae8b47))) (q (q (w 0x5a25ac0110969 0x4409e404f809e 0x1be0378016827b 0xb2a2b9c4870ae5) (w 0x121c4c042cb890e 0x127e24f80168b87 0x176a2e7c0110c31 0x28ec00b45d38022)) (q (w 0x13ee27d80168bb7 0x17722e5c4870b95 0x95c00b45dd890e 0x1246008849084af) (w 0x16620cbc011032d 0x442d945998022 0x77e00881de8b67 0x1a222f4c0111269)))))) (q (q (q (q (q (w 0x6fc00b45f18022 0xbee00882fa837f 0x292241c0110905 0x4428b40a58022) (w 0x94e12980168a2f 0x5a1fbc01107ed 0x441af413f827e 0x87e008821e86bf)) (q (w 0xb3e2438011059d 0xf4a163c487058d 0x4429c43d3890e 0x13c600884f0890f) (w 0x50a034c069002d 0x19a400b41438022 0x10b621680168a73 0x482073c01101cd))) (q (q (w 0x440f941218022 0x6c60d8801683e7 0xa120ffc01103fd 0x82400b40118022) (w 0x5e0ca80168413 0x1bd20cac767102d 0x9bc1cb42858f4e 0xad4168830f04df)) (q (w 0x11ac2dc880b0d2a 0x10406080c308e2 0x11c42c542d18132 0x10404c82d1013a) (w 0x7bc2dd42d188de 0x8b429082168c0f 0x1e2c1e584d0842f 0x14862ad837489a3)))) (q (q (q (w 0x183e37982410de1 0x10c230cc4011439 0x1b3a14bc40d052e 0x103637986f107b2) (w 0x1282218c18903bd 0xfba30dc359094a 0x187637186e5073a 0x1b9430fc2350c11)) (q (w 0x19b41bd86e30d66 0x193408f862c8c43 0xd2314c0ad015e 0xe9c31086d70f0e) (w 0xe943c386d68c57 0xe963108035111a 0x182c33682350ae9 0x1b941d286e3020e))) (q (q (w 0x18864d683a58c56 0xe441db8aaf0c39 0xe961d283670c42 0x187631483b70cd9) (w 0x1b3a310c4670db5 0x18a6372866d0a22 0x21042bd815d049d 0x214043848d020e)) (q (w 0x278a042c1e50722 0x193439380850f96 0x18743728235015a 0x21e33680af0c5a) (w 0xf1c0438029005d 0x19343728235010a 0x2bc316861d015a 0xd1c2ac40298cda))))) (q (q (q (q (w 0x2b4326802904ce 0x20c4314402f8cda 0x9401789e3074a 0x2bc31687270dae) (w 0x187433680ad0c9a 0x1a340308088804b 0x18b4056864d0076 0x94014866d015e)) (q (w 0x24401d868c804b 0xe340da87ba8053 0x9405380250d76 0x1860be8358805f) (w 0x1b941e880930d9d 0x1b7a042c0250c3a 0x9241df842512aa 0x1b641ce808502ba))) (q (q (w 0x187437286d10d16 0x15ec30586e3005e 0xa34153838b020e 0x21601286bb0722) (w 0x1aea043c0b10c59 0xa8c2b540a78542 0x179c35d88050bd2 0x21a0dac2e91102)) (q (w 0xbc32680251506 0x212c1714025810a 0x21614d86dc805f 0x9423882dd0d69) (w 0x21e014839d0c5a 0x1ad4012839d05b9 0x99e014862d08d6 0x28f423089e90069)))) (q (q (q (w 0x17dc17182f30dbe 0x1b7415a82890b42 0xa431686d704ce 0x21e1d480870da6) (w 0x1b4c2fb85cf0c41 0xa242d087b1006a 0x22a417c86d70dbe 0x1aec1d483b105d2)) (q (w 0x99e014862d078e 0x21e13389ad010d 0x11bc35a4267954e 0x119c36e81b502d2) (w 0xedc37280290c5a 0x99c55782c10dbe 0xd42e786db010e 0x16b436f8a490152))) (q (q (w 0x21c1d482c10762 0x29a014c0290c5a 0x21c5578029076e 0x21e18481728053) (w 0x135a018c0310d05 0x9a415384850282 0x11541c883410766 0x8ec28040a78ace)) (q (w 0xa9c1e3416981a2 0x12820b9c423090a 0xc445483c706ce 0x13f425283bb076e) (w 0x5ca053c0a708aa 0x115406683af1152 0x22053c0a70282 0x217c42d40cd815e))))))) (q (q (q (q (q (q (w 0x106c04340a7814e 0x29e3ca80a68283 0x2a41ff87790069 0x71c23180870e32) (w 0x5ce3c783ea810f 0x1bcc2d88229150d 0x8a42b141b58cfa 0x174425f833484cf)) (q (w 0x7b429f851d0bf2 0xa6c37442a783ce 0x1bcc376846305f3 0x5844d04309874e) (w 0x37c1ee80df0683 0x11d4297846500ea 0xd1e20c8883024e 0xd1c15381c907b9))) (q (q (w 0x129424780b90302 0x11d4184823b09fa 0x29c22a812709da 0x72620c85f51106) (w 0xd82184c4630e25 0x106c00dc4db0036 0x43401a854f0736 0xc2416b85cb0f0e)) (q (w 0x1194262807501be 0x524398823b09fa 0x11540e381c90796 0x7261d3845f099e) (w 0x135c0b484eb0b89 0x6c01a416988aa 0x5041818787090a 0x145c16e863908c6)))) (q (q (q (w 0x115427e84c50e5e 0xa5401a401b8476 0x1cbc3be830f104a 0x50423187108283) (w 0x1d400d81ef0cb6 0x724378874708ca 0x29c0e3816908be 0x99c33d401b874e)) (q (w 0x5a6133801a8283 0x16720e4c3cb0cf9 0x115427e84a508be 0x7c40e482a6852b) (w 0xa5411185bb08be 0x5040b486670cf2 0x62420c88830bea 0x49c27684750036))) (q (q (w 0x6e23083b7014e 0x16ec093c7bb10b5 0x168c1d787e91152 0x19020a0c0a70036) (w 0x220c3a6808705ba 0x145c24240878832 0x1dcc04383f307fe 0x129405383a70832)) (q (w 0x1fa4230846500ea 0x13dc27e83451152 0x6c22a81410446 0x13dc3f488a9024e) (w 0x88c27e83450036 0x73a00dc4550282 0x2a2006c1d1001a 0x9240a6408788d2))))) (q (q (q (q (w 0x22243c3810a814f 0xecc0558381060e 0x223a093c3b7074e 0x20da0a0c5e3015e) (w 0x5043f1838d0056 0x562015c3af024e 0x1f8c1c687bb054a 0xae1d781270056)) (q (w 0x1eec15280d1106d 0x49c01587e3071a 0x2bc341402b875e 0x164425e41418c82) (w 0x186252806082b3 0xb720b4c2271565 0x7c412841c983fa 0xa56195828883a3))) (q (q (w 0x932181c09b0d21 0x1342184c879100a 0xdf41b0432b887a 0xd1e1bc889c868b) (w 0x2a20edc1e503b5 0x22541ba432f865e 0xe3603c83d48717 0xb9a129c3ab04a5)) (q (w 0x16ac0be8357061e 0xd5e03c82890516 0x3441018a4d03c1 0x96c299807481a3) (w 0x8ac3fa439184be 0xeae3ff85cc8737 0x9641ddc5a50f15 0xe9c38443bf84b6)))) (q (q (q (w 0xefc23486fc87ab 0xe4404e86e6877f 0x96c2d783d48723 0xb8a12fc70304be) (w 0x1bf412f85d90b42 0x1c1412d825908e2 0x1c0c1c8846b08ca 0x96c1374259877e)) (q (w 0x96612c870104ba 0x16c212dc5df0009 0x2c42a8425d815a 0x1d6c35586f484bf) (w 0x14b2137c75d0dbe 0xaba171c1070af6 0x9a21c8c71510d2 0x125c19880d90c2e))) (q (q (w 0x147400f8401030e 0x4ac29386d90db6 0x54405a80f714c6 0x1e2c3f5883902a6) (w 0xe440b382e3035e 0x7e12c82af073a 0x55408682110f9d 0x25c35481cf02fa)) (q (w 0x10642b4801f0dbe 0xb8c111878b0fd6 0x36623581ba803f 0x3de1d783a70771) (w 0xee2068c0d104b5 0x211434f4187875e 0x9d212dc0b50176 0x29044f5427584b2)))))) (q (q (q (q (q (w 0xa142dd4005800a 0x1d4429087a88663 0xf561e58750877f 0xcc2053c24b014d) (w 0x79400189cf0122 0x2a2a1eec06503ba 0x1d4451801108ce 0xf74057863d007a)) (q (w 0x1bd40ee81e301aa 0x273c04880650cfe 0x12941ae43dd8006 0xb24116847d0792) (w 0xf408f80750eba 0x150c07188ce86bb 0xb34178855f11c6 0x4fc3a4835d0c7a))) (q (q (w 0xadc158875104ea 0x16dc3c483550b8e 0x1e2c188860b0b42 0x1e1c1cc81070512) (w 0x15c38a83450e4a 0x194399873f0d4e 0xc4e786f500ce 0x1b7c048867f0136)) (q (w 0x2a2a032c25907ba 0x1bd411683f908d2 0x1143f3875d00ea 0x19fc00189cf00ca) (w 0x7bc12f40038122 0x196497850c808b 0x83c33f828504ba 0x97209fc1070af6)))) (q (q (q (w 0x197c33f820f83de 0x8b6083857b0006 0x83626984c30419 0x244001813f0cbd) (w 0x1b7c048822c8007 0x37c1c640038006 0xc04c86f4827f 0x8b61d98a128007)) (q (w 0x16f212fc2590f65 0x96428c427584b2 0xc4612c851a856f 0x9821aec2590b0d) (w 0x964287426184b2 0xf7612c85128793 0x1aa1f5c2591091 0x964426406b84b2))) (q (q (w 0x109612c85968847 0x74a12cc25909e1 0x1d404b83750ada 0x24c33f44558dbe) (w 0x1382232c65f015a 0xd7c2dd89f1045a 0x7f41b982d10126 0xdf4232865f0eb6)) (q (w 0x41c2bd437386f6 0x11ae2be80a888cb 0x11ac43f88b304d1 0xc7e1b98361063e) (w 0xa2a168c2d100e9 0x272a030c4a100c2 0x6340ef432f865e 0xdce35e844c831b))))) (q (q (q (q (w 0x1374128817108f1 0x232235c3750b0a 0xce419f808b11e6 0x1bcc35587548117) (w 0x542046c7570dba 0x1e3c50e433f82ca 0x3fc112859288df 0x69429784dd0bca)) (q (w 0x12241e040ff820e 0x1e42f8828b0512 0x17bc32141a583ea 0x46e15c811a8783) (w 0x12cc03681830a81 0x984294822503f2 0x1b6072854b07ba 0x14541e480571451))) (q (q (w 0x1a9c39f86f5044a 0x1e242fa82a680af 0x106429783cb044e 0x149c17284dd0f16) (w 0x396353873f0ea2 0xeea0c1c3c90a29 0xbdc36f426184e6 0xbde0f2852e8573)) (q (w 0x70e0e181b706b1 0x1aa0fac1f50c01 0x8541fc810f022a 0x19fa035c3750a4a) (w 0x1332051c6850146 0x2a4a1acc0c30182 0x170c1b243bb907e 0x10c054436586c6)))) (q (q (q (w 0xc7618e84348793 0xc7618e857d0792 0x163c012826702b1 0x25452783030186) (w 0x158a0acc09b063a 0x22c13442678d7a 0xc744c2836104fa 0x1ec435d408b86ee)) (q (w 0xd143d8890c84fb 0x2aa13ec27d0156 0xcee1de833b068a 0x221bbc0b10c5d) (w 0xf26048831d0162 0x34c1a2808b065d 0xcec04883b10792 0x222c1a2408b845a))) (q (q (w 0xed4045433b8156 0xed413e408b8676 0x22e0ac833b0116 0x1a1213ec37d0875) (w 0x1af405686830c12 0x2a41bd822d147a 0xfc13e80d3078e 0x1e7421c88ca8677)) (q (w 0x1f642c6816708ba 0x1a4406580c9018e 0x1d419080c3017e 0xc744f88307007a) (w 0x288c444830b05d2 0x56419d82fd0602 0xc4c3b1408b8116 0x158c12382ac82b3)))))))) (q (q (q (q (q (q (q (w 0xbf61808888855b 0x22a180c48707e5 0x9f406643138126 0xc7418987650b1e) (w 0xd62045c08b0132 0x147c20c40cd8196 0x92c21240e781ce 0x5d60ba800684fb)) (q (w 0xb6a189c22b0c0d 0x37c16481d502fa 0xc760f7835685b7 0x1772190c0790805) (w 0xae6126884f0572 0xcee12687d30735 0x1b7a059c53b0165 0xd1636786dd01fa))) (q (q (w 0x1702006c4b90019 0x54a188c3cf0622 0x1d0a0aac1550bd6 0x7f412e43578a9a) (w 0xdf609a866484bb 0x89c112816f0019 0x2654353439b83a2 0x91c0f943b1816a)) (q (w 0x160c0b182eb04b2 0x1bd437d843d02ce 0x1bbc37486f90de6 0x58e083860b0bca) (w 0x1d74545822b156d 0x5620f9c3750dea 0xe6a12cc6a903e2 0x62429381f10d72)))) (q (q (q (w 0x1d2439d869f0db6 0x10642b481070af6 0x10bc16284ca85d7 0x17842fd83350422) (w 0x17d411282270a3a 0x4cc21742c58832 0x3d423741338226 0x16ec29782c501f6)) (q (w 0x4d432d42c58796 0xedc33d439b8cf6 0x4b421f841e8793 0x20d442b8858825b) (w 0xd8c1b0826b061e 0x112406282750002 0x79427581fb088e 0x17d41f985530d6e))) (q (q (w 0xd9c2bd85ff1106 0x17b408384190802 0x1bbc34786f10dea 0x17ec25b41fb894e) (w 0x47c31c426b8a3a 0xd9c30042758cb6 0xf841ef847a879f 0x98615a826087bb)) (q (w 0xc060fc84b10601 0x18bc327811f0df5 0xfce262826887bf 0x9560f6816f04a9) (w 0xd8206cc0d90931 0xa9a201c32312ce 0x107e1e582c50266 0x1d3a217c33b0ead))))) (q (q (q (q (w 0x107c07244358b4e 0x1a8c30a86b0883f 0x172221cc0b70176 0x694327443b88fe) (w 0x298430a86e4887f 0x111e0cc86dd0dbe 0x97a05dc0bb0621 0x62c0c0812104ee)) (q (w 0x10340ea860f080a 0x1b3c37886ef01be 0x106444185690de6 0x1bb407086e883ab) (w 0x1be2188c3c50de2 0xe3606f864f071a 0x1bc437482ef0c5d 0x193c0fa86f8878b))) (q (q (w 0x26d20fac6f10dea 0x39a038c07d00e2 0x39e4fa8799025e 0xdd429281850431) (w 0x6140c683ea830b 0x134421984410576 0x9342ea86d90332 0x21bc4dc41858db6)) (q (w 0x21ea0c6c7110e32 0xb6c14a41998646 0x29409180bb00fa 0x109c06f82730592) (w 0x106444183750ada 0x134c0d08498852b 0x1bd408f83c48343 0x6961b781a48647)))) (q (q (q (w 0x1de20fac6eb03e9 0x1bc437c86e90802 0x4541c543c58dea 0x5cc13b8a8d0176) (w 0x220c20088350ef2 0x15b406f81230832 0x1f4009417386ea 0xb341f880bb0096)) (q (w 0x1b5431e80a50592 0x15b406f81230e2a 0x1c6417786408027 0x16841ba801302e6) (w 0x4e20c88830512 0x1be44cb840101cd 0x156c377868f0dea 0x37c08385e506ea))) (q (q (w 0x1d8c1fa87368097 0x10fc37c40a58df2 0x9c03940e78dd6 0x5ce0738000804f) (w 0x1d2076c0ed00e9 0x52c02340418082 0x4960a58124808f 0x1d2077c0ef00e9)) (q (w 0x52c239403d807a 0x860108074859b 0x13021f5c14b1325 0x275c03a44338296) (w 0x11065188074887f 0x3ca224c14b0f09 0x52c28540f38296 0x11be0a584fe88bb)))))) (q (q (q (q (q (w 0x1da238c14b1001 0x52c22140778296 0x11ce0a584908887 0x6521afc14b06bd) (w 0x52c22a41958296 0x15e02b80748297 0x1d206cc0d900e9 0x22c085407587a6)) (q (w 0x13602681528217 0x19ea1e9c41b04d1 0xfcc273441b8a22 0x89413543f3882e) (w 0x16ec2ff816f02d6 0x5be0f881070a4e 0x220c09180bb0591 0x2ee1ba84190ada))) (q (q (w 0x16d2091c12304f9 0x16c0c8823302be 0x1024258855d03a6 0xdc1f784a10ada) (w 0x1bbc37880df06ea 0x1aa0c8c1f10d1e 0x15b406f81d300fa 0x9ae2da816106ea)) (q (w 0x584035427d83e2 0x15b40e985b500fa 0x1ae4198406b86ea 0x180c22f83b703e2) (w 0x102635c860287df 0x15ec204845f04dd 0xfbe1f781c7020e 0x9d2204c0410b19)))) (q (q (q (w 0xf1213ac0af015a 0x220c0c481730fce 0xf3c32f41738832 0x105e3f387dd079f) (w 0x4c183811f079d 0x10644418417078a 0x5cc1ba856d027e 0x22c21380df039e)) (q (w 0xdd42b683ef0216 0xf22009c60303e2 0x117c1f7801304ea 0x5ce1b383068027) (w 0x193c37583210dd1 0x155a13ac10b0116 0x1d3a190c6fb094e 0x296c06f834b10b2))) (q (q (w 0x8fc190899f0312 0xdd42b681070bfe 0x53a11fc4190bea 0x21dc02585b50422) (w 0x15b406f81cf0ab6 0xc5438a404b86ea 0x4408a82110176 0x1f4025803f078a)) (q (w 0x15ec06f81cf03a6 0x220c1ba856d020e 0x109c0f8823f0832 0xfbc08580130c06) (w 0x1d24552874e8023 0x15ec0f880110de2 0x463018013020e 0xdb41a5884b072d))))) (q (q (q (q (w 0x64437486ed06d2 0x4e03e86ef0df6 0x1a0a008c45f0021 0x41c2bd85b1076e) (w 0x2ee1db80308097 0x298c08ac16702a5 0x71c1ba855b0c06 0x4622f80110eb6)) (q (w 0x53e273861306c1 0x1bc2108c4030151 0x1a7c559423f87e2 0x8fc0c482271546) (w 0x113412a82af035e 0x156c083857b02ce 0x6be20c85f506ea 0xd2e1f083db091d))) (q (q (w 0x267c11280d71565 0x1bc434f8189044e 0xd860b3831507e2 0x48e04b8123133d) (w 0x8fe37a8167047d 0x6ba1b4c37b029d 0x10642fa834b099e 0x1fa4152831886db)) (q (w 0x7bc32f838f011e 0xdb404b899f03ca 0x109c0e3823f0312 0x180c1ba856d09da) (w 0x8fc30142a58022 0x43c1f88ab286db 0x7b40f38213016e 0xd2c0b38361048e)))) (q (q (q (w 0x1a9c091410f8312 0xdb40c4834b021e 0x109c0e382a50216 0x41c2bd84ed099e) (w 0x17d41ba85250ada 0x48e00886030832 0x22341a385230b35 0x48e00881230a6e)) (q (w 0xd2c267870f035d 0xa960c484190bea 0x41c2bd810f0eb9 0x17d41ba85250ada) (w 0xa841fd410f8832 0x852150c37b14be 0xa943ae83478456 0x8fc0c483750a4a))) (q (q (w 0x443018123084e 0x8fc19d810e854b 0x133c2138603054a 0x197a087c1230022) (w 0x113423986070e4e 0x180c09183a90d7a 0x1af401f8472854b 0x2a401a433b9492)) (q (w 0x71c3a7871b052a 0x2a1433f43618c06 0x1ccc31e865f0a22 0xd8438789a50626) (w 0x41c2bd82a50676 0x440918603047e 0xa5438d42a5821e 0x92c1f842958e9e))))))) (q (q (q (q (q (w 0xcee08580df00d6 0xe3c0578a7f0c5d 0xa0a1b0c1050cde 0x1aea141c6030676) (w 0xf440f283c594a6 0x15ec2038aaf10ee 0x180c1b68295020e 0x43c152810b08d2)) (q (w 0x1cba1e4c0110246 0xa0c1e4833b0836 0xdb414a822b07ba 0x41c30584690c06) (w 0xa94085810f0246 0xf4c27440118022 0x1ef2087c37f0876 0x117c0084123871e))) (q (q (w 0x10404885788023 0x1bc416486e88507 0xa9635e8606852b 0x14ba164c2dd0781) (w 0x119c008433b82e2 0x3d405a800c8023 0x14bc4cf8227044a 0xd2c1ba856d0b76)) (q (w 0x360c484190bea 0x2aa015c11f0055 0x2443ec40f5807a 0x2bc321436d8082) (w 0x136433b43c18d0a 0xae1db802a8793 0x2d428682490849 0x17d403d899f0696)))) (q (q (q (w 0xdd420c828b0ada 0xf421e7c1890216 0x16142b68525029a 0xfcc274414d8456) (w 0x79c0b4437f86fe 0x5a6157844d04aa 0x1d321b0ca4906c1 0x8940c142eb85d6)) (q (w 0x2d4071805d02d6 0x267c52d852f0b76 0x6241a583750ada 0x15ec12a84190bea) (w 0x2d608d805d820e 0x220c353841f0e91 0x6241a5824d0baa 0x99a0c1c4190bea))) (q (q (w 0x8c45234267812a 0x79c0b5811c87a7 0xcc1e985bb09ba 0xe9c37d832b0b5e) (w 0x52437986f504aa 0x41c2bd86ef0de2 0x476008824d0baa 0x19f2195c3d50e91)) (q (w 0x196a107c65d041e 0x105431c43d383de 0x96405a43d58e9e 0x9342ea81c7031a) (w 0x10642fa83cb0926 0x99a05ac1890022 0xbe208ec11d074e 0x47437686f30a0e))))) (q (q (q (w 0xedc0da418d8022 0x6d217cc0110be6 0xdec0a783b703ca 0xa343f4414f8022) (w 0x1ec03e8337005e 0x9cc07089990976 0x1cc417c814f006a 0x71c35187130e8e)) (q (w 0xd2c14485ab0b42 0x4420c85f50312 0xc1c17e822c805f 0xa4408d827881c3) (w 0x243c300805d01c6 0x17e419a81f10c32 0x220c28a853f0a8a 0x9541a5824d0baa))) (w 0xf2c24981070af6 0x8940c484190bea 0x14f844e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(1,16107331696),(2,76471457997162163891142791),(3,8043744285425212391538),(4,80274013601808),(6,34760380715454793553133600),(8,15772106807),(9,258930959272114533772951322393866636648456489573474322),(11,100617461899378),(13,139104395567159),(15,74962256289203565623631904),(16,1859630),(18,12214255649),(19,65289816583986525561307271),(20,12215099446),(21,139098489511969),(22,139100771770541),(23,42041500860710928035623127062854164512),(24,1139547055636545569),(26,14362787926),(27,66527433523256),(28,11142914363603156426799),(30,1187886),(32,1105966),(34,1441182120482643985),(35,113259362435119),(37,9335169459979278549024),(38,11142198237931459846161),(39,132503701987442),(41,100953940049995807582715983),(43,4868238852423188722385987039215622),(44,1035946125620830322),(46,2332756910001722875032166165905418),(48,63473070155292609173970966),(49,116560246309013),(50,100609340956729),(52,75264635300050911911919730),(53,247614304207527705177552707622),(54,312047499297970129331802322202770304161591971738107910),(55,102816619053134),(56,4125794409231288888138392282597397246993645578),(57,7969948288735704662152),(58,837770145065492526),(59,113259563843631),(64,190223229870167),(65,12618036865013211848726),(66,1053942374470377526),(67,129207247757426),(69,1761313),(70,792357796619918102712984354848),(75,8855473083357954695207),(81,9298276037809067155484),(82,63145348291008883589319002928257589277),(83,777520040665255825968759955489),(84,119861197521010),(85,85772108693537),(89,1823975992906154000),(90,23021416407075630486594254608177902362320529973280),(93,139104864895009),(94,11208376454),(95,11476811910),(96,12013682822),(97,15234908294),(98,14905419600110310195234),(99,11342594182),(100,11611029638),(101,12147900550),(102,1135043455338201202),(103,856725237389638863760793460790),(104,1121499123834781831),(105,14429650968),(108,9335174024062179360814),(109,13208413748962376736809),(112,16980304017),(114,4868357695575536308212293714706464),(115,614082943879771404801883455543),(118,100616522227758),(119,127005875298350),(121,569508639911113083534466506799),(122,85772107890721),(123,1139547610090750066),(126,68727060914235),(127,2434168957717639150332246824861728),(130,837755302798901281),(131,413),(132,837770147146031219),(133,704545),(135,9187564028380088311922),(138,166033839480870),(141,13355924648407215857675),(142,594280740172122010170209714208),(143,16979796113),(144,3154460710),(145,136905372590233),(146,128654404575279),(147,139098422403105),(150,111234531356220838533414989),(153,13355924648405873598509),(154,16174522521),(156,4612231017211802509372),(157,886401642377635721902182555727),(158,3948067152569081397327),(159,93696215596118192817561625),(160,1116978479159509025),(161,4612167936026800947247),(162,1753299),(164,8634112156672665083962),(165,72544035498868365467181078),(166,130870832177248432049020975),(167,168799163937402121557565596606912216186912),(170,11142914413086481178662),(171,59487983428382150590640564383324520527),(172,9298276034512545579121),(173,684626311486234648),(177,41875712499088504229061308863467503649),(180,2268332864237751696079547824632642534484048732568848449568),(182,1441218403963764753),(183,20605488388512722830974282736544792608),(185,16979730521),(186,596752993288739498590337114226),(187,132505580797976),(188,4612194984014521802769),(189,299615645461810701747874029590),(193,326709956828238887955766875344867997179936),(194,2609500278247919831964112394942857018977108007),(195,9335174021863693795442),(198,594280738954317114395754610720),(199,282280554095039643588122443794),(200,569508637734118009074925101103),(202,1360166259886776358),(203,3959767069),(204,1035948325248548978),(205,102816619585650),(206,100617327632498),(207,102816350781554),(208,76473745587089785239273586),(209,819754100241612915),(210,544998782669348889),(211,1116992773615460380),(212,136349979033720),(213,91277847448039477437923375),(215,313090684633481316903372031704600127332384),(216,1139547610426310770),(217,1116992773347049504),(221,15705358563),(223,1139547609419292786),(224,927827290380279867),(225,115461137539186),(226,62126433763345),(228,544961395582771217),(232,1441218405239021600),(234,38884584291486334148847883814657450006),(235,481935193277063238),(237,100617260679225),(239,58827831918639),(244,981868287690743863),(245,32438814507037),(249,9298240005715526549551),(250,614090803521191640591881420855),(251,11806461172968749006865),(253,5030631862444568627323948990152736),(255,114859759901112008570265632),(260,1121515066619011186),(262,76472896852210410891444338),(263,96722699348041941914181687),(264,1139547609352487026),(267,940939013525403961419945697309),(269,9335174026812032729202),(271,3948067150369521066031),(283,2515266397298923014271456770277404),(286,9335174026808475754610),(287,8855473085553354137647),(288,517972787932479526),(294,416),(295,175925887434800),(296,175925887434784),(297,1139547609620742258),(299,9335174016363585175666),(300,623996742056138865518175526967),(301,1612415116274950179),(302,1441218405171699737),(303,264949393471234821048244518918),(304,481941791085092943),(305,1139523965623861272),(306,62129319632943),(307,9298145403730307538999),(309,255045874448282419601043021871),(311,792357796619945124310748626976),(312,16980582617),(314,614080526028132168944518094881),(317,9335110950026084720754),(318,299612623036657764125637009455),(319,8634004010904221769771),(321,126454374121518),(322,1080966175620202557),(323,1017931725567844466),(324,428),(325,30790016974870),(327,136903694680217),(330,7261672152791911627048988138987567),(331,61146921975065661993044060364001869858),(332,32438747373585),(333,7181393999),(334,9298276019114752237646),(335,1035941177348661382),(336,9298280541413661401203),(338,9297996768445903142937),(339,33801217365467661710479232388333880489371964375074),(341,1017933926738837618),(342,517946396431884310),(343,62126165450784),(345,16980582607),(347,1823976541990764550),(348,4868357730336064831845895062315120),(350,1135020366264647741),(351,8855256894083166822423),(352,16712081565),(353,1135033560404377661),(354,4036603680928788265304912242890043921801691168),(355,1666451723256750181),(356,96723363376734269283360800),(357,1058460825155879027),(358,1080992568866095151),(359,70730646931578211273465906),(360,14429937710),(364,2312442300355490579888528234397719),(365,7261870192064704909931283600498710),(366,30789479956497),(367,183623811194954),(368,827016490278295077665666449487),(369,9150666024530091565088),(370,68723436552224),(371,1139547609016713330),(373,614090803521047486367787343904),(375,34155954825249060334985233),(379,12415533088),(381,4169450593402606780464),(383,4612194984013179772960),(384,940948080690412007721328410677),(385,120409006587962),(386,118761685852295),(387,16980312209),(388,68727060914236),(392,569518312129340214870402351126),(393,562982392705581081),(394,1441214007192518703),(396,16980582608),(397,2332724719933924086383570313297926),(398,76473745082632744527650841),(399,1080982120619196528),(400,62478827583201969768491270606204387384),(401,42041703714517525495347619473358512175),(402,1035948325248549011),(403,1540279456911474758),(404,120410684416114),(405,8855491124144945102947),(407,981901281160970386),(408,8855274910680699306016),(409,134155586650226),(413,62126165327889),(414,1080947483117223969),(415,166029410254865),(416,3991996744684384869592982791661288652735299618),(417,11807033199947459985440),(418,8855491099960185692214),(419,172631714652210),(421,203417369485362),(422,1053928084913078305),(423,7505070978808051422927532427984912),(425,16712081627),(426,23220412490),(427,206724829847640),(428,9298276004823047389298),(429,1540278906820018198),(430,1824012830304206920),(431,1080943079164600352),(432,1121510119151452193),(434,981902929555505267),(436,13651712129062132408370),(437,9335174029561348718773),(438,138549002207278),(440,16175030425),(441,9297996768449795579936),(442,432),(443,837748699420696601),(444,139104933027954),(446,1135039607785619480),(447,9335174024611533095065),(448,981870490875019297),(450,139104932765880),(452,132505648423112),(453,3221610538),(454,6288161051612162266237256459542575),(456,74962256181103973447884832),(457,1117010369292337304),(458,819738704729284624),(459,190221619183690),(460,745554),(461,1085493960878817304),(462,136351656902713),(463,32438814482449),(464,111229809129352856005836879),(465,8486322008206566809616),(466,119309226369078),(469,197365558796326),(472,1360219032015683619),(476,76473745587107379573063794),(477,747788327764030722479936454703),(479,8855491059270000443439),(480,1134992877669023777),(481,63779392733266),(482,136903224918173),(484,981870490338148385),(486,30789479899153),(487,4243016880121228681249),(488,1441220604195176496),(489,1035911484024496183),(490,76170812786576019994140704),(491,1062978718233084019),(492,108203104088588605979025455),(494,208915598712892),(495,837737704304345104),(499,15168348274),(501,69520097640875602649964591),(504,56628540211247),(506,940939013525403965817992208413),(507,58827899101231),(508,4027015210),(510,36574175471422334178689049),(515,16711393425),(516,131951194144814),(518,7261682063565781206096727329161263),(519,277330306866150144393750085666),(520,12683968544),(521,13282196226605859799080),(522,563012079787966481),(524,420),(528,62126366629905),(529,37783396483984737727635490),(534,8338910223695779127410),(535,9298212918691451330615),(536,517972784979566639),(537,8486340044052197433391),(538,9298194897142962077738),(540,138554169499683),(541,1121513417552896114),(543,9798270992),(544,101167351873582),(545,8633923006042299793455),(546,124259109585010),(547,5111761502069724716865965984759855),(548,9187564044321865908271),(549,13429788191944845393964),(550,62126433886240),(551,56628540203050),(555,1085495067303846033),(556,9335151511563211866284),(557,11806479219253095694365),(558,126456119320623),(562,321),(565,9150404794864540024864),(567,126456119574575),(568,8486470661088258187311),(569,1080943079433035808),(572,1116992772810154000),(574,208915598835772),(575,136905641074802),(576,1657386792259289136),(577,96723216208173269390852128),(581,1017928977057505394),(586,837770147146121331),(587,111230030769542853118722102),(588,1139547610090717298),(589,9298276030116244635762),(590,102816619479154),(591,102816619323506),(592,66528238829624),(593,101167351881842),(597,1040433780785995891),(598,9335151511563211866289),(599,9003029041347177382002),(602,96723215973965194959642656),(605,4243215057748501389391),(611,9298276030114432434290),(612,626472622134709627167352127603),(617,1139547610090455154),(618,3947873480190837784623),(622,4026925088),(624,1135039057962598461),(629,1116994974383554617),(631,108203325476538537428508710),(633,1099002566443196530),(634,846779546565165170),(635,1139547610761625714),(636,9335174027910873489609),(637,896319142465953906),(641,270246767189418022),(642,1121511768487010418),(643,1695790),(644,8338874179505261527154),(646,4027015218),(648,563012631691485213),(658,3547451),(659,66524144861216),(663,3758489632),(664,3481873),(666,481918149437308975),(668,136903627808882),(670,63225878470698),(675,1139547609419415666),(676,8338910223695174844530),(679,26391433527334),(680,1441182670238515217),(681,4612231017761558331496),(682,2580783),(685,3547439),(686,1396182408629731366),(688,3219821),(689,63225945612343),(690,76170001111835024124420143),(691,16980517080),(692,3449143),(694,3547447),(695,1121528812863414441),(696,1711436585125765149),(697,7505070978810781986970028349177906),(698,1711436585998639164),(699,508963937799495697),(700,126453636186214),(703,1017933924591100018),(705,13577366650333239574575),(706,3547457),(708,1053921485226065969),(709,69521278376644494291419251),(710,131951194325104),(711,85771705958428),(712,15167807602),(714,1950159247186976800),(716,36574175471421786637852720),(719,702640715096104976),(720,3514703),(721,139104932995186),(724,1504264403250888721),(725,3514711),(728,1441184320109936669),(729,1657386792527716369),(730,4026990640),(731,3514715),(732,128652659441770),(733,4026990624),(735,11585037196439035723823),(739,190222692999247),(743,508963388580814865),(745,96723363809133159824875552),(746,3416427),(747,3481963),(749,102816619225202),(756,1711436585663078507),(759,1441220604195176480),(762,3449203),(766,175925887369248),(768,544997684231733304),(769,1925166),(770,13577348635934461648913),(772,68727597850684),(774,1139535512979595432),(775,70730646787462470421659686),(776,4612194984014454849553),(780,108203325485551235583762470),(781,7748434218219788238904),(783,68727597850653),(804,83572682702872),(821,1116994972370288697),(838,100065357119542),(840,102264380375098),(842,113259496652878),(844,1135006073687965820),(850,1558308699096408138),(852,1117024661197946937),(853,11806479223651947700256),(854,684627416702001181),(860,544997681010171936),(862,138550948626493),(864,14905419600110645796898),(865,563012083009585200),(866,981904030141407378),(867,282280555164959807612756787240),(870,9298275974030614200352),(895,1053967119656738962),(899,5030634340138847922045896944132233),(903,563012079788089376),(915,14698094737),(917,14429692049),(948,196819561537571),(951,2941249),(952,85772108619809),(954,4665464295147507620797133302915088),(955,3383599),(956,108202698242195238399959087),(958,58829979664463),(963,7718264919),(964,3481959),(965,424),(968,12282380345),(970,16980582641),(972,11142297321521979711530),(974,37783101309046964621803567),(976,1441214006924009504),(978,1116978477548412987),(980,1360145915297792047),(983,111829881547431942942285874),(989,13960290457),(990,16175005903),(991,117657543163990),(994,3481935),(995,1121530463204606105),(997,14295441544),(1000,136905573474361),(1003,1974318),(1004,138548264091772),(1008,1892398),(1010,16980320409),(1011,16980238489),(1012,2072776),(1013,3481903),(1020,3449175),(1021,1745104),(1027,819739253143093302),(1028,12282118278),(1029,12550455386),(1032,3383631),(1037,1139547611097399480),(1040,941352386000977974),(1042,8486484121853924925523),(1046,1035930179346415677),(1048,102816552108086),(1049,1135035759427665981),(1051,118759336648840),(1052,3481969),(1053,11585118287070851620893),(1057,176475643273266),(1064,1360145915297783846),(1070,8855491110951476633678),(1071,16980517017),(1072,13208332681418425950255),(1076,1117005969499996217),(1081,1072111691360831840131811246127),(1083,131951059410991),(1084,1711436585461702716),(1086,1035946125889749126),(1087,14430101705),(1088,13577366650333239574576),(1089,3449191),(1092,14564384972),(1094,16711885004),(1096,136351858401432),(1100,9150233609146070204432),(1101,136903694032953),(1108,16174973137),(1113,1769677),(1114,136353804820632),(1126,8486186851289478258712),(1138,16711868626),(1139,1441220603993653277),(1143,1819518574713471015),(1157,9187577558973267239112),(1159,13208413754460270772294),(1167,11806425144171730042905),(1168,16711901329),(1174,119859250954375),(1175,12281389107),(1176,16711786649),(1180,13318999609771288756258),(1181,12550455324),(1182,14020088512500852465771),(1188,12349530259),(1191,11806479223655571611689),(1192,1507511),(1195,15503655095),(1217,12349530247),(1221,8486430115490425069607),(1226,1360149213027319846),(1231,11437499272096421175334),(1232,487304290122605574901487157182466651111458),(1234,11806479189566281744401),(1237,16711811276),(1242,111829881506892948957519927),(1250,12282282131),(1253,119861130453138),(1255,131953945788528),(1260,12282118289),(1264,1974499),(1265,1135026967362044060),(1270,1704025),(1271,138553096478876),(1272,14228791441),(1274,13577348635934797389872),(1275,13577348635934797389871),(1278,9150639005135377129515),(1284,9150548930945954291766),(1285,1080981022584717456),(1295,13208337187767973437478),(1297,119860794867915),(1301,9298276032309361516649),(1303,101167351873670),(1306,14020088512500852023325),(1308,109412029908202684592807978),(1312,842273747646120104),(1313,98967590600871),(1316,16711803037),(1319,14698340486),(1321,136903225057464),(1328,8633913996085943459883),(1329,9150620988537844391975),(1334,1657386792259280913),(1335,16711614617),(1336,96723363782084074471358512),(1345,14496800913),(1346,10537345169),(1349,8855491099955487432747),(1351,14497251473),(1367,16711811229),(1368,16175005841),(1370,136903761993873),(1372,1950117466550525999),(1373,136351992299640),(1375,9298212957725321977899),(1379,74962256217145972794523792),(1383,827018908129880225243970019415),(1384,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc34d8a390d25 0x1ebc0ab8572836b 0x6d42b1814f0692 0x17d444181c705d6) (w 0x4412685d50832 0xffc3e3414f8312 0x1741f481e503d2 0x15cc3d7811b04e6)) (q (w 0xc3c25288e5006a 0x71c1e58493091e 0x175420c85f51106 0x1df202ec189049a) (w 0x7941b48035104a 0x17400687110e5e 0x17d40e3802f029e 0x141c27681890832))) (q (q (w 0x36008811d031a 0x157408d80e300ad 0xcac09980db03a2 0x1d4407287150306) (w 0x15ec276800d0e92 0x220c1ba856d020e 0x4412685d50832 0x36283818d0312)) (q (w 0xbe0e380b505d5 0x17401a87870e5d 0x10bc0e3802f0542 0x44006811d0a0e) (w 0xa84137402f831a 0x474006802f0572 0x44083857b038e 0xd843f380e6801b)))) (q (q (q (w 0x183a017c10b0116 0x1ba413987af039a 0x1bc437986ed0622 0xbcc1a740578022) (w 0x15cc01e805305c2 0x141c02b818900bb 0x16840e383a70572 0x4420c85f50512)) (q (w 0x2d6006810b0116 0x36e37c84eb0641 0x18bc39384070209 0xd8402b86e90b66) (w 0x1bd437d843d01b6 0x17fc2f281c70de6 0x4420c85f5020e 0x15e05a800d0216))) (q (q (w 0x1c4c3a385cf0c75 0x2d4133805681b7 0x2d402e82b8816b 0x42c02b81890a0e) (w 0x16840e3800d0116 0x4420c85f50512 0x1d4202bc23f001b 0x17d40c4834b035e)) (q (w 0x1ae420c800d00ae 0x176008800d0ea2 0x37c0d58245133d 0x17205ac1890a6a) (w 0x13b400680570862 0x124c0d683c280bb 0x1ec4ca835104be 0x37c430840500fa))))) (q (q (q (q (w 0x103437986f503aa 0x71c37786f10292 0x17d444183750ab6 0x1f600680110832) (w 0x443a882650e8d 0x42c03e8431001a 0x10d202ec00d00ba 0x1f60c48117016a)) (q (w 0x62403e83470ead 0x3402e8057016b 0xdd42ad856d0a4a 0x10ac038400d8022) (w 0xab4352803300f6 0x26d414485b70a7a 0x17d4085831715a2 0x1f8400640338832))) (q (q (w 0x17605b83b080af 0x13ac0f2893106fd 0x41c2bd86f50f42 0x10f4119829680e3) (w 0x79c32780710df6 0x1e8422686b9123e 0x1a3c37986f502ce 0x15ec00683e3038e)) (q (w 0x4402b81070bca 0x1d440b3848280e3 0x15ec0b48750816f 0x17d40c4834b020e) (w 0xdd42ad805d0832 0x38e1db867e80bb 0x15ec0e38431016d 0x10c402e40e5820e)))) (q (q (q (w 0xf8c27680e5099e 0x1c40088057001a 0x174218842e80bb 0x176008805700e2) (w 0x1ba4038c3170ef9 0x1bcc1d3802f0dda 0xbe008805d0216 0xe9c21880330e61)) (q (w 0x341f1802f0022 0xf1a006c05d00ae 0xbe5578105071e 0xba4017893d0df1) (w 0x1bcc37a86fb0b06 0x174083860b0bca 0xce02b8011001a 0x9640f78a6f0cb9))) (q (q (w 0x15ec0e38a7103ca 0xcc0068011020e 0x29c02b80330862 0x15b4292805d0066) (w 0xdaa006c05706ea 0x71c26981a10372 0x1802019c00d0022 0x5c4378862f02e6)) (q (w 0x1be427585270fc2 0xc743274057838e 0xd9c1bd838f006a 0x17601981bb0362) (w 0x4400681c700ae 0x1b1428440578dea 0x164404a872b1506 0x5c435e862f0042)))))) (q (q (q (q (q (w 0x15ec37c852703a2 0x18ba04ac1c7020e 0x292437484070b66 0x179404a83090d7a) (w 0x1bec21e800d020e 0x4437986f500ae 0x1ae402e86f880af 0x1bd4008800d038e)) (q (w 0x2abc35e405d80ae 0x1bcc361844d05d2 0x1ae437c86fb02ce 0x1bd402b805d0022) (w 0x100453683de80af 0x9d42f286f900fe 0x1bc437481070066 0x13b43f085070376))) (q (q (w 0x17602b86f50022 0x1ba42d9803d0c5d 0x1bd437d843d0a0e 0x17408385e50de6) (w 0x1f9c191405d8022 0x42c045803303ea 0x440dd805700ba 0x27dc01786f8812b)) (q (w 0x10f436185e505d2 0x1bc404a86fb020e 0x59c02b80110de6 0xb7a04ac6f500ba) (w 0xcfc2d982f30852 0x47c1db8104814f 0x11b437480a70c5e 0x25437a805d0de6)))) (q (q (q (w 0xdd42ad81070bca 0x4402b82890b42 0xbc236816281cb 0x39437d86c305d2) (w 0x15c02e8167012a 0x4434786f30dea 0x176200816e80af 0x5c431c86370c4e)) (q (w 0xc20440958a4e 0xc3c136832681cb 0x5f40bf861b081e 0x42c124815f0b7e) (w 0xde1ba8525006e 0x17bc3a28a2b02dd 0x10e4006825902b2 0x71c083857b04de))) (q (q (w 0xaba073c0570022 0x41c2bd826f04b2 0x66402c809e8237 0x1634210858e80b3) (w 0xea408f809b0012 0x1e94235411d8082 0xcc204ac1c7012a 0xedc08f80950d52)) (q (w 0x71c02b87e109da 0x199c02e4095801a 0xedc198882d0cf2 0xe742dd85b10096) (w 0x1f84083857b012a 0x71c00684ed00ae 0xcc3f081ba8097 0x39a025c0110096))))) (q (q (q (q (w 0x197a02ec04b0fc2 0x256189865d01fa 0x1af42dd81e5051d 0x15ec1c781ff06da) (w 0x190a073c1070c16 0x199420381ef0676 0x25433282a50eba 0x44025805701ce)) (q (w 0xcfc44c404b80ba 0xdd42ad811f10ee 0xe7415780e280bb 0x2dc114811700ba) (w 0x71c083857b05c6 0x46c008804b00ae 0x176008804b038e 0x6ec071c2710361))) (q (q (w 0x4402e800d0066 0x294c459830c8067 0x2a145248aaf071e 0xabc35e866503ca) (w 0x15c226870f123e 0x12c02e81070af6 0x10ec54740e78066 0x4ce1c781e50237)) (q (w 0x8ac04a85ef08e6 0x3402b80e70eba 0x12c02e81070af6 0x190a019c0330022) (w 0x3d2025c757014e 0x19f202ec11f076e 0x18c204ac63b015e 0x19ea073c639027a)))) (q (q (q (w 0x39c0578673027a 0x1eec3f440e78216 0xf2404a80e705d2 0x3d63f0811d076e) (w 0x3d408ec3b70155 0x44283805700ba 0xf42c4405d8066 0x3d6083857b14e2)) (q (w 0x5ac0b880b30189 0xf741e8894f0602 0x15ec050836d0456 0x28603f860b0bfe) (w 0x28435e83090781 0x71c12c80f5007a 0x41c0ac80570872 0x286008805d0066))) (q (q (w 0x2ce32180b10cc9 0xf74563828d0845 0xf428380b30456 0x15c21c808b0142) (w 0xcc083860b02b2 0x286072801100ba 0x29c2062c38f0235 0xdb41e040f58b12)) (q (w 0x3d425287d08237 0x46c115830908fa 0x3d20a7c60b0af6 0x3d6083857b01fa) (w 0x92c0f788810cb9 0x2cc55782e901ea 0x15c01e814f0156 0xcc08385e50142))))))) (q (q (q (q (q (q (w 0x176072801100ba 0x47c1db87a9041d 0xdd42ad81070af6 0xedc04a40a182ce) (w 0x3d40b387a881eb 0xdd42ad80570142 0x28602e80110066 0x3d632f80ad0cfd)) (q (w 0xefa07ec11f076e 0x4405080fd10ee 0x28602e803300ae 0x15c0b387a914e1) (w 0xdd42ad81070af6 0x53e02e80110142 0x1d743a8822b07ed 0x15c0e38259029e))) (q (q (w 0x55e02e80110142 0x3143328143041d 0x50c32e4159880e 0x15ec0ac8a6f0166) (w 0x53c0f281ef020e 0x28402b800d02ce 0x55c02e80110066 0x101c41d867e801b)) (q (w 0x1d743a8814310ee 0xdd42928157001a 0x4402b805d0142 0x1c42019c7d7001b) (w 0x42c1ab827d006e 0x7c42da81070bfe 0x20b201bc5350172 0xd202bc2490356)))) (q (q (q (w 0xf7c317813f01c2 0xcc27681c70de2 0x20b408b844e80bb 0x1742d883b70cfa) (w 0x15ec0f885bb05ba 0x441ba856d020e 0x28600684610066 0x156c37c8a6310a1)) (q (w 0x44019875506ea 0x340508461038e 0x4d402680e68143 0x1bb423180df0092) (w 0x1bcc378805d071a 0x2841d3810b0066 0x441ba856d0ab6 0x47c107404d801a))) (q (q (w 0x15c1fb405d812a 0xcc02683b700ba 0x156c083857b0142 0x193a026c01106ea) (w 0x2bc1ef405786ee 0x13b41db866f015a 0x34230804c80bb 0x8da026c0a10176)) (q (w 0x24e420940a18302 0x4c40b080a08173 0x15b42dd852f039e 0x57c3cc40a186ea) (w 0x8bc1a040bb8222 0xa9c2dd852f0142 0x13b400684750292 0x37c377868f099e))))) (q (q (q (q (w 0x2ec20c85f51106 0x1bc402683750ab6 0x852050c0110de6 0xdd429283f1048a) (w 0x28401941318312 0x16ec1db882c8143 0x15b44cf803301be 0x14d209fc0a106ea)) (q (w 0x4c43a3839b0452 0x62409f81ef0066 0x168c00680110142 0x34230804d001a) (w 0x1741e787d68143 0x158a09fc0a1001a 0x28402e813f048e 0x6dc12983b880bb))) (q (q (w 0x134c0d080690672 0x6ec02e83790932 0x22c0268011038e 0x13600684610142) (w 0x94429782310681 0x106444181070af6 0x79c0f689a080bb 0x1bec06f80bb00ba)) (q (w 0x1bbc37981490de2 0x156c00684750d1e 0x13420c888306ea 0x4c40a6405d8022) (w 0xb0404a40698e8e 0x18bc54186bc8143 0x6440fb81d106ce 0x41c2bd86fb00ba)))) (q (q (q (w 0x1d5a02ec033009a 0x156c02e807d00d2 0x4402683750ada 0x118c14a405d8066) (w 0x1064441800d0292 0x17408580330022 0x15b42928033016a 0x4402683750ab6)) (q (w 0x1a6174813c80bb 0x74c118816105b1 0x15ec128852f039e 0x1f61ba856d020e) (w 0x13ac1c788b3021d 0x1f40f281ef0c9e 0x1bec01980df0176 0x1a3c37786f30de2))) (q (q (w 0x156c02e800d038e 0x1f6008804d06ea 0xdc434182170e6d 0x71c0468663026a) (w 0x2d6026800d0022 0x2ee08b844f0e9d 0x2ec35583130169 0x182c2bd81c7011a)) (q (w 0x16dc1ba8525020e 0x1f4008804d0512 0x65c342408d8066 0x1340068abf0582) (w 0x234019807d0022 0x18ec062865c816b 0x26940f283f70177 0x2d411583130bde)))))) (q (q (q (q (q (w 0x17403e8033011a 0x1f600881070af6 0x1aa046c26b0215 0x6ac06f82490496) (w 0x2d608587450e9e 0x1bb2062c0e70791 0x1bc4374802f00d2 0x4a017c10b0de6)) (q (w 0x74c1b3807b0f7a 0x13ac06f83710322 0x1bc437d838d0df2 0x15b400681c70d1e) (w 0x13414485b706ea 0x4e019807d0216 0x1d5c3aa822b04f9 0xf7403540698e7a))) (q (q (w 0x2d40d5822b0496 0x1a608580df00d2 0x118c18589ed006d 0x50c11581650c72) (w 0x1a43a3874f0e9a 0x156c083860b08ea 0x4c14485ab06ea 0x174008804d001a)) (q (w 0xba009c03300fa 0x4cc046402f86c2 0x1cf43a380a1041e 0x1af401783f70582) (w 0x17400682c106a6 0x4402681070af6 0x4603e80330026 0x3600884610019)))) (q (q (q (w 0x4631d80b10cb9 0x4e14485b70d49 0xce3ab858905c9 0xe7201bc25d0ced) (w 0x1c3c15786e50fce 0x3436780250dbe 0x354084404d8a0e 0xe601f803880bb)) (q (w 0xfc034c8770b29 0x136283804d06ea 0xfc04a80910b71 0x2bc048866e80d7) (w 0xfc01c862f0d22 0x1341ba855b00d6 0x118c021850708d2 0x27f419f86408073))) (q (q (w 0x19b4114844c809b 0xca4173406b8052 0x304199407b833a 0xde4021807b0186) (w 0x12bc43f890a80f7 0x1f61bc83af0376 0x1b5a03dc07b08da 0x153c3368185075a)) (q (w 0x298436e816703d6 0x141c00686df088e 0x78406a8154811b 0x156c04682af03ca) (w 0xdd2050c50706ea 0xdca058c1670b2a 0x23436740b59492 0x1bd2046c469001a))))) (q (q (q (q (w 0x23604685070162 0x2a2c52481970cfd 0x23423485070142 0x1ac36f408d8072) (w 0x141c035c00d0d9e 0x141c05a81f28143 0x11a4050803900f6 0x1ee2368463011a)) (q (w 0x2ac046c20714dd 0x340128a49007e 0x162a01cc07b0072 0x1d424a80ef149e) (w 0x9fc374407b8072 0x276403440a18072 0x15d418386e480d3 0x17943058229092e))) (q (q (w 0x1b8c083866d0802 0x1b7c01483a50db6 0x2c601c800d0d9e 0x2d601c832500f5) (w 0x1be40fd83a70df5 0x39e1cf86828187 0x1904341817103d5 0x1c6c42e855281df)) (q (w 0x1e24200813b053a 0x10543b1410f8f16 0xf54019810f0c82 0xe40618603074e) (w 0xf405880b50002 0x21f4033858a8187 0xe406180b100ea 0x1bc4302862e821f)))) (q (q (q (w 0x4c601c86f90dd2 0xbd415d827700d9 0x4c487812d026e 0x18644fa84dd0902) (w 0x1c340b8816d0796 0xe400686310e26 0x16142eb8839049a 0x1e24200876906ea)) (q (w 0x4ec1d040138f16 0x20e420086030026 0x1902009c78b0f12 0xe400987190b9e) (w 0xa0c4164013807a 0x4c31c817109ba 0x1e2c41c803d0262 0x17d40878001058e))) (q (q (w 0x1252009c0c30832 0x3b405e406d8006 0x4c036c00300da 0x7fc37240138162) (w 0x41c2bd860b074e 0x341bd80b50d9e 0x42418140b18026 0x9cc301860f01aa)) (q (w 0xe400686cf0dd2 0xb941d3871a816b 0x30e01c863102e2 0x189432184770ae1) (w 0x13741e5817107d2 0xea41d386bd0066 0x180c01e80c304e6 0x1e2c3c48001016a)))))))) (q (q (q (q (q (q (q (w 0xce05881070c16 0x2c60b8882d09b9 0xcc01e86390752 0x5c4183862c8067) (w 0x8a41fa84dd0dca 0xa41d286d70cda 0x41c305800d0d9e 0xa242db83750a4a)) (q (w 0x1ec03388e4816b 0xd9c44d852e8187 0x18bc25d817114da 0x179401c86e90dda) (w 0x173c00440ed820e 0x712084c0910d2a 0x43e01c86310382 0x189411480650b61))) (q (q (w 0x41c2bd85cf00cb 0x1d408480ed021e 0x2d401e80c30002 0x1d601980130072) (w 0x24401e80b100c9 0x1bc400686db00f6 0x75a032c3750b0a 0x180c07f874704da)) (q (w 0xf431c817105e6 0x1bc426780650002 0x1cbc01c87110d3e 0x4e009803300ea) (w 0x34009806d0dbd 0x1004536843e8027 0x1e2c087883901de 0x1960f284408067)))) (q (q (q (w 0x341a283a70dc9 0x1af403285ba80db 0x842bf83a9074e 0x86009860300da) (w 0x1b4c30180850dad 0x1960108039001a 0x244036c0411011 0x1ee01e813080eb)) (q (w 0x166009803900b1 0xcc0be882d0a19 0x1ec0dd80590a92 0x4c301878b1072) (w 0x6ec01e85910042 0x194009860300ea 0x143408986c68067 0xad40cb81f9072e))) (q (q (w 0x1d6c3a885fd01f2 0x1cfc37a87150e66 0xcc142867f0662 0xdd42c2800d00ea) (w 0xe430182890b6e 0xce009802100ca 0x16e42c685e90fb1 0xa8c2718041094a)) (q (w 0xed44468269076e 0x2442038aaf1416 0x41c30586030072 0x61c143832e80b3) (w 0x180c0dd80d9075e 0x794251844080f7 0x16403d86bd0b76 0xe403280210026))))) (q (q (q (q (w 0x8603580138066 0x2022019c09b13b1 0x8402cc03b08ba 0x7424a40658026) (w 0xe423883650b16 0x1dc0348374803b 0x19401080130072 0x16a41f281528027)) (q (w 0x1ba4378862f14da 0xf1455740218072 0x1a61db875c80cb 0x184203bc7e10025) (w 0x18bc37d86f302e2 0x1da03dc0390dd2 0x7944ab406b80d6 0x1dc0358013055e))) (q (q (w 0x21dc23383be80d7 0x1632009c6f50026 0xc00980858076 0x92009c07700d6) (w 0xf4006801300b2 0x19740fe8a70807b 0xac08e406b8eaa 0x4e40d4814080ef)) (q (w 0x46c115810b01b6 0x1e2c41c813100ee 0x1de00980410072 0x6ec03b85911011) (w 0x3401280410c06 0x11a03bc03d0026 0x9401c819500ba 0x15da02ec00d0026)))) (q (q (q (w 0x196c31186530802 0x1fac02e40b183fa 0x17603b803d0f16 0x11741d383b7013d) (w 0x2d60068013004a 0x28ac38d85770c85 0x20e42bd813107a2 0x30e01c878b020e)) (q (w 0x5c1ac898303ca 0x5e006802508ba 0x30c3e280b1159d 0x17405a80170f16) (w 0x21dc00980390216 0x202200bc077007a 0x119c00b405d8122 0x79435e85b480ef))) (q (q (w 0x65a058c957023e 0x49c03580a3022e 0x15ec0b380b1020a 0x1f8401d805d020e) (w 0x4c012801700ee 0x3544e24077801a 0x1af440481670a06 0x1744ab811f03ca)) (q (w 0x9400b87e10076 0x290a051c00d0026 0x19c44881c301d6 0xec4048957138a) (w 0x794439806a80cf 0x41c1ba85b50af6 0x1dc051806680d7 0x340098025002e)))))) (q (q (q (q (q (w 0x1de3f2883680cf 0x1ec11581df0ead 0x119c0be80770b6a 0x804078801503c6) (w 0xe44ab804703ca 0x9400b87e110ee 0x1de0338013001a 0x119c03d822b00d5)) (q (w 0x21dc03b811d0166 0x9400b80670fc2 0x21200bc00d0026 0xf4403440678006) (w 0x41c0f0857b03ca 0x2bc33f858d0032 0x19c072863d10ee 0x4c01280030dea))) (q (q (w 0x28ba00bc017001a 0x1a610380679292 0x2a3a033c03b00cd 0x27a035c47f09be) (w 0x2ad418c407788ba 0x13541a6407b860e 0x19c0f2810502ce 0x1f8403d86bd08ce)) (q (w 0x101c03480f5007a 0x5c00680250076 0x1d4012403d8026 0x49c0594069801a) (w 0x93c010822b010b 0x23403281e510ee 0x20e401e800d004a 0x15ec3c587c50fd6)))) (q (q (q (w 0x1a400b8013020e 0x10f417d40218026 0xbc05980110456 0xba404581bb01ee) (w 0x21dc03281e5155e 0x23419e802100ea 0x4c01280170752 0xf42034c03d001a)) (q (w 0x5f4059822b1086 0x21dc003823d08de 0x22c010806900ea 0xea40468057067a) (w 0x194101820503ca 0x4c0128017007a 0xf440424021801a 0x1f8443b81070af6))) (q (q (w 0x1940f2808d00ae 0x340128017007a 0x1a62034c0210026 0x30406482e70f3a) (w 0x1ea42aa8218810b 0x21407881e302fa 0x1f8443b8011022e 0x80c010806908ce)) (q (w 0x282c1968065040a 0x24455783a905d2 0x15c19e808b0072 0x340128017011a) (w 0x2340558013007a 0x4c0128017007a 0x5e3eb8013801a 0xe43748a1f0de1))))) (q (q (q (q (w 0x19f412e865c8043 0xa6433e403d8de6 0x24bc10940658c76 0xcfc31282290b62) (w 0x41c2bd8065022e 0x1a61ba85250ab6 0xe405081c107f1 0x23601d805c810b)) (q (w 0x47c00080710079 0xf600980e108be 0xf435e85750df5 0x27e01c86e90dda) (w 0x214131803d006d 0x11d401c845f023e 0x15ec305809f0fae 0x199201bc013020e))) (q (q (w 0x15940fe815d0e0e 0xb542dd84dd0aea 0xef44f786bd05a6 0x182c3fd87d7006e) (w 0xe940198107011a 0x34009830b078e 0x2940708000806f 0xdc39b86830102)) (q (w 0x182c29285b7011a 0xcc08383750512 0x3418583c7074a 0x7f40ad40378026) (w 0xe9c35e85bb09ba 0xdc400b83a9006e 0x594073403d8026 0x1be432080170752)))) (q (q (q (w 0xf1a01ec037007a 0x19b43058a351042 0xa437183a5020e 0x4c23a800d0d9e) (w 0x18bc3358550813f 0x41c2bd82c88143 0xdf44d286228147 0x41c2bd80a303fa)) (q (w 0x4d4050c0a1076e 0x41c2bd80370026 0x98437940a3802e 0x1ba4058c6ed0de2) (w 0x28c22f80690072 0xdc009801d0002 0xf601e809f002e 0x2d631781650b29))) (q (q (w 0x156c19f81970c49 0x119c03240c386ea 0x28c05a80c3022e 0x5c01b8375007a) (w 0x117c026403d813e 0xdc00983750ab6 0x10ca01bc017007a 0x3401b80250122)) (q (w 0x12ac02e403d802e 0x3401b8025007a 0x1e1c3048738807b 0xdc4023811f0d7a) (w 0xdc08580130072 0x1f6202ec03d002e 0x1af44f786090136 0x22c18581270726))))))) (q (q (q (q (q (q (w 0xdc02e80ab0026 0xdc4055405d807a 0x4c01d892d0123 0x198c1b880a48137) (w 0x2b430585b70a4a 0x1a0c083828906ea 0xf404d805d0062 0x4a01bc013006e)) (q (w 0x19f201ec0370582 0x2ac4316405d858a 0x19b411484dd02ca 0x343678025074a) (w 0x27e00b803d0026 0x139c0ee81bd01e5 0x19ea051c0130ade 0x15ec2d8867900ba))) (q (q (w 0x1763c585d7020e 0x29601b83530025 0x21601c80850dd1 0x2c206cc271006d) (w 0x36405181e500ba 0x13b422f808504b6 0x1e24267801308ea 0x27c00e80010f16)) (q (w 0xdc01e8017014a 0x8401d806880bb 0x129427283ff0892 0x7740be845f059e) (w 0x16ec0f281e101aa 0x74000805d0d7a 0x4c3c58789014a 0x27c01b8017007a)))) (q (q (q (w 0x117404d83ea803b 0x5c01e809f003a 0x6ca00ec01308c2 0x19b4114801306e2) (w 0x8600686cf0052 0x16c02f80830001 0x3e40fc818f0152 0x16ec28685ab0252)) (q (w 0x840cb828909ba 0x1b6c014866d0452 0x1b3c36c86d30dc6 0x600e8039001a) (w 0x1d404680a10099 0x156c083857b026a 0x4009845f06ea 0x19408b80c28043))) (q (q (w 0x5c02c8375016a 0x4c000845f0042 0x423080128003 0xea401980908003) (w 0x3400080250026 0x8ac1fb80108043 0x2341db80570166 0x9422f813500ea)) (q (w 0x46009800d0002 0x4400b846100ed 0x4c0068001004a 0x59426e40018042) (w 0x9449087d70c5a 0x4160866d0452 0x4600686cf0026 0x742d185110dc9))))) (q (q (q (q (w 0x4160866d0d9e 0x3400886d70026 0x8444f08186801b 0x4c000801d0072) (w 0xdd455c80648023 0x4c1a980008043 0x594033862e8067 0xbc2dd84dd03ca)) (q (w 0x1af400b800d08be 0x416080330022 0x794033402f8026 0x12ba010c5bb0042) (w 0xc2c03387fb00d6 0x84045809b008e 0x117c01c81bb005e 0x1af400e8017001a))) (q (q (w 0x416080330022 0x600984610026 0x8e4000400d8326 0x4e0cf80008023) (w 0x200bc09d0001 0x24c000401d843a 0xbe04c80008043 0x2019c2210001)) (q (w 0x8ec00040378336 0xf640580008073 0x2026c48b0001 0x20c40004057893a) (w 0x16e520800080b3 0x202ec4f30001 0x1414000405f89ea 0x19e55d800080cb)))) (q (q (q (w 0x2034c93b0001 0x110c000406b939e 0x13e027800080eb 0x2037c06f0001) (w 0x127c00040778c1a 0x2162ed80008107 0x2046c4fb0001 0x10b4000402d805a)) (q (w 0x24e13d80008123 0x204cc2d10001 0x14000409b81a2 0x618f8000800b) (w 0x1a5201cc0390009 0x276017803d0536 0x19b437282350bf9 0x286232809f8052))) (q (q (w 0x32406580c7000d 0xbc04c8041000f 0x16e403886948147 0xd40518041007a) (w 0x141c01786030132 0x7a4473403d802e 0x1e1c020c7390cee 0xc6a038c3750b0a)) (q (w 0xe64146870b0d2e 0x16dc3f4808106aa 0x7426440998512 0xbc036400d801a) (w 0x79c0e7401d807a 0x101c33d403d8302 0x1b600e80df0746 0x113c07d81110171)))))) (q (q (q (q (q (w 0xb6c1ad40a387e2 0x62c00782b6814b 0x28c0f8855d03a6 0xf40a981670d82) (w 0x4641ba856d0ab6 0x220c1ec82930242 0x3e06f82410832 0xf61ba855b0229)) (q (w 0x28e10280eb03c1 0x1212008c01106d5 0xc143f440b188a6 0xbfa059c8890b16) (w 0x116c32240b5846a 0x174c0f786650cbe 0x16435c806a8173 0xbdc4a8405980ce))) (q (q (w 0x31e230858a8187 0x292068c1650821 0x191c00740a584e6 0x3e32c865d0cb6) (w 0x1a54346821f0af1 0xe2c22f887681b3 0x37e1d181d281b7 0xb742dd859f0c85)) (q (w 0x392073c1e501cb 0x2e404f40eb873a 0xfc41e940ed90ee 0x3941ca8165013e) (w 0x223204fc3750b0a 0x107408088a90162 0xb340f083851036 0x28e00e80a3040a)))) (q (q (q (w 0x1ca431981c90ca9 0x1c6c025875c8163 0x3be05386a88097 0x1b5c32b81a50e6d) (w 0x32c121803281e3 0x8406080c9017e 0x1ec01d80f3805e 0x117c404805881ef)) (q (w 0x3dc01d802f003a 0xbc356806880b3 0xe043c3810a81f3 0x16600b802100b2) (w 0x2fc00480d10065 0x346017801d0182 0xf5c44684f90619 0xc64511845f0596))) (q (q (w 0x43406d40fb802e 0x3b206dc01d01f6 0x161422f80fb8156 0x8406d801d06ea) (w 0x39c4c140ff80b2 0x2ac06880db01fe 0x3fe00e80590042 0x3ee1ba858501f5)) (q (w 0x2ac00e845f06bd 0x3fc1ce80590042 0x117c43b80c281ff 0x84055801d01fe) (w 0x2742dc405980b2 0x30e017803b013b 0x4341c540ff80b2 0x68c23982230066))))) (q (q (q (q (w 0x2ac01788770022 0x7402c802101fe 0x31c06c87be8023 0xa041c440c78b72) (w 0x37a06cc37b06c6 0x3c02281ef00f2 0x31c06c8035019e 0x161407f801108c2)) (q (w 0xa242db83750ada 0x7400b802f00b2 0x1140bb8034801f 0xe540b280a100e2) (w 0x161400780e501da 0x2ac00e801706ea 0xf32007c02101fe 0x2f4324800903b6))) (q (q (w 0x28c016805b0136 0x3fc00e8059005e 0xbc04e4011801e 0x3940f28950808b) (w 0x3c008802100b7 0x7401080ff0156 0xd43c380f0801f 0x18c42e386348023)) (q (w 0xa242db82dd0c76 0x7402c8017073a 0x8407f80ab001e 0x240ed82dc80e3) (w 0xbc00e80c1017a 0x78a04dc0210156 0x18d2006c02d001a 0x10642fa82c70132)))) (q (q (q (w 0x12a439b409d802e 0xbc4176809906ba 0x54c029812b11de 0x5f42b982cf067e) (w 0xb742fe81e503b2 0x2c4163809d02ca 0x16142ad85f50166 0xa241ba84190b42)) (q (w 0x3a400684610766 0x49404d800b000a 0x5c0178071005a 0x2ac007801d00b2) (w 0x3aa005c02101fe 0x2ac02d400d8156 0x3fc0058021001a 0x36a005c01d001e))) (q (q (w 0x543e5400d81ee 0x3407989e3001f 0x2c0108017071e 0x282c013830c801b) (w 0x159c45983c701a2 0x8408f87e50056 0x282013c00b005e 0x69c12282350d9a)) (q (w 0xdd42c280e5096a 0x42c3c383c88057 0xe1c031402b8056 0xb6047808903b2) (w 0x39408580810791 0xa242db802d03ca 0x5400c802b005b 0x3401380f30076))))))))) (q (q (q (q (q (q (q (w 0x2c00b8021003a 0x14bc0778478801b 0x168443b80b70722 0xdd42ad85850512) (w 0x112029c1070bca 0x841c789e3001e 0x9c006800b002e 0x11401d802a801f)) (q (w 0xb2015c0170042 0x30c02380150032 0x34013800f0056 0x5c010801d0016) (w 0x2a006c4630017 0x384008400f8566 0x21dc1a14011802e 0xdd42c280110156))) (q (q (w 0x3e0078021003a 0xfc008c0430135 0x36005800d001e 0x3e010803f01f5) (w 0x3c008803f0015 0x118c006800b003a 0x5e42dc400d8016 0x1ac234800905d2)) (q (w 0xe3c091803f078e 0x1a43f3802f0fb2 0x26005800d0086 0x1f9c017861f0fb1) (w 0x10c004806700d2 0x192004c00b001a 0x151c0df820b028a 0x194c0f786d28017)))) (q (q (q (w 0x7bc052865a801b 0x220c3fc8569003a 0xa4473866c801f 0x34c32a40118dca) (w 0xcba007c1ef001e 0x278402682ab088a 0x6600480370106 0x2a2013c01f0039)) (q (w 0x2a015c0170012 0x52a005c00904e2 0xf2016c2af057e 0x3400782bf0396) (w 0xac01a8419005a 0xf600e845f08ce 0xf34056806d03a5 0x15b4085801d00f2))) (q (q (w 0x101c322404586ea 0xbbc18a8623046a 0x194c332865f0cb6 0x15ec085801d008a) (w 0x72c0a94045820e 0x114125800d001e 0x2c1ba84190ab6 0x117c233803d0116)) (q (w 0x844050400d803a 0x282007c0250012 0x1b7c0b3800f0016 0x7422f800d004a) (w 0x74233801e8017 0x5ea006c00b08be 0x1e433d867304e6 0x298c010810b015a))))) (q (q (q (q (w 0xdd40a5856d03a6 0x3e00e810b00f2 0x106420088830ef1 0x194c331865f0cb6) (w 0x74085839d001e 0x2c006846708be 0x3e22f86de801b 0x741fe80a91411)) (q (w 0x1b8c32680250012 0x119c36d8017001e 0x2005c00b001a 0x38c166400d855e) (w 0x2e2007c009003a 0x3c083857b0042 0x472007c01d0016 0x171c419403d80f6))) (q (q (w 0x21e43324045857a 0x16d40f281ef0176 0xe0407a8167008a 0x182c0048049080e) (w 0xf414485b7020e 0x74005800f002e 0xf401080aa807b 0x24071400f801e)) (q (w 0xf405a86e4807b 0x1b74014866d0dbe 0x2c166800f004a 0x115c0ba400f803a) (w 0x12bc16984db090a 0x2a41f389ab078e 0x2402789e10616 0xa4055809e8053)))) (q (q (q (w 0x3c16084610f2a 0x32007c017003a 0x182006c01d0012 0xc15f875b1396) (w 0xd400e8009055e 0x11e15786de8007 0x197c3ad836f0005 0x3401a8047055e)) (q (w 0x3c1ce8017003a 0x12b40a380548007 0x1294111845909fa 0xaa40b384a10b6a) (w 0x3f4018826906ce 0x8445a89f1060e 0x7400583af023a 0x3c001808b073a))) (q (q (w 0x840228380808f 0x16dc083857b062a 0x3d2024c01d0512 0xc02380490042) (w 0x3c1ce80170016 0x73c03c88cc8007 0x6c03a817d0516 0x6e1ba856d003a)) (q (w 0x1b7436b82610db5 0x16ec111801b0da6 0x5c005802b006a 0x3c0018461073a) (w 0x8402280408037 0x16ec2bd85b70022 0x2c00d81070512 0x46007839d002e)))))) (q (q (q (q (q (w 0x128425283af095d 0x159c01083670062 0x6ec007839d002e 0x2c001800908c2) (w 0xe4a005c0110116 0x22c05589ef0616 0xc008800b0042 0x2652001c017001e)) (q (w 0x15ec0028777021a 0x15c3d080d501d2 0x1e4423880011012 0x240498037003a) (w 0x40c106400188ce 0x15c0ee802f0dfe 0x160048003006e 0xd8a005c0170121))) (q (q (w 0x23402e84c709be 0x77401780bd0dfe 0x3e004803700ae 0x15c02f80e90071) (w 0x5c4048091086e 0x1400480830002 0x119c23740018006 0x16004801d006e)) (q (w 0x24401786ff00ad 0x4002800f002e 0x2a000c0030012 0x24001801913c2) (w 0x843b880f88007 0xd2000c0030002 0x11b40004003805a 0x2e2348000800b)))) (q (q (q (w 0x24231801700f9 0x118c52480b8801f 0x400781070af6 0x46002801d0016) (w 0x4436f81670141 0x118c00e82d700de 0x4002800f0012 0x34001400b8016)) (q (w 0x14005839d003a 0x2400082d700de 0x2aa001c00108c6 0x40018021007e) (w 0x1dc22884f68003 0x2410481bf04ae 0xe004821b0002 0xa002c2f30b31))) (q (q (w 0x1a001c001071e 0x1ca003c009002e 0xe0c29c8363053e 0xbc01d80090042) (w 0xbc01d80070002 0x11e4072400b88d2 0x1e5400182cc801b 0x21a001c01d007a)) (q (w 0x1dbc1f6400f8012 0x18e420087a104e6 0x18f423c83a30c62 0xbbc38c40118c82) (w 0x14aa00cc74d0eb6 0xac4011844b0ac2 0x102c09782df00a2 0x35c53685b305e6))))) (q (q (q (q (w 0x54404b898b01ba 0x20e429883bb02a6 0x15ec2c087771022 0x1fc00e801903ee) (w 0x1436d40198002 0x6440386df0dc6 0x47c27688770022 0x119c2138003003a)) (q (w 0x1f9c1d3800f006a 0x14a002c45f0002 0x47c002801d08c2 0x1600087e70006) (w 0xc002885f003d 0x16000801d0fce 0x29bc00581e506bd 0x74233800108be))) (q (q (w 0x2e22f8467004e 0x11840f280c306bd 0x74005800114de 0x2401d80cc801f) (w 0x740298005005e 0x3e230800f0016 0x3c00582cd0039 0x29bc01480e68023)) (q (w 0x41b88135003a 0x20cc10f80a08033 0x12d443481650586 0x6406180e5001a) (w 0x2a401a83750b0a 0x3c0088371026a 0x4004801d0016 0x84121400b800a)))) (q (q (q (w 0x2fc06480cb0066 0x2c006c0430026 0x160178009000a 0x2405f80130065) (w 0x543f280728017 0x7c42da82230016 0x7423083af10ee 0x47c0028025005e)) (q (w 0x18e2005c0010042 0x18f41d1863109de 0x19ec1778672801f 0x4608580af0cfe) (w 0x441d183ab001d 0x47c085800f90ee 0x9400e800b0002 0x1400180210062))) (q (q (w 0xef2001c00110be 0xf1c50580170042 0x2e000838f1166 0xaf411a80a70c49) (w 0x2540f885b509c2 0x1f143f5804b0282 0x2c010878b1072 0x9423380c310ee)) (q (w 0x2e00e8003000a 0x22c017803b000d 0x1dd40108010800f 0x741c783c705d2) (w 0x46012810b0002 0x94085800f0281 0x21dc00580110042 0x2e00e8005000e))))))) (q (q (w 0x1b1424d400f88be 0xba41e387fb071e 0x3c0dd8095018a 0x2c1b8813508c2) (w 0xbc0048003000e 0xe002808b0002 0xbc00187e70019 0x2022000c0010012)) (w 0x24000802f010a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h75 h79 h80 h95 h96 h97 h110 h111 h112 h114 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1423,Z2652,Z3859⟩,⟨Z588,Z1781,(R Z2884 u55 55),Z3958⟩,⟨(R u82 Z997 82),(R u112 Z2052 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4083⟩,⟨Z1239,Z2258,Z3617,Z1239⟩⟩,⟨⟨Z159,(R (R Z1495 u95 95) u125 125),(R Z2696 u114 114),Z3886⟩,⟨Z671,(R u98 Z1836 98),(R Z2963 u125 125),Z4006⟩,⟨Z1051,Z2094,Z3335,Z4118⟩,⟨Z1282,(R u77 Z2320 77),Z3686,Z1282⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R Z1550 u96 96),Z2757,Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2997,Z4026⟩,⟨(R u82 Z1113 82),(R u110 (R u98 Z2154 98) 110),Z3491,Z4147⟩,⟨(R u82 Z1328 82),(R u63 Z2396 63),Z3774,(R u82 Z1328 82)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2837 119) 127),Z3937⟩,⟨Z936,(R (R Z1983 u7 7) u55 55),Z3117,Z4047⟩,⟨(R u32 Z1187 32),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3564,Z4166⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3817,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z1436,Z2656,Z3868⟩,⟨(R (R Z612 u75 75) u80 80),(R Z1795 u97 97),Z2922,Z3982⟩,⟨(R u82 Z1011 82),Z2056,(R u63 Z3269 63),Z4101⟩,⟨Z1248,Z2265,Z3632,Z1248⟩⟩,⟨⟨Z184,(R u32 Z1503 32),Z2710,Z3899⟩,⟨(R u110 (R u77 Z707 77) 110),(R u98 Z1840 98),Z2968,Z4010⟩,⟨(R u18 Z1077 18),Z2109,Z3349,Z4122⟩,⟨(R u18 Z1293 18),(R u112 (R u110 Z2359 110) 112),Z3721,(R u18 Z1293 18)⟩⟩,⟨⟨Z353,(R u32 Z1620 32),Z2768,Z3921⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),(R Z3015 u114 114),Z4031⟩,⟨Z1126,Z2170,Z3498,Z4154⟩,⟨Z1343,Z2488,Z3789,Z1343⟩⟩,⟨⟨(R u65 Z452 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 (R u119 Z2846 119) 127),Z3942⟩,⟨Z951,Z2011,(R (R Z3122 u123 123) u128 128),Z4053⟩,⟨Z1192,Z2226,Z3575,Z1192⟩,⟨Z1397,(R (R Z2615 u55 55) u59 59),Z3828,Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1452,Z2671,Z3877⟩,⟨(R u79 (R u77 Z645 77) 79),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨Z1027,Z2065,Z3318,Z4108⟩,⟨Z1260,Z2269,Z3641,Z1260⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1513 32),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u32 Z794 32),Z1854,Z2978,Z4015⟩,⟨(R u18 Z1087 18),Z2117,Z3395,Z4128⟩,⟨(R u18 Z1303 18),(R u112 (R u110 Z2368 110) 112),Z3735,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z378 u7 7),(R u32 (R Z1629 u31 31) 32),Z2788,Z3926⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3086,Z4036⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2185,Z3519,Z4158⟩,⟨(R (R Z1364 u31 31) u59 59),Z2513,Z3800,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z475,Z1754,(R u127 (R u119 Z2852 119) 127),Z3947⟩,⟨Z963,Z2018,(R (R Z3198 u46 46) u61 61),Z4059⟩,⟨(R u32 Z1202 32),Z2239,Z3591,(R u32 Z1202 32)⟩,⟨(R u32 Z1401 32),(R u119 Z2621 119),Z3833,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1473 u13 13) u31 31) u61 61),Z2682,Z3882⟩,⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1826 98),(R (R Z2959 u123 123) u125 125),Z3996⟩,⟨Z1039,Z2077,Z3325,Z4112⟩,⟨Z1273,(R (R (R Z2299 u13 13) u46 46) u61 61),Z3680,Z1273⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1533,(R Z2751 u125 125),Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2991,Z4020⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),Z3458,Z4132⟩,⟨(R u82 Z1319 82),(R u110 Z2374 110),Z3756,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R Z2802 u114 114),Z3932⟩,⟨Z924,Z1963,(R Z3096 u59 59),Z4042⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z2195 u59 59),Z3542,Z4162⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z2539 u97 97) u114 114),Z3808,(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z522,Z1768,Z2875,Z3953⟩,⟨(R u18 Z981 18),(R u112 Z2042 112),(R u110 Z3220 110),Z4063⟩,⟨(R Z1232 u96 96),(R u112 Z2254 112),Z3613,(R Z1232 u96 96)⟩,⟨(R u32 Z1407 32),Z2636,Z3847,(R u32 Z1407 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1424,Z2653,Z3860⟩,⟨Z590,Z1782,Z2904,Z3959⟩,⟨(R u82 Z998 82),Z2053,(R u63 Z3265 63),Z4093⟩,⟨Z1241,Z2259,Z3618,Z1241⟩⟩,⟨⟨(R Z165 u2 2),Z1500,(R Z2697 u114 114),Z3895⟩,⟨(R (R Z694 u13 13) u46 46),(R u98 Z1837 98),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z1058,Z2102,Z3337,Z4119⟩,⟨Z1285,(R u112 (R u110 Z2356 110) 112),Z3688,Z1285⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R Z1552 u96 96),Z2761,Z3917⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z2998,Z4028⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3493,Z4149⟩,⟨(R u82 Z1329 82),(R u63 Z2399 63),Z3784,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1735 98),(R u127 (R u119 Z2840 119) 127),Z3938⟩,⟨Z937,(R (R Z1984 u7 7) u55 55),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨Z1189,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3566,Z4167⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2594,Z3823,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R Z1441 u96 96),Z2664,Z3873⟩,⟨(R (R Z613 u75 75) u80 80),(R Z1798 u97 97),Z2932,Z3983⟩,⟨(R u82 Z1012 82),(R u112 Z2057 112),(R u63 (R u32 Z3271 32) 63),Z4103⟩,⟨Z1251,(R u112 Z2266 112),Z3633,Z1251⟩⟩,⟨⟨Z187,(R u32 Z1504 32),Z2719,Z3900⟩,⟨Z788,(R u98 Z1841 98),Z2969,Z4011⟩,⟨(R u18 Z1081 18),(R Z2111 u97 97),Z3352,Z4123⟩,⟨(R u18 Z1296 18),(R u110 Z2363 110),Z3722,(R u18 Z1296 18)⟩⟩,⟨⟨Z372,(R u32 Z1623 32),Z2778,Z3922⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R Z3016 u114 114),Z4032⟩,⟨Z1129,Z2174,Z3500,Z4155⟩,⟨Z1349,Z2499,Z3791,Z1349⟩⟩,⟨⟨Z460,Z1746,(R u127 (R u119 Z2847 119) 127),Z3943⟩,⟨Z952,Z2014,(R Z3123 u128 128),Z4054⟩,⟨(R u32 Z1197 32),Z2227,Z3577,(R u32 Z1197 32)⟩,⟨Z1398,(R (R Z2616 u55 55) u59 59),Z3829,Z1398⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),(R (R Z1469 u31 31) u61 61),Z2673,Z3879⟩,⟨(R u79 (R u77 Z647 77) 79),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨Z1032,Z2067,Z3319,Z4109⟩,⟨Z1262,Z2273,Z3642,Z1262⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1515 32),(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R (R Z799 u15 15) u48 48),Z1860,Z2981,Z4016⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3397,Z4129⟩,⟨(R u18 Z1306 18),(R u112 (R u110 Z2369 110) 112),Z3737,(R u18 Z1306 18)⟩⟩,⟨⟨(R u71 Z386 71),(R u32 (R Z1630 u31 31) 32),Z2793,Z3928⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u110 (R u98 Z1948 98) 110),(R Z3092 u59 59),Z4038⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2188,Z3536,Z4159⟩,⟨(R (R Z1366 u31 31) u59 59),Z2525,Z3801,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z510 u66 66),Z1763,(R u119 Z2855 119),Z3949⟩,⟨Z966,Z2021,(R Z3199 u61 61),Z4060⟩,⟨Z1224,(R u112 Z2250 112),Z3595,Z1224⟩,⟨Z1403,Z2623,Z3835,Z1403⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1478,Z2690,Z3883⟩,⟨(R u79 (R u77 Z657 77) 79),(R u98 Z1827 98),(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨Z1043,Z2083,Z3327,Z4113⟩,⟨Z1274,(R (R (R Z2300 u13 13) u46 46) u61 61),Z3682,Z1274⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z1535,Z2753,Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2992,Z4022⟩,⟨(R u82 Z1103 82),(R u110 (R u98 Z2148 98) 110),Z3473,Z4141⟩,⟨(R u82 Z1322 82),(R u110 Z2375 110),Z3763,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),(R Z2804 u114 114),Z3934⟩,⟨Z926,(R Z1979 u55 55),Z3111,Z4044⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z2196 u59 59),Z3543,Z4163⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3809,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z528,Z1770,(R Z2880 u55 55),Z3955⟩,⟨(R u18 Z983 18),(R u112 Z2045 112),(R u110 Z3222 110),Z4064⟩,⟨(R Z1233 u96 96),(R u112 Z2255 112),Z3614,(R Z1233 u96 96)⟩,⟨(R u32 Z1412 32),(R u119 Z2639 119),Z3849,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1429,Z2654,Z3861⟩,⟨Z607,Z1789,(R Z2911 u128 128),Z3960⟩,⟨(R u82 Z1007 82),(R u112 Z2054 112),(R u63 Z3266 63),Z4095⟩,⟨Z1242,(R u112 Z2261 112),Z3619,Z1242⟩⟩,⟨⟨Z172,(R u32 Z1501 32),(R Z2699 u114 114),Z3896⟩,⟨(R (R Z695 u13 13) u46 46),(R u98 Z1838 98),Z2965,Z4008⟩,⟨(R Z1072 u69 69),Z2103,Z3339,Z4120⟩,⟨Z1286,(R u112 (R u110 Z2357 110) 112),Z3718,Z1286⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u32 Z1617 32),Z2762,Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3003,Z4029⟩,⟨(R u82 Z1120 82),(R u110 (R u98 Z2160 98) 110),Z3495,Z4151⟩,⟨(R u82 Z1332 82),(R u112 (R u110 Z2472 110) 112),Z3786,(R u82 Z1332 82)⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),(R u98 Z1736 98),(R u127 (R u119 Z2841 119) 127),Z3939⟩,⟨Z938,(R u119 Z1990 119),(R (R Z3119 u123 123) u128 128),Z4049⟩,⟨(R u32 Z1190 32),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3572,(R u32 Z1190 32)⟩,⟨Z1394,Z2604,Z3826,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1446 u96 96),Z2665,Z3874⟩,⟨(R (R Z614 u75 75) u80 80),Z1799,(R (R Z2933 u59 59) u61 61),Z3984⟩,⟨Z1023,Z2060,(R u63 (R u32 Z3273 32) 63),Z4104⟩,⟨Z1254,(R u112 Z2267 112),Z3635,Z1254⟩⟩,⟨⟨(R Z188 u66 66),Z1510,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R u32 Z789 32),Z1850,Z2971,Z4012⟩,⟨(R u18 Z1082 18),(R Z2112 u97 97),Z3353,Z4125⟩,⟨(R u18 Z1297 18),(R u110 Z2365 110),Z3724,(R u18 Z1297 18)⟩⟩,⟨⟨Z373,(R u32 (R Z1627 u31 31) 32),Z2779,Z3923⟩,⟨(R u82 Z906 82),(R u110 (R u98 Z1936 98) 110),(R Z3017 u114 114),Z4033⟩,⟨Z1130,Z2175,Z3506,Z4156⟩,⟨Z1355,Z2511,Z3792,Z1355⟩⟩,⟨⟨Z469,Z1751,(R u127 (R u119 Z2849 119) 127),Z3944⟩,⟨Z960,Z2015,Z3177,Z4055⟩,⟨(R u32 Z1199 32),Z2231,Z3579,(R u32 Z1199 32)⟩,⟨(R u32 Z1399 32),(R (R Z2619 u55 55) u59 59),Z3830,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1470 u13 13) u31 31) u61 61),Z2678,Z3880⟩,⟨(R u79 (R u77 Z648 77) 79),(R u34 Z1810 34),Z2948,Z3994⟩,⟨Z1037,Z2070,Z3321,Z4110⟩,⟨Z1265,Z2276,Z3644,Z1265⟩⟩,⟨⟨(R Z272 u2 2),(R u32 Z1516 32),(R u119 Z2727 119),Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2984,Z4017⟩,⟨(R u18 Z1093 18),(R u34 Z2125 34),Z3399,Z4130⟩,⟨Z1311,(R u112 (R u110 Z2370 110) 112),Z3738,Z1311⟩⟩,⟨⟨(R Z405 u80 80),(R u32 (R Z1631 u31 31) 32),Z2794,Z3929⟩,⟨Z917,(R u110 (R u98 Z1949 98) 110),(R Z3093 u59 59),Z4039⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2191 u59 59),Z3538,Z4160⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3803,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z516,Z1764,Z2859,Z3950⟩,⟨(R u18 Z971 18),Z2030,(R (R Z3200 u46 46) u61 61),Z4061⟩,⟨Z1227,Z2252,Z3596,Z1227⟩,⟨Z1404,(R u119 Z2626 119),Z3837,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u77 Z1479 77),Z2691,Z3884⟩,⟨(R u79 (R u77 Z660 77) 79),(R u98 Z1828 98),(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨Z1044,Z2091,Z3328,Z4114⟩,⟨Z1277,(R (R Z2302 u13 13) u61 61),Z3683,Z1277⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z1546,Z2755,Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2994,Z4023⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3488,Z4143⟩,⟨(R u82 Z1323 82),(R u110 Z2380 110),Z3765,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),(R Z2805 u114 114),Z3935⟩,⟨Z934,(R (R Z1981 u7 7) u55 55),Z3112,Z4045⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3553,Z4164⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3811,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z532,Z1777,(R Z2881 u55 55),Z3956⟩,⟨(R u18 Z984 18),(R u112 Z2046 112),(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨Z1235,(R u112 Z2256 112),Z3615,Z1235⟩,⟨(R u32 Z1413 32),(R Z2644 u123 123),Z3854,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1430,Z2655,Z3866⟩,⟨Z611,Z1792,Z2912,Z3981⟩,⟨(R u82 Z1010 82),(R u112 Z2055 112),(R u63 (R u32 Z3268 32) 63),Z4097⟩,⟨Z1247,(R u112 Z2262 112),Z3620,Z1247⟩⟩,⟨⟨Z176,(R u32 Z1502 32),Z2700,Z3898⟩,⟨(R u110 (R u77 Z704 77) 110),(R u98 Z1839 98),Z2966,Z4009⟩,⟨Z1076,Z2106,Z3341,Z4121⟩,⟨(R u18 Z1290 18),(R u112 (R u110 Z2358 110) 112),Z3719,(R u18 Z1290 18)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R u32 Z1618 32),Z2767,Z3920⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z3004,Z4030⟩,⟨(R u82 Z1121 82),(R u110 (R u98 Z2161 98) 110),Z3496,Z4153⟩,⟨Z1341,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3787,Z1341⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),(R u98 Z1739 98),(R u127 (R u119 Z2843 119) 127),Z3941⟩,⟨Z940,(R u119 (R u71 Z2003 71) 119),(R (R Z3120 u123 123) u128 128),Z4051⟩,⟨(R u32 Z1191 32),Z2223,Z3574,(R u32 Z1191 32)⟩,⟨(R u32 Z1395 32),Z2610,Z3827,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1447,Z2670,Z3875⟩,⟨(R (R Z616 u75 75) u80 80),(R u34 Z1800 34),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨Z1025,Z2064,Z3317,Z4106⟩,⟨Z1259,(R u112 Z2268 112),Z3639,Z1259⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1512 32),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R u32 Z791 32),Z1852,Z2977,Z4014⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3378,Z4127⟩,⟨(R u18 Z1299 18),(R u112 (R u110 Z2367 110) 112),Z3733,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z377 u7 7),(R u32 (R Z1628 u31 31) 32),Z2787,Z3924⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z1942 98) 110),Z3071,Z4034⟩,⟨(R (R Z1151 u31 31) u55 55),Z2179,Z3517,Z4157⟩,⟨(R (R Z1363 u31 31) u59 59),Z2512,Z3794,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z472,Z1752,(R u127 (R u119 Z2850 119) 127),Z3945⟩,⟨Z961,Z2017,Z3195,Z4057⟩,⟨(R u32 Z1200 32),Z2233,Z3589,(R u32 Z1200 32)⟩,⟨(R u32 Z1400 32),(R (R Z2620 u55 55) u59 59),Z3832,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1471 u13 13) u31 31) u61 61),Z2681,Z3881⟩,⟨(R u77 Z650 77),(R u34 Z1811 34),Z2958,Z3995⟩,⟨Z1038,Z2076,Z3324,Z4111⟩,⟨Z1268,(R (R Z2297 u46 46) u61 61),Z3665,Z1268⟩⟩,⟨⟨Z287,Z1525,(R u119 Z2739 119),Z3910⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2990,Z4018⟩,⟨(R u18 Z1094 18),(R u34 Z2131 34),Z3437,Z4131⟩,⟨(R u82 Z1316 82),(R u112 (R u110 Z2371 110) 112),Z3739,(R u82 Z1316 82)⟩⟩,⟨⟨Z406,(R u32 Z1632 32),Z2795,Z3930⟩,⟨Z922,Z1958,(R Z3094 u59 59),Z4040⟩,⟨(R u119 Z1162 119),(R Z2193 u59 59),Z3540,Z4161⟩,⟨Z1369,(R (R Z2538 u97 97) u114 114),Z3806,Z1369⟩⟩,⟨⟨Z521,Z1766,Z2872,Z3951⟩,⟨(R u18 Z972 18),(R u112 Z2039 112),(R (R Z3201 u46 46) u61 61),Z4062⟩,⟨(R Z1229 u96 96),Z2253,Z3602,(R Z1229 u96 96)⟩,⟨(R u32 Z1406 32),(R u119 Z2633 119),Z3840,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨Z146,(R u77 Z1490 77),Z2693,Z3885⟩,⟨(R u77 (R Z669 u69 69) 77),(R u98 Z1829 98),(R Z2962 u123 123),Z4005⟩,⟨Z1048,Z2093,Z3333,Z4116⟩,⟨Z1280,(R u110 (R u77 Z2309 77) 110),Z3684,Z1280⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R Z1549 u96 96),Z2756,Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1900 u69 69) u97 97),Z2995,Z4024⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3489,Z4145⟩,⟨(R u82 Z1325 82),(R u63 Z2394 63),Z3773,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2834 119) 127),Z3936⟩,⟨Z935,(R (R Z1982 u7 7) u55 55),Z3113,Z4046⟩,⟨(R u32 Z1184 32),(R (R Z2218 u75 75) u111 111),Z3559,Z4165⟩,⟨(R (R Z1391 u75 75) u123 123),(R u34 (R u18 Z2560 18) 34),Z3813,(R (R Z1391 u75 75) u123 123)⟩⟩,⟨⟨Z565,Z1780,(R Z2883 u55 55),Z3957⟩,⟨(R u18 Z985 18),(R u112 Z2051 112),(R u63 Z3235 63),Z4081⟩,⟨Z1236,Z2257,Z3616,Z1236⟩,⟨Z1414,Z2647,Z3858,Z1414⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
