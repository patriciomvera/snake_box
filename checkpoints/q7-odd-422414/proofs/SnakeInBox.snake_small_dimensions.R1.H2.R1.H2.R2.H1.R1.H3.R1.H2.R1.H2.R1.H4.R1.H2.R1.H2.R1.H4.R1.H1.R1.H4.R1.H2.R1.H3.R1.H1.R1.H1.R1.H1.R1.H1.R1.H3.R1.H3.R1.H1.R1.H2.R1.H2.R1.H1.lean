import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (lf 90119) (lf 1414164371881812018) (lf 893029) (lf 3457393)) (node (lf 117110136348821) (lf 47834057990151) (lf 132507057856721) (lf 10469531676)) (node (lf 1581209) (lf 114363102478534) (lf 16980484317) (lf 14630469699)) (node (lf 100617462112403) (lf 119311441748119) (lf 3350935) (lf 100617462112403))) (node (node (lf 13745036271623) (lf 68723839311917) (lf 62129454243913) (lf 3187075)) (node (lf 14429642899) (lf 7047028807) (lf 2007157) (lf 14630469667)) (node (lf 125356406571176) (lf 114912858284177) (lf 1056833) (lf 136353267253326)) (node (lf 12416622741) (lf 1794139) (lf 3424585) (lf 12416622741))) (node (node (lf 112711552868493) (lf 9298010295745849426076) (lf 9150634525732254580904) (lf 100065222246416)) (node (lf 32437539397651) (lf 58829979623499) (lf 9298276040563618513108) (lf 126456051843126)) (node (lf 15637881001) (lf 63227757748243) (lf 3162391) (lf 133055537627226)) (node (lf 35737953558581) (lf 6241820701) (lf 3359067) (lf 35737953558581))) (node (node (lf 10134659219) (lf 811075) (lf 110016824868412175078228012) (lf 105563317338136)) (node (lf 14698373275) (lf 100344827939109294114947084) (lf 136904768684216) (lf 133053390143546)) (node (lf 62126769446957) (lf 7852433429) (lf 3359031) (lf 131956831289446)) (node (lf 136901614297269) (lf 1585337443887579216) (lf 3359079) (lf 136901614297269)))) (node (node (node (lf 1138823) (lf 1548475) (lf 1941733) (lf 3391859)) (node (lf 47830433718291) (lf 98531217821732469624815622) (lf 16175136976) (lf 15369207836)) (node (lf 12953297041) (lf 1712209) (lf 1056863) (lf 16107044931)) (node (lf 133602945163411) (lf 118761685926038) (lf 3473729) (lf 133602945163411))) (node (node (lf 1138699) (lf 95509714816837451367415836) (lf 66528037642313) (lf 3416479)) (node (lf 14429905047) (lf 14027399367) (lf 68727329415253) (lf 16107044899)) (node (lf 1499271) (lf 941365585509941392) (lf 3227907) (lf 15369683030)) (node (lf 1499191) (lf 12765570287405265141786) (lf 3440975) (lf 1499191))) (node (node (lf 1215980696489771014) (lf 1432179870104240182) (lf 199018853261410) (lf 113259361976336)) (node (lf 50031738707987) (lf 99740291233316286277107722) (lf 66528306077753) (lf 136351656640566)) (node (lf 12483657866) (lf 133605361377491) (lf 3244315) (lf 15436914790)) (node (lf 66524816023607) (lf 105181121517887267174711324) (lf 3539291) (lf 66524816023607))) (node (node (lf 12013723795) (lf 11953940565911115726914) (lf 1135039063399366828) (lf 119856968712216)) (node (lf 10478020865789331144716) (lf 13758980237) (lf 1990875) (lf 113262583201856)) (node (lf 62125695639569) (lf 16443416787) (lf 3506487) (lf 16107044970)) (node (lf 101717107875993) (lf 193522637193296) (lf 3506535) (lf 101717107875993)))) (node (node (node (lf 1543626759) (lf 35738222026805) (lf 196819561537634) (lf 3309941)) (node (lf 10256632912558071889926) (lf 127008023060679) (lf 64329148424243) (lf 133051376877596)) (node (lf 335907) (lf 5436465169) (lf 8658067577) (lf 117661569302606)) (node (lf 3825639475) (lf 119311441764505) (lf 3178821) (lf 3825639475))) (node (node (lf 1155211) (lf 139101174472891) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1261038683667218452) (lf 14564335817) (lf 112434528969722038816768052) (lf 102266795671606)) (node (lf 1384489) (lf 1728595) (lf 3350935) (lf 133055269191766)) (node (lf 1396146674501828630) (lf 990912328639266970) (lf 3342675) (lf 1396146674501828630))) (node (node (lf 44533509398541) (lf 11806492703664705601592) (lf 68727060930667) (lf 9664544784)) (node (lf 10537361547) (lf 120410416439435) (lf 1693423836756508728) (lf 113262180548666)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3195173) (lf 16108003440)) (node (lf 66524816023605) (lf 139103053652125) (lf 3408225) (lf 66524816023605))) (node (node (lf 14161436819) (lf 1745101) (lf 62129722695761) (lf 131951596797976)) (node (lf 10478164998020038557708) (lf 15906480269) (lf 2072701) (lf 15369502784)) (node (lf 32439284441139) (lf 14564368533) (lf 3359035) (lf 133057014022256)) (node (lf 136902151184565) (lf 106993846205060452603936802) (lf 3391851) (lf 136902151184565)))) (node (node (node (lf 13355786375) (lf 33539064504349) (lf 15638257863) (lf 3408249)) (node (lf 12282175639) (lf 1035941177416278150) (lf 1666395090623021106) (lf 12482723875)) (node (lf 1876137) (lf 7583965201) (lf 8658034801) (lf 126457662455886)) (node (lf 12416622771) (lf 136903762026649) (lf 3342661) (lf 12416622771))) (node (node (lf 15944059559947) (lf 139101174472877) (lf 136904835915945) (lf 3506559)) (node (lf 12416393367) (lf 1663051) (lf 136905641320629) (lf 117659958689846)) (node (lf 1515689) (lf 50033483997203) (lf 3547567) (lf 15369715802)) (node (lf 12416639127) (lf 8389369947) (lf 3424599) (lf 12416639127))) (node (node (lf 1812127763) (lf 12953551032) (lf 59930564993069) (lf 138548129792016)) (node (lf 12550627475) (lf 6241755211) (lf 136905574121688) (lf 15369453626)) (node (lf 1941677) (lf 6241820755) (lf 3211569) (lf 16644874360)) (node (lf 66524279021593) (lf 778319) (lf 3514795) (lf 66524279021593))) (node (node (lf 46731190542357) (lf 47834058006599) (lf 13577380161132188991568) (lf 10469269532)) (node (lf 1286297) (lf 12322848423588720623630) (lf 14020102025498824769596) (lf 133053792796736)) (node (lf 92484965266054652776169490) (lf 1540282755446358086) (lf 3522875) (lf 138554706460786)) (node (lf 9150418326558640242840) (lf 16242213091) (lf 3342701) (lf 9150418326558640242840))))) (node (node (node (node (lf 286727) (lf 11584834534455804051482) (lf 958565) (lf 3482023)) (node (lf 954848893111279762) (lf 56630151012359) (lf 132506990739664) (lf 113260167282716)) (node (lf 1581201) (lf 13960339658) (lf 16980484285) (lf 1876035)) (node (lf 133602945179827) (lf 119311441649815) (lf 3375425) (lf 133602945179827))) (node (node (lf 22541666230281) (lf 68723839311901) (lf 62129454243881) (lf 3219847)) (node (lf 118209782145171) (lf 7047094345) (lf 68727597867123) (lf 1876003)) (node (lf 1499305) (lf 132505178595473) (lf 3162371) (lf 138552290541646)) (node (lf 16443187381) (lf 12765570287955625001034) (lf 3342667) (lf 16443187381))) (node (node (lf 112711552966797) (lf 4362592315) (lf 9150666052578913616040) (lf 102264245534736)) (node (lf 50029725442067) (lf 58829979639883) (lf 9298262528114529304756) (lf 12214681654)) (node (lf 1532077) (lf 63228026183699) (lf 3375385) (lf 136354072559706)) (node (lf 31339772813337) (lf 8389369933) (lf 3391835) (lf 31339772813337))) (node (node (lf 10403094675) (lf 630857) (lf 139104396091597) (lf 10201096216)) (node (lf 8043618171440365453450) (lf 14027432139) (lf 2072819) (lf 136351925076026)) (node (lf 62125695672337) (lf 12544308438262509879316) (lf 3408183) (lf 133056342933606)) (node (lf 106115288719529) (lf 193520355475536) (lf 3408231) (lf 106115288719529)))) (node (node (node (lf 1204359) (lf 1532083) (lf 2007269) (lf 3424627)) (node (lf 30238247673863) (lf 118211393167559) (lf 1990771) (lf 126454307012636)) (node (lf 105563586494608) (lf 5436465229) (lf 1056831) (lf 16241279043)) (node (lf 1089973376486105234) (lf 118761685827734) (lf 3506497) (lf 1089973376486105234))) (node (node (lf 1812062219) (lf 106115557187765) (lf 66528037642281) (lf 3441021)) (node (lf 7896026202252887867526) (lf 14564270279) (lf 68727597867093) (lf 16241279011)) (node (lf 1892535) (lf 1080978823360118928) (lf 3260675) (lf 126458199326806)) (node (lf 34638441930803) (lf 120410684874907) (lf 3457359) (lf 34638441930803))) (node (node (lf 9346855575561) (lf 1581121) (lf 199018853261386) (lf 117657408552976)) (node (lf 50031738707979) (lf 120410416455883) (lf 1693423836756607080) (lf 138550679928886)) (node (lf 1417261) (lf 133605092909203) (lf 3375389) (lf 868453)) (node (lf 31339772715033) (lf 121510733455517) (lf 3244381) (lf 31339772715033))) (node (node (lf 14161207443) (lf 1679561) (lf 1080994217999302828) (lf 15369175064)) (node (lf 10478164980977407000588) (lf 14832771277) (lf 1990843) (lf 117660629778496)) (node (lf 62126769446929) (lf 14295916693) (lf 3522871) (lf 16241279082)) (node (lf 136901614297257) (lf 193522637176912) (lf 3211625) (lf 136901614297257)))) (node (node (node (lf 4764852231) (lf 35738222026797) (lf 196819561537606) (lf 3342709)) (node (lf 10268893331) (lf 127008023109831) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 8658067569) (lf 119860592590926)) (node (lf 7852171315) (lf 136903762043081) (lf 3227973) (lf 7852171315))) (node (node (lf 1269899) (lf 106115557138589) (lf 136905372803303) (lf 3408255)) (node (lf 1261038683667218440) (lf 15638077641) (lf 112434676543674628493180980) (lf 105565330604086)) (node (lf 3825606697) (lf 50033618231379) (lf 3449251) (lf 136353804124246)) (node (lf 1396149973103861782) (lf 1810525) (lf 3391829) (lf 1396149973103861782))) (node (node (lf 10035389090457605750792) (lf 11806492703664705601584) (lf 62129722712109) (lf 131951059927056)) (node (lf 12550643867) (lf 113263389532298) (lf 136905641238713) (lf 117660227125306)) (node (lf 7315234829) (lf 1089990970819895442) (lf 3260709) (lf 16241279077)) (node (lf 66524279119897) (lf 995415378645057692) (lf 3440993) (lf 66524279119897))) (node (node (lf 1220629) (lf 1876181) (lf 62129722695729) (lf 133051108442136)) (node (lf 8117414155484147122316) (lf 1695823) (lf 68727329366109) (lf 126456722931776)) (node (lf 63225878454323) (lf 16443482325) (lf 3391803) (lf 136355548954736)) (node (lf 136901614280857) (lf 106994141352965631956762658) (lf 3441003) (lf 136901614280857)))) (node (node (node (lf 1237127) (lf 68723570860085) (lf 127558852821190) (lf 3424633)) (node (lf 14429659287) (lf 1035945575462789254) (lf 16443662563) (lf 12885426211)) (node (lf 1482925) (lf 132505178595533) (lf 1056889) (lf 13825294414)) (node (lf 12685058227) (lf 136903761928345) (lf 3162439) (lf 12685058227))) (node (node (lf 24740957921293) (lf 139101174472861) (lf 136905372803273) (lf 3539327)) (node (lf 14563877015) (lf 50033081294923) (lf 134706483601589) (lf 119858981978166)) (node (lf 1384585) (lf 63227623530515) (lf 3383707) (lf 126458467762266)) (node (lf 12282388631) (lf 6241869853) (lf 3473751) (lf 12282388631))) (node (node (lf 5570224147) (lf 581699) (lf 68727060930637) (lf 85772107743256)) (node (lf 14698111123) (lf 7315497035) (lf 136905574121656) (lf 126456320278586)) (node (lf 15906349229) (lf 7852433491) (lf 3162419) (lf 16912449637)) (node (lf 94298575369917379513745432) (lf 6376087639) (lf 3539297) (lf 94298575369917379513745432))) (node (node (lf 99516339626131) (lf 56630151028807) (lf 13577380161132188991536) (lf 100066027552796)) (node (lf 1286289) (lf 12322848423588720590862) (lf 14020102025498287898684) (lf 136352327729216)) (node (lf 92487031301390908245950482) (lf 1540282755446358038) (lf 3277117) (lf 138555109113976)) (node (lf 9150449853405433495704) (lf 1876069) (lf 3285391) (lf 9150449853405433495704))))) (node (node (node (node (lf 548871) (lf 1414164371881811994) (lf 1876195) (lf 3506545)) (node (lf 1237015) (lf 56630687883271) (lf 16175169768) (lf 117658213859356)) (node (lf 10537345169) (lf 13960339654) (lf 139104664527037) (lf 15435874371)) (node (lf 102816485367955) (lf 118211661586583) (lf 3408193) (lf 102816485367955))) (node (node (lf 40133852274697) (lf 68723570810909) (lf 66527500755017) (lf 3375485)) (node (lf 12282159239) (lf 7047028745) (lf 66528306159701) (lf 15435874339)) (node (lf 1892521) (lf 132505178579089) (lf 3187075) (lf 119861129461846)) (node (lf 16443220149) (lf 12765570287955625000986) (lf 3457357) (lf 16443220149))) (node (node (lf 43431850270731) (lf 4362592311) (lf 59930565173323) (lf 105562780467216)) (node (lf 50029725442059) (lf 50033081278475) (lf 9298276040562678857908) (lf 131953610063926)) (node (lf 1417355) (lf 102158438020455122562727954) (lf 3490073) (lf 138553095848026)) (node (lf 35737953558569) (lf 6241755165) (lf 3473755) (lf 35737953558569))) (node (node (lf 12013707411) (lf 696393) (lf 139104396091565) (lf 113259898847256)) (node (lf 1286173) (lf 14832738507) (lf 2072795) (lf 138550948364346)) (node (lf 35737416572945) (lf 14564368595) (lf 3424567) (lf 136354877866086)) (node (lf 106115288719513) (lf 193522637193308) (lf 3424615) (lf 106115288719513)))) (node (node (node (lf 1204363) (lf 1532059) (lf 1892455) (lf 3539315)) (node (lf 47830433718279) (lf 127007486189767) (lf 64329148555347) (lf 10469851164)) (node (lf 417827) (lf 5436465225) (lf 778303) (lf 16643981379)) (node (lf 1089973376620322962) (lf 118211594469526) (lf 3522881) (lf 1089973376620322962))) (node (node (lf 5033287691) (lf 106115557187757) (lf 62129453998121) (lf 3506557)) (node (lf 1253401) (lf 15638012103) (lf 68727597867061) (lf 16643981347)) (node (lf 1892487) (lf 1080978823360086160) (lf 3293443) (lf 14362165334)) (node (lf 1396149973103861810) (lf 14698569883) (lf 3490127) (lf 1396149973103861810))) (node (node (lf 26939175854093) (lf 35738356260921) (lf 199018786078794) (lf 119856431841296)) (node (lf 10404224881745549475850) (lf 113813212455051) (lf 13872528070710125199416) (lf 105565599039546)) (node (lf 4094042157) (lf 1089990970954121427) (lf 3522845) (lf 1876074)) (node (lf 66524279136281) (lf 121510733389981) (lf 3318163) (lf 66524279136281))) (node (node (lf 12013756563) (lf 1745097) (lf 1135037413527748780) (lf 126454038577176)) (node (lf 10478164998020038606868) (lf 15906513101) (lf 1794235) (lf 119859653066816)) (node (lf 11215908654132547092496) (lf 14832836821) (lf 3211577) (lf 16643981418)) (node (lf 136901614297241) (lf 1859683) (lf 3309929) (lf 136901614297241)))) (node (node (node (lf 4764917767) (lf 35738222026781) (lf 196819494387782) (lf 3252619)) (node (lf 100615582834835) (lf 118211393151111) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 1417385) (lf 7583965257) (lf 1056893) (lf 13825253454)) (node (lf 7852204085) (lf 119311441666201) (lf 3260741) (lf 7852204085))) (node (node (lf 13624369291) (lf 139101174472885) (lf 132506789404841) (lf 3441023)) (node (lf 1261038683667202056) (lf 15638143177) (lf 112434676557187076642734132) (lf 12214362166)) (node (lf 7046832169) (lf 63227757764691) (lf 3482023) (lf 138552827412566)) (node (lf 1396149973036711958) (lf 6241869909) (lf 3359063) (lf 1396149973036711958))) (node (node (lf 114358941221000) (lf 11806492703664705568816) (lf 68726792478797) (lf 133050571571216)) (node (lf 14698127515) (lf 119860459298954) (lf 136905641107641) (lf 119859250413626)) (node (lf 1548461) (lf 1089990970954113170) (lf 3309861) (lf 16242221170)) (node (lf 66524816023593) (lf 778331) (lf 3473761) (lf 66524816023593))) (node (node (lf 15944596496403) (lf 125358554317000) (lf 62129722499121) (lf 136349643374616)) (node (lf 1269911) (lf 44535523139655) (lf 14020102025498824900700) (lf 12885770304)) (node (lf 63225878470707) (lf 9003002018649834406036) (lf 3440955) (lf 138554572243056)) (node (lf 136902151184553) (lf 106994141370980030466244642) (lf 3457387) (lf 136902151184553)))) (node (node (node (lf 13355901063) (lf 68723570860061) (lf 1908841) (lf 3449251)) (node (lf 118209782161559) (lf 1646665) (lf 134706483585203) (lf 13825064995)) (node (lf 1876141) (lf 114912858316945) (lf 8658034753) (lf 131955220676686)) (node (lf 16443154611) (lf 977398781112287384) (lf 3260743) (lf 16443154611))) (node (node (lf 42333143965709) (lf 139100905906333) (lf 136905372803241) (lf 85771570872336)) (node (lf 14564139161) (lf 58829174317131) (lf 139104933028053) (lf 12214640694)) (node (lf 1908905) (lf 63228026216531) (lf 3211535) (lf 14630600794)) (node (lf 101167352135830) (lf 68725718605853) (lf 3490135) (lf 101167352135830))) (node (node (lf 3422773267) (lf 614467) (lf 68727060930605) (lf 100065759117336)) (node (lf 12550627467) (lf 6241787981) (lf 136905573990584) (lf 12483117114)) (node (lf 15906218125) (lf 5704933397) (lf 3277107) (lf 16913309820)) (node (lf 106115288719541) (lf 6376087631) (lf 3162467) (lf 106115288719541))) (node (node (lf 117108525703317) (lf 56630687899719) (lf 13577380161132188794928) (lf 102265050841116)) (node (lf 1581213) (lf 12322848423038629232654) (lf 16980549869) (lf 138551351017536)) (node (lf 92487031319405306755432466) (lf 1540282755446259734) (lf 3162431) (lf 92487031319405306755432466)) (node (lf 9150449853405299277976) (lf 827491) (lf 3375473) (lf 9150449853405299277976))))) (node (node (node (node (lf 9518817198302440800262) (lf 1414164371814629402) (lf 1908965) (lf 3359091)) (node (lf 30238247673875) (lf 98531217785703672605851654) (lf 16175169744) (lf 119857237147676)) (node (lf 12953297049) (lf 13893189830) (lf 1139544861982818492) (lf 868419)) (node (lf 102816619585683) (lf 118761685926086) (lf 3440961) (lf 102816619585683))) (node (node (lf 900812294652502150) (lf 68723570745373) (lf 66527500754985) (lf 3391869)) (node (lf 14429642887) (lf 12101532530700077023240) (lf 66528306159669) (lf 868387)) (node (lf 12282306695) (lf 132505178546321) (lf 3195139) (lf 14362124374)) (node (lf 9002857885867424759956) (lf 12765570287955624935450) (lf 3359055) (lf 9002857885867424759956))) (node (node (lf 43431850270727) (lf 4228341815) (lf 1630362445917470794) (lf 9664225296)) (node (lf 50031738724379) (lf 58829174300683) (lf 2039929) (lf 133053121708086)) (node (lf 1532043) (lf 120410953392339) (lf 3522841) (lf 15435874405)) (node (lf 35737953558553) (lf 8389369885) (lf 3490139) (lf 35737953558553))) (node (node (lf 10403111059) (lf 827469) (lf 132507057627309) (lf 117657945423896)) (node (lf 33537051025429) (lf 15906480331) (lf 2072763) (lf 12885450816)) (node (lf 62126769446953) (lf 14832804051) (lf 3473719) (lf 138553901154406)) (node (lf 136902151184567) (lf 1585337443887579216) (lf 3457383) (lf 136902151184567)))) (node (node (node (lf 9799024774) (lf 1548349) (lf 1612345848116297798) (lf 3277173)) (node (lf 47832447000599) (lf 113812943986823) (lf 64329148555315) (lf 131951865233436)) (node (lf 811043) (lf 7583965263) (lf 210015311609918) (lf 16912449603)) (node (lf 1482805) (lf 136903762043093) (lf 3547567) (lf 1482805))) (node (node (lf 5033385995) (lf 106115557187741) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1261021641035644936) (lf 13490512009) (lf 68727329169461) (lf 16912449571)) (node (lf 126456052383878) (lf 1080978823225868432) (lf 3326211) (lf 131955757547606)) (node (lf 11437260579666835947542) (lf 14698504347) (lf 3162451) (lf 11437260579666835947542))) (node (node (lf 26939175837705) (lf 35738222010417) (lf 1941613) (lf 126453501706256)) (node (lf 10537361555) (lf 120410282221707) (lf 1693423836756607032) (lf 12482797626)) (node (lf 7315267629) (lf 981902380739747986) (lf 3178789) (lf 16107044965)) (node (lf 35737953542169) (lf 139103053717661) (lf 3375457) (lf 35737953542169))) (node (node (lf 14161240211) (lf 1876169) (lf 1974385) (lf 10201415704)) (node (lf 10478164998020038606860) (lf 15906611405) (lf 138554707230906) (lf 12885729344)) (node (lf 1466419) (lf 16443449557) (lf 3277113) (lf 16912449642)) (node (lf 106115288703129) (lf 63229100089443) (lf 3359083) (lf 106115288703129)))) (node (node (node (lf 1122439) (lf 68723839311931) (lf 15638257891) (lf 3375481)) (node (lf 10268893319) (lf 963883583378350214) (lf 1666395641519685682) (lf 12214255651)) (node (lf 1482921) (lf 5436416017) (lf 8658067521) (lf 15369617486)) (node (lf 7852171285) (lf 136903762043033) (lf 3293509) (lf 7852171285))) (node (node (lf 1663115) (lf 106115557073053) (lf 136904835915977) (lf 3473791)) (node (lf 10268893333) (lf 15638012041) (lf 139104933028083) (lf 113261912113206)) (node (lf 7046897705) (lf 63228026200147) (lf 3514795) (lf 14630559834)) (node (lf 12416639155) (lf 6241869901) (lf 3408215) (lf 12416639155))) (node (node (lf 1204243) (lf 12953559225) (lf 68726792478765) (lf 136349106503696)) (node (lf 120407060603027) (lf 1679437) (lf 136904835801273) (lf 12483076154)) (node (lf 1417357) (lf 1744981) (lf 3326245) (lf 16643981413)) (node (lf 66524816023577) (lf 778327) (lf 3490145) (lf 66524816023577))) (node (node (lf 29139004497941) (lf 1630279) (lf 62129454063665) (lf 138548666662936)) (node (lf 1261718) (lf 12322848423588720623686) (lf 14020102025498824900668) (lf 131954281152576)) (node (lf 63225878437907) (lf 1761367) (lf 3506491) (lf 136355683172466)) (node (lf 9150449853405433594008) (lf 15436906723) (lf 3506539) (lf 9150449853405433594008)))) (node (node (node (lf 1630343) (lf 68723839311925) (lf 66528037642343) (lf 3506553)) (node (lf 12282159251) (lf 5436416071) (lf 1099011914909499570) (lf 14362001443)) (node (lf 1876149) (lf 132505178595529) (lf 1056881) (lf 133054732320846)) (node (lf 12685090997) (lf 1117012018828214424) (lf 3342663) (lf 12685090997))) (node (node (lf 95118293082253) (lf 9298023808194401697964) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 1269787) (lf 43435877294091) (lf 139104933028021) (lf 15369420854)) (node (lf 12416524425) (lf 50033618214931) (lf 3522833) (lf 131956025983066)) (node (lf 1515577) (lf 8389369941) (lf 3539287) (lf 1515577))) (node (node (lf 5570256915) (lf 680003) (lf 68726792233005) (lf 102264782405656)) (node (lf 14698111115) (lf 7315496973) (lf 1121530463204868280) (lf 131953878499386)) (node (lf 35737416605713) (lf 7852499029) (lf 3309875) (lf 15435907174)) (node (lf 101717107974297) (lf 6376054863) (lf 3342691) (lf 101717107974297))) (node (node (lf 117110136316053) (lf 56630687948871) (lf 13577380161131920359472) (lf 105563585773596)) (node (lf 1253521) (lf 114912858300615) (lf 16980549821) (lf 14362001475)) (node (lf 102816619602099) (lf 12617996332616565440534) (lf 3277119) (lf 102816619602099)) (node (lf 1531963) (lf 860261) (lf 3441009) (lf 1531963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbda230c40108c1 0x984207477d87b2 0x43c208477f84b6 0x1e0e15882748f03) (w 0x1e1618382a90605 0x160a3c3c6310bc1 0xc7418147898c62 0x163629c858c8f17)) (q (w 0x161c3c6c61d0c35 0x186c30e85fe8b0f 0xe561ca82748bff 0x186c3c7c61d0ba5) (w 0x133c3c9c3e90f23 0x1e5e20f84ca8f2b 0x1e6629d862f0a1d 0x18ba3cdc6310c2d))) (q (q (w 0x143c2e7879d8c62 0x185a3d0c3e90f3f 0x18c42b847a38f0e 0xc6432745718b9e) (w 0x17342aa47a58ec2 0x1e9e13481130b2e 0x10543d4c5350bcd 0x1e763ce86168f57)) (q (w 0x1ebe3cb87ad8a1e 0x15823d8c6170999 0x6fc0de479b8f36 0x1ed609e84428f67) (w 0xc143dbc2e30f05 0x1eee31885fc8f73 0xc8413a47bd8c5e 0xeec3474321863a)))) (q (q (q (w 0x18e428747bf8e7e 0x1f0e10a868e8f83 0x1ac23e2c31907d1 0x1c923e3c243048a) (w 0xc1a3e4c3d507ae 0x173c1f447b98f72 0x1c94149873a8f97 0x156e310855a8f9b)) (q (w 0x5ee089817b0a9e 0x6b23e7c0a901ed 0x106422047d18392 0x68c26247d3855a) (w 0x5e00b8026898b 0x1f5615482b10715 0x104c23c87bb0bc1 0x17862888451083e))) (q (q (w 0x1eda3ddc4330909 0x4ac37947b786ca 0x18a42e847d78d66 0x90c12947d98c4e) (w 0x1f762ec85d68fb7 0x180c2d547df8b16 0x16b62ec85ac8b57 0x16122b2c5330ac9)) (q (w 0x17023f0c6270c52 0x1f962e787e38c62 0x1b322b9c6290ae5 0x148437647e78a42) (w 0x1fae14983008fd3 0x1ba231ac6350a1d 0xe441ca47ed85a2 0xe561eb86ea8723))))) (q (q (q (q (w 0x1fbe06d80df001d 0x15823f8c3d50e89 0x161c26747f38c62 0x1fd63f985828b0f) (w 0x16e229bc5370ad1 0x18c42da47f78c3a 0x16a23fcc6170b6b 0x72439945a98fee)) (q (w 0x173a3fdc6eb0d72 0x18a431347fd8b6a 0x20061cb84dc8fff 0xe9400780df0dd9) (w 0x482401c33100de 0x164413448058e52 0x20263ae8120900f 0x14c608985310aad))) (q (q (w 0x3a2abc3d70da5 0x203606e880b81b2 0xfaa407c0dd01ed 0x36c00748118fb2) (w 0x20561eb83e69027 0x173c2d3c6310b4d 0x170a40cc2fb102f 0x206e2db85c38c52)) (q (w 0x1caa40ec4b709b1 0x1bea40fc72f0866 0x1b22410c5210a36 0x1ea42dd48238a36) (w 0x209e1be8413104b 0x20a63b1833d0e75 0x20ae10b82150d29 0x143c12987890c5d)))) (q (q (q (w 0x1b6c10a868a8c5f 0x1a4410a86e08f13 0x20be20f8412905b 0x20c61e8823d01e5) (w 0x121c24282b30881 0x18e62ec86389067 0x20d628f851b0ee5 0x20de203840b09b5)) (q (w 0x25441cc1870379 0xac415a8488812b 0xac4171832e9077 0x180241ec305060e) (w 0x9c4197483f8a6a 0x128c267484184da 0x17be31885ee9087 0x17fe23c85ff09a1))) (q (q (w 0x7de0fd811703ed 0x7ee08a811b03f1 0xb52422c61d0c15 0xc14183884785c6) (w 0x181e31886069093 0x11b2318c44f0909 0x504244848505da 0x1f84128484b8232)) (q (w 0x1e441f547e189f2 0x213e08081f8909b 0x18aa428c61709a1 0x14ce30d84f90a66) (w 0x186e05380a1001d 0x17fa429c40908d9 0x17fe2848451083e 0x148a42ac58304a1)))))) (q (q (q (q (q (w 0x1c2a788578c42 0x129426748598226 0x1826314860890b7 0x217637481010cc9) (w 0x1a42fc1010ccd 0xa6a291c5250a46 0x7418245258552 0x125e251849690c3)) (q (w 0x6cc3cdc79b09a1 0x1496292830290c7 0x14ec42a4865860e 0x19d22b0c1b30ac2) (w 0x962433c1c70392 0x45408b88698482 0x21b61ec871e90d7 0x1c82437c3d90d6d))) (q (q (w 0xf64389487187b2 0xc7c13a487387aa 0x14e629c857890eb 0x133a2bcc4a309f1) (w 0x21364268877839a 0x1bb243cc08501ed 0x159a43dc6690202 0xf5c388487d8a6a)) (q (w 0x22063c884d090ff 0x162630085350b11 0x21ea300c0f90d0d 0x220e0e4887b839a) (w 0x21fa442c1750931 0x1fd40d7487f87b2 0x180c2fa47f584a2 0x21f643e85e68beb)))) (q (q (q (w 0x17c2443c1750405 0x73442f45f18c52 0x96242fc1a90ff6 0xc7c182488983c6) (w 0x182c30e85f29117 0x802305c493088e 0x113c241488d8a72 0x7341ec885c911f)) (q (w 0x16ba42ec8710392 0x128426745af8c42 0x224e25187229123 0x13ea409c8130e85) (w 0x73437d489588a2 0x226600d80f6912f 0xe341c482ab0531 0xeae1d580f69137))) (q (q (w 0x179244ec45108f9 0x1fbc07b45e58c3a 0x2a4450c129113f 0xa4c18348a3872a) (w 0x229e1ea86ec914b 0x87433f48a39146 0x6c00f838c9153 0x22b61b682749157)) (q (w 0x22be17587d50712 0x1bcc458c3ef0829 0x14d413b82930bce 0x2140da8567060e) (w 0x1bd43668175115e 0x13a41d886f909da 0xf5437688ab0fde 0x1acc1ca86f10a1a))))) (q (q (q (q (w 0x1eaa29ac3031146 0xf6437445e787de 0xc1a29ac535115f 0xf6437488b3803e) (w 0xc1c1c280f6916b 0x1bb437488b50fde 0xe5429a83d507b2 0x3dc40681488a6b)) (q (w 0x14d41ca80370c36 0xe54149812f022a 0x228e457801f1146 0x229c45ac0db01ed) (w 0x229e00783950c36 0xf541ec87ed0dd9 0xe2a3f6c535114e 0x1bc445587b78f6e))) (q (q (w 0x6c4518535072a 0xe5645183050fda 0x22ba1d5c3ab1155 0xebc16a4395872a) (w 0x1fb614a838c8a6b 0x130a451c3070dd1 0x229e26c84e10346 0x10fa457c4a109b1)) (q (w 0x22de26c84dd0282 0x13ea45cc5f50895 0x164229dc53b0c4a 0x1646134800710ae) (w 0x1e403a80250042 0x1a1242bc0b10166 0xfda45dc725018e 0xf6438d43f7880a)))) (q (q (q (w 0x145429086fc917b 0x23062ec8604917f 0x230e26c814109b9 0x133a462c1810379) (w 0x128c3cec50f0f3a 0x23263cf83e4918f 0xe8c465c5c30c65 0x14541dc88cd8a1e)) (q (w 0x76405948cf87aa 0x88c12848d18046 0x161c12848d38a2e 0xbbc23645878a3a) (w 0xe8c29d85c088db 0xbe440b83e08a77 0x111a46ac30f0b83 0xabc01348d788a2))) (q (q (w 0x122200cc13f0032 0x1ff41f4413f8866 0xccc2c842af86fa 0x10742444333867e) (w 0x236e0eb84d111b3 0x3c46ec1450241 0x9d246fc12d024a 0x20ee41d848508ce)) (q (w 0x107c3c9c79309a1 0x238e149838c91c3 0xf92472c0350605 0x23a61d288e78fca) (w 0x11e2460c8c10bad 0xbda475c421062a 0x16f2476c3e9102e 0x18dc28745378a6e))))))) (q (q (q (q (q (q (w 0x16e43c783e48c6f 0x1e3e18784788b73 0x16f2477c30d07d1 0x143a31cc50f0c72) (w 0xf1c46448f18c66 0x23d61dc88c891e7 0x143c31386290c65 0x16662cc82688c67)) (q (w 0x189c31485d107c9 0x23de24084d88c4f 0xaba47cc1cd09a1 0x17642de48fb811e) (w 0x23f629c863a8b7b 0x15aa47fc50f040e 0x741c4456b8b1e 0x23041f04901870e))) (q (q (w 0x18b427d490388f2 0xe1a2ebc5d70bb2 0x1382480c9010532 0x1f941f3490583d6) (w 0x1ef63de850e920f 0x24262e987f706f5 0x10e621c813909c1 0xa5a2c9c59304d1)) (q (w 0x106a485c41b003e 0x10cc26c47b58f6a 0x243e09e843e921b 0x1ff41f0491189c2) (w 0x165c134491386fa 0x24563c884ca8b2f 0x171a40cc81907d1 0x23f428745c78bb2)))) (q (q (q (w 0x1e7c1f348fd8406 0x143c46583a48f3f 0x5060a082589197 0xe1a48bc27f05ed) (w 0x10cc24149198526 0x24760f384dc9237 0x130200bc13b002d 0x102c261413b8816)) (q (w 0x130e20387d28983 0x11aa262c40b0989 0x101c21f446b8812 0x110e2038442887f) (w 0x1102234c40908d1 0x14643cb4441880e 0x12ce20184b28f2f 0xb22144c25b0511))) (q (q (w 0xffc21742c984ba 0x10c61ff8430885f 0x12c225ac4030969 0x4340be44b18806) (w 0x5e6086817882fb 0xa1a1a2c25f0689 0x43c1f9428784b6 0xfc608783f087e7)) (q (w 0x20c21fac10f07e9 0x146c43b40438086 0x1f1628f87c48fa7 0x1cca3e8c2450fa1) (w 0x4340bd483190be 0x217e28f88d482f7 0x21323e4c7c907d1 0xf5c157484d8a36))))) (q (q (q (q (w 0x21de1ec88ec855f 0xcca46ac3d511e9 0xf5c489433384be 0x240e28f890291db) (w 0x200a474c3d511d1 0x146c4704803872a 0x1f2e28e87ca91c3 0x1a296c52d000d)) (q (w 0x149c003452f8a5e 0x14a629480068a4f 0x44a003c52b000d 0x1544089452b8a9e) (w 0x15462a981128a9f 0x922089c5550225 0x15f412445538afe 0x9a62ca82688493))) (q (q (w 0xb82153c5a1054d 0x16cc1b142e18b4a 0x143e31d850e86c7 0xa9a1b1c62906c5) (w 0x180c17042a78c3a 0x15162ec854485c3 0x151a29fc58f0a7d 0x163c2a645478b1e)) (q (w 0x155631085dc8a9b 0x15022bec6210b35 0x188412445418c42 0x149e31185268493) (w 0x14a22a7c6230a9d 0x18542c945298c2a 0x163e2fd859c8aff 0x1542003c5fb000d)))) (q (q (q (w 0x17ec13445518bf6 0x14b62e6852c84d3 0x14ba2c9c5cd0b2d 0x9841f9452f8b02) (w 0xfc613083f087e7 0xfca1fac26107e9 0xff41f843f387fa 0xfd61fe83f487e3)) (q (w 0x130a1fcc40507f1 0xf6442f44c3827a 0x165628d87c88b03 0x200a2cbc51511a9) (w 0xb0c48b459b817e 0x45422084888b3b 0x9422d0c48710a6 0xb0c46645a5842a))) (q (q (w 0x173617784868b67 0x1e9a2ecc463090d 0x160a212c425084e 0x1ef423e45dd8f32) (w 0x157e296855e8bf7 0x180e26787f906f5 0x11e2110c2210a61 0x1ac1a746158f7a)) (q (w 0x188609a85308c3b 0x1f6a311c5dd04a9 0x2c07146298b06 0x62404f81bc8c77) (w 0x1ece0b787b28f7b 0xbea2fdc4510bf5 0x178a3e4c0470506 0x23c30145e38ffe)))))) (q (q (q (q (q (w 0x1144161853a8c07 0x2414d83048a77 0xdea3fcc30305aa 0x7343014803811e) (w 0x14ce29984ce8c07 0xde422385f50b75 0xcf4161827f07de 0x117422d87a690bf)) (q (w 0x23562288478919b 0xe22489c4331215 0x85c31749178662 0x248613b838c923f) (w 0xe1a491c41d0905 0xe22492c2770662 0xf4413a49278136 0x114427a43cf879e))) (q (q (w 0xe1c03583529253 0x24b6148892b8716 0x106a447c41d111d 0xaa4241492f8522) (w 0xacc2424931855a 0x6542594933890e 0xbda259c4cb09a2 0x14ba16cc2dd05b2)) (q (w 0xbec17b802d0022 0xdf402d83448023 0x442d8493586f2 0xde41be805b068a) (w 0xb4e17382d280b7 0xd162bf85cb0791 0xb221e4c30f0f41 0xb617d82f7005a)))) (q (q (q (w 0x13e2164c30f07d1 0x1f7c1f2457f8c4e 0x128c49445b184a2 0x1f7e48483e48b97) (w 0xde2484c923081d 0x116c23c492384fe 0x24b6136892c9253 0xf2e1e683cb04e9)) (q (w 0x9621e6c4a109b5 0x175c1f3493783ce 0x9d249cc3c7043a 0xe3c13a493b8876) (w 0x10dc20d493d8726 0x24be21b892e927f 0x250620d82ab1215 0xe661cd839904e9))) (q (q (w 0x1e0a1b9c373114d 0x229a1b6c36d05d6 0x9421cdc26d0876 0x85c3ed4783842e) (w 0x12fc0f084da8fb7 0x25161ac85989287 0x251e31a88450925 0x13724a4c41d0835)) (q (w 0xc3c1f3494b83c2 0xf943f283a6929b 0x25461848488929f 0x18e4491c33d1245) (w 0x254e18484868c73 0x240a4a5c4b91295 0x2352481c30f08a2 0x87c12848d5861e))))) (q (q (q (q (w 0x255e116825892ab 0xc124acc2930835 0x12f445b495b852a 0x2fc07b48b784da) (w 0x239e47383a292bb 0x137a4afc31907cd 0x11f226fc4a1037e 0x54143447d9182)) (q (w 0x24aa4b0c37b06f2 0xf92495c26d0516 0x9b41e947918f22 0x5840b3853087a7) (w 0x109e213841092c7 0x5ea4b2c7dd07c9 0x1844258417b8322 0xb9445641918b26))) (q (q (w 0xd2c051838885cb 0x1fac1738482915b 0x21d24b3c31b0866 0xa2c18248758636) (w 0xc14156848892d3 0x1eb4268496b863e 0x25b62c986108f5b 0x25be23c88c107d1)) (q (w 0x103a4b8c43312b1 0x25ce182827711b2 0x238a4bac36506a5 0x211a4bbc06f00ce) (w 0xad43da4847806a 0x24541f449798836 0x25ee01080ae922b 0x9d2146c28d127d)))) (q (q (q (w 0x744298493f85da 0x134423b825492fb 0x1f743c6858307d2 0x25fe3e086350f32) (w 0x11fa4c0c3090f41 0xc643e289839182 0x261e19e837a930b 0x161a4c4c33d06f1)) (q (w 0xcf430145878946 0x206c1bf46038946 0x12fc26e498b8746 0x263e43e840e931b) (w 0x229a4c8c4330835 0x7d427048a789d2 0x265610782589327 0x265e1e385d707c9))) (q (q (w 0x11f618c847d0f89 0x15fa4ccc1a509b5 0x6ac0bc457f878e 0xfc424984950676) (w 0x14c429585df0ab6 0x12ac46641ab919a 0x10a40d5433b895a 0x89c112821d0856)) (q (w 0x13d426784cb0f2e 0x142c25184f90b96 0x17443ff85cf0c0e 0x13420d5c5d30f1a) (w 0xfc6285842b03b2 0x3a215c0c70749 0x19022adc01b00d6 0x33c007499b81f6)))))))) (q (q (q (q (q (q (q (w 0x267e0eb86c8933b 0x1ee24d0c21d09f5 0x1fb414a838b06ca 0x1fb6068899c8f73) (w 0x16c22c4c5891139 0x7444aa45b183ae 0x8440e7825092ab 0x1e6410a8628839f)) (q (w 0x267635f81208c53 0x19024d1c4a30925 0xeec47449a58622 0xfb61f6841a934f) (w 0x36c4d4c09301ed 0x26b627381489357 0xfac4a9c44f12a5 0x187c3ff87dd09ea))) (q (q (w 0xd9430e43eb8c32 0x18762da88508c33 0x206e1d4881b06f1 0x174a259c96d0965) (w 0xa9e01283e9054e 0x107c26887a30825 0x4f409747a383ae 0x24263d4890892db)) (q (w 0x17cc4d7c5e50821 0xc6440888949363 0xdce1b984d89023 0x204610e83c71021) (w 0x26ce1c3855b0715 0x218e20d841d10c5 0x20ca43ec87d0829 0x28445a49b5822a)))) (q (q (q (w 0x3c05383aa936f 0x21cc43f89b7059e 0x14240e387f4859f 0x25d41c543ab8a1a) (w 0x4bc08a81488feb 0x7c1d7830690ff 0x26ee019887e9373 0xe7c4dec1e70215)) (q (w 0x26fe05e82710f16 0x12144e0c1590241 0x1ede3db83049387 0x142410a81c70ac1) (w 0xeb445549c58a1a 0xf5c38880a701ee 0x21ca4e3c3d910e6 0x16243ed49c98fde))) (q (q (w 0x2044341458982d6 0xc642c4839501fa 0x210a2c4c3d90a12 0x2046284887110ba) (w 0xbac09f896d0905 0x24f416783b105de 0x6d43f986171022 0x1434274886d02ea)) (q (w 0x2140d488730e2e 0xf5c1ec87110702 0xb3e4e389c901ee 0x12241c384191201) (w 0x21cc13a8329068e 0x229c219896c85df 0x20441cd82ef04e2 0x5d40da87f30c2e))))) (q (q (q (q (w 0x143416784e910da 0x2140d488730e2e 0x1c444e389c901ee 0x13c41ec86d107ae) (w 0xb3c2c4871c859f 0x22f41ec86d10c92 0x1ba44e28682859f 0x1c8a177c10301f6)) (q (w 0xbbc43982cf09ca 0x1c4404d86650da2 0x272407b808507ae 0x21cc27683d9138e) (w 0x21bc09489c8859f 0x21bc05480f7059e 0xf641eb8711059e 0xaa4095829a859f))) (q (q (w 0x3c16883070606 0x3dc054809f014a 0x219c2b042ef859e 0x17fa2b0c50d0a12) (w 0x197436086c503ae 0x162636586c90d86 0x1b9437185e10dbd 0x158441587890dba)) (q (w 0x90412c83950b12 0x11b41e58373090a 0x45c08c813909ca 0x4bc27683b1028a) (w 0xa4c1c2838312da 0x3dc042809b09d2 0xc0c154830904ee 0x1f821b9c2d1060e)))) (q (q (q (w 0x1ccc418882b0946 0x155c3988735078e 0x1394342839509c2 0x2e420c84ed09d2) (w 0xa6c07c81010176 0xaa41b986b90156 0x3416883070606 0x3dc1eb850d0a12)) (q (w 0x1b4a05dc2ef059e 0xf2e10b837389da 0xf2c1d5817506e5 0xdcc272873486e7) (w 0xbbc35c8085072a 0x2ec00780930cce 0xdce1eb873101ee 0x6d42b185730401))) (q (q (w 0x13b42ab8175043a 0x3f434284e50e6a 0x214286873106e6 0xf5c07b82ef0d72) (w 0x26dc00742ef89d2 0x3dc00d80bb05de 0x36c4dc800e8177 0x2ee16780bb01be)) (q (w 0x26f2177c0a70f71 0x2f400c839f00aa 0xb540de827105d2 0xba614582ff10fe) (w 0x1b4037838d0712 0xd40078977019e 0x1c9417780f7101a 0xf5405d873907ae)))))) (q (q (q (q (q (w 0xc8c39f42ff859e 0x14241ca810b0f46 0xc1c3e682770606 0xb3c07b80cf05fe) (w 0x2ec1ea866907ae 0x7744e1832e86e7 0x204c22083730206 0x48c05e89bf127a)) (q (w 0x1bc1c4828b037a 0x3c07b80cf00da 0xbfc18183070526 0x1ce41eb872505de) (w 0x26ec16783d50176 0xbfc1838293101a 0xb3c07b873905de 0xf5c1ea80bb0e4a))) (q (q (w 0x4ba145c0f70066 0xbfe09c8037114a 0x1fc21b9c0370605 0xfbc10b874109c6) (w 0x1ea42c1841504a2 0x71c0d985670fe6 0x19a4042850d0a12 0x1cf436a86bb0136)) (q (w 0xdc18387cd04ee 0x1ce4177800f028e 0xa2c05480a1059e 0xf5c1ea80bb0e4a) (w 0xf2e27188688757 0x5d41f7887d0369 0xe5407e83cb0e82 0xa4c09781170756)))) (q (q (q (w 0x1cf418382770f9a 0xbfc36a8145006e 0x1aec042850d028e 0xa2c050800f0152) (w 0x1ce41eb872505de 0x2ee16783d50176 0x1d62145c7f50719 0xbac19742cf906e)) (q (w 0xeae0ba81ac872b 0x101420389590e91 0x22943db88e28797 0xff442c45098526) (w 0x1f544b4455784c2 0x29404f800e8ac3 0x2400680aa8b13 0x17fe2c480f68bc3))) (q (q (w 0xa6a147c28f1115 0xfac26747b7863e 0x6fc0f387330946 0x1f56251853287d7) (w 0x8023f0c30911b1 0x5c612381710436 0xa6a10dc3ef0891 0x114427b47f1855a)) (q (w 0x2046155829a8feb 0xe601c803b10b1 0x2166061807501d9 0x120a42ec3ef0929) (w 0xc3c4b748698876 0x165c376486d8a3e 0xb2628f82c890df 0x11e2438c3c707c9))))) (q (q (q (q (w 0x147c3c748738a26 0x85c446850e8f1f 0xeec48383a690fb 0x482445c50d0a16) (w 0x1b64090488d8eaa 0x1b5412386ba914f 0x25a619e88e8917b 0x4824b7c147001d)) (q (w 0xbb442946f18de2 0x1bb24bbc4850912 0x36407b49bd89da 0x222a4e1c093137f) (w 0x249a4e2c2c30622 0x31c47449c7817a 0x1bb407c867f077a 0x13ac27483310d9a))) (q (q (w 0x128428581b7093e 0x272608084a30df2 0x91c4e5c4eb0d99 0x128c37c89c90d66) (w 0x1ba24e4c3f70202 0x19143768849138a 0x3fc05f80e10cfe 0x25c00480f701f2)) (q (w 0x4bc123801f0d9a 0x4e408089cd8d66 0x274606389c4939f 0xef44e9c791099d) (w 0x143428580f90cfe 0x27264e48101037e 0x37c4eac129001d 0x2644d580f713af)))) (q (q (q (w 0x4044e789c90dda 0x1bec0f689cc9393 0x272608081391392 0x1b324e6c0dd001d) (w 0x1acc0968247101a 0x2e407b49cf8256 0x4044e489cf13b3 0xc4416185c09393)) (q (w 0x19fa2e0c50d0a16 0x272437a49db81f2 0x142c4b449c98202 0x277e3d585c493bb) (w 0x249c1c5859b04ee 0x19fc1dd89dd0dd6 0x3dc07c80bd017e 0x1bcc08086f507de))) (q (q (w 0x40404c812b0252 0x138c27286f90dda 0x2f608089c90dfa 0x1acc12384e70d99) (w 0x4044e486fd017a 0x166e1dd85c0817b 0x1ac22e0c4651369 0x9144ec8243041a)) (q (w 0xc6438e49c9817a 0xeec34a49e18622 0x271436a49e38772 0x1b7436886430cfa) (w 0x2fc06e80df13cb 0x36406d89e493cf 0x27964f3800f017e 0x90c4ea80d9114d))))))) (q (q (q (q (q (q (w 0x4a44e449e78066 0x1e34448849e93d3 0x27741fb85d30dc2 0x142c1dd812b07ca) (w 0x1b8c05f81bf0a1a 0x1b44e481ed0da6 0x1b54067867d00de 0xcc4f4800f01b6)) (q (w 0x50c05e824313b2 0x7a40ef80bd13ce 0x271a05ec9d91392 0x2f4094800f00de) (w 0x2f64ec89c90066 0xe7c17488410605 0xa6409c81e71066 0x47415580a90256))) (q (q (w 0x24f20efc10b02b2 0x40c02a81fd063a 0x46c08e815703be 0x4ac14c80190272) (w 0x36c06781490556 0x1b4037838d0712 0x6605480bd001e 0x226a0abc50b134d)) (q (w 0x77e054812b0606 0x206200cc0330031 0x7a6286850b0622 0x238200cc0190f9d) (w 0x4a400c42ab8632 0x1b3412386b28033 0x91c4ce42e98f8e 0xeec33e431d914e)))) (q (q (q (w 0x3dc1d680e2873f 0xeb6007801b1156 0x142440cc9d10d6d 0x2844db812f117a) (w 0x19ec32083ad0016 0x51436180fd0206 0x7d412386bf133a 0x224600c82e903e2)) (q (w 0x4bc07b850913c9 0x22ae36c800b0142 0x22ac18e81450759 0x3f40fa81f10206) (w 0xeb6448801905d2 0x1b1c10e83c70fa9 0x142c27284e90d96 0xbfc40c47d5848e))) (q (q (w 0x22f40a486c30012 0x3f433d81fb0faa 0x1b2417481030c82 0x6412380bd075a) (w 0x240a447d5837e 0x4e4448c12f1033 0x155a455c0bd03f6 0x84226844b08b2)) (q (w 0x234405982bd00ea 0x151c2f788570162 0xc441f485db0b9e 0xbfc07b86d1010a) (w 0x1b740a480290066 0x7e40c780fd0cfa 0x142c4558139025a 0x7ec17481bf0a1a))))) (q (q (q (q (w 0x6434c86d70d9e 0x1f5432f83ad0dc6 0x22c42b42ff817a 0x14c42ef83f2875b) (w 0x22ae16182f688b3 0x190a4e3c2c305f1 0xba43ea82ff0206 0x28407b40198032)) (q (w 0x1f5605380f685ff 0xf1c18884a31099 0x1f5417f800e909b 0x83400c82ff828e) (w 0xf1c3a240198032 0x1c7a3eac9e30d0e 0x10943b348939126 0xffc25184a70d5e))) (q (q (w 0x196425186549393 0x143428589d293b3 0xa2e275828a93bb 0x180e286850b0c05) (w 0x1b022dcc5b9130d 0x142c3ef49e387de 0xaec19947df8a1a 0x91433f49e7858a)) (q (w 0x101c48549e98cf6 0x1bb2202c40504de 0x1b2a4f5c6bb048a 0x19124f6c6fd048a) (w 0x243a4f7c641048a 0x27c626d84dd056a 0x13041b7826d1221 0x9ac19644c193e2)))) (q (q (q (w 0x9c4194432b8656 0x244620f847a865b 0x16a61bc85a905ed 0xe9a4f9c43d0911) (w 0xc9c13a49f58586 0x144c2288614864f 0x9401187a68c2b 0x27de0f38956804b)) (q (w 0x27e628a851b0ef5 0x8f61e7823d0a0d 0x27ee29081c70c45 0x1eae1f787ab0c6d) (w 0x26ca4fec33d1315 0x110a4d9c009003e 0x1c40c544438566 0x12760ce849d13ff))) (q (q (w 0x10aa24dc49b07f1 0x1a4c1dd8319120e 0x1dba483c50d0a16 0x36c4eb4a018586) (w 0xe1c156890093af 0x178e2f18410855b 0x962501c1550241 0x20343e74a058472)) (q (w 0x9ac16a8784940f 0xe9c3f288149413 0xc1c18282b90612 0x10f44bb47e587b6) (w 0x20e604f8838902b 0x26fc505c80f001d 0x283e13f82ae941b 0xb0c1f789df0751)))))) (q (q (q (q (q (w 0x91437549df8a1a 0x9c41ce4a118d72 0xe061c086189427 0x243a236c40908d9) (w 0x145c3ed4619880e 0x2276289889c8fb7 0x15e2434c31f10d1 0x144c44a45798a22)) (q (w 0x243e1ed8986912b 0x16722e0c11d0b81 0xf74491459d87ba 0x9be137839a9247) (w 0x73a1cdc51112a9 0xf6443641cf8486 0x155e087855690db 0x9424a6c51f1299))) (q (q (w 0xf5c47d49558a42 0x9ce13988b691f7 0x23520c8c4030321 0xf7431c48b78a3e) (w 0x14ce28585328c73 0x8f246ac83713e1 0x45440a423d823a 0x1ebe28c87ae902b)) (q (w 0x20ea463c511118d 0xf64481483b823a 0x233620088cc9207 0x206a2d8c51b0b61) (w 0x147c23e481b87b6 0x261e1ed898a88fb 0xcea4c5c5150afd 0xc5c153433b8802)))) (q (q (q (w 0x247e121891e854f 0x109243ec24310f9 0x14743d1442587fe 0x16a61ef85a88f47) (w 0x27ea48ac51b1229 0x12944e449f1848a 0x27ee29088c89393 0x236a164c3d90591)) (q (w 0x14541f548db8a3a 0x23ae28f88ea87d7 0x2622401c3d71005 0xe4c495498987b6) (w 0xa2e276828a8727 0x23ea1ecc3d91299 0x14642e5492b8a42 0x253608e89b48b97))) (q (q (w 0x24e22d9c3dd0b65 0x145c48f49398a2a 0x21f628b887c936b 0x217a1edc3db13f9) (w 0x56423543df87be 0x5e4017855e88d7 0xe8c02c808d0326 0x243c24c8493074a)) (q (w 0xbe28683ef067a 0x166286850b07d1 0x162046c4d70909 0xa0417d41798b9e) (w 0x1b0a140c50d008e 0x190407e867b13a2 0x91c0ff82e90206 0x142c43c82ae8abf))))) (q (q (q (q (w 0xcd422a880690bf 0x13a436586c71272 0x1af435a86c309ca 0x148c042837b13fb) (w 0x1ad4286804501ee 0x3f433d85b50d2e 0x15c0bc85a70502 0x22f406d885f04f2)) (q (w 0xba408186410abe 0x148a50ac1ff048e 0x1ad436189fd058e 0x12a436349fd8d2e) (w 0xd8c27284e90d96 0x40432e83c100f2 0x1642e880fd0cf6 0xd8e12381ff05d2))) (q (q (w 0x148c40382bd0d85 0x91c35e86970d6a 0x5e42d3850d05f2 0x12a416386c28953) (w 0x285417c89fd06c6 0x22f406d885f04f2 0x19ec28680570abe 0x40c320828101fa)) (q (w 0x169c12381ff05d2 0x4b400742c782f2 0x3dc36080df06c7 0xdec1bc808504fe) (w 0xb1c0bc85b50a1a 0x4dc20944a9848e 0x12c10c852b016a 0x1e407580ed0076)))) (q (q (q (w 0x1b0c15e88070782 0x7a417b80450a46 0x3c09686c104fe 0x1ad428680bf01be) (w 0x19743c386bd0d2e 0x151c07e867b0202 0xa0402c85db0a9a 0x169c17481030c82)) (q (w 0x91c0ff82c702f2 0x2ac09686c08077 0xec42f80f704fe 0xb1c17483770202) (w 0x1b1a01dc1ff048e 0xec1a0804b89d2 0xe9a01dc2470952 0x31c47481e993ce))) (q (q (w 0x142c01d86bb0776 0x1f8c35e86970a1a 0x190414080fd0cf6 0x91c0ff82e90206) (w 0x1b0201dc1790b4e 0x3c09682199162 0x16c016885f01be 0x442d1855f117a)) (q (w 0x99413c82af0112 0x142c163803b04c6 0x169c34b86b50a1a 0x19740bc87870b6a) (w 0x7fc17482470202 0xee0d28120805b 0x1b1c02dc5790d91 0x5443d342638866))))))))) (q (q (q (q (q (q (q (q (w 0x3a41e083c504cb 0x306060807501d6 0x12844c584ff0d95 0x107420f86c909b6) (w 0x83c07e867b0a1a 0x7fc174801904b2 0x3a6123802d0d72 0x22f2075c13d09b5)) (q (w 0x19044e883ef0096 0xba407e867b0206 0x1044361824703fe 0x1b0407481790f0e) (w 0x1144361404b848e 0xc7411a86cb1272 0x14340258155024a 0x6412c80fd0cf6))) (q (q (w 0x7fc174802d0d72 0x4f4090404b848e 0x5542818235090a 0x13a4131812e81d3) (w 0x27440a488bd0012 0x45c22786c3090a 0x1b2c1208939078e 0x12c362815501d2)) (q (w 0x1ae400c8259041e 0x190435f850d005a 0x91c07e867b0206 0xba402c85d10ffe) (w 0xdc0a4402d83fe 0x90408b812f114a 0xb435b825902aa 0x7fc17480fd0032)))) (q (q (q (w 0x1adc35f82ef048e 0x862025c247005a 0xae418388a504ee 0x1b0c1dd80c7074e) (w 0x138c27286c70d76 0x1e1c3f1850d0096 0xba407e867b02f2 0x91c01686b703fe)) (q (w 0x86606389688097 0x138c35d86c70776 0x3f433d850b09ca 0x12c35c81ff05d2) (w 0x142c10c4263848e 0xaf61f784108433 0x121420e84330d82 0x1b2436184510d8a))) (q (q (w 0x1ffc0bc87870af2 0x8741e380590ba2 0x98c3658939089e 0xba407e867b0a1a) (w 0x1fc202cc24703fe 0x1b142428419003e 0x1b0c06384510fca 0x16436384e90d76)) (q (w 0x1b2c49c83c7089e 0x142c02586b904c6 0xba407e867b0a1a 0x91c01686b703fe) (w 0x12e004863a805b 0x269202cc1fb04b1 0x91c0ff82e90206 0x10644b64179805a))))) (q (q (q (q (w 0xc643204263803e 0xba424486c50206 0xb4184830504c6 0x7fc12381790d6e) (w 0x187c1e38964805b 0x1434285899682f3 0x77411a8258858f 0x48c20cc12105ef)) (q (w 0x19622afc4650953 0x1a0a2d1c7230622 0xb1a31dc63d0622 0x168c31d8965843a) (w 0xdc0ac814892d3 0x24724d2c303132f 0xcc22087cf073a 0x214c0a4826b04e2))) (q (q (w 0x1e1c20949e782b2 0x157c4d2896893fb 0x12242438407089e 0xb40ff810301fa) (w 0x77412c455f8612 0x78c0ee812092d3 0x285e1358852942b 0xadc00bc0ff002d)) (q (w 0x19140a4803100aa 0x269423286e90622 0xc2412184870912 0x5a15bc1ff0abe) (w 0xc4429805504d6 0x191200bc1590292 0x269437480170622 0xadc0ff8309090e)))) (q (q (q (w 0x231200bc55f0486 0x177c1fa42b7813e 0x1e1c0088923082a 0x23b42e785a70b6a) (w 0x46286850b07c2 0x17a437485ad0b39 0x10743f884111092 0x1bb437983770dea)) (q (w 0x3400583ef090a 0x3da1f0c6f30dea 0x134c2afc49f00de 0x62405e81fd090a) (w 0xf820fec09f0f7a 0x5640fe86f9113e 0x48c0a483f70236 0x7fc00b82430256))) (q (q (w 0xb404f800d0016 0xf8603680f683fb 0x1bac00c85ad837a 0xb4121809f03fa) (w 0x1074272897683fb 0x1ea42ce84130dda 0x2141be85bb0b56 0x5c286827f01ee)) (q (w 0x51409586f30dea 0x3c01987cf0dd6 0x90c0fe802d0252 0xc0c3db8306918b) (w 0x1edc46286e88f6f 0x3c01980370f9e 0x90c0fe812b0252 0x142c15741fd805a)))))) (q (q (q (q (q (w 0x173c20e89fc918b 0x1ca407483e912ee 0x514286850b118a 0x10441f78730918b) (w 0x1c9420e878709d2 0xfa44e889770b9e 0x1a14396864b01d2 0x142c462827f0e52)) (q (w 0x5140fe80170a1a 0x13745098328802f 0x231641984871266 0x3a40d2897713ce) (w 0x3f400b87490242 0x6e404c82590206 0x7f409181ff010a 0x5e0a2802d0256))) (q (q (w 0x48412c819b0379 0x5c07b40e9942a 0x20ca00bc02d0f9e 0x4740ac8155126e) (w 0x17fa4f3c12b0246 0x7a200bc02d002e 0x7a628680c70776 0x1a0c4b2844f1189)) (q (w 0x40408180fd0e46 0x48412c8235034a 0x48c4f3812b142a 0xb43e780170e2e) (w 0xcc0a4401783fa 0x1c444d48c583fe 0x27f600c81bd001e 0x7f401689e71189)))) (q (q (q (w 0xdc3db4017802e 0x3a415b80a9001e 0x4a409589e70246 0x3f44f38241023e) (w 0x102424240e984ae 0x8d407442b7880e 0xadc50a812104b2 0x7fc00b812313ce)) (q (w 0x1d9a00bc1fd005a 0xe2a074c72304fe 0x285c22041fd8532 0x1434285857e8533) (w 0x3f40aa82408aff 0x23140aa823e918b 0x23160ff84b7034a 0x55411f81e111a9))) (q (q (w 0x5c0ff812b09c6 0x235211fc8c5005a 0x8fc0f389e78256 0x8fe0168017118a) (w 0x3c25c81450de1 0x1ef4091812913ce 0x284e06780f6918b 0x114412189650cfe)) (q (w 0x1bd400782430dfa 0x78437886f7028a 0x6e409484b703d6 0x5c11f8937118a) (w 0x3a50bc02d0486 0x285c0a283f70abe 0x7ac37881b70372 0x4a400b88c503c2))))) (q (q (q (q (w 0xb411f89370256 0x9fc42f41b78486 0xcf44ef86f483d7 0x3dc05f87ef0dda) (w 0x4ac379827f0252 0x1bd211fc243005a 0x2141be85bb0bce 0x1be4286827f047e)) (q (w 0xb409586f3036e 0xcc4fe41b78486 0x6dc37580a90f9e 0x4a4095824305e6) (w 0x282414d41b7805a 0x642afc849047f 0x1fbc007806d037a 0x4a409580f70066))) (q (q (w 0xdc43245e7805a 0x27c054800f118b 0x6dc37485e78bce 0xb4094812b0486) (w 0x55401d89e6836f 0x131c16789370246 0x6dc016801703ce 0x6de1dd82188077)) (q (w 0x3a10cc9d70059 0x1b409489df8066 0x285e00c81bd1413 0x1ba41828847060d) (w 0x1e1c209827704fe 0x1bcc20f84d10c2e 0x8640de89cf037e 0x1bac50486fb0a16)))) (q (q (q (w 0xec00b86f7142e 0x277a10cc243005a 0xb410c80a5013e 0x209e28688268433) (w 0x209c13b827f1145 0x4ac01b86f3083e 0x2a404f86eb001e 0x1bec0168085014a)) (q (w 0xec00b82430dee 0x1cba10cc21901ee 0xb407a80a903d6 0x18741be41eb8622) (w 0x1434285827f083e 0x209e2858a0e8c3b 0x107c3bd4847861e 0xeec32648a38ece))) (q (q (w 0x3dc1f280db139f 0x3c2f4809f0fba 0xc0c13b80370826 0x192431e841f060a) (w 0x1e9418783190cae 0xec00b850d0a16 0x3f4016812b0252 0x282618482190206)) (q (w 0x3dc50b80db047d 0xc0c01b800f013e 0x282432989e1060a 0x4ac09480170612) (w 0x8fe10c8103005a 0x222c3f282b90a49 0x36c397873f0776 0x142c07b80bf142e))))))) (q (q (q (q (q (q (w 0x9fc0084525813e 0xcc415c81df0e5e 0x31c0ab83bb1116 0x1c24354812913a2) (w 0x46016812b0ec2 0x1c7400888b50e7d 0x15c04f85250656 0x1a3c016812b0252)) (q (w 0x864081865301fa 0x3da292c23f002e 0x1cba0f5c7ef03d6 0xcc415c833f03be) (w 0x31c0ab888b0022 0xcac38e81eb0e7e 0xb409587610252 0x1f3c14d40118ca6))) (q (q (w 0xdc01983070f0a 0x1a3c292800f0022 0xb40958129002e 0x8fc10c810301fa) (w 0x4ac09485e68023 0x344fe4017805a 0x36c42f41df813e 0x16d41bc882f1052)) (q (w 0x142c1f485cf0f0e 0x128c4c541eb8a1a 0x1d9a14dc50d043a 0x6dc39d829b09ca) (w 0xfbc38d429b8ec6 0x107c13f84110e3e 0x173c3c381eb0536 0x7ae286850b07d2)))) (q (q (q (w 0x9fc491881310bd 0x7ac3b287210eee 0xfa42e785b5001a 0x4ac00880170252) (w 0x1434285803b005a 0x13a43a141eb847e 0x104c21081e90657 0x195c13f87c906f2)) (q (w 0x1ab43ab87650e42 0x7a40ab433f8a1a 0xa04274873b018e 0x10a435287190c9e) (w 0xcfc26883ff083e 0x40c0f587bd037e 0x1e1c3f185b50b4e 0xfa42e9878d0b9e))) (q (q (w 0x4ac10c8011002e 0x1434285803b005a 0xafc23041e9847e 0x1142fc83ef05f2) (w 0x1ef42ab85310e62 0x6fc0e9814f0676 0x1f24208847f08f2 0x107c41788e104f6)) (q (w 0x1ccc32583f10f2e 0x1c9c333872b0e22 0x1e340f4869f0dfe 0x174c2d38787107e) (w 0x77c1f485cf0baa 0xec286850b00ae 0x404016812b0252 0x4411f82190206))))) (q (q (q (q (w 0xb7c06041e9802e 0xa4252852d0b32 0x7ae201800f0e62 0xd4c140c7ef0f9d) (w 0x2a444d838b06ca 0x7aa15fc12b0252 0xafc388827b0f92 0x15642b6816d03b6)) (q (w 0x65408985310a9e 0x134413b814f0266 0x1dfc3c0847f08f2 0x1e1c41f878d105e) (w 0x174c201854d0b4e 0x24542ed85cf0baa 0x90c286850b07d2 0x107c0168129048e))) (q (q (w 0x2a450b87ce82db 0xb4095872b03d7 0xcc448387428487 0x226c3e789d7048f) (w 0x5b439986570152 0x4ac094803b0486 0x86408180fd005a 0x7a400b8011047e)) (q (w 0x21444f874282db 0x1c843bb8827036e 0xb409581290eca 0x14b4044837a836f) (w 0x3c089848d0052 0x4cc0ca86650e3e 0x9fc1428403029e 0x11e4268877f0f02)))) (q (q (q (w 0x20bc3cb841108fe 0x16d4286850b083e 0x175441f85cf0f0e 0xfa414d85d30f1a) (w 0x4ac094850d0a16 0xec0b681b7005a 0x5c008823f0202 0x1c8a044c1e90432)) (q (w 0x9fc099833b09c6 0x11fc23c84d104fa 0x20bc3cb877f0f02 0x25920b6c50b083e) (w 0x1d9c10e898b0676 0x1a94382850d09c6 0x10a413c82a6836f 0x1c6432783f1036e))) (q (q (w 0x20fc3c6816d0cda 0x173c2ea85d30f0e 0x8fc286850b07d2 0x40408180890022) (w 0xb400b812b0432 0x1f8c3c3833e82db 0xfa42e785a70b6a 0xec286850b02da)) (q (w 0x864081802d0256 0x22400b8011047e 0x226c1a4824682db 0xb439986570152) (w 0x91e5028120836f 0xbe20f5c1eb0059 0x3041fa804d088a 0x53c29885570bbe)))))) (q (q (q (q (q (w 0x20bc208847f04f6 0x169c3c3883f0f92 0x17540ec81d30a9a 0x21b447085db0b9e) (w 0x199c388864b07d2 0x7ac34f86ff0e4e 0x404286850b0052 0x6dc20f848b047e)) (q (w 0x3f408180170112 0xb4094812b0432 0x440b682430076 0x2262c489fc809b) (w 0x4a40f4804d001d 0x60c123404d805a 0x6f40ef82bf0d2a 0x9ec342833b0152))) (q (q (w 0x1e1c417827704fe 0x21b40df81d90b9e 0x107c47083e9122a 0x19e432d868b0d06) (w 0x13434486930d02 0x40411f8011002e 0xec286850b01fa 0x4ac09481230432)) (q (w 0xfc422c4011805a 0x174c2f7878d0892 0x13c07840178b9e 0x11c029402d816a) (w 0x13621984da8077 0x1dda027c3bb129d 0xaaa060c763083e 0x1d64090416d83a6)))) (q (q (q (w 0x27542c485ac836f 0x76604f80f683a7 0x77e39884a30e69 0x209a0f4c2c30899) (w 0xc242d041eb8622 0x8fe18482ae8433 0x13a121c4bb093d 0x6f2027c50d0a16)) (q (w 0x1e4426842478032 0x142c188879284f3 0x130c182429b8a1a 0x8b41158120854f) (w 0xcee04e81bc857f 0x13da19fc3c713b9 0x142c22883ef0bc6 0x1d54251875c87e3))) (q (q (w 0x482222c1210eb2 0x128c3b8417f82fe 0xef43a144598eea 0x48c15f44618d26) (w 0x12ee2a8857a88f3 0x962292c4a30d91 0x107c266454f83ea 0x1434285895e8ab3)) (q (w 0x15ee0d583e48adb 0x6c093817f0379 0x16864b1859882ff 0xf922d6c3430a45) (w 0xfc2286c50d0a16 0x25da1f8c4a3083e 0x28c0de42998532 0x144431985788bc7))))) (q (q (q (q (w 0xf943ec85788bcf 0x17e60ba81ae8af3 0x482319c74d0241 0xadc090464f8e2e) (w 0x96411c82350eb3 0x136c28284848f23 0x14163c88259087a 0x1cea3c8c5030909)) (q (w 0x1194090479387de 0x7d40f884090f7b 0x7c43ac47d98a0a 0x4ba3acc50503ea) (w 0x38c07b47e58016 0x4bc004801b047a 0x1ff41f1401b9266 0x6a409c08f121e))) (q (q (w 0x10cc27384e50fca 0x7d40f3848509a6 0x6e3ec87590a0a 0x2322269c51b0f3d) (w 0x1e82282c0bb0a36 0x3f434947598a36 0x15a43ee83e30776 0x1b240088175035a)) (q (w 0x1f663bb87430dc6 0x1e821d5c0110755 0xe7c40947e58022 0x1e8400c80fd0da6) (w 0x1f9432f86b10daa 0x1b82414c51b0176 0x1f6428d88290fca 0x4840f780bb037e)))) (q (q (q (w 0x1f662048a150272 0x20a636189c70d6d 0x119424483090fb1 0x1394273801b090a) (w 0x1d2409047d989c6 0x1f643c882588e93 0x4428986368f23 0x217e00888fc8fb3)) (q (w 0x208244fc36f0989 0x136247ec8bf097e 0x188a483c40b080e 0x15ac3e846238392) (w 0x257e1df8592929f 0x8824b2c1d712a9 0xc4c132421f843e 0x24a2110c47f08f6))) (q (q (w 0x258c30942658626 0x24a61e1842488ff 0x271e1e183bf0b31 0x11fe0ca847f0961) (w 0x257a4e8c21f09ed 0x1294265495f8786 0x107c20842218442 0x27f6239844893af)) (q (w 0x1122269c3bb09a5 0xee41f34a098bea 0x14bc2cf8288941f 0x22541e386848513) (w 0x2322117c20f045e 0xe6c4778531138e 0x1e642c187990b9e 0x156e168855a8b3f)))))))) (q (q (q (q (q (q (q (w 0x25da477c2d10605 0x1f6250ac7bb02b2 0x104250bc4511412 0x15ac1d54a19884a) (w 0x2876042895c9437 0x1e6250fc01f1091 0x288e0088a218176 0x1c94512c0110b2d)) (q (w 0x28842c14a2789d2 0x1b4a515c2511453 0x2ec43e4a27944e 0x1cc40ba86eb10fb) (w 0x289e3698a270d72 0x2ec18c83c70f3d 0x144c18c8a0e945b 0x28b62898a2c941f))) (q (q (w 0x1cbc38889a5090d 0x1e7c51683090622 0x192c3428515078e 0x4408180fd0176) (w 0x9624d2ca270da6 0x1e620ccc19b0332 0xc4c2d04a278022 0x28b61dd842a8b43)) (q (w 0x1cd2517c35b0969 0x2ec2874a3189c6 0x28c64d28a309467 0x143a514ca2904a9) (w 0x71c00880bb1436 0x3e43338a310e62 0x1b4c37585210d72 0x28de2718730946b)))) (q (q (q (w 0x221a45dc4e51175 0x22ec42f48878022 0x2ec518873102ea 0x8544d287350d72) (w 0x1bac3698a350d0a 0x28c629086ea9177 0x134c39248bb9176 0xe5418144d389ca)) (q (w 0x134c34243958f0a 0xc6405d873301fa 0x1e6c1d544d38c96 0x138c3c88731083a) (w 0x40c41884d30e5e 0x1ccc28d86d30022 0x22ec4d287350d72 0x11f605d847c89a7))) (q (q (w 0x1ae600883bb0f3d 0x40c32583190fc9 0x2ec00d872f0a3e 0x269439a88bb09a6) (w 0xdbc41d44d38da6 0x207c026897709c2 0x10c23cdc72b0e5e 0x1f9620884150542)) (q (w 0x9d21fac3f50821 0x12f443a481f88c6 0x125451784989063 0x4447a87249077) (w 0x13a436985210176 0x161c39948bb8e6a 0x85c00888bb0e62 0x1a1247ac6d30e6a))))) (q (q (q (q (w 0x85c05d80f91316 0x199c45d81df0da6 0x1cd439988f503ae 0x1224233893a8ccf) (w 0xc941934467890e 0x80402e817a864b 0x17b202ec011040a 0x10443f282a112be)) (q (w 0x9420bdc3ef0f56 0x2ec00881bf0bba 0x1b4c39a82170a42 0x27ec099817a864f) (w 0x18d42c185e504a2 0xc9c3cd89b50f32 0x1c9c37f846f0e5a 0x85c29080bb0022))) (q (q (w 0x199c26386d30e6a 0x247a0bdc8bb0e62 0x285a193c5210176 0x4ac39585dd87de) (w 0x1b4c0bd872f0e5a 0x1cc439a80bb09a6 0x236a0bdc6eb1176 0x25443d045ed9302)) (q (w 0x1cac1f78411083a 0x1cc431a85e50256 0x1b4c008872d09c6 0x1bac26985210176) (w 0x2142333c72f02f6 0x138c1fc479b8a42 0x107c3cc879a8fcb 0x1ccc29080110e56)))) (q (q (q (w 0x88451b479b8da6 0x88631787cb062a 0x93c4eb83ef00b9 0x134c0d4872702c2) (w 0x1794287853903aa 0x1b4c00880bb0c6a 0x17f430b82210a42 0x107c3cc81d503a2)) (q (w 0x1c9c37f872b0f36 0x148405d80110d3e 0x134a02ec6d30e66 0x1bac396805d0256) (w 0x104202ec66702f6 0x179412a844908e6 0x23c431a85830be2 0x138c39883ef0f32))) (q (q (w 0x1b4c29080110e56 0x134c09581bf0e5a 0x10fc15a84dc8443 0x251215ac943097e) (w 0x14c43d088c90626 0x52c24a894702e6 0x201425084210846 0x1bfc09188d50822)) (q (w 0x134c237869f0e4e 0x179447886090e62 0x1b4c008872b0c6a 0x10fc08b82b4887f) (w 0x1cac271873107de 0x4ac23780bb09a6 0x199c02e872d0442 0x1bac29080bb09a6)))))) (q (q (q (q (q (w 0x184c41d405d82f6 0x1a44251869482f7 0x10fe43786fc8443 0x143e12d825f06fd) (w 0x7140b2c16504a9 0x8a625d82288ccf 0x13e225dc03101e5 0x56c3dd469f8772)) (q (w 0x1e6e31d83e88e4f 0x1e6c1e385a307d1 0x10cc362479b87ca 0xc3c32947cb8d82) (w 0x15b241dc9e10c92 0x1c4a428c3c70356 0xfa41dc886f8622 0xc8c4f948bb87ca))) (q (q (w 0x219c4cf865c91ab 0x219c44b866091eb 0xb4e01b82d2912f 0x1e3e1ec88c10f1d) (w 0x247e187898307b1 0x24ee32c83b90c99 0xf061e283c10b31 0xf1638980c70d05)) (q (w 0x251620183ff0995 0x25461e0897d04a1 0x271a4bec43309c1 0xf1c3484983843e) (w 0x267e2cb86ca9317 0x217a4d2c2a30321 0x149c29e49d782ea 0x14a42a480cc8a7b)))) (q (q (q (w 0xb0c34640cd80be 0x114438e45298d06 0x72439045498e36 0x7240db49e18d6e) (w 0xcf424c4a2f933a 0x14843144a3582ea 0x1a8438087a68c53 0x56c4bb47a78e6e)) (q (w 0x32c2964a37890a 0xcd42c840cb8192 0x1da400d876c9473 0x15643714a3b8ede) (w 0x1dd22acc6db0dbe 0x1e8251ec51f0a2a 0x1d440904a3f8632 0x290e13f87609483))) (q (q (w 0x2632522c7390241 0xf1c3494a4783c2 0x1a0c1e387229493 0xf941dc85a29497) (w 0xf1c3474a4d87d2 0x29243bd4a4f8eea 0x2946463888c9493 0x1a8439f81ab0e81)) (q (w 0x1c043a186870e8a 0x1c8c2a484fa8357 0x2956167812094a7 0x226a259c35f0965) (w 0x1d1252bc38d003e 0xf94526893b1176 0x29664bc838a9177 0x29464048a51036d))))) (q (q (q (q (w 0x296e38f83110ca9 0x29763ba88c70ee1 0x296614983cb14b1 0x134411083c71145) (w 0x297431a878d0f3a 0x1faa110c3e51492 0x110c48c892d0ab6 0xf2c4ac89790f6a)) (q (w 0x2962221c40d0526 0x42432b455b881a 0x29743b947eb9492 0x194c4ec8796925b) (w 0xe2a4bcc6570f4a 0xeec34149d98526 0x107c3d64a598e26 0x1b7c155864294bf))) (q (q (w 0x1b52530c6e30db6 0x10d44bb4a63873e 0xc542594a65822a 0x23243d786170626) (w 0x12ce20f87990eb2 0x23aa260c8370981 0x15bc2a8826908ba 0x1eb425584ad03b6)) (q (w 0x107c13286170f2e 0x21720edc7990bfa 0x9963b8876908b2 0x1d8c3af84a30fe9) (w 0x2272134c7610ece 0x1a24090456f8632 0x25e418c8a4e8feb 0x1e6430b88c90f42)))) (q (q (q (w 0x18ea534c4c714cf 0x1a3a2d1c5a3078e 0x1cfa535c63d0632 0xc1441d4a6d912a) (w 0x28fc3ba4a6f8612 0xf1c5354a3f8cb2 0x28fe51f88c90f42 0xcfa538c4a30f5d)) (q (w 0x1b84371867d0946 0x277219fc0110dca 0x91a539c1b7088a 0x4410142478152) (w 0x81600882048407 0x802103c011040d 0x442a942018022 0x92600882488aa7))) (q (q (w 0x28b2455c3dd1155 0x14644884a2d87aa 0x283e1ea8a0e9223 0x20ca333c2450ccd) (w 0x4447f4833856e 0x1e5628d879491ff 0x204a4c2c51f1309 0x914311481387ae)) (q (w 0x119e08e84668c47 0x27921eac3d50b71 0x45409745b98022 0xf5e1eb879a93cb) (w 0xba0d5c7370355 0x442fc402f8022 0x1a7e28a869e8bf3 0x247a1eec3dd13e9))))))) (q (q (q (q (q (q (w 0x1474311479b8a3e 0x17ee28985fa8c47 0x3c248fc31105f1 0x9b419640f180ee) (w 0x1dcc1328760865b 0x25e618c897884cb 0x27d632683bb0c79 0x1efc5358319139d)) (q (w 0x269a4e7c8c90f42 0x107c4c249a7818e 0x1f8c303802e930b 0x298c28685cf0b6a) (w 0x1b8434c865f0daa 0x1b7436986cf0db6 0x27fc52b402f8022 0x9fc368450d837a))) (q (q (w 0x27fe41f89108da7 0x295e36a83bd0cf9 0x228a53ac3650761 0x294253bc7ad118e) (w 0x1cea528c1bf03ba 0x29e61be890f04fe 0x902287c50f0dfd 0x61c007424181fa)) (q (w 0x6fc5398a50830f 0x50c0178a6694a3 0x6a44b4825914a2 0x3f43ea81030246) (w 0x13b419f402f8202 0x442768a60867f 0x297430b897894a3 0x6fc52887990f42)))) (q (q (q (w 0xcfe0df833e94a3 0xcfc3cc85cf0441 0x8860df8a510212 0x185c524810912f1) (w 0x4451388c90f42 0x8843b984ed0dc6 0xbe095802f04b2 0x1b7c36d89850c85)) (q (w 0x29dc06042218022 0x15fc53440c18f5a 0x8b43fa84451012 0x19f219fc20f0456) (w 0x1b3c34c864310a2 0x1b9437086df0dae 0xcfe19f8a690022 0x299c222c451058d))) (q (q (w 0x1dec3b9876d0d26 0x83c07e8103067e 0x1b7c222867c867f 0x111600886dd0dca) (w 0xbc091812b067d 0x20cc15b89c0805f 0xbc444825903ba 0xadc23c433f8256)) (q (w 0x20ca23cc33f005e 0xb1c33e42998532 0x1fd600886e50aff 0x21ac419815b0531) (w 0xcfc12b847910a3 0xbe09580fd005e 0x19f2060c0c11259 0x107c08484d102f2))))) (q (q (q (q (w 0x1b9436f86db14c2 0x42434541798dc6 0x95e3d088f30f4a 0xcfe3d6841f1146) (w 0x12ac0a589291191 0x1dd43b08a41095a 0x1e7419f86a90e12 0x1f143f5433f8f5a)) (q (w 0x173c19f87731192 0x78c0bc80110f32 0x13ac12c8969037e 0x48c453433f805e) (w 0x83c2228233046e 0xcfc01784eb0022 0x3f40818a3e867f 0x95e12b8766888b))) (q (q (w 0xcfe095833f0889 0x1cfa222c4b30ecd 0x96223cc59709d2 0x56441944ab90a2) (w 0x12ac0ee81e30242 0x4f414c44ab856e 0x12aa3f5c9770f4b 0xbc19f84eb01fa)) (q (w 0x9e613c86e2805f 0x281a017c12b005d 0x12ae017833f8252 0x1b6a419c0a90379) (w 0x1b8436f86dd07e2 0x248420943f18022 0x66c0c581bb00e2 0x18d42f2841f1066)))) (q (q (q (w 0x2862038c20f07e2 0xfbc0b9894706b2 0x179c27b845508ae 0x11643b482650dbe) (w 0x1c43b886a90e12 0x189430485e504d2 0xfc43cc88f10c6a 0x26bc31a4071841e)) (q (w 0x228c37283ef0022 0x1de43ba876f0ece 0x9a61f78a0884cb 0x1d9437185dd0ed9) (w 0x1c43bb83f18ee6 0xbc255825904ca 0x185c3c3841080e3 0x128c20f83ef0ab2))) (q (q (w 0x1b8436f86dd0db6 0x12ac06080110dca 0x195a038c071037e 0xfc43bd42658f8a) (w 0x1c625580710eee 0x48c45382370fe9 0x1b742288259041e 0xfc625580110dca)) (q (w 0x1c41f88183048d 0x1f5444a402f805e 0xc6449d43f1841e 0x13a407e83f08ab3) (w 0x1d6c25943f184b2 0x107c31a85e50efe 0x1f1432845dd8916 0xfc4479868d0212)))))) (q (q (q (q (q (w 0x1e642e786250bba 0x1cea017c071005e 0x83c44a84e90772 0x443cc862504b2) (w 0xbc3b386db0ebe 0x11e2017c0710956 0xfc63ba86df0022 0xbe03884ab005e)) (q (w 0x12ac01781bf02f1 0x5e40088a5e82f3 0x95a017c02f037e 0x12ac01786db0022) (w 0x5e623c8774805f 0x1c4255802f07e1 0x26842748460805f 0x283c19542578d26))) (q (q (w 0x95c08486570ef6 0x443cc85cf0c4a 0x1dcc3b684510dc6 0x12ac038802f0ef6) (w 0x107c18c8914805f 0x1b8436d86430946 0x8de11b825880e3 0x25642ad813d0885)) (q (w 0xbe095802e84af 0xbc3f581591299 0xcae273802f8256 0xfc600882210dc5) (w 0x229a221c4e5139d 0x40c221801105ee 0x48c01780fd140a 0x5b429544618656)))) (q (q (q (w 0x197c321816302d2 0x1b7c36b86990db6 0x4412483f10dc6 0x3f4221802e82db) (w 0x11840f2810302da 0x5b60d4824b0656 0x7961c582770829 0x12a2195c1230241)) (q (w 0xbc0b685c1056e 0xf1c2bd402f8256 0x1b9403886de82db 0x29c437040718dc6) (w 0xe2e37286df0db6 0x1be21f8c1890bc5 0x1bcc37b86fd14e2 0x25bc04f89be8887))) (q (q (w 0x19cc251879688c3 0x185c33886770cda 0x5b407d867c88f3 0x1b3c34c86e100e2) (w 0x4437286df0dae 0x75c23c407188c2 0x1c422180c10f32 0x5b62758071805e)) (q (w 0xee4230c4e90da9 0x197c0eb841f04f2 0x1b3437286df0db6 0x259213cc02f0022) (w 0x3ec2ac4479842e 0x1d6446484e90faa 0x12a6038816d04f2 0x1dd436f84790ce1))))) (q (q (q (w 0x1e642c184a90dee 0x1c4017816d04f2 0x19a40eb8a5e80e3 0x282a0b6c73b0dda) (w 0x1c405e80991072 0x2540df80c084f3 0x9e40388147001e 0x5ac110409589d6)) (q (w 0x1b7c110c0ff0c86 0x13da13cc0110d9a 0x85c4da84a308ea 0x18ba23cc7670ec6) (w 0x166408989630426 0x1e043d7835f0b26 0x251423c841f0efe 0x7540e88313062a))) (q (q (w 0x232430b86250bca 0x1e6431a80c10eb2 0x25413c84430716 0x18ba23cc02f00e2) (w 0x132c27b8425029e 0x18940e883c3077e 0x1e6406085e70c2e 0x11643b087090d52)) (w 0x110c3ba82170ee2 0xc1805e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(8,516155),(11,32245729223885093587722448002847586518927084371993),(12,14429921343),(13,139104932995265),(18,16617053857904990317674203731435069449),(22,47193273152852639137864074471179190289),(23,1116998822741934174),(28,16616688715103144019930474951534026758),(29,82209907568657337390530567),(33,9334975834338937225364),(37,981886983818403975),(38,1121530463808970936),(39,409868252249038874),(44,9150454358654328348824),(45,940909389972882971943957397558),(46,117660630597718),(56,41875712499087294454538386243201212510),(68,69521167655635010467184703),(70,1121528814205870265),(74,41875712499087294602251950421326110814),(93,95),(94,12416393279),(96,2810231495336859307095568876639952519465254971),(101,122407096840672632358789126),(102,205517995937372217347250667526),(116,9298194954321929101383),(117,136905573728425),(120,85837127663793350608363532),(137,14905419600110310195234),(157,1135043461982863572),(159,136905372786896),(160,128106058186921),(171,409872650295549978),(178,96718788228421268019683345),(182,38219726919524846399779735507015778366),(184,1414199006430945333),(188,1135040712867184702),(189,1010270902270517682980094640178),(190,11289920815357093109778),(191,8412557571909225906311),(195,842273747645841542),(200,297140974714950986839901093940),(204,12953493683),(213,58657297095320941465881648524662882367),(219,1116991675178483832),(231,11806492703664504217625),(233,12349530250),(236,12282183827),(237,95792390635008610583235039176880374571585277327065112),(239,9298249001915302977622),(242,13208841652503118143586),(244,1630361895557619791),(245,3800421135786686201873),(251,1116998273120780440),(253,1116994424628682904),(254,69521204589668203077222534),(256,172627352576050),(257,1414163272303001626),(258,172627352576026),(259,172627285393434),(268,76171477306276165669421137),(269,1630366294275350631),(271,123617277192009961460531234),(272,39881505288316256562694465781626298426),(276,2515266397298923014271456770277404),(279,7707845546062093411765189583134806),(283,106115221528733),(286,9335151509361906786461),(287,941322696703655958),(288,9298028311794029068460),(289,8966135550450710519986),(291,118209782366271),(292,213859307085878),(299,74962330121229603585056975),(305,15637995702),(306,12987624799772003410014),(308,1914093070799691879),(311,9298280542513911234761),(313,9335174029561080512725),(316,594280739175997851085044432959),(320,120410953146502),(323,12027736546106405347334),(324,2069018727022511956627962493747206),(325,968382784086392978),(326,1121523315976560841),(327,132505044328583),(332,9298276038363789492392),(333,4464580483633895637009),(339,136355079913679),(341,4464621029226761879569),(342,8597218685024632193230),(343,576508586428514326),(346,626472924366146514227314466984),(347,1974501),(350,1612351895698735207),(351,1026926830597660840),(355,563009331277561885),(356,23623245903),(359,15369437304),(361,15906488523),(364,12322848430735546228806),(368,128452353245149422426865676),(370,1026942225639629000),(372,105565600006207),(375,125358755668103),(379,139101174423733),(383,14429937818),(398,6863008549519725232191),(400,1026937277300465809),(402,1085492868750647441),(403,68723839295536),(405,125356607963308),(406,117112015798416),(409,2028466291749516060052333485178886),(413,968375087236792473),(415,14429937847),(418,2515266406971510306941989988876316),(433,15503343754),(438,125359158403281),(441,13960339595),(448,119861331779735),(453,5111766455643270587775472829448250),(456,1026940026482163865),(457,9187568539678377894089),(458,1080985420496978064),(460,1121521666105114777),(461,11806479223652350410805),(463,837755298839748666),(469,1396179110363332663),(470,3122240453370060352856836095339397995703648263),(480,15052993575241854238749),(482,8043708243427744768027),(484,576522881019273278),(485,125908511481958),(486,136904768422005),(487,1139536064882999453),(489,995415378108162204),(490,4722884447410435317782),(491,106394770212927811798171735),(492,193521630543951),(493,34760011924705551143452694),(494,12765628834750780792858),(495,34760602292582301121044559),(496,12013715603),(501,4888590611154363630869533602578518),(502,127558852591715),(504,1094492919300546707),(505,194621209362531),(506,13209463093723405287527),(507,1884387),(508,1982691),(514,127008962691278),(524,9335079428127228002472),(530,2454431560583041301546289728946210),(531,1612355193965133865),(533,104575551798932480008347677),(535,13282196222757367775272),(536,13282196226605859799080),(540,136904701575337),(543,1135026965750218814),(544,1117020816129196200),(546,343042843757640262473796587270706660130878),(560,133603145760826),(563,1121528812595183789),(564,138554573168812),(565,16108069068),(566,138554371711148),(572,343045836833112708385689587162159613091934),(574,62129655119889),(575,19940793260981850140194676532354359330),(587,13651153631026661179442),(589,2007267),(590,134704335896755),(600,13724918087124272185396),(601,21270163250965454835942612282580156478),(602,13724936103172250435636),(605,8117414155484147122315),(608,76171514204273412018733236),(609,16644907207),(610,1135043461982617785),(617,117660227911766),(623,1121523865060548665),(642,8120926270),(644,1040456872678252694),(646,4908912641489139218137072927146134),(647,1540348726613663766),(657,14351864145614343323654),(658,9150404784419448447030),(659,14499438098204019736582),(660,927827291252809756),(661,14315123789751604543522),(662,14942159955973048975366),(663,15089733908562725388294),(664,15089887040847405711394),(665,37783396497491137959264312),(666,112163810402442),(667,2810167),(668,3547451),(669,21270183513565901537836806884918157372),(670,9998432544218889142278),(671,3547409),(672,3186967),(674,3514649),(675,3547417),(676,1080977168656080974),(678,3547421),(679,136902151209129),(680,14794739135668052885538),(681,219906621038646),(682,3187043),(683,29922832695026112912244742),(687,8486484176286797348998),(688,118211393167510),(690,3449143),(693,3547447),(694,1585329197415915537),(695,13577366650333239312401),(696,2892091),(697,3416379),(700,38690238458685344117915708),(702,3187015),(703,56220806559240585281503290),(704,508957340729950222),(707,37783396492972694857809976),(708,12282159242),(710,3547457),(711,3285319),(712,2028448957264014187361744988487686),(713,14942313105852063088706),(714,1585386929964130384),(715,8389353534),(716,15052993570294320398402),(717,32342123337931752686624782),(718,100949254004974105169363023),(719,1427417853996022260253841507317553932846563362),(720,18777373889420711876228171802628988962),(721,9298086840444423741521),(722,96718788228421268221132829),(723,3383631),(724,3210102807980673679430),(725,3481935),(726,963152110539021030930667094022),(727,3187027),(728,36573474445595293937795097),(729,38689574245281106435366974),(730,3383639),(732,7600761205132020990015),(734,3514711),(736,1139547061341700269),(737,3416411),(739,3514715),(741,114852565094406983399596124),(742,132505983910093),(747,13023977845517972111420),(748,139104395854029),(752,963870386017198219),(753,968375087236792467),(754,3449191),(755,37783396492988639789695036),(758,931003752046149218237883596825),(759,3383659),(760,3416427),(762,3481963),(764,11437499272096421175318),(765,37783101309054662612598832),(767,12282183818),(768,119857035821084),(769,309521584070549423609587621913),(771,3383667),(772,3416435),(773,35063092006408789468790858),(778,37783101309060161110409278),(780,131957033582792),(781,14429642890),(782,299615645461887275586459992086),(784,123616539322239865447612450),(785,544987236320862256),(787,209465555796060),(788,3468280653921995063325),(791,4722789856972907184176),(792,16175136877),(793,98967590600810),(794,230906032537662),(795,233105055793214),(796,38689869442725882024812606),(797,927827294809628700),(807,927840490828922958),(819,11806492703664235683857),(847,1711436585662898236),(860,4722789871267766296605),(873,7600896284529714061370),(888,864790096045736000),(915,1121528813870096557),(932,1035926881885814886),(940,66526762369086),(958,1504246261309063238),(959,196819561537603),(960,196819561537571),(961,96718788498638895332155448),(962,13893189833),(963,3383655),(964,8486340029205837258813),(965,113813212446865),(966,3449209),(967,508966138500841551),(968,139104396050625),(969,8486484121854260568154),(970,544999332895129656),(972,227057741840446),(973,508963938672173104),(974,4722911482202540195896),(975,576512435524599870),(976,70375053066302),(977,4464621029225151340569),(978,9298276038363991294124),(979,539769061058762446553242501160),(980,3481959),(981,38689869460746878073749566),(982,4722911475605470429240),(983,4464634545523806421054),(984,15200693644017212915768),(985,100615380738099),(986,74962256293719262832951494),(987,8892366589103936454790),(988,1026938926433222791),(989,136905372827879),(990,9335137999114659594408),(991,1080983767806247005),(992,235304079048766),(993,8855139778499468304443),(994,193521630560273),(995,102266795728959),(996,100949106390483070995275783),(997,9187527987483609186358),(998,8043712770668483002454),(999,14429905050),(1000,1396182409300860978),(1001,1693419988129865753),(1002,138553096110173),(1003,105559961894966),(1004,1909594969065898043),(1005,1441220604597854256),(1006,3514721),(1007,414378999977336854),(1008,16174096465),(1009,3383643),(1010,2072803),(1011,105565599572026),(1012,119859653386330),(1013,1135043461714329772),(1014,10537361542),(1015,14698111110),(1016,1049465171377447046),(1017,3383607),(1019,3449175),(1020,69521278372141998269890760),(1021,9150548936445525671993),(1022,2892119),(1023,3416445),(1024,1121530462063755417),(1025,1540278906819895321),(1026,963869287847886934),(1027,14315123807345938333762),(1028,1135006073687965820),(1029,102814740201606),(1030,12550627462),(1031,12550586507),(1032,1035947225669755014),(1033,34760011924705551545983001),(1034,138555177181353),(1035,2892111),(1036,12483657863),(1037,3357699279667662995482),(1038,1139547611231748312),(1039,9335137999114659856584),(1040,16644571265),(1041,136351656714294),(1042,2941271),(1043,3800421136337516093462),(1044,827006212637382408263510179854),(1045,1134992872366907451),(1046,8929061886975671803965),(1047,1612355194636263494),(1048,76473745672688417816322255),(1050,16644964481),(1051,16711983288),(1053,131955220938833),(1054,1080983221473689744),(1055,3481969),(1056,131955691233424),(1057,13872528072909484089400),(1058,3449203),(1059,4169428079254035750934),(1060,119860660584586),(1061,1135039609665061033),(1062,309521584070495362819591184401),(1063,9150454357005060964520),(1065,138554371571884),(1066,15200693613227263098936),(1067,381132867843024945416319464148066944294922),(1068,85837127803408787347546131),(1069,13872528070710057934904),(1070,13651113095330943262770),(1071,4722789854223926706202),(1072,114363102060679),(1073,4685796227187843842192726775226390),(1074,1035945575932575878),(1075,1116976274834137143),(1076,1121528814205788361),(1077,9298028310144627318940),(1078,62129655578703),(1079,981897974504890385),(1080,1585337445967970333),(1081,13577366650333306880080),(1082,1085492868750647503),(1083,576504738070741062),(1084,1261591),(1085,8043325401174595018807),(1086,68723839295538),(1087,1035930181091541126),(1088,1589841045326987320),(1089,981851245260513335),(1090,13651108582383788974135),(1091,11585073225236054728730),(1093,3357667750071486357530),(1094,1089970077414260850),(1095,132505110683753),(1096,1035930181091819688),(1097,9298248997517256466510),(1098,14020088508102268911676),(1099,1116998270905163831),(1100,1261703),(1101,8486470663288824971398),(1102,13577366650333239574576),(1103,1135043461982658745),(1104,14698340502),(1106,127008023109834),(1108,7084252354570109820987),(1109,12322906976431257542726),(1110,1094493471136735379),(1111,136904768684149),(1112,1612351895698726982),(1113,13893189767),(1114,14698070163),(1115,13577366650333239771215),(1116,233653469536330),(1117,106394770266998495117312094),(1118,981886985562701887),(1119,16913006721),(1120,3023201),(1121,136905573990569),(1122,1035945575932059782),(1123,4612231017210527072312),(1124,70375053164606),(1125,38689094629935189986885658),(1126,2535581007851665260734022372622370),(1127,562999986703908926),(1128,10330721639373927006225),(1129,11806479192865823457309),(1130,1121528812259319953),(1131,13356005721448725102666),(1132,16174940265),(1133,13873037025297109098521),(1134,125356406538379),(1135,127008895303826),(1136,4464621029226762076216),(1137,1040449725517127830),(1138,114363102093451),(1139,4722789871818260496458),(1140,576511335945879578),(1141,1657386792527913033),(1142,4722780861869488390166),(1143,120410483581067),(1144,228707009282110),(1145,576529478088900637),(1146,1116992773347090489),(1147,9187577559523492823249),(1148,13872528070709319491609),(1149,4722758340022389628953),(1150,134703060787329),(1151,576512433309761562),(1152,8486475169637500305608),(1153,4612194984016132931663),(1154,1121523865061089449),(1155,16711983320),(1156,128457260727661745998151750),(1157,8560329705974331457736),(1158,1121530463808970968),(1159,1540294300586926102),(1160,13577348635934797389872),(1161,75264524642109967228846280),(1163,118761685434451),(1164,1040450275608510671),(1165,1121528814205984976),(1166,1121530462130938039),(1167,12322848423038628798478),(1169,12618090917005437362255),(1170,118761684885575),(1171,118761685926041),(1173,3210093795282921119769),(1175,1121523315976626377),(1176,132506990485703),(1177,16175169737),(1178,846853145309238580850876645446),(1179,136902151209143),(1180,4612172458869559615517),(1182,1121521666105204940),(1183,1067478470241165512),(1184,8560329705974532849870),(1185,1139547610493149365),(1186,206716776947813),(1187,38689906390261073732845630),(1188,127008761233513),(1189,1121529912375042229),(1191,1950125163467431986),(1192,239464121622724994253444375838036306225504411889975325),(1193,16174129233),(1194,1441187619047702584),(1195,106115422945453),(1197,118211460325511),(1198,1228827),(1199,14942425704639981224002),(1200,846849518089057877544720253000),(1201,123616834470152191827386402),(1202,11806461178467314008089),(1203,9187564043225576104141),(1205,16174932169),(1206,128108541165702),(1207,12550553734),(1208,9187564043226314367183),(1209,13208954238649336914018),(1210,1089990971155439762),(1211,138554640236716),(1213,10330289283364003389447),(1214,1121528813870317752),(1215,38690090848692410604044344),(1216,114907555807294),(1217,2535548816574497813508442351271970),(1219,27808651550416138681237526),(1220,1540294300586926150),(1221,1089956880120168541),(1222,1139547609419415733),(1223,1400676665629884486),(1224,1121528813870399686),(1225,1121523865061171369),(1226,12953518141),(1227,15906463930),(1228,1121523863249158325),(1229,100066094661648),(1230,819754099772031030),(1231,1135007167762907190),(1232,114852675792881974466011165),(1233,13651153631026661310546),(1234,2434178864865653283477311055216692),(1235,576510785585897501),(1236,10336018579),(1237,14698094739),(1238,16979951754),(1240,199568340607074),(1241,14497276039),(1242,563001634830377008),(1243,14698602643),(1244,120410416046215),(1245,1035930181091680390),(1246,105565666361408),(1248,130307430187176),(1249,12550611091),(1250,32342123337931752686698513),(1251,15053106169082238533698),(1252,5111736709112615321188628100038700),(1253,133603548201018),(1254,102814740267142),(1256,67964488917103644906019612288522453026),(1257,4722911482202540441656),(1258,12282118282),(1259,38689869402176441069002778),(1260,1040450275608486038),(1261,105563384447004),(1262,544999332760772664),(1263,10403070086),(1264,9150512902143969075257),(1265,8486321992267675230262),(1266,126456052424838),(1267,1121530463741477047),(1268,864791194482761756),(1269,981890284097585215),(1270,1135012671428460607),(1271,864791193677455376),(1272,423374102792110105),(1273,136905372598441),(1274,981870490338172944),(1275,1121502422638190765),(1276,16913465473),(1277,51683221053502),(1278,13355951674954527555633),(1279,15680277460337686274096),(1280,1134975281925840971),(1281,125357010616488),(1282,139101174431917),(1286,12550586502),(1287,1585335795895197713),(1288,963875885588070463),(1289,10537320595),(1290,1135044011470160103),(1291,4612194984015730294843),(1293,1950121864529903671),(1294,221207),(1295,119860660093063),(1296,27717009470),(1297,27717009467),(1298,8389353531),(1300,576496490592534576),(1301,576496490592567352),(1302,1558295504352665629),(1303,74960116241692341310070841),(1304,117660630130774),(1305,28992077886),(1306,111829881506892948957519927),(1307,138554640236733),(1308,156546505898354161178027518096747805097990),(1309,869262905857409130),(1310,16913399937),(1312,1080962878159519856),(1313,8855473044873370263623),(1314,981883686357368922),(1315,1139547609419407541),(1317,1135020366264770638),(1318,106394770212921213654384731),(1319,1135039057962598493),(1321,940910601038889697840082829372),(1322,828761299026772088),(1323,8043618171438351753274),(1324,981897978934173774),(1325,1089984369185931345),(1327,38690090848697360352526392),(1329,981886983817895994),(1330,138554640228521),(1333,1080949682140225564),(1334,940906973449409311594649436220),(1335,131954684067921),(1338,8117553800061904306330),(1340,846820508149126330985944309782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110e1dc86270d3d 0x9e41c584790181 0x3060178071012a 0x1f64228813313fd) (w 0x1b3437a81db14be 0x1bbc34d86f30dfa 0x165c23041338dce 0xe6c27487a683b7)) (q (w 0xefc18a816702c2 0x165c4da85830786 0x76c3cc88c90eb2 0x1c3c3ad844483b7) (w 0x2b40d4813303b6 0x25406082790916 0x9e40bc802f00e2 0x30404a8071005e))) (q (q (w 0x1e8a04ac4e700e3 0xc3c368830504ee 0x197c0eb88e10612 0x1b3411080110db6) (w 0x2560178011012a 0x4404a84e70dbd 0x33c3df409580e2 0xc1438c40ad81b6)) (q (w 0xdf448782770966 0x16f418489450a1e 0x1f043ac83c90c2e 0x13940b640c18f32) (w 0x139c02e84f10182 0x3dc3e780850132 0x1c604a8071005e 0xdcc1e48a591191)))) (q (q (q (w 0x2442060c7590612 0x258c298862f02a2 0x7540e8835f0b32 0x1dfc3c08a5f0f5e) (w 0x18d42f285fd083e 0x4ce3cc8617128a 0x30606880df0181 0x232418983150265)) (q (w 0x25406041338eb2 0xc544a840c180e2 0x1d64464858302c2 0x20ba0a8c7990c5e) (w 0xc24374830504ee 0x18d42f287590792 0x30440541338266 0x33c345416180e2))) (q (q (w 0x3c39d88c90776 0x254060813300e2 0x59c0a8416d805e 0x35c34587890c52) (w 0x1a94038800f02da 0x1b6c37987470e0a 0xbc04a80c10266 0xc1438e407182c2)) (q (w 0x1d6413b827f0612 0x16f4042872f06fa 0x1d843e080f70f9e 0x3ba060c071012a) (w 0x18a435c854b00a2 0x3fc32982150f32 0x1efc10a85b10ce2 0x37c36f868f0e7e))))) (q (q (q (q (w 0x2fc37b80dd01a2 0x35e29c820480a3 0x14400780ad1191 0x1c404a802f0182) (w 0x1eb4109842480a3 0x160c0eb8965039e 0x76400740718f32 0x2322060c147012b)) (q (w 0x992099c0110776 0x443cc85cf01f6 0x1b8c3a181330d26 0x54602880c10ee6) (w 0x4416889810605 0x54402880c10dc6 0x5441e4872082a3 0x30437180110ee6))) (q (q (w 0x1a4a0a8c09500a2 0x1b8c3a1813301a2 0x1440a8814701be 0x5b60a8880b02c3) (w 0x1b8c09980cf0d25 0x138c44f41798e86 0x5e400741d1893e 0x1440b6815102c2)) (q (w 0x5440b0800f01b6 0x9b41b281fc80a3 0x113c10d415186a6 0x107418484830dba) (w 0x173c30b84d10b2a 0x16ec2da81d70bea 0x21404c837b0cbe 0x1f3c02e80f7067a)))) (q (q (q (w 0x4436686db0dc2 0xa7c1994161805e 0xdf41bd86ab050a 0x5b64878763121e) (w 0x5b20a8c1511135 0x1e341db894510f2 0x18d446487590b7a 0x5b602e80290f82)) (q (w 0x5b20b2c1d502c9 0x14406081610f9e 0x176413a4161805e 0x12840dd849e82db) (w 0x1f7c0eb89dd0662 0x26402e80850cbe 0x165c36687cf01ee 0xfdc01786e50772))) (q (q (w 0x3e433b417989c6 0xed41db87d500e2 0x1bf4357870f1192 0x5e40088a250ece) (w 0x58406084e3005e 0x58612689dc80e3 0x2520bcc0f90ce5 0x754268407180e2)) (q (w 0x25625389c90a62 0x5b6138831b02d9 0x62c0ce819b0a0d 0x13dc0a784248337) (w 0x85c4da839b0996 0x185c2c183bf0946 0x232416e87990c4a 0x1c4a0a7c0110f42)))))) (q (q (q (q (q (w 0x1eac13b827f060a 0x1cec3d083090e7a 0x1743a086d50022 0x17040a4419d805e) (w 0x1bb40a787450377 0x6720edc6a10e02 0x53a0cec0c100e2 0xe420a7c6a10e02)) (q (w 0x5440f2856102da 0x17b433441e5813a 0x1d1439e83ef03ca 0x18d430b85e5029e) (w 0xbc37680510f32 0x1d04008873b0e72 0x1cec01781da829f 0x6740a7800d0daa))) (q (q (w 0x1c436a80510e82 0xa7c209414f8182 0x1a8438084250f4e 0x57c082864c833b) (w 0x25940ea8669033a 0xf0c1df839b04a2 0x26d42c185e50faa 0x1e6431a88c90f42)) (q (w 0x138c3a282170022 0x53c36a873b0dda 0x1c601780c100e2 0x224c38586ab0b3d) (w 0x223c27b40c18946 0x13b403841058996 0xc2446c84ca829f 0x443cc87a10c2e)))) (q (q (q (w 0x1be437e84a30d9a 0x128c0b08578833b 0x103c18286d282c3 0x122402e841d0fe2) (w 0x181c24a816f048e 0x1e5430b83090f0e 0x3e432f81d7099e 0x5841f783c70cfa)) (q (w 0x1b8437286dd0946 0x5860ce80110db6 0x120c4e3844f13a1 0x43420e82a304c2) (w 0x125c265894703aa 0x211431284a3118e 0x185c4a283090c6a 0xc04060410d8f32))) (q (q (w 0x1224082814b0986 0x85c12881d50fd6 0xec4198810d0dc2 0x23241d986250b06) (w 0x185c4a287a10612 0x112c3b540c18f32 0x132c27984a3020b 0x30415c8489083a)) (q (w 0x1e8430b85f10612 0x3063cc88f11192 0x2194181834710e9 0x584060819c821b) (w 0xbc0288071029e 0x4363ae810c8183 0x16643f5814b0129 0xd7c0868723061a))))) (q (q (q (q (w 0x1d6c1d88331128e 0x1dbc1f7870f0d5e 0xecc3cc86170ece 0xae4226409585ba) (w 0x1e841f785f1012a 0x1de43b788f11192 0x6740b080c10ece 0xbc0288071029e)) (q (w 0x7aa04ac07109ca 0x252060c643010a 0x374038c07109d2 0x13bc04ac0711016) (w 0x38a086c0710fde 0x38e03880950066 0x3a0a7c2770609 0x38e03880e301a2))) (q (q (w 0x1420b0c86f0c99 0x38c006810d0376 0xd44324095812a 0x4342728094806b) (w 0x9b41388218812b 0x12840df84c50f2a 0x19c037849f037a 0x14427189df00da)) (q (w 0x19e1fb809500e2 0x1f02038c1d10bc5 0x1dec27386e30022 0xf5448783b90b7a) (w 0x1b8c512877a812b 0x2543bb84eb09c6 0x1f3c07b8733010a 0x28e204ac0670e86)))) (q (q (q (w 0xdec142827d0682 0x23242de82dd06fa 0x1b8c00887c10f42 0x1c34356877709da) (w 0x1ccc01487650eae 0x13a43e780f7010a 0x76404a8067001e 0x9443d98202812b)) (q (w 0x3da071c58b0aee 0x60c121410d81be 0x101c204848282df 0x600083ac833b) (w 0x8120ddc4e709a5 0x1dc05841d1878a 0x2cc03b802483ab 0x10cc4a040258162))) (q (q (w 0x796273873483b7 0x1aca0f5c16b0c85 0x29b439e41fd912e 0x144428987728407) (w 0x86e00887828433 0x7aa110c0fb0c85 0x73443141eb81f6 0x93617585cc8487)) (q (w 0x14ea132c43d1209 0x283c32242798176 0xa160f6833a84fb 0x1cfa199c0bb0f3d) (w 0x215219dc713061e 0x9ac1e94341842a 0x147c29086f686cb 0xeb628d87208717))))))) (q (q (q (q (q (q (w 0x1d0a1e1c51b036d 0x2ec46443d38a36 0x11663e186f6888b 0x152438e851309e9) (w 0xac02380cc88c3 0x1f8c17c83a307ba 0xc441f385cf0b4e 0x1c8a066c0bb0586)) (q (w 0xc3c3b444798a2a 0x2ec17e82fb0586 0xbf605d88ca85f7 0x6f2254ca210b9d) (w 0x2ec4e943818702 0xde605d83788957 0xf921f4c0bb07d1 0x2ec3e243e58176))) (q (q (w 0xe9e05d83a68967 0xe8a1d2c0bb0749 0x2ec1f343a38176 0xf8e05d83e287cf) (w 0xdfa1bec0bb06f9 0x2ec1bd437f8176 0xea605d83a886f7 0x231a17cc0bb05f1)) (q (w 0x2ec47044c58176 0x13ce05d879c8997 0x23c2287c0bb0c69 0x2ec3e0453b8176) (w 0x152e05d86368a93 0x24d22acc0bb11fd 0x2ec3e4455b8176 0xb6605d82d88ac3)))) (q (q (q (w 0x25822bdc0bb1271 0x2ec3d0458b8176 0x10ae05d842a8b2b 0x1eaa2cfc0bb0c29) (w 0x2ec4a345b18176 0x177605d87948b9b 0x27ea155c0bb0555 0x2ec4f845ed8176)) (q (w 0x185605d88288be3 0x217a2f3c0bb0bcd 0x2ec31146278176 0x18a605d87588c47) (w 0x285a31ac0bb0fb1 0x2ec2fd46378176 0x18be05d862e8bf7 0x275a322c0bb1499))) (q (q (w 0x2ec52f46578176 0x1a7e05d8a788d37 0x21c2352c0bb123d 0x2ec45d46b98176) (w 0x1b9e05d87ac8da7 0xba3a3c0bb11e5 0x2ec2bc402f8176 0x19e05d80668af3)) (q (w 0x142221c0bb0885 0x2ec1e440518176 0x1d6605d897e8793 0x239a099c0bb0265) (w 0x2ec04a47658176 0x1dc400d8778812b 0x264a05dc51f0a2a 0x16f41be4783887a))))) (q (q (q (q (w 0xe061c0849e8f13 0x1e560fa81f10241 0xf9a2f1c1810bc5 0x121a185c30b076e) (w 0x12f4486479788ca 0xc06180871e8f33 0x1a423cec7ff0a75 0x2ec3bb479f81f6)) (q (w 0x139c37e40bb8a36 0xf9a3d1c3b90f43 0x444e547a78622 0x6f409481868f57) (w 0x1eb627586f8830f 0xb0c2db85c30745 0x21448783b9067a 0x1be437487a10dea))) (q (q (w 0x1b343d584ed0dda 0x9dc11f47a18022 0x1e8411fc3070606 0xe8a3d0c0850a16) (w 0x243c2db85c30f46 0xae400886cd010a 0x1eac37c833d0f42 0x16de00886cd137a)) (q (w 0x142c35c87fd06f9 0xf9c40b86a48f43 0x1b32352c50b0622 0x28323d1c011137a) (w 0x55c33f47ab825a 0x1b3407b80bf01a6 0x1e8c19e85b70022 0x16de00886cd0f5a)))) (q (q (q (w 0x2fc069804f0cfd 0x1baa3d1c0110d9a 0x222a3d6c5b70c36 0x1bb418383090572) (w 0x38414a895b0cfe 0x1b3405f880d01a6 0x16de2db86eb0022 0x1eb607b81470f59)) (q (w 0x4436686e90b6e 0x443d686cc8b6f 0x16dc16187a28f5b 0x1b343d680e10dda) (w 0xbf22dbc6f50022 0x148437842fd867a 0x119426c88fd0f47 0x1eb645f88690876))) (q (q (w 0x1224243843b103d 0x22fc410890710ea 0x5543d147af8716 0x12f426e88c3033e) (w 0x1f0645f87af1042 0x1e8c4ad81e1025d 0xd9c28384650902 0x12f426e88c309b2)) (q (w 0x22fc1c588210f32 0xfbc4c785f886cf 0x1bcc37a86f90d66 0x139c3f347c38a42) (w 0x136420e88bf0f86 0x2a404284dd037e 0xd9c1c4838704ee 0x12f43cc84e30f82)))))) (q (q (q (q (q (w 0x22fc3d7838b1042 0x1e5c2f187a28f5f 0xf440cd838b117e 0x135c21e81bd0216) (w 0xe3c49e88750906 0x22fc27180a9072e 0x4743d1419b8716 0x3da1e8c11f0232)) (q (w 0xbbc18289bb0706 0x21d423189670336 0xe2c1c788bf127a 0x22fa0cdc7af07a2) (w 0x20840cd879789ce 0x1ebe1b989ac8337 0x10ac3f185cf07c5 0x148433f86f9067a))) (q (q (w 0x22fc3cb84e30fce 0x2446247c18766 0x2fc1d247c38292 0xc241e787c08f8b) (w 0x1fa40cd8a31063e 0xf3e1c588bf056e 0x141a3e0c5210de5 0x1eda3e4c46502aa)) (q (w 0x1f0c0a382d51166 0x12f43cc83cf0f92 0xe2c18d82b710ea 0xf3e410819b117e) (w 0xdcc23182d50605 0x22fc1e7838b090e 0x1ede29086f4879f 0x1224231843b0ff1)))) (q (q (q (w 0x1be23ecc487027e 0x13941e747f18a42 0x139445f43cf917e 0x10cc3f2841a8feb) (w 0x202e27188be8ff3 0x1f9c1d585210fad 0x6fc20688bf09ce 0x1fc44c485bf0ad6)) (q (w 0x1343fc82771016 0x1fd43f4819b1462 0xf4443a836f117e 0x1f2445f47d7879e) (w 0x1f0a1b7c3cf06de 0x21d41b6836f0f2e 0xf3c1e883030fae 0xdbe1c588210336))) (q (q (w 0x204440d801d12b9 0x1fc419e830504ee 0x1bac15c88bf09c6 0xdbc3fa86ed0336) (w 0xdc16a419b879e 0xe2c0cd831b079f 0x66e290836f0fea 0x20841c587d7027d)) (q (w 0xc8c1c5419b8336 0x1404243436f8336 0x1e5e1c5836f117e 0x1f261c5836f090d) (w 0x1f640d0836706e9 0x13f43d1827509ba 0x1f2423284630a06 0x1e5c41088d50f5a))))) (q (q (q (q (w 0xdbc45f84e50336 0x1f620cdc38b07a2 0xf441b78463127a 0x208445f84e50336) (w 0xe2c1b784870716 0x66c29086e88337 0x113c48485ba86cf 0xfbc13f83df1246)) (q (w 0xdd61a183a886df 0xdbc51885d91279 0x20841e8838b117e 0x138c3f8436f86ce) (w 0x22fc3f4836f07bf 0x1f0445f87b709ca 0x24f43f2894086df 0xdbc219891b08c6))) (q (q (w 0xe2c410819b117e 0x26443e0436f87a2 0xcf42d4827704fe 0x28c418484e30fe2) (w 0x1fa41618821071e 0xdbc3db832509ca 0xd9c1c588bf07a2 0xc9440583f8864b)) (q (w 0xe2c3dd8820864b 0x17664d881e88b53 0x1edc27283ef0fd2 0x16a43e08485083a) (w 0xca427182ed0fe2 0xd9c1b782b1064a 0xc960cd88bf0716 0x1aca1b7c3ef0bb1)))) (q (q (q (w 0x7f22ecc661011e 0xab426c41fd91ea 0x16a448042ad921a 0x22fc15684fd1262) (w 0x208419283870336 0xe2c45f84e700ba 0x22fa2d4c33d0662 0x16a62d483df87be)) (q (w 0x22fc2d484e50fd1 0x1986242838a8b53 0x1fd43f4836f0f6d 0x198421987c1083a) (w 0x208427187f10716 0xa0c065436f917e 0x103c3c0877f0752 0x12d42f285c70c22))) (q (q (w 0x111c30585f30bee 0x1f9c40587f107de 0x1f041ab818f09ce 0x10f421982750f46) (w 0x22fc278841d0876 0x208426383d10716 0x182a065c7b70586 0x1fc416183ef115e)) (q (w 0x22fc4108325103a 0x9d4148834c8507 0xa0c3e087990836 0x1edc065881d07f2) (w 0xdbc227846508c6 0x16a41c58325117e 0x1fd43f483d11042 0x1eec27e890c8197)))))))) (q (q (q (q (q (q (q (w 0xe2c19288bf1042 0x9fc1568a308523 0x12842f985e5081e 0xa0c3058447083a) (w 0x113c3db82c307de 0xf7c14887c106de 0x20843fa87e90196 0x16a41c583250336)) (q (w 0x66e27386da8197 0x1222141c15f0a61 0x32c1b342918876 0x193c23287ba8197) (w 0xc9648684bf0872 0x102c1928875027d 0x1362192c90d0f32 0x1ef21a6c48309fa))) (q (q (w 0x121c1a6843d033a 0x1f644ad812e833b 0x137427281e1087a 0x6761a6819d097e) (w 0xd3637083db0da9 0x6721abc33d06fd 0x102c418419d864a 0x98c004884886cf)) (q (w 0x13941b384d912da 0x48411e810a86df 0x994483831f0646 0x13740f681e111ee) (w 0xc940ce836706de 0x1c440548388833b 0xd0218fc331067a 0x139c36880111446)))) (q (q (q (w 0x10ec0df823d0d06 0x193c23284d909ba 0x173211ec265148e 0x1c4c00883ef063e) (w 0x139c27286d10e36 0x8f425084b70e3e 0x67438c86e90196 0xab4388423d864a)) (q (w 0x126451a84a10662 0xfbc2878845092a 0x1c6c389871f02ea 0x139c27284e30da2) (w 0x1adc37482450e32 0x32c192819d047a 0x242c154841a847b 0xaa64f086e884cb))) (q (q (w 0x13da156c5bd06fd 0x22e42a5431f8f3a 0xc961dc83e48647 0x20120cfc19f1331) (w 0x152a1a0c22b045a 0x144c18f43678bea 0xc641f3431f88a2 0x134c275873086df)) (q (w 0x28440658a208717 0xc9427687248753 0x173c06584d30e6a 0xea626984e70752) (w 0x20121d3c3bb074d 0x1ccc2a781f10286 0xdbc2e887ff0b96 0x134c12c851f078e))))) (q (q (q (q (w 0x3f4342872d03ca 0x79626981030c96 0xf1c31687dd06dd 0x7941188735045e) (w 0x3f408186850c96 0x1cb41d484d30a3e 0x5ac2b741e58716 0xe2e0928804845f)) (q (w 0xe2a1d4c11b12ed 0x1ccc21983a90286 0x79439781bb09a6 0xea626188488717) (w 0x9640df83b90955 0x28843d843d18a22 0xf7e2638a110ff6 0x13b410483d10e49))) (q (q (w 0x50c4bb841d07be 0x134c1c5851103be 0x6ec39a81e50e5e 0x131c0a187ea83bf) (w 0x6ec0f2872f09a6 0x1ea4208438b83be 0x25dc1f7854b083a 0x32c50881430e5a)) (q (w 0x79439784d30e62 0x77e0ef872b0376 0x20543ca834104b1 0x1ccc0ef87290286) (w 0x79439784d30716 0xb0c19141bb8376 0x79644086b883bf 0x6ee26984eb0375)))) (q (q (q (w 0x13ea0f7c1ef04b1 0x185c46d43238f3a 0xfa43fe890e8683 0x14541e383328717) (w 0xe9e06383a687a3 0x9fc1efc7890a91 0x167440b83e68873 0xc8e10b8322887b)) (q (w 0x120e11282270a55 0x142255c9170749 0x203225ac12b0252 0x61a269c0f70252) (w 0x16242694187901e 0xef434644d3828e 0xd9c226456f8ede 0x1b8c0e486cc86cf))) (q (q (w 0x172e01b88a48b53 0x1f0a2acc1750ab1 0x74c01987cf028e 0x25b22fbc11b03c2) (w 0x98c182460b8012 0x226429a83068c23 0x25b4308831b04c6 0x23c1c545358c16)) (q (w 0x18b636a865f0dc2 0x192e01985e101ed 0xc8c27b835f0961 0x19865108625042e) (w 0xd5a265c30f0995 0x217439e435784fe 0x1ae61dd83328d0b 0x25d426e836906a5)))))) (q (q (q (q (q (w 0xda61ea873e86a7 0x11e2388c8c107cd 0x1321d6c3ad0036 0x252a23cc1e10972) (w 0x7840c184b90702 0x12e604787a08703 0xa54394c80d05fd 0x1cac47d81ba8e57)) (q (w 0x4436a81010cd2 0x9142db81a90a16 0xc0c184830704ee 0x1e1c45886da8e57) (w 0xf9c0dd85cf0526 0x40432f83c70972 0xc1c13b81a90a16 0x1b9436e83030612))) (q (q (w 0x16dc07e867d09ca 0x4427486e1048a 0x23c1be473389da 0xa4c02589ba8eff) (w 0x173c2da877f0376 0x3f43998a6307ce 0x197c18183090a16 0x9dc12285b70202)) (q (w 0x1e5e00883070352 0x1a6437181cd10ad 0x1e6632f86d70d9e 0x1e6427085350c31) (w 0x19f408186430f0a 0xa4c00c85db0a8e 0x173c2da877f0376 0x3f43998a6307ce)))) (q (q (q (w 0x197c18183090a16 0x9dc12285b70202 0x186600883070352 0xcbc22585350c61) (w 0x1b7430c82d70582 0x2841c1800f0052 0x1e5c14a80f7010a 0x17bc3bf81bb0526)) (q (w 0x197c1f385cf0b6a 0x40c07e810114c6 0x16dc0d4850b0022 0xc1c13b8785048a) (w 0x1ccc39583030612 0x28415781ba8053 0x21400e8147001e 0xa560d482770a16))) (q (q (w 0x203c06c801f001d 0xc24183829501ee 0x1e5412c42958606 0x186615f81430a6b) (w 0x2122014c2950051 0x25bc004801d09da 0x19a425c8744852b 0x12e4348472b8d0e)) (q (w 0x1cac1ed86730ef2 0x13b442487d504ee 0x40407e84eb09ce 0x3404282450b6e) (w 0xa540d480a10376 0x287c00742958572 0x3dc40780e101b2 0x3f402540e1852a))))) (q (q (q (q (w 0x36c44586d48097 0x212214ac011017e 0x3c44c801f075e 0x98c24443af806e) (w 0xc2418c83050dbe 0x10cc47c86e28973 0x44242841d12da 0xa1a395c1a90a16)) (q (w 0x5f4010855d0b1e 0xaac05984910326 0x440e687d30362 0xa3424d84d882fb) (w 0x1b8c01b81a910fe 0xcbc14e82b302fa 0x265c39586df107a 0x16d43c682e31006))) (q (q (w 0x174c18285470ad6 0xfa413b85db0b9e 0x21405081bb055e 0x197c25c829501ee) (w 0x3f408086430cfa 0xebc00580570206 0x4401482b901c2 0x9142db81a90a16)) (q (w 0x292c388889c8053 0x204c25840578e46 0x200c276835b0e26 0x154400c860f0376) (w 0x1184107822504b2 0x17442da87ff14a6 0xf9c0b481630b9e 0x139c3918a4b00ae)))) (q (q (q (w 0x1b4438a850b0e36 0x1a0c324869d0022 0x1c74080866501fa 0x131c0d481031076) (w 0x224a02bc2450b6e 0x1774070c4eb09ce 0x20ec02b8721039a 0x199408180110da2)) (q (w 0x15e12285b70202 0x1c8c4bb841d03c9 0x142c118822d02fb 0x5f20c9c0110da2) (w 0x9640fd84e70a16 0x1a0c39081cd0326 0x6a4080866501fa 0x4436882450b6e))) (q (q (w 0xf54389417d80ae 0x6ec38f84ed011e 0xafc12c801909d6 0x5f400d8a4b102a) (w 0x199407e87170a16 0x9142db81a90202 0xa402b80110da2 0xf5450e88e88053)) (q (w 0x1ca202bc50b067a 0x1afc02b81bb05de 0x1b2c1dc84eb0d8e 0x1adc27686bb09ce) (w 0xa601480110d62 0xa402bc1470b11 0x64e01b858882fb 0x1740c9850b047d))))))) (q (q (q (q (q (q (w 0xa404280a902fa 0xd6004803482fb 0x3dc05e812b03a6 0x6c606789d48327) (w 0x64c085823f81a2 0xc6c25a419381ee 0xcc41c48391072e 0xf9c2e787e3074a)) (q (w 0x1b54531810b0612 0x74c3f780d111ca 0x1b640c980190f72 0x3dc05f850b0022) (w 0xa1e06c89d48327 0x5f407b8193101e 0x4ac2fb417d8052 0x20dc0e988dd0327))) (q (q (w 0x5f4091802f03ce 0x23120bec0290a16 0x29405485890256 0x19f402786d4852b) (w 0x440948a0d0fde 0x91c432404f817e 0x3c027806d0572 0x3ec019812b0252)) (q (w 0xa40be829501ee 0x4414386d0809f 0x203c07b804f0052 0x15c008804f0da2) (w 0x44014804f0da2 0x13e0aa82588053 0xfdc1c081550655 0x964095883709d2)))) (q (q (q (w 0x130202bc02f03ce 0x15c4f384ff034a 0xbc0f3812b04b2 0xc1c171830480af) (w 0xdc4030808282fb 0x12fc11a898d034e 0xa5641a8056850f 0x281409582b50241)) (q (w 0xa540f388370246 0xba02bc057147a 0xa43a3429593f2 0x6c07e86830e46) (w 0xa7602b83ad005e 0x27e4155c12b0b81 0x79c0f1802f0242 0x10620eec2b703ba))) (q (q (w 0x64c14a41e3940a 0x96415b81e31406 0x454195419383ba 0xa7415b8193022e) (w 0x28c1c6419380ae 0x3da051c2930696 0x24f40ce41dd814a 0x10244e0419d85e6)) (q (w 0x2ee05d80ca83c7 0x32a11ec01b0479 0x145c10d429d875a 0xace28f836e8437) (w 0xa2171c5150649 0x166c0144325938a 0xa6e14d8028865f 0x110a033c51b00cd))))) (q (q (q (q (w 0x1444421436f8a2a 0xeb63528028871b 0x5921d7c0110b49 0x209c01441658a3a) (w 0x110e30e80288833 0x9e2230c8470051 0x4419142798a26 0x124628a87468647)) (q (w 0x79224dc5110af1 0x14843ac41e58a36 0xa1e0f88286896b 0x225cc0cb0889) (w 0x4407140018006 0x38e1f581ba8007 0x94e12580cb04a5 0x1a6a033c4c700cd))) (q (q (w 0x145c19143eb8a32 0xad60f082b48647 0x21e4c51f0791 0x14840994001800a) (w 0x4ce2198976800b 0xc0a260c09701ed 0x126a26cc785127e 0xaac090449b878e)) (q (w 0x1e44203812305ee 0xbe0178295106a 0xbc0f384c714a9 0xbc4fb89370456) (w 0xaae228857a852b 0x4ca14ac1230529 0x214c24341338e4e 0x2a41ce8271065a)))) (q (q (q (w 0x6940de843b123a 0x5540908199033e 0x131c167819305e6 0x21ac080810304b2) (w 0x79c00d829501fa 0x1112017c057005e 0x1b8a02bc5950b46 0x13ca0c9c65f03ae)) (q (w 0x28043a241e7839a 0xbde0098522852b 0x1dca21dc5a90d61 0x13fe36286f70392) (w 0x132a288c3b90e45 0x88c37244cb839a 0x1c4a289c82b0cfa 0x32c2ca45118a22))) (q (q (w 0x226228bc3090b6e 0x9dc3c445199372 0x145c0da83050ad2 0x16dc27486f902ea) (w 0x13b436680f7010a 0x7644db86b30dd6 0x146628c87ef001e 0x145e28c851711dd)) (q (w 0x6ea28cca430e39 0x1ba202ec05d005e 0x1b7a28ec6f7061e 0xc344e34521861e) (w 0x6322a8c3e507d2 0x135424f406980d2 0x1c4456818907e2 0x6241a580a307ee)))))) (q (q (q (q (q (w 0xb0c17c4071915a 0x62622888728147 0xfc633481c70dd9 0x157632881df0c99) (w 0x165431d83bb02c1 0x17bc2254161888a 0x11441ec85798b9e 0x15ee16183c70ca6)) (q (w 0x122137c48b04dd 0xbe445580130a7a 0x31406185cf0b4e 0x126161888b07ce) (w 0x13d424684eb0ca9 0x17bc3ff83a3088e 0xb0c2e785d10fc6 0x123600c825885f3))) (q (q (w 0x121c22782f90c89 0x4432180490612 0xbcc31f86470922 0x15ec1e3851509e2) (w 0x4de09b84108093 0xa4613a88750521 0xbe636e83ef0db5 0xa22208c9e30d85)) (q (w 0x4c015833d0686 0x28c3be83dd0746 0xae16185a70fc6 0x16520cdc0110335) (w 0x145451d42898622 0x25da1a1c0cb0a36 0x9640aa81490c16 0xccc23a83228a7b)))) (q (q (q (w 0x5f413a457b864e 0x166e0b586588b1f 0xf2e14983cb0b1d 0x91417484eb0d8d) (w 0xba22c7c12b0b6e 0x25ba2d1c12b0f56 0xba42d1812d0142 0x189402d45a58256)) (q (w 0x9dc36287e31322 0xcf44c382790746 0x168c04285a50376 0x88c36183f90586) (w 0x122c09589e9077a 0x16dc12280290b1e 0xee406686c280b7 0x1a5c35a80fb13de))) (q (q (w 0x914014850b0022 0x16c111c0e50b6e 0x3ec060405b8256 0x1f3c02e802901ee) (w 0x1b6c3e3823f0022 0x30602d85b70022 0x3040a380d30bfd 0x21e44c340c18446)) (q (w 0x8fe13f83da8447 0x1054145827f0375 0xf742e287a9003e 0xa436386c30822) (w 0x27a41de805b0d82 0x203406c80bf0182 0x13ac26985b7048a 0x186c0dd427981ee))))) (q (q (q (q (w 0xb0c27586c7047e 0x9e404281470d86 0x134c36089e9077a 0x16c2db82450052) (w 0x1284299423f8182 0xcc43718193093e 0x88c1a683810306 0x48c0a2827f0242)) (q (w 0x26407a858900ba 0xa41d080850152 0x26600886d90f8e 0x64207ac03301ed) (w 0x54c15183ef084a 0x13e41b0819705be 0x167420a841309f6 0x1ea431280ed01de))) (q (q (w 0x17143f1854d0b56 0x9fc28583dd0b92 0xc2444740ed8052 0x1744ae80ec81df) (w 0x1b6c17981290112 0xa400886cf0d32 0x1f1c36d809901ea 0xe840088a570cfa)) (q (w 0x304278823f0a26 0xfdc01482c30b6e 0x12bc089405b80b6 0x22621084230b32) (w 0x8fc008805b0db9 0xe422a82e080b7 0x133c25688d110ae 0x1f7a01cc50b039a)))) (q (q (q (w 0x12c07b4099811e 0x642f0404b814e 0x19f418880488183 0x1b6c07e8103087a) (w 0x107448186df0866 0x6ec36e80290a16 0x441dc805b005e 0x56424240ed8032)) (q (w 0x17bc1f688d682a7 0x10f413b85cf0db6 0x1b7c18788ed07ce 0x23c1dc80ed02a6) (w 0x7c40dd865f063a 0x142c0fa8019017a 0x1b74161802f0d62 0x3b602d80290022))) (q (q (w 0x12410785d70ad9 0x19f452b810304b2 0xa428583a1046e 0x1b7422880ed00b6) (w 0x9042a741538022 0x9620c1c02f063a 0x3b40a98183033e 0x9620a9c05b09e2)) (q (w 0x13c40a986df146e 0x54e076805b0022 0x60e01784330a79 0x114407e8a570f1d) (w 0x54c20e81830dbe 0x13c401483a101da 0x3b600886dd00b6 0x96407e820f0afd))))))))) (q (q (q (q (q (q (q (q (w 0x114402d81538022 0xa6a0c1c0110dba 0x197c24281cd083a 0x54c0808643089e) (w 0x1ac40c186df0206 0x3b4371805b005e 0x1f743d341538022 0x40c30f8a570c86)) (q (w 0x25dc20e84d101fa 0x5a0c1c1bf09e2 0x190c23e856d02c6 0x1a6407e810314ae) (w 0x180c36e84510dae 0x110c09c81f9031e 0xa40fd81830dbe 0x23c0df83a10a16))) (q (q (w 0x640dd86b10cbe 0xbc05e80110dc6 0x5e0a980ed00b6 0x11404380790b21) (w 0x10b402980b3016a 0x1161ff80010046 0x114401482c30af1 0x240a03cc3d900a7)) (q (w 0xa41d080fd0faa 0xf9a05ec05b09e2 0x404285866f00a6 0x20ec1d080fd0faa) (w 0xa4179810308de 0x25ea029c05b09e2 0xa2045c5230116 0x13c407e87d500f2)))) (q (q (q (w 0xbda03cc3a100b6 0x16043b2805f018a 0xa4285888b10ee 0x12c402385ac80bf) (w 0x1664150842905f6 0x184c1ff846f06b6 0x30c073808a81db 0xaec16280ed02ae)) (q (w 0x4d4295853100be 0x11f427a8227044a 0x11bc41d850b058e 0xffc029802905e6) (w 0x151c38386a70d86 0x1ffc2e785a70bb6 0x1944346856d0ba2 0x3f43ea80790206))) (q (q (w 0xe8402d84f1005e 0x86010803a80bf 0x22425682a5085d 0x70c03b836f016a) (w 0x14bc2f5852b0906 0xffc29385230a5a 0xce415288cc8077 0x21c1d28225015e)) (q (w 0x14c061885900ea 0x151c38386a70d86 0x173c3f185db0a9a 0x40c328868d0ada) (w 0xbc07e87d500f2 0x17c1d0805b09e2 0xb14062888a80eb 0x1d401d40898052))))) (q (q (q (q (w 0x151c38386a70d86 0x11cc010845b08ba 0x15b42ed853f00be 0x14c32883a10faa) (w 0x3f403c868d0112 0xbcc081846f1076 0x16c01784f10052 0x840e580448043)) (q (w 0x151c02f845b08e6 0x19442b685db0a7e 0x1b0c35387070d1a 0xe8407e87d500f2) (w 0xbcc081846f1076 0x16c278802f0052 0x1dc016402180a6 0x21c291852b0906))) (q (q (w 0x1d7a000c00110ae 0x21642918561024a 0x255c107822b0c66 0x6fc0e1852b04b2) (w 0x151c2a685a70002 0x173c22e845b02d2 0x21b4044879b0bb6 0x1d2c34686510ada)) (q (w 0x2f436186a70e0e 0x11bc41d80530042 0x1f54081802905e6 0x13c4017801701fa) (w 0xafa000c3a100b6 0x73412c876d102a 0x1232010c74d037e 0x23c40a81bb057e)))) (q (q (q (w 0x8414d88570eda 0x1d2c3a686510ed2 0x482016c02f0206 0x115c2ab813d031e) (w 0x50c22581e912ee 0xb0c00b84f1056e 0x70c0ea403b8052 0xb1c22b852b10f2)) (q (w 0x148c01d874f0906 0xf7400980bf0186 0x22401688ab0146 0x13c407e87d50052) (w 0x176c2a380010742 0x173c2f787e30b4e 0xb602d801705c6 0x40c01480490ca1))) (q (q (w 0x216401d404580b6 0x185424188ab0026 0x92435e86c50d86 0x15342d385ef005a) (w 0xbcc17185db0b9e 0x13c407e87d50496 0xc4404480010742 0x16c0178029008a)) (q (w 0x14ac24180f0805b 0x30c009845f0a46 0x222c43b83ad05c2 0xb413382bb007a) (w 0x176c2a685d50112 0x114188850b07ce 0xe8407e87d50052 0x1a9a016c4f100b6)))))) (q (q (q (q (q (w 0x1c1a01dc10f03d2 0xb401ec25b1156 0x173c2d385ef0076 0x142c022831107ce) (w 0x13c407e87d50052 0x1a32016c3a100b6 0x19e4340863d019a 0x21e40e580b28093)) (q (w 0x2fc06180070aa6 0x22ac05183dd0026 0x1db2003c1110052 0x1da4010829b0c32) (w 0x92c00386c30e9a 0x12404480230262 0x176c2a380110206 0xf9c2e787e30b4e))) (q (q (w 0x3f43ea80290622 0xf4017850b0742 0xc441f385cf0b4e 0x440248045005a) (w 0x1f5408180290a16 0x16c278801701fa 0x792010c0010742 0x186412c8675037e)) (q (w 0x50c4bb813d057e 0x8433586710cb6 0x13c400b810101fa 0x23da010c00100b6) (w 0xca40fc84a10562 0x46c08a895709ea 0x12244bb844f05da 0xb601784f1090a)))) (q (q (q (w 0xe42188023000d 0xa8429388790bd6 0x22ac02380bf0186 0x19c4161832f064a) (w 0x92c38487690d8a 0x841ff80010202 0x176c2a385d50112 0x174c3c687e30b4e)) (q (w 0xf9c2e785ef0076 0x40c02480450622 0x13c407e87d50022 0x16c017850b0742) (w 0x17443ff802d0052 0x124022831107ce 0xa4179850b0022 0x3f43ea81010206))) (q (q (w 0xe8402d84f1002e 0x25da000c021083a 0x12a432240078286 0x51c1d4800109e2) (w 0x13c41d0800713f2 0x1c40a8618800f 0x1e08184f1056e 0xcca010c1550f49)) (q (w 0x121c18483a10faa 0x9644fc823702b6 0xa9a011c00109e2 0xb61f386d30612) (w 0xe61d485cb0c95 0x31c1e282890c79 0x14e401c82050742 0x27e4000802d0bb6))))) (q (q (q (q (w 0xb61d084f10faa 0x19f432f81cd03c9 0x40401686b10dc6 0x8c09082330206) (w 0xadc017802114ca 0x28dc20e820f000e 0x2242010c4f104b2 0x8440a843302aa)) (q (w 0xbc2788259146e 0x14542ca4021800e 0x121c18480238002 0x8415b879502b2) (w 0xb630986608043 0x112443e8963091e 0x18d42fa845102e2 0x85c18f8a330a72))) (q (q (w 0x258c016403b8022 0x269423d402d8022 0x112443e803b091e 0x18d42fa883f02e2) (w 0xc7c1af8a330a72 0xc8c16e8011042e 0xec00885fb08a2 0x8643ab870d0d5a)) (q (w 0xee371876d08de 0x96012835d0161 0x139c3a080010ef1 0x13b43a0403d89da) (w 0x4401e86e0808b 0x11e1d38690807b 0x12604781cd0365 0x16541da830d0b31)))) (q (q (q (w 0x15243ee830b088a 0x16e12784d080a7 0x134202fc309029d 0x534108852b026a) (w 0x143c3118a2b0f1a 0x32c01e87530d56 0xf1c44a40758df2 0x254c27d40778ef2)) (q (w 0x1dc3b883c707a2 0xf43b58a210c4a 0x1a4410e80bb0ef2 0x69a03bc7790dc2) (w 0x75c0bc407983e6 0x10341f940878eee 0x11942248819025e 0x1dc2045c76b089e))) (q (q (w 0xdc42440af8912 0x65451540b3860e 0x2d64b1821f063e 0x165205ec4331429) (w 0x112062c03d0176 0x1de43ed86e10b2e 0x2ec01e8a210b06 0x1c7c15c8302808b)) (q (w 0x152c2fa81df0896 0x139c02240cd807a 0x12cc148877081cf 0x141c32a8a5b097a) (w 0x10c079815d007e 0x46c0c5806d00ca 0x3d4007403f8eaa 0x6f401f888d0302))))))) (q (q (q (q (q (q (w 0x1d0201fc1230252 0x141c272844f019a 0x1dac1d9888d097e 0x27c0a2800e8087) (w 0x48c01f80430252 0x3141848a210b9e 0xecc51481bf041e 0x18bc073882d088a)) (q (w 0xfe02280bb007a 0xfc36385f102f1 0xf431780e7105a 0x39c41680870176) (w 0xf405d8a290c5e 0x4ac0948066807f 0x16a022c7770087 0x4f4045405b88ee))) (q (q (w 0x16c3b884870912 0x1e3437080750aaa 0xc242a585f50a1e 0x1b1c0e482510496) (w 0x139c01e8a210b06 0xfc06280bb008a 0xbd418040458eee 0x16e15c830904ee)) (q (w 0x1dac3b1844b0826 0x1794243813f089e 0x2ec2a585f50a1e 0x1960628309007a) (w 0x1c7c18182b90209 0x19e3b8830f08ea 0x2ec2a585f500ca 0x1960628309007a)))) (q (q (q (w 0x19420e8477015d 0xfc0628309008a 0x17d402d8104808b 0x113c01e80bb0a96) (w 0x104c0628309090e 0x4fc2448763083a 0xf405d850f0bca 0x111202dc0c50612)) (q (w 0x57c18b811312be 0x28842c1839b02ca 0x724469879e80cb 0x28842c180430d8e) (w 0x16c3bb80650caa 0x31401f80450ef2 0x1c2c3a9803d0176 0x17d401f80670d56))) (q (q (w 0xc2401e80bb0a96 0x40c32a403f818a 0x1da021c03f0df2 0x1e5412c82bf0466) (w 0x27cc243815903c6 0x13c402183190ee2 0x1be406283090eaa 0x11c3a04043807e)) (q (w 0xc0c15c84e50212 0xc3c18c871f0caa 0x6c27387710dc2 0x14ec2e180430ef2) (w 0x31418480bb007a 0x1b9a021c03f0df2 0x223411a8259037e 0x1ddc05d803d08ca))))) (q (q (q (q (w 0x122420e84870086 0x314184803f0df2 0x4244c58504808b 0x1ddc01f86f9007a) (w 0x296c02287790086 0x31438f830f0ee2 0xc3c3b88489027a 0x11606283090e3e)) (q (w 0x1cc402480ff0ce5 0x1dc441787630526 0xc1413b84c30912 0x2ec28785e50aca) (w 0xbc3638309007a 0x10c3bb803f0df2 0x122201ec045018a 0x195418c8771054e))) (q (q (w 0xc240218045007a 0x1844244403d818a 0x32c2648a2a807f 0x433440438496) (w 0x139c27680458cee 0xf2023c0110cbe 0x8742f3405b89d2 0x19e275803c80cb)) (q (w 0xbc51b805912ed 0xed41db880680b3 0x1d60ba887c80db 0x147c33a801b0ce1) (w 0x1de28a86770a36 0x69a043c51f0d89 0x147c39f408b83e2 0x1cfc3df8812815f)))) (q (q (q (w 0x23c36240bb8d8a 0xc4415740c58ce2 0x27d41f240cd84fe 0x1efc1b440e78966) (w 0x147c1a140c5818a 0x3c63f9854281db 0x1d9a082c5151011 0x145438741118a2a)) (q (w 0x1d6a098c0cb0036 0x145432c41358a2a 0x8b411581048273 0x1dc065414d8196) (w 0xbc28a86ca80ef 0x12741c4414f8196 0x55e28d86e282a7 0x1a520adc5150dc9))) (q (q (w 0x8d41e1415d8a2a 0x58e08080ca82bf 0x57e065823902bd 0x1e420b2c4e30079) (w 0x1b7a0a0c0cb0282 0x147c34741698a3e 0x5e628f8a4082e3 0x2ba0c1c51f0ec1)) (q (w 0x81c0c5c0c709ca 0x5d42fc85630ae6 0x3f40b88165011e 0x7c40bc418f8196) (w 0x64e28a87448323 0x4120cac8130e89 0x65e06581f503e2 0x64606581f50321)))))) (q (q (q (q (q (w 0x9d408180390659 0x7bc0d18507049a 0x121c15b8259005e 0x50424289330882) (w 0xe6065883509ca 0x50401c816303f1 0x32c41a8259005e 0x17d4161844a8073)) (q (w 0xeac1828567053a 0xf424083d304c6 0x138c3c884e502ae 0x6fc017882309ce) (w 0xe412c844f01da 0x263201cc8350196 0x3f4065414183e2 0x1f7441d83e2833f))) (q (q (w 0x81c17285770606 0x62c1d9836d06ca 0x5c426a850709ca 0x40c502811d033e) (w 0x78c271803d02ea 0x6c043811b0a9e 0x68e065802f0072 0x17e404283bb0955)) (q (w 0x15dc2ba85c70aca 0x62c2728207015e 0x67c0b8818f0376 0x40403b8a05037e) (w 0xe400d808702ea 0xf40d180cb005e 0xe400d816909c6 0x18c07b40af8196)))) (q (q (q (w 0x22c14383710106 0xe425f80cb033e 0x1a41f0818c80c7 0x138c0a0810100c6) (w 0x153c01780af02f2 0x139c06580390036 0x18e09e87908073 0xe40af80cb106a)) (q (w 0x125425080ea8107 0xfbc0ba8575108a 0x221c07681250306 0x64410784e3007a) (w 0x8e4041801b02f2 0x62c0658039046a 0x8ec041801b02e2 0x21a041c0cb0072))) (q (q (w 0x32c01788230036 0x6c0b440838106 0x32c01c82310106 0xe4118808302ae) (w 0x20e4fc80398196 0x412043c0391479 0x96426e8783034a 0x21c0418039032e)) (q (w 0x20540a6408b8196 0x22a057c0830072 0xb6c012408b82aa 0x1e0422684490932) (w 0x1ea42fa85450c12 0x6bc2b385690ac6 0x1dc09a8131011e 0x4e407e815d02c6))))) (q (q (q (q (w 0x10740a581bf0206 0x50c0ad8175090a 0x1eec08883ef029e 0x3b42a781f103c6) (w 0x32c0458259032e 0x20c043850b0072 0x103c492849881d7 0x159c2b187a90c12)) (q (w 0x56c0ba8485083a 0x4441f7814f0286 0x153c0f881e30f76 0x22c12c819701da) (w 0x32c01780eb0376 0x6b401c8083010e 0x56c0df814f02ea 0x96401c81970286))) (q (q (w 0x20c065850b0116 0xbc4d989e481d7 0x78c3dd8039032e 0x22c2a7825903e2) (w 0x41604180870196 0x200c1d382c10049 0x173c2a385b50fc6 0x6ec04783e30bb6)) (q (w 0x1f5401086af020a 0x3ac01e84e90326 0x121c0ad80ed0612 0x65c0f1814b0286) (w 0x9642a781bf03e2 0x1dc0ae81390116 0x53c0b180fd0206 0xbc0438131026a)))) (q (q (q (w 0x8604180390196 0x5540ac808d04b1 0x8601080830196 0x2bc01781330a79) (w 0x32c010819704b2 0x8604380830072 0x22f400bc0170dc9 0x842a440258022)) (q (w 0x1de1a4803c8073 0x4ea041c49f0079 0x122c1fc40878916 0x23601082548117) (w 0xf92057c02107d1 0x12dc01e40cb8042 0x3b601084d081d7 0xd42082c0210999))) (q (q (w 0x122c1aa41118916 0x4ce1a5803c8263 0x13ea09ac02109e9 0x8427b41398042) (w 0x50624584ee8277 0x216a0a6c48b0319 0x84157414f8042 0x55e010844482ab)) (q (w 0x23b20adc02110ed 0x84510415d8042 0x58e01084f282bf 0x143a0b4c0211465) (w 0x8429d41718042 0x60e010854a82f3 0x18e20c5c0210b65 0x84511418d8042)))))))) (q (q (q (q (q (q (w 0x6462458392831f 0x16520c9c021039d 0x842d841978042 0x68e01085cc833f) (w 0x189a0d7c0210665 0x8431741bd8042 0x72e01086668387 0xf5a0e7c02107a9)) (q (w 0x122c0d541d58042 0x79601086568357 0x14320f8c48b04ad 0x844d341f38916) (w 0x84601086d283f3 0x268210cc0210dcd 0x8402842238042 0xe010800280a3))) (q (q (w 0x2520a8c48b02a1 0x5bc01e40958042 0x896010824282df 0x28a2113c02105f9) (w 0x842ac422b8042 0x84245862c845b 0x8de01083ae8463 0x10e211cc0210715)) (q (w 0x841b3423f8042 0x77e01081de8483 0xf2121c02107bd 0x122c1a9424988f2) (w 0x15e0108056849b 0x1572127c3810079 0x840b042518042 0x1a6245806882c3)))) (q (q (q (w 0x79a12ac0211455 0x842a841e78042 0xf6038803c84af 0x14a038c0210af5) (w 0x8414440538042 0xb6010802c84cf 0x2d213cc0210d71 0x8406640b58042)) (q (w 0x39e01080e6819b 0x1b7a010c0210189 0xe5c0a940c588b2 0x7b44008285013a) (w 0x54e2b28170813b 0x29c005801f0515 0x27ac00089ec8017 0x91612285b6850b))) (q (q (w 0x1b2a144c1151095 0x1dba145c6bb0002 0x1892148c73d0002 0x2c4e6429b82be) (w 0x952005c2ff01b2 0x57c30b429d838e 0xa9e0a981b4854b 0x816063821d0409)) (q (w 0x176a068c0d101ed 0xeaa06bc0cb01ae 0xdc007421d82a6 0x2140a981b2855f) (w 0x54e122803301ee 0x26c32f8175054d 0x71c07a8245010a 0x3c005824b02a6))))) (q (q (q (q (w 0x1ac2050c0a1025a 0x12ea07ac01109ce 0x77c35b41538066 0x45c09788a50563) (w 0xaee3618009089e 0xaec0dd83bb044d 0x1aec33d8011018e 0x9a40c142bb8d62)) (q (w 0xa438c871b04d3 0x77c3c984488583 0xba2162c1830bea 0x17400c87cf04b2) (w 0x2142f987f706ae 0xcc28180f703d2 0x50436a86db05f2 0x7a600881590292))) (q (q (w 0x1cd42f987f706ad 0xb0c000844b0ece 0x17cc3fb869e858f 0x1c9439d83ef0892) (w 0x21e422782c5058e 0x7a4273820d0016 0xba20f4c44f058a 0xb1600c87cf0a7a)) (q (w 0x24017896d12ed 0x85c247813a858f 0x1d9c16386f310fa 0x17d422483ef05f2) (w 0xb140af81830c4a 0xcc1d882710222 0x11b44298469001a 0x7a427684e50292)))) (q (q (q (w 0xb041698159089e 0x165c39e41e9889e 0x7a427682910ede 0x21e41ab42c589ce) (w 0x9c408842db8e7a 0x139423688530762 0xb7e019800d02b2 0x524019805d05b6)) (q (w 0x4401c85bd02b2 0x1f3c36142db8dba 0xb1c37a887d02ea 0xcc27284690ede) (w 0xb6c36e81590292 0x113c160875f058a 0x1bd2163c1e905a6 0x31c0e3868d01fa))) (q (q (w 0x1b0c337822d0bf2 0x54404287cf0136 0x15ac16d82c70e7a 0x34019801102d2) (w 0xb140a486dd0012 0x113c16081e90ebe 0x1b0a0f4c2d302b2 0xb0607b87cf0142)) (q (w 0x69a162c03303d2 0x3dc2f080b70172 0xb14095814d11be 0xcc00681e90812) (w 0x2de27384fd0a06 0xc44103857107c5 0x1a3412880c70776 0x4439e80fd0206)))))) (q (q (q (q (w 0x4ac37a86c302ea 0x113c27386dd016e 0x50205bc71b03d2 0x3ca05bc0b7028e) (w 0x96437a407b80f6 0x1e3408281bf0392 0x1ec2b781350c56 0x78c3b6841d0946)) (q (w 0x4b400780bd12ee 0xbc409586c3024a 0x11b442984690ede 0x524273820d0412) (w 0x564227873d016e 0x6fc4ca40b783d2 0x14e41d582010173 0x125c30682518ad6))) (q (q (w 0x5d43b780bd0eda 0xb1416086f4858b 0xec409583310d86 0x11b4234803305be) (w 0x13b427281490dba 0x7a41698159016e 0x1b8c03a86c8816f 0xa96152810480eb)) (q (w 0x85c0af86250275 0xa943e3824b0876 0x1d63e380750946 0x1dec0ba894f02d1) (w 0x1f1c03a86e50d96 0x5d4128816880eb 0x1b9436586fd0022 0x6fc4ca86fa8497)))) (q (q (q (w 0x5d41d584970402 0x41405c813a84a3 0x149436486b30173 0x1e34422862504a2) (w 0x5c40af856b0a72 0x189405c425182d2 0x5c40af84a30f1a 0x2e612886e30d9a)) (q (w 0x96433e820f0935 0x6417486e301fa 0x1d412580b90022 0xcc405e8977083a) (w 0x11a416f83b10256 0xb4c227814108da 0x1d60ac803303d2 0x9640f780c101ed))) (q (q (w 0x1b4436a86cd03be 0x54c10e82ba8173 0xb4c12c81bf0342 0x1d4280850309ca) (w 0x77c37440c18022 0x2e400880c10dda 0x2dc227840911be 0x140c2728033001a)) (q (w 0x2e60f4812b00ea 0x1aec2b581c90755 0x3060ef81690e86 0x872040c08101e5) (w 0x54e06086b713c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(1,129361814882671981649944602),(2,50032141623325),(3,1085473625618751579),(5,1761467),(8,516155),(11,1135009366786170938),(12,14429921343),(13,139104932995265),(16,594277112029469017184349847639),(17,8389353552),(18,1135026965348532287),(20,639039),(21,562165579976300144974562315531499812175906),(22,170161124192880507379636556270046649131042),(23,1581239),(26,1035945575932190859),(28,3506238),(29,74960263567918360487796791),(30,968387731620257906),(31,132505111486646),(33,4464639044722836881468),(34,1135026963065856024),(35,10201063448),(36,11437526309087750840345),(37,981902929220288647),(38,1121530463808970936),(39,12953518253),(40,1117024664419754118),(41,15052993574142812373054),(43,1135020366265188414),(44,9298276038363923882136),(45,1794162),(46,14362820694),(47,13892198471),(49,139104395731113),(50,37783396492987538264776733),(51,1532018),(52,837769598262763635),(54,14315123812294747291714),(56,4612194975767178231867),(58,9298226479523481870451),(59,120410953375858),(60,75264635128894884081246356),(61,66497856869814173953056908),(64,66498779238556251163148428),(65,1099002567986659442),(67,1135043461982617715),(68,409871550783922187),(69,1859699),(70,1441187619047669808),(74,1117019163707261062),(76,3394592767814343778329),(78,1121514517198987417),(80,8523364118994543452215),(81,12322906976431257542670),(86,1080949132585992285),(87,2883664),(89,14631428294),(90,67959316865511071794822345626707361826),(91,130305953259626),(92,8744684534725476245568),(93,4868318101745410022139356793929753),(94,138555177181415),(96,41210489885270923026341428537988726843),(98,8855301948774091194429),(101,2883676),(102,463918595676749841),(104,10537320587),(107,50581561892890),(112,927844335696650318),(113,596751783588179122272370131030),(115,1585386926072004721),(116,9298194954321929101383),(117,139104933027954),(118,206716307046456),(119,132498466873425),(120,2547993),(122,139100435243062),(130,1693419988130267192),(134,14698070155),(136,963886882650996851),(137,14905419600110310195234),(152,981902380672106611),(153,118211661160562),(154,1711436585663037532),(155,1612345298024603689),(156,1711436585126035516),(157,1711436585663037500),(159,136905372786896),(160,138553096355955),(166,837769598262722675),(167,1693419988063002680),(168,569518312461471699435135221875),(169,41210489944712294677777162796546900027),(170,47834125090838),(171,753726),(173,43985767317574),(174,414378999843176470),(175,3383358),(176,981897978934591550),(177,66528238616632),(178,2072690),(180,3539006),(182,9335137994165448188104),(183,8338887703498350567538),(184,3440702),(188,3407934),(189,1010270902270517682980094640178),(190,13893214406),(191,8412557571909225906311),(193,3473470),(195,102816686727318),(196,13577366650333239771216),(197,3948017612972844769342),(198,4243215057748434214974),(199,3383355),(200,9187460451637516640371),(201,1441187618846318617),(202,5111706999458292946204020798054425),(203,655422),(204,12953493683),(205,139103656788031),(206,626472924403031012219519860928),(207,517972787932479550),(209,522480785270915134),(213,58657297095320336191035856249969918015),(215,6174670910),(216,100615851303050),(219,1116991675178483832),(221,14362787926),(222,32989308665882),(225,35738289143856),(229,1441187618577784849),(231,517964540790104086),(232,94908720547991817959211067),(233,12349530250),(234,12987642848257789526103),(236,12282183827),(237,75264524642109967430238414),(238,12282183815),(239,486447589735653438),(241,15906275496),(242,517946946456313882),(243,544999330747441177),(244,130307564617843),(245,6862895922688219889713),(248,74962256293718162583183475),(249,4665486585323319638737845700706419),(251,1116998273120780440),(252,50033282474013),(253,1116994424628682904),(254,1116998272919207993),(256,172627352576050),(257,114856808282398596600119356),(258,1414199008578461725),(259,172627285393434),(264,1585405621930934416),(268,66527433310264),(269,1441220604597854264),(270,517948045967949879),(271,123617277192009961460531234),(272,102265117949968),(273,14020088505352482938909),(274,571996609764109536384212213782),(275,4243165518152533000218),(276,2515266397298923014271456770277404),(277,35738289111088),(278,63225878470682),(279,13577366650333239451665),(280,539798077787366040311618289719),(283,1441187618846343197),(284,517963990765797398),(286,1139547611097399374),(287,463918595677077526),(288,58830449360958),(289,47833453936662),(290,12885418039),(291,118209782366271),(292,9187564043223428407410),(294,9187460449436949430387),(295,9187496482082192269426),(297,1441187619047702576),(298,35738289143864),(299,15054128499942016802882),(305,15637995702),(306,8560329705974331482318),(307,5302108177),(308,517973337956999230),(311,9298280541962477576307),(313,9335174029561080512725),(316,50033148280861),(318,106392556324398745244098624),(320,120410953146502),(321,1012665177679242374300435759121),(322,1135026965751185471),(323,626472922631931891616528400535),(324,138554639851689),(325,1135026965079121974),(326,1121523315976560841),(327,132505044328583),(328,138553095700543),(330,1135026961186938955),(332,9298276038363789492392),(333,3121214),(334,292768064666525721),(339,34088551858198),(340,9150512907648506642489),(341,4612194984014522048541),(342,1932092074401251350),(343,13624295558),(344,62266394811443822509670454),(345,193521630543889),(346,76473745650164369345388712),(347,1974501),(349,39382801440605726436263496111522471990),(350,1612351895698735207),(351,1026926830597660840),(356,23623245903),(359,15369437304),(364,1504253408134668358),(372,105565600006207),(375,125358755668103),(380,1035930176594927674),(398,6863008549519725232191),(399,4612208498113751007292),(400,1026937277300465809),(403,68723839295536),(405,125356607963308),(413,1080983771161509969),(415,14429937847),(416,15201202598604196814873),(418,2515266406971510306941989988876316),(427,103367400792108542871592982),(433,15503343754),(438,125359158403281),(441,13960339595),(442,12765664862996902658067),(444,188022327492678),(445,188022327492630),(446,188022327394326),(447,1540278906820018198),(454,1693422187489157176),(456,1026940026482163865),(458,1080985420496978064),(460,1121521666105114777),(463,837755298839748666),(465,1558296054712647754),(467,1558295503815794717),(469,1396179110363332663),(480,15052993575241854238749),(484,7583948862),(485,8523364152535823220838),(486,136904768422005),(487,14631403723),(488,68724845953053),(492,193521630543951),(496,12013715603),(497,23623073872),(501,544997684231520312),(504,8043645190834743615543),(506,13209463093723405287527),(507,1884387),(514,127008962691278),(520,1035927977571672118),(524,463918595744194582),(531,1612355193965133865),(533,12765561280206010277917),(541,9150449853955188408377),(543,1135026965750218814),(560,508963388580683798),(563,1121528812595183789),(564,138554573168812),(565,16108069068),(566,138554371711148),(575,19940793260981850140194676532354359330),(582,118210453536831),(584,8389115933),(601,23623245841),(602,544997681681383480),(604,12885655614),(608,10336018567),(610,563016481592819768),(613,4464621029225755238425),(620,1067478470241149130),(623,1121523865060548665),(639,9150666030035837517881),(644,1040456872678252694),(648,1135026966689980494),(649,1135009371148263485),(651,120410416349248),(652,8855473096552094556231),(654,1080977173152145472),(656,1080966170586767418),(657,14351864145614343323654),(658,9150404784419448447030),(660,927827291252809756),(664,15089887040847405711394),(666,1121521664494370988),(667,2810167),(668,3547451),(670,76171219002299195661418678),(672,3186967),(685,103375628089504463476916294),(687,8486484176286797348998),(690,3449143),(693,3547447),(695,1134992875118633051),(697,3416379),(702,3187015),(707,37783396492972694857809976),(708,12282159242),(709,103375185313601849316196424),(710,3547457),(713,14942313105852063088706),(715,8389353534),(716,15052993570294320398402),(717,9297807599673260122161),(719,4612194984016132833342),(720,18777373889420711876228171802628988962),(723,3383631),(725,3481935),(727,3187027),(730,3383639),(732,7600761205132020990015),(734,3514711),(736,1139547061341700269),(739,3514715),(748,7084369463005371957271),(752,963870386017198219),(753,968375087236817043),(754,3449191),(758,6174548030),(760,35737819283481),(762,3481963),(768,119857035821084),(771,3383667),(772,3416435),(780,1121521664494362792),(781,14429642890),(784,123616539322239865447612450),(788,8120827966),(792,16175136877),(795,563012083009732667),(807,927840490828922958),(834,111833681617250121631350834),(847,103371644061172647355605014),(888,864790096045736000),(932,1035926881885814886),(958,1504246261309063238),(962,13893189833),(963,3383655),(964,235851083202582),(965,113813212446865),(966,3449209),(968,139104396050625),(970,1121521664494346412),(980,3481959),(981,15503679638),(983,139102181253292),(985,100615380738099),(986,74962256293719262832951494),(989,136905372827879),(991,1080983767806247005),(993,1035945575932444844),(994,1558330689396105298),(995,102266795728959),(997,9187527987483609186358),(998,8043712770668483002454),(999,14429905050),(1000,1396182409300860978),(1001,1693419988129865753),(1002,138553096110173),(1005,1441220604597854256),(1006,3514721),(1008,16174096465),(1009,3383643),(1014,10537361542),(1019,3449175),(1022,2892119),(1023,3416445),(1025,1540278906819895321),(1027,14315123807345938333762),(1028,1135006073687965820),(1030,12550627462),(1031,12550586507),(1033,34760011924705551545983001),(1042,2941271),(1045,1134992872366907451),(1051,16711983288),(1053,131955220938833),(1055,3481969),(1056,131955691233424),(1058,3449203),(1060,119860660584586),(1062,309521584070495362819591184401),(1063,9150454357005060964520),(1065,138554371571884),(1072,114363102060679),(1074,1035945575932575878),(1075,1116976274834137143),(1077,9298028310144627318940),(1084,1261591),(1085,8043325401174595018807),(1087,1035930181091541126),(1089,981851245260513335),(1090,13651108582383788974135),(1098,14020088508102268911676),(1101,8486470663288824971398),(1104,14698340502),(1106,127008023109834),(1108,7084252354570109820987),(1109,12322906976431257542726),(1114,14698070163),(1115,13577366650333239771215),(1118,981886985562701887),(1127,562999986703908926),(1129,11806479192865823457309),(1131,13356005721448725102666),(1135,127008895303826),(1137,1040449725517127830),(1141,1657386792527913033),(1146,1116992773347090489),(1157,8560329705974331457736),(1158,1121530463808970968),(1159,1540294300586926102),(1161,75264524642109967228846280),(1164,1040450275608510671),(1169,12618090917005437362255),(1171,118761685926041),(1173,3210093795282921119769),(1175,1121523315976626377),(1182,1121521666105204940),(1185,1139547610493149365),(1188,127008761233513),(1194,1441187619047702584),(1201,123616834470152191827386402),(1205,16174932169),(1206,128108541165702),(1207,12550553734),(1208,9187564043226314367183),(1209,13208954238649336914018),(1211,138554640236716),(1214,1121528813870317752),(1217,2535548816574497813508442351271970),(1220,1540294300586926150),(1227,15906463930),(1229,100066094661648),(1230,819754099772031030),(1231,1135007167762907190),(1233,13651153631026661310546),(1236,10336018579),(1237,14698094739),(1241,14497276039),(1249,12550611091),(1251,15053106169082238533698),(1258,12282118282),(1260,1040450275608486038),(1261,105563384447004),(1263,10403070086),(1273,136905372598441),(1278,13355951674954527555633),(1282,139101174431917),(1286,12550586502),(1289,10537320595),(1293,1950121864529903671),(1302,1558295504352665629),(1303,74960116241692341310070841),(1309,869262905857409130),(1314,981883686357368922),(1317,1135020366264770638),(1319,1135039057962598493),(1329,981886983817895994),(1330,138554640228521),(1333,1080949682140225564),(1335,131954684067921),(1338,8117553800061904306330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68636881df0da9 0x113c05c87c702a6 0x4ac03a84e5016e 0x24f413240b983d2) (w 0x2e4219813f121a 0x7a4045840908c6 0x6d205cc07509fa 0x1aea0a9c17510f2)) (q (w 0x15ac0a981ef8562 0xba20a9c1a102d2 0x102409581530a6a 0xcc05b81e9089e) (w 0x1d428184e502b2 0x1c4c06086ec82a7 0x1adc15483aa8183 0x7ba060c0c103be))) (q (q (w 0x30412c81bf0756 0x3060d081690ad6 0xa5c060848d05d1 0x9ac0a987b50256) (w 0x113c20480b908d6 0x2405b81e90116 0x1d603a850309ca 0x1d205cc7dd0421)) (q (w 0x18407b4075828e 0x82410581f7034e 0x9c404389c3041a 0x4b4007812b017a) (w 0x7a44bb843503c6 0x524273885308d2 0xa52060c15900ea 0x139c08280e10946)))) (q (q (q (w 0x77c3a140e189da 0x112c070872102a7 0x5c40c1878d0bea 0x113c0608259037e) (w 0x107405e84ed016e 0x139c23481e912ee 0x56403a81490412 0x1d0c3c6838c816f)) (q (w 0x23c0e785d30e8a 0x11c3ea81d5037e 0x40408181bb04b2 0x2dc005828b050a) (w 0x78c096800f00f6 0x2f44bb812b086a 0x11b4429846905e2 0x139c10684ed0412))) (q (q (w 0x5640f480750292 0x4400b86d4808f 0x10ac29483a2802f 0x48c095829880eb) (w 0x1ee0ac816508d2 0x185c4bb841d01d9 0x5c0ac846902be 0x11c033805b02ca)) (q (w 0x30615886c2816f 0x38615481df0de9 0x6860d081df03a1 0x68436e856f00e9) (w 0x69411980830662 0x25b40f184170332 0x11a42278977027a 0x83c0ac81490012))))) (q (q (q (q (w 0xe42e381690a72 0x19c02d8165002e 0x7240708259008e 0x59400b844f0182) (w 0x6fc03d806700b6 0x1aea03ac047016e 0x2dc03d80751106 0x1db203ac04700b6)) (q (w 0x113c03a872102a6 0x19c02d8165002e 0xfdc1274075808e 0x2f403a407b8492) (w 0x11c0b2815908d2 0x1ec0a48009025e 0xbb403389f303c6 0x594234807510a6))) (q (q (w 0x11e023805b02b2 0x214c18d82e70605 0x1d0a03ac04702b2 0x1fc2b280790fa2) (w 0x24ac10086690aea 0x1bb435d821502ea 0x1a4a03cc6d50d0e 0x262203dc6e303f2)) (q (w 0x1fe1dd80cb0ffa 0x5d43e885371311 0x1fc33e867b0cfe 0x8c203dc33d00f6) (w 0x262415d85bf1436 0x8f40268399037e 0x534040807900f6 0x229409588df00ba)))) (q (q (q (w 0x140c272816505e6 0x3423184fd0a02 0x102426c80310066 0x265c18382770612) (w 0x11c1b984810f22 0x56403a84e70292 0x1a340cf868a80f3 0x3c4058407b84f2)) (q (w 0x1b0c337807f8366 0x1b0403f866c8163 0x7f404280b1033e 0xdc41b5807d0712) (w 0x204079832b00e6 0x1cf40cf87cc80e7 0xddc0ce807300f6 0x9dc3c8807910ca))) (q (q (w 0xc1c26c83090902 0x24019803106e6 0x14042318149132e 0x139c0b284e50a06) (w 0xa40ac840900ea 0x1eba018c04705e6 0xc4235846905da 0xaf2018c159008e)) (q (w 0x1f4443d4073883e 0x4ac35d81750756 0x1cfc39e80730e76 0x60c3d481690ad6) (w 0x1b5400881650e86 0x592039c4e509ce 0x139c36a8011043a 0x854300407589ca)))))) (q (q (q (q (q (w 0x83c12c86ed07e2 0x5a429c81750402 0x6fc27386d50022 0x193203cc4e502ca) (w 0x1e403a407b81fe 0x64c4b1817a80eb 0x7b43348011011a 0x1a1425084db037e)) (q (w 0x1b5439b86a109e2 0xbc37684c709ce 0x139439e816507de 0x17d44fe808c80f3) (w 0xd1203ec0110306 0x65c16e83590782 0x29140a585310bda 0x136c25081a30246))) (q (q (w 0x1e40b9807d037e 0x107421184211286 0x1cdc350870109e2 0xbc37680730e7e) (w 0x1cf41f780750d76 0x5e4304818f0b06 0x139c36a801102ca 0x45c15a407389ca)) (q (w 0x1ea403982bc80f3 0x4439e81650306 0x1ce27284e70daa 0x1cec03a812b0d75) (w 0x1682039c4e500e6 0xecc0ab4075862a 0xc3c0ad407d8a0e 0xa436e86df0586)))) (q (q (q (w 0xf24368407f8022 0x99c32040818dbe 0x3d4276828a8163 0x1aea05bc0110d62) (w 0x1b12060c3bb09ca 0x30436540e18792 0x19ec05b849102ae 0x1961e380648183)) (q (w 0x3c648787f702e1 0x3ce36481fd0989 0x166410986210455 0x129425380430992) (w 0x45e2e780ae8087 0x1ac4365821704a9 0x16143ff813a825f 0x5360e08228827b))) (q (q (w 0x6a400d884f1409 0x65a08ac1150236 0x30c1ba41538612 0x65c18c899a8187) (w 0x56617980290182 0x10cc3e5841112e5 0x1adc0ac86c50912 0x54e0b885e502a6)) (q (w 0xc4432080fb0181 0x68a0a9c153032e 0x162a0acc33506be 0x13b4358415b867a) (w 0x3d414541738022 0x5dc064820681eb 0xa7c03685410122 0x6ec0788989002a))))) (q (q (q (q (w 0x1af40fe81d70722 0x1fdc0cb86bf0d6a 0x1b240bc857302e2 0x165c36584e70d62) (w 0x1aec07a815702a6 0xa8c02140158d66 0x1acc00a821902c6 0x65c35a86970d7a)) (q (w 0x139c35886c9076e 0x55c0a985970d96 0x30407e86bb01ea 0x8641518344802b) (w 0x1af407981fd029e 0x1e3406080e50d6a 0x55c0cb82dd02e2 0x3e406040438d92))) (q (q (w 0x24407e80428123 0x541d080c102a6 0xe7200ac01502e6 0x4435880f90016) (w 0x54138826b0182 0x24620e81888087 0x114420e83cd0275 0x1ffc2ea883f116e)) (q (w 0x3ec05840c98ba2 0x10c35f82ef0d6e 0xe0c18240b18182 0x99c18486b701ee) (w 0x10c07d8641032e 0x10e06080b10fda 0x30402180f90739 0x5600a827104d6)))) (q (q (q (w 0x1b44321884d0cbd 0x10e37186e50cfa 0x5c2058c0e10d6d 0x22c13240c1908a) (w 0x3963ee80ca81c3 0x2552079c33d1005 0xab401c40f58392 0x212413b8242829f)) (q (w 0x214179802909da 0x6ec06c80f7001a 0x4b44b741538256 0x204c0d5415382a6) (w 0x101414580450c32 0x3f405787d5032e 0x6ec092883b09da 0x54c0808103005e))) (q (q (w 0x3b40e7874282c7 0x2e43ea81bf0c3e 0xafc20e84ed04b2 0x3f408182b712ee) (w 0x1eac0428163017a 0x6ec2738153024a 0x270c00740b9805e 0x13b414240bd83fa)) (q (w 0x4140d986c882c7 0x10740b8878d0aca 0x1284043826d1216 0x61403081f7034e) (w 0x2f4042800f1386 0x4b404581630f56 0x57c2e781d480c3 0x203c2f080f901fe))))))) (q (q (q (q (q (q (w 0x1860b181bb00c2 0x20240db81c90989 0x184092899d0de2 0x2e40b181530412) (w 0xfc40d9406189ce 0x9ba043c0f10d76 0x21a05ec91303b6 0x5c42b2800f1386)) (q (w 0x1eac042814709da 0x139c0b181bb025a 0x2ba043c12b0172 0x4432180290622) (w 0x144c45486fc8173 0x58e14d889482a7 0x1b620b9c45104d1 0x1d720bbc01109da))) (q (q (w 0x5dc39c800109ce 0x1420bbc0110db2 0x5e609580518252 0x5dc0ab417b856e) (w 0x28ba0c4c3b3030b 0x25540df883702f6 0x160c0c48507041e 0x1bc4204840b031e)) (q (w 0x5dc08e811f0232 0x23ac4e3417b8db2 0x1a8c1fd8451016a 0x1bc40b381770e06) (w 0x1d4408e811f0232 0x1c43ed874d056e 0xadc3a886d90de2 0x47408c817b1012)))) (q (q (q (w 0x160c2fe8177023e 0x4643a486d9031e 0x28ba0c4c11f023a 0x15ac0d681bf09b6) (w 0x5dc378840b02d2 0x101c08f811d0232 0x4ac35f81750d7e 0x1ce20c4c1890db2)) (q (w 0x5dc0b183b900b6 0x202410b82b70ea2 0x47c08c86f102f6 0x1d340c486d9023a) (w 0x1ce20bdc4e702ef 0x5ec40483b909da 0x46408f811d02ee 0x41c3444177830a))) (q (q (w 0x102c03e417b8cd6 0x474273831d0812 0x5dc08c811f005e 0x794063868880fb) (w 0x59403e820f0476 0x1afc203879100e6 0x5dc27386d9005e 0x16c2cb873880fb)) (q (w 0x20240bb802f063a 0x47c08e811900fa 0x734032817a830b 0x1f440481bf059e) (w 0xc740c286d90d7e 0x47c0bb802f023a 0x15ac35f83ab0232 0xbc18e818502d2))))) (q (q (q (q (w 0x47c08e81190db2 0x42cb417782ee 0x5dc276873902f7 0x47408c807d1012) (w 0x13b4098407d823e 0x144c366411980ce 0x44402d411d82a6 0x51409587c28223)) (q (w 0x446088834e823f 0x1ac0078119023d 0x1bf2052c0a9014a 0x1bd437b86cd0556) (w 0x16d408b41198cfe 0x2ac430837b0612 0x29c15740ab8376 0xcc404280ab00d6))) (q (q (w 0xd3a053c0a500d6 0x26c1e782710596 0x3a04dc06b014e 0x29c04b809b05a2) (w 0xa40a7406b80d6 0x9dc198808505e6 0xc1c05283850376 0xfdc041406b80d6)) (q (w 0x25e03e82748107 0x24f204dc07d0241 0x1f41b640a580fa 0x2ae03e8398814f) (w 0x5fa08bc07d05dd 0x1f415f411f80fa 0x4c603e816c8243 0xc820a7c07d0f29)))) (q (q (q (w 0x1f4195415380fa 0x5de03e819c82db 0xa6203ec07d0a11 0xd7c23f417f8512) (w 0xc7c0b182550386 0x46c0f0811e82c7 0x97c13089a28237 0x113c3ea8134823f)) (q (w 0x121402c810709da 0x18940df8105083a 0x181c09082590c2e 0x1c3c53284a3023e) (w 0x166263806709ce 0x1c3c27680070e01 0x1e02c870d0036 0x16648c806b13b1))) (q (q (w 0x1c36780110481 0x902003c26104ba 0x914082c26104ba 0x29402c4007800e) (w 0x47e0e381b2820f 0x4d612f82611109 0x1052003c0070e0d 0x98412d81710bca)) (q (w 0x1a041e38098830b 0x3f437f870f0cc6 0x97c00584e70202 0x1c38281850133) (w 0x1b3c00881048313 0x111a082c7070312 0x17d4207877d01de 0x5c40c185e50b56)))))) (q (q (q (q (q (w 0x914130825d04b6 0x1c1c0038705020a 0x111c20e863081df 0x60c2f285f5081e) (w 0x96c077802902e2 0x1c14383826104ba 0x30409a4007800e 0x26412240c18022)) (q (w 0x1c3a04cc0110d9e 0x60c2fa88d709ce 0x1c24130825d0e0e 0x1b3a077c099000e) (w 0x1c3a060c0ef0182 0x60c2fa88d702ca 0x98412e80c10e0e 0x1e04c80070e12))) (q (q (w 0x16ec2fa844d0e0d 0x1b3c19f86ff06f2 0x98412e825b0022 0x26600386b504be) (w 0x2640c2812b0e09 0x26a003c0070d6a 0xcea04cc11b024e 0x3060ab81970776)) (q (w 0x3be02d81650049 0x23c48784e51179 0x404358865f0376 0x18c18e41058022) (w 0x41400c8259046a 0x3bc00886b1022a 0x18c3fe80b880c7 0x2f2031c02f0206)))) (q (q (q (w 0x23c06686db0116 0x16c021801901c6 0x190c372867d078e 0xbcc01786b10cbe) (w 0x18c00b80fd0052 0x13c08180110202 0x107415e86dc809f 0x4e436d844f090a)) (q (w 0x9640d2820f009a 0x1e1c027814f063a 0x16c02185d10ffe 0x19f41e383e30b9e) (w 0x1ac432183110dca 0x3f401482f3005e 0x440808063002e 0x7d4435404d8206))) (q (q (w 0x3f402d8043009a 0x1ac403180170206 0xbc01482f30022 0x82412c40438202) (w 0x10c27382890086 0x5fc0308066809b 0x53a027c00b03f6 0x48412c804f0286)) (q (w 0x40402184e7009a 0xf1c1f14043805e 0x3f433e830f0192 0x6402186df0052) (w 0x1b7410784e50dca 0x1f4a026c0110016 0x128c09d862b0f1a 0x1b74228804d0dc6))))) (q (q (q (q (w 0x1ac402186df041e 0x197c27286e5005e 0x964008800b0202 0xa84015404d8032) (w 0x132c03f80ed0dba 0x1a6435886e3039a 0x197c17981031076 0x174c3c685cf0202)) (q (w 0x22f407e839f07b2 0x13402186df0052 0xae0038011005e 0x494403827b0335) (w 0xa1c052831d05ae 0xcdc2918069070e 0x30c13b80f70662 0xb0c45580130746))) (q (q (w 0xac36e85b90146 0xf642e785a70fc6 0x40441d839f0112 0x3f4502867d0206) (w 0x6401288bd0096 0x4436f86990dae 0x10c017802905e6 0x4e0058007009a)) (q (w 0x40c41d84e50461 0x6ec021802905e6 0xbc00884e70d62 0x22da015c1010026) (w 0x20fc36e808b1292 0x5542ea86db04ee 0x40c41d80af08c2 0x10c36f802905e6)))) (q (q (q (w 0x197c047802b0dca 0x4435880130376 0x12e2768101005e 0x22c14880910835) (w 0x57439d860504ee 0x2ec07281950832 0x1143ea808f0472 0x3f441d804b0516)) (q (w 0x6ec01581030202 0xbc01482f30026 0xae03380138086 0xac009805b0049) (w 0x4c0b24025805e 0x8845314013804a 0x173c05780cb0622 0xa41d089230b6a))) (q (q (w 0x1052012c0110db6 0x1b6c2dd87a905f2 0x2284358402b8022 0x21400982450022) (w 0x1b6c13f802b06fa 0x4436a80290022 0x4340a84025804a 0x4a40f98181001e)) (q (w 0xbcc05482470032 0x91400886b10052 0x9402e40198026 0x16c00b40198032) (w 0x1ac4095801902ca 0x4600982450022 0x61c00840178016 0x105441283568033)))))))) (q (q (q (q (q (q (q (w 0x1cd4074876707de 0x601482f30002 0x9fc20a87890bd1 0x439d872507de) (w 0x139c27680670522 0x5c09580110052 0x42000c019010a 0x28340ee8129101a)) (q (w 0x600880010372 0x40098245016d 0xe2008c0570003 0x40b440138002) (w 0x1bdc0628254802f 0x3fc41d40198002 0xa600083d0804b 0xa9a015c0db03b1))) (q (q (w 0x5d406d80f7010a 0xe6000805b0dbe 0x13b401c802b0d89 0xe6000829c8057) (w 0x26a2021c00102bd 0x40ab4045815a 0x11408084b88097 0x1efc06540458002)) (q (w 0x84017810a809b 0x86022802b0e5e 0x1b1407b80bf0459 0x33c0df8018809f) (w 0x7fc00681d903a6 0x1dd2027c04f005e 0x79c3b980eb0b2e 0x19c41f080830942)))) (q (q (q (w 0x238c01e86c5008a 0xac39f804f0266 0x1ecc0de404f8002 0x1a3c06280c7046e) (w 0x1bdc0af858303fe 0x1cfc5098001005e 0x71c11b40578056 0x594102877480c3)) (q (w 0x5a429c81030042 0x160c34780610dee 0xac39f804f02be 0x11433880570d8a) (w 0x19c2010ca130002 0x1bda027c001023e 0x5a42b5804f01fa 0x84042809f0d8a))) (q (q (w 0x173c0268001008a 0x86000802b02be 0x72c0c9828300a5 0x3f432986f70be2) (w 0x1aa40af858301f6 0x1cfc02286710e9e 0x1c010871d0056 0x76436240458002)) (q (w 0x302022c0cf008a 0x84022868f0002 0x139c3ba40218056 0x1b7c015873f0b2e) (w 0x232010c0010042 0x4129402b8002 0x13e00081b2808b 0x6d2029c00112a9))))) (q (q (q (q (w 0x446740578002 0x18e00088d280c3 0x5c2034c0010989 0x40c1407f8002) (w 0x226000818a8107 0x201a046c0070b25 0x40c64091800e 0x28e0008586813f)) (q (w 0x167a056c001032d 0x40cf40b78002 0x2ee00085ec8173 0x271a05ec001035d) (w 0x431440c1800e 0x31600081c28187 0x862063c00107d5 0x424840c98002))) (q (q (w 0x38e00083c8819b 0x10fa072c0010969 0x411240e98002 0x3b6000822681d7) (w 0x8fa077c0010455 0x418f41058002 0x4560008242821b 0x95208dc00102c1)) (q (w 0x1c03a411f8002 0x486003825680eb 0x99a038c00100e1 0x413c41258002) (w 0x2d600080b4824f 0x1b2099c0071305 0x40324007800e 0x1b600080f480cb)))) (q (q (q (w 0x3c207ac00102e5 0x404040f18002 0x4d600082688103 0x4ba058c0010161) (w 0x40ac412f8002 0x12600080488273 0x267a0a7c00102c5 0x6c0bb40018002)) (q (w 0x55e017853c8037 0x1f3c168800910c9 0x2f20acc0df0256 0x5761a383b10766) (w 0x57e1d8806b01ed 0xcc181830902b9 0xbac0af415d85a2 0x1e14019815d012e))) (q (q (w 0xec20aec2d10606 0x3442083950222 0x37c0ae82d10606 0x25da088c103001b) (w 0x4440a2815d84c6 0xb44272830702b2 0x5640ae83068223 0x5760a282d109ca)) (q (w 0x23d2053c0a714e9 0x47c0df84e101fe 0x29c07d811d0232 0x1394181830902a6) (w 0x98c0ae811109da 0xb4406f830702b2 0x20a006c15d001a 0x122053c2bd0f52)))))) (q (q (q (q (q (w 0x9dc1be85bf0ad6 0x126047808b01d6 0x1b9206fc56b002d 0x37c034800b0756) (w 0x1240dd84e5039a 0x173c1644049805e 0x37e08e81e480d3 0x194201dc03b0ef5)) (q (w 0x3438d8103024a 0x4fc070805a81d7 0x4143b4875f0866 0x386396871b01c6) (w 0x45402fc05f0159 0x19bc396808f01c2 0x38601786c30202 0x41634681090ca1))) (q (q (w 0x1da405680cd0632 0x21fa088c4e50ede 0xc424284d71366 0x1394017897102ae) (w 0x45602d808b09da 0x1c6c09280cd0209 0x13943b78111022a 0x322070c0e101d6)) (q (w 0x1da4064c0ad0fc2 0x1db40e6875f018e 0xbc36181010cde 0x1db402d804901c2) (w 0x1b0c080866f01c2 0x7340644049805e 0xbc361817b1476 0x1da439e81010cde)))) (q (q (q (w 0x1a3408486510632 0x1cf402580ad0776 0x85c01c40498092 0x1aec04f86c08073) (w 0x85c051409f8d6e 0x16d418483408147 0x15f400340c782aa 0x16f44c4829f02b6)) (q (w 0x1e009804b015a 0xc342ad85af0121 0x1fdc2d582d9077e 0x1fc041804b015a) (w 0x3c434f87128123 0x27c03f808f0fee 0x32618a80ac813f 0x392070c217029d))) (q (q (w 0xea075c6e30876 0x2b2080c4ff0392 0xb5418181058612 0x426004828f0262) (w 0x14a060c8eb0181 0x4ea029c44f027a 0x25a088c4030802 0x59c0154115897a)) (q (w 0x46629086d08057 0x178a015c1c50055 0x107426f412583c2 0x85c05b810d0436) (w 0xc60188486816f 0x1eea053c41d014d 0x85c0df84a100a6 0x54365897d121a))))) (q (q (q (q (w 0x1a9c31b86ae80a7 0x2d4060410d821e 0x1641c783ca816b 0x144406540c1881a) (w 0x1dd4102868e8197 0x2f41ec81190676 0x14e400987dd0faa 0x5ec048410f802e)) (q (w 0x136073804c8123 0x190a073c3c70445 0x4c636f8a630566 0x4c3ee84e50099) (w 0x39a026c0fd0206 0xc6401440e788a2 0x1b7c37286430cfa 0x4ee06687748053))) (q (q (w 0x4ec18c80e70cb1 0x189401480ad14d6 0x40c0248043009a 0x3cc3a2402981fa) (w 0xbc01f40498cee 0x4c3ee80af0612 0x139408d40298052 0xbe07e81030052)) (q (w 0x40c01780290021 0x45426e401181fa 0x29bc0574029886e 0xbe2e7801f01f6) (w 0x6201fca1b002d 0xbe0088043005e 0x35a026c51701d1 0x33c06d882b0faa)))) (q (q (q (w 0x45c07b800f017e 0x3e434940cf8c36 0x36e07f865e81af 0x5ac321804f011e) (w 0x23e00b856b01de 0x6440528273012d 0x100c1fe8494814b 0x3bc0f5867c81d3)) (q (w 0x160c00886cd00c6 0x8c37640638086 0x1a0a079c6fd0a3a 0x17c433b40fd81f2) (w 0x1c3764115864e 0x46e2f080d0822f 0x3ae00880eb0d99 0x38c374413b8dbe))) (q (q (w 0xa4270413d8dee 0x49c0a640298156 0x11cc23880c501de 0x4d413b8453081e) (w 0x20427286d50166 0x1a6403f85e509e2 0x1b7417c86db0dae 0x10c2c186df0056)) (q (w 0x1b92055c0110d9a 0x1b7436f80ab01ea 0x21402b40ab8db6 0x8b405f805781ee) (w 0x2ce0ba80170ad6 0x2aa062c2c90dd1 0x35406f40ab8166 0x15a059c011017e))))))) (q (q (q (q (q (q (w 0x5d405980170ad6 0x5c29c820080af 0x45c0dd40b382ea 0x1034179851703e2) (w 0x22c0d4813d0dde 0x176206ac0110156 0xcf40788a2d13b6 0x3040dd85170dda)) (q (w 0x4c2e381a9051a 0x1bdc02185cf018a 0x1b34055808b01aa 0x6a409d40c58022) (w 0x28403e808081ab 0x1e2a03ec0ab018a 0x298c09883a30572 0xcf4014808101f2))) (q (q (w 0x71c03984e50cbe 0x1f40dd808f037e 0x173c06280ab0352 0x1b7c00985c70086) (w 0x85406b402981aa 0xfc0e480b310ce 0x20649780c080fb 0xbcc04080070375)) (q (w 0x5d4074808b0352 0x206206807f108a 0x1a4332800501f9 0x1a601f81c70086) (w 0x19c41268397124d 0x71c0df80690042 0x2b2034c081007e 0x1c1648671004a)))) (q (q (q (w 0x139404080690376 0x10c2e781a900e6 0x1fc422817501d2 0x1f4206803f038e) (w 0x9605580c50052 0x190a014c0f90235 0x18c11781c701b6 0x1b3436e80430bfa)) (q (w 0x9437286df0022 0x9402b8140807f 0xfe0b28025807e 0x53c02580c90265) (w 0x1b5c34c80eb098e 0x160c01580110d9a 0x1b3401281a90086 0x1b7c01f86e50022))) (q (q (w 0x5f4083402b8dba 0x21402740578526 0xbc2b5800f01a2 0x6a427f80170032) (w 0x13200cc0110042 0x39401d402f8022 0xbc08080190077 0xbe008803f0352)) (q (w 0x6409e81010075 0x4401f81a9005e 0x1bb407d827c8033 0x3ca017c0110a2e) (w 0x39c33f802f00b6 0x9402185cf0c4a 0x1bf437a86f70056 0xdca017c011007e))))) (q (q (q (q (w 0xbc01580cf020a 0x5ac022403b807e 0x3e407f811d0cb2 0xd6403a40458022) (w 0x2ec0c98803015e 0x6ec02281150cee 0xbc01581a90076 0x16f402185cf0b06)) (q (w 0x1dd43ad86af0026 0x166c08a403b807e 0x16c08780f901f6 0x1dd4017802b004a) (w 0xee01f803b0e46 0x11cc2ef83f50ebd 0x434016896301c2 0x444193807f0bca))) (q (q (w 0x86c0e08625042e 0x1a3a022c0430b06 0xe433880f9019a 0x131c017803b008a) (w 0x94015803f0032 0xb423a80ac808b 0x44419384c7021a 0xb610b80430c4a)) (q (w 0x293c00682050405 0x3e4096800f0d1e 0x14e402186250042 0x7040168671002e) (w 0x640228217023e 0xbc01d8039004a 0x1cfa022c03f0056 0x3fc41d805b0046)))) (q (q (q (w 0x7040168671008a 0xfc0128039023e 0xac01d82170032 0x26ac1b14019805e) (w 0x4140184023801a 0xee403840198032 0x1ac436286cb0d76 0x9600c80110d66)) (q (w 0x103a015c1b101ed 0x1b04208841f00be 0x179400c86c50d92 0xaa016c05100fe) (w 0x594012402b81a2 0xb4028802580b6 0x23d401186ba805b 0x1b240dd80e5000e))) (q (q (w 0x7c435986bd0d8a 0xbcc00c808b0256 0xbe016840d0022 0x59402d80010d75) (w 0x4ac00c802f0063 0x12cc320402d805a 0x1cc002867b01f6 0x1600987dd0d8a)) (q (w 0xc9c03881370169 0x14365812f08a2 0x63c03f85fd0bca 0x1b1436086c30822) (w 0x1acc35886970d7a 0x152002c0190022 0x9c08581530082 0x2740c8802b04e2)))))) (q (q (q (q (q (w 0x4a400880a9014a 0x139409180790136 0x3dc04280f0804f 0x9c02e855f006a) (w 0x9e094807309ca 0x342c488b5001d 0x9c015c141001b 0x1601680050252)) (q (w 0x92013c14502d9 0x277c3e7402f800a 0x157a01cc129007a 0xfdc1278039004e) (w 0x140178129001a 0xbcc0034005805a 0x1d2003c6bd081a 0xc9c05b8193077e))) (q (q (w 0x8c365865d00e2 0x160c00386bb00e6 0x1b1400a86c30086 0x1acc35886970d7a) (w 0x15c02e80190022 0x140958005005a 0x16002812b004a 0x21fc1b983090185)) (q (w 0x1b2400284e50212 0x3e433d40078032 0x1b2c097806503fa 0x1ac400886b3000e) (w 0x1382003c0190d92 0x8f409781bf014e 0x141798015000e 0x1b0436180110d66)))) (q (q (q (w 0x1e00c80310032 0x9600a823d00a5 0x9dc04280c706fd 0x1fb432e884901ee) (w 0x7e433d80f90052 0x28a014c6bb067a 0x139401186cb03fa 0x5402c805d0052)) (q (w 0x1ac4012812d0d92 0x4417980050d66 0x2003c0070032 0x16c0b286bb0032) (w 0x157a000c019000e 0x13940948865006e 0xb34092800e800f 0xc6c23383030136))) (q (q (w 0x14003801b071e 0xcc3e740078252 0x25200dc149002b 0x6c094855f006a) (w 0x4a400680050b82 0x4a4015401b8002 0x8f200dc0010036 0x48c0068141000e)) (q (w 0x14179801b0252 0xf400740078002 0x5bc04b400f8abe 0x3dc166896b00d6) (w 0x9c00a803510ca 0x4a41fb800d001e 0x4ac0008007000a 0x171c00140018002))))) (q (q (q (q (w 0x4008813c8007 0x400c80b0800b 0x292a006c179000f 0x20ec391807101f6) (w 0x3e000830f0232 0xa040a8806f0f9d 0x2a409480011136 0x56003812b000e)) (q (w 0x23407781370225 0x12c0c9813900ea 0x193c0a580ff0cca 0xc54189800f00f2) (w 0x1c641f780ad1076 0x1b4438d869d0e2a 0x1c0958123000a 0x1fc2f280430b06))) (q (q (w 0x34000801500ba 0xa040a8400d81c6 0x409480a90256 0x146405c8768802b) (w 0x5402e80010ec2 0x4ac003800d0042 0x3c0564007800e 0x16003800502ca)) (q (w 0x3603b81291135 0x226c19887c50f9d 0x27543f180090152 0x261dc83e30b9e) (w 0x1a3c05f8003074d 0x2441d80fb0f9e 0x5941618775042e 0x84054800d0e7e)))) (q (q (q (w 0x2443ba40038e3a 0xc02e81650a32 0x1b7c00886f70e9e 0x1c00c86c50e3a) (w 0x4ac00287690002 0xe00c80050d8a 0x199433483570cd9 0xc240238486800b)) (q (w 0x173c0018001015e 0xe27680018086 0x2003c0dd0001 0x364000400981a6) (w 0x3e2738000801b 0x2008c0670001 0x51c00040158286 0x6e4b780008033))) (q (q (w 0x2005c00b0001 0x2640004021810e 0x1b2c29284928003 0x109c10f40238822) (w 0x1d1403683ef0242 0x1a8439b873b0e7a 0x163435d87130e86 0x1ea402185cf002e)) (q (w 0x400d40178106 0xeec0764001802a 0x212400f855e804b 0x7e00580030032) (w 0x1bb2013c1030421 0x5ec3b74017802e 0x1f5407c80488053 0xa4161808900c2))))))))) (q (q (q (w 0x9c00b833d0046 0x1fdc0dd800f0196 0x1fc42280430b9e 0x44001801f0016) (w 0x8e0ee8094802f 0x9638980250d05 0x8c003800d13a9 0x742af4007802e)) (q (w 0x2c00c80f71092 0x14049801a802f 0x6ec04f80f7010a 0x5c00580130b7a) (w 0x1200cc0110006 0x3dc0428011013e 0x4c00c85bd0982 0xc00581bb002e))) (q (q (w 0xc4403d8668800b 0x3c3ea80bd01da 0xc0dd8025013e 0x7c0028009017e) (w 0x2001c0110016 0x16001800703b2 0xc002800d0001 0x540104001800e)) (w 0x880010016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  intro h23 h44 h48 h55 h59 h61 h71 h79 h80 h87 h88 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u85 := (R (R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95) u119 119)
  have u83 := (R (R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95) u119 119)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u83 (R u82 (R u65 Z859 65) 82) 83)
  have u19 := (R u83 Z917 83)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1469 u21 21) u61 61),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z504,Z1764,Z2897,Z3947⟩,⟨(R u80 (R u79 Z809 79) 80),(R (R Z2005 u111 111) u119 119),(R u125 Z3211 125),Z4083⟩,⟨Z1264,Z2200,Z3613,Z1264⟩⟩,⟨⟨Z146,Z1515,Z2653,Z3866⟩,⟨(R u79 Z551 79),(R u34 Z1802 34),Z2965,Z3997⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2044,(R u63 (R u48 Z3274 48) 63),Z4112⟩,⟨(R u82 Z1328 82),Z2276,Z3654,(R u82 Z1328 82)⟩⟩,⟨⟨Z289,Z1551,Z2697,Z3901⟩,⟨Z624,Z1860,Z3012,Z4044⟩,⟨(R u82 Z1011 82),Z2080,Z3422,Z4130⟩,⟨Z1395,(R u48 Z2342 48),Z3733,Z1395⟩⟩,⟨⟨(R u65 Z434 65),(R u34 (R u1 Z1669 1) 34),Z2778,Z3925⟩,⟨(R u79 Z660 79),Z1929,(R (R Z3122 u123 123) u128 128),Z4062⟩,⟨Z1197,(R u34 Z2137 34),Z3572,Z4154⟩,⟨Z1424,(R u48 (R Z2456 u44 44) 48),Z3784,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u125 (R u85 Z1482 85) 125),(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z516,Z1770,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3954⟩,⟨(R u80 Z817 80),Z2011,(R u63 Z3235 63),Z4095⟩,⟨Z1277,(R (R Z2219 u111 111) u123 123),Z3617,Z1277⟩⟩,⟨⟨Z194,Z1525,Z2664,Z3875⟩,⟨(R u79 Z557 79),(R u98 Z1826 98),Z2971,Z4009⟩,⟨(R u87 (R u83 Z960 83) 87),(R Z2059 u112 112),Z3321,Z4117⟩,⟨Z1341,(R Z2302 u61 61),Z3683,Z1341⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R (R Z1574 u15 15) u23 23),(R (R (R Z2722 u21 21) u55 55) u61 61),Z3906⟩,⟨Z637,Z1877,Z3086,Z4048⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u117 117),Z2102,Z3445,Z4142⟩,⟨Z1401,Z2354,Z3741,Z1401⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R Z2801 u117 117),Z3930⟩,⟨(R Z692 u16 16),(R u98 Z1938 98),(R u127 (R u125 Z3162 125) 127),Z4067⟩,⟨Z1201,(R u98 Z2151 98),Z3578,(R Z4158 u117 117)⟩,⟨Z1428,(R u48 (R (R Z2460 u16 16) u44 44) 48),Z3791,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1501,(R (R (R Z2616 u19 19) u55 55) u59 59),Z3848⟩,⟨(R Z533 u15 15),Z1780,Z2922,Z3958⟩,⟨(R u18 Z885 18),(R u48 Z2020 48),(R u63 Z3265 63),Z4103⟩,⟨(R u18 Z1290 18),Z2253,Z3632,(R u18 Z1290 18)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z1530,Z2673,Z3881⟩,⟨(R (R Z588 u16 16) u44 44),(R u98 Z1836 98),Z2989,Z4034⟩,⟨Z970,Z2064,Z3328,Z4121⟩,⟨(R (R Z1365 u19 19) u59 59),(R Z2324 u111 111),Z3706,(R (R Z1365 u19 19) u59 59)⟩⟩,⟨⟨Z369,(R Z1629 u16 16),Z2755,(R Z3913 u117 117)⟩,⟨(R u79 Z646 79),Z1893,(R (R Z3096 u44 44) u59 59),Z4053⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3489,Z4146⟩,⟨Z1407,Z2375,Z3759,Z1407⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1739 98),Z2871,Z3936⟩,⟨(R Z697 u16 16),(R u98 Z1950 98),Z3177,Z4072⟩,⟨Z1236,(R u98 Z2158 98),Z3589,Z4162⟩,⟨Z1433,Z2511,Z3803,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1506,(R u83 Z2630 83),Z3859⟩,⟨(R u79 Z544 79),(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨(R u82 Z909 82),(R u48 Z2031 48),(R u63 Z3269 63),Z4108⟩,⟨(R u82 Z1316 82),Z2265,Z3641,(R u82 Z1316 82)⟩⟩,⟨⟨Z249,Z1541,Z2682,Z3885⟩,⟨(R u80 Z597 80),Z1852,Z2995,Z4039⟩,⟨(R u83 (R u82 Z998 82) 83),Z2071,Z3339,Z4126⟩,⟨(R u83 Z1375 83),(R u48 Z2332 48),Z3719,(R u83 Z1375 83)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2763,Z3917⟩,⟨(R u79 Z656 79),(R u34 Z1910 34),(R (R Z3118 u123 123) u128 128),Z4058⟩,⟨(R u85 (R u82 Z1109 82) 85),(R u34 Z2122 34),Z3546,Z4150⟩,⟨Z1414,(R u63 (R u48 Z2390 48) 63),Z3763,Z1414⟩⟩,⟨⟨Z472,Z1751,(R Z2880 u55 55),Z3941⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1982 u55 55),(R Z3200 u61 61),Z4076⟩,⟨Z1256,(R (R Z2191 u44 44) u59 59),Z3596,Z4166⟩,⟨Z1444,(R (R (R Z2539 u81 81) u97 97) u117 117),Z3817,Z1444⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1470 u61 61),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨(R Z507 u66 66),Z1765,(R (R Z2906 u119 119) u128 128),Z3949⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u125 Z3212 125),Z4088⟩,⟨Z1265,Z2205,Z3614,Z1265⟩⟩,⟨⟨Z158,Z1516,Z2654,Z3868⟩,⟨Z554,(R u34 Z1811 34),Z2966,Z4002⟩,⟨(R u87 (R u83 Z948 83) 87),Z2047,Z3317,Z4113⟩,⟨(R u82 Z1329 82),(R Z2297 u61 61),Z3670,(R u82 Z1329 82)⟩⟩,⟨⟨Z293,(R u63 Z1557 63),Z2699,Z3902⟩,⟨Z625,Z1866,Z3016,(R Z4045 u117 117)⟩,⟨(R u87 (R u85 Z1051 85) 87),Z2083,Z3432,Z4131⟩,⟨Z1397,(R u48 Z2343 48),Z3735,Z1397⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1719 34),Z2793,Z3926⟩,⟨Z669,(R u98 Z1932 98),(R u127 (R u125 Z3151 125) 127),Z4063⟩,⟨Z1198,(R Z2140 u44 44),Z3574,Z4155⟩,⟨Z1425,(R u48 (R (R Z2457 u16 16) u44 44) 48),Z3786,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u125 (R u85 Z1491 85) 125),(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z520,Z1777,Z2912,Z3955⟩,⟨(R (R u80 Z829 80) u112 112),(R u48 Z2013 48),(R u63 Z3236 63),Z4097⟩,⟨(R Z1286 u81 81),(R (R Z2221 u111 111) u123 123),Z3618,(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),Z1527,Z2665,Z3876⟩,⟨Z562,(R u98 Z1827 98),Z2977,Z4011⟩,⟨(R u87 (R u83 Z961 83) 87),(R Z2061 u112 112),Z3323,Z4118⟩,⟨Z1342,Z2320,Z3684,Z1342⟩⟩,⟨⟨Z354,Z1606,(R (R (R Z2724 u21 21) u55 55) u61 61),Z3907⟩,⟨Z638,Z1880,(R (R Z3092 u44 44) u59 59),Z4049⟩,⟨Z1076,Z2106,Z3451,(R Z4143 u117 117)⟩,⟨Z1402,Z2362,Z3745,Z1402⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),(R Z2802 u117 117),Z3933⟩,⟨(R Z693 u16 16),(R u98 Z1942 98),(R u127 (R u125 Z3163 125) 127),Z4068⟩,⟨Z1202,(R u98 Z2152 98),Z3579,(R Z4159 u117 117)⟩,⟨Z1429,(R u48 (R (R Z2461 u16 16) u44 44) 48),Z3794,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1502,(R (R (R Z2619 u19 19) u55 55) u59 59),Z3849⟩,⟨(R u79 Z539 79),Z1789,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2025 48),(R u63 Z3266 63),Z4104⟩,⟨(R u18 Z1297 18),Z2257,Z3635,(R u18 Z1297 18)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z1538,Z2678,Z3882⟩,⟨(R (R Z590 u16 16) u44 44),(R u98 Z1837 98),Z2990,Z4035⟩,⟨(R u18 Z981 18),Z2065,Z3333,Z4122⟩,⟨(R (R Z1366 u19 19) u59 59),Z2329,Z3708,(R (R Z1366 u19 19) u59 59)⟩⟩,⟨⟨(R Z378 u16 16),(R Z1630 u16 16),Z2757,Z3914⟩,⟨(R u79 Z647 79),(R (R Z1901 u97 97) u117 117),Z3112,Z4054⟩,⟨(R u18 Z1095 18),(R Z2115 u97 97),Z3493,Z4147⟩,⟨Z1410,(R Z2377 u112 112),Z3760,Z1410⟩⟩,⟨⟨Z459,(R u98 Z1742 98),Z2872,Z3937⟩,⟨Z722,Z1958,Z3194,Z4073⟩,⟨Z1242,(R u98 Z2160 98),Z3591,Z4163⟩,⟨Z1436,Z2512,Z3805,Z1436⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z1507,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u79 Z545 79),(R Z1796 u97 97),(R u125 Z2943 125),Z3987⟩,⟨(R u82 Z910 82),Z2040,(R u63 (R u48 Z3270 48) 63),(R Z4109 u117 117)⟩,⟨(R u82 Z1319 82),Z2269,Z3642,(R u82 Z1319 82)⟩⟩,⟨⟨Z261,Z1542,Z2690,Z3886⟩,⟨(R u80 Z598 80),Z1854,Z3001,Z4040⟩,⟨(R u83 (R u82 Z999 82) 83),Z2074,Z3341,Z4127⟩,⟨(R u83 Z1381 83),(R u48 Z2333 48),Z3721,(R u83 Z1381 83)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1663 1) 34),Z2767,Z3918⟩,⟨(R u79 Z657 79),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z4059⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3553,Z4151⟩,⟨Z1415,(R u63 Z2394 63),Z3764,Z1415⟩⟩,⟨⟨Z491,Z1752,(R Z2881 u55 55),Z3944⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1983 u55 55),(R Z3201 u61 61),Z4077⟩,⟨Z1259,(R (R Z2193 u44 44) u59 59),Z3602,Z4167⟩,⟨Z1445,Z2541,Z3823,Z1445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1471 u21 21) u61 61),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z512,Z1766,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3950⟩,⟨(R u80 Z814 80),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3221,Z4091⟩,⟨Z1267,Z2211,Z3615,Z1267⟩⟩,⟨⟨Z159,Z1519,Z2655,Z3873⟩,⟨(R u79 Z555 79),(R u34 Z1815 34),Z2968,Z4005⟩,⟨(R u87 (R u83 Z950 83) 87),Z2053,Z3318,Z4114⟩,⟨(R u82 Z1332 82),(R Z2299 u61 61),Z3675,(R u82 Z1332 82)⟩⟩,⟨⟨Z304,(R u63 Z1560 63),Z2706,Z3903⟩,⟨Z627,Z1867,Z3017,Z4046⟩,⟨(R u87 (R u85 Z1052 85) 87),Z2089,Z3437,Z4132⟩,⟨Z1399,(R u48 Z2344 48),Z3738,Z1399⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1720 34),Z2794,Z3928⟩,⟨Z671,(R u98 Z1936 98),(R u127 (R u125 Z3153 125) 127),Z4064⟩,⟨Z1199,(R u98 Z2145 98),Z3575,Z4156⟩,⟨Z1426,(R u48 (R (R Z2458 u16 16) u44 44) 48),Z3787,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u125 (R u85 Z1493 85) 125),Z2594,Z3841⟩,⟨Z521,Z1778,Z2920,(R Z3956 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2016 48),(R u63 Z3246 63),Z4099⟩,⟨(R Z1287 u81 81),(R (R Z2222 u111 111) u123 123),Z3619,(R Z1287 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1528,Z2666,Z3878⟩,⟨Z565,(R u98 Z1828 98),Z2978,Z4013⟩,⟨(R u87 (R u83 Z962 83) 87),(R Z2062 u112 112),Z3325,(R Z4119 u117 117)⟩,⟨(R (R Z1363 u19 19) u59 59),(R u125 Z2321 125),Z3686,(R (R Z1363 u19 19) u59 59)⟩⟩,⟨⟨Z356,Z1607,(R (R (R Z2726 u21 21) u55 55) u61 61),Z3908⟩,⟨(R Z639 u15 15),Z1882,(R Z3093 u59 59),Z4050⟩,⟨(R u18 Z1087 18),(R Z2111 u97 97),Z3458,(R Z4144 u117 117)⟩,⟨Z1404,Z2364,Z3756,Z1404⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),(R Z2804 u117 117),Z3934⟩,⟨(R Z694 u16 16),(R u98 Z1943 98),(R u127 (R u125 Z3166 125) 127),Z4069⟩,⟨(R Z1203 u23 23),(R u98 Z2154 98),Z3582,(R Z4160 u117 117)⟩,⟨Z1430,Z2488,Z3799,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1503,(R (R (R Z2620 u19 19) u55 55) u59 59),Z3854⟩,⟨Z541,Z1790,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨(R u82 Z906 82),(R u48 Z2028 48),(R u63 (R u48 Z3267 48) 63),Z4106⟩,⟨(R u18 Z1303 18),Z2258,Z3637,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1539,Z2680,Z3883⟩,⟨(R (R Z591 u16 16) u44 44),(R u98 Z1839 98),Z2991,Z4036⟩,⟨(R u18 Z983 18),Z2067,Z3335,Z4123⟩,⟨(R (R Z1367 u19 19) u59 59),(R u48 Z2330 48),Z3716,(R (R Z1367 u19 19) u59 59)⟩⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R Z1631 u16 16),Z2761,Z3915⟩,⟨(R u79 Z648 79),(R (R Z1903 u97 97) u117 117),Z3113,Z4055⟩,⟨(R u85 (R u82 Z1107 82) 85),(R Z2116 u97 97),Z3495,Z4148⟩,⟨Z1412,(R u63 (R u48 Z2385 48) 63),Z3761,Z1412⟩⟩,⟨⟨Z460,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2875,Z3938⟩,⟨(R u80 (R u79 Z751 79) 80),Z1959,(R Z3198 u61 61),(R Z4074 u117 117)⟩,⟨Z1248,Z2166,Z3593,Z4164⟩,⟨Z1438,Z2513,Z3806,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1510,Z2647,Z3861⟩,⟨Z548,Z1799,Z2948,Z3993⟩,⟨(R u82 Z912 82),Z2041,(R u63 Z3271 63),Z4110⟩,⟨(R u82 Z1323 82),(R Z2271 u112 112),Z3647,(R u82 Z1323 82)⟩⟩,⟨⟨Z262,Z1546,Z2691,Z3896⟩,⟨(R u80 Z610 80),Z1855,Z3003,Z4042⟩,⟨(R u83 (R u82 Z1000 82) 83),Z2076,Z3384,(R Z4128 u117 117)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2339,Z3722,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 (R u1 Z1666 1) 34),Z2768,Z3923⟩,⟨(R u79 Z658 79),(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128),(R Z4060 u117 117)⟩,⟨(R u82 Z1121 82),(R u34 Z2126 34),Z3559,Z4152⟩,⟨Z1421,(R u63 Z2396 63),Z3765,Z1421⟩⟩,⟨⟨Z498,Z1754,(R Z2883 u55 55),Z3945⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1984 u55 55),(R u125 Z3208 125),Z4078⟩,⟨Z1260,(R (R Z2195 u44 44) u59 59),Z3606,Z1260⟩,⟨Z1446,(R u34 (R u18 Z2551 18) 34),Z3826,Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1473 u21 21) u61 61),(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨Z515,Z1769,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3951⟩,⟨(R u80 Z815 80),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z3229 u128 128),(R Z4093 u117 117)⟩,⟨Z1273,(R (R Z2217 u111 111) u123 123),Z3616,Z1273⟩⟩,⟨⟨(R Z191 u66 66),Z1520,Z2656,Z3874⟩,⟨(R u79 Z556 79),(R Z1824 u44 44),Z2969,(R Z4007 u117 117)⟩,⟨(R u83 Z951 83),Z2056,Z3319,Z4116⟩,⟨Z1337,(R Z2300 u61 61),Z3680,Z1337⟩⟩,⟨⟨Z307,(R u63 Z1566 63),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z628,Z1868,Z3071,Z4047⟩,⟨(R u87 (R u85 Z1063 85) 87),Z2091,Z3439,Z4141⟩,⟨Z1400,(R u48 Z2345 48),Z3739,Z1400⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1724 34),Z2795,Z3929⟩,⟨Z677,(R u98 Z1937 98),(R u127 (R u125 Z3154 125) 127),Z4065⟩,⟨Z1200,(R u98 Z2148 98),Z3577,Z4157⟩,⟨Z1427,(R u48 (R Z2459 u16 16) 48),Z3789,Z1427⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1500,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z522,Z1779,Z2921,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2019 48),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4101⟩,⟨Z1288,Z2252,Z3620,Z1288⟩⟩,⟨⟨(R u1 Z212 1),Z1529,Z2671,Z3880⟩,⟨(R (R Z587 u16 16) u44 44),(R u98 Z1829 98),Z2984,Z4015⟩,⟨(R u83 (R Z967 u81 81) 83),(R Z2063 u112 112),Z3327,Z4120⟩,⟨(R Z1364 u59 59),(R u125 Z2322 125),Z3697,(R Z1364 u59 59)⟩⟩,⟨⟨Z365,Z1617,Z2753,Z3912⟩,⟨(R u79 Z645 79),Z1887,(R (R Z3094 u44 44) u59 59),Z4051⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3488,Z4145⟩,⟨Z1406,Z2374,Z3758,Z1406⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1737 98),Z2859,(R Z3935 u117 117)⟩,⟨(R Z695 u16 16),(R u98 Z1948 98),(R u125 (R Z3175 u117 117) 125),Z4071⟩,⟨Z1235,(R u98 Z2157 98),Z3585,(R Z4161 u117 117)⟩,⟨Z1432,Z2499,Z3801,Z1432⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z1504,(R u83 Z2624 83),Z3858⟩,⟨(R u79 Z543 79),(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨(R u82 Z907 82),(R u48 Z2029 48),(R u63 Z3268 63),Z4107⟩,⟨(R u18 Z1308 18),Z2259,Z3639,(R u18 Z1308 18)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z1540,Z2681,Z3884⟩,⟨(R u80 Z592 80),(R u98 Z1841 98),Z2992,Z4038⟩,⟨(R u18 Z985 18),Z2070,Z3337,Z4125⟩,⟨(R u83 Z1369 83),(R u48 Z2331 48),Z3718,(R u83 Z1369 83)⟩⟩,⟨⟨Z406,(R u80 Z1644 80),Z2762,Z3916⟩,⟨Z651,Z1905,Z3117,Z4057⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2117,Z3496,Z4149⟩,⟨Z1413,(R u63 (R u48 Z2388 48) 63),Z3762,Z1413⟩⟩,⟨⟨Z471,Z1746,Z2878,Z3939⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R Z1979 u55 55),(R Z3199 u61 61),Z4075⟩,⟨Z1254,Z2170,Z3595,Z4165⟩,⟨Z1443,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3808,Z1443⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z1513,Z2652,Z3863⟩,⟨(R u79 Z550 79),(R u34 Z1800 34),(R Z2962 u123 123),Z3995⟩,⟨(R u82 Z914 82),Z2043,(R u63 (R u48 Z3272 48) 63),Z4111⟩,⟨(R u82 Z1325 82),(R Z2275 u112 112),Z3651,(R u82 Z1325 82)⟩⟩,⟨⟨Z287,Z1548,Z2696,Z3898⟩,⟨Z618,Z1856,Z3004,Z4043⟩,⟨(R u82 Z1010 82),Z2077,Z3399,Z4129⟩,⟨Z1394,(R u48 Z2341 48),Z3724,Z1394⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),Z2773,Z3924⟩,⟨(R u79 Z659 79),(R u34 Z1924 34),(R Z3121 u123 123),Z4061⟩,⟨Z1196,(R u34 Z2134 34),Z3560,(R Z4153 u117 117)⟩,⟨Z1423,(R u63 Z2399 63),Z3774,Z1423⟩⟩,⟨⟨Z501,Z1763,(R Z2884 u55 55),Z3946⟩,⟨(R u80 (R u79 Z808 79) 80),Z1985,(R u125 Z3210 125),Z4081⟩,⟨Z1262,(R Z2196 u59 59),Z3610,Z1262⟩,⟨Z1447,(R u34 (R u18 Z2557 18) 34),Z3828,Z1447⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
