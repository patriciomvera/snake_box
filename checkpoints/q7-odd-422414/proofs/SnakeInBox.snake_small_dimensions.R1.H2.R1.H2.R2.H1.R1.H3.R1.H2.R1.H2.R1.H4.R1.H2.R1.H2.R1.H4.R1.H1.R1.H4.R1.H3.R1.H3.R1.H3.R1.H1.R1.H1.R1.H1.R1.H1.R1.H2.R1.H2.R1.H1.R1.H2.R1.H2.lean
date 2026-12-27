import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1091353 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139100905906333) (lf 203416228479026) (lf 9518817198302440800262)) (node (lf 14161436819) (lf 15906611405) (lf 3506491) (lf 14161436819)) (node (lf 1466531) (lf 999917878962176150) (lf 126453501706256) (lf 1466531)) (node (lf 97318524510351) (lf 827491) (lf 15033909306) (lf 97318524510351))) (node (node (lf 13355835527) (lf 1876173) (lf 16980598971) (lf 13355835527)) (node (lf 118209782145171) (lf 1712209) (lf 3473751) (lf 118209782145171)) (node (lf 56628540203047) (lf 123709622493337) (lf 10940022812) (lf 56628540203047)) (node (lf 1080961228892078224) (lf 127558852591782) (lf 16644685902) (lf 1080961228892078224))) (node (node (lf 13624500363) (lf 1035945575865442438) (lf 3162371) (lf 13624500363)) (node (lf 3959644171) (lf 8265082710607389065360) (lf 3539303) (lf 3959644171)) (node (lf 15637815465) (lf 139103322218709) (lf 14362001443) (lf 15637815465)) (node (lf 16443220149) (lf 1630362445917470762) (lf 2064608) (lf 16443220149))) (node (node (lf 97316511015053) (lf 5302214667) (lf 3522847) (lf 97316511015053)) (node (lf 19193348118) (lf 16443416787) (lf 3506547) (lf 19193348118)) (node (lf 8633913990596238000266) (lf 123710025179345) (lf 126455514972206) (lf 8633913990596238000266)) (node (lf 1531963) (lf 139104396091565) (lf 2031856) (lf 1531963)))) (node (node (node (lf 1204363) (lf 499769) (lf 139104933028021) (lf 1204363)) (node (lf 117108525703317) (lf 1695823) (lf 3547567) (lf 117108525703317)) (node (lf 1417379) (lf 1777753) (lf 16912613392) (lf 1417379)) (node (lf 96768768655502) (lf 1876195) (lf 16107651130) (lf 96768768655502))) (node (node (lf 92919001391241) (lf 47834058006599) (lf 139105067245789) (lf 92919001391241)) (node (lf 720660063086346376) (lf 123709085573321) (lf 3440987) (lf 720660063086346376)) (node (lf 100616656707719) (lf 136904298930329) (lf 117658213859356) (lf 100616656707719)) (node (lf 3959873587) (lf 136905372803303) (lf 15369683030) (lf 3959873587))) (node (node (lf 774704907479523466) (lf 14027399367) (lf 3350935) (lf 774704907479523466)) (node (lf 102264984453258) (lf 696403) (lf 3441003) (lf 102264984453258)) (node (lf 32438747488267) (lf 139103322218653) (lf 15436374118) (lf 32438747488267)) (node (lf 1396146674501828646) (lf 1126029664987136170) (lf 1966309) (lf 1396146674501828646))) (node (node (lf 7674638247921714299016) (lf 113263389532298) (lf 3309867) (lf 7674638247921714299016)) (node (lf 88521223381137) (lf 14832803989) (lf 3342709) (lf 88521223381137)) (node (lf 12684992683) (lf 123709890896033) (lf 16912859182) (lf 12684992683)) (node (lf 1414162721943142426) (lf 9298226494919463764140) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 2617319431) (lf 581699) (lf 1135041811574325428) (lf 2617319431)) (node (lf 5838675991) (lf 1504245711217672206) (lf 3342661) (lf 5838675991)) (node (lf 1482925) (lf 119311441764505) (lf 113259898847256) (lf 1482925)) (node (lf 132503030849709) (lf 56631493189671) (lf 1835075) (lf 132503030849709))) (node (node (lf 1812062219) (lf 56630151012359) (lf 139104127525053) (lf 1812062219)) (node (lf 972865490711117960) (lf 132505178595473) (lf 3244381) (lf 972865490711117960)) (node (lf 8486285992611741450374) (lf 6241804315) (lf 128653330300956) (lf 8486285992611741450374)) (node (lf 819754100241744018) (lf 136904835915945) (lf 16644751446) (lf 819754100241744018))) (node (node (lf 5301739535) (lf 14564335817) (lf 3514795) (lf 5301739535)) (node (lf 103914386186381) (lf 118211795902611) (lf 3178861) (lf 103914386186381)) (node (lf 129204361732267) (lf 1135028616360984732) (lf 2031651) (lf 129204361732267)) (node (lf 100617327796375) (lf 1941613) (lf 2064613) (lf 100617327796375))) (node (node (lf 10403094675) (lf 7315497035) (lf 3522863) (lf 10403094675)) (node (lf 88521156264080) (lf 1540279456911474758) (lf 3416479) (lf 88521156264080)) (node (lf 15906250925) (lf 1013431976714698912) (lf 15369420854) (lf 15906250925)) (node (lf 1126002723126591642) (lf 132506789224625) (lf 1126002723126591642) (lf 1126002723126591642)))) (node (node (node (lf 11208302727) (lf 11953940565911115726914) (lf 16712106200) (lf 11208302727)) (node (lf 100615582834835) (lf 936862535504150670) (lf 3490127) (lf 100615582834835)) (node (lf 1368103) (lf 136903762043081) (lf 126454038577176) (lf 1368103)) (node (lf 132503030800529) (lf 1612345298024710182) (lf 15369617486) (lf 132503030800529))) (node (node (lf 11476787339) (lf 118211393151111) (lf 1139548160517701820) (lf 11476787339)) (node (lf 3959660571) (lf 132506252353737) (lf 3408231) (lf 3959660571)) (node (lf 11879653543) (lf 190221015138330) (lf 11678277678) (lf 11879653543)) (node (lf 12685058227) (lf 136904835670185) (lf 15436873830) (lf 12685058227))) (node (node (lf 5301985295) (lf 8560262142083443769480) (lf 3408159) (lf 5301985295)) (node (lf 8117414157133615939724) (lf 6241820755) (lf 3482023) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 123160269340878) (lf 113261375242286) (lf 129205167022219)) (node (lf 100617260679318) (lf 132507057873069) (lf 16913317990) (lf 100617260679318))) (node (node (lf 12013723795) (lf 15906480331) (lf 3506487) (lf 12013723795)) (node (lf 352291) (lf 122610110881991) (lf 113259361976336) (lf 352291)) (node (lf 1360113478899417126) (lf 7181492323) (lf 16644489270) (lf 1360113478899417126)) (node (lf 139100906021045) (lf 132506722107568) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1138823) (lf 851282596235411612) (lf 2007157) (lf 1138823)) (node (lf 1220629) (lf 14832738445) (lf 3522875) (lf 1220629)) (node (lf 1859747) (lf 972895731106496662) (lf 128652524994576) (lf 1859747)) (node (lf 97318524477583) (lf 860261) (lf 15369453626) (lf 97318524477583))) (node (node (lf 11208417415) (lf 1876181) (lf 16846250171) (lf 11208417415)) (node (lf 118209782145159) (lf 44535523123217) (lf 3490135) (lf 118209782145159)) (node (lf 56628003266567) (lf 136903762026649) (lf 95667980976156) (lf 56628003266567)) (node (lf 1466419) (lf 127008761233574) (lf 16913121358) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 1646665) (lf 3187075) (lf 7453250302387237781643)) (node (lf 85772310036618) (lf 8855378520966094717072) (lf 3309929) (lf 85772310036618)) (node (lf 1400875) (lf 123709890928797) (lf 14362632278) (lf 1400875)) (node (lf 16443154581) (lf 1630362445917274154) (lf 15436914790) (lf 16443154581))) (node (node (lf 97317584773263) (lf 7181262859) (lf 3178789) (lf 97317584773263)) (node (lf 19193348110) (lf 14832836821) (lf 3539315) (lf 19193348110)) (node (lf 1417261) (lf 123710025179297) (lf 128654538260526) (lf 1417261)) (node (lf 32439015923739) (lf 132507057627309) (lf 2064624) (lf 32439015923739)))) (node (node (node (lf 1335435) (lf 499761) (lf 136905641074869) (lf 1335435)) (node (lf 954862087519248530) (lf 1504246261309063238) (lf 3178821) (lf 954862087519248530)) (node (lf 1417385) (lf 48934106603545) (lf 10939990040) (lf 1417385)) (node (lf 96218677297294) (lf 1908965) (lf 16644522042) (lf 96218677297294))) (node (node (lf 110511187435657) (lf 56630151028807) (lf 139105067180253) (lf 110511187435657)) (node (lf 972865490711134356) (lf 132505178595529) (lf 3473755) (lf 972865490711134356)) (node (lf 127005875314855) (lf 136903761928345) (lf 15033663516) (lf 127005875314855)) (node (lf 3959840787) (lf 132506789404873) (lf 126458199326806) (lf 3959840787))) (node (node (lf 918828892453707914) (lf 14564270279) (lf 3416479) (lf 918828892453707914)) (node (lf 1286173) (lf 712787) (lf 3457387) (lf 1286173)) (node (lf 58827831894059) (lf 139103053717661) (lf 15704809578) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 1062978719843958954) (lf 2031717) (lf 1396146674501828630))) (node (node (lf 7674638256168252850316) (lf 128656552321162) (lf 3408175) (lf 7674638256168252850316)) (node (lf 123705863938201) (lf 16443416725) (lf 3252619) (lf 123705863938201)) (node (lf 15906218155) (lf 123709622460577) (lf 113261912113206) (lf 15906218155)) (node (lf 1126003273486450858) (lf 132507057856721) (lf 1126003273486450858) (lf 1126003273486450858)))) (node (node (node (lf 2617368583) (lf 614467) (lf 136905641238745) (lf 2617368583)) (node (lf 47832447000599) (lf 122609573945547) (lf 3408207) (lf 47832447000599)) (node (lf 1876141) (lf 123709622509769) (lf 117657945423896) (lf 1876141)) (node (lf 132503030849705) (lf 1612345848116297798) (lf 1966147) (lf 132503030849705))) (node (node (lf 2885902347) (lf 118211393167559) (lf 1139548161054703836) (lf 2885902347)) (node (lf 1269787) (lf 132506252353741) (lf 3318163) (lf 1269787)) (node (lf 8486322021408760414342) (lf 190221686292554) (lf 16107405340) (lf 8486322021408760414342)) (node (lf 837768498751226002) (lf 136905372803273) (lf 16913186902) (lf 837768498751226002))) (node (node (lf 43433863553039) (lf 15638077641) (lf 3547567) (lf 43433863553039)) (node (lf 121508719763613) (lf 14363033811) (lf 3244397) (lf 121508719763613)) (node (lf 102816082649227) (lf 15101321431) (lf 2031779) (lf 102816082649227)) (node (lf 12282380454) (lf 1639370194458083372) (lf 128658296356966) (lf 12282380454))) (node (node (lf 12013707411) (lf 7315628109) (lf 3408183) (lf 12013707411)) (node (lf 123156108116112) (lf 1540279456911474710) (lf 85771570872336) (lf 123156108116112)) (node (lf 15906349229) (lf 1013431976446263456) (lf 126456051843126) (lf 15906349229)) (node (lf 1548349) (lf 132506990739664) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13355786375) (lf 1679561) (lf 16712007896) (lf 13355786375)) (node (lf 118207768879251) (lf 999913480378728590) (lf 3539279) (lf 118207768879251)) (node (lf 30239724216359) (lf 119311441666201) (lf 16107372568) (lf 30239724216359)) (node (lf 797232803100295312) (lf 127558852821190) (lf 126457662455886) (lf 797232803100295312))) (node (node (lf 13624270987) (lf 963883583378350214) (lf 1139544861982818492) (lf 13624270987)) (node (lf 221203) (lf 123709085524113) (lf 3424615) (lf 221203)) (node (lf 11342766217) (lf 1810525) (lf 12215148598) (lf 11342766217)) (node (lf 12148170901) (lf 9150634525732254580904) (lf 15705309290) (lf 12148170901))) (node (node (lf 113811198697611) (lf 1663051) (lf 3440927) (lf 113811198697611)) (node (lf 8117414155484147122316) (lf 7852433491) (lf 3391859) (lf 8117414155484147122316)) (node (lf 6862972516324592599178) (lf 123710025212121) (lf 117659421818926) (lf 6862972516324592599178)) (node (lf 3825655861) (lf 139104127639757) (lf 16108044394) (lf 3825655861))) (node (node (lf 14161207443) (lf 14832771277) (lf 3391803) (lf 14161207443)) (node (lf 811043) (lf 122610110881943) (lf 117657408552976) (lf 811043)) (node (lf 1360113478899417102) (lf 106993846205060452603936802) (lf 16912924726) (lf 1360113478899417102)) (node (lf 139100906021037) (lf 203417436569682) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1204359) (lf 1135011022429913244) (lf 1675403389523623988) (lf 1204359)) (node (lf 86321931657363) (lf 15906480269) (lf 3350935) (lf 86321931657363)) (node (lf 10773348927599370633250) (lf 999917878962077846) (lf 16107307024) (lf 10773348927599370633250)) (node (lf 96768768688294) (lf 893029) (lf 126456320278586) (lf 96768768688294))) (node (node (lf 13355901063) (lf 125358554317000) (lf 138555311341754) (lf 13355901063)) (node (lf 31337759301653) (lf 123709085573325) (lf 3539287) (lf 31337759301653)) (node (lf 100617059377319) (lf 136904298930377) (lf 102265050841116) (lf 100617059377319)) (node (lf 32439284441139) (lf 1908841) (lf 15034138710) (lf 32439284441139))) (node (node (lf 112710479093899) (lf 5436416071) (lf 3293443) (lf 112710479093899)) (node (lf 102265051635858) (lf 1728595) (lf 3342697) (lf 102265051635858)) (node (lf 32438747504683) (lf 139103322218701) (lf 1835043) (lf 32438747504683)) (node (lf 31339772796951) (lf 1630361895557480490) (lf 15705350250) (lf 31339772796951))) (node (node (lf 97317584773257) (lf 129206509478091) (lf 3309861) (lf 97317584773257)) (node (lf 19193315342) (lf 16443449557) (lf 3228021) (lf 19193315342)) (node (lf 7315234859) (lf 123709890961617) (lf 16107552814) (lf 7315234859)) (node (lf 1414163272303001626) (lf 139104127393965) (lf 2064632) (lf 1414163272303001626)))) (node (node (node (lf 1335443) (lf 466993) (lf 139104664330421) (lf 1335443)) (node (lf 1237015) (lf 1504246261309063182) (lf 3227973) (lf 1237015)) (node (lf 1482921) (lf 123709622509781) (lf 95667712540696) (lf 1482921)) (node (lf 1450033) (lf 1941733) (lf 16912957498) (lf 1450033))) (node (node (lf 756688309946753158) (lf 56630687948871) (lf 139104664527069) (lf 756688309946753158)) (node (lf 972861642219094152) (lf 132506252353743) (lf 3490139) (lf 972861642219094152)) (node (lf 100617059360903) (lf 8265118743802991411352) (lf 15369207836) (lf 100617059360903)) (node (lf 102816619602099) (lf 132506789404841) (lf 128657222615126) (lf 102816619602099))) (node (node (lf 1171471) (lf 15638012103) (lf 3449251) (lf 1171471)) (node (lf 10478164998020038606868) (lf 5839151123) (lf 3506539) (lf 10478164998020038606868)) (node (lf 58827831861259) (lf 139103053652125) (lf 1966115) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 1126029664986939562) (lf 2031845) (lf 1396146674501730326))) (node (node (lf 1204243) (lf 1679437) (lf 3457327) (lf 1204243)) (node (lf 123705863938193) (lf 1761367) (lf 3449251) (lf 123705863938193)) (node (lf 12685025453) (lf 1013431976714764496) (lf 117659958689846) (lf 12685025453)) (node (lf 1126003273486450842) (lf 132507057856689) (lf 1126003273486450842) (lf 1126003273486450842)))) (node (node (node (lf 2617434119) (lf 680003) (lf 136905574121688) (lf 2617434119)) (node (lf 3691175955) (lf 113813078204559) (lf 3440975) (lf 3691175955)) (node (lf 1876149) (lf 136904298930391) (lf 15033630744) (lf 1876149)) (node (lf 132503030849681) (lf 1612345848116297766) (lf 117661569302606) (lf 132503030849681))) (node (node (lf 11476770955) (lf 127007486189767) (lf 1139548161054703804) (lf 11476770955)) (node (lf 3959660571) (lf 123709085556881) (lf 3514795) (lf 3959660571)) (node (lf 7046766631) (lf 190221686292506) (lf 16644276252) (lf 7046766631)) (node (lf 1482805) (lf 136905372803241) (lf 1835109) (lf 1482805))) (node (node (lf 3154239499) (lf 15638143177) (lf 3457297) (lf 3154239499)) (node (lf 6936696433977169445004) (lf 14228807826) (lf 3309933) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 15101321423) (lf 2064547) (lf 129205167055019)) (node (lf 12282380438) (lf 139104396091627) (lf 16108011622) (lf 12282380438))) (node (node (lf 14161191059) (lf 14027432139) (lf 3424567) (lf 14161191059)) (node (lf 123156108083344) (lf 1540279456911376406) (lf 95667175669776) (lf 123156108083344)) (node (lf 15906218125) (lf 1013430876934635680) (lf 128655075131446) (lf 15906218125)) (node (lf 4094124085) (lf 132506990739632) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 10134610055) (lf 1745097) (lf 136905574121688) (lf 10134610055)) (node (lf 100615582834823) (lf 999913480378695822) (lf 3408215) (lf 100615582834823)) (node (lf 56628003282983) (lf 136903762043033) (lf 16644243480) (lf 56628003282983)) (node (lf 1080961229026328720) (lf 127558852821158) (lf 128656685744206) (lf 1080961229026328720))) (node (node (lf 11476885643) (lf 1035941177416278150) (lf 2056415) (lf 11476885643)) (node (lf 483355) (lf 132505178546321) (lf 3457383) (lf 483355)) (node (lf 15637749927) (lf 6241755165) (lf 12483584058) (lf 15637749927)) (node (lf 16443154611) (lf 1925227) (lf 1966304) (lf 16443154611))) (node (node (lf 783705509597364358) (lf 5302231115) (lf 3473695) (lf 783705509597364358)) (node (lf 8117414157133615890572) (lf 7852499029) (lf 3424627) (lf 8117414157133615890572)) (node (lf 8633913991695816810658) (lf 123710025212113) (lf 15033810990) (lf 8633913991695816810658)) (node (lf 3825655849) (lf 139104127639725) (lf 16644915306) (lf 3825655849))) (node (node (lf 12013756563) (lf 15906513101) (lf 3440955) (lf 12013756563)) (node (lf 1368227) (lf 119311441649815) (lf 15033565200) (lf 1368227)) (node (lf 1360113478899384334) (lf 126459139874978) (lf 113262180548666) (lf 1360113478899384334)) (node (lf 139100906021021) (lf 203417436569650) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1335431) (lf 1135011022429847708) (lf 139104933028053) (lf 1335431)) (node (lf 99516339658901) (lf 8707854109071898132620) (lf 3522881) (lf 99516339658901)) (node (lf 1384611) (lf 999917328870719638) (lf 16644177936) (lf 1384611)) (node (lf 96768768688270) (lf 958565) (lf 128655343566906) (lf 96768768688270))) (node (node (lf 13356032135) (lf 1630279) (lf 139105067245805) (lf 13356032135)) (node (lf 119307280507029) (lf 132505178595533) (lf 3391835) (lf 119307280507029)) (node (lf 127005338443943) (lf 123709622395033) (lf 113260167282716) (lf 127005338443943)) (node (lf 32439284424723) (lf 1621353596925313064) (lf 14362124374) (lf 32439284424723))) (node (node (lf 112710479126669) (lf 7047028807) (lf 3326211) (lf 112710479126669)) (node (lf 102265051635850) (lf 5839167571) (lf 3391851) (lf 102265051635850)) (node (lf 58827831877675) (lf 123709890863261) (lf 1835171) (lf 58827831877675)) (node (lf 31339772698647) (lf 1126029664987136202) (lf 1966181) (lf 31339772698647))) (node (node (lf 6493974569610265067656) (lf 113813212455051) (lf 3326245) (lf 6493974569610265067656)) (node (lf 157231907782670) (lf 16443482325) (lf 3309941) (lf 157231907782670)) (node (lf 11879686315) (lf 123709890961569) (lf 16644423726) (lf 11879686315)) (node (lf 1414163272302936090) (lf 8855504637150434525356) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 89070240874630) (lf 175925887434800) (lf 1117027413064843444) (lf 89070240874630)) (node (lf 3691192343) (lf 1504246261309030414) (lf 3293509) (lf 3691192343)) (node (lf 1876137) (lf 136903762043093) (lf 100065759117336) (lf 1876137)) (node (lf 3288719377) (lf 2007269) (lf 14362001475) (lf 3288719377))) (node (node (lf 900812294115631238) (lf 47834057990151) (lf 139104664527037) (lf 900812294115631238)) (node (lf 972865490711134344) (lf 123709085573265) (lf 3539291) (lf 972865490711134344)) (node (lf 127005875364007) (lf 9150562459341049888920) (lf 126454307012636) (lf 127005875364007)) (node (lf 100617462112403) (lf 136904835915977) (lf 16107880534) (lf 100617462112403))) (node (node (lf 3154255887) (lf 13490512009) (lf 3482023) (lf 3154255887)) (node (lf 121506840682651) (lf 679955) (lf 3539307) (lf 121506840682651)) (node (lf 90067113590792198824411146) (lf 1008927826794610844) (lf 1966243) (lf 90067113590792198824411146)) (node (lf 1396146124410372118) (lf 1126029114627145898) (lf 2064485) (lf 1396146124410372118))) (node (node (lf 3422773267) (lf 6241755211) (lf 3506479) (lf 3422773267)) (node (lf 123705863905425) (lf 48934106587207) (lf 3187075) (lf 123705863905425)) (node (lf 11879686285) (lf 1013431976714764448) (lf 15033876534) (lf 11879686285)) (node (lf 1126003273486385306) (lf 132507057660081) (lf 1126003273486385306) (lf 1126003273486385306)))) (node (node (node (lf 4765048839) (lf 811075) (lf 16712106216) (lf 4765048839)) (node (lf 5838921751) (lf 999913480378728646) (lf 3457359) (lf 5838921751)) (node (lf 1026919682631073954) (lf 123709622509721) (lf 15369175064) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 1612345848116068390) (lf 15034073166) (lf 132503030833297))) (node (node (lf 10403045515) (lf 127008023109831) (lf 1139548161054572732) (lf 10403045515)) (node (lf 237595) (lf 132505178579089) (lf 3162467) (lf 237595)) (node (lf 7046832169) (lf 190221686226970) (lf 16912711708) (lf 7046832169)) (node (lf 7852171315) (lf 132506789159081) (lf 1876192) (lf 7852171315))) (node (node (lf 3154239495) (lf 15638012041) (lf 3522845) (lf 3154239495)) (node (lf 8117288054694580748428) (lf 1744981) (lf 3342701) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 14967038159) (lf 102266258800686) (lf 129204361715851)) (node (lf 12282282134) (lf 132507057873101) (lf 16644882534) (lf 12282282134))) (node (node (lf 10403111059) (lf 14832738507) (lf 3473719) (lf 10403111059)) (node (lf 319523) (lf 1540278906820018198) (lf 100065222246416) (lf 319523)) (node (lf 1433647) (lf 1859683) (lf 16107618358) (lf 1433647)) (node (lf 4094124061) (lf 132506990543024) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 11208351879) (lf 1745101) (lf 16980599019) (lf 11208351879)) (node (lf 118209782161559) (lf 999912930287337614) (lf 3424599) (lf 118209782161559)) (node (lf 30239724199943) (lf 136904298930389) (lf 16912678936) (lf 30239724199943)) (node (lf 1080961229026295952) (lf 1044962122311188646) (lf 16107814990) (lf 1080961229026295952))) (node (node (lf 13624369291) (lf 1035945575462789254) (lf 2048222) (lf 13624369291)) (node (lf 3959644179) (lf 132506252353681) (lf 3506535) (lf 3959644179)) (node (lf 11879653513) (lf 1567303803253391388) (lf 13825761358) (lf 11879653513)) (node (lf 12685058197) (lf 1630362445917470794) (lf 2031840) (lf 12685058197))) (node (node (lf 10035389090457605750792) (lf 7181295691) (lf 3490079) (lf 10035389090457605750792)) (node (lf 1812127759) (lf 14832804051) (lf 3473779) (lf 1812127759)) (node (lf 8633859947400709554314) (lf 123710025212065) (lf 15369355310) (lf 8633859947400709554314)) (node (lf 3825655833) (lf 139104396091597) (lf 16913350762) (lf 3825655833))) (node (node (lf 14161240211) (lf 14027432077) (lf 3473723) (lf 14161240211)) (node (lf 1400995) (lf 999917878962176198) (lf 15369109520) (lf 1400995)) (node (lf 97318524510375) (lf 128658163130530) (lf 117660227125306) (lf 97318524510375)) (node (lf 139100905971869) (lf 203417436438578) (lf 139100905971869) (lf 139100905971869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e10882170725 0x17a607b80fb0729 0xa6a2f5c2510449 0x3822f6c29f0492) (w 0x114c24345ef817a 0xc6e18d8224890f 0xa7225ec44f0979 0x9d42f5401d803a)) (q (w 0x11822f9c29d0be3 0x136422e446188a6 0x25c2f745f588da 0x17e604c81d48bef) (w 0x38a2fdc08d03a9 0x17cc14f45fd817a 0x17fe0a5817a8be7 0x18061fc827d07e9))) (q (q (w 0x180e12482510609 0x10d2302c5f501c5 0xfca303c16902d6 0xc7420d460987aa) (w 0x183615683728c17 0x125a307c3b30829 0xae41b9449789b2 0x126625a84988c23)) (q (w 0x113423a446f88de 0x11d62288480889b 0x1164309c4f108f5 0x11d623a84ac8c2b) (w 0x185e2c081fd0b81 0x3a30cc555001d 0x14f400745478a8e 0x186e11b82968a7b)))) (q (q (q (w 0x18761a283410449 0x11b2188c3110635 0x24062431b889e 0xa9411240c5818e) (w 0x187e2288478818f 0x10ca0e6c45f039a 0x127a310c38d071e 0x188e22d849f89da)) (q (w 0x113422d462585ea 0x14ee29d800e889b 0x1252238c45308e1 0x114422f4627893e) (w 0x117e18e841888a3 0x150e2d48543022d 0x10d2314c48b0431 0x45a315c38d071e))) (q (q (w 0x119a2aac5d10aaa 0xffa224c1050892 0x10fa225c44b09b6 0xf40f544678842) (w 0x184c239403d83da 0x73e0e781e50c5b 0x10fa317c1a903c9 0x13c4253463186aa)) (q (w 0xdb231ac49d0c67 0xecc30e82250566 0x18de20c841b080e 0x18e62ec83a90bc5) (w 0xa3c31dc49708b9 0x16bc1d485aa8c7b 0x19061ef83f68c7f 0xe5c321c4bd0941))))) (q (q (q (q (w 0x26e04d80ac8c8b 0x11b4227845d01c9 0x11b60dc81d2889f 0x10a323c62501c9) (w 0x13b424a4043818a 0x14e629c800e818b 0x22a29fc53f001d 0x2dc295408b8376)) (q (w 0x113e227817c8377 0xfe2098c0fd0261 0x94c1dd4649827a 0x14ba325c3f707ea) (w 0xe3c20b464d816a 0x9541fc464f8716 0x5cc1e6465184a2 0x13b426e465382d2))) (q (q (w 0x9aa32bc47d0cab 0x196614e829f04ea 0x110232dc38d07d1 0x4231865d89de) (w 0x13c426d465f820a 0x198e0c683f68cc3 0x136e26d84f10971 0x110622184410001)) (q (w 0xa7c14d8249047d 0x11ec278846a853f 0x11ae0d481ca8887 0x89223dc1df0a39) (w 0x114c24146658556 0x40c1c4837c88a7 0x120e1ea83c886fb 0x722333c40307f9)))) (q (q (q (w 0xf54219462d8c5a 0x19ae172840e8cd3 0x11fc336c4d90995 0x10e40e084328cdf) (w 0x5a40b681868ce3 0x19d60a583c28ce7 0x19be1e1866f03cd 0x11cc263c4f1098d)) (q (w 0x137427684c88cef 0x19e61fd83bf09bb 0xdb233dc3ab07e5 0x13b425d467d855a) (w 0x19fe171822489db 0xfcc1fb81410775 0xc3418982248d03 0x1a1619282248d07))) (q (q (w 0x672331c3d10cc5 0xb520cec19f0216 0xaa4063419f85be 0x1a1e1568296818f) (w 0x3a344c423078d 0x1974245450b8a16 0x197a245c2190002 0x3a0d2c1a5034e)) (q (w 0xae41124107820e 0x19761728432834f 0x382345c62305e5 0x6bc0ea468d8122) (w 0x13c627884588d1f 0x1a4612e82610915 0x1a4e12982490741 0x2d4346861503cd)))))) (q (q (q (q (q (w 0xfa614083e88c2b 0x1a561e281e30801 0xfe2343c3550d0d 0x13c425346978752) (w 0x2f419b85ef094f 0xb34163848a89e3 0xc9c1908224858f 0xc9e18f8684859b)) (q (w 0xcda0d3c2b3034d 0xfa2245c25f016e 0xfa61fc83f302e2 0xccc26584d90955) (w 0x1a1612f84cb878a 0x1a6601f80370535 0x187e0e5861f0945 0x3840e5c44d0395))) (q (q (w 0xbcc31180e4889b 0x189631280e08d37 0x1a7609583ad0739 0x75a34fc1fd0a45) (w 0x124410c41298252 0x1a861f584148923 0xc02251c4b50945 0xa5a351c2ff004a)) (q (w 0x106a352c29b0042 0x8f417f46a78612 0x1a9411f46a38d46 0x8fc14c46a9852e) (w 0xc541b6429986ae 0x75401181308d57 0x25c07046ad83a6 0xa0413e836c8d5f)))) (q (q (q (w 0x1ace1d8841a8d63 0x8ea246c48d0431 0x1ad61cd839d004e 0xf3235bc3a90829) (w 0x99435446b984b6 0x86624782188d77 0xe4c1cc8135074d 0x123e18a86a2826b)) (q (w 0x2f405b869f0aad 0x12b625a84ac8d3f 0xf241e3804104d1 0x31606284ba896b) (w 0x19f225dc22d0515 0xea41f9467d86aa 0x1afe02880e28d7b 0x1b060ea802303a5))) (q (q (w 0x1b0e028863d01c5 0x6ca039c0730115 0xe3c207408b8202 0x103e1c784108367) (w 0x6c21bfc10306fd 0x3fc0ad41b18202 0x57607f815c82b7 0x57a0b0c0ff02c1)) (q (w 0x3f4099415f81fe 0xf9e1c683e68267 0x186a1ddc38b0775 0xe3c335441186ae) (w 0x19ae1a986aa8c37 0x10121c1c383074d 0xe141e94387870e 0x53e07c814e874f))))) (q (q (q (q (w 0x4a207dc0fb06f5 0x84c3484129813a 0xb1e10a82c686f7 0x21e9c64f0c6d) (w 0x111c0004405888a 0x111623181048003 0x1152082c4650209 0x122422b444789b2)) (q (w 0x115e27784b688ab 0x1232231c4eb09c9 0x12cc202446589d6 0x8662598218880b) (w 0x3a000c4850001 0x40c00740fd81fa 0x3fe07f800e8207 0x3a080c101001d))) (q (q (w 0x152400741098212 0x12262a7800e890b 0x3a246c521001d 0x152c00744b38aa6) (w 0x1e0038116801f 0x45a005c00b022d 0x85c07d400d801a 0xe241bf40fb8702)) (q (w 0x85e3218392822f 0xce417b80df0521 0xe0612f84ba86ff 0x79225bc6330925) (w 0x1c08044bb8c26 0xa041fb44d98016 0x13ae25380e289cb 0x1aba25dc4bb08b1)))) (q (q (q (w 0xf7c34044ef816e 0x152631d80e28a43 0xec135454b8522 0x154e14e82970a9f) (w 0xfcc1fc81710cb5 0xad407683708c6f 0x1c29c465b868e 0xa3229cc00b001a)) (q (w 0x152634f80510a92 0x66a348c0b70d19 0xfdc21c83ad02da 0x74a34fc3df07e6) (w 0x195424a46ab8272 0xb3c1bd46c587f6 0x12de25b83328d8f 0x12fa364c2e30831))) (q (q (w 0xe4c19986cb895a 0xa72366c25f045a 0x1b3e01d8003047e 0x1b4e35486d184d6) (w 0x3f2226c1a90899 0x86426146d5803e 0x130e00084c48433 0x1282262c3d50969)) (q (w 0xde417883bf0cda 0x1b5e165825f045a 0x1a2e048868b0d19 0x106a36cc4030831) (w 0x101c20c46db8752 0x1b7e20384328dbb 0x10e2370c3a90d69 0x7040d946e38382))))))) (q (q (q (q (q (q (w 0x1b9e32a84a88dcb 0x10e2374c3a507e5 0x14e2372c4330dca 0xde41df45398abe) (w 0xd2c1a682248dd7 0x135e22484d68ddb 0x1b9432ec2e30cb9 0xbfc03d82d48ddf)) (q (w 0x108c21f46f1860a 0x93412483f28de7 0xfdc12983f48deb 0x9cc13783be8def) (w 0xe8c126839c84df 0x1ba6374839284e7 0x182237cc1b90361 0xdc237dc25104aa))) (q (q (w 0x8b417846fd834e 0x12d41d5837c8dff 0x1c0620f83d50c12 0x1062381c3df0865) (w 0xecc11247058612 0xc6418782248e0f 0xe6c12586b48e13 0xcac19182248e17)) (q (w 0xb8c13d85ea8e1b 0x1c3e1d9841a8bd7 0x1062388c3d707e5 0x194c21c4713881e) (w 0x102420b471587ba 0x10240fc84368e2f 0xf7410084388e33 0x107c21f471b883e)))) (q (q (q (w 0x1c7e1da841a8e3b 0x19a40b384090a71 0xf2413a827707ee 0xf5438f83c7096a) (w 0x59c0cd4721883e 0x9d413b866a8e47 0x1c9620484188cd7 0x14e60ff82010a71)) (q (w 0x1bfa363c2c90d8d 0x69c38846ff8596 0x1c9e04780e08e23 0x1aa2394c3e10869) (w 0xe4a395c2970496 0x17f2396c22706f2 0xc12397c29b009a 0x89200ec239003a))) (q (q (w 0xdf41e342398dba 0xed41d481308e63 0x10040db83868e67 0x101c112473587f6) (w 0x1ce60cb83f68e6f 0x2b236fc6df0449 0x1cee11f80250036 0x1bc239ec41f0cd1)) (q (w 0xa6a39fc21d0466 0x8741a747418072 0x1d1605980e28e87 0xe4a3a3c09701c9) (w 0x9dc33f4749844e 0x1d2e13c83f28cff 0x1d3615383a90822 0x1aea332c2a70cc9))))) (q (q (q (q (w 0x197411246bb8436 0xa723a7c3d50df6 0x153e11b84110a9e 0x13823a5c74b0c6d) (w 0xf7c37247518946 0xb2c17946e5843e 0x1d5616582f08ea7 0x1a6e04882cb0d35)) (q (w 0xb2c199863505ed 0x79a3acc0910eaf 0x1bec2a9447588ea 0x105a37dc21b0496) (w 0x102420e475b885a 0x1d7e04784f08ebb 0x1d8621985eb0829 0xdcc1b883250c39))) (q (q (w 0xd9c1ed84328ec7 0xd9e20f83270826 0x1d9637f86270701 0xe023b3c22d0d85) (w 0x85a25bc25f096e 0x158c11686ff06f2 0xe941d483670ac2 0xc541ef855b07e6)) (q (w 0x85e2af8309064e 0xecc1f9842d0829 0x85c1b6861d06cf 0x15742ac855f0ec6) (w 0x85e2b285690ace 0x157c15983270acd 0x158c12f85488ed3 0xfac21d8433083e)))) (q (q (q (w 0xafc27a82a10ab2 0x157c0d384070682 0x152624c84cc89eb 0x69c20384f50829) (w 0x85c3b485670abe 0x85e2ae85690aca 0x13ae05b84eb0915 0x1a2a27ac2e70831)) (q (w 0x14e42ab85230172 0x104c219843b0842 0xf7c1fb83f30282 0x156c28682cb0aca) (w 0xc54194861d054a 0x85c2af8325064e 0x159c18485690aba 0x18741b385648a1b))) (q (q (w 0x15a4286836d0abe 0x73a1b3c5670aba 0xab42b241cf8352 0x85e2ae821706ce) (w 0xfca1b3c3a90735 0x14361ef84330826 0x157c19385650ad2 0x15741b0835b087a)) (q (w 0xdfa291c567042e 0x12fc24c84a3095a 0x158c12f83790726 0xdf411687210596) (w 0x15641d283a90ac2 0x15741a9855b06aa 0x85c29185650ad2 0x85e2b385230836)))))) (q (q (q (q (q (w 0xcd21bfc2e5081d 0x1ec07e45238172 0xd0c11240238046 0xd1e1b68343868e) (w 0x14ea29cc2b70c81 0x14ee2b8800d0016 0x14ea2abc3410871 0x6540c3453b800e)) (q (w 0x15760c881868ab3 0xc9a2afc0910c8d 0xbc22b0c31f0e22 0x14ea2b1c3390c6a) (w 0x1c406e453b8ae2 0x4f409940d981b2 0x7bc03e81ea8267 0x159e0b683f68acb))) (q (q (w 0x14522b4c0b701c5 0x15c60ef85bf063a 0x1ba2320c1170745 0x13b41ca4647897a) (w 0x5bc024468b8992 0x136e26d83fa8093 0x8e17f80230609 0xb02182c1190d15)) (q (w 0x3f40c5468b84ea 0x110c0f346e981fe 0x15c62b8856e8887 0x752316c62d03c9) (w 0x47432f47118116 0x6a41ff411d8246 0x197e32785cc8247 0x17221e5c37d0795)))) (q (q (q (w 0x1c861c5838d07e6 0xe8a36cc6d907fd 0x10e200fc01f0042 0x8d430e402187ca) (w 0x1da6126823e846b 0x8fa3b5c1b90115 0x107c318423f8496 0x1db61d983f28497)) (q (w 0x1dbe1e48279079d 0x13e602c804f09f1 0x14ca3b8c22d051d 0x8b41484773816e) (w 0x11a23bac59f0baa 0x14f20a7c14f080a 0x11a62c1800b000e 0x1c07f80fd0309))) (q (q (w 0xdc36a453d8016 0x11a236ac187030a 0x159436a4469801a 0x14f6006853c8dab) (w 0x6ca36ac6d503dd 0x1dde21c843505ce 0x4b6096809d03b1 0xfd20ecc1a707f1)) (q (w 0x97c145477987aa 0x98412e82c68ef7 0x86c10e835084c3 0x1dfe194836e8efb) (w 0xaee15a82bb0449 0xd3a2abc557034d 0xb9c376827b0c3a 0x10f421c86070f03))))) (q (q (q (q (w 0x6123c1c16902d6 0xa2a3c2c16b02e2 0x19a2145c2f10c4e 0x10e2334c3d50dc6) (w 0xfd2371c4350f02 0x7e421a47818752 0xdb23c3c4210812 0x97c19b4789834e)) (q (w 0x1e3615e82248f17 0xe4a247c353091d 0x136c1c9478f818a 0x1bc4002823c89b7) (w 0x52c1e0423d85aa 0x1e461d8839c8783 0x4ca3c9c46f02f9 0x1ee002807b03aa))) (q (q (w 0x81a099c03f0191 0x10ea102c2050222 0x8a103c6ed0402 0xb0a011c003004e) (w 0xce23cac21d043e 0x6f40e947978596 0xbfc12686a28f33 0xe601c81848f37)) (q (w 0x75c0e980790115 0xe601c81888f3b 0x1e7e15682bf09f1 0xb2c3a987510801) (w 0x50409e81888ea3 0x86c13585ec8f43 0x1e8e126841a8bdb 0x1e96184841b0b7d)))) (q (q (q (w 0x2c23d3c40b0449 0x2c2043c70d010e 0xeee1dd825504ae 0x1c620cfc07f033d) (w 0x3426c47198842 0x1ea6155876c89b3 0x19a20a8c1510ab9 0xd5c00e4669883e)) (q (w 0x1cfe1ab873e803b 0x1bea38ac41f0e29 0xd5c2a746fb84a2 0x1d3e20f874e8a9f) (w 0x81a0a7c0f9029d 0x45404342078226 0x3de07b811c810f 0x11a208ec21b0e01))) (q (q (w 0x6540ec44698b06 0xe40b581608b07 0x4640c44701830a 0x1409847ab809a) (w 0xe341fa47ad8116 0x8b42ec47af8716 0x49432547b18b46 0x1b1c1fd464b825e)) (q (w 0xa7e020829e8d8f 0x75c0e980790ed5 0x1ece24f87548ed7 0xf241e3804102b5) (w 0x1ba600686e88793 0x1c005800d0965 0x1d4c2d244b38b9a 0x1ede12f83c48f6b)))))))) (q (q (q (q (q (q (q (w 0x18de1f982850c6d 0x12a3dcc421086d 0xf8421c404b850a 0x1ef616583fa8f77) (w 0x40a3dfc16b03d5 0xe24003800b001a 0x6b60d684d88207 0x1b223e0c4210869)) (q (w 0x94420d46c9880e 0xb2c366425384a6 0x1f1605081d48f87 0x145c005800d0a15) (w 0x3a285c517000e 0x1714006800b000e 0x3400380fe801f 0x2c003853e8a2f))) (q (q (w 0x1f0a29fc599001a 0x13741fe47c386f2 0x120a26ec3790782 0x6a426e4483883e) (w 0x19be0a5866e89bb 0x7223e3c25f0b2d 0xf0609083c10cee 0xf0233bc25f09e1)) (q (w 0x8621e0c1a906f2 0x4dc1c1827105b6 0xf1420083fd048e 0xf040bc83950732) (w 0x12f418d83790296 0x11cc33084770cda 0x4de09081a90392 0x72604b808f0a25)))) (q (q (q (w 0x151a10cc2cb096d 0x91e005800d000e 0x1492011c43d0045 0x2442b64271816e) (w 0x17f20e4c1c90a1e 0xf060bd83838bea 0x1212123c5b7048d 0x170c005800d000e)) (q (w 0x5ec237828c88e7 0x11de02783c088df 0x1c9a242c7b308b5 0x10242df450f816a) (w 0xddc3de45f58b82 0x1ece02c80e48e4f 0x1a9e1d486a70f69 0x48a02ac0550809))) (q (q (w 0xe2c20a41238596 0x4842e947bd871e 0x1f260be85ff0aea 0x113219bc475066d) (w 0x1e12226c56d0392 0x13c0714475825e 0x52c23b4785817a 0x27604e80aa8f97)) (q (w 0x10623e6c3a9082d 0x49c3c847cf8652 0x64c0c885428f23 0xf5c13283cc8fa3) (w 0xd5415783728fa7 0x1f5e08c81848fab 0x1f660ff82010a85 0xf8421c86f70dd9))))) (q (q (q (q (w 0x150c09e87008fb7 0x16a43ed83d503b2 0x155a3eec3490872 0xdd43ec843d07de) (w 0x16bc194819306de 0x16a42d280eb0b62 0xb6e16d838687df 0x16942d880eb0efd)) (q (w 0xfbe1f785b28aaf 0x1f6421783b507e9 0xca41da841c8eff 0x1f7e2d285b10b5e) (w 0x10da2abc43d0aad 0x1f723efc7df0fb2 0x16bc20484070efe 0xfbc3ef85a50b62))) (q (q (w 0x106a1f7c5b30aae 0x155e1ef83b50e1a 0x3bc3bfc2bf06e9 0x19f42ca86bf09f6) (w 0x16942d885af0652 0x2d40f2848108a2 0x6a41f7852903ee 0x15fa1f7c57f0ada)) (q (w 0x11323eec56d0352 0x11442f7444d817a 0x77c235c46b08f2 0x15fc1f785130392) (w 0xd242d243ef8ada 0xecc3ae854288f3 0x187419481910326 0x16a42d885a50b5e)))) (q (q (q (w 0xd041d981d88ebb 0x16c42d781d98c3a 0x1d762d4875d0b4a 0x7dc05a84bb0a1d) (w 0x1d7428984790a52 0x15b42bf87dd07de 0xc8415d40b58b66 0x18ba1f7c36f06e2)) (q (w 0x89223cc4590c26 0xa061fb86510502 0x52408f811b0349 0xd54306411f828a) (w 0x6961ef82248293 0xb6e1fe82db0801 0x112422b84e901f6 0x2fc20240fb888a))) (q (q (w 0x15c02a44058182 0x15e1ea83f680ab 0x199a140c2e30501 0x120c21a844586ee) (w 0x52c2d6841f07aa 0x184c33081e90286 0x115e15683f88893 0x18fc1ce84450d6d)) (q (w 0x46409086550b56 0x2f4317862d08fa 0x11162d781a90652 0x3ac071879f06e9) (w 0x112429484590692 0x2f422281f303ee 0x6a42d7844d0652 0x51408244458ada)))))) (q (q (q (q (q (w 0x71c04a817900aa 0xc6c22880e101c6 0x834317847f0902 0x7740ed80bd0412) (w 0x15042d3858f088a 0x2d42ad856d0afe 0x2562d885a50b66 0xf3205ac61d06dd)) (q (w 0x1c1a0e3c16702e2 0x8261fb83f907c6 0x824106c2b70f19 0xf8e37b86e28413) (w 0x111619d81f30875 0x1e72224c4d7074d 0xcac20d444d8232 0x4943ce447d875e))) (q (q (w 0x135e02c85fc8977 0x10ea287c71d0b65 0x64c20980f10fb2 0x1bf41fb83f3032a) (w 0xc7c1a283df0566 0xf4c2d483270652 0x16cc2d885af0b4a 0x16ac1d2872c8a27)) (q (w 0x165435e83f3053a 0x17f402680590f3e 0x11fc24084bd08a2 0x16940a580bd03ce) (w 0x143c2d6857f0ab6 0xc9c1e944518b5e 0x16bc22885a907be 0x1d8a228c5a50b66)))) (q (q (q (w 0x11dc3cf84fb01da 0x7dc10585290782 0x156c0a585af08a2 0x16942bf85a90a26) (w 0x16c428785ad0b66 0x11460a185588417 0x47223fc25f0ce9 0x1c1a240c61d06ba)) (q (w 0xc9c20c841b080e 0x183a27dc5a907be 0x10f4219861d06b6 0x69c3e883f68a1f) (w 0x13ec28784070812 0x16cc2d285a90b5e 0x5f2289c5b10416 0x69c1fb818d089a))) (q (q (w 0x16bc28784070812 0x16cc2d880950b52 0x164071845d0636 0xd542ca85130ab6) (w 0x15fc2d2820b017a 0x25427d85ae812b 0x2562d985a50b62 0x17fa105c0ef07dd)) (q (w 0x1aba1f7c14b0886 0x106a0e5c0970396 0x113611284438772 0x13ee0b9816d0f01) (w 0x11620a9c15301f9 0x112e2b482cb0896 0xe8201ec43d0079 0x33c0f6450f8762))))) (q (q (q (q (w 0xcb2067c43d01a6 0x106420b82e304aa 0x144e196841a81a7 0xac41da819907f1) (w 0x11ee23d85788a83 0x145a2adc0910f65 0xe343e045178016 0x1e4056456d871e)) (q (w 0x106420381b100e6 0x1c9426c87250052 0x127c3a940298f7a 0x154225407988b6) (w 0x58c201806d020a 0x1c9401484190362 0x16442a285b50346 0xc243da40298a56))) (q (q (w 0x77424f802900ab 0x13bc0e5845b03b6 0xf6c386844c8053 0x5ac203815f0a2e) (w 0x15b438c8439086e 0x7f406781eb007a 0x2c06140cf887a 0xf841fb4105801a)) (q (w 0xf7c21c41b1832e 0x101c1d986ed044a 0x72e21e84190836 0x1c3437686650a19) (w 0x16f40e5832b0646 0x170421e81fd0ada 0x6b60d881ac8657 0x68c2b780970051)))) (q (q (q (w 0x6b4014c1bb0a56 0x16dc2de82b10a82 0x17041ab832b01e6 0x101c0328208835b) (w 0x1c9420c80ad048e 0x1dc03880550b6e 0x10f40f6803d0186 0x91a02ac54106ae)) (q (w 0x152032c1fb03f2 0x25c277845b093e 0x1562a080650a56 0x15403b81d50add) (w 0x1940f6803d0186 0x33c07985bd0a82 0x85c21e85c1035a 0x177202ac3570b4a))) (q (q (w 0x1efa038c5e107aa 0x1d4a03bc43d03f6 0x1542df40cf8bf6 0x7ac01e815e80ab) (w 0x6641fa403d887a 0x1541ac41ad876a 0x7ec3dd405585da 0x155c0d641b1887a)) (q (w 0x7b61d686b4835b 0x2c195c0fd03a5 0xbac039444b800e 0xbae22084d080e7) (w 0x16dc2ab83e1048d 0x10e438786ec889b 0xc7439285bd089a 0x3cc0fe85b7087a))))))) (q (q (q (q (q (q (w 0x16fc2e080550b4a 0xfdc15b834e81e7 0xf840cb84070aaf 0x15b621e81b10e52) (w 0x10f428b810503e1 0x15fe0fd856c820b 0x6b412380650ad9 0x16dc18e87250b7a)) (q (w 0x155a2b6c0e90b4a 0x1ca41f081b105ce 0x16fa2abc197087a 0x1542e080f30ada) (w 0x66432481d680ab 0x16e414986bc81e7 0x50c09083d5079a 0x1f2c23b844f0b76))) (q (q (w 0x16f404b818f009e 0x17042c0856f09fa 0x15404a8217087a 0x17dc0fb84788527) (w 0x15bc29581bb0b02 0xa4c074856d812a 0x48a149c35900aa 0x16fa2c7c62f0cae)) (q (w 0x8043dd42938526 0x169e0a0819a8b2b 0x1c3408c87250f39 0x16ec18d87d302fa) (w 0x11dc3e5845d0286 0x16ae21e804f0f0a 0x16b62268739048d 0x1ab41ef81b90869)))) (q (q (q (w 0x102439287cd0e1a 0x10f40d682b10b5a 0x13f40c785aa8bef 0x16042e082170bee) (w 0x16f42df865f00aa 0x1a2a149c29306b2 0xf541e680570dee 0x7d407d45fb887a)) (q (w 0x48408d811f03ca 0x16442a285b50ade 0x27c0eb40fb828a 0xc6c0be811901f6) (w 0x1f2c1e086130cc2 0x135c0c7845908ba 0x16042cb84fd017a 0xd5c02a821709f2))) (q (q (w 0xa84146411b8526 0x1c7c1e685ad04b6 0x10f418e8725089a 0x16fc08fc3570b2e) (w 0x52c2dd85c10b7a 0x184c24b81e70286 0x135c0fb845908ba 0x165c29581bb00b2)) (q (w 0x85c08d80e90b02 0x156149835700aa 0x10f40f580770a2d 0x3a626c810480ef) (w 0x41600180050191 0x1c3401587a70831 0xd3421b4087810e 0x10f420481ff010e))))) (q (q (q (q (w 0x1c343878224810f 0x22401780b08237 0x193c386811b043a 0x51601b82988163) (w 0x193c386871f0161 0x324099814483d7 0x1f42fc40c9820a 0x2c4044809c80fb)) (q (w 0x4a4327870d0236 0x169c1f9409d83d6 0x136435640b187ee 0x416327847d0772) (w 0x95c35681d1015d 0x1064203822508fa 0x4ce327870d0836 0x80421e834d0041))) (q (q (w 0x84099879c8043 0x1cda099c1110216 0x1c9420d8419020a 0x1e72082c64f0e1a) (w 0x3f209ec41b027a 0x4f43ce800b000e 0x136422541458c9e 0x35c053871083a3)) (q (w 0x7440948107008a 0x1161a6864f028a 0x340eb813b0151 0x11602280850132) (w 0x112042c1010655 0x1f6c2ab40458c9e 0x84c2a540a7887a 0xac42d640a98422)))) (q (q (q (w 0x21e2db8087035a 0xf63c383d50079 0x2741a682a70a19 0x16e204ec43d0396) (w 0x48424f80d78d4e 0x13c3a3844f08b6 0x25c04384fd031e 0x35a080c3590b4a)) (q (w 0x63c027844f0242 0x16b206bc5a5012e 0x15fc0148065007a 0x35c27e81ad0562) (w 0x14ac277845b093e 0xd642e085bd0202 0x16fc2db821700aa 0x272014c5a50ade))) (q (q (w 0xa9c058403d83fa 0x1c640d8844d020a 0x116431983350676 0xf429581bb0ad2) (w 0x17dc16584fd009e 0x1541ac85c10b7a 0x16fc2d285b7042e 0x3ec0be40298052)) (q (w 0x63c02787cb08ee 0x170405e808709fa 0x198418d85bd0b7e 0x1abc22c845d0c26) (w 0x160405e821700aa 0xf62d2856f0052 0x11406c812b0191 0x9f4142879d048e)))))) (q (q (q (q (q (w 0xd3421b84390bea 0x10f409981050436 0xa402a85c10b7e 0x11e42774087807a) (w 0x16040fb80bd0b4a 0x21e043852b0052 0x16dc0c785ab0b79 0x17dc2de409d8b02)) (q (w 0x16dc10b809d09fa 0x15bc2e080b18b7e 0x15b2043c029010e 0x13f201ec029007a) (w 0x4e409d809d00ce 0x1f42a380370f3a 0x4a4082804501a2 0x85c10081ff048e))) (q (q (w 0xa402a85c10b7e 0x81201bc03d010e 0x21c01e80370162 0x46a014c3590052) (w 0x185c21c834b069a 0x16dc21e85690a56 0x1a4c3714037889a 0x1acc35e8065007b)) (q (w 0x5f408c81210b72 0x113401b845d0636 0x16fc18e85bd0e4a 0x165c02c85b7087a) (w 0xde2b7858106ae 0x1c9403280a7048d 0xc442df85b7035a 0x63c2de84fd0a72)))) (q (q (q (w 0x16dc2e08037031a 0xde2c082170052 0x2bc0eb80190e65 0x16fc18e860b0b7a) (w 0xa401b8019813e 0xe0c0be403780aa 0x16e401e86bc808b 0x113402281190242)) (q (w 0x16fc18e87250b7a 0x165c02c85b7087a 0x47a01ec56f06ae 0x14ac2fd85690c76) (w 0x91c100816d02d2 0xc7439285bd0e3e 0x7cc1f785bb0b7e 0xd5c2cb8059007a))) (q (q (w 0x85c02a8019017a 0x662e08029006e 0x6b422683e30b59 0x16fc2db843d0e4a) (w 0x6342de85390622 0xf62db818f09fa 0x47c14687c70b75 0x11740b482a1092e)) (q (w 0x6b42fe82470b5a 0xc4401e85bf0e4a 0x63c2de84fd0a72 0xdc2e08019031a) (w 0xa41ab859700b2 0x123200cc2170b6e 0xa60058007001a 0xde10081ff08d1))))) (q (q (q (q (w 0xf619180890155 0x1222022c4030245 0x1560058007001a 0x1af2033c3770d69) (w 0x340e8407d87be 0x1b0404c80fc810f 0x1a6a044c1d503a6 0x172402a404f809e)) (q (w 0x38c253878a80ab 0x27e116855e813b 0xf3a053c3d50791 0x8dc2f940b182b2) (w 0x26604c868e8193 0x1e72013c0270261 0x5ea068c6ad0f5a 0x14b401440d78c0a))) (q (q (w 0x141c02985a08053 0x12e0ba804a81b3 0x1e0a01bc1fd006d 0x107c05340fb8226) (w 0x3261ab80c8814f 0x112203bc38d00ed 0x44c1044101870a 0x41e08987da820b)) (q (w 0x4f203dc08100f5 0x1ebc1404081821a 0x4160cb81048237 0x145a083c201020d) (w 0x2e429b411f82d6 0x1ec4028855e8253 0x16cc284851f0b46 0xf2c0c0829a8257)))) (q (q (q (w 0x4ce08684ba8263 0x1d0209dc6ab0d59 0x1484112413d8082 0x88413c8680828b) (w 0x5662a982970436 0x5ae10f82a70289 0x22c0de81b90875 0x120c0b480a68117)) (q (w 0x5ee3328296814f 0x5120bec3130e7d 0xab418a830d0626 0xe2c1c683f2835b) (w 0x72e1bc84da8363 0x1a0a0e8c2650d05 0x744208868107ae 0xbfa0e8c67d0626))) (q (q (w 0x8cc30e41d385c2 0x7d6001826a83d7 0xfe412c813f0059 0x4fe11386f0805b) (w 0x7c2102c3a90e15 0x172411242098df2 0x14543e3875e8427 0x1392119c56f0b76)) (q (w 0x9dc0e3825984f6 0x2e40fb8336838f 0x16ec29587c70296 0xa1610d87428503) (w 0x1a8a093c1270a1d 0x1eca149c2df05c6 0x486090808f039a 0x8f20e6c3b507e5))))))))) (q (q (q (q (q (q (q (q (w 0x1b4214cc6a30526 0xab41fb86a904f2 0xc46286832685ff 0x85a18dc0910c49) (w 0xcae0268053030e 0xbc219bc61f05e5 0xe240d342f18c8a 0x168c02985088697)) (q (w 0x8b43c78290869b 0xe0e31182f68523 0xe2620a83b30c39 0x9c21dcc093066d) (w 0xd42138c0e10bde 0xd461a9878904b2 0x11ba1e0c05101c9 0x1f21e4c25f0296))) (q (q (w 0x1e6420c407d8566 0x6be0d787c4879b 0x159a1e7c059051d 0x101c35b43e387c2) (w 0x3bc166837487df 0x112637383388823 0x189c37f444b8802 0xe0c073444d8ee2)) (q (w 0x19c42f5841881cf 0x10a237c43d0382 0x11b4044818302fe 0x71417940438372) (w 0x114c24f820f03ca 0x148c25784a9090e 0x64021856f0596 0x7cc0c685a501a6)))) (q (q (q (w 0xc2429580b90676 0xf1c11940438832 0x117c17d81d506fa 0x894141804306ae) (w 0x6e420c86c90cfe 0xcec3768581048e 0x10d4219806507c6 0x17041fb85b7087a)) (q (w 0xfcc1da876d0d7a 0x13aa021c5bf0b7a 0x1961ab859709f2 0xfec27184610d21) (w 0xde403285a50596 0x14ac2dd833b0a2a 0x1dbc21c82170032 0x59c0b681910042))) (q (q (w 0x91c112810506fa 0x10c2018409080e 0xfcc3b685b9076a 0x16fc21e83f70d7a) (w 0x862de85b70b82 0x17042df86dd069d 0x842db85eb04f6 0x16ec25b85968087)) (q (w 0x101c16584830cca 0x16e4021843306fa 0xa8427d820101f6 0x16f42d282530dc6) (w 0x10f42db85c10b7e 0x6428940438042 0xfd43b08193080e 0x11bc0218247076a))))) (q (q (q (q (w 0x16fc21e82530dc6 0x842de85b70b82 0x106c129832c8087 0xed41fa81930032) (w 0x8b40e585ba80cb 0xfd42dc85fb074a 0x91c0b684fb02d2 0x834332859700ca)) (q (w 0x10cc20184070596 0x10c19d84390ce2 0x16dc2e085bf087a 0x10e2d280210b7a) (w 0x10f42fa846f0869 0x842db85c10b7e 0x15c409085b88113 0xbe40eb83a10ade))) (q (q (w 0x19428a859705f6 0x85c00c841b0cca 0x1d8409c8193080e 0x16dc21e83b507ea) (w 0xe4436340658b7a 0xf3c14685b90022 0x111c24b869300be 0x116422e81190cc2)) (q (w 0x15142da87b3089e 0x4612180510542 0x67c16a807501a9 0x3d4008808d0606) (w 0x642f586f5050a 0x64421c86e3042e 0x10f40c6816d02de 0x19942cb84fd0806)))) (q (q (q (w 0x22403282470086 0x16fc2e08407041a 0x462db85bd0042 0x16ec24b87c70519) (w 0x1a2c2b4865308ba 0x41c37b852b0dc6 0x13f42cb80510022 0x10f4203820d0cca)) (q (w 0x91c15085bd0b6e 0x16fc2e0802100ca 0x1342ae40118112 0x16ec140809d042e) (w 0xd5c2cb837d0906 0x160429580430172 0x7ec27d82010676 0x4421a84330c0e))) (q (q (w 0x840448065048e 0x17042df843d0b7a 0xfac20b85be8023 0x89200cc5bd0022) (w 0x16fc00c840704a6 0x442de83df071a 0xed420b40198b82 0x1c7c39282468043)) (q (w 0x1c241ac40438e1a 0xf7c14485f50832 0x1704008838d0b7a 0x27c2d2405f8b7e) (w 0xc642dc80530612 0xe7410b841b09fa 0x64c0cc8225022e 0x841fc84070272)))))) (q (q (q (q (q (w 0xf5402f8247076a 0xf7c02185150032 0x441c685bd07c2 0x13a02fc5bf0b82) (w 0x13f40c982170f4a 0x14541da854107f2 0x1ed2027c3570b4a 0x1c640ff82710c46)) (q (w 0x10640698309086e 0x14542d28091087a 0xd5c02782470bea 0x64021805f0b2e) (w 0x16fc2de83e107be 0x46008838d0b82 0x1c7c1ad83610621 0x18dc06e4019887a))) (q (q (w 0x15841bf81c10386 0x105c1b1835b06c2 0x11241ff40438836 0x167c2d7825f0596) (w 0x136438d83e10bb6 0x7bc03b80b30346 0x10dc201835506a6 0x10f421c8621023e)) (q (w 0x1752027c0110692 0xde410b857708ea 0x19541df847f0246 0xce425584a90cda) (w 0x1c6c2ed825f0596 0xd5402a859f0b12 0x10dc201843907a2 0x13c04a8349087a)))) (q (q (q (w 0x162405e801106a6 0x3b4016404f809e 0xdd41d9824101d6 0x3f40d3822504e6) (w 0x1c0058407064e 0xf8408184b3001a 0xd541a9804f07be 0x10f421b84390c42)) (q (w 0x62016c0110692 0x175a027c43d0c42 0x19e410e837903da 0x100c16581170366) (w 0x1c42d0825f0b62 0xd541a983d5009e 0x10f421b843907a2 0x17541d886b480bf))) (q (q (w 0x86c12f867906f2 0xf441f385db022e 0x16bc165859f0216 0xc9c221821280cb) (w 0x1784203806507b6 0x10dc201802d00be 0x18841aa83530872 0xb621e80110692)) (q (w 0x85c28d80590d35 0x20409983090652 0x167c201858f0aee 0x1de2c480bd06aa) (w 0x8b410b81270ba9 0x189412f866f044e 0x146c1ed80910bb6 0xc24194832707a2))))) (q (q (q (q (w 0x2f403b84190866 0x1542f0859f0b12 0x25421e862106aa 0x14f203bc01106a6) (w 0x19bc20a821707da 0x14fc007832704be 0x2061e883550042 0x4942bc8097039d)) (q (w 0x85c0c987010232 0x1c42d0825f0cde 0xd5405e80810966 0x642c5408187a2) (w 0x1c0c219808108d2 0x25421e86210e7a 0x206008807706a6 0xed41f983610835))) (q (q (w 0x163c043853a8113 0x18840448037017a 0x8040f9843d0692 0x141a043c42f0806) (w 0xa8415f822d0d86 0x5041d683f70bae 0x1e742c78578813f 0x2f404f83f50272)) (q (w 0x21c25985a10b16 0x1dc0408403085e 0x7cc0fe8201012a 0xd241aa8353005a) (w 0x188c1e0402d8022 0x1474283809105ee 0x89c1ba80eb01da 0x175c1d5839b0e16)))) (q (q (q (w 0xb2c08b867906f2 0x69c1de825f044a 0x1c42f085a10dca 0x100c204840d0b62) (w 0x19c40ff83d1086e 0x10f41a48621005a 0xb6008835506a6 0xdd428e80ef0a0d)) (q (w 0xeac38586910d7e 0xde425785d708c2 0x89416586790672 0x100c2068117034e) (w 0x19a405b85b10b9a 0xb1a03bc5a104be 0x18cc0f38339029a 0x8bc114833d0c26))) (q (q (w 0x1afc2a5809d08b2 0x20612f80b700a2 0x1164043c6330f2d 0xafc208851d0d22) (w 0x7e42c580810a0e 0x97c03b843703e6 0x19c41e883df00e2 0x15442d085b10b9a)) (q (w 0x177203bc0b70b96 0x19dc27881430d72 0xeec28e80910c2a 0x7e41f9867b0b16) (w 0x4340f98431037e 0xde42ee40818676 0x47411682cb09b6 0x19ec20183a50bae))))))) (q (q (q (q (q (q (w 0x27e2d0843507e6 0x141c10b84510785 0x13402880590cda 0x97c245809d0956) (w 0x20404f83d100e2 0xcec30e835f06ba 0x16c42e6843d00ee 0x2dc1aa85a106a6)) (q (w 0xfe40c9821680ef 0xd7404e83b700b2 0x12cc02f833b0c3a 0x16842e683e100e2) (w 0x17e21e877706aa 0x12ca040c3550901 0xf8c1f983f70282 0x100c39384b4813f))) (q (q (w 0xd5421e80810866 0x27c15983530b62 0x97c2ee40818b9a 0x198424b8081051a) (w 0x14435f845908ba 0x27c15082bf0a0e 0x3ca040c3550b42 0x141c0468579057e)) (q (w 0x116435f80e109de 0x1c4259825f010e 0x1dc02f808102e6 0x14d42d885a1016e) (w 0x140202fc35506a6 0x15640c584f7025e 0xefc1e183790286 0x13bc19c84ab0cda)))) (q (q (q (w 0x1afc12f804d0596 0x1c60718059042e 0x1de04a87190a85 0x1c4040c4a70671) (w 0x1c92038c2cb04be 0xd5429f8087864e 0x1c4043800e813f 0x10bc0108077013e)) (q (w 0x5cc1ef83d50862 0x17c1a9838d07a2 0x80a043c011005a 0x188433880d381d2) (w 0x1c9406940d5887a 0x34e06a835b0f7a 0xd7415982b90dbd 0x224069811307c6))) (q (q (w 0x44016805f087a 0x35405b808681ab 0x842178088810f 0x1f3436b852e8043) (w 0xa429887250612 0xf440b983d5085e 0x13cc05e87668113 0xa8415f85250a5e)) (q (w 0x34c1f181fb09f6 0x149c29480210112 0x17c1aa8353010e 0x1b32010c011005a) (w 0x1db430e408786f2 0x10f4315843906ba 0xd6c21683888113 0x3c05b807081a7))))) (q (q (q (q (w 0x10dc204804f0052 0xf841ea83d1087a 0x18ac069805f0112 0xa602f8089087a) (w 0x3a403b84090711 0xd4c04a8019064e 0xf8400c809e809f 0xf7c027802907be)) (q (w 0x84315808907c2 0xb4008843d00be 0x8603c86908033 0xc24194851b0122) (w 0xa61a985af0832 0xf6c1f2806500a9 0x93c1248068809f 0x1afc1cd804d0a0a))) (q (q (w 0x175423083af01c6 0x19e419c8379095e 0x5d42ed811704be 0x110c02a83dd02e2) (w 0xb2c0278213064e 0xa42018409080e 0xd542cf85c907a2 0x2ba014c3530b5e)) (q (w 0x146c28280ef0056 0x38434886bf011a 0xcec38a85da8057 0xce419a825b04be) (w 0x3bc15a8374809f 0x146c282861d0426 0x172434886bf0056 0xddc1e385da8057)))) (q (q (q (w 0xce41fd825b04be 0x146a02fc6330cc2 0x1164348802b0652 0x100c20382cb00be) (w 0x10cc1ad841880bf 0x167c2d7802900be 0x643b985330bc2 0xd541a9843d005a)) (q (w 0x158435b40198022 0x1c1437f40298752 0xd542d180290bb2 0x16cc2f285e30ba2) (w 0xa6008801906a6 0x894205871f0aa9 0xf641eb83270e1e 0x100c1fd8377078e))) (q (q (w 0x96c12f85df0052 0x18cc330849f0672 0x168c21e845908b6 0x178c16585d106aa) (w 0x641a985b30bca 0x1cc05540298022 0xca43e780ef03aa 0x23428f857b0a12)) (q (w 0x38434884ef0d7e 0xd542d185370052 0x179400883530b66 0x69c1ba40298032) (w 0x24428f80eb007a 0xd0c1a985b3011a 0x17442f185e50e1e 0xfea016c0110032)))))) (q (q (q (q (q (w 0x1ec4330863900ce 0x1afc3618459045a 0x178c15082bf0a12 0xe6a01ec5b30b46) (w 0x8b43d883770c72 0x198407383fb044e 0x384284845900a2 0xb401e837501da)) (q (w 0xd542d1870f0686 0x17942f182cb0ba2 0x4400c83530b66 0x104c021403d8052) (w 0x178c2e88403007a 0xa400880190bca 0x24403c868c807b 0x10e18483290a3e))) (q (q (w 0x14428480ed0efd 0xb41a187b101ce 0xf4021870f0d6e 0x17441aa85a30052) (w 0x16cc2f285e30596 0xa6008801906a6 0x177c0aa87b3042d 0xfec0d1837903e2)) (q (w 0x1274230866107fe 0x17643d882f7094a 0x100c36d85a3087a 0xb2c1aa802d0832) (w 0xd4c2d985e50bc6 0x163405b85370166 0x640088029017a 0x11c0ca806a805b)))) (q (q (q (w 0x14402c8509042e 0xc9c28f869b009a 0xc241b183610652 0xa405b8537005a) (w 0x168c2d985e50ba2 0xd4c1aa80190bc6 0x45c38540118022 0x4ac1d485610033)) (q (w 0xa619483150612 0xa6c113804d0abd 0x1d2201ec687005b 0x13425085f3097a) (w 0x18e434d875306f2 0x9942ef874b074a 0x196c0488029007a 0x16cc18f83090022))) (q (q (w 0xacc194851f062a 0x178c2e885e5064e 0x2dc02140298b82 0xa429b83150b66) (w 0xe9a014c5c10bca 0xa420d403d85d6 0x89c3ac40438bca 0x18c077829d0a3e)) (q (w 0xcec15681490022 0xa42f185c10cfa 0x52439d80f0808f 0x9dc11282e9068e) (w 0xab402183b30d52 0x174433e86db0022 0x178c2f280290b82 0x15a4379852480bf))))) (q (q (q (q (w 0xa7402680658bfa 0x9ac1a3804700be 0x12bc23082770d9e 0xab4354825b0666) (w 0xb2c19d86db0022 0x17942d980430766 0x178c2e0867d0ba2 0x4403240478052)) (q (w 0x441568347009a 0x17442f280430766 0x19601485e30b82 0x1da402f801b00d1) (w 0xfdc0258065053a 0x9ac2578461008e 0x1b3c13b82cb0666 0xecc1a386a904b6))) (q (q (w 0x19f419d86db0086 0x178c2e88011055a 0x16cc01485c10bca 0x11e13b82688037) (w 0x18cc19a81290b19 0x15ec04b82f7093a 0x145c0ad817f079a 0x73434483cb02ce)) (q (w 0xdf419d86b104b2 0x1744008836d0db6 0x17942f182cb0052 0xa420c405f8b82) (w 0x89417380658bca 0x1764116804700be 0x6c2d185d10db6 0xa4008836d0efa)))) (q (q (q (w 0x17042f285e30b66 0x17e21180b0808f 0x17c2c6804500c9 0xbdc12d849d0cc2) (w 0x11616580970eae 0x6f41e581570275 0x103c358825904ee 0x15ec03282e7044a)) (q (w 0xcec3be8047008a 0x1b6c2ec822d06fa 0x17042e8801106da 0x168c2f285e30052) (w 0xd0a022c5b30036 0x441b680450e1e 0x178c01485c10ba2 0x21c2ef40458bca))) (q (q (w 0x16cc1f483a50596 0x176419d801b0b46 0x1744008836d0db6 0x17942f180290b82) (w 0x75c2bd4045808a 0xb2c17b808d012e 0x127c27683970232 0x17641168771092a)) (q (w 0x13402183a50752 0x6c2d185b30bca 0x10e2f180450542 0x1b62023c011087d) (w 0x6a417b849d0cc2 0x17e01485e5012e 0x102c06881510a79 0x106c36d841907e2)))))))) (q (q (q (q (q (q (q (w 0x1ba2032c71f0846 0x15ea003c00b000e 0x17440d3805f00ca 0x16340148043008a) (w 0x16cc02382cb0846 0x2e2e085e50bc6 0x2c11686db0bb1 0x168c2d980290bca)) (q (w 0x1762005c5e30036 0x178c113822d06ce 0x6c2d185b30bca 0xb2c362877a8087) (w 0x16cc01484150806 0xde402182a10b46 0xae408b86e10bb2 0x2c2ef801b008a))) (q (q (w 0x17e2e085e50bc6 0xe4c25f84990ef5 0xa842d1805f074a 0x1b842ec83790086) (w 0x6c02282b9022e 0x17942f1800b0bbe 0x54c212400b8b82 0x62421f832b0046)) (q (w 0x44026834d042e 0xab42d182bf0a12 0xb8420a83f105a2 0x2c2e085d1034e) (w 0x6e2f180290bca 0x6dc11880f7029d 0xcc1c2816500de 0xe4c2f383950d2a)))) (q (q (q (w 0x1edc1df83fb0802 0x131c33084ed0672 0xde424984950c66 0x6c146402384be) (w 0xa841de825f0046 0xe9416285d90b46 0x1c3c24782e1082a 0x17442f181a7055a)) (q (w 0xa42f2800b0b82 0xafc02885088037 0x17042f182ad0b46 0x173c0d5837a8067) (w 0x96c1e5814303d2 0x8ac11883390bd2 0x1b0c309863309da 0x17f405e845908b6))) (q (q (w 0x12d4211858d0066 0x1a841d2801b0bbe 0x123c16282e1082a 0x2c38785d906fa) (w 0xacc15085e50052 0xab42d182bf0a12 0x17442f181a705ae 0x18f41e0401b8b82)) (q (w 0x1b6c00d403380a2 0x6e2f185e50052 0x1b6c14c801d0c31 0x17042f1870f06da) (w 0x2c2f280290022 0x13d42f240438036 0x442e0801b06da 0x26c07840458052))))) (q (q (q (q (w 0x18c20c840f0386 0xa6c031802f0086 0x1141a882250cd6 0xa6400e8373068e) (w 0xdb420d83b50db6 0x1c3c2e880110036 0x179401485c10016 0x444389402f8bc6)) (q (w 0x18c017805b0336 0x8941a8866b0536 0x106c14c83b5008a 0xdcc1b683470db6) (w 0xa4005870f0036 0x17042f185e50ba2 0x10a421f400b8022 0x13f43e585ba8037))) (q (q (w 0x99c00d82868053 0x74008800b0212 0x108401485808037 0x17414d82770872) (w 0x634008801b0012 0xf8c0c88217003a 0x59c241816f0016 0xdf42fa8225048e)) (q (w 0x19941d983b507da 0x1ef420d86db0832 0x6e008800b07a6 0x19f40d8817d0c39) (w 0x7600585bf055a 0xbe20a85f5048d 0x69200dc01b0039 0x6c1fc83f70766)))) (q (q (q (w 0x2c00e87bd0cca 0x7ac00886f08037 0x1ef42de80c706da 0x44005801b0bc2) (w 0x178436e800a8037 0x16ec09b856e8087 0x1162da85910b72 0x6c02186dd0039)) (q (w 0xec2a3401b8016 0x28c05085f302f6 0x1daa00ec5b705fa 0x19fc21d82d500f6) (w 0x19941f9817b060e 0xf8c0d782468087 0x1762de800b0876 0x75202fc2770e5d))) (q (q (w 0x118402f805d0116 0x10c11383930982 0x78418c800b06f2 0xe94384874d0b72) (w 0x19941f983b50826 0xc3c2de801d0b6e 0x11aa00ec011062a 0x742b8856f011e)) (q (w 0xc5418e85bb0a2a 0xf8c0cd401d8036 0x43c08982468087 0xf7c00e405d822a) (w 0x1742de800b0e12 0x91a00ec01b062a 0x2c3c387c103f6 0x71c098819a80bf)))))) (q (q (q (q (q (w 0x7439e841f04ca 0x104c1da805f0b02 0xf7c3a683f707e6 0x16f402e87090cca) (w 0x2c0088315061e 0x60c320401d8036 0xf8c30d843a80cb 0x194033c19b0222)) (q (w 0xf7c1fb83f3075a 0x89411b80c903a2 0xc4c0d881450c3a 0x16fc2f082ad061a) (w 0x6e005801b003a 0x1c8c00ec37d0905 0x60400e40658016 0xfcc1db86f700ca))) (q (q (w 0x19ec37a8159053a 0x6c4008867d0c3a 0x2c2f085bf055a 0x234056851c803b) (w 0x33417b8083014a 0x121c22a849f041e 0x2e429184af0952 0xd2419d853503ee)) (q (w 0x115c0c6824f044e 0x18741a28553049a 0x6c4008800b0cfa 0x2542f085bf055a) (w 0x78404a82cb03c2 0x159434c80c280cb 0x16fc156801103de 0x6c032858b0bc2)))) (q (q (q (w 0xf5421584310692 0x16fc005867d003a 0x6042f640658bc2 0x115c032813d02be) (w 0xf841ea8553049a 0x6c41a2861d003a 0x16fc2f082ad0cfa 0x105200ec00b0022)) (q (w 0x1961f88665080e 0x4409e846702c1 0x192035c1670016 0x19600582ad00ba) (w 0x1e8420e84070425 0x68415482a50302 0x1ac03285bd033a 0x1ae00e800b02ce))) (q (q (w 0xaa415286dd0425 0x2a038c00b0b7a 0x16c14f40738d92 0xe0ae81610006) (w 0xfd403cc3b500bd 0x1ebc039866480f7 0x1ce00e807100d6 0x20e1f081690875)) (q (w 0x1cc04184670005 0x1ebc332840707de 0x6c005801100e2 0x1aa2038c06b003a) (w 0x4f41ef83b304d6 0x1ce34b83f707f2 0x16ba043c4150039 0x5426140898596))))) (q (q (q (q (w 0x128c1cc813505ee 0x137c2708263097a 0x17541bc83fb0996 0x15342c985c70bb6) (w 0x21c20180890b5e 0x1da407f824300da 0x9ac11386a50d52 0xcec0a1813d0aa6)) (q (w 0x1cc2de836d068a 0x6c00e806b00e2 0x154a00ac00b0022 0xd1400a87bd046a) (w 0x1c403985bd06da 0x6c005801100d6 0x92c0054015803a 0x1aea035c5bd002a))) (q (q (w 0x1ea433282250d7a 0x6c00e80110dba 0x54005806b07aa 0x1ebc03281b0802b) (w 0x5600e806b002a 0x1960d882ad00b9 0x13b410b87d70729 0x1a4430a845b0296)) (q (w 0x1ae295851506f2 0xaac00582a70471 0x1b4a036c01d00ca 0x1a5c1fc83df0766) (w 0x1052038c05707ee 0xfb420d40738bea 0x19c41f18246810f 0x1372045c00b0872)))) (q (q (q (w 0x15bc0ee81db0202 0x85c06880450a8a 0x102412381630322 0x108420c85810806) (w 0xdb42dd85b90116 0x120c135826d04ee 0x1aa41be83b50d9e 0x21c3d486bd07e6)) (q (w 0x2c008806d00e2 0x5600a801d0036 0xdb420c84290c61 0x7400a85bd0022) (w 0x1b7400e40458016 0xaa415282130016 0x5600a85bd008a 0x7605b808109dd))) (q (q (w 0x1162f083250b79 0x5400580110df6 0x116426386ea80db 0x21e2af851c8103) (w 0x3c421b81fd012a 0x1a7c11282cd05ca 0x54184801b00b6 0x2c30e8371009a)) (q (w 0xab4008806500da 0xc84043405b8b7e 0xfda043c04d0612 0xf7c14380eb0092) (w 0x12630e8225065e 0x16c02480870b61 0x89c00d86a9002a 0x18741b8829b0d0e))))))) (q (q (q (q (w 0x44032806d0016 0x17f2024c5bf055a 0x108404a858b090a 0xa6c113804d0092) (w 0x442df82ad0d0e 0x54184801b0016 0x1aa403e82248093 0x1f3202dc2ad063e)) (q (w 0xf7c112808785ca 0x124354808f8d7a 0x6c00a806d00ca 0x199204bc0110016) (w 0x21e00a8065010e 0x16041fa83a500d5 0x81c02f81f302da 0x42c1f080830876))) (q (q (w 0x6c2d2806d0016 0x16e42dd801505ca 0x1604001806a8137 0x10ec02f81f303fe) (w 0xed41f583f1048e 0x2c0088417074a 0x26c2dc85bb0b4a 0x1c343a785eb0007)) (q (w 0x21c33282e5054e 0x1b4032805b012e 0x44005801b002a 0xa9410940498092) (w 0xa5a035c5bd00b7 0x13434d402d805a 0x16bc016851a812f 0x16f418f832900d6)))) (q (q (w 0x6c00880490bc2 0xb603680150612 0x104c1da80430875 0xa9c1ef807107e6) (w 0x5400d800b0022 0x178418f85bc8087 0x2c132874f0426 0x126016806d002a)) (w 0xab4024816b0da1 0x442df85e10b9a 0xb4036801b0016 0xd7))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(1,22747340249947483696738372611052268035045323899024),(3,8412526041763293757582),(5,252),(6,1026919682631073939),(7,1053941280395296874),(8,223),(10,14497210512),(12,8634121188617777496270),(13,14430101648),(14,391858252524478493),(15,127008760782983),(16,396364597910773782),(17,12359800471727045754959),(19,1035937327380496551),(20,8634085111981398163503),(21,47525032893219695233212466699841019930),(22,13893189776),(23,9187523506980705894568),(25,360331405596737553),(27,1139514620849135674),(28,96768768655499),(30,269893900589953972688499326982),(33,75264524592559925363064976),(34,16107905225),(35,250),(36,129207918780560),(37,130302598029450),(39,104581418530125744473497626),(42,131953476337832),(43,1139543212648169648),(45,8855450581859003130056),(46,1876192),(47,9187577556773841100968),(50,16175112399),(51,344406966280504146094517294979493571920016),(53,136354878578832),(54,13893181584),(56,626472924403003990072066957488),(57,1121523865598230709),(59,76473745560083579966652502),(60,75264635367615904593215675),(61,75264635367615903988932784),(62,9335174030110903509197),(64,1292592473864724554),(65,9335151512112028033195),(66,100615112966278),(67,9187564043225173450896),(68,16107880531),(69,75566756119530523550417064),(71,626472924403044530165898674376),(74,14362820694),(75,78620987678745),(76,100617461899411),(78,481935742965334030),(83,76473450479738993235148974),(84,43435205804046),(90,76472970819354883301900448),(98,2941263),(100,69823878775441777262977166),(103,1540331689820749911),(107,216198623455821838),(108,1117005966949605391),(126,91819019944070),(130,1121528812594897041),(139,1917155),(141,1085489020795486384),(142,9335137998013806002377),(150,824256600088977543),(159,999917878962192455),(162,626472622171585122908642083016),(167,163425616307353245215308726278),(176,1053944578930204810),(211,1085492869623087313),(214,626470506145563418837789630671),(216,16175112400),(221,15033663515),(228,117659959230487),(230,1121528814205796521),(233,9039904513996642492614),(236,76473745654666872280031408),(250,128656552321159),(258,75264524642109967430238414),(259,9335151509361906786461),(260,75564837437447382915825810),(261,8412728729588269785233),(262,1085492868750647441),(265,131955624083656),(267,1425454),(268,3948067153118837211215),(286,569519521424225368697598492872),(287,1035947225669755014),(291,123157383315624),(304,247614305056168015007240699910),(311,1630361895557636173),(312,157242646298646),(325,26599578134329822517215302),(328,31435871780660140250316814),(329,69521425977623634031263944),(349,1026944424327389329),(358,1026944424662892697),(365,1675542477610057778),(376,31435871735624144177905702),(383,4888640139939974792731066107494576),(386,1634898480936575074),(397,396364600662245401),(403,1121521666642092236),(411,26599578134316626766872598),(421,1085492319867273425),(435,1121528813870399686),(445,247613398214211335395356065798),(446,1884387),(448,12322906983028797079631),(449,1292580927314640918),(451,204517015191604),(467,200118431744044),(476,26599578134316626766872601),(480,157235464552465),(484,32341717509559933328547854),(489,9335174030110500831448),(497,1139543210836074669),(503,9335174030110903435477),(514,14942159969718018203654),(544,14351864145614343323654),(546,1139544861981777981),(549,441397848425512986),(550,3800425643785501401102),(553,3547451),(560,3547423),(561,3252597),(562,14647165200672710262850),(563,16980361403),(566,103916131229862),(568,3547439),(569,1035926881885814886),(573,136351656902713),(575,13355929156954645553199),(579,3547457),(581,1558304301116940317),(584,15052993570294320398402),(587,3481935),(588,3514703),(591,3449175),(598,3514715),(601,136351522848936),(606,3481959),(610,76473782548158868056817868),(611,3416427),(630,3449191),(645,810742502202212376),(646,626473226929692370600772370637),(671,927840490828922958),(672,1121528812259319953),(676,2974031),(677,355825057190330382),(679,8634116676221453066444),(681,8634076139976448901318),(685,1288077327485755417),(689,3247018815225405685786),(692,19193372686),(705,72846340947976033335107729),(714,9335178533709792256157),(755,196819561537603),(756,196819561537571),(757,125359158403281),(759,19193618454),(760,1026940026280878283),(761,68916963049800271264268430),(762,16443506869),(766,19193618446),(768,132506722082992),(769,999917328803635350),(772,1139543212648366288),(776,8892344075504450085024),(782,1139536065151606984),(784,139105000005852),(788,14315123807345938333762),(791,1414163272303042586),(792,16779059407),(793,3416411),(794,2842967),(801,2941271),(803,128457260727661745998151750),(805,614091105974070521880817033383),(806,1035913683047768091),(810,3449203),(812,8634076139426088599690),(814,1139548160517677269),(816,3416435),(817,132505110683697),(820,1139543212648267957),(822,3481963),(824,1139548160517701813),(825,103915594293390),(827,481935742965604374),(828,4280131072690821414986),(829,1085497268072218825),(831,1026942225639629000),(833,1026944424662982860),(834,3948044635120364806186),(840,157236001480729),(842,916185040805901156987932467227),(843,1121528813870252208),(846,1085494518957400233),(849,69521425955105635693084872),(854,1035928531555958952),(857,136904701575337),(862,1121528814205984976),(863,157235464585233),(865,360331405596770321),(869,2941275),(871,569519521350406864456052703371),(874,9224218816400871252138),(875,3984978661712146915407),(878,139104932790485),(880,75264524642109967228846280),(882,9335178537559492624589),(887,9335178537559157080281),(888,999917878962192582),(890,132506990485703),(893,9335137990867584409801),(894,72846193360510996046315680),(895,1540287703315832911),(900,1121521666105204940),(901,8560329705974532849870),(906,1139539913106604205),(907,139104932921525),(908,1139547609687875765),(909,1139539913106366621),(910,16980467934),(911,136905372663977),(912,1876176),(914,139104932790453),(915,203424885801047),(917,69521425959608685430431946),(920,1126029664987168970),(922,1675542477610319954),(923,9335174032309725266120),(926,1139544862318485724),(930,19194404878),(935,9335137998015148269772),(936,441401147832811542),(937,188022394642454),(938,188022394642502),(941,1139547610829095133),(945,76473745596118427655340192),(946,3948067150919813955663),(950,1121528814205796553),(953,16107405339),(954,100954161410918086504693774),(956,1139543212648366256),(957,1504261104783188038),(960,1121528814205984944),(964,72846193360510996046348500),(965,1558304301116940314),(968,1121523315976298665),(969,1508732266602610702),(970,1080981022584717456),(973,70428415494743934782554318),(975,1085491219280551951),(977,136903694819527),(981,96768767614991),(983,16175112368),(987,1630361895557521450),(988,1139544860908814523),(990,16711983320),(992,1139544861982556347),(993,3948071662766114136143),(996,747786514375139103323181146126),(1002,1013428677307007121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1091353,get4 s1091353 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1091353 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7fc00380970a15 0x64c03b830901e2 0x19fc00880710322 0x1ac0368015005a) (w 0x3c2003c01b0016 0x1c21d409b83fe 0xca402183f30826 0x2c3b1806d0cfe)) (q (w 0x5419382790022 0x1f02003c02d00d6 0xfec2c4840303fa 0x127423086610bde) (w 0x3c40488753094a 0x146c2ed82cb06f2 0x9e400385af0baa 0x4402483270ec6))) (q (q (w 0xb4184801b0016 0x1c8403580150652 0x16e156805a800f 0x1b400a831f000e) (w 0xc8c001400780d6 0x16f403585f105ca 0x54016867f0036 0x1c02e804900da)) (q (w 0x26409680848007 0x6e4295801d0ade 0x91c165843b03fe 0xfcc0c881930826) (w 0x87c13c8043065a 0xc367807104d6 0x1742d2867f0092 0x4403580070b7a)))) (q (q (q (w 0x1b400a801b0016 0x158a001c02d04b6 0x23a003c2cb017a 0x16fc2de805d010e) (w 0xc03680150016 0x12cc34e8208803b 0x10cc21b83e103f2 0x10e2f0800b0842)) (q (w 0x10c04a80070b15 0xab414e8227022e 0x24020803b007e 0xc7c024826b0bc2) (w 0x88c10f82e505c6 0x54184801b0022 0x74001802d04b6 0x2c03383f68013))) (q (q (w 0xee2f083f3075a 0x89c32c81830745 0x45c16580bd0ac6 0x19c421080950b16) (w 0xeb401d81910966 0x9e413383f707e6 0xab4166867f0092 0x442f0832f00ca)) (q (w 0x54184801b0016 0xc016825b00da 0x3c201dc009003a 0x10ec04d800d0402) (w 0xe8c20983b101fa 0xca414a801f0736 0x99c13c841f022e 0x740168015064e))))) (q (q (q (q (w 0x36005803b0006 0x342f98227000d 0xc24193807d0b12 0xc016825b002a) (w 0x108404a803b0012 0x441b8801b0016 0x16a001c721003a 0x1e004801d00da)) (q (w 0x19fc1a281b10425 0xc318400d8016 0x740048007001a 0xe00a806d005a) (w 0xc6c11380970be5 0x14cc28d80b70b5e 0xc5418f832700fa 0x3b41b683090016))) (q (q (w 0x44001837101de 0xcbc03180c8800f 0x86c10f83df07ee 0x89c18d851c8013) (w 0x2542c580bd0aa6 0x3b40108532801b 0xc077851b0122 0x5618483150b5e)) (q (w 0xc15882af0b79 0x1bd4031829c8037 0x22419a401d87ee 0x1d8a00fc4590c66) (w 0xc7c1098221002a 0x4400d800b008a 0x154a00ac5bd0bc2 0xd1430e8415049a)))) (q (q (q (w 0x541b687bd0852 0x2c20f85e10b7a 0x56008801b008e 0x763ea801d0c39) (w 0x10a400e84190b7d 0x11c00580030856 0x5403280110036 0x91c2fa8418803b)) (q (w 0x16fc2a083f7032e 0x4400d801d06da 0x1062010c0150006 0xdb42df8021084e) (w 0x6c023800b003a 0xfb438b401d8022 0xf7c123870900e2 0x194008801b07c2))) (q (q (w 0x16fc2a0800b003a 0x1caa010c0150006 0x154c384823f03ea 0x13411385f2805b) (w 0x11c427687c90726 0xa6a01dc4cf0992 0xf1412d828700c2 0x1ab4016821f0076)) (q (w 0x10ec1bc814b0372 0x104c2dc8247042e 0x6340cb8195074a 0x841fb83f30d7a) (w 0x16fc2c085bb0a82 0x2c20f84210006 0x194008801b008e 0x9c2010c01d002a)))))) (q (q (q (q (q (w 0x72417a84a508c2 0x8fc013802503ae 0x654031829d044e 0x6b404a82ff0332) (w 0x1bec184841f0842 0x11c105800b003a 0xdc4076801500ca 0xc010801b0022)) (q (w 0x242a7800c804b 0x82c1b88025000e 0x107c21080030042 0x4400d80470016) (w 0x74184801500ca 0x2f40a580d6800f 0x16042dd8217009a 0x18740c681950536))) (q (q (w 0x1bec003811b0cfe 0x107c00a8065003a 0xc00d80470842 0x165c001c00b0022) (w 0xf4432384a0800f 0xde411686d70dfe 0x119415184fc8013 0x1e2c19c82d9042a)) (q (w 0x91c0da82db03c6 0x134c0ca819108c6 0x51c0a583a7042e 0x131c330877b0f6e) (w 0x12fc25c8499095a 0x1c12f85bd0726 0xce2006c38506f2 0x13542208405059e)))) (q (q (q (w 0x5340a383a709a2 0x12b426387b701f2 0x5612f84bf0972 0x6e16781ab0895) (w 0x760a681470079 0x860f384450f15 0x133c2668453095a 0x97c00d801d0f6e)) (q (w 0x195416e83fa804b 0x1edc16484c90d0a 0x2fc220801d0c52 0x542f480250182) (w 0x34108822b0462 0xde4003800b070a 0x1cd416e8678801b 0xefc26486550662))) (q (q (w 0x3040a68020802b 0x6e05f801a8043 0xb2419c80150665 0x6c00084e90922) (w 0xe4c00b822b0042 0x12b42f385e9072a 0x1324266845309da 0xed400683bf099e)) (q (w 0xfdc1f983a50826 0x1694384826d07be 0xc2400583790012 0x16d42df805d0b7a) (w 0x16e42dd800704be 0x143413b87308003 0x420f874f07aa 0x1742de85bf0016))))) (q (q (q (q (w 0x734209805e8003 0x16fc00583d50c12 0x104c03c400d8b7a 0x562de85bf07e6) (w 0x169400383090dad 0xf441ef8709002f 0x160400685bb002a 0x16fc00585b90002)) (q (w 0x62000c05d0b7a 0x1af430483df0e12 0xc00580010752 0x602e85bd0b7e) (w 0x36003805309f9 0x2c20f83c90b75 0x442334015800e 0x5421f40218016))) (q (q (w 0xa8400880210b02 0x16e200ac001031a 0x16f42df8781089a 0x16e2010c2a1000e) (w 0xefc1bb8017040a 0x97c1468493098e 0x16ec15080070006 0xf4400582b70e9e)) (q (w 0x83418785a50042 0xc2402e80150b7e 0x180200bc0010b7a 0xf12010c43b0826) (w 0x97c0a5828d0a92 0x160405385bb06f2 0x5dc00385bd0016 0x68c3a281f0804b)))) (q (q (q (w 0x19841e283fd0286 0x126c2498461098e 0x16ec1bc825f051a 0x10cc20184130ef2) (w 0xdf401080250842 0xb0413e87810b72 0xc0058015002e 0xa8400385bd0b7e)) (q (w 0x4128805d0bd6 0x8b41b385b8802b 0xc24165828b044e 0x16fc18785a50542) (w 0x1d3c2dd820d04be 0x2c02e8001056e 0x1d3c08b80070b7a 0x540068017856e))) (q (q (w 0x17400085bd0016 0x17400b800a801b 0x45a00ac5bd0002 0x64412340178e3a) (w 0xea43c087910e2e 0x962de85bf0016 0x6440c98717048d 0x16f42df800b07e2)) (q (w 0xa340628394804f 0xb60c2804d0232 0x61a01dc0830ce6 0xc1401c402d805a) (w 0xb40a181610f6e 0x16ec1bc825f0076 0xe94209873d00f6 0x16e4013802107ea))))))) (q (q (q (q (q (q (w 0xb0413e8017004a 0x9440068217002a 0x1c00082a10bd6 0x442df85bd00ba) (w 0xa32000c0030016 0x13b424c83950f56 0xde43db84c9099a 0x419385dc801b)) (q (w 0x3612f800c802b 0x400183270b41 0x340a1802c802f 0x175a006c25f06f2) (w 0x52010c001064e 0xa84005841f001a 0x415987af002e 0x4432e86fc804b))) (q (q (w 0x41b583650016 0x14740d483b8805b 0xe8c325847b0af2 0x254165828b044e) (w 0x162c12f8683059a 0x45c00a80210752 0xb4210841f004a 0x1ebc1fa83a5002e)) (q (w 0xacc15083090016 0x8b401040258002 0xb2c12f870b0516 0x542108095022e) (w 0x45433486710d06 0xc00585a10966 0xacc1b282a10612 0x1d94239402d8002)))) (q (q (q (w 0xe3c39e8205001e 0x1dc1a5853f064e 0xb418a831f0e2e 0x941f881910326) (w 0xa8418480030016 0x9600082b306ca 0xacc012838d064d 0xc00c402d8002)) (q (w 0x2c1ea868307d6 0x41598025071a 0x8436b85b08033 0x5401686830032) (w 0xe341e883d5002e 0xacc184800b004a 0x1e4c14640198002 0x46428380d9031e))) (q (q (w 0x89c11680210746 0x97c2d882cb0516 0x5c3a78015022e 0x2c111830d063e) (w 0xacc15083090006 0x400c8217057e 0xb60d38000804b 0x43c089819b0f5d)) (q (w 0xe4012802c8073 0x6600082bf0032 0x9628e80930af1 0x10c1cf80050475) (w 0x50c1d683f90272 0x1b5c1e184b30042 0x10dc1e883e103f2 0x2f42c584210dde))))) (q (q (q (q (w 0x19b431983390166 0x87418484a1093a 0x5c12f801905ca 0x16c41658117002a) (w 0x87c111874f061a 0xc7c005800305c6 0x198c23f40058002 0x12ac238866d02f2)) (q (w 0x2f40a58339095e 0x85c02384210b16 0x89c1d18119025e 0x1d4c3aa8021004a) (w 0x45c16580050dfe 0x1d3c2d8801504be 0xc3418f8321002e 0xc240058223043e))) (q (q (w 0x35a002c0190002 0xc2d0814b00b2 0x107c2ee84210b16 0x6400583f7031a) (w 0x3c4065833e802b 0x25423283170962 0xa3416482cb048a 0x2a431984970672)) (q (w 0x116422e854b013a 0x97c00086bf00a2 0x177400185a10b96 0x1433d822504da) (w 0xfdc0ca85070362 0x400c801106e2 0x107c2108015042e 0x95438540158016)))) (q (q (q (w 0x5200bc2250d06 0x5c1a283df017a 0x6c400280010006 0x2c210858b0032) (w 0x8400485b0802b 0x540a2821b0626 0x107c0d885dd022e 0x1400c83090016)) (q (w 0x5600185a10002 0x18cc377833b0665 0x1b5c165849d07a2 0x842d8825f0dfe) (w 0x4184800b0d06 0x862ee80030b42 0x45408781130965 0xb61a286e4804b))) (q (q (w 0x1d3c0108117002d 0x2c00a8025005a 0x1600080050006 0x1bfa00ac001064e) (w 0xb2c2e183330c6a 0x171435e833b04be 0xe342cc86210b52 0xc24001800b002a)) (q (w 0x400283150032 0x15cc0ef820e802f 0xd1428640218a32 0x1400c800b002e) (w 0x187439e40178002 0x5c304838b0826 0x1419280190016 0x33c01040178002)))))) (q (q (q (q (q (w 0x12bc2548487093e 0x7fc0dc864d0672 0x174c2c282cb04be 0xc005859b08e6) (w 0x18bc2ba402183e6 0x2e408c845308da 0x161c29882f1094a 0x7cc00482cb0dfe)) (q (w 0xb600581ff045a 0x2341ca86430ea5 0x6e423681d50232 0x77c0d483368073) (w 0xde401c856b0126 0x1674288857d0596 0x3a016c003005a 0x84016853f0012))) (q (q (w 0x504209843b07c6 0xfdc1f9818d074a 0x54102834507be 0x107c0d88095022e) (w 0xc5419480170842 0xc24001800b000a 0x1ee2002c0190002 0x17bc2998589006e)) (q (w 0x146c18a85af0d22 0xc7c10983450652 0x400280450bc2 0x1e4438584130016) (w 0x142f083150006 0x1bc0a740098002 0xf1434a81650026 0x1b5c1cc80310ea2)))) (q (q (q (w 0x17543ba8379045a 0x19b425e84970b26 0x18cc19c86610942 0x97c16582f3093a) (w 0xbcc25284610012 0x45c0bb83090006 0xc542d782cb077a 0x24400280010bc2)) (q (w 0xca428d83150b5e 0x2600280010bc2 0x16bc19480910a35 0x1400085e1062a) (w 0x1294230855a801f 0xc24165800f05e6 0xca428d83150b5e 0x85c00080050bc2))) (q (q (w 0xc2cf40018012 0x4438e85da8013 0x1400480010016 0xd24076836e8003) (w 0xbcc130828c800b 0x8bc114849f092e 0x394019845b08ba 0x1b7415d400f80a2)) (q (w 0x5600084188027 0x2ec258833f0669 0xa3412e837b08ca 0x15200bc633092e) (w 0x175413086b3009e 0x16bc116822f0452 0x18cc24b828d0de2 0x1b0c22c845d044e))))) (q (q (q (q (w 0x14cc3b980510ad2 0x3ac39285050f2a 0x1784001800b0416 0xa842e485c70a9a) (w 0x44000836f06da 0xc2c00b40198b7a 0x3c22c845d05de 0x24402880cb0782)) (q (w 0x171c2c9854d01e2 0x41b7836d0542 0x6428d85bd0022 0x4c2828229045e) (w 0xdb42e485e10016 0x3e2de80110002 0xb2c04883830d21 0x400580050a66))) (q (q (w 0xca00bc5bd0022 0x3c00b85050122 0x44000836d0542 0x3e00c851b0b7a) (w 0x36c05e81fd0b11 0x1d403f80f10d86 0xc04161827f05aa 0xdbc150800b0c06)) (q (w 0x141400785af0032 0x16f41b680030f2a 0xca00bc0010022 0xa842828017011a) (w 0x16f4008800106da 0x1784009800a802f 0x44000836d0b92 0x4fc00b40138b7a)))) (q (q (q (w 0x3c2d780130f2a 0x44000836d0006 0x7c015400f8b7a 0xcec00085af0ee6) (w 0x3c1a485330682 0x1bc2009c00b0b7a 0x187400083410f46 0x178400885c90026)) (q (w 0x3e00585bd001e 0xb4a009c6110169 0x101200bc407047a 0x17a42f383390462) (w 0x13b425684e70726 0x19e426484cd070e 0x1c642c08379077e 0x16e416b82df036a))) (q (q (w 0xed41d48225048e 0x3c00583a50766 0x16ec12f85bf00ba 0x9dc0e6808a8033) (w 0x107c1e384c504ea 0x7e2df80030016 0xce2010c1a707e5 0x472015c3930d96)) (q (w 0x1cf2016c61d06d2 0x97c018c5dd03a6 0x11741138497051a 0x2c05b85690d86) (w 0xa84012878900a2 0x3c000801106da 0x141c07585350b7e 0x3c012801301de)))))))) (q (q (q (q (q (q (w 0x16fc008800b0002 0x2dc04e85dc8067 0xcec30e8369023a 0x141c29a80510066) (w 0x4c00180eb01de 0x400785bf004a 0x14d2019c0110016 0x85c02c809d016e)) (q (w 0x1bc42ee824d0b06 0x18741b480f1023a 0xc19d83410692 0x3c2df80250026) (w 0xcc008800b0002 0x97c11380308067 0x117424b828d051e 0x162c15087890bfa))) (q (q (w 0x41b6802508ce 0x2c00785bf0066 0xafc28380510022 0x3c2df803306da) (w 0x14d2018c0110002 0x15a4048851d01d6 0x1c9a019c5bf01ca 0x107c39e84c50806)) (q (w 0x125c146825f0bba 0xcc22c845d0cc2 0xc15082b306d2 0x3c2df80250026) (w 0x16c4008800b0002 0xc01640378062 0x94009803706da 0x2c000800f0b7e)))) (q (q (q (w 0x122c29a40398022 0x116431980390bba 0xdb419d83490066 0x16fc0128013006e) (w 0x440058001001e 0x1b52019c0310b62 0x1a42c5804b006a 0x10c421585dd0cee)) (q (w 0xcec30e809104ae 0x14741fc83f700ae 0x14077819506da 0x14410b8507057e) (w 0x16c4019804d00b2 0x16fc01280130062 0x3c000800b0022 0xecc3ad876c800b))) (q (q (w 0x140d8800b0c3a 0xbda012c369001e 0x18cc24f833901be 0x8b41c08493092a) (w 0x1b84280403184be 0xafc02882cb0062 0x941b682a10572 0xc00883bd022e)) (q (w 0x3c00282ed0002 0x140c39b873c804b 0xae415f805109fe 0x140a019c36d0566) (w 0x6540ec402d805a 0x14410b81b1005a 0x94019836900b2 0x4001800b0022))))) (q (q (q (q (w 0x4a012c00f000a 0xdcc15f805109fe 0x40058011004a 0xdf42624013801e) (w 0x16ea012c3ef083e 0xfbc2dc80250432 0x2c150827b041a 0x17400280010006)) (q (w 0x16ea012c33b001e 0x15c2dc83a50f86 0xcec012869707f2 0x3c0ca80050016) (w 0xb2c1bc802a804b 0x97c38c8581017a 0xf842dd822d048e 0x15c2dc83a5076a))) (q (q (w 0x2c34b83f907ee 0xc2015c005001e 0x1cf42dc85bb0596 0xa84106840707de) (w 0x13f40ca80250056 0x17402c8051042e 0x3c000800b0026 0xe940064013800a)) (q (w 0x1cf420a85b90b76 0xa84106840707de 0x1402e80010016 0x62012c00f032a) (w 0xf441f083df058a 0xfe41fb80570f36 0xc00580110d2e 0x66002800f0002)))) (q (q (q (w 0x83401283ef0525 0x13f40ca8019057a 0x169402c8051042e 0xc005801100ba) (w 0x4c002800f0002 0x105421680208027 0xd043de861d0766 0xe941f8800c8033)) (q (w 0x101c1f784150a02 0x85c02884ff034e 0xcc15082bf0f3e 0x44009801906da) (w 0x1400780010016 0x3c000871e801b 0x65c1fa4013800a 0x41200cc24707c2))) (q (q (w 0x861f08207080e 0x97c2fe83d10101 0x7fc2dd85810876 0x91c2fa86690e32) (w 0xea401085b9004b 0x14007800b0766 0x1ca010c013001a 0x8400c802b8002)) (q (w 0x4c002800f0016 0x9c01482168033 0xfcc1fa8581031a 0xf8438d85950842) (w 0x3c005802b048e 0x6600c8013000a 0xde43cd82910b49 0x81c2dd801704be)))))) (q (q (q (q (w 0x2c00883e10e36 0xe9400680010006 0x641d485b90766 0x16e40128005001e) (w 0x3c00580190752 0x66009800d000a 0xf1413785e90039 0x13b4118801b077e)) (q (w 0x2742a58379098e 0x2f422c845b0152 0x16ec2c0825f0bfa 0x3400586690e32) (w 0x3c1d485b9074a 0xa841f1401b800a 0x5c011843b051a 0xa442d286a3058a))) (q (q (w 0x7c2dd825f06f2 0x6c12383e106fa 0xe941d983a90b72 0x4001800b0022) (w 0x4c0068005001e 0xb2c37885a4802f 0x442a582270672 0x38c22c86330002)) (q (w 0x3600680190376 0x96c12f87150b75 0x2c20a8407001a 0xbc00b80050002) (w 0x4c0028001002e 0x4e00a8004801b 0x2c0098429008d 0xf4c002400d801a)))) (q (w 0x2c000800f001a 0x441e940058022 0x168400380010016 0x280090006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h16 h31 h32 h45 h55 h57 h59 h61 h64 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u60 := (R u64 (R u63 (R u32 Z3271 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091353 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1546,(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z452 65),(R u98 Z1948 98),Z3595,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2219 u123 123),Z3912,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1158,(R u34 (R u18 Z2551 18) 34),(R Z4056 u48 48),Z1158⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1740 98),(R u127 Z3154 127),(R u65 Z127 65)⟩,⟨Z554,Z2011,Z3721,Z554⟩,⟨Z935,Z2262,Z3942,Z935⟩,⟨(R Z1234 u96 96),(R (R Z2645 u119 119) u123 123),(R Z4112 u60 60),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1798 u97 97),Z3317,(R u65 Z239 65)⟩,⟨(R u45 Z638 45),Z2059,Z3792,(R u45 Z638 45)⟩,⟨(R u82 Z1009 82),Z2367,Z3995,(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R (R Z2722 u55 55) u61 61),(R (R Z4140 u48 48) u62 62),(R u82 Z1332 82)⟩⟩,⟨⟨Z382,(R u45 Z1867 45),Z3467,Z382⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z2151 98),Z3840,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1074,Z2466,Z4028,Z1074⟩,⟨Z1447,Z2794,(R (R Z4163 u56 56) u60 60),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R u32 Z1619 32) 64),Z3004,(R u65 Z28 65)⟩,⟨Z498,Z1958,Z3620,Z498⟩,⟨(R u82 Z902 82),Z2223,(R Z3917 u62 62),(R u82 Z902 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),(R Z4061 u56 56),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z184,Z1751,Z3209,Z184⟩,⟨(R Z612 u92 92),Z2042,Z3737,(R Z612 u92 92)⟩,⟨Z951,Z2268,Z3950,Z951⟩,⟨(R u57 Z1248 57),Z2678,Z4117,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1826 98),Z3328,(R Z294 u66 66)⟩,⟨(R (R Z670 u79 79) u109 109),(R u57 (R u45 Z2070 45) 57),Z3805,(R (R Z670 u79 79) u109 109)⟩,⟨Z1037,Z2371,Z4006,Z1037⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2748 u119 119),(R Z4146 u56 56),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z402,(R (R Z1900 u97 97) u109 109),Z3524,Z402⟩,⟨Z814,(R u98 Z2161 98),Z3849,Z814⟩,⟨(R u82 Z1107 82),Z2476,(R Z4033 u62 62),(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2804,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u34 (R u1 Z1663 1) 34),(R Z3016 u121 121),(R u1 Z91 1)⟩,⟨(R u15 Z519 15),(R (R Z1984 u47 47) u55 55),Z3641,(R u15 Z519 15)⟩,⟨(R u82 Z910 82),Z2253,Z3928,(R u82 Z910 82)⟩,⟨Z1212,Z2610,(R Z4085 u48 48),Z1212⟩⟩,⟨⟨(R u1 Z205 1),Z1765,Z3223,(R u1 Z205 1)⟩,⟨(R Z617 u92 92),Z2047,Z3745,(R Z617 u92 92)⟩,⟨Z966,(R u45 Z2283 45),Z3956,Z966⟩,⟨(R Z1285 u121 121),Z2682,(R Z4122 u60 60),(R Z1285 u121 121)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1836 98),Z3337,(R u15 Z309 15)⟩,⟨Z705,Z2094,Z3810,Z705⟩,⟨Z1053,(R Z2380 u109 109),(R Z4013 u60 60),Z1053⟩,⟨Z1381,Z2753,(R Z4152 u62 62),Z1381⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1911 34),Z3543,(R u65 Z437 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R (R Z2191 u47 47) u59 59),Z3875,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1115 82),(R Z2485 u128 128),Z4043,(R u82 Z1115 82)⟩,⟨(R Z1499 u95 95),Z2904,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R Z1729 u2 2) 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z541,(R Z2007 u119 119),Z3686,Z541⟩,⟨Z917,Z2257,Z3934,Z917⟩,⟨Z1227,(R (R Z2620 u55 55) u59 59),Z4107,Z1227⟩⟩,⟨⟨(R u65 Z232 65),Z1790,(R Z3227 u128 128),(R u65 Z232 65)⟩,⟨(R u45 Z628 45),Z2054,Z3786,(R u45 Z628 45)⟩,⟨(R u82 Z997 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3982,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),Z2693,(R Z4135 u48 48),(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1850,Z3462,(R u15 Z320 15)⟩,⟨Z721,(R u34 Z2122 34),Z3830,Z721⟩,⟨Z1069,(R (R Z2430 u79 79) u109 109),Z4022,Z1069⟩,⟨(R (R Z1393 u95 95) u123 123),Z2783,(R Z4157 u62 62),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3578,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2201,Z3906,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u57 Z2499 57),(R Z4048 u60 60),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1533,(R (R Z2910 u119 119) u128 128),Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1547 u96 96),Z2965,(R u65 Z24 65)⟩,⟨Z459,(R u98 Z1949 98),Z3596,Z459⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2220 u123 123),Z3913,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1161,(R u34 (R u18 Z2557 18) 34),Z4058,Z1161⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1742 98),(R u127 Z3165 127),(R u65 Z128 65)⟩,⟨Z558,Z2018,Z3722,Z558⟩,⟨Z936,Z2265,Z3943,Z936⟩,⟨Z1235,(R (R Z2646 u119 119) u123 123),(R Z4113 u62 62),Z1235⟩⟩,⟨⟨Z244,Z1799,Z3318,Z244⟩,⟨(R (R Z666 u79 79) u109 109),Z2060,Z3799,(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,Z2368,Z3996,Z1023⟩,⟨(R u82 Z1334 82),(R (R Z2724 u55 55) u61 61),Z4142,(R u82 Z1334 82)⟩⟩,⟨⟨Z387,(R u45 Z1872 45),Z3488,Z387⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z2154 98),Z3841,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1076,Z2468,Z4029,Z1076⟩,⟨Z1464,Z2795,(R (R Z4164 u56 56) u62 62),Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u32 Z1621 32) 64),Z3007,(R u65 Z29 65)⟩,⟨(R Z510 u66 66),(R (R Z1979 u47 47) u55 55),Z3632,(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z2227,Z3921,(R u82 Z906 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),(R Z4063 u60 60),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z185,Z1752,Z3211,Z185⟩,⟨(R Z614 u92 92),Z2043,Z3738,(R Z614 u92 92)⟩,⟨Z952,Z2269,(R Z3952 u48 48),Z952⟩,⟨(R u57 Z1254 57),Z2679,Z4118,(R u57 Z1254 57)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1827 98),Z3331,(R Z298 u66 66)⟩,⟨Z671,(R u57 (R u45 Z2076 45) 57),Z3806,Z671⟩,⟨Z1038,Z2374,Z4008,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2749 u119 119),(R Z4149 u60 60),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z403,(R (R Z1903 u97 97) u109 109),Z3538,Z403⟩,⟨Z816,(R u98 Z2163 98),Z3854,Z816⟩,⟨(R u82 Z1109 82),Z2479,Z4038,(R u82 Z1109 82)⟩,⟨(R Z1495 u95 95),Z2897,(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u34 (R u1 Z1666 1) 34),Z3111,(R u1 Z100 1)⟩,⟨Z522,Z1986,Z3682,Z522⟩,⟨(R u82 Z912 82),Z2254,Z3929,(R u82 Z912 82)⟩,⟨Z1215,(R (R Z2615 u55 55) u59 59),(R Z4095 u56 56),Z1215⟩⟩,⟨⟨(R u1 Z211 1),Z1777,(R Z3224 u128 128),(R u1 Z211 1)⟩,⟨Z618,Z2051,Z3756,Z618⟩,⟨Z967,(R (R (R u45 Z2297 45) u47 47) u61 61),(R Z3957 u56 56),Z967⟩,⟨(R Z1286 u121 121),Z2690,(R Z4123 u62 62),(R Z1286 u121 121)⟩⟩,⟨⟨Z310,(R u98 Z1837 98),Z3339,Z310⟩,⟨Z713,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3813,Z713⟩,⟨Z1063,(R u127 Z2414 127),(R Z4014 u60 60),Z1063⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2779 u56 56) u62 62),Z4153,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1922 34),Z3574,(R u65 Z440 65)⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2193 u47 47) u59 59),Z3896,(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1120 82),(R Z2486 u128 128),Z4044,(R u82 Z1120 82)⟩,⟨Z1500,(R (R Z2906 u119 119) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1735 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z118 65)⟩,⟨Z542,(R Z2008 u119 119),Z3688,Z542⟩,⟨Z922,Z2258,(R Z3936 u56 56),Z922⟩,⟨(R Z1229 u96 96),(R (R Z2641 u119 119) u123 123),Z4108,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1794 u97 97),(R Z3229 u128 128),(R u65 Z233 65)⟩,⟨(R u45 (R u15 Z631 15) 45),Z2055,Z3787,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u82 Z999 82),Z2329,Z3984,(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),Z2697,(R Z4136 u48 48),(R u82 Z1322 82)⟩⟩,⟨⟨Z342,Z1852,Z3463,Z342⟩,⟨Z722,(R u34 Z2125 34),Z3835,Z722⟩,⟨Z1070,Z2462,Z4023,Z1070⟩,⟨(R u32 Z1395 32),Z2787,(R Z4158 u56 56),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1942 98),Z3591,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2203,Z3907,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2511,(R Z4049 u62 62),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1535,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1549 u96 96),(R (R Z2991 u60 60) u62 62),(R u65 Z25 65)⟩,⟨Z486,(R u98 Z1950 98),Z3613,Z486⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2221 u123 123),(R Z3914 u56 56),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z4059,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3175 u109 109) u121 121),(R u65 Z129 65)⟩,⟨Z568,Z2039,Z3724,Z568⟩,⟨Z948,Z2266,Z3945,Z948⟩,⟨Z1236,Z2647,(R Z4115 u48 48),Z1236⟩⟩,⟨⟨Z282,(R u34 Z1800 34),Z3325,Z282⟩,⟨(R (R Z667 u79 79) u109 109),Z2064,Z3800,(R (R Z667 u79 79) u109 109)⟩,⟨Z1025,Z2369,(R Z3999 u48 48),Z1025⟩,⟨Z1344,(R (R Z2726 u55 55) u61 61),Z4144,Z1344⟩⟩,⟨⟨Z396,Z1881,Z3495,Z396⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z2157 98),Z3845,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2472,(R Z4030 u56 56),(R u18 Z1083 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2799,(R (R Z4167 u60 60) u62 62),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 (R u32 Z1624 32) 64),Z3010,(R u65 Z31 65)⟩,⟨Z512,(R (R Z1982 u47 47) u55 55),Z3635,Z512⟩,⟨(R u82 Z907 82),Z2250,Z3922,(R u82 Z907 82)⟩,⟨Z1182,(R u98 (R u82 Z2586 82) 98),(R Z4064 u62 62),Z1182⟩⟩,⟨⟨(R Z188 u66 66),Z1763,Z3220,(R Z188 u66 66)⟩,⟨(R Z615 u92 92),Z2045,Z3739,(R Z615 u92 92)⟩,⟨Z960,Z2271,Z3954,Z960⟩,⟨Z1262,Z2680,Z4119,Z1262⟩⟩,⟨⟨Z300,(R u98 Z1828 98),Z3333,Z300⟩,⟨(R Z694 u16 16),(R u45 Z2077 45),Z3808,(R Z694 u16 16)⟩,⟨Z1043,Z2375,(R Z4009 u56 56),Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2750 u119 119),(R Z4150 u60 60),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z406,Z1905,Z3540,Z406⟩,⟨Z818,Z2170,Z3861,Z818⟩,⟨(R u82 Z1113 82),(R Z2482 u128 128),Z4039,(R u82 Z1113 82)⟩,⟨(R Z1496 u95 95),Z2898,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 (R u1 Z1668 1) 34),(R (R Z3118 u123 123) u128 128),(R u1 Z102 1)⟩,⟨(R u15 Z524 15),Z1997,Z3683,(R u15 Z524 15)⟩,⟨(R u82 Z914 82),Z2255,(R Z3931 u48 48),(R u82 Z914 82)⟩,⟨Z1218,(R (R Z2616 u55 55) u59 59),Z4103,Z1218⟩⟩,⟨⟨(R u65 Z226 65),Z1778,(R Z3225 u128 128),(R u65 Z226 65)⟩,⟨(R u15 Z621 15),Z2052,Z3763,(R u15 Z621 15)⟩,⟨(R u18 Z974 18),(R (R (R u45 Z2299 45) u47 47) u61 61),(R Z3959 u60 60),(R u18 Z974 18)⟩,⟨Z1288,Z2691,(R Z4133 u48 48),Z1288⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1839 98),Z3395,(R u15 Z314 15)⟩,⟨Z718,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3816,Z718⟩,⟨Z1064,(R u127 Z2416 127),(R Z4016 u62 62),Z1064⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2781,(R Z4154 u56 56),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1932 98),Z3575,(R u65 Z441 65)⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2195 u47 47) u59 59),Z3900,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),(R Z2487 u128 128),Z4045,(R u82 Z1121 82)⟩,⟨(R u32 Z1501 32),(R (R Z2907 u119 119) u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1736 98),(R (R Z3123 u92 92) u128 128),(R u65 Z125 65)⟩,⟨Z546,(R Z2009 u119 119),Z3718,Z546⟩,⟨Z924,Z2259,(R Z3938 u60 60),Z924⟩,⟨(R Z1232 u96 96),(R (R Z2642 u119 119) u123 123),Z4109,(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1795 u97 97),(R u127 Z3255 127),(R u65 Z237 65)⟩,⟨(R u45 (R u15 Z634 15) 45),Z2056,Z3789,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u82 Z1000 82),(R u45 Z2338 45),Z3986,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2700,(R (R Z4137 u48 48) u56 56),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z347 u79 79),(R u45 Z1854 45),Z3464,(R Z347 u79 79)⟩,⟨Z723,(R u34 Z2134 34),Z3837,Z723⟩,⟨Z1071,Z2463,(R Z4025 u48 48),Z1071⟩,⟨(R u32 Z1399 32),Z2788,(R Z4160 u60 60),(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1943 98),Z3593,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2205,(R Z3909 u48 48),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2538 u97 97) u121 121),Z4053,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1536,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1550 u96 96),Z3003,(R u65 Z26 65)⟩,⟨Z497,Z1955,Z3619,Z497⟩,⟨(R u82 Z901 82),(R Z2222 u123 123),(R Z3916 u60 60),(R u82 Z901 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z4060,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1746,Z3208,(R u65 Z130 65)⟩,⟨Z595,Z2040,Z3735,Z595⟩,⟨Z950,Z2267,Z3949,Z950⟩,⟨Z1247,(R (R Z2673 u56 56) u60 60),Z4116,Z1247⟩⟩,⟨⟨Z288,(R u34 Z1802 34),Z3327,Z288⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z2065 45),Z3803,(R (R Z668 u79 79) u109 109)⟩,⟨Z1032,Z2370,(R Z4000 u48 48),Z1032⟩,⟨Z1349,(R Z2747 u119 119),(R Z4145 u56 56),Z1349⟩⟩,⟨⟨Z400,Z1882,Z3496,Z400⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2160 98),Z3848,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2474,(R Z4032 u60 60),(R u82 Z1103 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2802,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z3015 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u15 Z518 15),(R (R Z1983 u47 47) u55 55),Z3639,(R u15 Z518 15)⟩,⟨(R u82 Z909 82),Z2252,Z3923,(R u82 Z909 82)⟩,⟨(R u32 Z1190 32),(R u98 (R u82 Z2587 82) 98),Z4081,(R u32 Z1190 32)⟩⟩,⟨⟨(R Z190 u66 66),Z1764,Z3221,(R Z190 u66 66)⟩,⟨(R Z616 u92 92),Z2046,Z3741,(R Z616 u92 92)⟩,⟨Z961,Z2273,Z3955,Z961⟩,⟨Z1264,Z2681,(R Z4120 u56 56),Z1264⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1829 98),Z3335,(R u15 Z308 15)⟩,⟨Z701,(R u57 (R u45 Z2083 45) 57),Z3809,Z701⟩,⟨Z1044,(R Z2377 u109 109),(R Z4010 u56 56),Z1044⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2752 u119 119),(R Z4151 u62 62),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1910 34),Z3542,(R u1 Z423 1)⟩,⟨Z821,Z2172,Z3866,Z821⟩,⟨(R u82 Z1114 82),(R Z2484 u128 128),(R Z4041 u48 48),(R u82 Z1114 82)⟩,⟨(R Z1497 u95 95),Z2901,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u1 Z104 1)⟩,⟨(R u15 Z531 15),(R Z2005 u119 119),Z3684,(R u15 Z531 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2256,Z3933,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,(R (R Z2619 u55 55) u59 59),(R Z4105 u48 48),Z1224⟩⟩,⟨⟨(R u65 Z231 65),Z1789,(R Z3226 u128 128),(R u65 Z231 65)⟩,⟨(R u45 (R u15 Z622 15) 45),Z2053,Z3765,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u18 Z983 18),(R (R (R u45 Z2300 45) u47 47) u61 61),(R Z3960 u62 62),(R u18 Z983 18)⟩,⟨(R u18 Z1297 18),Z2692,(R Z4134 u48 48),(R u18 Z1297 18)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1841 98),Z3458,(R u15 Z317 15)⟩,⟨Z719,Z2117,Z3817,Z719⟩,⟨Z1065,(R u127 Z2425 127),Z4018,Z1065⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2782,(R Z4156 u60 60),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),Z3577,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2196 u47 47) u59 59),Z3901,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,Z2488,(R Z4046 u56 56),Z1129⟩,⟨(R u32 Z1503 32),(R (R Z2909 u119 119) u128 128),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1739 98),(R u127 Z3152 127),(R u65 Z126 65)⟩,⟨Z548,(R Z2010 u119 119),Z3719,Z548⟩,⟨Z934,Z2261,(R Z3939 u62 62),Z934⟩,⟨(R Z1233 u96 96),(R Z2643 u119 119),(R Z4110 u56 56),(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1796 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u65 Z238 65)⟩,⟨(R u45 Z637 45),Z2057,Z3791,(R u45 Z637 45)⟩,⟨(R u82 Z1008 82),(R (R Z2355 u48 48) u62 62),Z3994,(R u82 Z1008 82)⟩,⟨(R u82 Z1331 82),(R (R Z2721 u55 55) u61 61),(R (R Z4139 u48 48) u60 60),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z378 u16 16),(R u45 Z1866 45),Z3465,(R Z378 u16 16)⟩,⟨(R u15 Z735 15),(R u98 Z2148 98),Z3839,(R u15 Z735 15)⟩,⟨Z1072,Z2465,Z4027,Z1072⟩,⟨(R u32 Z1400 32),Z2793,(R Z4161 u62 62),(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1944 98),Z3594,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2217 u123 123),Z3911,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1156,(R (R Z2539 u97 97) u121 121),Z4054,Z1156⟩,⟨Z1545,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1545,Z1545⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
