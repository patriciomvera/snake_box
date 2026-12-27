import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 128655075131446) (lf 548875) (lf 548875)) (lf 35737416605713) (lf 188021991850006) (lf 139104597410012)) (node (lf 783705509597364358) (lf 66524816023577) (lf 53332287299617) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 59930565173323) (lf 3309923)) (node (lf 88521156264080) (lf 122059750981774) (lf 134706483716275) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 15033172032) (lf 11208302727) (lf 11208302727)) (lf 63225878437907) (lf 66526426767385) (lf 8657969217)) (node (lf 1204243) (lf 1414162721943142426) (lf 63229100089443) (lf 3326269)) (node (lf 3959644171) (lf 7047028807) (lf 62129722712141) (lf 3244397)) (node (lf 15503646887) (lf 16174948553) (lf 112434528969722038816768052) (lf 128653061865496))) (node (node (node (lf 2885787659) (lf 128657893703776) (lf 2885787659) (lf 2885787659)) (lf 3825639445) (lf 190221686292506) (lf 3326217)) (node (lf 14161240211) (lf 33539064504349) (lf 1612345848116297766) (lf 3211591)) (node (lf 121506572181645) (lf 12175328511995280900106) (lf 1974385) (lf 3277173)) (node (lf 1400875) (lf 942163) (lf 1117028513516142774) (lf 133051376877596))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 135801968418983) (lf 68725718491165) (lf 3490079)) (node (lf 3691192343) (lf 16912982172) (lf 62129454243913) (lf 3473755)) (node (lf 2214830097) (lf 13758980237) (lf 132506990543024) (lf 3441021)) (node (lf 7315234859) (lf 14832804051) (lf 9187586568371679461560) (lf 1425472)))) (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (lf 11879702673) (lf 5973385241) (lf 1139544861982818492)) (node (lf 44533509529617) (lf 12416639129) (lf 12987084341976316379168) (lf 3359031)) (node (lf 6789122479188201341064) (lf 14228750536) (lf 1630362445917274154) (lf 3424615)) (node (lf 352291) (lf 62128917192781) (lf 1108019665061036242) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 16107044928) (lf 13355835527) (lf 13355835527)) (lf 102816619585683) (lf 136904298930377) (lf 3195139)) (node (lf 3422740499) (lf 102816351084699) (lf 133606435250403) (lf 3440961)) (node (lf 3959644171) (lf 14027399367) (lf 68727060930637) (lf 3375473)) (node (lf 127005875298439) (lf 16174948497) (lf 136905641320661) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 138553498501216) (lf 2885902347) (lf 2885902347)) (lf 1499191) (lf 6510321749) (lf 3490065)) (node (lf 10182981059645284720658) (lf 35738221977629) (lf 128108608643239) (lf 3211601)) (node (lf 8117414157133615939732) (lf 1679437) (lf 62129722499121) (lf 3375481)) (node (lf 10994736873683535806474) (lf 14228807826) (lf 70926621024345) (lf 12214255651))) (node (node (node (lf 112160656171146) (lf 133057014022256) (lf 112160656171146) (lf 112160656171146)) (lf 1107986675685277862) (lf 139103322218701) (lf 3227941)) (node (lf 188423) (lf 35737953509409) (lf 13282196226605860028488) (lf 3244381)) (node (lf 4362346521) (lf 15906611405) (lf 64329148555347) (lf 3383707)) (node (lf 7315365933) (lf 16443449557) (lf 68727329366109) (lf 15436464230)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 131953275027600) (lf 8120901705) (lf 8658067577)) (node (lf 88520417992841) (lf 1531963) (lf 123709890961569) (lf 3522871)) (node (lf 7969822190145161576584) (lf 12027736542807803314182) (lf 130307900137643) (lf 3211625)) (node (lf 1368103) (lf 53331750363153) (lf 1108019114164240562) (lf 11678187544))) (node (node (node (lf 7305658333200028598407) (lf 15033172035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102266796662930) (lf 1117015867454554312) (lf 3293443)) (node (lf 10134659219) (lf 103366643761306) (lf 827491) (lf 3547567)) (node (lf 102264984453258) (lf 14564335817) (lf 110016824881924623227781164) (lf 3506545)) (node (lf 1368201) (lf 132506252353737) (lf 138554908754132) (lf 102265050841116))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 30239992635415) (lf 8389369941) (lf 3522841)) (node (lf 116558702747794) (lf 68723839311901) (lf 135805189808295) (lf 3408215)) (node (lf 2214813719) (lf 6241787981) (lf 13577312604388730732592) (lf 3473785)) (node (lf 129205167022219) (lf 6241820755) (lf 13872528070710125068344) (lf 15435874339))) (node (node (node (lf 1215980696489771014) (lf 138554706460786) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1515577) (lf 139103053652125) (lf 3162407)) (node (lf 100615582834823) (lf 11806492703664571285536) (lf 136904835915977) (lf 3408225)) (node (lf 6510092321) (lf 14966988999) (lf 1666395641519816786) (lf 3506559)) (node (lf 96218744414351) (lf 16443416725) (lf 14020102025498824900700) (lf 16644423800)))) (node (node (node (node (lf 4764917767) (lf 133053390143546) (lf 4764917767) (lf 4764917767)) (lf 63225878454323) (lf 53332287332377) (lf 8658034801)) (node (lf 7674638247921714299016) (lf 32439015923739) (lf 1013431976714698912) (lf 3440955)) (node (lf 237595) (lf 126457260597382) (lf 129758144315562) (lf 3391851)) (node (lf 12282355879) (lf 15101206733) (lf 68727329415253) (lf 10201096216))) (node (node (node (lf 10268844169) (lf 16643981379) (lf 10268844169) (lf 10268844169)) (lf 4094074931) (lf 6241804315) (lf 3482023)) (node (lf 10403111059) (lf 35738222026805) (lf 1892455) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 8560262142083443769480) (lf 139104396091597) (lf 3473779)) (node (lf 1908913) (lf 1728595) (lf 16712130743) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 1396146124410372118) (lf 53332555767837) (lf 3359007)) (node (lf 1677910023) (lf 95509714816837451367415836) (lf 1108013067185733798) (lf 3539287)) (node (lf 157232310435854) (lf 7315496973) (lf 132507057660081) (lf 3219847)) (node (lf 128655344099466) (lf 5973385237) (lf 136905641238745) (lf 16643981347))) (node (node (lf 9731956871) (lf 66524816023607) (lf 1843297) (lf 3162411)) (node (lf 100065692762246) (lf 680003) (lf 16175145161) (lf 3514795)) (node (lf 88521223381137) (lf 14966939791) (lf 135806129692899) (lf 11678122000)) (node (lf 96768768688270) (lf 5570617367) (lf 139104664527069) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 1777753) (lf 139104597409980)) (node (lf 1187857) (lf 11511056563710617616408) (lf 12987084341976316444752) (lf 3277107)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 59930564976683) (lf 3342691)) (node (lf 123156108116112) (lf 122059750949006) (lf 135805995344083) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 827456) (lf 13355786375) (lf 13355786375)) (lf 92484965266054652776169490) (lf 136904298930389) (lf 8657838145)) (node (lf 1812111379) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 221195) (lf 5973352521) (lf 62129722712109) (lf 3309933)) (node (lf 100617059360903) (lf 14027399313) (lf 112434676543674628493180980) (lf 131951596797976))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 7852204085) (lf 190221686226970) (lf 3244301)) (node (lf 14161436819) (lf 68723570860085) (lf 1612345848116068390) (lf 3342663)) (node (lf 121508719730829) (lf 15772262603) (lf 70926084186217) (lf 3309941)) (node (lf 58827831877675) (lf 679955) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 135801968418967) (lf 105181121531399715324264476) (lf 3522847)) (node (lf 3691175955) (lf 35738222010417) (lf 66527500755017) (lf 3490139)) (node (lf 4362346525) (lf 14832771277) (lf 132506722107568) (lf 3506557)) (node (lf 4094042157) (lf 16443416787) (lf 1121531562716496056) (lf 1425475)))) (node (node (node (node (lf 9799024774) (lf 12482773050) (lf 9799024774) (lf 9799024774)) (lf 16174686383) (lf 6510288969) (lf 3129472)) (node (lf 82208726765350394861289480) (lf 16711622839) (lf 12987084341976047943712) (lf 3408183)) (node (lf 7969714099905612644488) (lf 1630279) (lf 1630361895557480490) (lf 3457383)) (node (lf 417827) (lf 53331750395921) (lf 1108019665061036210) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 16241279040) (lf 11208417415) (lf 11208417415)) (lf 133603213631667) (lf 123709622395033) (lf 3227907)) (node (lf 5570224147) (lf 846779546229620890) (lf 15705358563) (lf 3473729)) (node (lf 102814874558611) (lf 14564270279) (lf 68727060930605) (lf 3441009)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 139104664576213) (lf 10469269532))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 31339772796967) (lf 6510321741) (lf 3227925)) (node (lf 86321931657363) (lf 68723839311925) (lf 135805324288199) (lf 3244369)) (node (lf 8117414157133615939724) (lf 5436448843) (lf 62129454063665) (lf 3408249)) (node (lf 102816082649227) (lf 16242073746) (lf 66527500640313) (lf 12482723875))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 1107986675685277846) (lf 123709890863261) (lf 3260709)) (node (lf 450583) (lf 11806208974138999439392) (lf 136905372803303) (lf 3277149)) (node (lf 6509830169) (lf 15906480269) (lf 64329148555315) (lf 3408255)) (node (lf 7315234829) (lf 14564368533) (lf 68727329366077) (lf 15704899690)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 5973286937) (lf 8658067569)) (node (lf 97317584773263) (lf 33539064487979) (lf 123709622460577) (lf 3211577)) (node (lf 7969822190145161560200) (lf 15503794375) (lf 129207851638955) (lf 3260777)) (node (lf 56628540137479) (lf 62128917192721) (lf 2007157) (lf 100065759117336))) (node (node (node (lf 1188989885655097350) (lf 15435874371) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 133053122240658) (lf 1008925627771322520) (lf 3326211)) (node (lf 10403094675) (lf 846779546229620890) (lf 860261) (lf 3178821)) (node (lf 1286173) (lf 15638077641) (lf 139104396091627) (lf 3359091)) (node (lf 1908903) (lf 123709085524113) (lf 138555110105300) (lf 10469507100))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 1396146674501828646) (lf 8389369933) (lf 3375389)) (node (lf 1237015) (lf 68723570810909) (lf 1108013067185963206) (lf 3424599)) (node (lf 1812127759) (lf 7315529805) (lf 13577380161132188794928) (lf 3506553)) (node (lf 102266259726474) (lf 7852433491) (lf 13872528070709319761976) (lf 15704342563))) (node (node (node (lf 96216999387275) (lf 138555109113976) (lf 96216999387275) (lf 96216999387275)) (lf 35737953558581) (lf 1008927826794610844) (lf 3211559)) (node (lf 83573018345606) (lf 11806492703664302850080) (lf 16712016103) (lf 3440993)) (node (lf 53330676293661) (lf 14027382927) (lf 1666395641519816754) (lf 3539327)) (node (lf 792729753094504590) (lf 9003002018649834406036) (lf 14020102025498824900668) (lf 16912859260)))) (node (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (lf 32439284424723) (lf 66526963769417) (lf 8658034785)) (node (lf 7674638256168252850316) (lf 1414163272303001642) (lf 1013431976446263456) (lf 3506491)) (node (lf 3959660571) (lf 1646665) (lf 129207784521898) (lf 3441003)) (node (lf 11745419399) (lf 16174948557) (lf 68727329415221) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 16912449603) (lf 110511187435657) (lf 110511187435657)) (lf 3557187605) (lf 6241738779) (lf 3514795)) (node (lf 12013723795) (lf 35738222026797) (lf 57731273482311) (lf 3293509)) (node (lf 121506840682651) (lf 1663051) (lf 131957302051020) (lf 3506547)) (node (lf 1908921) (lf 696403) (lf 16577880295) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 101717107957911) (lf 68725987057741) (lf 3408159)) (node (lf 3691192343) (lf 139100906021021) (lf 1108012517094375590) (lf 3359067)) (node (lf 157231907782670) (lf 14027432139) (lf 132506789224625) (lf 3375485)) (node (lf 3288703019) (lf 7852499029) (lf 1121531563521933528) (lf 16912449571))) (node (node (lf 11745239183) (lf 66524279136281) (lf 53332555800657) (lf 3244331)) (node (lf 1253401) (lf 811075) (lf 16712016073) (lf 3539297)) (node (lf 123705863938201) (lf 14966907023) (lf 135806129692883) (lf 100065222246416)) (node (lf 96768768655502) (lf 188022394601542) (lf 139104664527037) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 62126769446929) (lf 6510288981) (lf 139104597278908)) (node (lf 26939175854093) (lf 11511308765289750364184) (lf 12986944727638820388896) (lf 3309875)) (node (lf 88520954912905) (lf 1745097) (lf 1630362445917470794) (lf 3359079)) (node (lf 123156108083344) (lf 122059348295822) (lf 135805995344051) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 15435874368) (lf 10134610055) (lf 10134610055)) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3162371)) (node (lf 3422724115) (lf 103916399648923) (lf 106994141352965631956762658) (lf 3375425)) (node (lf 483355) (lf 7047094345) (lf 68726792478797) (lf 3342701)) (node (lf 127005875364007) (lf 16175079633) (lf 112434676557187076642734132) (lf 133051108442136))) (node (node (node (lf 2885804043) (lf 133055940280416) (lf 2885804043) (lf 2885804043)) (lf 4094074901) (lf 190221015138330) (lf 3162383)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 1612345298024710182) (lf 3162443)) (node (lf 6936696433977169445004) (lf 15772246155) (lf 62129722695761) (lf 3342709)) (node (lf 58827831861259) (lf 7718199315) (lf 66528306077785) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 135801968320663) (lf 139103322218709) (lf 3178789)) (node (lf 188435) (lf 35738222010401) (lf 66528037642313) (lf 3539291)) (node (lf 6509830173) (lf 15906513101) (lf 1085497268139327664) (lf 3539325)) (node (lf 3288702989) (lf 14295916693) (lf 1121530463204868280) (lf 15033811040)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 132503030849681) (lf 8120967257) (lf 2023647)) (node (lf 79724190736521) (lf 136901614297241) (lf 123710025212065) (lf 3424567)) (node (lf 7969822190145161576596) (lf 6912811079) (lf 130307900334283) (lf 3539303)) (node (lf 811043) (lf 62127843418129) (lf 1108019665060905138) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 16643981376) (lf 13355901063) (lf 13355901063)) (lf 133602945163411) (lf 136904298930329) (lf 3260675)) (node (lf 3422773267) (lf 103366643826858) (lf 16242229475) (lf 3506497)) (node (lf 102814874558603) (lf 15638012103) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 1450151) (lf 123709085556881) (lf 139104933028053) (lf 11678220316))) (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 31339772796951) (lf 8389402717) (lf 3375385)) (node (lf 117108525703317) (lf 35738221912093) (lf 135805190037671) (lf 3260753)) (node (lf 8117414155484147122316) (lf 6241755211) (lf 13577380161132188991568) (lf 3424633)) (node (lf 129205167055019) (lf 1744981) (lf 13872528070710125199448) (lf 524323))) (node (node (node (lf 1140973579) (lf 138554572243056) (lf 1140973579) (lf 1140973579)) (lf 1107986675685179542) (lf 139103322218653) (lf 3309861)) (node (lf 3691175943) (lf 11806492703664571351088) (lf 132506789404873) (lf 3318163)) (node (lf 4362346513) (lf 14966989003) (lf 64329148424243) (lf 3441023)) (node (lf 97318524510375) (lf 16443482325) (lf 68727329235005) (lf 16107552880)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 8120901657) (lf 8658067553)) (node (lf 114909770817679) (lf 33539064487963) (lf 1013431976714764496) (lf 3359035)) (node (lf 1269787) (lf 13490512007) (lf 129758144512202) (lf 3309929)) (node (lf 1324087979878400006) (lf 12396644407632368042000) (lf 68727597867123) (lf 102264782405656))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 133053390676114) (lf 1117012018828214424) (lf 3350935)) (node (lf 12013707411) (lf 102816283967642) (lf 893029) (lf 3195205)) (node (lf 33537319477275) (lf 15638143177) (lf 132507057873101) (lf 3391859)) (node (lf 1515697) (lf 132506252353681) (lf 16712130803) (lf 10469531676))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828630) (lf 8389369885) (lf 3490077)) (node (lf 1677910035) (lf 68723570745373) (lf 1108013067185963174) (lf 3473751)) (node (lf 157232310468630) (lf 5436448781) (lf 13577380161131920359472) (lf 3539321)) (node (lf 128655344124075) (lf 6241853525) (lf 136905775554793) (lf 16107044899))) (node (node (lf 9731956875) (lf 66524279136309) (lf 1135028616360984732) (lf 3309863)) (node (lf 100065759912082) (lf 581699) (lf 136905372803273) (lf 3473761)) (node (lf 53330676293657) (lf 14966988943) (lf 1666395641519685682) (lf 83572547584016)) (node (lf 96768768688294) (lf 5973368903) (lf 14020102025498824769596) (lf 102266795671606)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 63225878470707) (lf 53332287234073) (lf 8658034753)) (node (lf 7674638256168252850312) (lf 1414163272303001626) (lf 1013430876934635680) (lf 3522875)) (node (lf 3959644179) (lf 5436416071) (lf 1941613) (lf 3457387)) (node (lf 15503581351) (lf 14027432081) (lf 68727597867093) (lf 10201374744))) (node (node (node (lf 1138699) (lf 15033213024) (lf 1138699) (lf 1138699)) (lf 7852171315) (lf 5570650139) (lf 3547567)) (node (lf 14161207443) (lf 35738222026781) (lf 57731273252903) (lf 3342661)) (node (lf 103914386186389) (lf 7181279307) (lf 138554371817676) (lf 3539315)) (node (lf 1908873) (lf 7718215763) (lf 16577880247) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 135802102669491) (lf 53332555702301) (lf 3440927)) (node (lf 204823) (lf 12685099164) (lf 1908841) (lf 3391835)) (node (lf 1318945) (lf 14832738507) (lf 132506990739664) (lf 3391869)) (node (lf 4094009387) (lf 7852433429) (lf 1121531563521933496) (lf 12215238710))) (node (node (lf 11745222795) (lf 35737953542169) (lf 53332555800609) (lf 3309867)) (node (lf 31337759301653) (lf 630857) (lf 1117024664621465800) (lf 3162467)) (node (lf 123705863938193) (lf 122059750981830) (lf 135806129692851) (lf 102264245534736)) (node (lf 96218677297294) (lf 188022394601494) (lf 139104664395965) (lf 12214640694))))) (node (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1369155862660481040) (lf 8120901717) (lf 139104060407996)) (node (lf 44533509398543) (lf 11511308769138242387992) (lf 12987084341976316444704) (lf 3326259)) (node (lf 101715631349909) (lf 1745101) (lf 1630362445917470762) (lf 3408231)) (node (lf 319523) (lf 1712209) (lf 133605898215603) (lf 133050571571216))) (node (node (node (lf 11208351879) (lf 15704342592) (lf 11208351879) (lf 11208351879)) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3187075)) (node (lf 1812127763) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3408193)) (node (lf 3959644179) (lf 7047159881) (lf 68726792478765) (lf 3285391)) (node (lf 127005338427527) (lf 15101206673) (lf 139104933028083) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 136354475212896) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 1810525) (lf 3244303)) (node (lf 1220629) (lf 68723570860061) (lf 128108608643271) (lf 3342667)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 62129722695729) (lf 3252619)) (node (lf 10994520700901422022666) (lf 7718199315) (lf 66528305946681) (lf 1425443))) (node (node (node (lf 112159850864778) (lf 138554169589866) (lf 112159850864778) (lf 112159850864778)) (lf 828762948696850582) (lf 123709890928797) (lf 3195173)) (node (lf 3691175943) (lf 35738221944865) (lf 13282160193960349040712) (lf 3178845)) (node (lf 2214797329) (lf 14027432077) (lf 1990771) (lf 3359103)) (node (lf 7315267629) (lf 14832836821) (lf 2072701) (lf 1425509)))) (node (node (node (node (lf 1006706695) (lf 123157785346106) (lf 1006706695) (lf 1006706695)) (lf 16174686353) (lf 6510288921) (lf 2015454)) (node (lf 114908697059469) (lf 16711622809) (lf 123709890961617) (lf 3506487)) (node (lf 7969822186296669536392) (lf 6912794631) (lf 130307900334251) (lf 3178857)) (node (lf 1315106070263595042) (lf 62128917192777) (lf 1099011914909499570) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 16912449600) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 136903761928345) (lf 3285391)) (node (lf 5570453523) (lf 103366643826842) (lf 16242262243) (lf 3522881)) (node (lf 85772310036618) (lf 13490512009) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 1515687) (lf 132505178579089) (lf 136355885498580) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 16107044965) (lf 10403029131) (lf 10403029131)) (lf 31339772698647) (lf 6510321693) (lf 3490073)) (node (lf 116558434312338) (lf 68723839311917) (lf 127008828350631) (lf 3359063)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 13577380161132188991536) (lf 3449251)) (node (lf 129204361715851) (lf 5973385299) (lf 13872528070710125199416) (lf 15033172003))) (node (node (node (lf 1140973575) (lf 136355683172466) (lf 1140973575) (lf 1140973575)) (lf 1107986125593821334) (lf 139103053717661) (lf 3326245)) (node (lf 100615582834835) (lf 11806492703664571351072) (lf 16175145191) (lf 3375457)) (node (lf 6509830161) (lf 14027415695) (lf 63228563054643) (lf 3473791)) (node (lf 97318524510351) (lf 14832803989) (lf 68726792364093) (lf 16241770610)))) (node (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 63225610018867) (lf 66526963769429) (lf 8658067521)) (node (lf 114908697043081) (lf 33539064422427) (lf 1013431976714764448) (lf 3391803)) (node (lf 3959660571) (lf 15503777927) (lf 129758144512170) (lf 3342697)) (node (lf 1324114368157466630) (lf 12396716465226405969936) (lf 66528306159669) (lf 10201071640))) (node (node (node (lf 10268778631) (lf 16241279043) (lf 10268778631) (lf 10268778631)) (lf 3825639475) (lf 6241804363) (lf 3449251)) (node (lf 14161191059) (lf 1548349) (lf 958565) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 139104127639757) (lf 3424627)) (node (lf 1450121) (lf 8855446076609772716176) (lf 16712130791) (lf 123155772080156))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 1396146674501730326) (lf 68725987057749) (lf 3522845)) (node (lf 1677910035) (lf 95507501207548606221221916) (lf 1044962122311188646) (lf 3490135)) (node (lf 157232310468622) (lf 7315628109) (lf 132507057856721) (lf 3187075)) (node (lf 128654538793098) (lf 7852466261) (lf 136905775456473) (lf 16241279011))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 1843423) (lf 3326247)) (node (lf 100065759912070) (lf 614467) (lf 16712081641) (lf 3490145)) (node (lf 53330676293649) (lf 14966939847) (lf 1666395090623021106) (lf 85771570872336)) (node (lf 792729753094504590) (lf 5973368855) (lf 14020102025498287898684) (lf 12214337590)))) (node (node (node (node (lf 10134560903) (lf 548928) (lf 10134560903) (lf 10134560903)) (lf 63225610002451) (lf 66526963769369) (lf 8657969249)) (node (lf 7674638256168252833928) (lf 1414163272302936090) (lf 1859683) (lf 3277117)) (node (lf 221203) (lf 5973286983) (lf 68727060930667) (lf 3178861)) (node (lf 12282290311) (lf 15101206729) (lf 68727597867061) (lf 126454038577176))) (node (node (node (lf 1006739467) (lf 126458870415456) (lf 1006739467) (lf 1006739467)) (lf 4094107701) (lf 190221686292554) (lf 3383707)) (node (lf 12013756563) (lf 68723839311931) (lf 1612345848116297798) (lf 3162439)) (node (lf 121508719763613) (lf 7181262859) (lf 138554573168844) (lf 3228021)) (node (lf 1044936280432230536) (lf 7718215763) (lf 16577781943) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 138553901154406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617327796375) (lf 68725987057693) (lf 3473695)) (node (lf 1677910023) (lf 16912982202) (lf 66528037642343) (lf 3440987)) (node (lf 2214830105) (lf 15906480331) (lf 132506990739632) (lf 3416479)) (node (lf 3020251149) (lf 14564368595) (lf 1121531563521802424) (lf 12483674170))) (node (node (lf 11745222791) (lf 66524816023605) (lf 53332555735073) (lf 3211569)) (node (lf 48932092846103) (lf 696397) (lf 1925227) (lf 3260771)) (node (lf 123705863905425) (lf 114362766901390) (lf 134706483716307) (lf 9664200720)) (node (lf 1450033) (lf 188022394503190) (lf 139104127525053) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8243ac4b50a5d 0x12fa43bc779040a 0x130243cc2f505f6 0xc2243dc187031a) (w 0xca41c0487d8662 0x21dc2aa487f870a 0x220e3b487049103 0x1a9432cc7690cb1)) (q (w 0x211a443c155110b 0x1e7a444c83f09be 0x1da4352488b883e 0x210c20f87a2911b) (w 0x4940aa488f90d6 0x224e40d81711123 0x1ec44ac39d0701 0x1abe31e86ae912f))) (q (q (w 0x222e42e888b107d 0x1d3244cc115055d 0x2276354889b8e9e 0x227e3a6874f0e55) (w 0x134a450c125101d 0x1d3c37948a38952 0x122a453c74d114b 0x137c2e648a982e2)) (q (w 0x22b632c86ee9157 0x22be31f87670c15 0x1d9a458c7690e91 0x22d637788b38ed2) (w 0x22e624588b78c16 0x1a52441c8830e91 0xe4c3c146958ed2 0x1bb433648bb90b2)))) (q (q (q (w 0xc0445ec18f0d76 0x23060bb848a917f 0x1314461c6390e15 0x9bc0d7826a918b) (w 0x22ce4598748918f 0x232e45588c98c16 0x9aa458c8b10d11 0xd6c43e48cd84e2)) (q (w 0x1ca2468c383119f 0xe8c18448d38ed2 0x18f433148d5873a 0x23663a3872091af) (w 0x236e0c7852f0cd2 0xc0429788d90d6d 0x192637c86488a5f 0x9aa46cc1cd03f9))) (q (q (w 0x45415848dd8456 0x238611582ac91bf 0x182a471c44f0f7d 0x18f43b948e58ee2) (w 0x23a633188e78c16 0x5c4475c0eb1121 0x23be15e87be91db 0x9ba478c0d304d5)) (q (w 0x55a479c4c50322 0x23de0b888f5824a 0x2202468c8d10709 0x5b43c0488189be) (w 0x103445c48f982e2 0x122c2e5855491f7 0x1a94377872905e6 0x23fe117800a91fb))))) (q (q (q (q (w 0x1a02480c3a70705 0x89433286818eae 0x9e41294903831e 0x15344698704920b) (w 0xca41cd83088e0b 0x226615b889891a7 0x241e0b580db02b1 0x208234ac6950d49)) (q (w 0x14cc2ae490982f6 0x2436275855e9217 0x190e32187470c95 0x1ba4325c7470d6d) (w 0x69426a490f8602 0x244e29985149223 0x2456178888502b1 0x245e41782db1015))) (q (q (w 0x24663ae875f0de1 0xaba48dc3a50935 0xa24084491d85b6 0x248637c86f6923f) (w 0xec424d49238d5a 0x18de31b868c924b 0x1a9a346c8ad0911 0xbc4493c75d0ebe)) (q (w 0x4ac096800a9253 0x24b63b486da9257 0x18ec34d492f8dde 0x1a5e3af86969263) (w 0x24c437149338cb6 0x24d630b88489263 0xc2249bc92d0eb5 0x11a42328939873e)))) (q (q (q (w 0x182a49dc4970936 0xe6424c493d8eda 0x10ac212830908d2 0x1a4249fc4771276) (w 0x119418448e791ce 0xe64184494188d2 0x1a263b486889287 0xa724a2c89d0ba1)) (q (w 0x18ec34749478426 0x252e3a786d29293 0x253e1ff894d8cba 0x19724a8c7690d9d) (w 0x2e407c49538c6e 0x255e0d2826e92ab 0x25663fd840d100d 0x1d724adc9510ddd))) (q (q (w 0x18ec330495d8ebe 0x198644686ce8c77 0x1fec4108279108d 0x1a4c3ac866692bf) (w 0x24fc4044961831e 0x89c317868292c7 0x1acc180462f8cd6 0x63c31a866e92cb)) (q (w 0xc0412088bc8c6b 0x19be2de860e8483 0x177a45ec05303f9 0x6cc2f149678b4e) (w 0x248e49182f092d3 0x14624b5c1cd03e9 0x169c2c5496d839a 0x25c6254851692df)))))) (q (q (q (q (q (w 0x1b724b9c4770c1d 0x25de36889758ebe 0x20b24bcc4a90b21 0x21b24bdc6170c22) (w 0x176a4bec85f09d6 0x20b24bfc5b50b4e 0x211a4c0c6190c42 0x20b24c1c6150c22)) (q (w 0x211a4c2c8210c36 0x26164c286230c3a 0x261e0ce84ef09b1 0x12641be835d0611) (w 0x262e4a781589313 0x7f24c4c3991311 0xf0442d498d834a 0xafc15e87c4931f))) (q (q (w 0xbc444687669323 0x264e168888d8c16 0x265640982bd0f75 0x265e3e082bd1031) (w 0x20aa4ccc1cb03f9 0xb443f9499b8782 0x137c261499d8f5a 0x214c4b08284933f)) (q (w 0x72c45e82b09343 0x268e2508840917b 0x7e24d2c1190f6d 0x26a603e89a78396) (w 0x158a469c8d30ac5 0x1be43b849ab8366 0x26b647481588ee3 0x26be077822904d5)))) (q (q (q (w 0x26c619883350ac5 0x12ba31cc6390e59 0x1fc24d9c05b0a32 0x115442449b5881a) (w 0xc1c1db49b78f6e 0x1d3c39b49b9860a 0xd1a34cc6990e6f 0x26ee1c1838506b6)) (q (w 0x14f2399c7690e65 0x26f62b1855f06ca 0x1a2e39a875f0d15 0xbba4dfc3870705) (w 0x1a5414e49c18d4a 0x1d5c31249c385de 0x63c0018665138b 0x272620f85d0938f))) (q (q (w 0x1c1a4e5c75f0e69 0x422383c7350ebe 0xfac068413d827a 0x219413c88268e6b) (w 0x189c3128002939b 0x189e19483188c4b 0x15d24e7c02d0705 0x189c1c049d18b2a)) (q (w 0x7640fe4627870a 0x9dc13c87a693a7 0x1f7413c87e093ab 0x27661d0830893af) (w 0x17d231ec63d0d39 0x9ec4e4469d8b2a 0x16402d851a9393 0x15402b851a93b7))))) (q (q (q (q (w 0x277e13c82f293bb 0x18024f0c5330a2d 0xbc0fd49e38b26 0x279e102884293cb) (w 0x18124f4c1cd03f1 0x18024f5c593056e 0x16d425649ed8a66 0x17142b849ef8b6e)) (q (w 0x27ce397871c93e3 0xa724fac1ad03f1 0x1d7c38c49f7843a 0x16f4118858e8e33) (w 0x27ee1d0838293f3 0x181a4fec5590a75 0x280615b89ff8a3a 0x1572501c63d0535))) (q (q (w 0x7fc2b144ed89da 0x1b163ab86c4940b 0x6fa503c3a50929 0x1fb2504c32f065a) (w 0x147c2fb4a0b90ee 0x283e13d882c941b 0x1eca508c74f0e11 0xf9c1844a13858e)) (q (w 0x15740dc8560942b 0x28661f48308942f 0xc2250dc4290611 0x16c42ed4a1d87c2) (w 0x288620a85d0943f 0x288e41284a1104d 0x177a512c4dd0bc5 0x250a513c5db0376)))) (q (q (q (w 0xe941be4a29873e 0x18fc3ad85f69457 0xc4e286b28c7f 0x86c4e346b38602) (w 0xec4184421b842a 0x28b624f858a938b 0x28be24d8363092d 0x28c61818307086a)) (q (w 0x125a519c22b0569 0x180251ac4990662 0x9dc3c84a3787d2 0x282418c4a398fba) (w 0x1854311882e9413 0x248e49184869477 0x1cc251ec3930915 0x16f413747318df2))) (q (q (w 0xfb42c44a3f8456 0x259e2da89669483 0x63a521c6050fe5 0x7ac45f462f8c5e) (w 0x17dc13f83dd06b2 0xbbc09b81390bea 0x7ae35286530eb6 0xd660aa88ad090d)) (q (w 0x16421eec0dd02a9 0x133c2564a458456 0x291e3af865a899f 0x292630588b30ba1) (w 0x22dc2434a4b8b2a 0x293e4ba876a949b 0x1134528c60b087e 0x4640f54a538c2a))))))) (q (q (q (q (q (q (w 0x7ae30e816305a2 0xbba52ac933053d 0xbba52bc61705a2 0x14f24a2c61d128a) (w 0xa642bb4a5986d2 0x18fc36d42998a16 0x164c2e6463f887e 0x147c2824a5b89ba)) (q (w 0x28ae23b8a2a94bb 0x122a52fc4eb0ac5 0x1b724adc3ff12b6 0x110c4488a47948e) (w 0x192c3654a61824a 0x1aca1cac3950602 0x182a325c3c30776 0x1dbe39786cb8ede))) (q (q (w 0x16dc2ee470b8e16 0x10ac212830894c7 0x7fc26e856294cb 0x299e14082f30ba6) (w 0x271250dc4231435 0x46422149c58756 0x296652c855c94d3 0x10fc38e872f0dc1)) (q (w 0x22b4245471d8a16 0x552536c15714d7 0x103c4a74a6f822e 0x110a538c3dd01ba) (w 0x27d40fe4a73889a 0x16c029838093eb 0x1104497848694eb 0x18cc35186c6925f)))) (q (q (q (w 0x1452363c0030682 0x1bda53bc3430a6e 0xe3c2a64a798e62 0x6cc26d4a7b89c2) (w 0xd1428d4a7d89a6 0x7441184a7f8952 0x18342548a7f0b22 0x239c12a4a7f8012)) (q (w 0x25264a486d691cf 0x1f7a540c0cd0f59 0x23a40aa4a83855e 0x5544a98254950b) (w 0x2a1e29987f292a7 0x1fb2544c60d144d 0x18643088a87950e 0x1b4c45284869517))) (q (q (w 0xe1c035837e914b 0x11dc3f2895b1316 0x1bec46b83dc92b7 0xe1c3d6848b0232) (w 0x1d402f837f00c6 0x17e23b87e502d6 0x121c51e844d150d 0x5ac02f8779116e)) (q (w 0x2a2420184270f22 0x18342d485890a1e 0x1532546c4770fca 0x1fb437b84df0e62) (w 0xdfc1c383a90916 0x11dc3f287e900ea 0xff44a681588e63 0xdfc325806b151f))))) (q (q (q (q (w 0x22e4548c3870716 0xc3418787310ef2 0x1f9c3e387e312b6 0x1f943f4803d0a3a) (w 0x1f82549c0eb08ee 0x26d45498a9582e2 0x11dc3f28a8d0fe2 0x187c30a8a86951b)) (q (w 0xc643f28a8d150f 0x2a3653f87dd08ee 0x109c3c8816b1171 0x2a4e2d48a890806) (w 0x2a54535ca6b02a9 0x11dc3f28a93136a 0xdfc543838701d6 0x1f7423b83190fca))) (q (q (w 0x2a34029811514fe 0x2a362278a4c94ff 0x3ac4a7c94f02a9 0x2a660e88a32952f) (w 0x2a6e0d084ef09a9 0x12a42c485ab0a7e 0x2a4254ec60d060e 0x1de4548c30d061e)) (q (w 0x17c0b58a7114d6 0x100c213879101ba 0x16a42c4850f1512 0x18343f387c70fc6) (w 0x11dc3f287e9007a 0x1bbc1c8848a80bf 0x1d9c22587690602 0x1a8c35e860b149a)))) (q (q (q (w 0x3a407280030c66 0x29c63f387c70fc6 0x29c44ad8a9114d5 0x1f1c3f187310ef2) (w 0x1fa401e851d0fce 0x256e09284770fca 0x17c3f889b5152a 0xf3423b87e5024a)) (q (w 0x293202fca990fbe 0x5943d64a71888e 0x2a7418c805e9523 0x374535405f94fe) (w 0x100c213879102d6 0x2a7e08a85a91512 0x1634115895b0fbd 0x1d8c22685f10b26))) (q (q (w 0x1bdc29986f90fe6 0x1474398848b076e 0x1f9430683cd060e 0x26d454a838708ee) (w 0x1f941c38a9f0fe2 0x17c029847706fe 0x17e53f8a9d0632 0x2a2450d8a870fc9)) (q (w 0x1cc654587f10b52 0x182a02fc30700be 0x1d743af895b8ed6 0x1e42543c5f314ff) (w 0x5343d64a9d82d6 0x17c42f98455056e 0x1d9c3b4875b029b 0x1fc43f98a8b0c16)))))) (q (q (q (q (q (w 0x16a42d583f107da 0x16c28685890b26 0x183428e805f00a2 0x2a7e03589ac80bf) (w 0x5ac549838706fe 0x3841838a1b0fca 0x16a454484270f22 0x182c3b886d69527)) (q (w 0x2a4a550c3ff0ee3 0x16a42c484a90632 0x143c15a4a938c1a 0x2a8e30688ff0b22) (w 0x2a54552c8e91121 0x2a9e23b87e501d6 0x121a551caa30fbe 0x1d740b2875f0de2))) (q (q (w 0x113449585f10f5a 0x2a9c3f287df136a 0x2932554c51d08ee 0x2aa43f94aab88be) (w 0x2fc2c685930b56 0x17c005860d1546 0x23fc0e94a939526 0x18342c8851b1547)) (q (w 0x1cc618387309553 0x9a4556c1ad0ac5 0x9c43f684dd070e 0x174445585cd0906) (w 0x1d743af874b0de2 0x1fa4306844d0be2 0x1f92557c7f1136a 0x1fcc5578ab188ee)))) (q (q (q (w 0x16342c985a90b56 0x1cc454987dd045a 0x183428e8aa90952 0x29ca549c05f0016) (w 0x113409285f1126e 0x1fc454584770fca 0x164447f87df0b52 0x16242c985ab0fe6)) (q (w 0x147419d860d0a1a 0x1f7a02fc05f1526 0xb6c3d64a93954a 0x113422787f31553) (w 0x290e2268a43155f 0x5ac54988b7090e 0xf9c3f2879101ba 0x2a242018a1b084e))) (q (q (w 0x2512559c3070b52 0x1f84134817104e2 0xab42c982b7033e 0x2914115850f0b1a) (w 0x2ad653f85f0928b 0x164c2d587f3089a 0x2ae6144826c956f 0x11345264abb833e)) (q (w 0x37455d8790957b 0x2aea55fca9301a6 0x2afc0b5879101e2 0x290a4a2c60d128a) (w 0x2a545264a43888e 0x1f7c55b8a431577 0x26d44a287dd154e 0x1fc428e84770fca))))) (q (q (q (q (w 0x1d743af876a928b 0x1af635e8300954f 0x251255bc0eb1541 0x17e398805f1566) (w 0x1fb426f870b097d 0x251602f860e8e63 0x1ca42a683870929 0x12fc44185d29567)) (q (w 0x220e3f487ed09be 0x12fa493c9270bed 0x16d430747058e0a 0x17c2560c05f157f) (w 0x1fcc22684831232 0x2a8a561c5930b56 0x2b162c2851b00aa 0x5bc02982b51525))) (q (q (w 0x120a040c7790102 0x1bd40ad83fd0872 0x1cb4397865f0daa 0xea43f684df0a9a) (w 0x1fa428e80eb0102 0x163c287838700d6 0x25142de87dd158a 0xe1428e89b51586)) (q (w 0x17c18c837d070e 0x1cb2040cac10fe2 0x2a4e2a6876f8ede 0x1f9451587ed09be) (w 0xe1c56087f10102 0x17c28e831906fa 0x108c51340818fd2 0x1be436b4ac18fca)))) (q (q (q (w 0x182c55385f6958b 0x2b1e0e888fe954f 0xfca564c17f0935 0x2a0622384551502) (w 0x2b2e118800903a5 0xa84566c63d0ee5 0x6dc0894acf8c16 0x13743c8815d0ac6)) (q (w 0x272424387ed04e2 0x1bc445585d10b9a 0x17c43ae875f0e96 0x1474561844d070e) (w 0x1fcc1f883e90b26 0x227c2a6474b8b56 0x1fa43f684df1156 0x1f9424a8387074a))) (q (q (w 0x1f743f4851d0e96 0x164c2da87f10b7a 0x249a3a5c3ed07d2 0x1eb44ce8a5708aa) (w 0x5ec0ae87e113ae 0x10543f28791092e 0xfb43f9874b136a 0x16f428e83e90b56)) (q (w 0x29ca3a5c5b50fe2 0x1dac3af86dd024a 0xd1447f87df0c16 0x275c2e9489f8676) (w 0x22bc561c7491393 0x1fcc29987ed09be 0x1fc42de87e9113e 0x293244fc7e50b6a)))))))) (q (q (q (q (q (q (q (w 0x2a46223846f1522 0x25143a5889f0b1d 0x227e040850d00be 0x239a348c6b10d21) (w 0x1eb2568c0e104f6 0x111c23385f7058e 0x1e442128ad387e6 0x23fc05a87df15a2)) (q (w 0x1da43ad83450016 0x1fc43ee860b0ece 0x16f42c782130b6a 0x1da42128ab295ab) (w 0x182c56887670f22 0x14cc3f684df0fba 0x227c56a87f31282 0x1fc42de87e90a3a))) (q (q (w 0x1d2c2c782130b6a 0x204286805f128a 0x2d456987de913f 0x1d6c1a2800b11fe) (w 0x2ace30587670ed2 0x41c0bf8211037d 0xfcc24b84fd020a 0x2acc3f989410a66)) (q (w 0x26d420a87e50f22 0x1d2c2c7889f0806 0x204286805f0a3a 0x16d43f885bd0356) (w 0xa41be4081928a 0x22dc24141058702 0x6ae0828387020f 0x1e41c2830b0e09)))) (q (q (q (w 0x137c0828387076e 0xb1c14e41bf8fda 0x1c1650387e489fb 0x227e2a68a790905) (w 0x290c44f83870209 0x137c24f851b03a6 0x1fa428e87ed037e 0x6aa0dfc7e5000a)) (q (w 0x6fc29987f3089a 0x16d43f8874b136a 0xc1c02f8081128a 0xc2c55b41ab8fca) (w 0x1de403c81bf8706 0x1fb43ee83870726 0x27e652189f8916f 0x1fb445b84df113d))) (q (q (w 0x237a45bc7e90a3a 0x1b6c2fb8a73056e 0x1bbc37c87690ec6 0x2a5424346db8dee) (w 0x16d44da86db0ec7 0x22dc29987f30462 0x1434288858f13f2 0x1f944da81ab0676)) (q (w 0x1fc42de80070a3a 0x17c040874b0b6a 0xe1c54941ab928a 0x14743f684df020a) (w 0x2042da87f10fd2 0x41236dc94500be 0x17c04086db074a 0x179c29f40818356))))) (q (q (q (q (w 0x3ac4eb88e68357 0x16d43f885bd0fba 0x204286858f0426 0x17e02f89450e96) (w 0x17e02f85bb1289 0x289c30f8a1b0fc9 0x185456040818fda 0x20429987f30db7)) (q (w 0x2a2c3f885b50b52 0xc6202fc30700be 0x9b2040c37d020a 0x178a3a5c02f005a) (w 0x164c55a48b78516 0x1fcc309858911bf 0x289c2018762928b 0x182c3b387690dde))) (q (q (w 0x26d426f8ac28ec7 0x1d9c3b487630fe2 0x16043f487ed0c16 0x11343f68613128a) (w 0xc641bf47638fe6 0x17dc15f87e0928b 0x182c3b387690eb6 0x8ac3ef844d0c26)) (q (w 0x14d43f6851d0ec6 0x17c18485370fe6 0x1d8c46f858c8ec7 0x1fb4309851d089a) (w 0xc2429b87f30a6a 0x2b1c0e9476380be 0x10e420048df80aa 0x2ace0928ace93f3)))) (q (q (q (w 0x10b43c880dd1541 0x25cc3f24aa18806 0x2023b1c7631583 0xd941af87630c1a) (w 0x2b2a3b1c05f0612 0x135401781a1158e 0x146c2d984f309a6 0x12a42dd85890b22)) (q (w 0xc241af85370ec6 0x5243d6405f80be 0x57415b8115026a 0x1d8e0758154826b) (w 0x2b0e1b483650929 0x5740b281470f59 0x26d42c98a269597 0x1d6c52685f10806))) (q (q (w 0x182c3b387691596 0xf2422680c1016e 0x1fb430f805f0a3a 0x1fcc1b58369060e) (w 0x1bb43a14acb8a6e 0x2b4e18085a30d76 0x17342e983890486 0x1ca43a48a7b0a9a)) (q (w 0x6ac45784df0c3e 0x289c3f881ab936a 0xc241e683df07c6 0x1f9c3f1861f1596) (w 0x1fa402f851d0ace 0x137c25f4acb8fda 0x2b5e0da826c95ab 0x2b2e3078acb1561)))))) (q (q (q (q (q (w 0xf8c56cc3df144d 0x17c56585350612 0x2b764a583fc95b7 0x2b6c55dc9b51575) (w 0x2b2c29987f3089a 0x2b7e3b883fa95b7 0x2b6e3078adb1561 0x2b6c5458a270fe1)) (q (w 0x14d418483df07c6 0x178a565c05f1596 0x2b6e27984d5035e 0xc22570c1a109a9) (w 0x2b6629b85a715b2 0xe4c0ae809f0ef1 0x1d7c3788483090e 0x1d7622685f10eba))) (q (q (w 0x1d7235bc6b70601 0xdac26a81b1035a 0xf8c18484f306ca 0x2b2c254851d0b26) (w 0x1d7602f8ad90fe6 0x30c1e483070a7d 0x2b2c254875d0b16 0x1d7602f8ad90fda)) (q (w 0x2b6a571c0eb04a9 0x2b2c254875d0806 0x136a3aec60f1562 0x164c0a64ae5862e) (w 0x30c05b87f30b16 0x14dc1b4836b0182 0x17c28e83090792 0xa7a0a6cacb0952)))) (q (q (q (w 0x2b1c0e087df024a 0x12a41bb83170a36 0x162c29f8605056e 0x53418383e307c2) (w 0x1da437c875b0d36 0x26d41fd86cf0dae 0xc2c02f83b90c1e 0x2b2c254875d14fa)) (q (w 0x13ac2ed414d9582 0x1f942268aba86ef 0xf8c1bb860f08ee 0x14d43f9830907be) (w 0x2b2c02f814d0a66 0xc241f185da829b 0x1f9429a84eb1436 0x1fcc30986150fda))) (q (q (w 0x53454587f115b2 0x2020a6c05f1596 0x6aa36bc35f06ca 0x2a2c28e87e70fc6) (w 0x6ae3f487f10fda 0x1f84179817f10ed 0x275c2e984150f22 0x1cb439786ab0ea2)) (q (w 0x12540ae83870a9a 0xf840d587e5092e 0x1b5c18483cd07be 0x14742b387ed09be) (w 0x16ec3f4805f0c1a 0x16d43f88a8b0b7a 0xcec04041ab829a 0x120c21f83870d57))))) (q (q (q (q (w 0x1da43a786ef0dbe 0xff2367c6cf0da6 0x183436786d781d6 0x2a2c4da844d0fba) (w 0xf7c1f087050fe2 0x14cc29a87f30612 0x16ec2de85b50356 0x17c1dc814d0c1a)) (q (w 0x5362d3860080bf 0x12220d5ca570fc1 0x1d9c3b486ef152a 0x1c1622686cf8c16) (w 0x1fcc3f289410299 0x1de2396c6130c3e 0xd0c040472f82ee 0x1d761848a290ea3))) (q (q (w 0x17c2545c0130989 0x1514560ca270b26 0x1d6c55b84bf0806 0x1d3c38487670ed2) (w 0xff2563c60b0eda 0x56c24081230c96 0xc3c1bf806b02b2 0x198c3698ac70616)) (q (w 0xe1c1c786b10e9e 0x182c38287730eda 0x1f9c3e387e301d6 0x120622687e90fda) (w 0x289c2ee828d0865 0x13742a285f10b26 0x3bc54e8158958f 0x2c116826f01a6)))) (q (q (q (w 0xdfc035807900ea 0x12fc260830b0322 0x1d6c3318709158e 0x1da4358874f0ef2) (w 0x1dcc3b683870726 0x1fb430587050ece 0x12043ee844d0fd2 0x127c18483490fca)) (q (w 0xc2423b83430a2a 0x120602f87ed0e5a 0x183a331c1250885 0x1544a244818902) (w 0x146415181d3000a 0x180c2c6835d06c6 0x12043f985a7029a 0xc02240c30900be))) (q (q (w 0x22cc2e946bb8d76 0x127c2c447058c16 0x1c2445584bf0b26 0x1db43b4874f0e92) (w 0x22ce26f86190ece 0x1f7254ec5b30b11 0x111c4f14ac784da 0x1bbc3a484831156)) (q (w 0x79c29749e38c32 0x229e45385cc8a5f 0x1632565c9d705dd 0x164c46fc07911be) (w 0x1d241ce88ab06fe 0x5bc3b4830b0ef2 0x182c52687671166 0x146422683430c32))))))) (q (q (q (q (q (q (w 0xe763f887e90686 0x164c1bf88df0ef1 0x278c45583870726 0x22cc3b4830b0e92) (w 0x182c28c86190ece 0xe743f986190686 0x1fc43f687e9136a 0xc24240860f1562)) (q (w 0x13a425f439d80be 0x22ce14688dc8903 0x49408c8aa90fbd 0x237e1cd8a1691bb) (w 0xe761ce830900be 0x177a4f1c2f10fc1 0x1be43714aa9884e 0x2b36566860a8dc7))) (q (q (w 0x289c201816b1499 0x16a451384270f22 0x183c558839d089a 0x5341f38a269563) (w 0x17c5588ad98fe6 0x1b6a558c39d0b52 0x2ac42d48ad90b52 0x1fb236dc39d00be)) (q (w 0x1cc43f44ab19196 0x2ac655887e88e63 0x1d9c3b487291101 0x22063f687e90c16) (w 0xe1c5038ad9874e 0x2b2e56587e095cf 0x294c53981230c95 0xe1c1c480810676)))) (q (q (q (w 0x1d7c37786dd0906 0xc3c3b3876b0ed2 0x1fb4398860b061a 0x1fa43f387c70fc6) (w 0xe9450b4ae9889a 0xfce06683f295d7 0x2bb622681711499 0x121c53981350be9)) (q (w 0x113437986df0ec2 0x1d86566829c826b 0x16ac566c4650c01 0x186c3f987e515df) (w 0x18043f94af18c22 0x2bd6223844d15e7 0x1802576caed0fc1 0x2bc457687f31522))) (q (q (w 0x11dc548c7e5136a 0xe7436d87f10c1e 0x9a44eb4aed80be 0x9c426e855f035a) (w 0x1be43a985d10b9a 0x120c28a86f70b02 0x2ac450b838706da 0x11dc3f289b5089a)) (q (w 0x2bb42c985ab0fe6 0x1b6c3f88af10c1e 0x12221cec05f073a 0x113436dc60b116a) (w 0x18c409180028def 0x2a0419d86ed0886 0x64c3c885150e02 0x105424f84a70786))))) (q (q (q (q (w 0x1cc420084c30806 0x1f9c3e387e3156e 0x1fa43f684df09fe 0x1dac3af86dd01d6) (w 0x1db43a787090da6 0xe9c03346d38c16 0x119c066817b028e 0x1eb428c808103a2)) (q (w 0x49408c833b0fbe 0x2a04220843f022a 0x100c20a83f50f22 0x1b7436989c9060e) (w 0x1dac3b4875f0e92 0x137c3ee860b0ece 0x1102369c7e90fda 0x126a36ec60b149e))) (q (q (w 0x1834384c49907ce 0x18342b386d28e63 0x17c56687f30b7a 0x2bac1ce85b50fe2) (w 0x16d43f88a9100be 0x1802369c05f073a 0x271450b47539282 0x1d9e306875c8ebf)) (q (w 0x1fca3b4c6d3073a 0xd8c24f860115d2 0x237c1a180810a2a 0xc243b487e5136a) (w 0x1fc4306805f0da6 0x1252369c39d0b6a 0x1d741f483ed15ce 0x1b4c2da87f10c1a)))) (q (q (q (w 0x4d43f9475d873a 0xc242d583f107da 0x22ac3a6874f0686 0x17423b4c33b0b26) (w 0x4d43a7874d13ae 0x16ac1f883ed0fe6 0x1fb450b835b0612 0x1d743f289b50ed2)) (q (w 0x164c2bc85150676 0x16f43f4805f0da6 0x4d61ce85b50fe2 0x2bc43f6875f0fc9) (w 0x1fc409a86190c36 0x4d602f839d0b6a 0x164453e83171545 0x281a1cec05d0b76))) (q (q (w 0xe7428a457988ee 0x17c09a89710952 0xe762dd860e826b 0x1572369c3870915) (w 0xac134474d89d6 0x18643f8474f84d6 0x2d4068472d8e5a 0x1d7e2de8a448ebb)) (q (w 0x7221bbc5b706ed 0x186445541c98312 0x139e25984e68ed3 0x22a22d1c4b70b45) (w 0xbdc1a0476b8c46 0x13a625984e88683 0x16822d2c4b70b49 0x62c11345a1896e)))))) (q (q (q (q (q (w 0x8960c58224844f 0x652111c18b0445 0x12d42984195830e 0x14b625a852c8a63) (w 0x65a0e3c189038d 0xbd41884197830e 0x12960c684a48623 0x129a251c18d0945)) (q (w 0x11dc49d44a7831a 0x22a62da89688edb 0x2b6a455c61f1479 0x62c48148b58b6e) (w 0x240e3ec89a091bf 0x248a363c2f70d8d 0xbe432549238c46 0x227e30f889e8c97))) (q (q (w 0x264a49dc3031311 0x187447e49718c2e 0x18c6318800291fb 0xa319c6330005) (w 0x18ac00146298c52 0xe31680028c57 0x63a316c665031d 0x19a40c746658cce)) (q (w 0x19a6335818e8ccf 0xc020c7c66d031d 0x1ae4180466b8d6a 0x182e3b9860a8603) (w 0x1952327c6f90c9d 0x1ac432846558df2 0x195e35886568ca3 0x1afa336c7570df9)))) (q (q (q (w 0x1d5c32246b18eae 0x19c63ab86708c8b 0x18a233cc7570cf1 0x1d6433246298eb2) (w 0x19ae3ac866a8ccb 0x18aa35ac7470e7d 0x1d1c333462b8e8e 0x1ade3a386b68ccf)) (q (w 0x1b3235cc7270dfd 0x1c9c38946bf8e4e 0xe39380028d9b 0xc02334c7270cd1) (w 0x1bb431843018e4e 0x1aee37686ba8c63 0x19da320c6a30c81 0x1a8c34346778d46))) (q (q (w 0x1a8635186a08d0f 0x1292319c6a30c65 0xbec25144a585f6 0x129e17d84a68947) (w 0x128a252c4b10949 0x12c425344a38962 0x1a8e1b289fc894f 0x2af2376c0591365)) (q (w 0x185437b46f98c2a 0x1bf630b87e08def 0x18441d385791101 0x16d424a87f1070e) (w 0x1d4c3f989730c1a 0xc241f083df07c6 0x1aea37fc13500be 0xfec389c411080e))))) (q (q (q (q (w 0x1cfe185837c8e4f 0xc1c3a3c76712e5 0x1bfe23b839d0dfe 0x147428f87530fe5) (w 0x1bfc3f584df0a9a 0x13f608d84fc8ea7 0x1fcc30883a515b1 0x173a3abc495070e)) (q (w 0x153c2f9875985c6 0x22bc31c895d0e92 0xf723b3c6cb12b6 0x1d4c3f64773824a) (w 0x220615e82ee8ea7 0x256a4c4c28114ad 0x30c2c5499392ea 0xc8c45f49a18792))) (q (q (w 0x27f614082f29367 0x22fa503c539142d 0x22bc3524a3d89c6 0x17d444c8440948b) (w 0x22bc4ad875b12ea 0x1dbe3b78552949f 0x1fb2540c6310d09 0x1cb61b283ab0e5a)) (q (w 0x1fc41c383a50ea5 0x275c0d547538b6a 0x1ca43a9873102ba 0x1fcc3d688af0d4a) (w 0x1fa4232846707da 0xc242da87f10b7a 0x16ac3ab41ab8c1e 0x183c2da87f107d2)))) (q (q (q (w 0x1e441098ad08e63 0x12541ef84250b1e 0x22bc39487310ea6 0x1f743f484ab0356) (w 0xc242da87f10b7a 0x1f820d5c6ff0c1e 0x1fc40d586ff8c3a 0x2020d5c60f0b6a)) (q (w 0x1cc60d5835d06c6 0x1eb43a9c1190ec5 0x12540ae843502f6 0x182c46b83990932) (w 0x16d42de87dd0e62 0x1cc630781ab060e 0x18643f98a070fd9 0x16d43f8872d0c22))) (q (q (w 0x6ae39881ab0c1e 0x1642396c3e11481 0x1fca398c58b07c6 0x11dc0d546fd8dfa) (w 0xdf402b83468357 0xe740d547578706 0x290629e855c8357 0x154a548c53b1599)) (q (w 0x2a8e1c383a710ee 0x56407480e50c65 0x2b361678634957b 0x110a568c99d05e1) (w 0x115408d85f7126e 0x11dc0d54ad9858e 0x249e49382f08357 0x126256dc1a904d9))))))))) (q (q (q (q (q (q (q (q (w 0x11ac1d68ae782fa 0x2bb615b85f695d3 0xbca578c05503ad 0x2be651c8af7948a) (w 0x174a57dc6a505e1 0x7fc26e82f3113a 0x163244ec5610aba 0x1ac0ab4afd8772)) (q (w 0x2c060e188be95ff 0x28b2581c11907b9 0x147c5534a2d8426 0x2332582c7eb0fda) (w 0x3744c548cd8426 0x197420a8adc9317 0x1dbe28f876e95bb 0x14e4583c4ef0ab9))) (q (q (w 0x2b460bd8ad09613 0x1f8237fc6ff0fe1 0x29fc2fa4b0b8c42 0x2c3e35782ee961b) (w 0x1b7249bc9370881 0x1eb42238b118232 0x1fbc18484670782 0xf045884b138356)) (q (w 0x2c562db860e9623 0x1102522ca4505dd 0x14742b04b17948e 0x46c49b85f49633) (w 0xc641c14937858e 0xd1c58dc057000a 0x110258fc081163b 0x13f62fa84fd0ada)))) (q (q (q (w 0x15d22b6c56d0be9 0x256c52789cb0426 0xff433082f2949f 0x1e4420a828101ba) (w 0x5f40bd88770fc2 0xc2c393466182ba 0x127c2518a7d0e02 0x23944e58ac50ae2)) (q (w 0x125a393c4b912b6 0xf0436e4b2188ee 0xb4449485f49647 0x1812494c59508aa) (w 0x26243c84b2585b6 0x21dc3b2817f0d5e 0x115416889290bea 0x1d960ae85950fc2))) (q (q (w 0x2b724c4cb131641 0x28045514add81ba 0x22bc352872905e2 0x1fcc500c3a710ee) (w 0xf0433087ad0eca 0x1fb43f0815d1626 0x125424b81ab0fde 0x1fc458989730c1a)) (q (w 0x2a8e013800a8cc3 0xff2478c21311e1 0x3744728b27958a 0x1e44595c4031653) (w 0x1fbc18483c1084a 0xff2330c6610356 0x18cc38b4b2d81ba 0x19845898578965f))))) (q (q (q (q (w 0x1fbc1e08b2a8cc3 0x198421287910356 0x27ac2e846618612 0x2544357874905de) (w 0x16fc3074b2b8db2 0x14b435d87229663 0x1c442734b3383d2 0x59c1ee4b358cca)) (q (w 0x24de22a8936966f 0x2ce62958529117d 0xc2433084231311 0x2cee2d68a269313) (w 0xc4259ec0dd1359 0x180259fc6330d86 0x2d0e2d68b418a76 0x21dc5008ad115f1))) (q (q (w 0x16e445786a50fc2 0x12543f683a712e6 0x108c58984770af2 0x26240ae83090cc2) (w 0x9c42c985de8cc3 0xafc44649898bea 0x115408d84fc9403 0x46422a844089fb)) (q (w 0x164c2ca8af295a3 0x21dc4fe879095e7 0x5f40ae817b0fc2 0x2c4e10982ae93fb) (w 0x1cdc36f4b45822a 0x2d262d78600968f 0x7fc1d7872f05e1 0x2302397c55f0aba)))) (q (q (q (w 0xebc35687791242 0x15741c3855d0e5e 0x181c15b87e109de 0x181a1d7c4470a72) (w 0x1732397c447155e 0x14cc50b44e789ce 0x11bc23883089183 0x2d2e31a8724955f)) (q (w 0x10c255cc1a11571 0x83c2b04b4d860e 0x28de1f38a36969f 0xa642224b519692) (w 0x2d4e09284448533 0x15c25aac17505dd 0x7a42964b578782 0x14b25acc5f10bea))) (q (q (w 0xca42ae452d8e42 0xccc2af4329865a 0xbcc3f047218ac2 0x2d760ff888c96b7) (w 0x17342e982430b45 0x14cc28487ea96bf 0x6841364b618a3a 0x19ac38884e696c7)) (q (w 0x15541ab852e8e23 0x2d9626f852f8a9a 0x2d9e1ab834d0a09 0x2d6635d872316b1) (w 0x2da626d832d09a9 0x2d7a5b5c2330569 0x1c943a2887505fe 0x174c0f382430c6a)))))) (q (q (q (q (q (w 0x18e444d85550ed2 0x120c44f86f50de6 0x1a340aa42ff89be 0xcc419a890a8d1b) (w 0x1d0c44d8b5e8deb 0x11245b286bb0e56 0xbfe26f82ff0896 0x744395c12d0561)) (q (w 0x227e06580c490eb 0x17d25b6c9c50931 0x25742ba8441052a 0x24f44ad873712ea) (w 0x2dc62e385f496df 0x228a0f5c45503d5 0x167459c48a38b76 0x17dc2fa8b738b3e))) (q (q (w 0x16541e08a4e96eb 0x2dde287858e949f 0x2d225bcc5290a99 0x8ac1344b7b8a72) (w 0x27ac1774b7d8b7a 0x18d43a249eb9492 0x199c33d81c896ff 0x2e0629c86008cf7)) (q (w 0x134a5c1c5350a29 0x109c1844b8589e2 0xfb450f4b87885e 0x13ac2db83771713) (w 0xf9c1b1887c9717 0xc1427a8a1e90fb 0x2e3e29a855c971b 0x157c5c8c1b50bc5)))) (q (q (q (w 0x2e5614785e29727 0x102c3c8852f09ba 0x122424583d5081e 0x2e5e2f387e30fce) (w 0xbc25ccc2bf05dd 0x2fc1194b9b857e 0x71a5cec2ad0562 0x15c20e3c62d0cf2)) (q (w 0x22da33cc93d0e6e 0x2e4a45bc5b709e6 0x4425c9c53309ee 0xc1c3304b9f8072) (w 0x3ac2004ba1860a 0x2e9625685149747 0x18ca5d3c9c51215 0x1f7c14c81c5078e))) (q (q (w 0x112c224872f0d7a 0x142c3e387e30fce 0x2e3a14cc5050a3a 0xf045944b8f938a) (w 0x552594c42d0f22 0x3c456d4ba981b6 0x2eae11582ae95b7 0x289a5d6c1b50ac5)) (q (w 0x26842c44baf8b4e 0x2ec60ae8b5a9343 0x1cfa5d9cbad0bc5 0x1540e94bb58676) (w 0x13f616384fc976f 0x24b41fd8bb5087d 0x5442204bb592a2 0x2ee656286e307fa))))) (q (q (q (q (w 0x2025ddc5350611 0x29325dec37d0656 0x2ee61e088e51772 0x2efe20187ef0fca) (w 0x1b1c36182fd0621 0x6402580a70c66 0xff41fd843f0882 0x2f0608a81568d87)) (q (w 0x19fa5e1c4a1097d 0x2a103c2070cca 0x2f1603c867f80ea 0x2f1e4b286c50681) (w 0xdf418581510801 0x137418784be82a3 0x164c05685db0c4a 0x2f2625085710aee))) (q (q (w 0x15c42bb823d0b49 0x2f362d683089797 0x2d6a5e7cbc912c9 0x128c5e54b5b84e2) (w 0xc0435d87410e02 0x1f8456682ee97a3 0x164c2cd85df04e2 0x1f8c3f38b590d7a)) (q (w 0x2d0c1844bd38f8e 0x12241c48bc69687 0xcec22081510096 0x2f560258bc682a3) (w 0x10fc220840b080a 0x10fa5ebc92d176a 0x102c20286ef02a2 0x2ee4457894b12ea)))) (q (q (q (w 0x1f9c3f6893d12b6 0x17920a8c3c10fc6 0xbcc2f882710b26 0x1bc4357895d17b3) (w 0xd2c21f4bdb8df6 0x2f625ebc92d17ae 0x12245eb86a50eb6 0x234c0ff87e117b6)) (q (w 0xdf418284f50a3a 0x1f8c3f380810a2a 0x17ac17848d389fe 0xd4c2b08b5903fe) (w 0x43a5acc5410a3a 0x2f5e18c802d0046 0x13dc2c98bad0bc9 0x10143f08b590be2))) (q (q (w 0x1d6c24384890816 0x25d449686af0de2 0x234c19d843f0dca 0xf044f787e30fce) (w 0x1fcc2db84ff02a2 0x234c27b890a91a7 0x54627f8151152a 0x5460a883870d9d)) (q (w 0x189418780ed0801 0x87c19e833f12ca 0x102c2028577087e 0x2ee44a5873712ea) (w 0x1fac250893d12b6 0x1f8c3f383c102a2 0x1f742db87e90f8e 0x29e42a941518b72))))))) (q (q (q (q (q (q (w 0x2efc0a8860e8d9f 0xc420a8c7ef0fca 0x234e1fe83fb0032 0x29e618485371691) (w 0xe02361c3c10d85 0x12e45d24b5980aa 0xd0c5c14ba58676 0x2efe18284729707)) (q (w 0x5625ecc2030c69 0x2ee43f74bdb81d6 0x5463f28151136a 0xf043618ba5087d) (w 0x1b0e496895109fe 0x237a5d2c2bb0fbd 0xcec1c04bb9846e 0x2f7e18584be97bb))) (q (q (w 0x2f8635d87430b41 0x168250ac35d1429 0xf5c5f04b7f96fe 0x17c41c48be3848e) (w 0x2f8c2f84be58bee 0x3b40cb4be38bee 0x22525f3c25504a6 0xd7c2ae48958686)) (q (w 0x27661cd89d897d3 0x2eca3a8c3030ea1 0x28dc1844beb89d6 0x2d325f6c5330dea) (w 0x1d8c3ee4b4d8606 0x2fc61af853c97df 0x285a5f9cbe91481 0xcec1c24bf197e2)))) (q (q (q (w 0x2fde11782b497eb 0x183c2da8abb0fc9 0xd7450e415182a2 0x15ec2c186010a2a) (w 0x2b2a2bdc13500be 0x26d45264583856e 0x2aee5ea8440943b 0x102c20286e30712)) (q (w 0x293447286f714a6 0x1f943f187e70782 0x13fc3f687ef0fe6 0x293c5b787de9597) (w 0x293e1e087f10b2a 0x11044b28bc90fd1 0x28441c4833f116a 0x102c20286e31396))) (q (q (w 0x24f437b8a530806 0x12bc52688e512b6 0x1f8c3f38acb0fd6 0x293c1e0860d0f8e) (w 0x5443f987ef0fda 0x293e3f28a950fca 0x2f4a565c6830445 0x294c352875b0696)) (q (w 0x2b025b7c8af0dee 0x10fc19d85150a3a 0x1bbc378892d12ba 0x102c2028b6e9583) (w 0x1f9427f86f90806 0x1fbc1e087f30c1a 0x293e527854102a2 0xcf419f8bcf0881))))) (q (q (q (q (w 0x294c37189cb1422 0x1fa4472895b127a 0x100c2058405116a 0x293c3f584af0df2) (w 0x1f943e387e30fce 0x1fbc1e087f30c1a 0x26d437c4a4f82a2 0x2a543f987e5149e)) (q (w 0x1be43f94a4f8fca 0x2f2625488b496df 0x12fc1fa8abb087d 0x1aec2a28701094e) (w 0x2574508838917c6 0x256c49e86f712ea 0x102c2028bc90fd2 0x1f9c27f8b6f0806))) (q (q (w 0x1fb42b387f30fc6 0x1d6c5f24abb8b86 0x293420588af0dee 0x170c55d87eb0a3e) (w 0x159c3f987e30fce 0x177255dca1d0fda 0x17c42c98b6f975a 0xe8427a855d0a3a)) (q (w 0x2f26378895d026a 0x1f7c3ee88b30f21 0x49406980eb01ba 0x2f241dc892f07fa) (w 0x1fcc24386ef12a2 0xabc1a78aec9167 0x4942c38bc70fbe 0x110456081150246)))) (q (q (q (w 0x24b44ae83b9087e 0x1f9c37786f11792 0x2f522c3c4ff0fc6 0x2b0621f84410696) (w 0x16a42bf8b830611 0x22bc3528b5b0bbe 0x4d402f856103fe 0x12241c38bb309ea)) (q (w 0x100c20584050b0e 0x1f922c3c7f31166 0x64c32548b3949a 0x1f742f882590a4a) (w 0x16443af85930426 0x10c09287df0b12 0xee41fb89ad150a 0x22bc3ad87c70fce))) (q (q (w 0x1202576c93d0c6e 0x140438a8633061e 0x47c5f186bb0d7a 0x10fc220833d067e) (w 0x2fac3f484ab15da 0x1d6c3718a11070e 0x22bc472893d0dee 0x22cc201840b080a)) (q (w 0x1f9c2e185870fd6 0x1fcc30687c70fc6 0x293c55d85410ace 0x1f9450e87e502a2) (w 0x2b02280c7e5152a 0x22bc37784891326 0x13fc526840b080a 0x161e1e087e30fce)))))) (q (q (q (q (q (w 0x18cc0a980150801 0xcfc08f86bd157a 0x122421f84410712 0x1bbc31d8ac50dc6) (w 0x22bc472840b080a 0x1f8c3f387eb149a 0x161c3f683c10f8e 0x121c36186ee8b0f)) (q (w 0x2e0c5e685de8d87 0x13d40ff84ad16b6 0xe1c485856109d6 0x22bc35286ef0912) (w 0x1b0c20189b50a66 0x1fbc3e387e30a66 0x22ce35d87428d87 0x272c21f8bcb067a))) (q (q (w 0x1284472895b0dc6 0x102c20288b50fd2 0x2934201840d136a 0x161c36187eb095e) (w 0x1f8c3f387ef0782 0x26d22c3c5e70c1a 0x2934361c403175e 0x54428085870c1a)) (q (w 0x13e448541518fca 0x49454145018742 0x5422c3c11511ba 0x55a0a8c7e5152a) (w 0xc943884993808e 0x1bbc3a4848b0b9a 0x6a60d48ae48e23 0x5443f2844d0fe5)))) (q (q (q (w 0x1f741148586943b 0x55c47a89070fbe 0x293e0d684d88b0f 0x237406581790291) (w 0x1ac2c381570f22 0x145c1a281d28b0f 0x14cc3978a838a2a 0x28e4587873c9577)) (q (w 0x164c0d087e10ae2 0x14343038af5056e 0x13cc26984d9093e 0x28e62db8447170e) (w 0x13c419c81b109b1 0x16dc51c8b3b0612 0x1bbc4968b528673 0x2b963a485cc9583))) (q (q (w 0x1c9a576c1b309a5 0x1f9c53e850d15e6 0x54422584470fc6 0x13fc3f783c10fca) (w 0x1dc446947278fe2 0x1f9c3b8c9650d62 0x122a53ec3c10fc6 0x1f7c5608a7d071e)) (q (w 0x544224844b1486 0x122a560c3c10fca 0xe3c27288a7914e 0x1fc4560859314fa) (w 0xdf419d83430672 0x544224844b143a 0x12e43f783c10fca 0x2edc28c43398fda))))) (q (q (q (q (w 0x2f040a3472f8e5e 0x2540478b3b07d6 0x1cbc29b83b70612 0x1eb4223838500d6) (w 0xc22047c7e5089e 0x23c1ad8a391676 0x170c2db8bd10636 0x28742f387e30fce)) (q (w 0x1f940a884490896 0x161a047c4b909fe 0x2560358bc51782 0x161e4b286b111a5) (w 0xe144eb85bf0e4d 0x111c53c89b9012a 0xc6c50e844f0f5a 0x25442c384e50ba6))) (q (q (w 0x54422584490972 0x1fc43f687e70fc6 0x235c3778733011e 0x226c3f783c10df6) (w 0xce41c3848b0de6 0xadc4f1408f8fca 0x23c1858ade8673 0x1cea047c7ef0782)) (q (w 0x2f442c38727958a 0x1f741468b628e5f 0x34c06e80eb0f22 0x122c377895107fa) (w 0x1f9c2e1872f071e 0x112422585e70fc6 0x1cbe25c84ff0782 0x1f742e9827116c5)))) (q (q (q (w 0x161c06980eb0642 0x254444d83fd07f6 0x1f8c3f386ef0de6 0x1cce25c84490896) (w 0x1ccc245838f0ee1 0x183439787338fe2 0x1f8c3f387ed011e 0x1f940a884490896)) (q (w 0x12e450e87ef0782 0x1abc0ff8338811f 0x15c4277873d0abe 0x27b424f86070b26) (w 0x111c0478abb0a66 0x1fbc1e087e502a2 0x48c319408f943a 0xdfc19d8445014e))) (q (q (w 0xc2c35e8095014f 0xe1c1c787790032 0x122c45583fd07f6 0x1bbc31d8ac50dc6) (w 0x2aec3f688af11ca 0x1f8c3f3808f095a 0x112c50e84470f8e 0x54422787ad0892)) (q (w 0x23e3f783c10fca 0x2b14245838f0b0d 0x1fb445788e50dde 0x2ab2397c7e30fce) (w 0x252c379848b070e 0x134c26a830b07f6 0x2dea3b8c5b709d6 0x13bc50249e3860e)))))))) (q (q (q (q (q (q (q (w 0x1c442c986050672 0xfec36c89510d5e 0x1f9c4f187570616 0x1fc42a084470fc6) (w 0x112425c872f0ee2 0x23c25781510896 0x1f9450e87ef0782 0x16fc0d084da940b)) (q (w 0xc2c19085d313ae 0x254444d83fb0b0e 0xe1c24586ef0de6 0x1fc425c87e30fce) (w 0x6b426a45878ee2 0x281430684ef0ac6 0x112c25c872f0b0e 0xf043f281510892))) (q (q (w 0x161e04784af0fde 0x1af414c833f0c65 0x15dc00c830d0152 0x1c644e583fd07f6) (w 0x23944ad8ac50dc6 0x1fac2c387e90942 0x1f1c3f187e7011e 0x544224844b143a)) (q (w 0x23e3f783c10fca 0xa662db84f31729 0x16e425d8ba30fb9 0x272c5cb852f1796) (w 0x256c3778729158a 0x2aec3f688af11ca 0x28741e085e709fe 0x1f8c3f386bb0e86)))) (q (q (q (w 0x5443f2844b0892 0x272c5e5452f8fd2 0x14bc3f584a112b6 0x1d0c14c87e9095a) (w 0x102c20786bb0f22 0x100c23d840d136a 0x112c22483c1011e 0x5443f287e30fce)) (q (w 0x23e3f78a1d0bce 0xc22297c3131709 0x2bb45b4458786ca 0x1bce25481350626) (w 0x12a40a6852f00bd 0x15fc280813480bf 0x14062238abb13da 0x1bcc02f83b90e65))) (q (q (w 0x111c3f187e70972 0x14043f684490896 0x1f940a88a1d011e 0x3a40ca84c480bf) (w 0x10e43b1815507f2 0xc2c18780a68aff 0x129c2bf83fb07fa 0x259404a86770cda)) (q (w 0xe1c1c787790d7a 0x2484508848b1156 0x24f431d8ac50dc6 0x1f1c3f187e711ca) (w 0x28740478567088e 0x113c3d684490896 0x17c3f487e502a2 0x23c28087ed09fe))))) (q (q (q (q (w 0x17e3f28151143a 0x235c18580950705 0x2d7c4eb87551106 0x19b43a18779094e) (w 0x259435d83870726 0x1fc418d84df05fe 0x16ec2da857b0fd2 0x1fb402f860d0b7a)) (q (w 0x1f8c3f384ff0a02 0x159c2f384470f8e 0x11242258a1d011e 0x1f940a8844f0f5a) (w 0x256503830880bf 0x25458d8307068d 0x142a17fc081014f 0x2594022866d094a))) (q (q (w 0x122c074838f0c96 0x248438c8a8502ae 0x256c21b84390c76 0x1f9c3f6872f11ca) (w 0x23c2b387c70fc6 0x1f940a884490896 0x34c56345018fd6 0x6b40da81550ec6)) (q (w 0x15ee223860511ba 0x16ac1848313149d 0x15ee27785630af6 0x181446e81a117dd) (w 0xdc418484d90b56 0x13bc223857b0742 0x169c38887f08af7 0x7fc19c86050b26)))) (q (q (q (w 0x1bbc24583870ac6 0x13bc2bd86590d4a 0x12e42808541075e 0x23c22387e30fce) (w 0x544224844b143a 0x2ac43f843398fca 0x1f7a1d7c5930b4e 0x162c15b88dd128e)) (q (w 0x140622386051486 0x9a431a822b1749 0x1f844eb82f104fe 0x1af42b181ff035a) (w 0x174418d84dd04e2 0xebc3f880950b9a 0x14042c985a70b56 0x1a9434b848b070e))) (q (q (w 0x22bc4ad89211136 0xce425588e5127a 0x1f1c3f187e70c1e 0x1124225808f143a) (w 0xce602f87e502a2 0x22a1d7c4df1391 0x192c01980450082 0x38407681ff16c2)) (q (w 0xffc2b18397086e 0xcb432086c907f6 0x1af4335830b0652 0xbfc181831b0eae) (w 0x122c1c383af0fda 0x2b14490889b0e32 0x239449e895b0c92 0x16d43ee87e90fe2)))))) (q (q (q (q (q (w 0xce430685bd0b76 0x1f1c3f187e700be 0x1124225808f143a 0x23a019c7e502a2) (w 0x1f940198a1d0d86 0x17e13f86348083 0xcc02085b51369 0x14ea019c08f0fca)) (q (w 0x152c1794041860e 0x226c352848b0ba6 0x239449e88af1242 0x23e1e083fc8117) (w 0xcec0a8c3c10889 0xfea19cc38105ff 0x2a5401943af8782 0x5a43f040338fca))) (q (q (w 0x1e441c1806b167a 0x2ba43308a650656 0x2e8451484770936 0xaba280c03302fa) (w 0xcac21a457b91fe 0x2e8451484770706 0xe0c1858aa10066 0xcc5d08a2908ee)) (q (w 0x3741e08a8e8aff 0x19260358b3c8c83 0x5ec2bfc7910afe 0x11dc24a849902ba) (w 0x19de0198ba11452 0x1ac5328b3d0f21 0x198424d832b0706 0x28a423b867708d6)))) (q (q (q (w 0x1e440b380331742 0x28a423b849b14ca 0x11ac28087791742 0x1002361c0330cee) (w 0x2be2379c43f12ee 0x23fc15947119416 0x29042ae83450a22 0xf043f7866f0e22)) (q (w 0x37453087df0de6 0xcec185832d062a 0x28a423b83810706 0x1e4401986611742) (w 0x5ec3f087910c92 0x1b0c0ae813b027e 0xcc33b844708d6 0x25d456842b38a02))) (q (q (w 0xc2c1e083af0da2 0x126420184751276 0x2e8451484770936 0xacc3d687f30066) (w 0x1fc4216857e8a03 0x1d6c4ce85f50b2a 0x100c1e08bb50fc2 0xcc5d08a2908ee)) (q (w 0xacc3d687f308aa 0x14522bfc50102ba 0x1fc42db8a1f098e 0x159c3f68b050eca) (w 0xc0c040837d1586 0x15fc24a847506ba 0x267423b8ba11452 0x1fcc22a85010fc2))))) (q (q (q (q (w 0x131e15980330f5a 0x15843f881ff1251 0x2043f084c71716 0x11d41818ac306ba) (w 0x14040ae857f092a 0xcc5d08a2908ee 0x1fcc2b382b30f5a 0x1e443248382898f)) (q (w 0x1264215832b02ba 0x28a423b8475092a 0x6ac18182b31742 0xace01984c70fde) (w 0x131e2018b290065 0x1902280c94114f1 0x1e44201849902ba 0xcac1c1806b0856))) (q (q (w 0xcc5d08a2908ee 0x15fc2238a508aff 0xcac1be83c10676 0x2e8451484770a02) (w 0x1fbc26380330566 0x28a423b83388aff 0x55c03580331742 0x5744fe87ad0232)) (q (w 0x28a423b89410932 0x1fb401982b31742 0x1b8c30588d70d5e 0xce626387f111ca) (w 0xc0c263c32b0ead 0x28a423b857f0672 0xce63f780331742 0x2e845148a071435)))) (q (q (q (w 0x278a2bfc0330566 0xcc15986611282 0x1bd43ab457f8afe 0x15fc324c3030656) (w 0x2e8451484770672 0x1af219cc2b30066 0x8f42bfc2230d0e 0x1fbc2238b108cc3)) (q (w 0xce424a846d0f5a 0xcc23b8ba11452 0x16f44b943398566 0x10a43f8827b0fba) (w 0x1c140d5842b0f22 0x1d5c45187e909be 0xc0c5d08a2908ee 0xcac19a84030fda))) (q (q (w 0xce40d584290fe2 0x16ec4b946778066 0x16f43a987dc8d0f 0x57430588d712e6) (w 0x125423687ad0936 0x28a419c86770566 0x19de01984771742 0x74409780c116ed)) (q (w 0x164c15682af0c06 0x9542e785830426 0x196431b889b0d4a 0x1eb43a980eb0cba) (w 0x29843ef45838fba 0x275c3ee858301d6 0x126c0ae89730b7a 0x137424a846d088e))))))) (q (q (q (q (q (w 0x1fc423b8a290c92 0xcb4515833b09ea 0x19dc0d58ba1174e 0x160e15980330672) (w 0x1abc3f889d71761 0x268430585bd0b6a 0x158c25585f903fe 0x1d5c19683130652)) (q (w 0x192424d84950b06 0xce40d583030cee 0xacc5d08a2908ee 0xfb418440338066) (w 0xce631187e08567 0xf0422045838fca 0x1b0e37e80328cef 0x126c24c84291281))) (q (q (w 0x1bf658587ec8deb 0x17e4388c1b50bc9 0x1cbe27a855d0ac6 0xa7a399c5570c01) (w 0xce401947658c7a 0x15742ec86008673 0x18843f687718a72 0x286c4a083990fc2)) (q (w 0xce43f280330852 0x1de601986ff0d86 0x1f84310872f0fd9 0xcc3bc84951282) (w 0x1bfc19c87e50d86 0xe9437e46c38066 0xce43f280330d86 0x1b0e1cc8a1a8673)))) (q (q (q (w 0x160a37ec6310e85 0xce19c803308ee 0x16c219cc3ed0b61 0x183a2c1c5dd07d2) (w 0x1b3c45546ff8b72 0x70428346cf8726 0x1de61b080668e5f 0x178a3c8c11b0881)) (q (w 0x2f400547ad8b72 0xb6c3d747c78056 0x1f7e226844f1012 0x9023f3c1cb0561) (w 0x4dc0f2835507b2 0x117c49141e58272 0xa04403424185a2 0xf660e682b486ab))) (q (q (w 0x2ce222fc2c70bed 0xb2c17747e989ca 0x90c2fa47eb84fe 0x18c23f9c2cb05de) (w 0xc22441c11f0246 0x1254451c46b08ce 0x24a61a9853091bb 0x24ee15c827d05dd)) (q (w 0x267645782bd15f5 0x16224dac5950ae1 0x7ea4e4c3e907be 0x8340fc49d780ee) (w 0x28160e682b093fb 0x1b1a505c3df0791 0x159c26746c7808e 0x108c5c78a1a943b))))) (q (q (q (w 0x28e610681fa943f 0xfea521c19d09a9 0x2d7a4bbc44512ee 0xe9c24c48b39166) (w 0xaba53cc60d14a3 0x188c4724a7d845e 0x2a5603d81fa951f 0x1834265832d0101)) (q (w 0x2a860ce81f48997 0x2ab615880bf0559 0x7f2558c11902ad 0xadc1784abb8322) (w 0x2b1e5c485da9583 0x2122383c7070ae1 0x2ec0054adf94ba 0x2bce29385f295db))) (w 0x146a57ac1a504d9 0x1d383a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(25,174),(32,131957302051029),(47,123617129618057371515715618),(64,1035949974046195912),(69,316949224232501751111798423584),(71,188024206589974),(74,1139543211104665800),(83,626470506293146376976849264840),(130,122059750981767),(131,576514084792107088),(154,1094503916161794222),(158,467996951341241270804879163528),(166,1139547611231781084),(168,190223229730842),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(212,1108012517094252679),(213,133605763907758),(223,8191291195523450208311),(227,30225285546889652440678410),(228,1342130966025822218),(233,8670987639222433071242),(242,212523165492200682788326650029407069528578917757329434),(245,8356662278288005276187728172826653),(259,33853612532238480413310992),(269,2028404386284037923462672724082694),(273,11289668611578937106450),(274,11289920813158069854226),(275,11289920815357093109778),(288,37782510927659965920575517),(332,136904701575321),(345,134705007132872),(383,190229135646746),(384,14794739153262386675778),(392,1468229558448218118),(404,132506990485703),(412,138554908754141),(416,1486246156249423882),(426,9150404751430072582169),(428,38689205310397979621015574),(443,1121530463808970968),(458,247617025176164643819313709072),(462,16309346526),(471,188024206590022),(492,1058448728716075162),(494,157232310468633),(505,73752592536779443454320793),(559,114852675792881974466011165),(576,7302553858654636807934968194465862),(593,194620672491619),(594,194621209362531),(595,194621209395299),(611,8634076144924318335177),(613,1112517215025447111),(615,133056142303399),(627,7627077366491404415415201427030088),(628,1621361844068098120),(630,1085497268072218825),(638,940939013525417482116043071517),(640,76473708765686172778922184),(662,14610325769466728251436),(663,1121531562649469129),(664,13429788193594314162220),(694,940873120095320660024565923891),(700,132506252443864),(701,8965964399367460831366),(703,16617053857906804222975521130776256530),(705,76171514222288910174331064),(707,130306356682952),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(773,3539072),(786,14351864145614343323654),(787,1035949973643051142),(788,14499438098204019736582),(789,14647012050793696149510),(790,1747451634491162658),(791,282280554242613596177798807570),(792,14942159955973048975366),(793,15089733908562725388294),(794,1842027226665943074),(795,3449143),(796,3481969),(797,3514655),(798,3547451),(799,38690238400125903772926012),(800,517962337806917646),(801,2269453),(802,3186959),(804,9335137990867584417993),(805,30226207992195121533763590),(807,3514649),(808,3547417),(810,3514653),(811,3547421),(812,3383583),(816,19441987887311658655405553198144315410),(817,190221686227003),(818,1769969632628015138),(819,1787984031137497122),(820,1805998429646979106),(821,14499591248083033849922),(822,3187043),(823,16309272759),(824,3186983),(827,190223229878298),(828,576524531696156754),(829,32040223802813787805073418),(831,80274080784518),(832,3186995),(835,16309346529),(836,3383607),(837,3039543),(838,38689205310393581574504470),(840,3547447),(842,2629947),(843,3416379),(844,3039547),(846,114852675792889122835365948),(848,3350845),(849,130307833077937),(853,1035949974046179403),(855,3547457),(856,3187015),(857,2028448957264014187361744988487686),(858,3252597),(859,14647165200672710262850),(860,3285347),(861,14942313105852063088706),(862,15052993570294320398402),(863,3285329),(865,136904298930385),(866,3187019),(867,32039338462675541940101126),(869,3473536),(870,3285353),(871,316946806196395081115212447761),(873,12987449150588899229728),(875,188022394601527),(877,576514084792041504),(878,70374918864922),(881,3514715),(886,1090000867430719627),(889,414376250661453846),(890,9335174021314206367904),(891,68725986951200),(892,68725987016736),(894,13761568335255637671942),(895,16711925943),(898,576527279736946744),(899,1616856045618741330),(900,1013431976244936864),(901,2941056),(904,1121530463204868273),(905,14942407690241203339330),(908,3416427),(910,3948044635120364765226),(912,132506990485680),(915,3039575),(917,846779545692643467),(918,1108019114164330709),(919,1630397080600928354),(920,1108019114164265138),(921,9335151512112900833489),(922,119307481817234),(923,3449203),(927,122059750981703),(931,1058472371370492104),(933,1107994922089635975),(934,1121528814205984976),(935,1107986675685277831),(936,1058472371169132749),(937,157233854021661),(939,1053964372555694278),(940,930969599633468175431185702961),(942,116560246309013),(943,1094498968359362743),(944,576493741612089370),(945,157233854021658),(946,1950091627960025114),(947,316950433453554853060027416641),(948,13872496542763753201752),(949,1585320401054597185),(950,139103322177696),(951,4722929494952654798896),(952,76473745654662473696542925),(953,157234122457113),(956,111610095050890),(968,1558296054108479517),(982,1121523865061097655),(995,116009685147786),(1007,6973711533054597242934),(1011,846779546028163211),(1012,20771641885508748347590385332159676450),(1013,96718788498669681859010592),(1017,940931148645387662662274818080),(1082,1058449279075721355),(1083,95667176218673),(1084,196819561537603),(1085,196819561537571),(1086,14832836817),(1087,122059348320398),(1088,96718788228419618752167965),(1089,1823994135250690054),(1090,2629919),(1091,176473763954710),(1092,9150621011627119288416),(1093,9150621011629736509529),(1094,576496490458251296),(1095,9150666047626010296409),(1096,157234122457110),(1097,86447346525242053827764246),(1098,1058467971981254798),(1099,999911830775521425),(1100,102816283074587),(1101,3449209),(1102,4888645085047460803088564462485536),(1103,63475173277808086433841299),(1104,123157785346075),(1105,123709890822301),(1106,12655042948649544515616),(1107,316949224343213745700793352224),(1108,1121529912375050407),(1109,12987016787981636993041),(1110,2892063),(1111,3383424),(1112,3088695),(1113,4192714342501109059612010883309064809450373186),(1114,136904701657304),(1115,136904701575351),(1116,576514084523606048),(1117,8855473062466563088465),(1118,846779546028261515),(1119,247613398103517356856889933858),(1120,139104396075216),(1121,3481959),(1122,1914086473058533414),(1123,135252212596886),(1124,3088512),(1125,4722911482203815600216),(1126,1107986123713880115),(1127,119311240405195),(1128,999918428516565134),(1129,12619041175976855355464),(1130,14228791441),(1131,3547423),(1132,1058448728514674830),(1133,307042076882518952194087419938),(1134,8302034751047790559389),(1135,34458075451054643992690706),(1136,1094478076094898346),(1137,1080949679992873053),(1138,3506304),(1139,576491542320398358),(1140,2351232),(1141,157234122645536),(1142,1288082824104468535),(1143,8855139778499468304443),(1144,1107986675684237335),(1145,886439423818548630703670313030),(1146,157234122457102),(1147,1288082824104468494),(1148,123154966519841),(1149,576527279267119136),(1150,1020099166546597742856454406176),(1151,1094477525801844870),(1152,1013431975237787790),(1153,74957828291419568188260376),(1154,11437526296992653131814),(1155,1288082823433101326),(1156,725165861937872960),(1157,1139543212648366288),(1158,1121528814205984944),(1159,12876277769596593307714),(1160,9076843046387410460847),(1161,1139543212648317130),(1162,38688024574640083901267982),(1163,851266649557827642),(1164,3121505),(1165,1085491220154351776),(1166,1139513522008596634),(1167,6752228991040782237832),(1168,3514721),(1169,29319845722916825407553568),(1170,8892344075504450085024),(1171,316950432973831394361021431840),(1172,13429788193594314203180),(1173,102814874558598),(1174,3383643),(1175,38689205310397982976507930),(1176,2842939),(1177,2580767),(1178,1135030260057505857),(1179,4722929496600244346909),(1180,123709286916300),(1181,96718788228419618550841369),(1182,3440768),(1183,139103321718937),(1184,139103322218696),(1185,123709286916296),(1186,8486439133692984148102),(1187,1414228693312036890),(1188,2810167),(1189,3449175),(1190,2810143),(1191,396355252263272470),(1192,3383639),(1193,2066283061724913549334),(1194,100065961238662),(1195,9076838516396282732694),(1196,1117015865104736310),(1197,3408000),(1198,3416445),(1199,1117015865104793657),(1200,1409681662438375458),(1201,8301854576272678551606),(1202,14315123807345938333762),(1203,1139547611231617208),(1204,1121531561642492071),(1205,1058448728581857446),(1206,1062978718233223343),(1207,9335174032860487893170),(1208,562985690770702365),(1209,2015457),(1210,3416411),(1211,396361852151971866),(1212,9076892588182670557362),(1213,16644055165),(1214,9298280537558256320614),(1215,1139547611231748312),(1216,16644055153),(1217,136354475286653),(1218,16644833409),(1219,1108018014988058799),(1220,7707932217884106356745869977944121),(1221,396355252263264270),(1222,1040432130981970062),(1223,133056342835283),(1224,1134992872366907451),(1225,1288070727261700107),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,842269348726947979),(1229,16241025088),(1230,4722659249284238802973),(1231,13208413754460270542886),(1232,1108019665061036244),(1233,8634085096041432768608),(1234,123155772080155),(1235,842269899086741643),(1236,102816149790859),(1237,132505111232679),(1238,70370891841550),(1239,9076640358562769608851),(1240,132505715417264),(1241,2028461339082590766840669842800674),(1242,13651153631026661310546),(1243,1135030261869445213),(1244,1080987070167130256),(1245,1053964371884097674),(1246,1135039612953886896),(1247,122059079401553),(1248,15200693613227128848416),(1249,316932297315501120111107112986),(1250,132506252378321),(1251,247607957051759257103510880262),(1252,1108019114164297941),(1253,3416435),(1254,1117021357562339383),(1255,999913476620140679),(1256,13651153631026661179442),(1257,8633913992245169733770),(1258,1116976274834137143),(1259,792729752825897095),(1260,16174973137),(1261,129207784136843),(1262,129207784038539),(1263,96718788480624496352821280),(1264,1139543212648317098),(1265,9335169527061703000269),(1266,896313094615187591),(1267,8855446014478036377617),(1268,1058448728581857422),(1269,6490997537324055928353631408422944),(1270,1139544862318485724),(1271,16712130787),(1272,111830102944390724457275474),(1273,3481963),(1274,11745443982),(1275,11585073225236054728730),(1276,1540282204549242902),(1277,1085489569477476494),(1278,1085463728873414798),(1279,139102986403949),(1280,4722929468561154244640),(1281,1950091627960090666),(1282,1058449279075868826),(1283,139104395854029),(1284,8486398591399122747526),(1285,14564352146),(1286,114852675792884724251983932),(1287,1116927895785627673),(1288,3449191),(1289,702630265642000443),(1290,121510599155912),(1291,16175169744),(1292,134704738697416),(1293,136904298930380),(1294,124807925784691),(1295,9187564045425740357849),(1296,13872528070710124806169),(1297,1053968764360220736),(1298,1121531561642492009),(1299,136905708437720),(1300,15101231313),(1301,132506252296390),(1302,1108019665059995699),(1303,1013431976446238880),(1304,9150598492535645274264),(1305,1094477526070542490),(1306,1013431976714641568),(1307,139104060383445),(1308,1085463728604979342),(1309,16912490593),(1310,20106703344301110340738612848971055138),(1311,1094477526070509718),(1312,9298244509318241714380),(1313,1108013067185963183),(1314,576496490458316832),(1315,2842911),(1316,576527280542253112),(1317,4722929499351238246456),(1318,576514084792107040),(1319,1108013067185733809),(1320,1013431976714305681),(1321,68725986967626),(1322,1292566082363932698),(1323,11806479192865420607517),(1324,9298244509318241820880),(1325,13873055053439984148568),(1326,13356005721448725102666),(1327,1121528813870252208),(1328,414371851607998486),(1329,1121530463204991160),(1330,123709622419609),(1331,62480206769714182362099314979481321497),(1332,190221686226973),(1333,38689205292379183065022486),(1334,38689205292379183065022478),(1335,1288061931168702486),(1336,995365892903338016),(1337,1558314197057093658),(1338,122059750596747),(1339,139103993348301),(1340,1112512817783898257),(1341,111225898279994892151955529),(1342,1094478076094660755),(1343,3121280),(1344,11326598117525976858630),(1345,1062978719843827886),(1346,70370891874326),(1347,576529479565672508),(1348,136905574047960),(1349,13208332681418425622535),(1350,576514084523212829),(1351,28723388481),(1352,76473561182725834091962572),(1353,576522881959002192),(1354,96768768655505),(1355,396355253806825498),(1356,8966176068551893532811),(1357,1108018014988288183),(1358,76171477328801312108347602),(1359,78623671582742),(1360,127005405601962),(1361,91819019985034),(1362,70372703862806),(1363,576529479028670524),(1364,9187586568370404130969),(1365,4722929486155286315037),(1366,103366643761299),(1367,139103053611165),(1368,157232310493198),(1369,70372704010282),(1370,576529479565672540),(1371,70374650331191),(1372,1108012514208325782),(1373,96218677100583),(1374,123623216890462264228954122),(1375,16712098014),(1376,11806767457876792705056),(1377,1067476821644869837),(1378,3514711),(1379,76171514222288910174363864),(1380,8302034751047790174353),(1381,14757656497436332810258),(1382,123617277192009961460629538),(1383,576493191252230170),(1384,190223900885021),(1385,2515308503280075497729613917339700),(1386,13208413754460270772294),(1387,1107986125526712470),(1388,4722929492201660964893),(1389,9076838516946373910663),(1390,157788039430169),(1391,896344759033901351275193958474),(1392,1108013067185963191),(1393,170428060852274),(1394,15200693644017212915800),(1395,8302034753246813462673),(1396,1013431975707648145),(1397,16175169761),(1398,98416425255046),(1399,1139544312227045589),(1400,128654538793103),(1401,114852675792886373519163437),(1402,9076838516946374090902),(1403,576496490189815840),(1406,1108019665060642899),(1407,157239759601690),(1408,17780452892580513814275794922415415330),(1409,157232310493209),(1411,132506990731472),(1412,1139543212379734221),(1414,576529479565541436),(1417,103366643630131),(1418,16711999710),(1419,157786093273114),(1420,132505111232621),(1421,8486502187386504020107),(1422,70730646949643193291464904),(1423,8634112176470116368584),(1424,123709823844512),(1425,70376462450714),(1426,1139544860908806301),(1427,235851150409750),(1429,6957492958208044348104418188001312),(1430,188022394601497),(1431,13318846477486608433158),(1432,15503966391),(1433,2271899778577775247328590166507581),(1434,277330306866276256178634063906),(1435,157231907807249),(1436,2535581007852255610590876081225762),(1437,1139547611432943829),(1439,252561531298705554139634548742),(1440,9335151511563212128460),(1441,76473745650166570851860680),(1442,103366642786331),(1443,3039579),(1444,9335169527061367455956),(1445,1643868843061641250),(1446,136354476007629),(1447,132506990542993),(1448,9335169527061367455961),(1449,190221015138363),(1450,96718788372538105631539225),(1451,203417436708962),(1452,999913480042930315),(1454,797207507151323168),(1455,7627107077052457967525339046019156),(1458,33615965075103633936962293803352315611877976113218),(1459,1630361895557636173),(1461,8929066404872709161106),(1462,8892344075504718610592),(1463,9187586568372283572432),(1464,940873120095347681622732800057),(1465,2535600817311215543855833514786850),(1466,517250467903359839220105896527952827875362),(1468,111225898334040836526440525),(1470,1094477526137757862),(1471,297140974715023048830643175458),(1472,1139544862318362829),(1473,132506923581645),(1475,136903761952921),(1477,76171514204273961841959128),(1478,76171514222288910778302665),(1480,1121531562716496049),(1481,9335174032860353749208),(1484,96718788498638895130804256),(1485,96718788498638895130738720),(1486,1089974476467519658),(1487,7969822190145161576593),(1491,9335137998015416770772),(1492,1288059732145422361),(1493,1094478076094898330),(1494,132506722107577),(1495,1139547611433165016),(1497,9187586566722412019920),(1500,34458075464566542386429970),(1501,1085497818096500936),(1502,1035949974650224842),(1503,1008927826257715356),(1505,13208386729564038815814),(1507,262473514573386303199385239562),(1509,921139219441970303187357958226),(1510,1139547611365736648),(1515,69521204522110359302250644),(1516,123616834470152191827386402),(1517,157233854021646),(1518,122059750490187),(1519,1612398074985767010),(1520,2434178864865468816033824912195636),(1521,4237315833064303522959802078134545244209348674),(1523,11438305440069220491314),(1524,1085495067505434827),(1526,1139543212648243404),(1528,1135039612953690315),(1529,9298244509318241714379),(1530,122059079401547),(1531,1094477525197996179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a57cc33509b1 0x8742ba4afb9112 0xcec28e8518960b 0x2c3e4e585749617) (w 0x16c2588c21d04a5 0xa426d45fd8bfa 0x16542e74029804e 0x2cf61c38bdc9653)) (q (w 0xa6a4fdc31513f5 0x28a25adc2150586 0x141a5b0c49b08ce 0x1b0c37a4b638942) (w 0x2dde189894096d3 0xc625bdc9b11775 0xcac18c4b85865a 0x2e3e25085729713))) (q (q (w 0x26825cac4f50ab9 0xd7c28d4b978b4e 0x7340194ba18a2e 0x2e9616887b69747) (w 0x2ec6410816f0efd 0x2ed640b81170f7d 0x21b247cc8f91761 0x184c2a64bb18c42)) (q (w 0x2e8429f8516976f 0xafc501860a8a7f 0x7d40298aa29407 0x72c0054aa383f2) (w 0x2a8a5e0c2b11777 0x16ba551c2b1155a 0x2f16303860307da 0x16ce2c587310b65)))) (q (q (q (w 0x136a49bc595126d 0x12a426a4bc98b7e 0x6d40d781f4979f 0x2f4e18584da97a3) (w 0x1f121f0c3e10791 0x7f25eac44d089e 0x27142b14be58346 0x203c22787b097d7)) (q (w 0x2fe6299855e97df 0x23a5fdc44d1011 0x12843ff48a5914a 0x44439a810897fb) (w 0x2ffe1b4853a8e6b 0x2bf2600c1cd0a35 0x12bc26b4afd8b26 0xc1423a4c038b76))) (q (q (w 0x2f544db44758606 0x30160e68bd0936f 0x2ffe3018bff0c09 0x275a603c403092d) (w 0xecc1844c098336 0xac0fd4c0b875a 0x303e5768c0d804a 0x3046306826d04d2)) (q (w 0x2abc1b1894108e5 0x6cc2ee436387da 0x16c41f4896888e7 0xd444d945b188e6) (w 0x17c42a681e3047e 0x25a6309854f0be6 0x26ce0fd805503b1 0x304e0da81af17a2))))) (q (q (q (q (w 0x181a60ac4df0a9d 0x2eb21b1c60306c6 0xa2c3d64bad89ee 0x1c1e38384be982f) (w 0x2a4e309851f1525 0x181a60cc4f309a9 0x1ec1c04c1b888e 0x307e23b83a7183b)) (q (w 0x24d651d89351041 0x113c58188ad0909 0x9dc57b4a3b881e 0x1b2a0bac1750c46) (w 0x1bca462c4a1118a 0x10543ca4c218782 0x10543c94c239036 0x10543cd4c25900e))) (q (q (w 0x103c4234c27881a 0x1e82613cc270f4e 0x2112614c841081e 0x7d2615c7a5081e) (w 0x2ec11a405580aa 0x1822616c26d04d2 0x30be18384650a76 0x249202ac05503f5)) (q (w 0x2dea618c30314ca 0x178c4de85dd07d2 0x23c393857696f7 0x6cc0fd47278782) (w 0xd1c43f4c338372 0x13dc4de487f8606 0x2ea60af8ba8986b 0x30de20185e3184d)))) (q (q (q (w 0x2bb261cc19d0955 0x30ee15782b10396 0x1ca422389ff0aa5 0xc0c1838432987b) (w 0x17f61f685fc987f 0x14ba3bcc0510ef1 0x16d44b7452f8b6e 0x2e6e30b8b9a92df)) (q (w 0x1a72620c3a11729 0x184c506469d8c22 0x2c0e0af8b02941b 0x1faa324c3310c91) (w 0x188c5aa47eb8c22 0x2f8625b8be096ab 0x9025e3c2f7178d 0x57c51d424182e6))) (q (q (w 0x232e30c88ca9477 0x2ce2525c6111495 0x187c3674b39896a 0x1fa625987e88d9f) (w 0x2dca3f9c6170fe5 0x12cc51e4b73896a 0x229e30d88a6947b 0x22723b3c6110ecd)) (q (w 0x1874595489d8c3a 0x299e30e8a669657 0x3d607a800701ed 0x280207bc61f14f5) (w 0x185c5014a018c2e 0x29ee30c8b649407 0x2d96315864700e1 0x2faa621c05b068d)))))) (q (q (q (q (q (w 0x12842604c45841a 0x31264d981f4988f 0x9b413385bd0469 0x31362dc84729897) (w 0x25da627c05d0c4d 0x31461c0830b0676 0xa0e33286930505 0x314e42f84df10e5)) (q (w 0x652396c72d1341 0x16fc57a4c558ce6 0x216c26f886e95eb 0x215c26f886498af) (w 0x141a2862690af 0x316e047884498b3 0x4ba62ec1cd1545 0xdac0344c5f8172))) (q (q (w 0xdae03d809880d3 0x1452630c12b055d 0xaba631c56106de 0x8ac2d94c658172) (w 0x31a60e6851698cf 0x31ae436859510d1 0x71a636c4550f81 0x19a434f4c6f83ba)) (q (w 0x1fc4f283848d3f 0x31c62ca880693cb 0x2ab4158805b025d 0x11dc2498bbc98e7) (w 0x279630689e498eb 0x163263bc4df0b9d 0xac1354c798b7a 0x1af263dc22b16fa)))) (q (q (q (w 0x10540474c7d97b2 0x2f1402085ae98ff 0x94136404197fe 0xcc42f14027804e) (w 0xc541bf43338666 0x320605c82b48b5f 0x3152641c51d0a9d 0x6941344c858cca)) (q (w 0x29fc34e4c878b7e 0x2bf42fa4a7f8c22 0xe942b14afd8882 0x322e2068a4c9913) (w 0x2ce43f484110b99 0x12442f24c8d8c22 0x87412a44918bfa 0x323e2db89728bfb))) (q (q (w 0x1834144819904d9 0x324e47488f49923 0x32562da85a70bb9 0x293264bc61b0db5) (w 0x21143d2861b083e 0x52402780669933 0x186c45c404f829e 0x326e08c87b0829f)) (q (w 0x327607580dd0f25 0x1fd264fc3a90ac5 0x1b2a650c5bd01d6 0x3ac12b4ca38c26) (w 0x329e08b8ba8994b 0x241426085931459 0x226c31b8a110b9e 0x320e0ff8c82945b))))) (q (q (q (q (w 0x32a613b816905dd 0x32ae25b8243031d 0x2c1262dcac518b5 0x18744354b058782) (w 0x11ac5324cad8c42 0x32c60b4879e995f 0x31e2659c27915ed 0xfa421a4c798456)) (q (w 0x32de0cd81fa996b 0x2d5265cc4570d75 0xb2c5664b558502 0x2de61c48b78959b) (w 0x1af265dcbd90e89 0x168265ec45b08ae 0x32e265fc2431976 0x3c41364cb988b6))) (q (q (w 0x330e2b38c2c9983 0x33162e785eb0a9d 0x7e25eec06b17b9 0x1cc4d34cc7839e) (w 0x33264f98506934f 0x7e2665c44d0911 0x106c59c4ccd80fa 0x1fc4e94ccf882e)) (q (w 0x334e090862499a3 0x177a66ac4eb14c5 0x67460c4cd7885a 0x14b266cc4a91833) (w 0x1d94305452d8cce 0x1d960b88a448ccf 0x126a66dc3430a31 0x302a66ec477074e)))) (q (q (q (w 0x337e24d849708ce 0xf22670cae914ca 0x110a671c5910e62 0x146a281c5f70a06) (w 0x25d457e4ce5839e 0x1ac0fd4afd92ba 0x26ce4d98aa099cf 0x33a6035819103e5)) (q (w 0x332e30983931995 0x7da675c0e70c49 0xe6453241f78382 0x33be0ff82f099db) (w 0x1854092844d0d19 0x7ec1bd84da8d1b 0x33ce28e8c1a99e3 0x32ca67ac38918f9))) (q (q (w 0x71414f4cb38c3a 0x33e6514849499ef 0x169267dc44f0f21 0x19c43164cfd87a6) (w 0x340608b829c99ff 0x1272681c4f517d5 0x108c24b4d059816 0x10946054d0796da)) (q (w 0x176a684c4970932 0x186463b45db8bf2 0x343622786da9a17 0x1304262832109d1) (w 0x26c41b4830889d3 0x4746694d0f8ac2 0x33aa688c62d19a7 0x11dc48d4ceb81c6))))))) (q (q (q (q (q (q (w 0x344e50d849a9237 0x126424d846b1435 0x345e2d689d89a2b 0x33f62b98cfd0aed) (w 0x63c25185970ae5 0x30c1184d198e02 0x8c602384448187 0x158268dc5ab0c09)) (q (w 0xed45734d1d8a66 0x343e1f38d0e95cf 0x2bf6226812515f9 0x2bf23b2c6230ec9) (w 0x2ee24a3c125128e 0x2bf614f829b015a 0x2bd41348055181d 0x1546084bb9834a))) (q (q (w 0x15da608c199181f 0x6646244d1f8942 0x348e15b86089a43 0x2b82692c1b91929) (w 0x168a570c5bf0376 0x349e2e785d307ae 0x14c25a5cb4b0a61 0x16fc54d4d29869e)) (q (w 0x34ae19d837e9537 0x34b64ad87190a15 0x13e41844d2f8942 0x137c3ac8c149a63) (w 0x66461647598c3a 0x2f765ee85089a67 0x342269ac3ad1435 0x2dec2af4d0982fe)))) (q (q (q (w 0x1f042ca87c496f7 0x34e637c882e9a6f 0x89a69dc2790f5d 0x113443942279502) (w 0x15d61e085749503 0x1caa607c1a3181d 0x13bc64f472b8396 0x34fe03f81fa9a7b)) (q (w 0x350617a82f90801 0x6446a1c1fb0065 0x89a6a2c1ff00d6 0x158a113c18b015a) (w 0xc2c1bf4d4789ee 0x352e07589529a93 0x27d216cc69f05b1 0x11342fa469f80fa))) (q (q (w 0x353e139862c9a9b 0x30226a8c19111b1 0x1fc0fe4c098412 0x35560358bda9aa7) (w 0xd626abc3c115a1 0x103443543598232 0x356624484870726 0x2c326adc4f309b1)) (q (w 0x83c2b14b0d889a 0x1e4a6aec3a909ee 0x1e5a1aac9d506aa 0x7ea4eac9d5141e) (w 0x357e1048a0f8332 0x18340cc8ad703f5 0x1d3e306874e9ac3 0x110266dc53719b5))))) (q (q (q (q (w 0x23a6b1c6e307ee 0xc2c1d74d65929a 0x23946b18a849acf 0x113c1ac4d63949a) (w 0x2b1421c83fc86b3 0x35a64728a4d150a 0x1dea6b5c3890d65 0x1e2a6b6c78904f2)) (q (w 0xfc43ae4d6f889a 0x35c6029812e8ebb 0x1c7a6b9c1190f7d 0x116435e471f8c4a) (w 0x4946b1445988ba 0xa16349828488bb 0x1732349c1a11859 0x63a6bac4b70966))) (q (q (w 0x35de35d827f0576 0x17e22c805f05dd 0x2ac222cc4eb0bc5 0xd4c5994d798c76) (w 0x35aa599c5f10bea 0x102c6b186db023e 0xd2c2214d6b880a 0x112c4ad86db12ea)) (q (w 0x14003812e9af7 0x35fe5668cbc9afb 0x360600280070261 0x1fd26c1c6f91011) (w 0x13dc2f14d85824a 0x259c0d98c2c9b0f 0x2e7a6c4c60d0f5a 0xc945f04b9f8512)))) (q (q (q (w 0x34f61078d3c9b17 0x327a630c22918c1 0x2a107c20f09f2 0x8743b04d8d8256) (w 0x1814287872c9b1f 0x361a396c60d0c06 0x174a6c3c60d051e 0x36463118279081a)) (q (w 0x18c26c9c3c114a5 0x34ec3e14d95808a 0x365e066810c9a77 0x366610e83c10aed) (w 0x5ce31181731339 0x1f544278835117d 0x112c22486bc9b37 0x367e22688669b3b))) (q (q (w 0x18342c480c30b15 0x49c09486309b43 0x4a648b87b2824f 0x2932143c961050d) (w 0x6445e949619ad6 0x35ae0b287b297a7 0x1d326d1c44f0f65 0xcfc2224da58a72)) (q (w 0x183455c4da78246 0x36a608b81569573 0x204c40b8c771035 0x36b647a881c9b57) (w 0x1e5a6d7c0ef0015 0x35a26d8c17102d6 0x21ca6b4c40f01ba 0x1ea26d9c7a9083e)))))) (q (q (q (q (q (w 0xfbc0674db5881e 0x10ca067c1450296 0x32544b389c909f6 0x52e1ed88b2828b) (w 0x2242541c5331505 0x31626dbc08f129a 0x49440e4db993ba 0x21b452588689b77)) (q (w 0x1a4e2df86929b7b 0x11ca6decdbd10d5 0x137c3824dbf8b4e 0xe241c7814a9b83) (w 0x53c52688cb0e92 0x2e3a0a5c4df115e 0x2e3e434886118d6 0x13526e1c51f1569))) (q (q (w 0x16fc0d08dc58372 0x371e20787a28343 0x1e326e4c40f0f29 0x16544654dcb881e) (w 0x310e1ae8c429b9b 0x3362655c1871955 0x2ec6324cd98b6e 0x2de63098b7898cb)) (q (w 0x71a60ac6191829 0x62463741c78312 0x14b625a852c98df 0x3382681c3051a05) (w 0xa2c6c44ce182f2 0x2d2e25a8b4a9b13 0x86a6dfc5b51b7d 0x1854586421b8316)))) (q (q (q (w 0x22ce6ba88b2961b 0x16225bac62116e9 0x31ea6e7c4a90b76 0x16fc4884c7b8b7a) (w 0x2ee62df8bb89223 0x2a426a6c6151a99 0x16f46334a918b56 0x1dbe309876e98cf)) (q (w 0x251a1acc16506b1 0x2e3c42c49478c2a 0xebc41b4dd190d6 0x31ac5104dd385ea) (w 0x1dda6eac7a310d6 0x147c4204dd7889e 0x376e06e8a6e9bb3 0x1c2624d87090869))) (q (q (w 0x37763828a4b18a5 0x2db26efc15f0f7d 0x1c225b6c497084a 0x3052263c49b098e) (w 0x28c426347098a3e 0x28c60cc896a898f 0x203a6f0c2290015 0xc5654de3881a)) (q (w 0x1c146ee8c568007 0x37765dc80329597 0x17dc2f984551a6d 0x379620688ca9a6f) (w 0x2122565cacb1b79 0x377c3d14de7881a 0x37a60d98c489bbf 0x35ba6f5c04d038d))))) (q (q (q (q (w 0x10ec2844d6f8726 0x7e40e0829e9bdb 0x37c60f783809bdf 0x2ce44b445198a32) (w 0x20746d487c492d3 0x37ce4a086069673 0x37d6435840d1085 0x22aa6f1cde31035)) (q (w 0x373440c416f82de 0x37de40e88171026 0x331a6fcc19900a9 0x137c5944cc780e6) (w 0x36cc44787490f4a 0x2b2c457841f1116 0x20bc6e6882a9117 0x1da2447c8251052))) (q (q (w 0x1ea43cf87a50b2a 0x22bc14087490f46 0x223c23c8c271116 0x222e3378479184e) (w 0x99a594c1cb0d3d 0x8a456582710332 0xcc594800b01de 0x222e337840d1116)) (q (w 0x17ca6d9c0d307fd 0xafc50085950a92 0x22326e6c85f10b6 0x1af40c78bd90576) (w 0x21ec46583db0d76 0x35d46e684df10f2 0x284413f8389071e 0x53c52687490eb6)))) (q (q (q (w 0x5c4457893d1596 0x3736445888f1bee 0x28f40f381711119 0x116c22b85cd0be6) (w 0x29fc3a4875b04fe 0x20d43ea88af1596 0xafc4348c6b10b2 0x37dc6e6888f10da)) (q (w 0x3162445c40d1116 0x19bc445407580ea 0x2a642558ce29117 0x1cac630800a911f) (w 0x8ac4474a9985b6 0xaba447c0090b7a 0x2a944094c599bc2 0x32c0bc810898c3))) (q (q (w 0x322e4718c8a98d7 0x25926e6c1ff00a9 0x1c41c784490c8a 0x1bbc0a78a4d1156) (w 0x35ec2068645915e 0x2a9447a81250022 0x18ec4058823103e 0x30526fbc03d11ca)) (q (w 0x2f6431a888d03d2 0x232c13f83db0d7a 0x137c43c887b1b82 0x35d449e8a110e52) (w 0x31826fdc8af0e92 0x204c47a86450022 0xe241c78dfb1066 0x1d240a78a4d1aea)))))))) (q (q (q (q (q (q (q (w 0x1916472863b115e 0x1912630ccbb1a4d 0x2ca46fb803d081a 0xe3c6fd46458066) (w 0x10340a78a4d0712 0x349e03d8d5e9977 0x1bbc20688ab0efe 0x17a6fbccbb115e)) (q (w 0x29343528203071e 0x1034457888d029e 0x316415b82db0f76 0x1f44419884b104a) (w 0x15a41fd405f9bee 0x1ec1c1830b15aa 0x53c45583870efe 0x22bc37788cb0296))) (q (q (w 0x284443c88e5158a 0x103441184df127a 0x227c4ca45699976 0x114567829f0426) (w 0x1e7c669863302ae 0x259435e80dd01d2 0xfec06983b907a2 0x1ec1c1830b07fe)) (q (w 0xe1c1c4838f1176 0x293431d8ac50c7a 0x1f44472860b029e 0x204c412884b1066) (w 0x15a4005840d0142 0xcc44585e700be 0x8a415a405f8c8a 0x1bbc3694645839a)))) (q (q (q (w 0x1114185892d0706 0x19bc4c746d392ee 0x189c19d86d2913f 0x53c45d807b113e) (w 0x15a402f840d022a 0x17e44585e70066 0x2a642b4c1711ad5 0xff40b8899a8da7)) (q (w 0x1284415489f881a 0x13046dc8171104e 0x22ee25682670322 0x8d445d80d3113d) (w 0x120c5b38a7a846b 0x22cc2c48389093e 0xff418683b907a6 0x35d426f80d31b66))) (q (q (w 0x16f42b38593081a 0x26845058d9687a7 0x644260849f0b12 0x8d42de83d304da) (w 0x5742b48db10bce 0x22bc3a487290dde 0x256c38c88e5158a 0x137c49e8a1110f2)) (q (w 0x232c2c98dc104e2 0x209211ac6d3081a 0x2c11a83d382e2 0x1b4e16d8c58846b) (w 0x227e138803918d5 0x11e447c840d1b82 0xf4c6d880ef0ad2 0x17c019888b046a))))) (q (q (q (q (w 0x8d631e8dee80bf 0xadc0cc8dcd1119 0x1c2445c1cb0562 0x18ac35e86470722) (w 0x1c600880e50c66 0x24ec38282bb1479 0x22bc352828116aa 0x22346bb82f28c57)) (q (w 0x22bc35280870722 0x5e4104809a810f 0x1e8c043878500c6 0x53c22483870c56) (w 0x213c41a87d5149a 0x35ec6458df500d6 0x18ec23c812511ee 0x20a4445881711ca))) (q (q (w 0x36bc133464790b2 0x9c414081990f46 0x316411482b70eca 0x17c00588290066) (w 0xadc44f87649177 0x1e1406581790292 0x34c31580870f46 0x238c55288f70892)) (q (w 0x18ec42788350faa 0x53c1a8844711ca 0x20a423c8df5149a 0x21a2315c8170016) (w 0x18aa44fc3c10cde 0x17c42c86471176 0x227c222462b8066 0x20d43ea8071008e)))) (q (q (q (w 0x1b8c6bd8a85109e 0x1124472863b02ae 0x37d408a8a4d029e 0x18ae02f862b08f2) (w 0x191e0c780111b29 0x17c41481710c55 0x7ca315c7f100bf 0x8143c480730332)) (q (w 0xac415b888d03fe 0x72c02f886b105a 0x349c3c447f18c56 0x227e22786db0726) (w 0x21bc45dc3c1087d 0x1ec1c0866f0676 0x332c36d8789070e 0x1f0c3698873089a))) (q (q (w 0x22bc377886b113e 0x17c3f888e50dc6 0x8dc63e47f18c56 0x35ec3b0838f079e) (w 0x343467d82ef149a 0xaf422781730236 0x239437188af0d4a 0xfdc03888b882e7)) (q (w 0x11746bd84450892 0xcec449812511ea 0x1b8c31d803d0c4e 0x20e4429881b11ca) (w 0x1fc4315807d0fb2 0x357a315c05f105a 0x8b4437489f80e6 0x11141dc83c1018a)))))) (q (q (q (q (q (w 0x1ac06586270676 0x49447a80d30f4e 0x18ac00588931ad2 0x1f0c47286e30c76) (w 0x20b43f8881b02e6 0x1f6441c885310d6 0x3a44b040c580be 0x214c41c87d9150a)) (q (w 0x21ac09687c3089e 0x31401e811500be 0xe3c20588b882e7 0x39422486b28c57) (w 0x35ec449845d01d2 0x45442988390fb2 0x18ac472863b007a 0x20b443581731036))) (q (q (w 0x358a0b9c0c500be 0x45409587c3089e 0x31402f81730016 0xf0415c82248d67) (w 0x1142228667159e 0x1af43428633008e 0x23d407484490d76 0x18ec37188931ac6)) (q (w 0x1f644728d7b0c56 0x28408a88531072 0x20b443582491036 0x1acc06281730016) (w 0x17c416817100be 0x1ecc2068a8c80bf 0x5ce019888b018b 0x121c319830d1b39)))) (q (q (q (w 0x23c07480e5075e 0x1f34412882b081a 0x2484562881f1046 0x62c0c68576844b) (w 0xc3435e86330c57 0x23c1d780e901ca 0x1cec4da46b38782 0x8941e084a1105e)) (q (w 0x209441588271532 0x223c01e80331116 0xcc10581f8844b 0x5cc11281d113ba) (w 0x5ce44784ad00be 0x15fa0e8c05d16b1 0x19e42bb831d0b2e 0x12841e083fb0142))) (q (q (w 0x367c438885f0016 0x374c6ba84490896 0x2b14526814f0df2 0x24f439b889b11ca) (w 0x15fe1e08d1e844b 0x892322c6450015 0x2a640624225881a 0x1d5c1388a08818b)) (q (w 0xe1c177820b0332 0x182c0a782b70d5e 0x293422389e318b2 0x9241488225018a) (w 0xcc0b9805f0c8a 0x99a062c66f081a 0xc74325417381de 0xffc1fe87d7061e))))) (q (q (q (q (w 0x896047885b011e 0x1f5c038c07111e9 0x2b1431d86b31032 0x112449e873711ca) (w 0x1fc601e8a4d0896 0x1fc43e880711025 0x112c6e98d75044a 0x18ec562889b0892)) (q (w 0x239449e8a4d029e 0x1c6062840d007a 0x36b4224844b010d 0x20743ed883b0f16) (w 0x53c31d882f10aa 0x89647286f9149a 0x242a038c66f00e1 0x111c1c389ed14b6))) (q (q (w 0x24f4526814f1136 0x20ee1058df88fe3 0x15dc33c831d0cc1 0x239456283c1075e) (w 0x1986250893d0e6e 0x2c40c88150142 0xd7c50b488b9026 0xc2c447c75706fa)) (q (w 0x1e1a496c387075e 0x23d4035808713fa 0x222c496882b0fae 0x11242258d751ba6) (w 0x22e43a4863b158a 0x76445788e5149a 0xcc206805f0492 0x892038c0c500e2)))) (q (q (q (w 0xebc185838300f6 0x1be4562838710e2 0xcc20688e51172 0x318c0fd4087818a) (w 0x316299820b0332 0x103403887f1010d 0xe6c04a407180be 0x19bc0384087860e)) (q (w 0xcc41d800a80e3 0x6640fa422580be 0x222e0ec87f18416 0x24b645786a513d5) (w 0x8c23f3c7e718b1 0x21c435982318782 0x1be42248dd310be 0x1cdc1a88d7502ae))) (q (q (w 0x1d2431d8ac50dc6 0x239449e8a4d1172 0x237a4b0c115115e 0x2584038498f83b6) (w 0x1acc3dd4961881a 0x11242278dd30f82 0x24f439b88e5158a 0x1ace52688b906a2)) (q (w 0x4b445787491aea 0x266e038800b007a 0x1f043dd86610f79 0x41a88449089e) (w 0x22e43a48d750d66 0xa4412488af149a 0xa9c5e240018142 0x4256853313c2))))))) (q (q (q (q (q (q (w 0x1c402f899b0256 0xca000c40d12c2 0x17c11280091116 0x31454140718002) (w 0x17c4b084ad00e2 0x14c31340018002 0x19bc000407180b6 0x2fc06085908003)) (q (w 0x89615f8b0c818b 0xe0c04e803b0631 0x36c40ae807b0752 0x198623c88f9041a) (w 0x2359c07b13f9 0x602f80330cc2 0x1a6c17788cd0539 0x68c66846618d5a))) (q (q (w 0x222e0da81fa8d5b 0x27da349cae10d25 0x2e8c28b46998d32 0xe645488a28919b) (w 0x146a4cdc3a512c3 0xb4450649b598e6 0x27b62da8a2693d7 0x2e72504c51f0a11)) (q (w 0x27543fb4a5b8b6a 0x1864308886c93ab 0x5b40b18776951b 0x2d5609284409533) (w 0x209a5acc891148e 0x318e4208bc582e2 0x31f641081690f35 0x322e3d9815f0f2d)))) (q (q (q (w 0x221a65dc1690f19 0x2dc2443cca901b6 0x256c526876512ba 0x334627b8c1696e3) (w 0x33ee30986171051 0x196c4a3c697128d 0x32ee0b18cba9a1b 0x2b2268fcdd91085)) (q (w 0x32b441443b38766 0x58c3db49819302 0x1c822b4c5691042 0xc0c5df4ac98a66) (w 0x32b613f862c977f 0x358e30f86231051 0x20a26b5c1250539 0xd5417948ef91de))) (q (q (w 0x21cc30e882e9aef 0x32ec645497b92f6 0x1f140b1882e9917 0x15ee395857a9b2b) (w 0x36324ebc1a713ad 0x365e4708bab00b2 0x356a6cec20b196d 0x36342bd4d5b833a)) (q (w 0x347c424457b8e56 0x367e0d784d89b1b 0x2ec667d8bb1105d 0x2a8a67dc49f03a5) (w 0x2a8e17781ff056e 0xbca516c2791459 0x5c44234aa39546 0x36ce0b887fa9b5f))))) (q (q (q (q (w 0x36e62998363142d 0x2382692c1b51a49 0x2a62470cbab00b2 0x2eae0ae849b076a) (w 0x56412b81ff19d1 0x1abc46b869105e6 0x9c410989c299d3 0x270e0d28af504de)) (q (w 0x97c005802503f9 0x945f24dcd8452 0x35e66bc88e497cb 0x374e4a0820b1a05) (w 0x1584040835f1639 0x1dc450d4dd9874a 0xe944a085791bdf 0x185c422886910e2))) (q (q (w 0x37d641586230c42 0x20aa6e9cdd30fdd 0x374c6fbc8710c2e 0x110a6e9c4290af2) (w 0x57408c8753148e 0x228c50a87c11236 0x2fa26fcc33b088e 0x175e1d28a1b0bae)) (q (w 0x2042eb8df90af1 0x16e42db88051ba6 0x37da2ebc3a508ee 0x1d340404be99282) (w 0xc2c035898a9ba7 0x37e61be8df78702 0x20ac30b877110e1 0xe945f485791436)))) (q (q (q (w 0x2e342ed857897d3 0x2fa42148b9509ea 0x253a2ebc3a50bae 0x7e401945db81ba) (w 0x10a43a384aa929f 0x1a1e2da89a10d0e 0x2e3640486170fed 0x2e563cb86170f51)) (q (w 0x10a45f5820b0355 0x2faa0d5c6870bb2 0x6ac27b85b51722 0x2e341468b948357) (w 0x289a2ecc0eb01ba 0x6ac21185b50b52 0x1a1e0b3877e8357 0x10020d5c1ab0bad))) (q (q (w 0x287c2f245d7929a 0x2fa60d981f49723 0x37ee0aa88911935 0x1af24dac1cd1369) (w 0x369220ec419083a 0x7fc6ee4da58756 0x377617882ef04e2 0x1ca424483570aa5)) (q (w 0x153a6fec3890dde 0xb443e04a25944a 0x8143c34dff90e2 0x380e0da8d329c03) (w 0x21c2702c5ad06ed 0x28c0aa4e078c0e 0x41a051c0d50202 0x20aa083c61b081a)))))) (q (q (q (q (q (w 0x4540ad4e0982e2 0x3836474815a9c17 0xafc457875b16e9 0x5b44154b758c2e) (w 0x33843e04e0f8f0e 0x20ac704884502c6 0x5a43d24e0f9c1e 0x27d2707c82b1c1e)) (q (w 0x384e0198e11839a 0x298a70aca650939 0x14bc0d7830907d2 0x14be27985b709aa) (w 0x18d2531c37b03f5 0x68c46c4e1783c6 0x386e03e800a9c33 0x8a46404e1d9aa6))) (q (q (w 0x38860b387969c3f 0x20b2711c4a11049 0x68c6f04e258002 0x20ba713c26d04d6) (w 0x6945e44e298b2a 0x38b62eb815a9c57 0x252c12c8bd30801 0x37ca5e9c60d0c6e)) (q (w 0xca6f9c5331592 0x82c0194e2f940a 0x38ce27b855f1c63 0x20846b18e35930a) (w 0x188471a88429c6f 0x350a71ace370c46 0xdd46a14e3780d6 0x261430685dd035e)))) (q (q (q (w 0x155c49a85330d46 0x208431088431c6a 0x188442189851a2e 0x2dba351c9351042) (w 0x361a5b7c60d09ee 0x38c42b14e39970e 0x210c3518e3b89ee 0x1a8e4c288210c42)) (q (w 0xffa71ec21d1a95 0x84c18582551292 0xf7c255858d09b2 0x26c407083091392) (w 0x6bc1458a270fee 0x32542d38271036a 0x13dc29985390c1a 0x358c3118e35126a))) (q (q (w 0x2526351840f130a 0x111c1f58917009d 0x22442428a270f66 0x6142d680dd1606) (w 0xe1c6ae89d91b62 0x14e42f389850c1a 0x3ec71a89351ac6 0x254437786d911ae)) (q (w 0x188c4a4882b075e 0x388a027c6a3081e 0x164c0d6857109aa 0x272c0278b6f0ac6) (w 0x209c30683af0da2 0x12bc207898509ee 0x24d471a8d630a66 0x188c4a4882b0782))))) (q (q (q (q (w 0x1cbc4fa404f8d46 0x1ac36a87e113e6 0x36c406e8641011e 0xc2c26988250942) (w 0x252441584af009e 0x147430680fb081e 0x24d427b8533104e 0x188c4c28d631c6a)) (q (w 0x14e471c87970d46 0x38d43518d630c46 0x252027c985126a 0x25618183070756) (w 0xeba242cd31174d 0x46409444d3958a 0x7d40194129824a 0x2c12351c1b309ab))) (q (q (w 0x128443246998d32 0x252627c855c8e5f 0xf72523ca470889 0x1ea40b480dd1aca) (w 0x13a5d3c403085a 0x37dc515404f88ee 0x23444618bde9a63 0x23c250806b0daa)) (q (w 0x2fcc26e897d0c82 0x374698834310ce 0x15040278d1502ba 0x2e5421184030356) (w 0x25ec50d83ab085a 0x2e9a4bec9351762 0x1f145d881ab0232 0x20bc49a897b12fa)))) (q (q (q (w 0x14c638f853092fb 0x13ac21484230e8d 0x24d44bd8bb1143e 0x13ac5e188248e3f) (w 0xe0c5f9830b09ba 0x574320806b0702 0x230c58187b31a2a 0x23c36c86d511ae)) (q (w 0x100c0d5804f01ba 0x286c1d5842d172a 0x209c49a8bb112f6 0x1c7e4be86170e3e) (w 0x29640da83391721 0x1c7c2bc83a51912 0x25ec5d881ab0ace 0x3746104339926a))) (q (q (w 0x5fc1c18b950616 0x246c0d5804f0126 0x15e44bd8447074a 0x25f638f8bb1126a) (w 0x246c0c085d917ad 0xd7418483ef11ba 0xcec223830b1842 0xe9419c84f50102)) (q (w 0x159c2bc8b8b009e 0x25ec38f89350356 0x1bfc5c645d99762 0xe0c0358a1f97b6) (w 0x246c0ae897d0bb2 0xcec21f86e511ae 0x2e2c02783a50102 0x6ac1e084470ace))))))))) (q (q (q (q (q (q (q (q (w 0x15e44bd833909ea 0x25f638f8bb1126a 0x1ac4bd804f143d 0x2ec449a891b02ba) (w 0x8c04c4a1f8e3e 0x287c1c18b850bb2 0x235c4be856100d2 0x2c6c1e0843f0dca)) (q (w 0x13d446e80810676 0x15e42238b8b0672 0x6ac2b3804f074a 0x1c7c49a897b1762) (w 0x1a6c31d87628047 0x266027860e80d3 0x20820d5c28d0301 0xce66b188430c42))) (q (q (w 0xe942bc89491281 0x17660118981130a 0x1c7e40d861d1015 0x24d6415861d10dd) (w 0x163e1dc83c10b1e 0x3f4069810f0f4d 0x4dc2008271018e 0x1abc32b894b05d6)) (q (w 0x46c3c886e50dbe 0x31e30e87c3057a 0x23ac4d085bd0fed 0x172425f84a11056) (w 0x235c461894b07f6 0x1e4437286e10dbe 0x209c41688250f66 0x11942368447018e)))) (q (q (q (w 0xcbc185891b02ba 0x32240ff83130956 0x25042348757065a 0xe9402780230af2) (w 0x1d4a063c981130a 0x172426140fd91ae 0x192c076819307fe 0x1c34221833f067a)) (q (w 0x1fdc07e86d90dca 0x20ac08d89a10b7a 0x209c41688250f66 0xf0418d88230f9a) (w 0x18ec3a940ed8956 0x16f414e88070d36 0x21bc15e811b1342 0x84c076861d0f86))) (q (q (w 0x111c06383c10b1e 0x246c0ae846508da 0x1d5c18984ab0616 0x8c2bc894108d2) (w 0x26044c283a5009e 0x2ab453a812e818f 0x26141d2804f0562 0x11b4063871f1302)) (q (w 0x176429985ff0bf2 0x26044c280230af2 0x75c0f7887e818f 0xcb464480c703a2) (w 0x25042ec85330eae 0x26041d2857908d2 0x31e011804f130a 0x7441a38df103ad))))) (q (q (q (q (w 0x1194234893901db 0x1c4207ec023009e 0xbae2ad89d90b5a 0xc0c29c835d1ba5) (w 0x3f419c82eb01da 0x2e0207ec023009e 0x14e42ae860f0baa 0x13c24a80ed0672)) (q (w 0xbac01140ed8046 0x6d45e685e485d7 0xe7c1cc81ef1866 0x3b417583390422) (w 0x3b6063802301fa 0xe6418484651685 0x3f60118339073e 0x764002807d189d))) (q (q (w 0x13dc2af41d583aa 0x2bc40028c4e8423 0x188c41241d783ae 0x2d8c614432f907e) (w 0x16d46fa455d811e 0x197438c894b0aba 0x327403581590cb6 0x2794147862711f2)) (q (w 0x155c2dc83470bca 0x84430789a90a3a 0x381419781d503ae 0xe841cd89d90b5a) (w 0x8c02780fd074a 0x3f607681c1018e 0x14e427a83470101 0x297c2b0856303a2)))) (q (q (q (w 0x21a4310882a83ab 0x163e14781808abb 0x11b424d80c70bca 0x13c0118339092a) (w 0x100400b8b2e8b93 0x230c56284c50902 0x1c7439c873b067e 0x218442c84a10ae2)) (q (w 0x5e3ea8835109e 0x1c1c39c85431991 0x209c41284a10ae2 0x164c1e080170c42) (w 0x2844bf855d0b92 0x2045c2800b0636 0x1d5c1a3830b020a 0x111c0e085c303a2))) (q (q (w 0x75419c849508d2 0x13c06380ed01fa 0x2ddc3ab40178046 0x125423480170903) (w 0x3b407e81d50672 0x5e0638023009e 0x1fdc076c0eb16b1 0x200a07ec4471016)) (q (w 0x3f4310881701da 0xcc0ae8447039a 0x16e42da855d0782 0x13c24a849b12e6) (w 0x3b619c8017018e 0x3f601981cd05b9 0x205c09282771c79 0x5ec16d87a303ab)))))) (q (q (q (q (q (w 0x57431080fd1006 0x16d42ae85b90eda 0x5c2328605144e 0xe6418480230b5a) (w 0x31c0768339073e 0x1d8c499829a81fb 0x179c48b821d024a 0x172615b815d0046)) (q (w 0x154416e81cd10ed 0x179432f84dd0c72 0x5740c0828f0ea6 0x1fdc2e487b31052) (w 0x289c2da855d0b72 0x180428e80fd0382 0x16b4232876d0c0a 0xe1c1cf83990612))) (q (q (w 0x5c063833901da 0x1d343a840ed8046 0x3f662089d90612 0x31c50b82eb0421) (w 0x5c01180ed0a66 0x3b62ad8710802f 0x3b400b86a30abd 0x8c1cd83090b5a)) (q (w 0xca076c0c70742 0x155c2f2821197a2 0xc242d6801701da 0x8c06383a10736) (w 0x14e427a8b1e81db 0x34742b08a5f0ac6 0x3b42a8ce3105d7 0x3b60638023009e)))) (q (q (q (w 0x205c08d82bd0d31 0x12442c98b9d1006 0x1efc27d85e50f5a 0x1e422abc6210612) (w 0x1fdc4058b05168e 0x1eb42488593173a 0x1ecc4a084fb0bca 0x111c24d80170aae)) (q (w 0xf04236846908ca 0x8c06389670aba 0x3b40278339092a 0x126c2c780c68923) (w 0x1254011849108da 0x124602780ed0672 0x16b42dc81ab0bbd 0xc24011876d018e))) (q (q (w 0xce4248839f0732 0x87440b41ab81da 0x146c17f855c89f7 0x2644f785b51682) (w 0x35cc3a9865b12ea 0x5c3df81ab1006 0x57423280c70b5a 0xe6418480230eda)) (q (w 0x188419c8491073e 0xb6c0ea41ab81da 0x16d430288030aba 0x75631080230b72) (w 0x118a17fcb3b0045 0xbfa209c413121e 0x6ac0bd87a303aa 0x119406385ad0c42))))) (q (q (q (q (w 0xc24011876d02ba 0xce4248839f0732 0xbfc06341ab81da 0x12441cf83990612) (w 0x27da0eac0ed0672 0xadc094891700d2 0x16d430287f70aba 0x16b42f381d50b72)) (q (w 0x1db40ae8465018e 0xe7c1cc83090046 0x6ac07683390922 0x464523875280d3) (w 0x146c2ae833b0782 0x27bc2da8b410fee 0x31c2d680170b72 0x8c3b6815d08ca))) (q (q (w 0x12441cf83990612 0x1a43d980ed0672 0x31c0118b3b0356 0x12441cc839f0612) (w 0xca00bc0ed0672 0x32740ac40699826 0x188c41540c791f2 0x10a419c40ed908a)) (q (w 0x2eb44c241ab9302 0x13c32481aa83ab 0xca17fc0170046 0x18743cb439983fa) (w 0x2c24532898b0f4e 0x57403580170806 0xbfc01189410932 0x2044c283a5009e)))) (q (q (q (w 0xbfc1c08a2b0616 0x12464c283a5009e 0x108c0408da50611 0x6d466a4557874a) (w 0x1d3429c830907d2 0xbfc248808105d6 0x156e0278023002e 0x14ba2c7c04f0739)) (q (w 0xe6c5f6858f095e 0x1bf2297c0170046 0x25341fe458f8032 0x189c0358c9d018e) (w 0x28dc2ac803313ca 0xe6c5c384030b72 0xf042ad852f13b2 0xbfc248855701da))) (q (q (w 0x2640278023002e 0x31e2da85888133 0xf7c29784ab0132 0xe6c4ec8bed07d2) (w 0x5c01184910ab6 0x12464a183388133 0x100c3108df90f2d 0x124437a815d085a)) (q (w 0x5c211804f0046 0x26419c82ff1302 0x1e8c0ae8df88aaf 0x10b424886f50aae) (w 0x2644c083390846 0x5c2018023009e 0xe9458e409985fe 0x12464c28981010e))))))) (q (q (q (q (q (q (w 0xc244c084230671 0x5c011834317da 0x14122abc09905fe 0x27cc18584bf0a86) (w 0x1ac36a89bb1186 0x128406e864107fa 0x5740a6855d0782 0x12643cb8b1b06be)) (q (w 0x20a421686c31436 0x100c011804f0672 0x26450a88250676 0x155c41382ff002e) (w 0x13c1058dd88a87 0x15662ab803305fe 0x1dc41a3455b8a86 0x8c02785c99636))) (q (q (w 0xbfc00b8099142a 0x1eca2eac5430aae 0x20840c28a3b028e 0x1402880710f2e) (w 0xe6c1f58427068e 0x156c2ea8387119e 0x26450a804f0a86 0x12442ab82ff002e)) (q (w 0xbfc011804f0aae 0x155c05340518132 0x13c4c28981074a 0x29e04c82ff0046) (w 0x205c2c982db0c05 0x235c4e588910ae2 0x37404786d90da2 0x15741e084a10302)))) (q (q (q (w 0x156442c87a310c2 0x1bd41af815d029a 0x13c50a85571436 0x26417f84030046) (w 0x5c21680510c42 0x5c2118943014e 0x163a1f5c0a705fe 0x23c1d78bcb01ae)) (q (w 0x35e1e0894b0e6e 0x1c6c282851d146d 0x31c07684a101ae 0x109c1a3879b007a) (w 0xe6c1e683e907be 0x100c01185e7119e 0xce4053861d0676 0x2643e78831065e))) (q (q (w 0x155c42084ab002e 0x17241f580510c46 0xfac19c8a150aae 0x5c011804f014e) (w 0x3352028c09905fe 0x14e418483e903aa 0x261419c852f0e9a 0x14417f80170046)) (q (w 0x260454d8b6a814f 0xf04092897681af 0x159c25780d70e3e 0x35c1ce893481af) (w 0x16c1d283830616 0x2604004805d00ae 0xc1c2118557068e 0xcec00b8403009e))))) (q (q (q (q (w 0x16e05380510132 0xe94532835f160d 0xbfc00b8981086a 0x16c05380510132) (w 0x1efc31087b2802f 0x29c647801680b7 0x18843cb401780a2 0x19042ae40518f46)) (q (w 0x23441af806b029a 0x4642ed830b06fa 0x286c6d2805b00a2 0x125420180230846) (w 0x12640bf817d02ba 0x234204cc04f002e 0x34f44c040a78126 0xd1a04cc0170132))) (q (q (w 0xc141838b1b17da 0x12544c0802318ea 0x35e04c804f0932 0x10d419580a71361) (w 0x5fc24a898101ae 0x29e00b804f0932 0xd7c0a683c10ab9 0x252c1fe802318ea)) (q (w 0x4640ae83dd0cba 0x108c184817d00b6 0x5fc02880dd0852 0x29c6f78403002e) (w 0x13c24a84990132 0x357419c40998046 0x26600b8099130a 0x5c1d483a70671)))) (q (q (q (w 0xbac1068032814f 0x5c0278023014e 0xe0a06bc9850672 0x24e2b083290126) (w 0xcb42328c450065 0x24c23485330eae 0x35c4a08649124a 0x13c00b80a70132)) (q (w 0x169c4f640938046 0x25d422083c10aba 0x111c01183dd0cb6 0x57408c80511302) (w 0x16c0d586f50766 0x11b404989810612 0x26406b846508d2 0x29c00b8023009e))) (q (q (w 0x7140e18530802f 0x7a40f0829e8047 0x1461aa89d4809f 0x306202dc46913c5) (w 0x16d45cb40938b6e 0x11b40be84968133 0x35e46c8032814f 0x3b66d881691041)) (q (w 0x16dc45a8b93095d 0x23d20d5c4f712fe 0x17920eac125148e 0x13dc5d941e18e66) (w 0xbfe00b89ac85d7 0x1002197c9f50065 0x18342a843398782 0x45454243eb85d6)))))) (q (q (q (q (q (w 0x14be1388af68923 0x14c63068b3b13b1 0x75c2a1ca9f03f5 0x23e400b8069173a) (w 0x25fc29883a9074a 0x32740da8bf9035e 0x16b427b85e5051e 0x2082034ccd113b2)) (q (w 0x1b6c0ebc8af1382 0x9c403482b7002e 0x13dc4ec85ad0bca 0xea41d288f9070e) (w 0x1e5a034c1ab07d6 0x1d9445c840f051e 0x5c0eb8271002e 0xea41d288f9070e))) (q (q (w 0x18140f08271056e 0xfac03484471a2e 0x75e299836280d3 0x15cc0f0c7371279) (w 0x14c60b4888687d7 0xca2a8c28b1821 0x67401945578412 0x156e0cc80328ab3)) (q (w 0x56a2aec1cd1545 0x228c24e458f80d6 0x172620a8b2c8b5b 0x32ca2eac2b71119) (w 0x5c4ad45d9840a 0x239a2efc9cb0bb7 0x190610e85f9802e 0x5a41ee465f81d6)))) (q (q (q (w 0x235c17788990da3 0x100236ac1690d5e 0x2e8c29f46e1958a 0x1bf600b86788deb) (w 0x256a383c01711c9 0x1c461e0870d961e 0xca38dc3a90ac1 0x27238ec0170aba)) (q (w 0x2db238fc077006a 0x247a399cc311146 0x121a39cc03701e2 0x184c543474d889a) (w 0x37ac28347918a3e 0x351412b487794ba 0x6746e28aa0910f 0x1c2e38584c0916b))) (q (q (w 0xeca467c3930911 0x23464a083b38856 0x2a4317490f9a12 0xbbc12982570472) (w 0x182c10186af0d22 0x8e4317491795ee 0x24d600b88ae923f 0x354a2b7c56f0889)) (q (w 0x164c5ff4939834e 0x14743ac49438ae6 0xdcc26b49498b26 0x158a1b9c1fb0ac6) (w 0x1cca4b3c1b306e2 0x92c274473382f6 0x17f42e38b0492ef 0x1b9434880eb0dae))))) (q (q (q (q (w 0xf0436f87371296 0x25ee56a88248dbf 0x11400881c3138d 0x18ec5428157053e) (w 0x25f64ad869711ca 0x25fe202840b0d79 0x2606352874914cd 0x22324c2ca5502ad)) (q (w 0x9144e3498b840a 0x28c080800f03c6 0x28e0ac810305e6 0x2ad24e0c2bf154d) (w 0x14cc4b649c78b2a 0xbbc1008cac93ab 0x192c1fd49e385e2 0xe0c1958a1493cb))) (q (q (w 0x367c2f149ed8702 0x16dc21484f10626 0x255e2df895689e3 0x19e250fc1631101) (w 0x28ee1e08a2b8942 0xad252ac1630f7d 0x5b42ea426184c2 0x1f9c00b882914b3)) (q (w 0x1cc02981ff0f0a 0x140cc81fd03ea 0x1cdc6e84a5f8396 0xa8c533c93d0082) (w 0x29d6109896b03ea 0x2964533807f11b1 0x29d40ff82090f0a 0x2bd471385b90426)))) (q (q (q (w 0x8a40058199147e 0x2966414801714be 0xd3c5a54a6797a2 0x142c2f38573048e) (w 0x2e3c25082ef0a0e 0x1cdc35789f30402 0x182c3658af710b2 0x21842578029127a)) (q (w 0x5b453381c1039a 0x1f5444580770f0a 0x8a4005821310d2 0x9c4414801714be) (w 0x28fc4358a5904ba 0xa652c828b0332 0x6640148bd104cd 0x375416d8a5484bb))) (q (q (w 0x1a943a4828905de 0xadc00b88af1052 0x16e41338271147e 0x142e014819904de) (w 0x1e8c20a80411b79 0x9740e6850b0512 0x9bc13885b910d6 0x66451f802904ce)) (q (w 0x28e05182ee8053 0x10c327863b0d4a 0x26b447288af150a 0x213c3ea883502d2) (w 0x105412ec829002e 0x1e8c014827101a6 0x26b2285c28910d6 0xa2c285464f82d2)))))))) (q (q (q (q (q (q (q (w 0x2f94029800a8a17 0xad40cc802903fa 0x245241ac0291c3e 0x1e1400b882902da) (w 0x3734035807303fe 0x20d412f81fd03ea 0x20d601480d3056e 0x97c0fe80531b99)) (q (w 0xa441a82ad0562 0x1e1467087be906b 0x5b40b187a31086 0x223448ac16902e2) (w 0x183c13281fb03fe 0x18340cc826884cb 0x99441a82a30a16 0xa44148017056e))) (q (q (w 0x1f1c255875e84cb 0x72c0e68b7d034a 0x5c32788288f8f 0x9400580ef0f46) (w 0x72c069826500d6 0x972132c8350052 0x1e8c20a88290502 0x2c327c0f104bb)) (q (w 0x34c13182af0172 0x99401481cb10d6 0x193c5764265906a 0x21ac069826504d2) (w 0x20d4014850b0396 0x2c077825c84cb 0x21ac06982650346 0x97641a80290396)))) (q (q (q (w 0x31ec3e38e1f0015 0x1eb2132c50b0052 0x12844a185838b06 0x84c15188591866) (w 0x9401682691792 0x142c0148be50056 0x1cdc257825d0b72 0x193e4308869127a)) (q (w 0x313442c85931475 0x193c5768269034a 0x9742dc850b0052 0x976430826510d2) (w 0x73470f8be50015 0x5c12e40298052 0x25c2014cb290052 0xf0456e425d82c6))) (q (q (w 0x1ec4f68cdc84cb 0xe9c24c8477074e 0x9e4405450b88ee 0x198c3d8464f9036) (w 0x1f1e4ad897514d2 0x20d641681630f85 0x2f6a285c50b0065 0x205a4a1c8051c1e)) (q (w 0x36c44104971824a 0x28ee1ec803293db 0x1f9222cc5b708b1 0x15e02e805713ea) (w 0x101c20882050729 0x22246e08c150a9a 0xd6c5f888431a3e 0x20c402b83470692))))) (q (q (q (q (w 0x208442385e7107a 0x16f4457872912be 0x16ec41f85b51306 0x210c2c98afa86b7) (w 0xd741af80870c02 0x212402b83470606 0x16d44af884706b6 0x5c2de88af0e92)) (q (w 0x3ac2fe40578b76 0xd6e0238624810f 0x23924c1c21d159d 0x82c5504a598c26) (w 0x299e2dd8bce94bf 0x9dc3c485b90ef5 0x2fb40344a698502 0x2a1e19883b694eb))) (q (q (w 0x168207ec53501f9 0x27042f98a9b87b6 0x2a9e457875b057e 0x55a56ec2b9031d) (w 0x39c13982bb1a22 0x26b457b888d11ae 0x1162578c0170c16 0x9e43d2886f170e)) (q (w 0x18b257dc27104ee 0x54c675829d0572 0x239c6698d4e960f 0x18f410d8b07150a) (w 0x339210dc0170c16 0x19f40e44b07868a 0x19f606d8aa48393 0x1262584c17b1469)))) (q (q (q (w 0x21a2587c46d02f6 0x1ec7084b1d8416 0x2cbe05f8d70965b 0x24608780910219) (w 0x1406212842b0a01 0x343a5a0c51106fd 0x16e42c1487d90fa 0xfae25083ea8b07)) (q (w 0x181a5a3c4770865 0x14ec0c280cf177e 0x2d1c181842900ce 0x1eb42ee858307d2) (w 0xaa46af81b90416 0x23646078be50546 0x9c12f82290456 0x96c2dc8de101e2))) (q (q (w 0x36c463e40278066 0xfa64d1883e84b7 0x1bfa4d1c7271089 0xa43f64027804e) (w 0x2d1e5b4876c8fdb 0x1b0e51486c31675 0x268a59dc08f1055 0x210a4d1c84507d2)) (q (w 0x97c45e4b639b8e 0x208245ec033004e 0x11dc5a34b69974a 0x2db62dc8972968f) (w 0xca1b3c36706fd 0x22f41518b778d3e 0x2ca40194027804e 0x1fc63f88032917b)))))) (q (q (q (q (q (w 0x29225c0c55b04d1 0x16542ba4b8b8b26 0x1ac4748da88aeb 0xf042268b5891d3) (w 0x376c4998d6a971b 0x24ce407879b0f6e 0x11dc5c7c3a71a29 0x15325c9c17d1723)) (q (w 0xffa5cac31d0642 0x26340384b9781c2 0x4540a3405980b2 0x2e761e08b5880e3) (w 0x1db424c86491281 0x23c43b04649874a 0x1ec1c148f1950a 0x9e013826c974b))) (q (q (w 0x231a5d3cc650015 0x902463c22b0b7a 0x1dd43c58777081e 0x20aa120c7810efe) (w 0x2eb641388250afe 0x209c41283eb1055 0x10343b443eb802e 0x2ece20684869763)) (q (w 0x9e2dc802704d1 0x99a0b9c22902e5 0x3c40cf8bbf8512 0x2f3614580269787) (w 0x1fc0194bcf833e 0x1b6446b815a97af 0x1ecc0b0877e97cb 0x16dc6ad4bf19532)))) (q (q (q (w 0x31e2d380c69833 0x2a42076c0fb01d9 0x185c5cc4a91860e 0x233e30f88ce9733) (w 0x2e9a3a6c6150e99 0x186c00048e191c2 0x187e30f8dfc8003 0x24da285c17f0a15)) (q (w 0x16e452d49378c22 0x192623b864894b7 0x389258dcb1b0101 0x62433d4ba7802e) (w 0x12ce2598b348cf7 0x162280c42d0a01 0x5ac6b4405980a6 0x2cd63098dc282d7))) (q (q (w 0x3772555c6151555 0x184469b4c218c42 0x5162da81449853 0x8a045c6230115) (w 0x186466240238312 0x188e3118b709863 0x28b2546ca8d1595 0x5c3e34a2d8c3a)) (q (w 0x187630e892c8f8f 0x1a94496c01705e1 0x2565c1590cb2 0x18646e040018b86) (w 0x184630889c696e3 0x16230bc6171381 0x18346784059800a 0x271e2e18a8c9383))))) (q (q (q (q (w 0x37624e1c5bf1385 0xc2c2004a8d88ee 0x311603f8cb69883 0xff2279c4f30955) (w 0x258424a4b2b9656 0x4c11349618af2 0x35146524c4d8086 0x31960ff8ce6989f)) (q (w 0x2dc2579c2c515e5 0xfa43854c75882a 0x36d2385c83f108a 0x12262458489089a) (w 0x23da63ec2771489 0x52247bc2bf1a1a 0xa0440d414985be 0xb6c2bd4c8f8f2a))) (q (q (w 0x26160928984995b 0x1fec3cd867d101d 0x23d464d8156996f 0x2b5e0d68ad69937) (w 0x96412b8237044d 0x33460e08be8998b 0x1fd266acdaf1059 0x9e4435464f8c9e)) (q (w 0x199a672c8031052 0x9e45cc4ce7824a 0x34361388a4499e3 0x2df2687c6a51951) (w 0x345e0cc8a31036a 0x26ca39ac1830e69 0x20724d9c4ab1872 0x26464c887b105a2)))) (q (q (q (w 0x2f1a61cce1d03f9 0xe940e84d1f8696 0x111449882a083a3 0x255a498c3c1043a) (w 0x127c25685770426 0x31b44384d318ace 0x34de07587fe98db 0x351a051c0430145)) (q (w 0x3ac5374d3d8416 0xff44a68dfa9a8f 0x1fcc0f3862c929b 0x19ea6a7c2f10bee) (w 0xa6c0248d5b83b6 0xc8c0f24d5d853a 0xc2429c860683cb 0x31ec6cb4d63955e))) (q (q (w 0x82c6084d6585b6 0x34241d98a149823 0x285623b8c1f19ba 0x11b40538a351431) (w 0x1d6c4ba85029433 0x494457895b19ce 0x26d64da80328a07 0xf041d780ff0801)) (q (w 0x20044ef886499cf 0x31dc41649df904e 0x1d2457b8829104a 0x2eda6b4c017115e) (w 0x2cbc1564bb78a3e 0x4943d84b2f8562 0x2c5c0aa4d6b8232 0x35c600b8a84962f))))))) (q (q (q (q (q (q (w 0x1c1a6cfc42d08b1 0x10544c04daf8c76 0x36f62c988ca9b63 0xca6e0caa10065) (w 0x2bbc2424dc39abe 0x5b43bd44858a66 0x30cc0194aef8fee 0x371e4d6806b1b8b)) (q (w 0x2a6e6c0eb100d 0x15fc42c4dd19812 0x29a43ba4dd390c2 0x2c8c5a2870c94d3) (w 0xa043d94dd58782 0x2b6e2df8ada9bb3 0x77c052823b11bd 0x29632b8139026e))) (q (q (w 0x77e08d82bd0ccd 0x141211dcdd90f19 0x3f232bc34b06a6 0x11bc68d40fd860e) (w 0x185630a8ab49a37 0x376640a84a11025 0x1fea5fecbfd1001 0x11dc4b04ddb9a96)) (q (w 0x1ac6a8880a92c3 0x1a44483889104ae 0x14400b860b11ae 0x1fdc06d847901da) (w 0xf626a8c0330f2e 0x5b43c24ddd91fe 0xa346604deb9052 0x1dfc3998e209983)))) (q (q (q (w 0x5b439987749bdf 0x2d526f7cdef02d2 0x202a6f8c3c10dbe 0x1e46e14df591d6) (w 0x2f7a6fcc00b1bef 0xf045a94bdf89ba 0x1e5c1098bc29bfb 0x235c31e8b370542)) (q (w 0x1dfc00b860b0382 0x2c0d18d531016 0x2cde019880b024a 0xcc5e1c07f1c31) (w 0x37e459b800b1c0b 0x6a62df81a89c33 0x111c2f48601105d 0x141c056851d1646))) (q (q (w 0x1b2c19f89f30006 0x15ac0d488251a5e 0x5c124882b095e 0xa4400687cd103e) (w 0x3611e8593104e 0x3470ec88b18f5 0x68c6a981c100fe 0x68c03f8e1c801b)) (q (w 0x6a40f08bac9c3b 0x5c0068e1d095e 0x6a45158824801b 0x209c00b882b095e) (w 0x387441583c1001a 0x37e459b8e190066 0xa045b8400d8016 0x21041f48ade83c3))))) (q (q (q (q (w 0x38142574a2b9086 0x214256fc66f0352 0x2cde25b84b116ae 0x1e2a6fcc40d07f5) (w 0x1e1c2bac7890aea 0x1e2c26f8c309c33 0x30c60b687890f06 0xcc03f81a31115)) (q (w 0x2bdc61882ec9c3f 0x1d24394860b0d5e 0x1c244314c31915e 0x1c2642d886f10e2) (w 0x16541678ce71205 0x171c1d74ce7847e 0x22343888ce710e6 0x2b141248e1902da))) (q (q (w 0x5c4ad89cb11ca 0xa8c0208c310e12 0xb439482670426 0x26ec0ff88af0616) (w 0x2f0c01481fb004e 0x5c03f81a31aa6 0x19bc0028007001a 0x2b7e0198e1f15be)) (q (w 0x2f0e47288b918b5 0x68c618c20b03f5 0x2b7e56f803300fe 0x1e0262dcd3f0065) (w 0xa2673c77502d6 0x339c49088ab0416 0x84c4d1801711ca 0x34c6138c7b0e9e)))) (q (q (q (w 0x35840ff80170a5e 0x3242297c1a303f6 0x12ba297c52f01e2 0x1fc29781a91c3a) (w 0x1c0068bcf0066 0x2b7c23b88f9000a 0x14be0dd826c8353 0x22a0d4ce050351)) (q (w 0x5a43d3474f8502 0x6a66fb81a89347 0x26dc4c889231265 0x24cc4c58b629267) (w 0x90600b82411322 0x33c3bc836700cd 0x84c16f8d810482 0x9a43a58c95030a))) (q (q (w 0x6d41058e031abe 0x16e4003800d0372 0x7ec0ff80050352 0x330412d807f0346) (w 0x1e8a067c5b90346 0xca120c9710da2 0x944e740cf819e 0x33e5b680ce85bf)) (q (w 0xc406683150861 0x15a40cf8739173e 0x57447c8079006a 0x20a20cfc0f1019e) (w 0xd9e410877f1156 0xcc356c0050d59 0x67e0cf825a8da3 0x1d7c67180bd118d)))))) (q (q (q (q (w 0xca39cc22b0b7a 0x1ec019475f960e 0x15a42858bf08ef3 0x11dc48749339916) (w 0x57450a8032921f 0x26de2b48cbb1532 0x280436d85490c2d 0x29241ea85f0939f)) (q (w 0xbb456686bd0b3a 0x1394457875b0d4a 0x2a6645787290a9e 0x2b7e17685470be5) (w 0x172e13f85cb12d1 0x1bbc24185450c21 0x2b343d94483915e 0x1eac3dc85450be6))) (q (q (w 0x154c11f8e168a8b 0x8dc68c49698be6 0x25a428f852b0fd2 0x139465e8cb90a8a) (w 0x1eac3dc88cb0b9a 0x1ca422b85950f6a 0x1cdc457875b0e92 0x1eca2a2c619127a)) (q (w 0x1d6c2a2841b0b96 0x1eac3dc88af0e52 0x115c2ca86190f6a 0x179c4c887b28a8b) (w 0x103452587c292d3 0x15163db87c30a8a 0x31dc3f482391a31 0x14ac2ca86190b9e)))) (q (q (w 0x25a414882d6960f 0x1a8458385cb047e 0x14ac29486bd0d76 0x1844394875b0e6e) (w 0x1ee4457893d14fe 0x2cd430c87b50f56 0x22bc3a482d78b2a 0x1f0c30c84170836)) (w 0x350c5450f6e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(1,1338782651207984607975840436797446),(6,100615112966208),(11,129),(17,20605305834445075151186452002658992134),(19,1121499123901980838),(20,1080966727188471920),(25,174),(32,9335169527061636006076),(39,1414190210337841178),(40,136351656902713),(42,96768768655499),(43,9113786075779864027232),(44,999899734335512715),(45,9335169527061703041229),(47,614090803521227667738425557089),(52,139104932995288),(56,8117288054694178029595),(58,1058472371168616587),(64,1035949974046195912),(67,1396179110363332663),(69,36574175444400737622622240),(71,188024206589974),(72,65288783350142316842197135),(73,136904701657263),(74,139104395993293),(76,1139547611231699156),(81,1961808328493801414585879240304365356576652271504041623567),(82,589388003034474113238029023974359000391706),(83,9335065933273478963345),(97,116010960470195),(98,1108019114163789971),(99,1139547611231699154),(103,16711606407),(107,129205166981262),(118,15032655897),(122,12215058583),(123,13577312604388663763017),(126,1121528814138802381),(130,122059750981767),(131,66526963794000),(147,14942159969718018203654),(148,103912170848283),(154,1094503916161794222),(158,467996951341241270804879163528),(162,76473745663672971955732632),(164,76170444040871572367687828),(165,174245177351909006016041879820547385737248),(166,1139547611231781084),(167,544988887132012576),(168,190223229730842),(181,8590729241),(183,1585329197751664657),(185,6899911046515263742099),(186,436884901674221593),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(207,123157584338977),(208,127008761110705),(212,12550856839),(213,1139547611097522392),(223,8191291195523450208311),(227,3689610052110553276426),(228,1819512526527094794),(232,1085491220153983115),(233,8670987639222433071242),(234,369335855334293518),(235,9335137998013873062076),(239,576496490391093277),(240,4464621029226359300121),(242,25942769225122153660669548427196984680334556897306),(245,8356662278288005276187728172826653),(251,792729752825872427),(259,33853612532238480413310992),(263,16174882961),(264,1515690),(269,136123914217843328727649038129582143782918),(273,11289668611578937106450),(274,563013731605815355),(275,282270278373146871828672757766),(280,1558308694733742091),(282,130872714015405558066536474),(285,702645112874147868),(288,10552618576337215291457),(301,15033630753),(302,68723839205405),(304,9113533846159560597658),(306,157788039700505),(321,247607352773361936419642425368),(322,14462787817083278622744),(323,297135834935421606908995584024),(332,136904701575321),(345,134705007132872),(363,511810602330610071615189591296333610287132),(364,307039355139028688265558638620),(367,122059750563975),(373,1121531563320475856),(383,2147663886),(384,14794739153262386675778),(392,1468229558448218118),(404,132506990485703),(407,1392782),(409,1121531561172869304),(412,188024206442518),(416,1486246156249423882),(426,1116992773347090489),(428,576514084523188246),(429,117570803266390011985125382),(433,1139540462124204220),(435,106394327572128235233214496),(437,7674638264414590042248),(441,72846340961487379557114022),(443,1121530463808970968),(458,247617025176164643819313709072),(460,11409866894),(462,16309346526),(471,188024206590022),(473,1013431975439179921),(489,126450683093025),(492,1058448728716075162),(494,157232310468633),(496,14832787602),(500,8634112177563386011744),(501,8929278100439850025010),(505,73752592536779443454320793),(521,20605062413339159549049246343288291353),(526,123314123386405014953541657),(556,1121528813870317752),(558,576514084791869472),(559,114852675792881974466011165),(569,1121531563521540263),(570,138553297805468),(576,626468390562259068936271823052),(577,2596457950851484462777947441037400),(578,9335147008513407721676),(580,106394769969718035602866208),(584,85220741349398),(593,194620672491619),(594,194621209362531),(595,194621209395299),(601,33853797224871843798024226),(611,74962034905765480810938520),(613,1112517215025447111),(615,133056142303399),(617,235852962398278),(618,11812552870),(627,7627077366491404415415201427030088),(628,108816532174566936611143718),(630,1085497268072218825),(632,136904701649097),(633,136904903041251),(637,8855274888140710928435),(638,940939013525417482116043071517),(640,9335142501614574313625),(641,4722929491653113118779),(645,15100747921),(652,71335294326891244839903407),(662,33853944816841031007174690),(663,1108013613720060054),(664,4722659249834464329753),(671,1135039063265132714),(673,6494042135148607307798),(674,614085965087394199764053237788),(680,1121518915044114607),(683,1450129),(684,1892519),(685,1499303),(686,792352656434416219274722344992),(692,15033663521),(694,940873120095320660024565923891),(695,12765664867394949373978),(698,111834936590338228417347600),(700,132506252443864),(701,8965964399368870273158),(703,1666395091227172914),(705,9298280542513306992823),(707,130306356682952),(711,157239759552534),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(726,8302007725051442626717),(727,936859786657513607),(728,9298280544713001336999),(729,9298276041113441419442),(740,188024609194009),(741,284383374490720373382679385148133515967118628992000034),(746,851250702679670816),(747,157785422086166),(748,4464621008333423509521),(749,416),(751,371),(764,30790016974870),(766,11437499272096421175318),(773,3539072),(776,563016481593196636),(778,563013732344275036),(779,563009333223759931),(782,76472675203001665288863776),(783,15200626076826045120544),(785,37783396411922745173442592),(786,14351864145614343323654),(787,1035949973643051142),(788,14499438098204019736582),(789,203417369329699),(790,1747451634491162658),(791,282280554242613596177798807570),(792,14942159955973048975366),(793,15089733908562725388294),(794,1842027226665943074),(795,3449143),(796,3481969),(797,3514655),(798,3547451),(799,38690238400125903772926012),(800,517946396499173398),(801,2269453),(802,71031291808897980798419078),(803,2028404384168011874733154742976527),(804,139104395993248),(805,30226207992195121533763590),(807,1116994974383554617),(808,3547417),(810,3514653),(811,1630361895557537869),(812,3383583),(815,63225878478903),(816,71118687700386891330621947790678556698),(817,190221686227003),(818,1769969632628015138),(819,576493741612023834),(820,1805998429646979106),(821,14499591248083033849922),(822,3187043),(823,16309272759),(824,3186983),(827,190223229878298),(828,576524531696156754),(829,3911160132179417456650),(830,576493191587692569),(831,80274080784518),(832,3186995),(835,79169132437529),(836,3383607),(837,3039543),(838,4612122911575667638294),(840,3547447),(841,1089998118584795319),(842,2629947),(843,3416379),(844,4280162572047072288794),(846,14020088512500852293692),(847,11745443979),(848,614085965087394199764053205020),(849,15637807274),(853,1035949974046179403),(854,1053944579668435079),(855,3547457),(856,3187015),(857,132502896590993),(858,3252597),(859,14647165200672710262850),(860,3285347),(861,14942313105852063088706),(862,15052993570294320398402),(863,3285329),(865,1139547611433017553),(866,3187019),(867,32039338462675541940101126),(869,3473536),(870,3285353),(871,34156139337730741036646417),(872,128655344197767),(873,76471457997153916479946886),(874,130873119857278282312908825),(875,188022394601527),(877,576514084792041504),(878,70374918864922),(879,1562815598869045303),(880,235850747658262),(881,3514715),(886,1090000867430719627),(889,414376250661453846),(890,1135039063265132731),(891,68725986951200),(892,68725987016736),(894,63779392733266),(895,16711925943),(898,576527279736946744),(899,428),(900,7464550730885944641878586179854384),(901,599233709661082659456545456166),(902,576524531696025650),(904,70376529748018),(905,14942407690241203339330),(908,3416427),(909,132506990280849),(910,11806974655895244832800),(911,62870636662092568835793031),(912,132506990485680),(915,517967839123357718),(917,846779546028187787),(918,76473561196237182595465387),(919,9150638968851158327395),(920,1108019114164265138),(921,1085491220153868441),(922,554652753943625920310383083656),(923,3449203),(924,133605830910135),(927,122059750981703),(931,1058472371370492104),(933,1107994922089635975),(934,1585335794821431328),(935,36574175444400737622425625),(936,1058472371169132749),(937,157233854021661),(939,1053964372555694278),(940,7627097171416228316220263823319101),(942,134702188167317),(943,15772434571),(944,576493741612089370),(945,157233854021658),(946,53330676514872),(947,37783396497502685851615297),(948,13872496542763753201752),(949,1585320401054597185),(950,139103322177696),(951,563012083009585200),(952,76473745654662473696542925),(953,157234122457113),(956,1187983),(968,563013732679901244),(982,1121523865061097655),(995,102265051119690),(1007,6973711533054597242934),(1011,6936818045462168944774),(1012,2535600816102142132265419658395682),(1013,11806479223652350337056),(1014,131953946189936),(1016,16174735530),(1017,114859759342597481028821024),(1050,136349911810081),(1053,132503433502859),(1067,9150639029324163661929),(1082,1058449279075721355),(1083,60150102390274993531379445615559082028),(1084,196819561537603),(1085,196819561537571),(1086,132505983983792),(1087,1053964372085424266),(1088,96718788228419618752167965),(1089,1823994135250690054),(1090,2629919),(1091,11437233557518913028111),(1092,9150621011627119288416),(1093,101716570980494),(1094,576496490458251296),(1095,1085496167956611270),(1096,157234122457110),(1097,86447346525242053827764246),(1098,1058467971981254798),(1099,999911830775521425),(1100,102816283074587),(1101,3449209),(1102,596758433233301074223644999712),(1103,100617059180683),(1104,123157785346075),(1105,123709890822301),(1106,38689869415704834083127318),(1107,36574286156395326617550880),(1108,1121529912375050407),(1109,12987016787981636993041),(1110,2892063),(1111,3383424),(1112,3088695),(1113,511805950012342414503419243233543486767170),(1114,1108012517094187178),(1115,136904701575351),(1116,576514084523606048),(1117,190223229878346),(1118,1532043),(1119,247613398103517356856889933858),(1120,139104396075216),(1121,3481959),(1122,4722884455657577693222),(1123,133603213631638),(1124,3088512),(1125,544999334170386520),(1126,129758144512187),(1127,12987016787981905428497),(1128,9335065933273814474897),(1129,12619041175976855355464),(1130,14228791441),(1131,3547423),(1132,1058448728514674830),(1133,307042076882518952194087419938),(1134,8302034751047790559389),(1135,34458075451054643992690706),(1136,8965964399369407094918),(1137,1080949679992873053),(1138,3506304),(1139,576491542320398358),(1140,644085119417843741),(1141,157234122645536),(1142,1288082824104468535),(1143,1080949679992578107),(1144,609122116668194192911713435674),(1145,886439423818548630703670313030),(1146,157234122457102),(1147,74357903586922801184333838),(1148,15033565217),(1149,576527279267119136),(1150,1020099166546597742856454406176),(1151,1094477525801844870),(1152,1013431975237787790),(1153,74957828291419568188260376),(1154,11437526296992653131814),(1155,1288082823433101326),(1156,725165861937872960),(1157,1139543212648366288),(1158,1121528814205984944),(1159,139103321661585),(1160,1044962122311065775),(1161,1139543212648317130),(1162,1080985963876327457),(1163,174243515654620321212117155498786189230112),(1164,3121505),(1165,132506252411040),(1166,1139513522008596634),(1167,282280554353321082217820340242),(1168,3514721),(1169,29319845722916825407553568),(1170,8892344075504450085024),(1171,316950432973831394361021431840),(1172,13429788193594314203180),(1173,102814874558598),(1174,1441187618913386528),(1175,38689205310397982976507930),(1176,4243084435764906639386),(1177,1277985),(1178,413),(1179,4612231017209721741341),(1180,127005338452103),(1181,96718788228419618550841369),(1182,3440768),(1183,139103321718937),(1184,139103322218696),(1185,10552627603329692614670),(1186,8486439133692984148102),(1187,126039593587352792000331835),(1188,7627097208897392872371151748735037),(1189,3449175),(1190,6862891405345837809686),(1191,11812552846),(1192,3383639),(1193,2066283061724913549334),(1194,100065961238662),(1195,1040432131183337622),(1196,1117015865104736310),(1197,3408000),(1198,3416445),(1199,1117015865104793657),(1200,9335147004664445894872),(1201,8301854576272678551606),(1202,14315123807345938333762),(1203,1085490119098892455),(1205,1058448728581857446),(1206,1062978718233223343),(1207,1139547611231699122),(1208,131953878499355),(1209,2015457),(1210,3416411),(1211,7302553858654636807933865931235379),(1212,9076892588182670557362),(1213,108207346902780901425987648),(1214,174242352316368503129464844241518203191314),(1215,15052993577442018426946),(1216,1020135437826175646525613670425),(1217,4722884429266077171738),(1218,270248416054083598),(1219,1108018014988058799),(1220,7707932217884106356745869977944121),(1221,4722875425365692776465),(1222,1040432130981970062),(1223,282280554095039643588458012690),(1224,1135009371148263485),(1225,1288070727261700107),(1226,8486340029205837258813),(1227,8929061886975671803965),(1228,842269348726947979),(1229,1139544312092827857),(1230,4722659249284238802973),(1231,13208413754460270542886),(1232,1108019665061036244),(1233,1116976278525190177),(1234,123155772080155),(1235,842269899086766219),(1236,102816149790859),(1237,132505111232679),(1238,70370891841550),(1239,9076640358562769608851),(1240,132505715417264),(1241,1053967119858139311),(1242,1058470169864003740),(1243,10469515297),(1244,1080987070167130256),(1245,1053964371884097674),(1246,1135039612953886896),(1247,122059079401553),(1248,8523413698176957669542),(1249,38385170492571267276562905856058064922),(1250,132506252378321),(1251,76171255940843675956478008),(1252,1108019114164297941),(1253,3416435),(1254,1117021357562339383),(1255,316950433158321367939996409888),(1256,13651153631026661179442),(1257,8633913992245169733770),(1258,9335137998013403193519),(1259,1040428282691068039),(1260,16174973137),(1261,129207784136843),(1262,129207784038539),(1263,792356587177355434948380983328),(1264,1139543212648317098),(1265,64474048483590812123112580156039102481),(1266,6936831699055900621963643819474950),(1267,8855446014478036377617),(1268,1058448728581857422),(1269,114852565058373786924490781),(1270,123155503382561),(1271,16712130787),(1272,111830102944390724457275474),(1273,3481963),(1274,11745443982),(1275,11585073225236054728730),(1276,1540282204549242902),(1277,1085489569477017735),(1278,1085463728873414798),(1279,139102986403949),(1280,562985691509030944),(1281,562985691509047338),(1282,1058449279075868826),(1283,139104395854029),(1284,13356005721448724906026),(1285,14564352146),(1286,14020088508102268911676),(1287,100617126535310),(1288,3449191),(1289,702630265642000443),(1290,1013406134164463761),(1291,16175169744),(1292,626471714886888559583406825617),(1293,136904298930380),(1294,124807925784691),(1295,11806492703664504242205),(1296,13872528070710124806169),(1297,1053968764360220736),(1298,7464543302640286563861732772380720),(1299,136905708437720),(1300,15101231313),(1301,7342856270845887814182767992504394),(1302,8539503583083389777662593693311014),(1303,1013431976446238880),(1304,1058448729051627695),(1305,1094477526070542490),(1306,1013431976714641568),(1307,139104060383445),(1308,1085463728604979342),(1309,129205167079578),(1310,2454431560583041301546289728946210),(1311,1094477526070509718),(1312,9298244509318241714380),(1313,1108013067185963183),(1314,576496490458316832),(1315,157785422118938),(1316,576527280542253112),(1317,563016481593032760),(1318,576514084792107040),(1319,1108013067185733809),(1320,1013431976714305681),(1321,68725986967626),(1322,1080949679992610849),(1323,11806479192865420607517),(1324,28723617905),(1325,1121532109519282346),(1326,13356005721448725102666),(1327,132506654728362),(1328,414371851607998486),(1329,1004412130123178150),(1330,123709622419609),(1331,1094503917638443174),(1332,9113376198725078556688),(1333,38689205292379183065022486),(1334,38689205292379183065022478),(1335,1288061931168702486),(1336,995365892903338016),(1337,1558314197057093658),(1338,1139547611097555148),(1339,139103993348301),(1340,1112512817783898257),(1341,4103505916690493054526937070523963172245274690),(1342,1094478076094660755),(1343,563016481593065532),(1344,1135043453593067613),(1345,9335137998015013798062),(1346,70370891874326),(1347,8855446081008154804368),(1348,136905574047960),(1349,13208332681418425622535),(1350,8892384612299746902192),(1351,28723388481),(1352,9335147007963584798933),(1353,563012083009781840),(1354,96768768655505),(1355,396355253806825498),(1356,1427417853996285966247357308516076471347183650),(1357,13724918087124272259124),(1358,76171477328801312108347602),(1359,78623671582742),(1360,127005405601962),(1361,792338148881836467957459779616),(1362,70372703862806),(1363,7545373322991838050063339166851124),(1364,9187586568370404130969),(1365,563003285641101341),(1366,103366643761299),(1367,139103053611165),(1368,157232310493198),(1369,70372704010282),(1370,576529479565672540),(1371,70374650331191),(1372,1040454121751257238),(1373,96218677100583),(1374,123623216890462264228954122),(1375,16712098014),(1376,11806767457876792705056),(1377,1067476821644869837),(1378,3514711),(1379,76171514222288910174363864),(1380,1139543212648112304),(1381,2398346971950310670350),(1382,15089999657227778498594),(1383,576493191252230170),(1384,190223900885021),(1385,2515308503280075497729613917339700),(1386,13208413754460270772294),(1387,135252212588694),(1388,4722929492201660964893),(1389,1040432681274515591),(1390,122105197422659803399159842),(1391,63144820487807105766540395606845128760),(1392,127008761127095),(1393,170428060852274),(1394,15200693644017212915800),(1395,8892344075504718160017),(1396,1013431975707648145),(1397,16175169761),(1398,98416425255046),(1399,100065222246433),(1400,2028404388097574244853803695472654),(1401,114852675792886373519155245),(1402,1040432681274695830),(1403,576496490189815840),(1404,9076838535089524097190),(1405,599235825318070393513273925687),(1406,6368958896100940945220406138470442),(1407,157239759601690),(1408,17780452892580513814275794922415415330),(1409,19193372697),(1410,1666395641519497271),(1412,8302034753246343700633),(1413,129204025663563),(1414,68727262158908),(1415,9335065933272942092441),(1416,11437499272096421175334),(1417,103366643630131),(1418,16711999710),(1419,414376247842521110),(1420,132505111232621),(1421,1035949974046179467),(1422,1089968428347703408),(1423,8634112176470116368584),(1424,123709823844512),(1425,70376462450714),(1426,1139544860908806301),(1427,235851150409750),(1428,12550791307),(1429,5131994359914411224210022936608790),(1430,129205167054993),(1431,846779545692635279),(1432,15503966391),(1433,4237315833064222388369022851401518292576829506),(1434,563013732679901276),(1435,24832262245),(1436,86447494099214436525146126),(1437,1540364119373774870),(1438,122055320805451),(1439,252561531298705554139634548742),(1440,8744815151213257777294),(1441,76473745650166570851860680),(1442,103366642786331),(1443,139104932864160),(1444,9335169527061367455956),(1445,37480832969660159670714402),(1446,136354476007629),(1447,132506990542993),(1448,9335169527061367455961),(1449,190221015138363),(1450,190221686292539),(1451,203417436708962),(1452,414376249654509590),(1453,11585118260682304167978),(1454,797207507151323168),(1455,7627107077052457967525339046019156),(1456,8302034753797106172061),(1458,19948530483311984024567814),(1459,1630361895557636173),(1460,1008892086827352125),(1461,8929066404872709161106),(1462,16711950519),(1463,1121530463808905424),(1464,544997684231733304),(1465,309521584144435491191459954722),(1466,20771641885506027784754795814830170146),(1467,1392779),(1468,13577366650333038387277),(1469,76171514222288360418246832),(1470,1094477526137757862),(1471,297140974715023048830643175458),(1472,135252279746738),(1473,132506923581645),(1474,128108541304966),(1475,136903761952921),(1476,126458401448070),(1477,1103452285570842680),(1478,4612203985714809143318),(1479,9187491980680044454033),(1480,1121520013012082833),(1481,136904298438801),(1482,13577380161132188737607),(1483,1540279455770402841),(1484,11806479192865622130720),(1485,11806479192865622065184),(1486,517964538642169878),(1488,129207784546474),(1489,15772115115),(1490,999913479774527633),(1491,74961887318280646809100352),(1492,1288059731944095769),(1493,72846082666532452075839521),(1494,13651680614313187868722),(1495,1139547611433165016),(1496,13872496542763753201761),(1497,12987084355170791555104),(1498,1080966175620202523),(1499,13577366650333239771216),(1500,1040432681274704047),(1501,842269349062525062),(1502,1035949974650224842),(1503,824256599484997782),(1504,6936818041062713081990),(1505,73148276804539223132864534),(1506,128649974784033),(1507,32040223946946570214768650),(1508,1040455772025577638),(1509,921139219441970303187357958226),(1510,136901748514982),(1512,12416573610),(1513,1042415336883305605417190965270),(1514,138548934877277),(1515,1171591),(1516,123616834470152191827386402),(1517,157233854021646),(1518,109415977966300770653782031),(1519,1612416773058781282),(1520,297140974714950986839901093940),(1521,4237315833064303522959802078134545244209348674),(1522,188567989174286),(1523,11438305440069220491314),(1524,128104917229738),(1525,1085495068646342832),(1526,1139543212648243404),(1527,1008908581582118970),(1528,10470162465),(1529,9298244509318241714379),(1530,122059079401547),(1531,1094477525197996179),(1532,1139543212648366256),(1533,1135007168165814326),(1534,8634112154473641828406),(1535,1139544862251368636),(1536,1058470170803527855),(1537,9113745542284175786150),(1538,129205167136943),(1539,1013431976714305625),(1540,11745239175),(1541,123709286916241),(1542,96768768532615),(1543,8228076619823022727303),(1544,1085490118092316847),(1545,128655344214191),(1546,13577348635934797389872),(1547,136904768684215),(1548,136904701427887),(1549,139104060145757),(1550,999913480042963089),(1551,123708615549073),(1552,96722588789153246367678496),(1553,1116994972370542650),(1554,1116992773347287094),(1555,136354475475033),(1556,940910601112451492506231472188),(1557,1089994265327452249),(1558,9076888057641853968550),(1559,76473561182725834091962556),(1560,132502896558222),(1561,15637799054),(1562,1135044011470176432),(1563,9076843042536300937305),(1564,96218677297298),(1565,6936818041062713122950),(1566,1020139063865796266407922106416),(1567,123159866613912),(1568,188029843685398),(1569,128657693171867),(1570,11812593799),(1571,13208386729564038815782),(1572,1053944579198673062),(1573,6863017558367844614290),(1574,282270278373146871829478203407),(1575,1396146674501820431),(1576,67103057730440979448217626),(1577,9298276032309361516649),(1578,215507903242246),(1579,9150675058121249792105),(1580,6936818045460759527558),(1581,11812520071),(1582,1058449279075877039),(1583,85772310077578),(1584,34346715893769085416363877286143451656974466687010),(1585,128657893703713),(1586,96218407903247),(1587,9298276039463032807607),(1588,1062978719843836079),(1589,55616380669045303061651592),(1590,1135040157474242653),(1591,3689623566208507142154),(1592,9150404784419448447030),(1593,914334090999971996),(1594,544997684231471129),(1596,1099011913835569335),(1597,1094477526137757831),(1598,4722659249834464378905),(1599,1540297600731914262),(1600,842270998262898835),(1601,13577871088677286715496),(1602,30225137972937062495830022),(1603,1040432681274720431),(1604,132506722246832),(1605,10470228001),(1606,62476251402708055010567875212901515298),(1607,9150422813657874776121),(1608,1004403333962866838),(1609,70372703862798),(1610,1139547611231748280),(1611,544988887400448032),(1612,73148276912643758413807648),(1613,1288131758478589966),(1614,12215058455),(1615,132506721845393),(1616,1112522711106011159),(1617,28455182449),(1618,170428060852262),(1619,1288061932712206361),(1620,11806492703664571342873),(1621,1819518574713471015),(1622,9335146978822566682758),(1623,1013431426757140633),(1624,1035911484024561697),(1625,544971292731113504),(1626,1117027412326547608),(1627,67706708906953357392609312),(1628,122408351372412926619615298),(1629,85772108046369),(1630,123315045737123898500644930),(1631,19940793260981850140194676532354359330),(1633,9076635854963142344819),(1634,51509897194785923004818461721001803782),(1635,1058442681200550027),(1636,1914089222441812010),(1637,12987070839973862440977),(1638,96768768688267),(1639,2535600816102142096239371418501154),(1640,128104917229611),(1641,14351864159359312551942),(1642,136354475212833),(1643,9187586568371209437337),(1644,1121529913650503855),(1645,139103993176234),(1646,123709554950289),(1647,8302034751044568981649),(1648,1013431972486389905),(1649,1108019114163978386),(1650,1117024661197946937),(1652,8782716688778993169534749866459158),(1653,14351864157160289263626),(1654,123709622460569),(1655,11806713414681264357408),(1656,96718677800160054364004384),(1657,139100838273117),(1658,153824247165813226898073070772647151149090),(1659,11585037196439035527179),(1660,1013431976714764500),(1661,8670879544034477555811),(1662,921139219441970303187357696050),(1663,1328616869145706530),(1664,1414163272303001629),(1665,1121528813467541680),(1666,8302025743848803926161),(1667,9187564039927511089312),(1668,1013431976714248337),(1669,13872496542763753201720),(1670,833236304170287136),(1671,15200693613227128840217),(1672,247607957310049708431095586822),(1673,9187491980683266064544),(1674,9187491980683265704093),(1675,1094503914618151087),(1677,1139544310683238557),(1678,1139543212648169648),(1679,32040223946949318993838090),(1680,1053944579668443311),(1681,1139544861982818365),(1682,139104933011633),(1683,12282355857),(1684,13429788193594314154028),(1685,114362498007115),(1686,576519582752784426),(1687,4722884455657577725994),(1688,111834013960417611940257874),(1689,9076888057641853968559),(1690,1121520016837714065),(1691,126456051843095),(1692,1134960438317416480),(1693,9150404801458388541468),(1694,136905372598447),(1695,96768768655495),(1696,22951780374),(1697,11812520078),(1698,3288653839),(1699,1288061932712230941),(1700,114362766442567),(1701,252231819058216986),(1702,1711436585662947388),(1703,528181378281784302400333540721769660563488),(1704,9150643506538129137728),(1705,96218677297287),(1706,157239759790112),(1707,190223901155357),(1708,871584749912737490003191660561),(1709,3911160132179753000970),(1710,777458384895057663468415369265),(1711,100617059180686),(1713,9335137985368885264541),(1714,9335146978823170875549),(1715,188029843955800),(1716,74962256289154079144673312),(1717,12483526683),(1718,9150404794861318774800),(1719,9297807593624872656977),(1720,2147696662),(1721,131951865233435),(1722,1693423836756484184),(1723,792356585258758943291015036960),(1724,70370891898894),(1725,576514083785015322),(1726,10470252679),(1727,2535548817784198423396315115790370),(1728,12483518599),(1729,9297978721614015414304),(1730,102266795638811),(1731,1121528813333446809),(1732,9335174020214291906743),(1733,2434178864865653283477311055216692),(1734,9298240005718076661856),(1735,4722884429816101527578),(1736,13872496536165609381943),(1737,68727195050058),(1738,138548935098401),(1739,8965964399369407144070),(1740,1666395090622832695),(1741,72539681625894416395173932),(1742,132502896361607),(1743,9187564043226247004313),(1744,9003105606939492958390),(1745,85768417288256),(1746,9335174030110903509197),(1747,190222692925451),(1748,1288061931168702478),(1749,7626800101776549144912080545464376),(1750,10552672619530864033806),(1751,287),(1752,124528251687765580307496985),(1753,1008906376451637281),(1754,1134990677303369817),(1755,517962339618914326),(1756,1139543212648104124),(1757,138550948364315),(1758,1103448436743397464),(1759,1139547611231355047),(1760,15503589546),(1761,12282110094),(1762,1908878),(1763,128101694832662),(1764,837753100084912186),(1765,702645111263797276),(1766,136351656640535),(1767,1099011915513651410),(1768,96217066512522),(1769,111834493805477343605424178),(1770,6936818015221639438428),(1771,702640713217318928),(1772,8634112156672665083962),(1773,67706560945638417969184794),(1774,73450914353572713774268550),(1775,1080949682677350433),(1776,842273747645841542),(1777,1117015865373171770),(1778,544999334170386529),(1779,1135030259722166361),(1780,1053970418393022639),(1781,131951059927073),(1782,13355929156955584938011),(1783,8892344075500490194977),(1784,544998783004926007),(1785,9335137998014946705584),(1786,1288131752304762912),(1788,1540297599524421702),(1789,1288131758478589974),(1790,190223229730875),(1791,9298248970028995584061),(1792,8928872712701510950961),(1793,9076888057641786810543),(1795,8929287102146378956914),(1796,133048558166049),(1797,157240564826126),(1798,70370489188366),(1799,133055806062625),(1800,129205167054990),(1801,15772115086),(1802,8302025739450220544153),(1805,96217066496134),(1811,74355837817346210112127114),(1812,1134973634403524672),(1813,1040455772025577647),(1814,369333654096363534),(1815,129205234262170),(1816,1974449),(1817,16712081644),(1819,11812519951),(1820,1121528813333348505),(1821,16712081616),(1822,4243016880121228558362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a84457848315c9 0x165430c87b70a8a 0xef433c44838f86 0x1fa431a87030946) (w 0x29fc308823f0a56 0x18643da87ab0f72 0x17442e68595166a 0x23242ca88cb0c32)) (q (w 0x1eca2a2c7c30c32 0xc8c2e7855505c6 0xb5a350c61909ca 0x1ca43a486a1080e) (w 0x18642a288af14fe 0x2cc216bc7c30b2a 0x1ebc3ac87bb08ee 0x8144468cb30bde))) (q (q (w 0x5740bf87770f66 0x186445787490e52 0x114422986bc8a8b 0x17bc3b384e5159a) (w 0x13963da87ab0f72 0x173413f84510fd1 0x11dc24b84031496 0x1ed43d584e50be6)) (q (w 0x22bc3ad8749088e 0x120c16b85450c32 0xb5e3d987c30b2a 0x8ec3c684151495) (w 0x2b8a16bc7c305ae 0x100c36b448384f2 0x14fe0e6853e89cb 0x151624c8ced092d)))) (q (q (q (w 0x2a9a2f7c0db1121 0x2f642b586a18e8a 0x147c5ad85071406 0x182c31e8ca313e6) (w 0x1a823dac2bf0f22 0x362c2a746a197b2 0x141c50187b50ad6 0x328c4f9863916b6)) (q (w 0x1e441ed860b0c7a 0x147c30b8351057e 0x15ac1928b008ad7 0x18e43b7854f06a2) (w 0xafc3c883db1946 0x334a2b5c51f0c2e 0x185e0ac815500de 0x6360c4818d0a0d))) (q (q (w 0x151c2a48ccf114d 0x302c50c8c2e8f6b 0x11b423b849915d2 0xe1c102876e914f) (w 0x23265c78d150f0e 0x25a60be8e011055 0x24e2501c93b1a21 0x58c4934a19839a)) (q (w 0x31b437682d10a3a 0x2864495800b0f82 0x2ab425688710c26 0x216a309c1cd0562) (w 0x27cc5ee46ed962a 0x21ba493c6cb135a 0xb8c57e4a19881a 0x2a140558444954f))))) (q (q (q (q (w 0x2b9647286e3023e 0x30f257ecd911009 0xe4c00b86db115e 0xa541134b01840a) (w 0x1d3c415400f801e 0x224440c474f883e 0x3ac3b18115140a 0x3a5adc7ef160f)) (q (w 0x40c12a8043048a 0x1a444a187630202 0x383c41b88d70ca2 0x20aa007c80501d6) (w 0x40648787870bb2 0x6fa081ce0f1785 0xe1c1c9878700f6 0x404422840d0206))) (q (q (w 0x2c5443786191c1e 0x2012080c0eb0fde 0x21a408081039662 0x29c201861c8203) (w 0x1e1c3a7884508da 0xbcc2ae8205132e 0x1a9470787ef0502 0x3a122c619115e)) (q (w 0x91441545d9882a 0x2c5443781010f4a 0xb8c630410190d2 0x236a122c8510fae) (w 0x153c2aa865186a6 0x1f5c15d82b9048a 0x320c634424590a2 0x137c122881918ba)))) (q (q (q (w 0x91615b84ff0fde 0x183c2dc8b071009 0x1d2446b824510de 0x20ac457860b0e52) (w 0xadc70787ef002e 0x12b442d88690bce 0xa5412a474f8202 0x182c34880db150a)) (q (w 0x1ac0ff8aca91b7 0xadc7088a311056 0x240698a0516d6 0x1242518c7ef0396) (w 0x3e2248c0171c1e 0xaaa583c0050012 0x2c1c12f882b1582 0x7fc0fe88af0d4a))) (q (q (w 0x5c7078ccd00fa 0x34c24887ef0396 0xbc6178882a8557 0x26b4248c06b13e9) (w 0x3202560c0d30fde 0x2b02583c00b15da 0x82c1b94ac1802e 0x1e1a1b9c4ef033a)) (q (w 0x30ac325817900de 0x294c1ae8361028e 0x249c19d83470a4a 0x11e442887d70702) (w 0x26b4021806b10c6 0x1be437b8323070e 0x5c54281190f82 0x2e456081c11c1e)))))) (q (q (q (q (q (w 0x34c155800b0162 0x4643e0435d9c1e 0x21c461d82db09df 0x2c05c8a8506ba) (w 0xaac00b80d30fde 0x944dd435d9c1e 0xd76155835d005a 0x249e015802511b1)) (q (w 0x2c57680b907b1 0xaac1ae83d9924e 0xf643f7435d8fde 0x183a518ca3107b3) (w 0x276c46c84ad099a 0x1fbc1ec8a3100a6 0x26a43f743d99c1e 0x28c61558b0693b7))) (q (q (w 0x21a428f8ded1419 0x223461981ff1912 0x1f0416d88711056 0x1d6c3f782b70232) (w 0x5c36589f3115e 0x18ec4d6815500d6 0x218c0698e0f11ca 0x30ec51881c107b2)) (q (w 0xaac00580b9002e 0x2e63f7835d108a 0x20dc0ac8c4d02a9 0xabc13182328557) (w 0x183c0ff888d056e 0x20ac00387ef181a 0x34c00b8a85022a 0x232205cce0f0172)))) (q (q (q (w 0x9ec12b426382f6 0xf66500882a86bb 0x9c413c8bb91009 0x1fbc5008a4503fe) (w 0x206443882bf002e 0x7e40e086669463 0x1f0408b82c70fde 0x2b0640c8871002e)) (q (w 0x2b040ae81ff07b1 0x574474881910e2 0x23a640c87c1002e 0x2e5a178c1ff05e1) (w 0xafc3334ac1882a 0x75a583c0171056 0xd8c2b04ac99592 0x39446f43638e42))) (q (q (w 0x18ec4288a850ec6 0x199c11c82bb11ca 0x1c8600b882b159e 0x20aa5b1c1911891) (w 0x315c2aa4b019602 0xa342dc826a96d7 0x15044b488a6972f 0x1040cc8bcc973f)) (q (w 0x9525e1c5410fde 0x201448b80db0556 0x265c15e82c91786 0x243c5cf87a50f82) (w 0x81431b863b0f0e 0x1d3c57b893d11ca 0x150442887d708ee 0x2012155c2b70c42))))) (q (q (q (q (w 0x3ac3d286219922 0x1fbc54280d301ba 0x29c40a34b9f802e 0x31ac048808d0806) (w 0x2e7c08a801701a6 0x5e423b88451c12 0x1dc039800b0196 0x5c54f40738fde)) (q (w 0x11dc4228e0900ef 0x2460928818811b 0x11dc4228e09173e 0xabc16d85b082f3) (w 0x9e4109886f02f2 0x454306825704b2 0x18dc3f781fb0322 0x2e7c415808d127a))) (q (q (w 0x11dc42280171c12 0x5e46af880482f3 0x1fba046c7ef011a 0x3ac40241799abe) (w 0x1ce046807302f2 0x1fbc06980eb0c41 0x2340d78542811b 0x382400b87ef00e6)) (q (w 0x13bc3c38477108a 0x11dc4228e09173e 0x7ec0c88cc480e7 0x26b4035804300de) (w 0x24f431b87ef106e 0x5c7048b9f01d6 0x2a046c477108a 0xa244d78c0f13b6)))) (q (q (q (w 0x1fbc148808d100a 0x2e7c04880730c1a 0x1ce23b88451c12 0x178c1388af71055) (w 0x155426e8a190c1a 0x100c457872903fe 0x211400b8e091172 0x1cc3f78b1d08ee)) (q (w 0x2af40378632811b 0xe2c08f812312fe 0x214441b87d70f0e 0x11dc4228e09173e) (w 0x5e610487ee8123 0x5e43c383931639 0x21143f78073011a 0x244526407388ee))) (q (q (w 0x239431d8e090db6 0x23623b8845002e 0x21bc0d680271c05 0x5d41388281100a) (w 0x18343f7882b15ee 0x11dc4228e09002e 0x2460ff80730f4a 0x11dc422844d0119)) (q (w 0x10641a98be0811b 0x32642fa85f70646 0x1e9441b86db149a 0x211400b88af0eb6) (w 0x11dc4228e09089a 0xd4e223861c82f3 0x211464c8281083e 0x9dc44344198f4a))))))) (q (q (q (q (q (q (w 0x201406d890702ea 0x20ac20c886f0aa2 0x24f447286370c76 0x211470480170fde) (w 0x24403987a508ee 0x154463e880482eb 0x211470480170fde 0x24403987a508ee)) (q (w 0x36c13b88e68123 0xabc3f38213100a 0x24ec0bc44198fde 0x302420c8819057e) (w 0x1fbc457808d0d4a 0x38245cf8115002e 0x1cc3d28477108a 0x236415817510e2))) (q (q (w 0x24443782811489 0x1e94415808d056e 0x2114704801700e6 0x158c434407388ee) (w 0x7345838818811b 0x26ea048c7ef0382 0x21fa0bac38500ba 0x5e618c862700ba)) (q (w 0x201413888ed122d 0x5e42db81a50bc6 0xbc206886f1056 0x7ec0c881750366) (w 0x22e420188e50c76 0x21440398e0f002e 0x1ec0fc87ef0fae 0x49439044198fde)))) (q (q (q (w 0x27a40e08819083f 0x1cc707807b03f2 0x317220cc4190fde 0x1ac64944ef85b6) (w 0x1cc70787ef03f2 0x70420f4543802e 0x20642a1c543083f 0x113443887ef09de)) (q (w 0x383c36d844f0f82 0x150a277c01700e6 0x2c022a1c0731c1e 0x21c42a1881905b6) (w 0x1b6c22787c1089a 0x1e1c00b80731c1e 0x1cc30744198832 0x5c50c88b88a87))) (q (q (w 0x250a2d8c0731c1e 0x90c522462180d6 0x1c865ec8acd0f22 0x1fbc2ae8b991031) (w 0x9e4483c0731c1e 0x100c03485b093b7 0x5c0398e0f1172 0x30d22d8c41910d2)) (q (w 0x16c420c886909de 0x1cc70788b91432 0x154c58e4419802e 0x35fc43886070a3a) (w 0x214441b87d70816 0x7fc22380170fde 0x7fc415888d056e 0x383c45c86db0832))))) (q (q (q (q (w 0x5c457872900e6 0x218c309853e8833 0x21a430f8be30a3e 0x1d6c3f78851106e) (w 0x2e6c40c888d056e 0x5c45786a510e2 0x11ec19180731c1e 0x1fbc2e18d3d0832)) (q (w 0x1be450c8419070e 0x13be0398e0f10e2 0xe4c1af88970f0d 0x34f4434874f0a76) (w 0xe1c03987ef0c0e 0x6a400045b1856e 0x32cc4028af50c27 0x10643f785b110de))) (q (q (w 0x5c57b8271111a 0x1cc05c84ef1c1e 0x383c52684470b63 0x34ca44bc01700e6) (w 0x2bdc13887ef0b72 0x1cc7078017112e 0x2bc403581be93d3 0x20dc3eb89e9100a)) (q (w 0x206420c838710a2 0x1cc7078017112e 0x3c40d18c4a837f 0x34c55249e9800e) (w 0x1e944f4800115ea 0x21bc6598281100a 0x1fbc44b8819037e 0x383c00b8af704e2)))) (q (q (q (w 0x1bfc43741bf80e6 0x225e03981bf081a 0x25fa4f4c0730dfd 0x18d403488690c3e) (w 0x225c4028cb310de 0x20dc3eb88190576 0x223411f88af10a2 0x1cc707801715ee)) (q (w 0x225e0df840309de 0x1ac08a8a0510fd 0x1cac55789430ec6 0x239431d87ef0b62) (w 0x13bc44b888d056e 0x20140398e0f002e 0xe2403488688b63 0x1f04166863512fe))) (q (q (w 0x2014659886f0b62 0x106442888370fae 0x5c57b888d047e 0x13bc0df84031c1e) (w 0x27a450c44ef80e6 0x216a0dfc1bf09de 0x64418584d1133e 0x1e1c03d8a950706)) (q (w 0xe1c03987ef0726 0x13444d5886889a3 0x5c49e8a1110de 0x1cfa277c419070e) (w 0x16c619d838700e6 0x1cae42d8b3115f9 0x70428485b10986 0x1cc3f784ef03ea)))))) (q (q (q (q (q (w 0x147436589f31136 0x137468e88630ac2 0x21bc26888690ac6 0xe1c00b893d1422) (w 0x150c0df81ff0832 0x16c6039872a89df 0xc8c20b8247117d 0xbbc38285cf03c6)) (q (w 0x22bc352893d1136 0x9e430988048e57 0xd2c2d884b90e56 0x31240fa81c10a12) (w 0x218c26e84ef0322 0x158468e85630a3a 0x21bc2a184d110d2 0x1fbc42888370fae))) (q (q (w 0x284444d80731c1e 0x5c36589f3127a 0x6fc0ff8419070e 0xe4c5d2878689a3) (w 0x13be1c380730fde 0x10641c38d3d0fdd 0x64426186ec8b63 0x1e1c185807b03f6)) (q (w 0x16c4434839309de 0x24f450880730fde 0x184e0ff8419002e 0x184c26e854b0119) (w 0x7fc20c838709a2 0x105c526408d837e 0xe2c0c78cb90d76 0x1a943f582010722)))) (q (q (q (w 0x6940004391915e 0x78c10344d18346 0x21443eb827905de 0x1a940398e0f0fd6) (w 0x134454a4613915e 0xe443c38613100a 0x1f5c2a085b110de 0x383c3f78851106e)) (q (w 0x7fc20c801700e6 0x16c60468871037e 0x9cc40c8a310d41 0x694483853f100a) (w 0x130c284885b10c6 0xcec0c884cf0382 0x1ec1c081fb03f2 0x152c27787870616))) (q (q (w 0x16c443483930a92 0x6fc0ff808d10e2 0x383c3f788510fae 0x1a9449e8a1100e6) (w 0x5c36589f3115e 0x2364158419070e 0x34720dfc0730c41 0x2c5443744199592)) (q (w 0x133e0dc8a4e8987 0x2394277c63b11d5 0x152e0398b148a93 0xf66474896907b1) (w 0x186440c8e0f0a91 0x2014434854b10de 0x20aa2a4c0731662 0x7347078aa116ba))))) (q (q (q (q (w 0x21bc30c85490202 0x21a43f78073162a 0x1a9432c81be8203 0x21bc26689db11b2) (w 0x21c40398b150c1e 0x404415853f002e 0x40640285490fde 0x2e40808bd115e9)) (q (w 0x1fbc2a481cd00e6 0x1fbc0e68a5e8203 0x64465241bf8202 0x133431081fc899b) (w 0xbbc35286890cb2 0x201458a886f04f2 0x20ac15b80171c1e 0x383c20f87ef00e6))) (q (q (w 0x2cc40df881900e6 0x132428b441f80e6 0x19644a144c98abe 0x14d457d82ef0d4a) (w 0x69403588050992 0x1cc70781f503f2 0x206443882c7002e 0x6fc20c882b0f82)) (q (w 0x13263f7841f0202 0x21c4264811b0121 0x6fc40c81010832 0x40410587c1083e) (w 0x19645ad40918fde 0x2c544028d770d4a 0x1ccc20f8e0f1662 0x20ac00b80730202)))) (q (q (q (w 0x132604688450122 0x201417788850bdd 0x2c544378b310502 0x7fc20c8871057e) (w 0x1e9400b882b0992 0x206420f80910e66 0x1cc7078101037e 0x31f2048c08d108a)) (q (w 0x201400b80731c1e 0x21a42c987908203 0x21bc2db8d9f19ae 0x1a945cc827104f2) (w 0x201408087a5115e 0x23442280731c1e 0xafc00b809110c6 0x4046868bb88203))) (q (q (w 0x1fbc0398e0f057e 0x9c41554101802e 0x383c3f78bb91842 0x6fe046884500e6) (w 0x235c0df88eb1009 0x383c457860b0d4a 0x404438801700e6 0x2bec6d2886e837f)) (q (w 0x107e046884504f2 0x2a14522829511cd 0x3ac20f84c9802e 0x40443880731c1e) (w 0x1cc08181bf10d2 0x9e44438cb28203 0x383c402894301d6 0x182c34888d700e6)))))))) (q (q (q (q (q (q (q (w 0x14bc4884103802e 0x21ba0dfc5bf034a 0x2e40df81030126 0x1fbc03981011032) (w 0x24e4158091095e 0x2ec4cb817b01e5 0x2f2457a874b0172 0x21142df81a504d2)) (q (w 0x223425787ef011a 0x20ac0488af704e2 0x24c0ff80731c1e 0x40c2614101802e) (w 0x40641580730202 0x24425781a10125 0x28bc19982b28123 0x335c216849b092e))) (q (q (w 0x9dc43787a50b6e 0x201457b810304e2 0x5c41581010122 0x1cc707809303fe) (w 0x37fa048c08d108a 0x23442289411146 0x1f041688e068127 0x10b4049849702f6)) (q (w 0x2bdc15b82770f4a 0x32cc00b886f111a 0x23442280731c1e 0x149c13c8b7e8203) (w 0x17d42fb8a45079a 0x111c04983090fe6 0x21443eb8497145e 0x23442280731c1e)))) (q (q (q (w 0x1d6c352882b10c6 0x1e1a081c017115e 0x2edc1028c571a6a 0x24404688450ede) (w 0xe9443441bf870e 0x2344228103037e 0x22bc394882b10c6 0xe944224103802e)) (q (w 0x14438242b3811a 0x108c212886f18ae 0x5c048808d108a 0x81408043338806) (w 0x302c1b2841f8f0e 0xacc43483330612 0x40c4388941092e 0x924046884500e6))) (q (q (w 0x2b0c20f41039056 0x211403983091816 0x14ec0804333811a 0xccc1838787040a) (w 0x2114081849310d2 0x2d12080c82b011a 0x32a44738819056e 0x36c5d48277194e)) (q (w 0x5f40bf87c10f4a 0x22bc352808d108a 0x402199c60b11ae 0x20ac0818333074a) (w 0x4060468845002e 0x40e2fb82f11631 0x111c4a0809310e2 0x23442280731c1e))))) (q (q (q (q (w 0x10b43d242f1802e 0x2bdc659827710de 0x23442280731c1e 0x1aac2844333802e) (w 0x158c0488be90382 0x147436589f310c6 0x125419981ff0ac2 0x22bc352875b05e2)) (q (w 0x21143f78073002e 0x107e4158101011a 0x22bc3ad89eb1055 0x108e3e08871002e) (w 0x125446e84471282 0x218c046884500e6 0x124e20f88690202 0x111c4a088a30845))) (q (q (w 0x21a4431808d108a 0x9dc0514423883e 0x1e9406d8ba902b2 0x25a43c387c102fe) (w 0x1a9432688d7040a 0x20ac457860b0666 0x100c2118499002e 0x214441b87d70926)) (q (w 0x23442280731c1e 0x28e20f88690202 0x5f446485d910dd 0xaac4388a570f82) (w 0xecc3d28277148a 0x23442280731c1e 0x182c05188630492 0x1f0206dc8af0d4a)))) (q (q (q (w 0x211403982d104c6 0x11b45844101811a 0xaae3a987c084c7 0x1e94080887104c6) (w 0x2bdc659827710de 0x36c3c38205111a 0x23442280731c1e 0x182c46b80a310c6)) (q (w 0x1cc707875281b7 0x107e2e0860e8203 0x182c46b81010f81 0x32a4201800e8203) (w 0x11b43d2849504ee 0x92403981010e66 0x271445786a50c16 0x28c18280db10d2))) (q (q (w 0x2902007c08d108a 0x21a44e2800f09f2 0xc0c046884501b6 0x5c41580a3060a) (w 0x2341cf8844801f 0x14fc1ec88188147 0x1cc70787ef10e2 0x244256808d108a)) (q (w 0x262c3c340db90d2 0x1e92080c0731c1e 0x1d3c08083b318fa 0x1cc70780171056) (w 0x211400780db10d2 0xcb41c14101811a 0x34744f0890b03de 0xafc68787a48767)))))) (q (q (q (q (q (w 0x23a44158733115e 0x23442280731032 0x28121ecc01710e2 0x4ee23a813f0276) (w 0x4ec24a84290b81 0x4041d983d90c1e 0x12b4046884500e6 0x1fbc00782490122)) (q (w 0xccc41541018146 0x1cc49289b103fe 0x4ee080808d108a 0x9e44ed82451489) (w 0x22bc35287290e92 0x216c70780171056 0x12b4007813b10d2 0x404689886f0122))) (q (q (w 0x23442283030146 0x1cc20f40a380e6 0x4062e180910492 0x1cc707817b0555) (w 0x43209dc08d108a 0xc2409d849707de 0x1cc05c81cd1742 0x1fbc0078091095a)) (q (w 0x404437842d0146 0x1792086c08d108a 0xfb40ef81ff19a2 0x24c18487c1111a) (w 0x1fbc24b8a2f1146 0x23442280731c1e 0x10b408688190276 0x211413882770f4a)))) (q (q (q (w 0x40443780a3011a 0x5c30588d71056 0x21c420c874e8147 0x2bdc48382b703fe) (w 0x22bc35280a3148a 0x1cc70780171056 0x2bac422400f801e 0x26043d240a3811a)) (q (w 0x1cc707840314ca 0x406415808d108a 0x1d5c196820b17d5 0x40424a894108ca) (w 0x14e430785b910de 0xe9446088af0146 0x234422801700e6 0x28e00788050fde))) (q (q (w 0x307c0fc85110a75 0x7fc102878700f6 0x25cc2dc886f182a 0x234422882b08d2) (w 0x21a445787290fde 0x5c048885b0146 0x43628e800f100a 0x299443781e10f49)) (q (w 0x216c04688451436 0x4ee201882b0122 0x125409d835f1779 0x2344228073021a) (w 0x43604880a310d2 0x125409d83071692 0x21a4046884500e6 0x201403986ff0146))))) (q (q (q (q (w 0x29414e41e1801e 0x20644cb811b03be 0x20ac0398e0f10a2 0x3c00b860b0c7a) (w 0x5e40fe40a58f82 0x383c0358ab083bf 0x310c130424580e6 0xe041c1817903be)) (q (w 0x2941228c690352 0x111c23687c10a86 0x12b4039810d03c2 0x235c3f7808d108a) (w 0x201400b80910c16 0x16e4361410d801e 0xe9c3c3820516d6 0x22bc394810d070e))) (q (q (w 0x23442280a310d2 0x201441580170122 0x105430e40a3801e 0x1bfc402410d8502) (w 0x1e920bcc073001e 0x81414087871a12 0x1cc4378709138e 0x28c415808d108a)) (q (w 0x21a445787290806 0x1e420efc0170122 0xb8c3a28a0d1536 0x383c42887d70e42) (w 0x28c438882b00e6 0x78600b88af0eb6 0x7842a784dd0b05 0x1ca4415827104fa)))) (q (q (q (w 0x3c4028017115e 0x170c05188710a3e 0x295c4b487c083c3 0x10b43d281e105e6) (w 0x36c352886303be 0x1cc7078869115e 0x20ac00b808d108a 0x30a206dc0a310e2)) (q (w 0x5ec28e87c105a2 0x1d6c4c087a5142e 0x28c438882b1c1e 0x211424c80db0806) (w 0x5e44378073011a 0x24a06dc017115e 0x22bc44681010606 0x5c0398e0f10de))) (q (q (w 0x36c43e81ff1056 0x10a4049888c8203 0x383c43e81ff0202 0x36c415801700e6) (w 0x218a080c08d108a 0x24c50680a518d2 0xc0c23583690eb6 0x404434813b115e)) (q (w 0x21143f780db088e 0x5c04884ad011a 0x24e05188711056 0x218c500853f1031) (w 0x1ca43c381bf040a 0x21a409d88af075a 0x21140398e0f0fde 0x5c04884ad011a))))))) (q (q (q (q (q (q (w 0x24c05188711056 0x2344228093074a 0x21c470781028127 0x22bc3ad86a50146) (w 0xacc24a8447002e 0x23442280730126 0x13d42dc8ac6814b 0x1ccc3d28db110de)) (q (w 0xbc405282d10f82 0x1a943ad82b3092a 0x5c0398e0f115e 0x21c400788051056) (w 0x23442280930146 0x147c2dc8a24814b 0x9c429f88630e12 0x1fbc5008af71032))) (q (q (w 0x20ac25680731c1e 0x1ca404980a310e2 0x2440528869115e 0x36e0078805002e) (w 0x295c3e08969171d 0x1fbc2dc8e2704e2 0x21c404688451c1e 0x5c45786a50146)) (q (w 0x29443482050f0e 0x2e400788051056 0x27ac3e040b980e6 0x125424d844702fa) (w 0x2e462b8a93070e 0x1fbc29f89a710c6 0x12b4046884500e6 0x1d6c04980a310e2)))) (q (q (q (w 0x7fc00b8091115e 0x21a406d82050f0e 0x23d2046c82b014a 0x2a9c0e081f900d6) (w 0x80c04688191732 0x1fbc42880db03fe 0x18ec41580731c1e 0x1a94051887114b2)) (q (w 0x21a4305863d115e 0x3e0078017014a 0x30e2039cbd1190d 0x1cc0e681a50452) (w 0x4945f2408d839a 0xa2c41640919676 0x25e40484093882a 0x23440585bf0126))) (q (q (w 0x1e5c05e80d3190e 0x1cc0e7800b01de 0x694445806b12ae 0x10543824073990e) (w 0x1e5c26e828b105a 0x1cc01680f109b2 0x5c4ab8c8704e2 0x1c9a039c1a50b7e)) (q (w 0x16fc6168ae1093e 0x1cc109808d034a 0x20b2039c0dd001e 0x1cc2018415116e) (w 0x1f840468e0280e7 0xa245dc408d8b7e 0x1f840398797011a 0x6e40dd8bb880e7))))) (q (q (q (q (w 0x1f8403981a514ce 0x1cc257869280e7 0x30ec0d08c0c811b 0x23415182a90a5e) (w 0x12bc48881a50b7e 0x321a046c7e100e6 0x1cc257808d15c2 0x16fc25788b50fc2)) (q (w 0xbfa046c0730fc2 0x34c077879702ce 0x1f4005822d12ae 0x2463f0808d00fe) (w 0x1dfa049c20b1771 0x147c36740918122 0x32542f0882f0806 0xe4c47c88fb105a))) (q (q (w 0x25cc3bf80171042 0x6e40da8c870b02 0x209c2df88290342 0x7ec0ff808d00e6) (w 0x82c3f081a50122 0x1f840d2809103f6 0x274c4458b7c8123 0x84c55940a380d6)) (q (w 0x70400b81b5190e 0x28c0e5880b03f6 0x1ac4c681a5011a 0x24603987e10122) (w 0x6940fd85bf15ad 0x24410487e08147 0x31e420a8b8a814b 0x1e5c1458c13105a)))) (q (q (q (w 0x8b44ab80bd01de 0x1544eb82710016 0x23404880a51772 0x5c3f081a500e6) (w 0x15843578cee80e7 0x46c221851d0dca 0x24615f845515b2 0x158a052c5950f21)) (q (w 0x11b424b40b99bd2 0x8140b68a0081b7 0x173c17485548203 0xafc4c48b988207) (w 0x112422589648237 0x5e60b8879a8277 0x122a0d0c947001d 0x11dc24041bf8c36))) (q (q (w 0x2fc2be8232839f 0x119c4e28d1483bf 0x9161ce800e83c3 0x3a130c3a50701) (w 0x86414e42ab8b22 0xee459342b38582 0xbc6398800e8583 0x55a181cabf001d)) (q (w 0x5c472863b0922 0x28543c4432d822a 0x5940b087a7108e 0xcb43e1815d02be) (w 0x36bc3b1415f8256 0x562199c807065b 0x1754556439d80d6 0x7d4416816d03fe)))))) (q (q (q (q (q (w 0x1e2434f807f0016 0xeb600b89f500f6 0x5740b381090f4d 0x964347863b073a) (w 0x84c57680b501d6 0x1ec3c48bd1056a 0x2c0af81b10322 0x201c34f89f500fe)) (q (w 0x20b20afc3ad0332 0x2fdc007439d82da 0x1e9c1148bbe875b 0x34c07580dd100e) (w 0x1fc005815f03e2 0xe743c441f180fa 0x1ec0f88017135a 0x29441441f180d6))) (q (q (w 0x73a114c82f104e 0x295444641cf88d2 0x5c40b882911de 0x110c5858826873b) (w 0x1d6c22a850308be 0x7044ad8975115e 0x243c41782c70cce 0x45c2b48c8b17e2)) (q (w 0x15b2163c0170f66 0x22bc3b086dd0eb6 0x6cc01343b3802e 0x322c2168cdc87b3) (w 0xfb60ae856917e2 0x5745f88cdd0ad1 0x209c6e7874687df 0x20a42fa8a0d0b26)))) (q (q (q (w 0x11c3254415802e 0x2adc7068b95002a 0x17ac63c87f701d6 0xee441187cd0b26) (w 0x1fa42e6441f802e 0x1054169841f156a 0x1ca43ad89750886 0x256c1dc83bb1136)) (q (w 0x202c36e893d115e 0xb1c414811908aa 0x26dc3d987cd103e 0x243c5328d950692) (w 0x100c212842b106a 0x15a46458bf107de 0x15a21f6c01707da 0xda45a743ef88ee))) (q (q (w 0xfbc6848bab14ca 0x15a41f683b51916 0x8343f043ef97e2 0x126c53283690ac2) (w 0xfb40ae83b51a12 0xfbc2b48c8b17e2 0x178a1b4c56908ee 0xfbe14783ed9866)) (q (w 0x214064864300c1 0x1fcc1dd81e7007e 0x223409c81370bee 0x1a94168845515a2) (w 0x25d4457875b0ca6 0x18ec5818ab112b6 0x46454280e511ca 0x5e43cb403f802e))))) (q (q (q (q (w 0x1e0c0b6882480c3 0x3262a88032810b 0x202a09bc1a70065 0x9044144139858e) (w 0x9060f3852c834f 0xb1e0b681690ee9 0x218216bc2d70f7d 0x165433c441590ae)) (q (w 0xa7220fc0170782 0x2ad214ec125057e 0x108e00b84530a52 0x204a214c97b1051) (w 0x357222fc81715aa 0x3042232c21d04e6 0x16f400744678512 0x11ae2da800e88d3))) (q (q (w 0x3a240c58b001d 0x163400744918b12 0x12a6254800e8927 0x12ba261c8ff001d) (w 0x160400744af8ace 0x13d62c2800e899b 0xbb2179c01705e5 0x159c11942ed802e)) (q (w 0x122e00b848a8467 0x3a243c017090d 0x16ac00745038b4e 0x14be00b85d08a23) (w 0x173229cc0170ba5 0x5c2e7453b802e 0xf2e2b383ca8a87 0x15322a4c0170aa5)))) (q (q (q (w 0x5c2f8454b802e 0x154e00b85f68a9b 0x17ca2a7c0170a9d 0x16ec007456d802e) (w 0x16062b385c08afb 0x3a115c22b001d 0x8bc00745838b52 0x8b6116800e845f)) (q (w 0x1552177c01705dd 0x22a40074555802e 0x12b62b384ac8b0b 0x29322c4c0170c7d) (w 0x2a74007458b802e 0x1646337800e8b1b 0x3a0a6c14d001d 0x5c53545a7947e))) (q (q (w 0x16ae00b892e8b53 0x3a2d8c017156d 0x5c52445b59522 0x139e00b84e68b77) (w 0x24f22dec0170c15 0x5c36545c1802e 0x173e00b8b5e8b9b 0x3a2e8c017159d)) (q (w 0x5c27e4135826a 0x174e00b8be289fb 0x2d422eac9a1001d 0x272400745d98ace) (w 0x179600b893a8bc3 0x22ca2f5c0171171 0x5c46245ef802e 0x17ce53e800e8be3))))))))) (q (q (q (q (q (q (q (q (w 0x3a2d9c5b3001d 0x319c00745f592de 0x182e00b899c8bef 0x3a309c0170db5) (w 0x2df4007461998f6 0x1062b380408c37 0x3a310c0171441 0x3254007463f98f2)) (q (w 0x1936650800e8c87 0x32a2329c0170ec1 0x5c446466f802e 0x1a26671800e8cf3) (w 0x3a34fc0171a5d 0x5c22e46ab99b2 0x1b0e00b8d7488bb 0x2cca1acc01706b1))) (q (q (w 0x5c6bd46cb802e 0x199e00b86668d9f 0x229236dc0171ab1 0x5c0b546ed802e) (w 0x1c2600b8daa82d7 0x3a393cda1001d 0x5c6c7472b8e5a 0x52e00b814a8e5b)) (q (w 0x324a398c567138d 0x514007473f802e 0x1d1e6df800e828b 0x17a382c0170e09) (w 0x5c330405f802e 0x1d2e00b8aa48cc3 0x3a349c5670d25 0x5c29840c5818a)))) (q (q (q (w 0x1d3e00b89c28a63 0x35da2bdc57b001d 0x365c0074761802e 0x1e1e00b8aa28edf) (w 0x3a3d2c01719d1 0x5c36e47c1945a 0x1f5e692800e8dbb 0x2c8a02dc56700b5)) (q (w 0x28cc00747e1802e 0x1fbe00b8af68fd3 0x3a04cc099001d 0x5c50f40c7818e) (w 0x206600b8982900b 0x245a415c01712f9 0x5c33e4835802e 0x20de00b88808cfb))) (q (q (w 0x278a422ca67001d 0x5c36a4851802e 0x215e00b8d788dab 0x3a42dc0171a59) (w 0x5c2ae405780ae 0x218e00b8bb28abb 0x1222434c0171c19 0x159c5d64489802e)) (q (w 0x21c64b0800e90df 0xfaa43ec01711e1 0x5c5ca43eb8ace 0x221e463800e9103) (w 0x1c2a446c8e1001d 0x1402385c0170ace 0x5c38645018ace 0x225e00b8af28e1b))))) (q (q (q (q (w 0x3a452c01714d9 0x2ebc00748a9995a 0x1216242800e915f 0x2912459c0171315) (w 0x5c6e348b7802e 0x22fe00b8cb69173 0x3a462cd65001d 0x5c6a748c79a2e)) (q (w 0x238600b8dd49193 0x277a472c8f7001d 0x346c00748e7802e 0x23c600b89ce91d3) (w 0x1c422b5c0170ad5 0x159c59b4711802e 0x23fe00b8ade91ef 0x2a62483cddd001d))) (q (q (w 0x5c501490b802e 0x245e4cd800e9223 0x3a350c0170d41 0x5c46d47398e72) (w 0x249600b8ae491b7 0xe42390c0170e41 0x159c0464391802e 0x159e00b88fa811b)) (q (w 0x40a048c0170121 0x5c08d4103802e 0x3e1b4800e802f 0x384208dcd6d0efd) (w 0x23bc40b436983e2 0x23ee227884691df 0x1d6a497c5f31781 0x25d42ed493b926a)))) (q (q (q (w 0x250e2ca8542927b 0xd9a4a3c277116d 0x256e49a86790dde 0x121c0ff82350df5) (w 0xd543f742359246 0x17342508cc89247 0x25a626f8c4692c3 0x33d24b7c06b137d)) (q (w 0xae42248979871e 0x1fbc45b85eb0b16 0x203c5f7858a92f7 0x99613283dc92fb) (w 0x2fb24c0c1650b15 0x113c3d747718ee2 0x1ebc20189809307 0xd7c1be49819306))) (q (q (w 0x29944a085d906ca 0xc2c23b842d0856 0x100c3838ac5075e 0x23c64e89810ff6) (w 0xd962018707158a 0x23a215c42d1939 0x100c4c0c707158a 0x5960b28aaa9307)) (q (w 0x20243d784030ff6 0x10ae1b289830856 0x147440183ab0ac9 0x9742b681ff0a8e) (w 0x200a12ec4dd05a2 0x115434e43ab814a 0xb4c16a82828d3b 0x374532825d0d3a)))))) (q (q (q (q (q (w 0x1ebc3e487fd193a 0x24d43a4853b0eb6 0x10ac4038a4b18e2 0x97620183651012) (w 0x20243d7840302c9 0x974047416586ca 0x1c1c56281650ff6 0x33dc25141658806)) (q (w 0x976336862519a6 0x1c3c316852b09cd 0x97615f856d04ba 0x128c27382cf0149) (w 0x1a0c35c86cd0cd2 0x1bf425d825d0446 0x1ff41fc832113a2 0x1cdc3ad87f90f92))) (q (q (w 0x14ec2de863d0b82 0x9fc2ca89350e92 0x39407484031496 0x2b143fb83af011e) (w 0x260212ec4030e0e 0x201c2168283993a 0xa0a12ec40304ba 0x5ec2a242838806)) (q (w 0x202423684770506 0x20020b2c16504ba 0x18943038da70a6e 0x2024223813b0fbe) (w 0x1dac37c858b063a 0x1ff45c387f702e2 0x1fec20187f90f92 0x1b8c49a86ef02ca)))) (q (q (q (w 0x8c40ab425d8e0e 0xc7409d86250246 0x394074814f0b16 0x1c1c371863b1302) (w 0xb4c0b887f685a7 0x2b141d7825d100e 0x260438380e901ca 0x1fe43e487fd0782)) (q (w 0x9760b287fb0806 0xa0a16ac16b0f25 0x36cc3fb425d84ba 0x1e4c0b487f68507) (w 0xd9649a86a48643 0x58c3fb42ed85da 0x3384141442b8f5e 0x504682442b8856))) (q (q (w 0x25c70a40cd819a 0xee01d88a300ca 0xa0a04bc42b15dd 0x42a04bc09708ee) (w 0x1960328a65019a 0x124a066c0970641 0x5f466f410b8426 0x33464e874a8283)) (q (w 0x1de64e80768507 0xffc1858b291375 0xbfc562806b0fba 0x1f72190c0cd0e0e) (w 0x33417f806b1c22 0x327414187f50642 0xafc45b4283984a 0xa0e23b82828643))))) (q (q (q (q (w 0x11dc215cb611641 0x21da25dc1650947 0x14fc4008bfd0a3e 0x1f7449687f5059e) (w 0x81408082f304fa 0x5f43fb87930ef6 0x1a944f984bb02f6 0x1ff440489350b9a)) (q (w 0x12ee40184ad019a 0x1ca415b89ff0a91 0xe1c10289350cf2 0x29c24a877b0fee) (w 0x200c25d847708da 0x98225dc165019a 0x22ea273c0cd00ee 0x1c1c37184e70676))) (q (q (w 0x5ec2bc8447091a 0x12ec48d84bb02ca 0x2c54141448d82ca 0x12340b2849702f6) (w 0xe7e1cf88a308ee 0x23740bd84f10505 0x11dc24681650936 0x25742b6439f873e)) (q (w 0x32bc215448d8d4e 0x139e0bd84bb8a8a 0x25ca141c4770506 0xe7c141866d88d6) (w 0xe3c2e385d28507 0x1d6c30986150b16 0xc946bf45c7926a 0x187c2a785c70a92)))) (q (q (q (w 0x24d439486790fde 0x7ec0d98c9e864b 0x23ec3e145c780f6 0x1fba30ac6130ace) (w 0x25dc67e461f83fe 0x19a431a87410e2e 0xf4c41f469d84e6 0x1ae639f87f48d4f)) (q (w 0xcc3b5c7791471 0xcae1958af88fbb 0x2344645846d04b5 0x21de2b48bf108ee) (w 0x1d7406880b70555 0x164c08540b787e2 0x1fec5c382d481a3 0xf6c37e410b82ca))) (q (q (w 0xf0446942d5877a 0x201c16983ae877b 0x100c2e0810b1296 0x3343fc87c90ffa) (w 0x542085c1650ff6 0x64072896506b6 0x1cfc2248125063a 0x252c4ba83af1302)) (q (w 0x162c2e085db0bd6 0x1fe43e487fd0806 0xd240b287fb019a 0x6612e87f50216) (w 0x1c7c04d80630015 0x2aec1294063841a 0x27dc40c82e50382 0x176c34b85c10c6e))))))) (q (q (q (q (q (q (w 0x2a04423409b843a 0x94e13c82ee8217 0x20b212ec6e10e0d 0x284c41742298452) (w 0x17b438643499322 0x8741e0872d0fc2 0xfc649d8a0c86b7 0x152a2f6c51f12c1)) (q (w 0x9c443e46e1870e 0x1c7e201853a8e1b 0x22a3aec6ad0001 0x184a43ec279081a) (w 0x34c70548bb92f2 0x19fc47c48d180d6 0x234e1e585908cff 0x23760ae814717e1))) (q (q (w 0x23ee4488125148d 0x61461381471299 0xcc6af806712e6 0x33c0d480251b02) (w 0xf841dc80d301e6 0x11a41e483e5060e 0x2a0a3c0bd0796 0x2f40a3818581e2)) (q (w 0x11dc5058140828f 0x2f412d8c8b058e 0x2f40068147030a 0x61644f8032828f) (w 0xf240c2883b1371 0x51c23b8033017a 0x97c2558688830b 0x1f40c2837e84bf)))) (q (q (q (w 0x7f20c2c1470066 0xd1402e898d04be 0x51c019807d030a 0x234c05e83cb08d2) (w 0x5c4414405d817a 0x34c1dc825c828f 0x21ca02ec05d0616 0x159c41641859bce)) (q (w 0x2644405425f9042 0x11dc4dc43498692 0x37ea1bfc37f070a 0x6d446e811302f6) (w 0x3034493813100ce 0xcc00f800501a6 0xd1c1f287070c76 0x94002837f060e))) (q (q (w 0xf841e480f9005a 0x17407a80bd1416 0x249c2898726803f 0xedc16f80331aa6) (w 0x141bf8347003e 0x3e4012802d0056 0xc1c18283cb00ba 0x7e05e83c907c6)) (q (w 0x3032012c8931059 0x3e400f80330416 0x22ba00fc0bd00ba 0x3024019402b88d6) (w 0x2f407c801f005b 0x5d40fe401f80ba 0x14e42ca818480bb 0x3841ae40678a86))))) (q (q (q (q (w 0x3d60ce81fa817b 0x1fec07cc0eb0e95 0x7f64af8ae28263 0x22dc33c83db197d) (w 0x29ba16fc79107e2 0x58c0758805110a 0xdfe2be84d886bb 0x9721dbc24f0fdd)) (q (w 0xadc20c43c981d6 0x9e4179825303fe 0xbe417b8b528797 0xf860b687ee85ef) (w 0xf8e17c82f51bf1 0xf2217bc93d05ed 0x22d21f2c2f905ea 0x1066254857d039a))) (q (q (w 0x1252254c5df0aed 0xb820e7c477039e 0x34c443457d9256 0x1fe417c82f504ba) (w 0xbdc40645df87ca 0xbec25442f78bbe 0x1f8a254c2f705f2 0x20e43cc828d15ea)) (q (w 0xfec1f180d3081e 0x1fe417c82f51a82 0xaf468045df87ca 0x16e41f188388f33) (w 0x9721f1c3e50ff2 0x203606982f905ea 0x2b1450883e311e5 0x12a438385c10426)))) (q (q (q (w 0xbec17a8833101a 0xf8e1f287f91062 0x177a254c87518b1 0x84c2bb873b158a) (w 0x20c417b82f905f6 0x31940ac473b87c6 0x203635788d705e6 0x9c440686d90bbd)) (q (w 0x1cec4ab8c8701a6 0x694418881f02e2 0xf8c3f183e50ff2 0x21e42e283fa87c7) (w 0x1bf42e08ac51422 0xbe417d82f50e0e 0xbd641c883305ee 0xbd41f28b310ff1))) (q (q (w 0x1fe437f83e308ee 0xbd61f1847707ca 0x16c217bc0c5025d 0x67461842f98616) (w 0x13fc511885a85f7 0xf96108861887c7 0x17160aa888505dd 0xf821f2c3e51255)) (q (w 0xa440b43e1840a 0x3260dc80c88053 0xb1e16386870f2d 0x19fa2efc47704b5) (w 0x11dc01981fb181a 0x6e408981110162 0x18342c285e3037a 0x2c62ef828f02ba)))))) (q (q (q (q (q (w 0xe403d88d50139 0xcc0ae88f90412 0x2c4213842d013b 0x279c3c040b18bbe) (w 0x109c27985d48223 0x183445785030c86 0x15ec5b441bd851e 0x21b22c2c2b71092)) (q (w 0x122c37c858b1ade 0x1af2245c9350dde 0x2cd42d8888108a2 0x1fec6c68acd0846) (w 0x20f442488431082 0x1ca41b3848b0f9e 0xbd449a895b0dde 0x122c3a5880e8bab))) (q (q (w 0x175456b861b01a6 0x100c0d681ff0162 0x6e42ee85930bc6 0x6b610582090c1a) (w 0x177e0ce8a631831 0x664134822b1a41 0x3534404467f8c1a 0x164c15b8bdb0ff6)) (q (w 0x2c24080c50be6 0x1752062c60d0986 0x164c24583670222 0x18342f185dd0806) (w 0x312088c9350dde 0x37a402a8d3f00d6 0x1d6c08881b31866 0x30d4383863b126a)))) (q (q (q (w 0x19fc05885df0956 0xd841b54055835a 0x1ec46a8945170e 0x178c062c42f084e) (w 0xe4604807b1866 0xcc2ef828f0c1a 0x44603583ec8073 0x6f40d6803900a9)) (q (w 0x203a01cc033051e 0x1e0442488430202 0x2dec02ac48b1042 0x6c40cd8403018a) (w 0x7ec70885e30c86 0xa3c058860d1866 0x31601980390d56 0x6b662e857d120d))) (q (q (w 0x2f6c47a85510fe9 0x2c40d687070c76 0x1f403f806b0072 0x25f20d6c033018a) (w 0x180415b8aaf130a 0x2640e0850f0c06 0x109c21781f512d6 0x22bc28187470806)) (q (w 0x1834062806b035a 0xcc01c828f0162 0x241c2be82ac818b 0x14fc03f807d099a) (w 0x100c02a8e11039a 0x6e43eb85e30bba 0xe4062820b0412 0xa3c058860d0066))))) (q (q (q (q (w 0x9b464e403988ee 0xca02ac60d01a6 0x13cc321407d9892 0xdc45b740c5828a) (w 0xcac21983e71686 0x140c4578c3f09b2 0x3140d781bb0c1a 0x262062c03908ee)) (q (w 0x12aa04cc60d0bc2 0x18344578099018a 0xc145e88134818b 0x2640628a370a1e) (w 0x51630688af07be 0x5143a381f50269 0xc141ef8a370a1e 0x22bc06287d70132))) (q (q (w 0xbbc1b341358c1a 0x27c49a86a50dde 0xadc16e8143027e 0x301428786030c02) (w 0x190c138803317a2 0x10cc1988335066e 0x3145f687d7026a 0x140c2018c3f0132)) (q (w 0xe4058860d115e 0x360c3fd409988ee 0x1e6c07085f8813f 0x4d6201809e818b) (w 0x4fe05884030df1 0x50e2de82130da9 0x9dc07085f9117e 0x4d409f88210f36)))) (q (q (q (w 0x2c401c84770132 0x21240b587a8826b 0x11dc01c8135027f 0x156c13641358132) (w 0xa2c306822d01e6 0x2e0409a80cf0072 0x33e09a828b0c1a 0x33c14580c90f59)) (q (w 0x21543ed897a8193 0x36d413b82f5105e 0x20bc404881d10da 0xc82079c8490f52) (w 0x2084407813584ee 0x1be40a2c79b0ff6 0x8943cb41ad81e6 0x6b40a28dc9081e))) (q (q (w 0x24642a640f381e6 0x6b6226874d028b 0x1abc4108b99101d 0x17aa0d9c5bd0dee) (w 0x9c40d988491b6a 0x13dc17585e3070e 0x1834513859301e6 0x11dc04c813e81e7)) (q (w 0x103c37c413f8072 0x2b34211897e8367 0x1e5c3d1858b161a 0x164c0d9879d0f1e) (w 0xbd4226860d144e 0x122428e81448367 0x6cc17583871c66 0x18345138593089a)))))))) (q (q (q (q (q (q (w 0x2c401c8099019e 0x50c062413f827e 0x1e6c3fd882104ee 0x33c06480f3027e) (w 0x2c401c84770132 0x614045882e8073 0xd942ae40999092 0x3162068d388163)) (q (w 0x9e405840c99042 0x25646c140b18192 0x2c61b480b10ff6 0x27c13c809910d9) (w 0x24842068d390e9a 0x7fc69f40998e0e 0x22dc3f781910b0a 0x210c41f88890f82))) (q (q (w 0x2643fd882112be 0x32601c85c10c1a 0x147c19183890ba5 0x219443586f70df2) (w 0x214c43988470216 0x2c42ed895d0192 0xc92058c2f50072 0x21ac28f81fb03fe)) (q (w 0x211c432882d03e2 0xbd442987d910e6 0x26601c80988193 0x704283849f1381) (w 0x21046c6819d1542 0x242c1c68780819f 0x33c0ff82090a92 0x176c2e687190c72)))) (q (q (q (w 0x20844af88431b1a 0xbd43e7883d1092 0x1e140bb8cb2819f 0x3ce43588291006) (w 0x113c17a82e71175 0x2b4a09fc20305b2 0x50e17a844b0892 0x51660083791c21)) (q (w 0x5de22183871a55 0x10c08f8015167d 0xbfc6b8825d0816 0x6ce17a83c11302) (w 0x138c25f831f0a75 0x6ee20681be8373 0x6f6306870d116d 0x7d614583d9182d))) (q (q (w 0x8965ed806b1c21 0x8640ed86471b51 0x194c333839d0c76 0x213c3ea87071ae2) (w 0x295447787bf102e 0xcb2116c2f51052 0x22b4431426d822a 0xb762bd80328517)) (q (w 0x17e2173c8b10a5d 0x64c31842eb81d6 0x3ac57182591956 0x944200430585ea) (w 0x2ed411642518be2 0xc862508860845b 0x251a01dc03b00c9 0xc960b48065856e))))) (q (q (q (q (w 0xcae003882905ba 0xc2c25e837f10b1 0x14e4560819109ba 0x21ac201827b017a) (w 0x2b143c28b8f0282 0x1c1c0b387490d22 0x205c33e89350b7a 0x12ec3d140bd8656)) (q (w 0x164440140bd817a 0x19449740bd817a 0xcc0ae80070256 0x164440188290f46) (w 0x14c2032c0bd02f6 0x19440b897111b6 0x20a42c8880304ee 0x2f40ae817b0f46))) (q (q (w 0x10441d7406588ee 0x25945cb830d10d6 0x11c0a48625017e 0x5ec223845108a6) (w 0x19dc0a880e90196 0x1b8c44881a711ea 0x284330863b158a 0x21642f3884f0faa)) (q (w 0x1944b880330e9e 0xbd44148817057e 0x99427387a2817b 0x19405e85b910d6) (w 0x34c6b840bd92e2 0x6f44b880bd017f 0x20a440b8971057e 0x4ac36940bd8fda)))) (q (q (q (w 0x104a0a4c009000e 0x252c1a683fd0812 0x37432e8b5911f6 0x205c42783c1034e) (w 0x4cc23c82f50f46 0x2f4436814900ca 0x4cc0bd893e8267 0x37aa05ec0bd10da)) (q (w 0x2f40b487a319c2 0x260205ec4771052 0x200c201813381d6 0x59e2518065017a) (w 0x11dc528426582f6 0x17e41928b128657 0x8744a9432584ee 0xc92198c81712e2))) (q (q (w 0x20a413b83310256 0x3ac0b3815d0f46 0x19405e880304ca 0x1946b98d7080cb) (w 0x2f452a8828817b 0x8b205ec0eb00ca 0x2f440187ed0142 0x59e2c880bd80ca)) (q (w 0x171411c82cd0c5d 0x3394075835d12a6 0xcb440142659006 0x213c3ea8264864b) (w 0x1e140b3882902c2 0x35cc3df80a1121e 0x7aa0b0c065017a 0x21b401f893505fa)))))) (q (q (q (q (q (w 0x213c3ea886b02c2 0x2f400788290f7e 0x2f418182f500ca 0x11dc2c8403f88ee) (w 0xfc6ef8325017a 0x50a01fc0651ae6 0x14bc243874d047a 0x196418e889b0dde)) (q (w 0x2a5c2d48d4b0cba 0x2f607580658ec6 0x213c4148ce502e2 0x1c4a0a1c86b1006) (w 0xbd4318416185ea 0x7ae17a863282cf 0x29ea132c2f51579 0xbd435b432585ea))) (q (q (w 0xc0617a83008663 0x259219ac2f50d75 0xbd435e433785ea 0xd8617a866a86bb) (w 0x18a21b2c2f50c49 0xbd42e9436785ea 0xdae17a8be086d3 0x2dca1b8c2f51105)) (q (w 0xbd42f7437f85ea 0xe3617a8a3c8713 0x32e21cec2f51919 0xbd465e43d985ea) (w 0xf9e17a8cea87bf 0x1b2a1f6c2f519a5 0xbd4113440985ea 0x49e17a8126844f)))) (q (q (q (w 0x10720a5c2f50295 0xbd45ba440f85ea 0x8e17a80228827 0x86a20ec2f51055) (w 0xbd41ca421b85ea 0x108e17a897e872b 0x792217c2f516c9 0xbd42b541e585ea)) (q (w 0x121e17a85ca8867 0x1ed2244c2f51221 0xbd4001448b85ea 0x12ee17a86168007) (w 0x35fa1c8c2f50721 0xbd409d44bd85ea 0xb4e17a82d28277 0x1fa217acbbb0065))) (q (q (w 0x24bc01943e587ca 0x13ce4548032899b 0x3462dd80d10bf1 0x29a27bc899116d) (w 0x11dc58740a788ee 0x14c623b8a348a5f 0x98a0e8c47703a1 0x11dc67c426388ee)) (q (w 0x151623b85448a7f 0xbca0f0c1e11a0d 0xe4c3be42f384e2 0x23e46f78bf08a9b) (w 0x15ae08b86668aa3 0x1fda2bdc9a90065 0x322a2bec80b0e5a 0x5742b48bf1142a))))) (q (q (q (w 0x171633c857c8b53 0x19e417782051ad9 0x174e2de86af0b97 0x175607585d70ec5) (w 0x1f6c42a841d10cd 0x17761b283368baf 0x11a430c888d04d5 0x72c01945df8456)) (q (w 0xcc0d2876a8bc7 0xe660e083988bdf 0x1fac33c82cf0c59 0x312a301c9350d4a) (w 0x1fc46c81fb036a 0x3230bc0070346 0xb1a002c007000a 0x1d2c647400d9abe))) (q (w 0x16e400680050fde 0x34c07884770c1e 0x236430b81fb03fe 0xcc002c1a300fe) (w 0x1b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(1,143617366974359995321851920390),(2,1058469619772547207),(6,129207717257351),(7,10469916705),(11,63144820787425168969048615455581233184),(12,119309226369078),(15,1728663),(17,2515296122368783587787465577086982),(18,10552654605132086648854),(19,1121499123901980838),(20,1080964527627829306),(21,139104932790386),(22,1187975),(25,174),(28,16711934066),(29,68007981018575742337949837),(31,131956496031856),(32,9335169525961721348211),(39,1414190210337841178),(40,136351656902713),(42,1004403883114692631),(43,9113745537884249538656),(44,999899734335512715),(45,9335169526510873321587),(46,8634076134476742967438),(47,74962256289212361784475745),(48,123155503128600),(49,4888575750432803563758522981294222),(50,20106885878558996423179310301429579798),(51,931007081019835621766788350008),(52,139104932995288),(56,8117288054694178029595),(57,15503646784),(58,1058472371168616587),(59,100065759846432),(62,128655344140454),(64,1035949974046195912),(66,126453501706273),(67,1396179110363332663),(69,36574175444400737622622240),(70,127005874872384),(71,188024206589974),(72,596749967690192573756363505693),(73,1085494516138827951),(74,139104395993293),(75,100065826226209),(76,5111761499047151895364427433386016),(77,433321934859523318918655778842),(78,123159530643489),(79,9298167919527609155616),(81,1040432130981806222),(82,4612231017211802509372),(83,1139534415279661201),(88,41875550215049852542635145498601603104),(91,9076901590429089308786),(92,8892384600202501554351),(94,2454453842597533743063880652029978),(95,10133700634),(97,116010960470195),(98,1134973633060929568),(99,1139547610090717298),(100,343045836792533032084673850950087611400224),(102,12214255649),(103,343045836792533034201659310518725071806560),(104,609129972398562387859543089174),(107,129205166981262),(109,9335065933273478987933),(118,15032655897),(121,74962256072996693952176176),(122,127005405601934),(123,13577312604388663763017),(124,3959873568),(126,1121528814138802381),(128,563012080190840849),(129,7627097171416228316218063256559649),(130,122059750981767),(131,66526963794000),(133,1135043460572577885),(134,9335043359739870445593),(136,9187586552975295111183),(141,1116992772810154000),(147,1823990286959992838),(148,103912170848283),(152,1008906378532053024),(153,7718240311),(154,4611978784842451255321),(155,15503515783),(156,102265050890273),(157,1747451637511462984),(158,467996951341241270804879163528),(159,168798831366707085937167541117200558858274),(160,1013431976445845649),(161,614090801749853808867406446618),(162,1058470172212813999),(163,131948912320545),(164,1139513522344140947),(165,2515318406800869481699318296150048),(166,1139547610761887858),(167,544988887132012576),(168,190223229730842),(175,1116995523670524024),(176,1824024376250146892),(178,1013429225384730678),(179,1823976541990764550),(181,794649),(183,1585329197751664657),(185,6899911046515263742099),(186,1053964371884335246),(187,12766038689804729327642),(188,1008889883777048600),(194,1135043460572610649),(198,199018853261347),(199,1819509228529090594),(202,161631833481222),(203,161635054706694),(207,123157584338977),(208,126039593055921988656660539),(211,1288161447306788976),(212,12550856839),(213,1139547611097522392),(214,4612208495364301062176),(217,4243210557443784572950),(220,113652235457531251960594505),(221,1585333595798110240),(222,67404366244613519273361434),(223,12987052816778656350240),(227,3689610052110553276426),(228,1819512526527094794),(231,9335106470618532085968),(232,132506252042379),(233,8670987639222433071242),(234,369335855334293518),(235,9335137998013873062076),(239,1112523810350194843),(240,9187564039927510597789),(242,3166841946426044148029137236295895989476368410),(245,1841990940500246534),(248,1116995523670302840),(250,136903694704823),(251,792729752825872427),(254,93700901614100699509350450),(259,33853612532238480413310992),(263,16174882961),(264,1515690),(269,16616668450029234759036336881050664966),(273,11289668611578937106450),(274,10552596058890377289760),(275,34456525915544701768908806),(276,76171477301774759091503164),(277,102816619585650),(278,8855274910680901091346),(279,102816350888050),(280,1558308694733742091),(281,100067571810419),(282,29079742750146929419105613692732178458),(285,702645112874147868),(288,33853944816841031007215650),(290,15503966322),(296,846785747436581176239911788595),(297,11806461178467179749408),(301,15033630753),(302,5503500310),(303,1117015858259427360),(304,1085491220154237070),(305,1139534414273028249),(306,15090724700481686454282),(310,10402324512),(321,123707273224246),(322,14462787817083278622744),(323,297135834935421606908995584024),(325,1292599620019126304),(332,136904701575321),(334,1414199006833631282),(341,1108009767241400434),(345,11585073224685896048666),(352,235859404849174),(355,10201727009),(361,299616249814161659403402756128),(362,63228496027733),(363,9150666010240803037212),(364,307039355139028688265558638620),(366,846779544820039794),(367,20771621605576233774097302412956287008),(371,1400686012351053880),(373,3758546994),(374,35738154893360),(375,1441187618913452064),(376,1108009767442727026),(377,1441253589946597408),(378,102815814008966),(379,9076815983553195098226),(380,13355384887),(381,132506654728334),(383,2147663886),(384,1805998431794724936),(385,16711925874),(386,6287836686233079832536956499279882),(392,1468229558448218118),(400,8855491060922825105507),(402,500916249596007452945182747866694723174472),(404,132506990485703),(405,123709823385745),(406,3691249690),(407,1392782),(408,1787984033285242952),(409,1116992771199336474),(410,1824012830304206920),(411,1747451636638908488),(412,188024206442518),(416,1486246156249423882),(420,138550948626493),(425,76469022621574281231269920),(426,1116992773347090489),(428,53332219764758),(429,563013179299782682),(430,1837523629186318408),(432,1769969634775760968),(433,1139543212715114672),(434,1751918947952836614),(435,1769933346462318598),(436,63140865398124028221031242144504447048),(437,36272091640008665385730100),(440,222653386547206),(441,132506655146159),(443,1121530463808970968),(447,37783396502006285545832482),(452,7626493056676983223126425174900808),(454,299613227610234533879222730786),(456,20771641853318679663110293528640749585),(458,30226687643574785622474768),(460,11141234731),(462,7626495532557135621407211329585186),(463,1013409982253522998),(469,594266229594006014790428229686),(470,842266599142613106),(471,188024206590022),(473,4612203982966097403930),(475,2398324453952643661847),(478,12619041183124620509256),(484,5503500343),(485,792358098593123057195991621664),(489,126450683093025),(492,14942425704640249831496),(494,157232310468633),(495,15053106169082507141192),(496,62126769504273),(497,8486020246692380016682),(498,842273747042017394),(499,1751930493898776586),(500,8634112177563386011744),(501,8634112118189757825074),(502,1751932692922064902),(503,9187586552974690951310),(504,563012083009683516),(505,73752592536779443454320793),(516,63140865388219903370051416335550390344),(519,15052993577442018426905),(521,2535600816101810032318700593831970),(522,9150666053128802877545),(524,1058472918575865970),(526,2170465433734650055643345528766482),(527,68727597850722),(529,1837523630058840140),(532,108207716328559133046915136),(533,1013431976445870237),(535,1254459670602641915910),(537,170161124172583240076370522944585802842146),(556,1121528813870317752),(558,53332488445984),(559,886437612163849164542370693178),(562,52174531574135881825911143057186021425),(563,1085490118025142425),(564,16577388658),(565,16712130674),(569,1121531563521540263),(570,138553297805468),(576,1108019663919792242),(577,1396182409300860978),(578,9335137998014946836594),(579,34714767393886764328940354632340517085829843591202),(580,53171148233307038469600047121324777478),(581,20771641892937597656682705808196386848),(582,1445724207648178236),(584,1108019663920054386),(585,1108019662846050418),(593,123709554950301),(594,194621209362531),(595,194621209395299),(596,71031328720404924974973062),(598,15436898419),(599,15705333875),(601,33853797224871843798024226),(605,117578587760863920963895313),(606,309515236545922659105928355874),(609,842271545871089778),(611,74962034905765480810938520),(612,2398342472750273396758),(613,1112517215025447111),(614,846779544618713202),(615,135255433986225),(616,8191178623677325320289),(617,235852962398278),(618,11812552870),(626,188031051644983),(627,123709957578905),(628,108816532174566936611143718),(630,1085497268072218825),(631,235849204031520),(632,136904701649097),(633,1139513520599122034),(634,135804921208946),(635,6899883960038930513947),(637,8855274888140710928435),(638,114860719424487788795879453),(640,9335110970919087186035),(641,139104933027954),(645,15100747921),(648,139104664330354),(652,71335294326891244839903407),(662,33853944816841031007174690),(663,1139534414742790297),(664,123709823721632),(668,1693419987324829752),(669,1693419988130267224),(671,123709823844564),(673,1693419988130267192),(674,123709823385753),(676,1657386792527724592),(677,1657386792527921232),(678,6862837375895211745338),(679,1657386792527921200),(680,132506050494497),(681,1711436585126035516),(682,1657386792259289136),(683,1450129),(684,1892519),(685,1499303),(686,96722736381154319414001696),(691,66526963695648),(692,15033663521),(693,32989308600349),(694,1711436585663037500),(695,12765664867394949373978),(698,111834936590338228417347600),(700,132506252443864),(701,12550799499),(702,6863008513778348687386),(703,1666395091227172914),(704,1117028512710443123),(705,136905641074802),(706,623989486545600564960034553917),(707,130306356682952),(708,4612172457770182328380),(709,53332488683552),(710,76171477328791965319970930),(711,157239759552534),(712,14899667058),(720,13724918087124272185396),(721,13724936101522781667380),(722,13724936103172250435636),(723,842273746773524594),(724,11745329185),(725,3579082729849385910298),(726,8302007725051442626717),(727,936859786657513607),(728,5906153527),(729,9298276041112300175474),(730,9335133493865563725938),(733,66528238829624),(734,432),(736,420),(738,56221765744870032618553370),(739,132502963740817),(740,188024609194009),(741,792356585258722906247658962976),(742,424),(743,931043344219167655751412547668),(744,32438948806682),(745,74960116079530312219459616),(746,369333656042602522),(747,5111746613537520787886677141176338),(748,9335169523761758806131),(749,416),(750,247613398103517339262421909510),(751,846779546632380530),(752,1108009767711449202),(753,12550758539),(754,11806208973589042167833),(757,53332220182560),(758,4612203994514123972650),(759,132506654793873),(760,517972787932479526),(761,846779544618819698),(762,1139547610090455154),(763,9298276030114566692978),(764,30790016974870),(766,11437499272096421175318),(769,960679253881880512021227913248),(773,292766414593589277),(776,563016481593196636),(777,53332488618016),(778,9150593952644885774368),(781,842274297670320242),(782,76472675203001665288863776),(783,97311141593120),(784,1693419988129873945),(785,37783396411922745173442592),(787,1035949973643051142),(789,203417369329699),(790,1747451634491162658),(791,282280554242613596177798807570),(794,1842027226665943074),(795,3449143),(796,3481969),(797,3514655),(798,3547451),(799,1098993770350174322),(800,517946396499173398),(802,71031291808897980798419078),(804,139104395993248),(805,30226207992195121533763590),(806,1112491370192781335),(807,1116994974383554617),(808,307042076882518954942866489378),(809,32989308665882),(810,3514653),(811,1630361895557537869),(812,3383583),(815,63225878478903),(817,190221686227003),(818,1769969632628015138),(819,32989308600346),(820,1805998429646979106),(822,16711950450),(823,1441187618913443865),(824,3186983),(827,190223229878298),(828,35738154827808),(829,3911160132179417456650),(830,32439284269081),(832,3186995),(836,1108009765093654642),(837,3039543),(838,4612122911575667638294),(840,3547447),(841,1040455771220271219),(842,2629947),(843,3416379),(844,4280162572047072288794),(846,276899572657911084732245871725231149004965029429477410),(847,517972787932512298),(848,170161124192880507379636556270046649131042),(849,15637807274),(851,126458870415393),(853,1121525515335098482),(854,1053944579668435079),(855,3547457),(856,3187015),(857,132502896590993),(858,3252597),(860,837769589873180686),(863,3285329),(865,206716307021912),(866,3187019),(867,32039338462675541940101126),(870,3285353),(871,53331481591834),(872,128655344197767),(874,15975722638823687389209),(875,188022394601527),(877,106394622792065170368888849),(878,6174687258),(879,1562815598869045303),(880,1657439569421631592),(881,3514715),(886,4243188036700492529686),(889,414376250661453846),(890,1135039063265132731),(891,68725986951200),(892,68725987016736),(894,63779392733266),(895,16711925943),(898,66527433523256),(899,428),(900,931005871798895159290219675704),(901,70730646958599258543751206),(904,7785570354),(908,3416427),(909,132506990280849),(910,11806974655895244832800),(911,1693472765024043112),(912,8295815047059457006203898740097056),(915,9003029044094077157490),(917,76473561160201786157785202),(918,517946946456313882),(919,9150638968851158327395),(920,76171182108771461058199608),(921,1085491220153868441),(922,554652753943625920310383083656),(923,3449203),(924,124257364795506),(927,3959685134),(933,3959685142),(934,1585335794821431328),(936,1058472371169132749),(937,157233854021661),(939,1053964372555694278),(940,7627097171416228316220263823319101),(942,579425459811377948705126555745),(943,15772434571),(944,96723215973969593341706272),(945,157233854021658),(946,53330676514872),(947,37783396497502685851615297),(948,13872496542763753201752),(950,139103322177696),(951,6936818045460960821362),(952,76473745654670720235151568),(953,157234122457113),(956,1187983),(963,96720965439677298989531168),(968,563013732679901244),(972,1414166021082071069),(978,1072108970797933207916078432278),(992,8539503546210894024999371931050022),(995,102265051119690),(1006,16174596241),(1007,6973711533054597242934),(1008,7718273050),(1011,6936818045462168944774),(1013,11806479223652350337056),(1014,131953946189936),(1015,35737886392352),(1016,16174735530),(1017,114859759342597481028821024),(1026,1441187618846343197),(1030,130872677081342682534772758),(1036,517946396431958042),(1050,18943791099827918869356493720864964640),(1051,11806208973589243494429),(1058,1058473471284396146),(1064,7870367244415686452791706793541649),(1067,2147721230),(1069,58830449360938),(1073,1585333595798208544),(1076,1745010702),(1079,13651644583309428129842),(1080,9335106467319661658226),(1083,139103053250593),(1085,196819561537571),(1086,4464621025926280831008),(1087,1053964372085424266),(1088,1657386792527667271),(1090,2629919),(1092,9150621011627119288416),(1093,101716570980494),(1095,1085496167956611270),(1096,157234122457110),(1097,86447346525242053827764246),(1098,1058467971981254798),(1099,14020088509751536082989),(1102,596758433233301074223644999712),(1104,123157785346075),(1105,123709890822301),(1106,3579064711049474424846),(1107,626470204061668936626499461265),(1108,9334894770645156020338),(1109,12987016787981636993041),(1113,508942496047562769),(1115,35738154893344),(1116,15636627478),(1118,1532043),(1120,139104396075216),(1121,3481959),(1122,9334894775594703364210),(1123,1058448729051619442),(1124,64475265903537215234865257122017591328),(1125,544999334170386520),(1126,129758144512187),(1127,12987016787981905428497),(1128,157240565883023),(1130,14228791441),(1131,3547423),(1132,1058448728514674830),(1133,2250768520160596983833),(1135,34458075451054643992690706),(1136,846779542068420700),(1137,1080949679992873053),(1138,74353550105781809829077006),(1139,96723216208173269390852128),(1140,1139527816330846322),(1141,157234122645536),(1142,1288082824104468535),(1143,1080966175620202557),(1144,37783101264017565820608544),(1146,157234122457102),(1147,24831221861),(1148,15033565217),(1149,369335855334293526),(1150,1020099166546597742856454406176),(1151,7708107968795989421022639869624376),(1152,1013431975237787790),(1153,74957828291419568188260376),(1154,11437526296992653131814),(1155,71031291772857637833588850),(1156,725165861937872960),(1158,1121528814205984944),(1159,139103321661585),(1161,1139543212648317130),(1162,1080985963876327457),(1163,1139539363686391922),(1166,1139513522008596634),(1167,282280554353321082217820340242),(1169,9150404799259365212192),(1170,4966318099),(1171,1058448728514551943),(1172,13429788193594314203180),(1173,102814874558598),(1174,1441187618913386528),(1176,4243084435764906639386),(1177,1277985),(1178,413),(1179,4612231017209721741341),(1180,127005338452103),(1183,139103321718937),(1184,139103322218696),(1185,13872514559911175979064),(1188,7627097208897392872371151748735037),(1189,3449175),(1191,11812552846),(1192,3383639),(1194,100065961238662),(1196,1117015865104736310),(1198,3416445),(1199,1117015865104793657),(1200,517973337956999210),(1201,8301854576272678551606),(1203,1085490119098892455),(1204,108203325485551235583762470),(1206,1062978718233223343),(1207,122059078901775),(1208,131953878499355),(1209,2015457),(1210,3416411),(1216,7718240278),(1219,1108018014988058799),(1222,1040432130981970062),(1223,282280554095039643588458012690),(1225,1288070727261700107),(1226,8486340029205837258813),(1228,842269348726947979),(1231,13208413754460270542886),(1233,1116976278525190177),(1234,123155772080155),(1239,9076640358562769608851),(1241,1053967119858139311),(1242,1058470169864003740),(1243,10469515297),(1245,1053964371884097674),(1246,1135039612953886896),(1253,3416435),(1254,1117021357562339383),(1257,8633913992245169733770),(1258,9335137998013403193519),(1260,16174973137),(1262,129207784038539),(1264,1139543212648317098),(1266,6936831699055900621963643819474950),(1270,123155503382561),(1271,16712130787),(1272,111830102944390724457275474),(1273,3481963),(1274,11745443982),(1275,11585073225236054728730),(1276,1540282204549242902),(1277,1085489569477017735),(1278,1085463728873414798),(1280,562985691509030944),(1283,139104395854029),(1284,13356005721448724906026),(1286,14020088508102268911676),(1287,100617126535310),(1288,3449191),(1291,16175169744),(1293,136904298930380),(1294,124807925784691),(1297,1053968764360220736),(1299,136905708437720),(1300,15101231313),(1301,7342856270845887814182767992504394),(1309,129205167079578),(1313,1108013067185963183),(1317,563016481593032760),(1321,68725986967626),(1324,28723617905),(1325,1121532109519282346),(1326,13356005721448725102666),(1327,132506654728362),(1328,414371851607998486),(1330,123709622419609),(1332,9113376198725078556688),(1335,1288061931168702486),(1337,1558314197057093658),(1338,1139547611097555148),(1339,139103993348301),(1340,1112512817783898257),(1343,563016481593065532),(1344,1135043453593067613),(1345,9335137998015013798062),(1347,8855446081008154804368),(1348,136905574047960),(1349,13208332681418425622535),(1350,8892384612299746902192),(1351,28723388481),(1353,563012083009781840),(1354,96768768655505),(1364,9187586568370404130969),(1366,103366643761299),(1367,139103053611165),(1368,157232310493198),(1372,1040454121751257238),(1378,3514711),(1381,2398346971950310670350),(1382,15089999657227778498594),(1384,190223900885021),(1386,13208413754460270772294),(1389,1040432681274515591),(1390,122105197422659803399159842),(1393,170428060852274),(1395,8892344075504718160017),(1396,1013431975707648145),(1402,1040432681274695830),(1407,157239759601690),(1410,1666395641519497271),(1413,129204025663563),(1416,11437499272096421175334),(1418,16711999710),(1419,414376247842521110),(1421,1035949974046179467),(1423,8634112176470116368584),(1424,123709823844512),(1426,1139544860908806301),(1428,12550791307),(1429,5131994359914411224210022936608790),(1430,129205167054993),(1431,846779545692635279),(1432,15503966391),(1434,563013732679901276),(1436,86447494099214436525146126),(1438,122055320805451),(1440,8744815151213257777294),(1441,76473745650166570851860680),(1443,139104932864160),(1445,37480832969660159670714402),(1446,136354476007629),(1450,190221686292539),(1451,203417436708962),(1457,1053944579198672935),(1459,1630361895557636173),(1462,16711950519),(1464,544997684231733304),(1467,1392779),(1468,13577366650333038387277),(1473,132506923581645),(1474,128108541304966),(1475,136903761952921),(1476,126458401448070),(1478,4612203985714809143318),(1480,1121520013012082833),(1481,136904298438801),(1484,11806479192865622130720),(1485,11806479192865622065184),(1486,517964538642169878),(1488,129207784546474),(1489,15772115115),(1491,74961887318280646809100352),(1496,13872496542763753201761),(1499,13577366650333239771216),(1500,1040432681274704047),(1502,1035949974650224842),(1506,128649974784033),(1507,32040223946946570214768650),(1509,921139219441970303187357958226),(1513,1042415336883305605417190965270),(1514,138548934877277),(1515,1171591),(1516,123616834470152191827386402),(1517,157233854021646),(1519,1612416773058781282),(1523,11438305440069220491314),(1526,1139543212648243404),(1528,10470162465),(1529,9298244509318241714379),(1530,122059079401547),(1532,1139543212648366256),(1533,1135007168165814326),(1534,8634112154473641828406),(1535,1139544862251368636),(1537,9113745542284175786150),(1539,1013431976714305625),(1540,11745239175),(1546,13577348635934797389872),(1549,139104060145757),(1550,999913480042963089),(1551,123708615549073),(1553,1116994972370542650),(1554,1116992773347287094),(1555,136354475475033),(1561,15637799054),(1562,1135044011470176432),(1563,9076843042536300937305),(1564,96218677297298),(1568,188029843685398),(1570,11812593799),(1572,1053944579198673062),(1575,1396146674501820431),(1576,67103057730440979448217626),(1577,9298276032309361516649),(1578,215507903242246),(1581,11812520071),(1583,85772310077578),(1585,128657893703713),(1591,3689623566208507142154),(1593,914334090999971996),(1594,544997684231471129),(1599,1540297600731914262),(1602,30225137972937062495830022),(1603,1040432681274720431),(1604,132506722246832),(1605,10470228001),(1607,9150422813657874776121),(1608,1004403333962866838),(1611,544988887400448032),(1613,1288131758478589966),(1614,12215058455),(1617,28455182449),(1618,170428060852262),(1624,1035911484024561697),(1625,544971292731113504),(1626,1117027412326547608),(1629,85772108046369),(1633,9076635854963142344819),(1635,1058442681200550027),(1637,12987070839973862440977),(1642,136354475212833),(1643,9187586568371209437337),(1645,139103993176234),(1648,1013431972486389905),(1650,1117024661197946937),(1656,96718677800160054364004384),(1657,139100838273117),(1661,8670879544034477555811),(1662,921139219441970303187357696050),(1663,1328616869145706530),(1665,1121528813467541680),(1669,13872496542763753201720),(1673,9187491980683266064544),(1678,1139543212648169648),(1679,32040223946949318993838090),(1680,1053944579668443311),(1681,1139544861982818365),(1683,12282355857),(1684,13429788193594314154028),(1688,111834013960417611940257874),(1691,126456051843095),(1692,1134960438317416480),(1693,9150404801458388541468),(1697,11812520078),(1698,3288653839),(1699,1288061932712230941),(1700,114362766442567),(1701,252231819058216986),(1704,9150643506538129137728),(1706,157239759790112),(1707,190223901155357),(1709,3911160132179753000970),(1713,9335137985368885264541),(1715,188029843955800),(1716,74962256289154079144673312),(1717,12483526683),(1720,2147696662),(1726,10470252679),(1730,102266795638811),(1731,1121528813333446809),(1732,9335174020214291906743),(1734,9298240005718076661856),(1737,68727195050058),(1738,138548935098401),(1740,1666395090622832695),(1741,72539681625894416395173932),(1742,132502896361607),(1745,85768417288256),(1746,9335174030110903509197),(1747,190222692925451),(1748,1288061931168702478),(1750,10552672619530864033806),(1751,287),(1754,1134990677303369817),(1755,517962339618914326),(1756,1139543212648104124),(1757,138550948364315),(1758,1103448436743397464),(1760,15503589546),(1761,12282110094),(1762,1908878),(1764,837753100084912186),(1765,702645111263797276),(1766,136351656640535),(1768,96217066512522),(1769,111834493805477343605424178),(1771,702640713217318928),(1772,8634112156672665083962),(1773,67706560945638417969184794),(1776,842273747645841542),(1777,1117015865373171770),(1778,544999334170386529),(1781,131951059927073),(1784,544998783004926007),(1785,9335137998014946705584),(1786,1288131752304762912),(1789,1288131758478589974),(1790,190223229730875),(1800,129205167054990),(1801,15772115086),(1805,96217066496134),(1812,1134973634403524672),(1813,1040455772025577647),(1814,369333654096363534),(1815,129205234262170),(1816,1974449),(1819,11812519951),(1820,1121528813333348505),(1821,16712081616),(1822,4243016880121228558362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c20d1c9151051 0x205a2dcc653049a 0x19ea30bc9711c7a 0x13c2a94619808a) (w 0x1b41cb404f858a 0x4ec1b083650d92 0x18b2162c4490896 0x834414436186ca)) (q (w 0x18a60b8880a8c4b 0x1802318c171105d 0xb9412b450f8a1e 0x18062e086670c6e) (w 0x7aa319c44d0dd9 0x108c07480e50246 0x17ac17f81570896 0x190e383863b0c26))) (q (q (w 0x94a27dc4fb1005 0x792323c9f70d2a 0x184c3b286790caa 0x79608c8a8f0b16) (w 0x55a32ac047085d 0xedc6a2824f09ee 0x7ea127c7070c76 0x7d46c443b78412)) (q (w 0x1986092880a89ef 0x55a335c44d0c21 0x82447c467b9b5e 0xcc6e888f88cff) (w 0x1a562c9856c8d0f 0x203a16bc2d70f89 0x18c442446298c52 0x1ade092872c8c63)))) (q (q (q (w 0x190235dc1630f61 0xca320c72d05ca 0x1af60e086b38d66 0xd72364c9a31059) (w 0x23fc2a146cb8c6a 0x1c360b6811a8da7 0x1ab229bc5370299 0x78c2a947138352)) (q (w 0x152c2a7818f08fe 0x16745bc837f066a 0x41c2f4854a86ff 0x9d429d837f071e) (w 0x1c144ae87290e92 0x9d620685db126a 0x7aa0e4c1670391 0x47c6b8437f802a))) (q (q (w 0x4c00a85f088ff 0x124025885a8b3b 0x1c1610e82588093 0x1c44470821d0f29) (w 0x1cf446b88ea8e23 0x1c443c9473b960a 0x1cee030873a8e23 0xb6c58b81191b95)) (q (w 0x37240308711193a 0x13dc3c9879b0e76 0x1c461e08403184e 0x35c412e804306fd) (w 0x108c64e864308fe 0x1c44225847d08f6 0x1e6c3c7879d0782 0xdfe2018c2709ee))))) (q (q (q (q (w 0x1ac61b81af1115 0x183417f88b90066 0x164c1bf8502835f 0x289c3cd8db5184e) (w 0xdfe201860d184e 0x54c0d9859d0681 0x1e3c08f826503d6 0xcdc362804b0f36)) (q (w 0x18437b834b0846 0x294c20584050f3a 0x1e6c22687e10782 0xe41bf87070c76) (w 0x3740d74265984e 0x6be23b825b04ca 0x23a132c6610fc1 0x3743838ac5035e))) (q (q (w 0xd2e1a9858a8683 0x2caa1a9cd511041 0xdfe1e086ed088e 0x162a27bc2db0edd) (w 0xee431f4503889e 0x1d542e486210b26 0xa0411586d50db2 0x110406f81268457)) (q (w 0x168c1dd83db07fa 0x203a06fc247057e 0x63c3a280df0456 0x1b8c0f182470c6a) (w 0x16ec3f788b7158a 0x1f3c1a081af0e0e 0x20844238281107a 0x30ca06fc25b02d6)))) (q (q (q (w 0x49e68e8bf906ea 0xca115c2250065 0xb0406843758f0e 0x892068c60d0e0e) (w 0x896019855d110a 0x1fec13d80e101a1 0xd040d7816b108e 0x12a206fc47701be)) (q (w 0x4543ca82db0352 0x1b6446b81551122 0x1e9c1bf808f06aa 0x37c0d783590f1a) (w 0x5ae0d484f681c3 0x1cac12a859305cd 0x45448e82b10426 0x5ac3c9805100ca))) (q (q (w 0x3843a5879505b6 0x1e343cb87a70f3a 0x38606f81af06b2 0xadc13885df06a9) (w 0x1e541b288c90e3a 0xffc091811f002a 0x25740aa81591122 0x1bc435788d712a2)) (q (w 0x1d3437686fb0dde 0x6bc07087a9089a 0x37c3cb878f0f3a 0x9c42ad805481c3) (w 0x1abc1774055993a 0x6fc0eb86fb056e 0x14cc44e83870742 0x6bc02a808b0f46)))))) (q (q (q (q (q (w 0x15606f87970f4e 0x38402a86f90f51 0x1e5c0d7879b02f2 0x134a02ac47701be) (w 0x5e4070ca8f05a6 0x1e740d784770f36 0x37c3cb87a70f1e 0x17440e2836482d7)) (q (w 0x3a415d88df0c5a 0x49444881bd01ca 0x113c3c688c50f2a 0x9e41aa827f0c76) (w 0xd2c547858b04e2 0x1e9c3c7879d035e 0x5e43cd816b0f42 0x37c02a879708ee))) (q (q (w 0x126024815680ab 0x1543d481af0df1 0x11dc3cd405581be 0x17e202ac0df00aa) (w 0x11dc030416b80a2 0x330a02ac0df00aa 0x15206fc1a5004e 0x20720bcc3410072)) (q (w 0x64412b41bd8c66 0x1ac409d41d7901a 0x2b141d7831d077a 0x956383858b0bd6) (w 0x9520dec1bd101d 0x1843cd879d035e 0xd9212bc4b902f2 0xb0609d827b9b4e)))) (q (q (q (w 0xebc3b8830d0f42 0x252c223838700d2 0x39407487a912ea 0x176c2e0858b0bd6) (w 0x1e7402a89810df2 0xf04030879b0f1e 0x5e412b879f035e 0x48c4c9844484af)) (q (w 0x235c1c7813b06ca 0x17ac07280e912ea 0x26042ed85bd0b16 0x6bc1e082570f46) (w 0x1843cd878f0f3a 0x11dc02a803902f2 0x1864d7800a80ab 0x203403582711332))) (q (q (w 0x5e602a860d02b2 0x378c4cc8adb00c1 0x2034448806b04e2 0xcc0d2807302b2) (w 0x38aa030c60d00aa 0x2bd4698888b06f6 0x6941e0806101a6 0x62c5e940618066)) (q (w 0x384436084af06ce 0x378c18f80150622 0x97423f806b0086 0x3ac5ed876311d6) (w 0x12e4019806112b2 0x1c1c31d85c10b7a 0x1861e085db1396 0x257c4108c4f0fdd))))) (q (q (q (q (w 0x18ec5ed85bd0d22 0x1520d7c7fb0e0e 0x9540d742579572 0x95c2ed89cb11ee) (w 0x18425c898101a6 0x183414680de80c3 0x37e03080550066 0x65e0cb81670ce9)) (q (w 0x1b1c0ab42578026 0x1b8c31d86cf02a2 0xcf421f42d38e0e 0xa66201829885cf) (w 0x1fea030c06100aa 0x23dc4c080eb04aa 0x37c2ed89cb00c2 0xb8c23240618972))) (q (q (w 0x1fda188c5fd01bf 0x10340b886d700e6 0x236425784da863b 0x9746f181910616) (w 0x3ac36b8ca50bfa 0xc74693809712be 0x1c1c562860d19aa 0xcc03d85bd0d22)) (q (w 0x1841e088f900aa 0x18a445085d0863b 0x5c401381c10426 0x1cc0d2898d190e) (w 0x9e02a8033051a 0x9c04b82990dad 0x1ec3838ac5063a 0xf0447c80550066)))) (q (q (q (w 0xb9c211402780c2 0xa24661406188fa 0x6f204bc0550c1a 0x193c3fa80eb06fe) (w 0x6f66f1881b1016 0x36da14cc94b011d 0x259c5a042e781d6 0xea43ee871b13fa)) (q (w 0xc76019807b041a 0x15204bc199012d 0x3ac382419988ce 0xd5671c80548683) (w 0x23021acc1990065 0x9c256891306da 0x6140758b8c86cf 0x2fec2d5436d92b2))) (q (q (w 0xf041b6812505ce 0xd541b38359037a 0xd5601384ad1706 0xd54098c131101d) (w 0x12b4019814506b2 0x51404b4355804e 0xd9e07c895886b3 0x39407487c905a5)) (q (w 0xd9c0928db701d6 0x12b41ac84ff037a 0x233a1b6c033004e 0xdfe1b2842f0276) (w 0xbfc18f830f0246 0x10044c08d7108fe 0x1c1c07586ef158a 0x20443e587f5126a))))))) (q (q (q (q (q (q (w 0xe861e088171026 0x183414781110e7d 0x62088c03300aa 0xe84088840305ce) (w 0x9c256835506b2 0xd64098836d0066 0x5140198027095a 0x44601384ad0066)) (q (w 0x4c607280e906c9 0x108c07280e903d5 0xa3e12a81b30d9e 0x57a04bc0970065) (w 0x361c0e5c00b0396 0x32440778403081a 0x3244069898100aa 0xd5602a80330e26))) (q (q (w 0xcc06980f102f1 0xcc648817980aa 0x2a423f435980aa 0x369c37e823d0006) (w 0x17c418783c10afe 0x1b8c4e583590322 0x1c1c2ed85bd0c76 0x1f3c420883f07d2)) (q (w 0x25c14883551042 0xd5608880270492 0x20b205cc20b0171 0x10340de895911da) (w 0x1c1c31d84031b0e 0x2e20dec35500aa 0xcc0de85eb070e 0x272c6cc41bd8222)))) (q (q (q (w 0x203c3fd83e90bb6 0xd540888027037a 0x1f4469b81b2837b 0x1a7c19e833686b3) (w 0x7042ce847f06ca 0x3ac5ed83c11b4e 0x25640af88650fb2 0x23dc38386e30c76)) (q (w 0x361c1b6c5db1396 0xef620180550066 0xff620684050816 0x3943e482c11001) (w 0xfe43718ac50dae 0x162c1d7830d061e 0xd641fe82c19302 0x2b140de835511ee))) (q (q (w 0x9c2ed89cb0e0e 0xf5c1de43fd8222 0x1bf412885c3063e 0xf042bf81af0dae) (w 0x210441f87fb07d2 0x176c56289cb07fa 0x6f41aa81110e0e 0x3a413d41bd804e)) (q (w 0xf0422e813b01ca 0x378c01288650fb2 0x72a012c40b081a 0x2604201840d03ea) (w 0x1c4c64880d301de 0x44404b80550066 0x9ac13883e0812f 0x369c0698213085e))))) (q (q (q (q (w 0x15fc07280e90e7e 0x183440783c10e96 0x176c4e587070dc6 0x5e413741cb8f9e) (w 0xa3423941798c1a 0x5e40c8870b1112 0x15fc37e82130b26 0x210c1f481cb0782)) (q (w 0x25c4108841107e 0x18ec2de80550c1a 0x6f42ed89cb0e0e 0x374a04bc111004e) (w 0x5e62ed89cb09f6 0x200441388ed1029 0x369c3e481308397 0x366422e874b0276))) (q (q (w 0x128447b83c10742 0x1b8c31d81cb06b2 0x25c2ed89cb0e0e 0x4c60138111037a) (w 0x4c4205838f0bd5 0x44401381bd02f2 0x36644074131812e 0x272c09887fb07d2)) (q (w 0x25c08880270bb6 0x5e61b2870e8263 0x18345ed806b07dd 0x6f6383863b00aa) (w 0x2d5a0e5c4031511 0x6f45fe81cb0b26 0x176c4e5803306da 0x1034202840b0806)))) (q (q (q (w 0x25c08883590262 0x23dc1ac82c1004e 0x176c4e58707158a 0x44604b8111004e) (w 0xf040d784e50379 0x2b1404b81110ff6 0x76204bc0330e0e 0x27f41d480630012)) (q (w 0x349c47c400980aa 0x44604b80638066 0x33466a840d0dad 0x23541a18d488263) (w 0x100c2138b87075e 0x2c142c98a88837b 0x72c0a286288397 0x1ec1e08131037a))) (q (q (w 0x12b402a803311f2 0x2b1404b8111019a 0x9c2ed89cb0e0e 0x369c0f580608263) (w 0x87c128830f0dae 0x23dc1e0857f0316 0x2f1408880cd07a6 0x1b8c56280970262)) (q (w 0x9c2ed89cb0e0e 0x18a4450809a80c3 0x1844108111019a 0x25c47c803300f6) (w 0xcf45b3843e8137 0x87c1b283d7066e 0xfa42bf8da70dfa 0xc3c04d8b2d1082)))))) (q (q (q (q (q (w 0x23c1e0825d061a 0x33401988f901d6 0x20f43e780970222 0x1b8c5628061107e) (w 0x176c4e587190e0e 0x3242013c477004e 0x37c5cc406181a6 0x1a5c49a86a51402)) (q (w 0x23ac40e40978bb6 0x355c3d7409b9012 0xa0c3d741118506 0xafc49b86470263) (w 0x6f62ca86988317 0x361414782310e7d 0x1c1c37187fb0fea 0xf042ed89cb0c56))) (q (q (w 0x1d8c0d988a08397 0x23dc31581cb01d6 0x1c1c2ed863b1396 0xa2404941b38782) (w 0x15342b3409380aa 0x22c1388bb90412 0x203c40d8de30052 0x2242039c03300e6)) (q (w 0x24c0398ab901a6 0x1c1c31d80550066 0x52a039c0270072 0x206c6f180290df2) (w 0x9c40788131022 0x1843a540298066 0x15401981990052 0x9c01c402980e6)))) (q (q (q (w 0x3ac06840298052 0x1fd440d864f1bc6 0x9e42644061804e 0xf41c789e480e7) (w 0x21144e988030616 0x30cc0ce82fb09b2 0x1f243fe80270c1a 0x2b144ac8807037e)) (q (w 0x1ac07580e90dde 0x6bc49a87070d9e 0x184092873f0e96 0x1a440eb40618066) (w 0x34615f81a08127 0x239415f806b0469 0x9c30688730216 0x26a085c1250066))) (q (q (w 0x1bec37888d701a2 0x192068c0270c1a 0x2154032c0eb04f2 0x23aa0ccc74d1012) (w 0x1fdc416844d0516 0xdec4c341bf905e 0x196a0e5c60d05f6 0x61447682bf0342)) (q (w 0x686013860d12b2 0x3440d081990215 0x3460df8125004e 0x218a030c02900c1) (w 0x1b6437d86d70872 0x378c07580bd0126 0x202c408881b0c9e 0xcc013880f0fea))))) (q (q (q (q (w 0x1c9c28889d88127 0x82c09389b30172 0x52c40340b9804e 0x3e405ec7ff0ffa) (w 0x179c05c83670286 0x184013803301a2 0x6bc0148093024a 0xafc16f40298052)) (q (w 0x9c01c802880c3 0xcc10480f48053 0x24e01488f90ef2 0x26019831d0011) (w 0x1f3441184df04e9 0x1f0205cc171028e 0xbb42e088691a8a 0x257c42182bf1112))) (q (q (w 0x9c30680b91042 0x1a9c06680eb19aa 0x11bc28787268173 0x9c007809d0a22) (w 0x1de4019820903f2 0x20a2068c05511f2 0x164c3a488211762 0x12ac39389350c02)) (q (w 0x7ec0e0819101a2 0x2e4318820903f2 0x3ac04986a70012 0xcc66a8063019a) (w 0x1de4013800f02ba 0xa4314812511f2 0x386a004c0270072 0x186c2d3888b01de)))) (q (q (q (w 0x9c02a81a50352 0x235c3a987c28053 0x162c2de8959081a 0x2e60e580328127) (w 0x3460198779076d 0x238c23d88ab1bad 0x24d430a80930dde 0x2e401980090052)) (q (w 0x6740688027001e 0x133c62240f58066 0x322085c60d062e 0x23e408588a90132) (w 0x2e420c819d01a2 0xcc013802901ea 0x26601380390012 0x9c39c88c70955))) (q (q (w 0x3042fd84928173 0x241c261896d05c2 0x1fc1bc8b2f0016 0x183425581cd1c22) (w 0x16ca060cb29004e 0x12044ec8a170bf6 0x2c11785f305e2 0x2ca4306820b188a)) (q (w 0x2a1c2d740c9804e 0x2d342f08431068e 0x7c24880b70226 0xdc0da81830e6a) (w 0x2c622807f1812 0x9c00481450c1a 0x2f200fc0550066 0x238c2f383b90dae)))))))) (q (q (q (q (q (q (q (w 0x16cc1558ac508f6 0x8bc38386150126 0x30417b80c9003e 0x183400780b91652) (w 0x2640048033004e 0x241a00fc0270072 0x12ac708807f1256 0x1b6c6798548806f)) (q (w 0x1bbc394811b0726 0x164c49a80f31ad2 0xa8c05881ff17fe 0x1fc604820b13ea) (w 0x1a24343800b188a 0xdc0a280390c1a 0x26400f80b91652 0x24e01980270012))) (q (q (w 0x1c11788a90b65 0xe459480370126 0x26400f80270c1a 0x1d4a003c0330012) (w 0xa43fd87b71b5e 0x1c01985a90012 0x106445480ce803f 0xe40e5810b108e)) (q (w 0x240198029003e 0x6ba00fc027000e 0xcc2d480390172 0x1c00f80270012) (w 0x84c178809c8053 0xdc07585f9035e 0x2e44af8b290ff6 0x183400f80290072)))) (q (q (q (w 0x2402a8033004e 0x1844014007800e 0x1ff43e487f51002 0x1a8421940098fee) (w 0x9e67f8be6803f 0x214a003c477000d 0x1c2c840298d86 0x34c03580a2806f)) (q (w 0x1c1c31d8d7102ae 0x1560038b308073 0x24e0758c7f0f29 0x12ca04cc0eb1bf5) (w 0x292c2a182cf0842 0x1f2c3ca8c8f116e 0x206c2ca89350e92 0x28e07587f6813b))) (q (q (w 0x201c43982bf13ed 0x1c12240b1905a 0x13b44a08494816f 0x2e602d83a517da) (w 0x382060c0390065 0x243c3be40c99bc6 0x14cc05c81b2819f 0x2e600380550972)) (q (w 0x6ca068c1c50435 0x16c3ab40e18972 0x73c201816505f2 0x15405c80e1074a) (w 0x378c37c40b9800e 0xe40928dbb1142 0x272079c0b90066 0x36ec273881b0fd6))))) (q (q (q (q (w 0xe40468d6b024a 0x16f435785410972 0x2e40798033000e 0x193c525881c8073) (w 0x139c611409d9036 0x2b4436b88eb0f62 0x6cc1e0809b0222 0x1c1c4ba863b158a)) (q (w 0x12e405c80390bb6 0x359c1be4039800e 0x197419d83871296 0x49447a81d5114a) (w 0x183a05cc0070782 0x1ccc6fd40f3800e 0xa6432c8de31846 0xf2c07586a50d52))) (q (q (w 0x1c405881b0fea 0x87413c8dda81eb 0xe0a085c959081a 0x2b72088c00718a2) (w 0xd940b388510576 0x1bec03686af0227 0xe1c1d481bb0ef6 0x3a405c806b0222)) (q (w 0x1fec3fe87c901ca 0x49408582e71b6e 0x13bc34d40b98782 0x2c609288070162) (w 0x1b40378239044d 0x22dc17f8d710bf2 0x1c01c824480df 0x212403288088073)))) (q (q (q (w 0x1964398855030a 0x1c01c85ef0aa1 0x1f9419d8c1c8217 0x335445086df02a2) (w 0xea40ae86490c52 0x5c408580cd0aa2 0x6f208dc0070072 0x335431888a1057e)) (q (w 0x37c2093c1710c52 0x12643648795088e 0x5a408d81270a16 0x3342a883a902ba) (w 0x46e00380390216 0xdf4035830b1c59 0x1b7c0a8833b0702 0x46c330880b105a))) (q (q (w 0x3ac2a883a90782 0x1c01c810b019a 0x42e10685c68073 0x24a01cc039016d) (w 0x5840c74093921e 0x200c67286168237 0xe601c8055024f 0x50e102839311f9)) (q (w 0x1ec25785131319 0x203a0a2cc1f0d26 0x22e40d864f0116 0x248a070c05501c1) (w 0x81430587c309ce 0x352a0b2c0071036 0x5943c4890f00a2 0x201c0588125043a)))))) (q (q (q (q (q (w 0x5f419540b19036 0x17543798d6b088e 0xcec18583c101d6 0xe9c03d8c1f0706) (w 0x193c01983e10efa 0x15407080390fea 0xe7c3d74165800e 0x174c46b82bd11d6)) (q (w 0x243c40441998b7a 0x4442ea818b184a 0x1ec480830b0782 0x4940cc83a70066) (w 0x15401c80b102ca 0x190201cc00701c2 0x11c1b240b181d6 0x9740ad86e7002a))) (q (q (w 0x15dc06984630442 0x127c698841f05aa 0x18ac2de88d70d26 0x1c1c3718445069a) (w 0xcc09287e10782 0x58c0b885db1396 0xe12070ccd50c52 0xcec562807b1882)) (q (w 0x17f4222868f0066 0x3344af80eb0dbe 0x23e445083c101c2 0xe40b8862919aa) (w 0x139c16340e1800e 0x24cc019814502cb 0x516003803901c2 0x62e3be850b0f29)))) (q (q (q (w 0x24fc2fe868b0ae9 0x8740ae82c70e1a 0xc4c2d64199819a 0x1ec08883830806) (w 0x4940198199074e 0x33407589b70316 0x5b40ae83c1028a 0x1c070803902d2)) (q (w 0x1d2c06080a28073 0x232060c80b0cc2 0x10344c0408d8072 0xd6c41740e19042) (w 0x38460f82c7127e 0x1b7c0a880330676 0x57404680cd01d6 0x1984405882d0182))) (q (q (w 0x1e5201cc0b70072 0x68a046c77d19c2 0x33843c440c1800e 0x11b419540e18d92) (w 0x280465988088223 0x66607584c8828b 0x18720cec90f0eed 0x3ac03941a19846)) (q (w 0x3344af865e80e7 0x70c14d41a38c52 0x42e0858032834b 0x45c15e85b91009) (w 0x10720d7c9350d4a 0x1ff43e482370152 0x45c0d7879914de 0x18ec1a488b71a76))))) (q (q (q (q (w 0x6ce2de863d0e0e 0x6d64058d470f65 0x6f602180ad085d 0x574273832b058d) (w 0xaf42b541bf800e 0x403f8d9c838b 0x203c40d84ad1506 0x1fe01c80f5000e)) (q (w 0x7fc0f682f304cd 0x34c1508a0f0426 0x23ec357863d00d6 0x37f41e086e503aa) (w 0x2a0c4f081c1024a 0x3d625689130676 0x2e607a80b9100d 0x27840e081251261))) (q (q (w 0x2e425689130676 0x203fc03900fe 0x1c40d80b98da2 0x193c6f1834a81eb) (w 0x206c40780f581ea 0x8a0e5c07f0072 0x4442d8505124a 0x17aa011c74b0e7e)) (q (w 0xcec1c08387004a 0x18ec37187190046 0x12842ed86cf00d6 0x2194092873f0e0e) (w 0x150401c885310ba 0xe405c8025800e 0x1c0e5807f0bce 0x198c1ab80228173)))) (q (q (q (w 0x19c419b41cd8a0a 0x17c425f84e3032a 0xe144ec830b079a 0x73419d833d0702) (w 0x1ac0088a110e32 0x1d2c2e085db0dc6 0x211c41f87070e7e 0x15041f48841107a)) (q (w 0x10dc4f841cf800e 0xc2c64b814f097e 0xcec1c08385070e 0x284439b87190046) (w 0x1ac2e085db0d9e 0x36144008bfd0d72 0x73c01280b90ffe 0x1fc2a085e70072))) (q (q (w 0xca011c0070396 0x2e640c806b03ee 0x1fc2f380730049 0x342012c1cb0046) (w 0x20642ce80738386 0x1f3c41e883f0e7e 0x8c01288a11082 0x8e0e5807f0072)) (q (w 0x1d72012c21d0905 0x2044064407f800e 0x326407881b0f96 0x1c2420b8597027d) (w 0x193c0458cb304a6 0x394169408b8fea 0x49439f80d18022 0x1c1c31d87d91126))))))) (q (q (q (q (q (q (w 0x41419d8dfc827f 0x1b8c0008567070e 0x1d2a0a7c0070e0e 0x1f246c2873f01a2) (w 0x49405c815681a3 0x32cc48281ff0322 0x4fc0a780d1043a 0x170431b87070c76)) (q (w 0xd3436340b98072 0x443f08dfd01ca 0x1f3c39f874b01a3 0x1c1c37180b91142) (w 0x17a05cc0c909fe 0xe401180b90da2 0x22c40b405f800e 0x1a9440887cb1036))) (q (q (w 0x2062045c9350e92 0x49439f80e700e6 0x1f644328893100e 0x1ce383863b10a6) (w 0xf419d8925085d 0x1c03589bb070a 0x2b542ce803d8616 0x1ffc3e48bfd0d72)) (q (w 0x50c2e08a111002 0x179c0458073024e 0xe405c893500be 0x1cc093887d0046) (w 0x2e42f3805f0116 0x17202fc0390046 0x1ac0c88033000e 0x2b5439f89690616)))) (q (q (q (w 0x203c423883f1086 0x284402f83e91082 0xe401180b90b82 0x176120856c8047) (w 0x21cc54081250765 0x106c204405f857e 0x113437b86f9082e 0x18b2039c9350eb6)) (q (w 0x121c2a1408b87da 0x1d243ad84170836 0x165449a88cb0e52 0x205c40e881309be) (w 0x32640887cb1036 0xe5a093c44d11e1 0x184430985250722 0x1a0435f83d90c06))) (q (q (w 0x184a09fc6830d0a 0x12f420b838d0cae 0x94c04e8543059e 0x4fc111824904f2) (w 0x1fac0dc8573015e 0x1d2450887370e32 0x17042ed85410d5e 0x16f42ca86fd126a)) (q (w 0x20744098dd90192 0x20443e5881b102a 0x32603f8032813b 0x1a4406480251011) (w 0x2e404e88730b7a 0x141a012c0390046 0x9209fc1c30a4e 0x8c05c809d00be))))) (q (q (q (q (w 0x9fc02e405f8072 0x188c45b875b08b6 0x1f4c15f89351402 0x1c2688c4880bb) (w 0x53e50081ff0066 0x1ff43e481b90d95 0x9fc44b8bfd0ffe 0x284422d845704f2)) (q (w 0x22dc02e87490eb6 0xafc49a85c10c46 0x9402f814f0b2a 0x8c05c809d0a82) (w 0x3c401840258072 0xa043d48079006a 0x21cc00081850a72 0x19a018c00718a6))) (q (q (w 0xc2c018880904f2 0x25a456a878b0322 0x21b42508c530286 0x1d2442f887310ce) (w 0xc62e08a11126a 0x1c8428f80f707bd 0x2174432886b141a 0x1d6c39488530fb2)) (q (w 0x1f4c2454035926a 0x12840dc405d90c2 0x17405288591b36 0x15b422d845703ce) (w 0xd42ca87eb0c46 0x284401882bf1402 0x170435287490eb6 0xe404e8025126a)))) (q (q (q (w 0x1b2a012c0b90046 0x6e444b8b6707a2 0x284438c8a7f0fd6 0x1bf435287490eb6) (w 0x24d42e085db057e 0x211c41f88490b2a 0x210440787cf107a 0x8c05c802507d2)) (q (w 0x11b42bc40238072 0x7045f681c50f86 0x9625689e100b6 0xa4c2838d2910b5) (w 0x18d4392874519fa 0x170439b82b90576 0x864092841c8063 0x1f6442985730442))) (q (q (w 0x141a01ac5c10e6e 0x13a202dc1c303ce 0x18d4019871716c6 0x7fc01a824300b6) (w 0x1f6442980310cf2 0x217443284a10a82 0x21cc01285c11422 0xc445b40359036)) (q (w 0x1c6401a805d8942 0x150401288650bb6 0x21743ec88530046 0x96439881b0072) (w 0x1e9c3c480dd0975 0x1264297862d02fa 0x181c28e8549070e 0xaec17187c308da)))))) (q (q (q (q (q (w 0x214c15b82bd0572 0xd6003881b0fb2 0x1e2448787730f4d 0x206c01a8679040a) (w 0x1c1c31d89350e52 0x18142988cb4806b 0x243c23680a702fa 0x20dc15b87890f86)) (q (w 0x206c01a88b707c2 0x59a01ac9350d4a 0x55c42d8011008e 0x88414a82931ae2) (w 0x18d40c7874519fa 0x1c1c31d82b90576 0x21aa02fc5c10e6e 0x8c4398025006a))) (q (q (w 0x1eec399879e804b 0xca41c14035800e 0x37cc6dc81ef0762 0x347203cc0070a66) (w 0xadc33c81ff074a 0x12b454189e100f2 0x55a03cc0230072 0x354244816700da)) (q (w 0x18b410384bb01b2 0x100c0a0409d831e 0x2743f740a58f16 0xaec39987a90502) (w 0x20742a083490572 0x24d435287db10aa 0x2e600387070c76 0x2ce40e280451ab5)))) (q (q (q (w 0xa043d487330f8a 0x2e445b867904fe 0x215440e87070c76 0x299408740dd800e) (w 0x13fc03c80dc81e3 0x19da03cc023004a 0x29942bc84471ad6 0x1b8c39983a5140e)) (q (w 0x3de00380dd8e0e 0x3ac3d281d103b1 0x7fc2de8d210fea 0xcc07b8c8f0fde) (w 0x223a07bc0790046 0xe9435685791712 0x1c3c6879308da 0x111c6b587e0821f))) (q (q (w 0xe945038a650af2 0xe406e810e8283 0x9e41408033000e 0x1e32087c2bd0046) (w 0x53e3d587b9013a 0x21c0a78d210505 0x18ec49a86a50a82 0x7fc2e086370e0e)) (q (w 0x37600380dd0fde 0xca0a7c00715cd 0xae415d810f01ba 0x1e40128023057a) (w 0x88420e40dd81ee 0x1e743c781170f32 0x16f431e823b0f42 0x50445b828104fe))))) (q (q (q (q (w 0xa0c0ff8d20821f 0x94c08780330046 0x1a9407b80dd0cf2 0x1e40128023126a) (w 0x1e6411085d681bb 0x1ea439987c5022e 0x2e445b827f0502 0x37440e85bd0c7a)) (q (w 0x1c012802300f2 0x15540f4865080f3 0x137c13f82e3182a 0x35432a87c68173) (w 0x326c223879501b2 0x181448780a71bf6 0xf842c984030efa 0xadc05c870916e2))) (q (q (w 0x18ec49a87490e52 0x1f2c40880230e0e 0x204c0128079102e 0x33a06ac4ff0072) (w 0x22dc33c8c8f040a 0x30542918c84819f 0x1ca413c827f05c6 0x33c3e58811126a)) (q (w 0x19cc049819481b3 0x80c2cb877d0cca 0x3643f7870907c2 0x37644b4845f0036) (w 0x205c06780d5102a 0x8c40887cb1026 0x24d43a48079004a 0x17045088707158a)))) (q (q (q (w 0x2e43cf40938072 0xa043d1879d0f1e 0x14040bd80da81ab 0x37600387bb01b3) (w 0x23bc3d587b90171 0x13fc06a80dd01b2 0x11b408640d5800e 0x1e3206ec7bb0f3e)) (q (w 0x1e8a07bc8ef18ea 0x4363ea884f013a 0x11b430285931a16 0x1d2435280dd01ee) (w 0xadc383863b126a 0x1fbc15d82b9057a 0x23bc1f0819c81bb 0x5ec603861c81ef))) (q (q (w 0x35406e80f708da 0x1c49a8729057a 0x71430c8da881ab 0x1b8206ec7070c76) (w 0x176424c810f8a3a 0x8ec23680a702fa 0x814101877501ba 0x1e8c3ce879f09be)) (q (w 0xa0413f89350e52 0x8140ce40a7800e 0x8840e440dd8f7e 0x6240ed80450022) (w 0x7145378da90f32 0x16f431e87070c76 0x50406c80dc8283 0x35445b8679014e))))))))) (q (q (q (q (q (q (q (q (w 0xe403c802509fe 0x29e00380930046 0x148430481611b79 0x30540c7846d0a3a) (w 0x1e743c7879f0476 0x315206ac7a10f46 0x3663328ad50036 0x1eac3dc84a112d2)) (q (w 0x61647789950f7a 0x65613c85c11422 0x6540cec00709cd 0x1ca414082e301aa) (w 0xae415e82b7126a 0x5f445340d58576 0x43c30441958f06 0x342c2018593092a))) (q (q (w 0xf840ca84df16e2 0x21c0c2846d021a 0x24d43a487290d4a 0x284431b87070c76) (w 0xae415e82b70b82 0x1c06a87ef0576 0x4340ce80f6821b 0x36206ac2bd01aa)) (q (w 0x1e7c250896900b6 0x1e843d1879d0f1e 0x6444b4884a81b3 0xcc0f9822d083a) (w 0x6240e0806b0442 0x7146d487990282 0x1c1c31d80dd022e 0x16f431e85c11422)))) (q (q (q (w 0x19e40ff88b704fe 0x10942c385d881bb 0x5ec131852f092e 0xa0406c80dd08da) (w 0x22dc33c825304fe 0x8c04980a701aa 0x24d43528079004a 0x176c38c85c11422)) (q (w 0x292049c0070072 0xd2405c873107c2 0x215442f89350e52 0x1c27f886d0fb6) (w 0x1e2c67082d6814b 0xa0410281410f52 0x13fc05288b70cf2 0x207401c80250046))) (q (q (w 0x1c03c809310da 0x215413c8c84814b 0xaec15c801b0fb6 0x14842a540a7903a) (w 0xc7c1ae40d58cae 0x1cc46858bd907ae 0x1d2415c80a70fde 0x1f6c42a881d126a)) (q (w 0x219c2508ad512d2 0x21b42e08a1110be 0x9fc1018c84814f 0x29c45b867904a6) (w 0x25a456a801b01aa 0x314c05288670942 0x217c42a87db10da 0x1ca450887190126))))) (q (q (q (q (w 0x24d42e085db0d4a 0x6e03c80250072 0x49414f81db0139 0x16f431e87070c76) (w 0x1a942f28a01057e 0x1f0c39987a7126a 0x1f6440d8a010282 0x96003854110a6)) (q (w 0x150c0ff84dd1911 0x1d240118c8f0fde 0x1e600d89350b2a 0x29fc2b684610481) (w 0x1ccc1a487b10cf2 0x15042f387cb00f2 0x943f585950eb6 0x24d4352802309fe))) (q (q (w 0x21ea03cc0070036 0xd42af852d09ba 0xa0428e81e706ae 0x29fc2b681ff0282) (w 0x1e415f8a011732 0x284401285950fd6 0x24d42e086a50eb6 0x8c2a0801b0072)) (q (w 0x1234177402589fe 0x1c39940358a3a 0x24e13e809c80f3 0x92408b82b31205) (w 0x1e9c39981b30f86 0x18f438c805b0126 0x176c45b863b0d4a 0x1c1c49a84a10b7a)))) (q (q (q (w 0x206c43282bf1402 0xe442987d910ba 0x150400d85e70046 0x19a202dc007004a) (w 0xd24341856d0a4e 0x323c13c87330446 0x1c3e588110bce 0x14945b386108127)) (q (w 0x150c16783cf071a 0x2bc04988b71496 0x1cdc38c87eb0ae6 0x1bf435287490eb6) (w 0x376449a85c10bb6 0x16543e58813102a 0x125426e871e8127 0x14741d280070aca))) (q (q (w 0x1d6c0ff84470ada 0x24d45008a7f0e92 0x16c04982bf0b2a 0x6c01c8023004a) (w 0x16e3b9881a804b 0xec329844700e1 0x3bc06582190fe6 0x2c02d87a71206)) (q (w 0x201c0be8005198e 0x13fc0a0809705ae 0x1e2401988530bce 0x24d43ad86a50202) (w 0x80c15f88b703fe 0x16435881b1402 0xd742708881097d 0x1e443908b670b32)))))) (q (q (q (q (q (w 0x219428f84a107e2 0x18e446189f3000a 0x29646518a010c76 0x217440d886b057e) (w 0x46a002c8530fb2 0x1d9c3f585290a56 0x232c49a84df0d4a 0x20443e58813102e)) (q (w 0x58429d403b8b2a 0x21643e88547031e 0x14b202dc1e7096a 0xf541ce40718faa) (w 0x1c426f876910f6 0x1704508874900b6 0x29fc1ab88b704fe 0x24d43ad856d03ce))) (q (q (w 0x28040028595057e 0x6e41e88d9a80b7 0x147c42c84a10dfa 0x15b41ab81e700b6) (w 0x1d243ad8a1104fe 0x170450088b714fe 0xec15f8595126a 0xe40128023000a)) (q (w 0x111c33140058036 0x244c19d85330c0e 0xadc33086668037 0x12b44f081c10036) (w 0x1438386e31016 0x86420e401b8072 0x8e6b886530152 0x442cb80ab06c1)))) (q (q (q (w 0x35c40ab83eb0aee 0x13414b81dd0526 0x208c3e6850512c2 0x1c1c31d88251016) (w 0x176c38c85c10e6e 0x1c8a012c8271446 0xc8c4948417066a 0x306c309858b0cae)) (q (w 0xadc012851d03d2 0x1c6441785411046 0x964138a230bb6 0xcc330807f0af9) (w 0x6c01c882d004a 0x982012c005105e 0x55c03581cd0676 0x18ec2a0880b0cc2))) (q (q (w 0x176c38c87070dc6 0x6c41380391446 0x140128821105e 0x1ac39f401b800e) (w 0x97a012c0070706 0xc2c012803b870e 0x1704508882d0852 0x19842b785d080b7)) (q (w 0x145428b833b0382 0x1c638386e31016 0x19844cf8d4502ad 0x152c1c380250616) (w 0x16c038851d182a 0x20a426f880b095a 0x24d43948825105a 0x170450887070c76))))) (q (q (q (q (w 0x16e00280390036 0x14405830b0049 0x38dc0ab4025870e 0x6440ff87070c76) (w 0x152c012899f0cc2 0x20b441484df182a 0x284449a8729104a 0x1401c801b0b82)) (q (w 0x11c1a78bc6804b 0x1b74331831b077e 0x208c30384471282 0x147438386e3105e) (w 0x199c0e0851680e3 0x19840ab8071056e 0x13fc02d80250a3a 0x1c1c31d880b095a))) (q (q (w 0xf8a012c039000a 0xe64003806b17ea 0x19840ab806b0616 0x13040c887070c76) (w 0x288c2e08a1109be 0x288c2148827104a 0x20a42e08a11004a 0xe4002882d0036)) (q (w 0x165441180728037 0x13fc002882d0036 0xf743cb40258a82 0x202c27e87b30e66) (w 0x18f437189350eb6 0x1c383863b0b7a 0x6c01288210cc2 0x37944144025800a)))) (q (q (q (w 0x6c2ca8039104a 0x10aa02dc005105a 0x202c27e87b31212 0x18f437189350eb6) (w 0x1c38388210b7a 0x19846b880ff0f2e 0x232c685840300b6 0x165441280251052)) (q (w 0x24d43a4882d0036 0x107a012c039000a 0x20b400d80251446 0x1fd2002c039000a) (w 0x24d435283cb0b22 0x378c0a5401b800e 0x36ec23c801b12e2 0x6e409881b1022))) (q (q (w 0x1c22012c0950909 0xadc05c86050b26 0x11b40128971019e 0x35ac27f801b101e) (w 0x206c3e588111b76 0x24d43a487291026 0xe407a881a8037 0x1400d8dbb08f2)) (q (w 0x323c0d0401b8072 0x1c236881b0e66 0x181c4a48604804b 0x944b880cf056e) (w 0x1d2400d880f08da 0x206c40989350e52 0x4946dd8d6b0072 0x257c0cc87fa8037))))))) (q (q (q (q (q (q (w 0x35c4326860e804b 0x16e00d8005000e 0x6c00280370665 0x1ce036811280e3) (w 0x6ec58d831b0589 0x2304503834710c6 0xea428583810ff6 0x1ff43e480730ef6)) (q (w 0x4464e876301ca 0x1bbc31d815700d6 0x24d43838d710d4a 0x1401c8541006e) (w 0x1401b407f800e 0x143469186528127 0x144424984910426 0xc541fd83090772))) (q (q (w 0x1d4408283830616 0x218c0dd8447070e 0x24d43778469081a 0x1c0008707158a) (w 0x18ec0ab806b0192 0x1402d80710e0e 0x1e0204ac01b0072 0x1f3c41e80731b86)) (q (w 0x25cc03589350d4a 0x55c072801108d2 0x2546b887070c76 0x6c02d8071000a) (w 0x103405e8802812b 0x1c403f80050ec6 0x1c1c31d801b00b6 0x14203fc039012a)))) (q (q (q (w 0x5fc3bd409d921e 0x258c3fe87c900e6 0x32743b180e5004a 0x18ec0ab801100fe) (w 0x24d43838d710d4a 0x1c402d801b012a 0x18ec049809a8037 0x2dc200dc01b0e0e)) (q (w 0x16e445b40258806 0xafc0928093100e 0x89a02dc01b1036 0x329457181230326) (w 0x204c3fa864f0ec6 0x263a038c0050072 0x35c4329866701ca 0x5146788d850ffa))) (q (q (w 0x1fac0498071057e 0x1704352863b0c6e 0x1402d89350e0e 0x15b200dc01b0bce) (w 0x247a02dc4b7096a 0x22dc2fc82cf015a 0x1a3459e8a6080e3 0x28a039c007089a)) (q (w 0x6c405874b006e 0x1ec0e94005800a 0x67c47c80750c4e 0x3a40ad401b800e) (w 0x118c37383650b3a 0x369c20f82d50442 0x6c42083e90afe 0x1cdc0a8833b069a))))) (q (q (q (q (w 0x17043f0863b0dc6 0x12b40b181a30e0e 0x335440780390d4e 0x141e081710f9e) (w 0x6e00281711142 0x62a03fcce11961 0x24e092816902da 0x32ea04ac0050036)) (q (w 0x111c0ae8545037e 0x6c00280950fc2 0x110c58585528037 0x83c4608b1e812b) (w 0x28e00383a9140e 0x1141b284a71515 0xfd40ad83370e02 0x2961fb841102c2))) (q (q (w 0xc2c1fc858f0705 0x1af433340a7800e 0x23e40518631057e 0xbf41a883248147) (w 0xcc420885ce8153 0x2ae23186e90d6a 0x111422183d10152 0x1ec67d40a989be)) (q (w 0x29c1c0807b95aa 0x941f940ad800e 0x1554557851105d2 0x2b41c383a311aa) (w 0x1ea012c4df0772 0x1c1be83810616 0xc942088b7080f7 0x23542aa83cd05d2)))) (q (q (q (w 0x9436e807b070e 0x13fc03a80a90676 0x1d24394817102c6 0x1c1c371863b126a) (w 0x1c26f85c11422 0x118c18086ea804b 0x14841a8854a8153 0x111422183d10156)) (q (w 0x1b8c49a87490e52 0x4c4cf40ab8e0e 0x10441fa815b0c96 0x11a424840ad87ee) (w 0x1da45b8859312be 0x20f43e783b9015a 0x104420380a8815b 0xf6c18680a8815f))) (q (q (w 0x1b74057876907f6 0x2ac19e833f015a 0x18c401284ab1082 0x23e412d800f02c6) (w 0x24d43a48171107a 0x28443838ac50c76 0x1a9c66a84df0b82 0x3052012c0050072)) (q (w 0x1da45b885e905d2 0x2941ca8a928153 0xf0c22980a90822 0x5b4222844307a2) (w 0x24d43a4872902e2 0x284438386e30c76 0x318a052c4df0b82 0x2f1a04ac3f1012a)))))) (q (q (q (q (q (w 0x2a420883951526 0x13404a845308a2 0xafc33381c1014a 0x28c42184df004a) (w 0x1ca43a4875b0dc6 0x6c0b689350e0e 0x335440780390d4e 0x5c4450883d0f9e)) (q (w 0x167c3694025800a 0x1fc042404d84fe 0x1400d800f0072 0x38203fc007004a) (w 0x9400d800f02da 0x1002042c007000a 0x24c0124095887a 0xcec5de4093800a))) (q (q (w 0x53c24d84470886 0x3c0ae8551076a 0x28e00387070dc6 0xe1c5b882e90aa9) (w 0x11b406d84990806 0x29600384df02ba 0x12dc25a875900b5 0x1e2c28587a88157)) (q (w 0x5a40b680c1014a 0x28c49a8729001e 0x9403f80850126 0x29601c80050036) (w 0x2b60d3850b1bd5 0x237a046c0070119 0x13418684110b62 0xafc14e8413009e)))) (q (q (q (w 0x1a9436e83c3011a 0x18f449a875b0e92 0x284426f887b0b7a 0x17a4081404d8b82) (w 0x2a420883950a96 0x5b4026845308a2 0x1d24394817102d2 0x2b405584df126a)) (q (w 0x21404980a3014a 0x1fc012801b001e 0x24d43ad87490e52 0xe400287070c76) (w 0x20840cf8ba68037 0x5dc0834025800e 0xea43128562809b 0x137426f81470066))) (q (q (w 0x134226844b0712 0x1ac185830d0776 0xa6443485b10dae 0x1b8c01287f701d6) (w 0x1c1c2e08749158a 0xe44128661126a 0x20b4410840d11f2 0x6fa012c0050036)) (q (w 0x9409c8265088e 0x4e2026c0050036 0x6c002802502ca 0x17842c6404f800e) (w 0x10a453c849d093e 0x110c1dc80a7088e 0x1d403d833b088a 0x5740278111074e))))) (q (q (q (q (w 0x1c1c371863b0272 0x28c41485c11422 0x2094330882d009a 0x6c01c8005004a) (w 0x2242a7404f800e 0x24fc4178bb70a3e 0x1d60ae82c70efe 0xc6c1dd833d0729)) (q (w 0x111c45186dd0886 0x6fc38386e308f2 0x20c088882f176e 0x137c027882700ea) (w 0x1ca402680a31052 0x208c0ae8661126a 0x20940028139105a 0x1601280390036))) (q (q (w 0x207200dc0071629 0x1c37f40258dee 0x2432027c005009b 0xafc1388593006a) (w 0x202422c83770416 0x25c43340358032 0x103c1424075909a 0x61c12b407b8cca)) (q (w 0x20e003830280ff 0xd02042c187032d 0x18dc021811d00fe 0x3ac2e082ff1ae2) (w 0x474042825880ff 0x2160218013043a 0x1c17f896f0bd5 0x2362c18aa88113)))) (q (q (q (w 0x64c17f8015133d 0x24e2e08a1101ce 0x62402281dd0391 0x44396881901c6) (w 0x205a051c157008b 0x2963be881d1996 0x29e2fa80c3018d 0xdf2054c0070929)) (q (w 0x1c1c140ab800e 0x2be0038384815b 0x20205cc0070701 0x1c5744081800e) (w 0x31e00389fa8187 0x2252064c00710fd 0x1c26340cb800e 0x3560038518819f))) (q (q (w 0x223a000c0070001 0x1c4dd40d9800e 0x166003805881bb 0x5d2070c00701f9) (w 0x1c68940ef800e 0x3de00381e081eb 0x36a07ec0071201 0x66c0194007800e)) (q (w 0x3fe0f7803281b7 0xca080ca950065 0x1aac0194103983e 0x35606a8032820b) (w 0xca083c7e70065 0x2754019410d8c8a 0x44e52f8032821f 0xca08dc9390065)))))))) (q (q (q (q (w 0x164019411d9486 0x516622803280b3 0xca0a3cc390065 0x249c019414b86e6) (w 0x57e0af8032829f 0xca0b0c1f10065 0x19fc01941638b0a 0xce01a803282cb)) (q (w 0x57400388771641 0x16f446b8df4800f 0x77411f8286806b 0x17f4330857d1032) (w 0x1de40658b870056 0x1f3440585c30492 0x142de86911046 0x23e44f680ed01d6))) (q (q (w 0x64c0de40cb806a 0xf843b18bdb15c6 0x1a4446b8813102e 0x21c076c1870b7a) (w 0x21e2de8691194a 0xf0412e801506fd 0x10c4c0840b023e 0x205c3b18bdb01d6)) (q (w 0x1bbc3e58811101e 0x23ac2de88d7126a 0x20d2021c5bd11ae 0x1f2c408881701da) (w 0x14021808281db 0x3ac450864082d3 0x5a431480cb02e2 0x2e1c23885368197)))) (q (q (q (w 0x96c2b480cb0056 0x15ca065c00502d2 0x2620bac4b70962 0x21c13b879502f6) (w 0xd45a385bd11ae 0x21e07c80cb000a 0x1d8c00981870115 0xaec009cbdb0682)) (q (w 0x66413980df0cf2 0x16f431e869111ae 0x170439b821d02ea 0xb1c0618c8a8117) (w 0x1e003842d1436 0x20c0658005010e 0xfb40514087800a 0x78c15c80e70c5a))) (q (q (w 0x235c3b287ef0992 0x170439b81750b7a 0x4941ad4099843a 0x10c04386290c62) (w 0x2e440ce82c68087 0xd40ae81390147 0xf82061c0050086 0x6743be879504ee)) (q (w 0x3ac6fd80cb9726 0x296431d80c30086 0x21c40e8005102e 0x36ec0228d7081bf) (w 0x1cdc0ba80971b5a 0x8742de85c111ae 0x30c043804589fe 0x9781be)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1035928528602734689),(1,143617366974359995321851920390),(2,2031802),(3,139104932864033),(4,4868357717036552249655011769237536),(6,129207717257351),(7,10469916705),(9,6288255113594795997418838955491360),(11,63144820787425168969048615455581233184),(12,119309226369078),(13,2040039),(15,1393959929388077116456099580447658356863565858),(17,284758551490931217714649497626),(18,9297996736011988058144),(19,6287799547125243822428282320945186),(20,206724829847640),(21,139104932790386),(22,1187975),(24,4036603680928788265304912132200575579160272930),(25,41875732783973080379174315126130393120),(26,102258876801056),(27,1499250),(28,16644890810),(29,1117015866916470816),(30,70724780038254254067146758),(31,131956496031856),(32,9335169525961721348211),(33,72544220182543466052345911),(34,623992811054440763128361181216),(36,10552019549200209526795),(38,2039991),(39,1523895),(40,136351656902713),(42,1892535),(43,9113745537884249538656),(44,12282192011),(45,208915598712892),(46,33067857354168633469377841093755266830647962124320),(47,168799994745464305431037877496514831728672),(48,20771621605576233774097302412889178144),(49,15033884705),(50,5111781306086267567222151669088282),(51,931007081019835621766788350008),(52,139104932995288),(55,282269976141709984769247461393),(56,170160126987811076884640992262006969163798),(57,5239438320217207603222),(58,623992506203507668607664840736),(59,100065759846432),(60,132506251927705),(61,555360763263389493744512970862177538113570),(62,128655344140454),(63,517970036200497184),(64,126457797492936),(65,2039922),(66,6287831734170838832580038173573135),(67,9335133494415654862903),(68,891766058439147542),(69,4243228554251785920544),(70,9187586551326027489394),(71,188024206589974),(72,596749967690192573756363505693),(73,4464621029224144437255),(74,1540272308944592918),(75,72544220182522570566197280),(76,2332739577027120067499720272265248),(77,10552672619534757101600),(78,9335169517711894126649),(79,9298167919527609155616),(81,1121520013012082721),(82,871585958838818339249612865568),(83,9335174021861546049650),(84,123709823844560),(85,13960298694),(86,13960265870),(87,13557612686),(88,4243043903368260231194),(91,1892466),(92,13960298638),(94,41210733274188887150868609200074178592),(95,10133700634),(96,16107044897),(97,72544220182522570566271031),(98,1134973633060929568),(99,132504641192071),(100,128656350494858),(101,616562148504368622479060975671),(102,12214255649),(103,9150639026581760376984),(104,856689267713772545516849258511),(106,1062978718635999409),(107,129205166981262),(108,132506856325318),(109,1368199),(110,128656149168266),(112,136905372819661),(118,4868347813513728939168721682227232),(119,128656149405838),(120,68009604453651418717520008),(121,246),(122,1121520016233693344),(123,1121528813467205789),(124,3959873568),(126,123708346867854),(127,11879669903),(128,11812520081),(129,15101149329),(130,136904970133618),(131,846779546565034118),(133,1974417),(134,8670811988389457379462),(135,1139543212648120507),(136,1139534411521564817),(137,16175128746),(141,15503540359),(142,135255501365474),(147,4612194978515957276704),(148,103912170848283),(152,123707272380444),(153,7718240311),(154,4611978784842451255321),(155,15503515783),(157,1747451637511462984),(158,467996951341241270804879163528),(159,13356005718149585920045),(160,34760528316430629858443293),(161,124523824041332731275378705),(162,1441927),(163,11409866898),(164,1139513522344140947),(165,16175128802),(166,1139547610761887858),(167,129205166858375),(168,190223229730842),(175,136351992594552),(176,136351992373368),(177,76170591619313465134153789),(178,15033835553),(179,1823976541990764550),(180,1080987068353929248),(181,9150404799258694139926),(183,1585329197751664657),(185,6899911046515263742099),(186,203417369485362),(188,1625818158386462726),(198,199018853261347),(199,1819509228529090594),(206,15100780697),(210,11585037196439035723821),(212,12550856839),(213,1139547611097522392),(214,4612208495364301062176),(215,292766415063351325),(218,10552375365458756821024),(220,113652235457531251960594505),(223,123709823361057),(227,3689610052110553276426),(239,1112523810350194843),(242,247617327702695386263278845981),(245,1841990940500246534),(254,93700901614100699509350450),(259,33853612532238480413310992),(264,1515690),(273,11289668611578937106450),(274,8670811923511693991968),(276,76171477301774759091503164),(277,1288158698594033696),(281,100067571810419),(295,56523849400638369484242967),(297,11806461178467179749408),(298,4243210559097280331808),(301,15033630753),(302,5503500310),(303,1117015858259427360),(310,10402324512),(314,2535600816101957642313830513262625),(321,123707273224246),(323,297135834935421606908995584024),(332,231454915887126),(334,1414199006833631282),(355,10201727009),(363,9298276037809067155484),(364,307039355139028688265558638620),(366,846779544820039794),(367,20771621605576233774097302412956287008),(373,3758546994),(375,1441187618913452064),(378,102815814008966),(380,13355384887),(383,2147663886),(384,1805998431794724936),(386,6287836686233079832536956499279882),(392,52178486666293329288804682820804288534),(400,8855491060922825105507),(406,3691249690),(407,1392782),(411,1747451636638908488),(412,188024206442518),(416,1396179110363324454),(420,138550948626493),(421,76469022639588679740751904),(425,9150643529629887037504),(428,8486321992267339669536),(430,1837523629186318408),(433,1139543212715114672),(434,1751918947952836614),(436,63140865398124028221031242144504447048),(437,36272091640008665385730100),(440,222653386547206),(442,11806758473767282212896),(469,594266229594006014790428229686),(470,842266599142613106),(471,188024206590022),(484,5503500343),(496,62126769504273),(497,8486020246692380016682),(498,842273747042017394),(499,1751930493898776586),(500,8634112177563386011744),(501,8634112118189757825074),(504,563012083009683516),(522,9150666053128802877545),(527,68727597850722),(529,1837523630058840140),(532,108207716328559133046915136),(535,1254459670602641915910),(558,53332488445984),(565,16712130674),(570,138553297805468),(593,123709554950301),(594,194621209362531),(598,15436898419),(599,15705333875),(606,309515236545922659105928355874),(613,1112517215025447111),(614,846779544618713202),(618,11812552870),(628,108816532174566936611143718),(632,136904701649097),(633,1139513520599122034),(634,135804921208946),(641,53332219789341),(645,15100747921),(671,123709823844564),(673,1693419988130267192),(683,1450129),(684,1892519),(685,1499303),(692,15033663521),(700,132506252443864),(701,12550799499),(703,1666395091227172914),(704,1117028512710443123),(708,4612172457770182328380),(709,53332488683552),(718,517972787932028935),(720,13724918087124272185396),(722,13724936103172250435636),(723,842273746773524594),(728,5906153527),(730,9335133493865563725938),(734,432),(736,420),(738,56221765744870032618553370),(741,792356585258722906247658962976),(742,424),(745,74960116079530312219459616),(749,416),(750,247613398103517339262421909510),(753,12550758539),(757,53332220182560),(758,4612203994514123972650),(760,517972787932479526),(763,9298276030114566692978),(764,30790016974870),(773,292766414593589277),(776,563016481593196636),(783,97311141593120),(785,37783396411922745173442592),(788,123157785034785),(789,203417369329699),(790,1747451634491162658),(791,282280554242613596177798807570),(792,138553498501153),(794,1842027226665943074),(797,3514655),(798,3547451),(800,34759015656392787813941270),(812,3383583),(815,63225878478903),(816,12482773019),(820,1805998429646979106),(821,563016481593196641),(822,16711950450),(823,1441187618913443865),(828,35738154827808),(829,2147696654),(830,32439284269081),(832,3186995),(838,4612122911575667638294),(840,3547447),(842,1711502556964683836),(846,276899572657911084732245871725231149004965029429477410),(849,15637807274),(851,126458870415393),(855,3547457),(857,16174629009),(859,63225945612343),(860,837769589873180686),(861,837755296960430113),(869,30226244885683270161104930),(870,3285353),(871,53331481591834),(875,188022394601527),(881,3514715),(890,1135039063265132731),(891,68725986951200),(892,68725987016736),(894,63779392733266),(899,428),(908,3416427),(919,9150638968851158327395),(923,3449203),(933,3959685142),(934,1585335794821431328),(937,157233854021661),(943,15772434571),(944,96723215973969593341706272),(945,157233854021658),(950,139103322177696),(956,1187983),(1007,6973711533054597242934),(1008,7718273050),(1013,11806479223652350337056),(1014,131953946189936),(1015,35737886392352),(1016,16174735530),(1017,114859759342597481028821024),(1050,18943791099827918869356493720864964640),(1067,2147721230),(1069,58830449360938),(1073,1585333595798208544),(1076,1745010702),(1079,13651644583309428129842),(1080,9335106467319661658226),(1086,4464621025926280831008),(1092,9150621011627119288416),(1105,123709890822301),(1113,508942496047562769),(1115,35738154893344),(1118,1532043),(1120,139104396075216),(1121,3481959),(1126,129758144512187),(1127,12987016787981905428497),(1128,157240565883023),(1131,3547423),(1133,2250768520160596983833),(1139,96723216208173269390852128),(1140,1139527816330846322),(1147,24831221861),(1148,15033565217),(1159,139103321661585),(1163,1139539363686391922),(1166,1139513522008596634),(1167,282280554353321082217820340242),(1173,102814874558598),(1174,1441187618913386528),(1177,1277985),(1178,413),(1183,139103321718937),(1184,139103322218696),(1185,13872514559911175979064),(1189,3449175),(1191,11812552846),(1194,100065961238662),(1196,1117015865104736310),(1199,1117015865104793657),(1200,517973337956999210),(1209,2015457),(1210,3416411),(1234,123155772080155),(1242,1058470169864003740),(1246,1135039612953886896),(1253,3416435),(1254,1117021357562339383),(1260,16174973137),(1262,129207784038539),(1271,16712130787),(1273,3481963),(1276,1540282204549242902),(1280,562985691509030944),(1284,13356005721448724906026),(1286,14020088508102268911676),(1288,3449191),(1293,136904298930380),(1294,124807925784691),(1297,1053968764360220736),(1300,15101231313),(1301,7342856270845887814182767992504394),(1309,129205167079578),(1321,68725986967626),(1325,1121532109519282346),(1326,13356005721448725102666),(1332,9113376198725078556688),(1337,1558314197057093658),(1338,1139547611097555148),(1339,139103993348301),(1344,1135043453593067613),(1350,8892384612299746902192),(1351,28723388481),(1353,563012083009781840),(1366,103366643761299),(1368,157232310493198),(1378,3514711),(1381,2398346971950310670350),(1382,15089999657227778498594),(1386,13208413754460270772294),(1393,170428060852274),(1407,157239759601690),(1416,11437499272096421175334),(1419,414376247842521110),(1424,123709823844512),(1426,1139544860908806301),(1431,846779545692635279),(1434,563013732679901276),(1441,76473745650166570851860680),(1443,139104932864160),(1445,37480832969660159670714402),(1450,190221686292539),(1451,203417436708962),(1462,16711950519),(1467,1392779),(1474,128108541304966),(1480,1121520013012082833),(1484,11806479192865622130720),(1485,11806479192865622065184),(1486,517964538642169878),(1488,129207784546474),(1489,15772115115),(1509,921139219441970303187357958226),(1514,138548934877277),(1515,1171591),(1517,157233854021646),(1519,1612416773058781282),(1528,10470162465),(1529,9298244509318241714379),(1534,8634112154473641828406),(1537,9113745542284175786150),(1562,1135044011470176432),(1581,11812520071),(1583,85772310077578),(1585,128657893703713),(1591,3689623566208507142154),(1593,914334090999971996),(1599,1540297600731914262),(1604,132506722246832),(1605,10470228001),(1614,12215058455),(1618,170428060852262),(1625,544971292731113504),(1642,136354475212833),(1643,9187586568371209437337),(1645,139103993176234),(1650,1117024661197946937),(1662,921139219441970303187357696050),(1665,1121528813467541680),(1679,32040223946949318993838090),(1692,1134960438317416480),(1697,11812520078),(1706,157239759790112),(1713,9335137985368885264541),(1715,188029843955800),(1717,12483526683),(1720,2147696662),(1726,10470252679),(1730,102266795638811),(1734,9298240005718076661856),(1737,68727195050058),(1738,138548935098401),(1740,1666395090622832695),(1745,85768417288256),(1746,9335174030110903509197),(1747,190222692925451),(1751,287),(1757,138550948364315),(1760,15503589546),(1762,1908878),(1766,136351656640535),(1772,8634112156672665083962),(1776,842273747645841542),(1801,15772115086),(1812,1134973634403524672),(1815,129205234262170),(1816,1974449),(1821,16712081616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1aec0b68b910ef9 0x36ec05840df82ba 0x28e0ae80a28163 0x37c05882bf0d6d) (w 0x30c0028043010e 0x37c4054043812e 0x140218082810f 0x25e53b8a748087)) (q (w 0x101452981231a3d 0x1be419183c10ec6 0x203c04b881d004a 0x235c02184ff1022) (w 0x2c625680050b7a 0x10c25680970089 0x11601a80b1000a 0x11404bc0830009))) (q (q (w 0xd0c06a8560808b 0x1622058c5350736 0x146c28b833b0a3a 0x35608588f88187) (w 0x187a022c043008a 0x228c3ca8d0304ee 0xf0458b8d6b00f2 0x1e6223880b01d6)) (q (w 0x57403c80eb1739 0x15e422383a501ea 0x10c02280b11436 0x10e0028083000a) (w 0x1ea413b88db0cdd 0x12022c9350d4a 0x103412a4079810e 0x10a043c82d1042)))) (q (q (q (w 0x61c01340df8072 0x22dc58882bb0572 0x1cdc0ba85bd0d22 0x2d5a013c21d0b82) (w 0x10a073c5c10e6e 0x24ca021c0df0036 0x1de43bf40a38146 0x20a434680730726)) (q (w 0x1692039c821105e 0xf5c2ce83710e86 0x2f6c3b182170dae 0x179c2bf83c101ce) (w 0x1c1c56285bd11ae 0x1f2c2e185c10e6e 0x10c40a8dd91026 0xe1c19d80b881bf))) (q (q (w 0x9452e877901cf 0x203c06f881d014a 0x1bbc6ec8815102e 0x10c2ed8719126a) (w 0x21ba012c0f9000a 0x29602185c10e6e 0xc1414381210c81 0x3ac1a08ae3030e)) (q (w 0x8740ba85bd0d22 0x366207ac5c10e6e 0x318c35386290942 0x10c2e08737004a) (w 0x4861658c6e804b 0x1eea092c32110b1 0x9dc0d7879f033a 0x32c6b54139804e))))) (q (q (q (q (w 0x205c4058005065a 0x22c05240cb804a 0x4420bbc0cb043a 0x15fc0bb411182fa) (w 0x170439b80a50272 0x296065821d004a 0x94065c0a30009 0x8f437e4025814a)) (q (w 0x2f6c0428762814b 0x92042c34101d6 0x96012801b0072 0x67466b83490d29) (w 0x202c13882770f2a 0x1e43144039903a 0x5b45c8878a8273 0x29a0b6c15d1b2a))) (q (q (w 0x12aa0bbc0250492 0x10c0028177016e 0xf5c2d04177804a 0x2a4a0becb350b16) (w 0x12f41c785eb064e 0xb2c566874502fa 0x203c00285c305be 0x5f640588110f96)) (q (w 0x1d6c28f803901d9 0x24d40be800508d6 0x205440b881d1016 0xe60bb80250086) (w 0x141c3b1804b0241 0xe425c84a514ba 0x1c64383863b0a3e 0xb7c56687030bb6)))) (q (q (q (w 0x205401280050b86 0x202c02187cb1022 0x4e40bb881d102e 0xe407580728073) (w 0x102c17c404b82ee 0xcf416180af06d6 0xfc459a83bb0676 0x19842268b5514e6)) (q (w 0x142e180250ef2 0x209c01c87070dc6 0x20a40bb882f0086 0x12e02588f91042) (w 0x7c139821515c5 0x20f44218d8d1092 0x16f434881710f9e 0x170c025816918c6))) (q (q (w 0x940218177000a 0x235c0da401f8072 0x12e00f819d0b7a 0x12c3cb867d0071) (w 0x111c00b809a8097 0x10b4235817b1642 0x1ee43d58060802f 0x5c3e287bd0f7e)) (q (w 0xe40128249035e 0x142e1804b003e 0x235c49a875b0d4a 0x5e02181770b7a) (w 0x1e843d1878f00c1 0x11415f813500b6 0x170c49a875b002e 0xe40258177000a)))))) (q (q (q (q (q (w 0x7a00bc043004a 0x1f200bc0170196 0xd2a00fc19103fe 0x3ac0444025881a) (w 0x5c034840305f2 0x210201cc80f000a 0x9c0c3805d0132 0x1c642de86911622)) (q (w 0x1cdc10e81750bb6 0x22c01c40458b82 0x16e0d2869c8097 0x16f431e84a100be) (w 0x1cdc10e81751422 0x1fc01c405f8b82 0x1d0436684e880c3 0x128402f8cfd030e))) (q (q (w 0x114139804b00c2 0x170c2f385410086 0x5c2e087371422 0xd401c821d000a) (w 0x2c4400f87ee8073 0x7e2de86910086 0x18f4250803100b5 0x176c38c8a110b7a)) (q (w 0x170439b821d02ea 0x1401c80828063 0x10c257811c8073 0x5c00284eb0b6e) (w 0x16e06f80048097 0x7e02d801f0069 0x70c4b081e90535 0x90c67e87410cd2)))) (q (q (q (w 0x209c1f588251446 0x5d42de863d0f9a 0x19e201ac5c10e6e 0x61c01882bb0622) (w 0xd0407580850026 0x16f431e869111ae 0x170439b821d02ea 0xd400b854104e6)) (q (w 0x170c02d821d003e 0x29c02185e7000a 0x1402182490956 0x369450d81aa803f) (w 0x1400b8039003e 0x197c01cc629003f 0x62401886a680b7 0x16c01a82e50536))) (q (q (w 0x16f431e8039043a 0x170c2f380170a82 0x7c0218c63000a 0x29c002801f000e) (w 0x1402182490956 0x1c05b804b000f 0x20b471483ea800f 0x235c0368048803f)) (q (w 0x87c2fc40358b7a 0x13a40c9816707ce 0x2b340c7862d0e2e 0x1a9417782cb059e) (w 0xe62e08a11126a 0x1262e087370afd 0x564274859d02f1 0x12410f824d0496))))) (q (q (q (q (w 0x42c3be80350072 0x28442de88d70a82 0x5c00285c30b82 0x202c40a88110f96) (w 0x207440980431bb2 0x7fc61a404b800e 0x4a02fc7ef00b7 0x288c417859b027e)) (q (w 0x1a4446b882707d6 0x5d42ed87190b7a 0x4e2e08737043a 0x24d43528b990089) (w 0x1f6c018885e808b 0xc402d8a008063 0x4c03a80450063 0x1402585c30a82))) (q (q (w 0x1160218017000e 0x2e6401387db00b9 0x176c38c89350d4a 0x170439b821d02ea) (w 0x18a402240278062 0x166c1e280f48063 0x4fc2b985770b2a 0x1a9c12d84a101f6)) (q (w 0x1cdc0228c630c62 0x1c2ed87190b82 0xc6018821d0086 0xc440580cb0025) (w 0x9a009c043000e 0x5c2a080050b86 0x1c025801300ea 0xc403c80278086)))) (q (q (q (w 0x1414e816c8087 0x1c2de863d0062 0x10c10e80270026 0x1bc071862e8027) (w 0xb2c16782eb040e 0x4c2a082ef0fde 0x20443e589350d4a 0x5c003881d1016)) (q (w 0x2344ec8e3a800f 0x202c13b879508d6 0x5c009800704e2 0x5a003c0f9000a) (w 0x12013c00701aa 0x4c00b800f01ee 0x6c013800702ba 0x49c4044007800a))) (q (q (w 0x1fdc3fa88030ff6 0x3440ab4013800e 0x18ec3718d851ae2 0x1fd43e487fb151e) (w 0x5e27f80070fee 0x7ac3a24027809e 0x3942248da71796 0x170439b845d0782)) (q (w 0x179c35c859d0e96 0x1fec3e487f50b86 0x1c1c3718bfd1002 0x1c01380050ffe) (w 0x14041804f0026 0x2022009c0050036 0x18c06640098012 0x1712009c0070026))))))) (q (q (q (q (q (q (w 0x45c3fb82bd0282 0x1433680070fea 0x4c14187af09fe 0x32c0278027800e) (w 0x151c25f40318026 0x3f419d830b0a0a 0x8143bd81030ef2 0x176c3058a110e32)) (q (w 0x1ebc3ff84a10b82 0x200c40080970506 0x4c01887f70fea 0x2db40024031800e) (w 0xc62018c0310026 0xc2021c0dd0192 0x1fd2018c0130196 0x1c3fe87c90046))) (q (q (w 0xd7c08181808047 0xac0a68b43085a 0x242788b471282 0x1408b85c30046) (w 0xa0c3d782bd0062 0x20043fa87f70026 0x4a004c007004e 0x24009c5bf12e6)) (q (w 0x4c06640098062 0x2601880070012 0x4e00280170105 0x11d4048833b0101) (w 0x29d440487f50fee 0x286c1d287af0152 0xa0c00480050162 0x412009c0070026)))) (q (q (q (w 0x240708a750066 0x4c00387f50fee 0x16c5cd4013800a 0x24d403486a51012) (w 0x1c3fa87f70032 0x240028083000a 0x16002804d0026 0x1c002804f0199)) (q (w 0xb1c0888c8a800b 0x2e2003c15d127e 0x31fc3cb400997e6 0x5e14880048027) (w 0xcec185803b0155 0x20b451183e30852 0x8e2e688c3104e 0x216c1a782c91695))) (q (q (w 0x4944b08253059a 0x216443587bf10c2 0x24d435288030faa 0xae2c080f2804f) (w 0xc642e85ed10e5 0x219c20a89cd1285 0x24d43a4880110ca 0xc6018886a8067)) (q (w 0x210441f8d8d12c1 0x1165d180048077 0x12025c2a90009 0x4b4002404f854a) (w 0x176095800480b7 0x12030c2ad0009 0xabc00240638562 0x1be16d800480db))))) (q (q (q (q (w 0x88a039c2b50009 0x178c0024075802e 0x1f6151800480f3 0x1203fc2a70009) (w 0x169c00240818af6 0x2263ef8004810b 0x12045c3ad0009 0x35c002408d955a)) (q (w 0x25e63980048123 0x31ba04cc017038d 0x5c16c409b802e 0x2c64958004814f) (w 0x12065c5f70009 0x43400240d1820e 0x35e16e800481ab 0x1206fc3750009))) (q (q (w 0x38bc00240e1936a 0x3d651d800481db 0x1207bc0171069 0x233400240f98fda) (w 0x3f6087800481f7 0x12081ce130009 0x5cc002410594b6 0x4365978004820f)) (q (w 0x12087cb250009 0x5c0014111917a 0x45e37a80048007 0x1208ec1a90009) (w 0x57c0024125829e 0x4ae0b08004824f 0x12096c4f30009 0x1334002413585ea)))) (q (q (q (w 0x4fe6f080048273 0x120a0c3e50009 0x8ac002414d82c6 0x5260a48004829f) (w 0x120afc91d0009 0x93c0024161844a 0x1c600b8070800b 0x4820b1c017123d)) (q (w 0x22cc3bd4017802e 0x200a090c7f71006 0x282443941678ec6 0x3ac038416990ca) (w 0x20a44368ce50ec6 0x235c40187d5109e 0xa413a40718b7a 0x51671881448053))) (q (q (w 0x5b64af88b71041 0x1fda0b8c72f10b9 0x1abc46b892d0ec6 0x5d615b806082e7) (w 0x2f5c62d802f01b9 0x1ffc2f68808805f 0x11c071842e82ef 0x233c55884431ae2)) (q (w 0x368c3d980930252 0x235c3fb87cd104a 0x1b8c49a86ef0b7a 0x2240f240938e0e) (w 0x94c3e487fd0f5e 0x179c15b806f0126 0x2f2044c5bd0d5e 0x374185840d0b62)))))) (q (q (q (q (q (w 0x179c044813917ae 0x339401240898222 0x9602280891052 0x1bc3e1844f03c9) (w 0x2263ec8853056e 0x233c07589f90ec5 0x22409c802d0f12 0x235c3778ac50616)) (q (w 0x16f449a870701ba 0x21ac0958807105a 0x960228111004a 0x15a447c802d0259) (w 0x6440ff81008113 0xf8407b87ef0f02 0x20f43e7895f1042 0x22401287fb1086))) (q (q (w 0x36c0a340258056 0x94044c08b0016 0x27a012c02b0222 0x22e2068d3910fa) (w 0x1d8c075830b0129 0x4ac403816901ba 0x44401580710116 0x2b142de88d70382)) (q (w 0x942e689f30e0e 0x6340144093808a 0x1a9c28f840d09be 0x318c31880c119aa) (w 0x1d244f98093019a 0x9402289350b9a 0x15c3bc80b88053 0x2a4c0798781070e)))) (q (q (q (w 0x2224410884907c2 0xa4420884312be 0xac0888089008a 0x4401e4025804a) (w 0x2ff40ab8d7115aa 0x16f446b87c90ffe 0x50c43e85cd1186 0x460228935022a)) (q (w 0x32cc05881ff005d 0x4440088803004e 0x462f380450382 0x374002830b0be1) (w 0x217440388651ae2 0x45401180110256 0x9402581c10222 0x10346b34005808a))) (q (q (w 0x4440ab806b01ba 0x1c1c56285bd11ae 0x45400280330062 0x1602280250382) (w 0x35c420680eb0179 0x179c6b881671b9a 0x942de88d7022a 0x22c6e64005800a)) (q (w 0x45400281671ae2 0x1601285bd11ae 0x56c185806b01dd 0x103402280eb0b62) (w 0x235c00280cd19aa 0x1601281150b7a 0x454197806b0cf5 0xcba008c025000a))))) (q (q (q (q (w 0xcba011c8d715fe 0xba013c8f90ef2 0x9c00840298aae 0x9b40124005800a) (w 0x2c2002c0050ff6 0x142b488f9005a 0x3ac0904005804a 0x1ac3bc801185fe)) (q (w 0x40c013c2b7004b 0x542016c04500c6 0x454018c7070dc6 0x11428d833b005a) (w 0xf0412e402d895a 0x2f6c03580dd0616 0xce2de88d701d6 0x464109815f0f5d))) (q (q (w 0x44401988010afe 0xa01ec5c10e6e 0x2ff41e0857f014a 0x39407487c91002) (w 0x5543b18157008e 0x16f446b803d0062 0xb41ac85c10e6e 0x1b3c211816e8007)) (q (w 0x1f24401842f03d6 0x55c02380e501d2 0x235c01881550ec6 0x23dc49a86ef0b7a) (w 0x454016c5c10e6e 0xe00280830006 0x1d419e8681066d 0x15c42058405047a)))) (q (q (q (w 0x202404f857f14ba 0x47c401880117fa 0xb41ac83c10066 0x17344f9811111ee) (w 0x12b408b85c10e6e 0xe00280830006 0x40a016c06b0205 0xc018c8f90ef2)) (q (w 0x1de401480428067 0xcc014c8f90222 0x235c0a740038006 0xce00187fb0b7a) (w 0x269401ec21302bd 0x20c3b1857f022a 0x10ec0ab40478ff6 0xcbc00b806b141a))) (q (q (w 0xec51581c1067e 0x2084420883d1086 0x1402380831092 0x1d6c46b8841107e) (w 0x1cdc2e689f3126a 0xc01985bd0b82 0xc01480310007 0xcbc1b788c08007)) (q (w 0x582002c04501fa 0x6b200bc82f04f2 0x2022014c595081a 0x145c28e8029002e) (w 0x1140938005095a 0x1d34032882e802f 0x10340a786590dde 0x4440448115000a)))))))) (q (q (q (q (q (q (q (w 0xc0228127002e 0x218c01186fa8053 0x4540148809089a 0x1408880170112) (w 0x5e02281270006 0xd92011c2b70209 0x113409d885f061e 0x10fc08f81230816)) (q (w 0x544047862b0802 0x272c4a588f70782 0x53c32d865d12ea 0x27bc28d833b01d6) (w 0x8c0614029808a 0x20c40483c1089a 0x20c014804513de 0xc002801701e6))) (q (q (w 0x257c0b08820802f 0xc3c2ee40238ff6 0x48c2298451063e 0x10fc0478401023e) (w 0x19744ba894b02a2 0x3ac0a783c10cb6 0x20c4f7851b0676 0x1f3c424802301e6)) (q (w 0x5c3fd883f107a 0x160018005008a 0xc00286b311f1 0x80433c4005808a) (w 0x1ac0a28042802f 0x31c6b1402385fe 0x1bc09688e917ae 0x8e07580228053)))) (q (q (q (w 0x8c3d789590a05 0x14088802b0052 0x4cc00c40238006 0x66034846b0806) (w 0x2844b0816315c5 0xd8c0e0800b0a3a 0x1a440ff80df005e 0x32cc15b81e30d5e)) (q (w 0x257c420816d0b7a 0x20f43e78821108e 0x6401187fb107e 0xc002811101e6) (w 0x149c29286ca8033 0x258410b841b082e 0x209c00f882f1a72 0x8e41187cd104a))) (q (q (w 0x91c42b87db014d 0x150c03584b70b2a 0xa64de84dd1b8a 0x32cc12981ff03c6) (w 0x149c04c403184f2 0x8c10b866b006a 0x288c00f882f0efe 0x1abc0188823104e)) (q (w 0x42c49a87490b7a 0x1bdc073885a803f 0x21cc0b888650382 0x7e00f812b024e) (w 0xa011c6a31379 0x7e0028019003e 0xd7435787eb0c69 0x1fdc293841b082e))))) (q (q (q (q (w 0x1be437b838b0b7a 0x201c404877b0cd6 0x7c3e487fd1002 0x1400c80030216) (w 0x35c5ea8862803f 0x94c0ff82b7005e 0x16f435780c51966 0xd72018c9350dde)) (q (w 0xcec31a8a53079e 0xe1c1b480b90a4e 0x1bdc3f9838b0646 0x20b43c488650df2) (w 0x1f6409588731502 0x1abc3ad803110a6 0x42c08885bd126a 0x7c00280190006))) (q (q (w 0x188c566835c803f 0xe2c3fb841b082e 0x1dec37c844d0dee 0x1f243fe88071012) (w 0x64001810b003e 0x3745ef8008803f 0x3ac1c382ff00d6 0x2094511882f0dee)) (q (w 0x5a004c5cd1186 0x258402f869d03d2 0x173446185c30a82 0x21543ed85c10e6e) (w 0x26a00bc8670942 0x7fc33c87ef04e6 0xd400b81c10046 0x217c433878b0942)))) (q (q (q (w 0x132c055401790aa 0x158429e835f01e6 0xcec6c94023937a 0xc46aa80b88063) (w 0x42c00b86f7070e 0x44400485bd11ae 0xc0028019003e 0xb3c566807a8013)) (q (w 0xe1c01181ff0cf2 0x113437b838b0fe6 0x1dec3fb805f0df2 0x243e487fd1012) (w 0x16f449a86af0eb6 0x6400f85c30216 0x7c0418003000a 0xbc014814c8013))) (q (q (w 0x257c65982cf03fe 0x1fec088884702da 0x24d43a488211092 0x1c5400a8370802f) (w 0x13a42628d7105fe 0xe4024824b049a 0x170c04183e9006a 0x173441088c3002e)) (q (w 0x1f3c42488410f02 0x243fd883f107a 0x1408585410032 0xc08588f90006) (w 0x47400081268007 0x215a004c045000b 0x2c42b487b7005a 0xc08e875f01aa)))))) (q (q (q (q (q (w 0xdc0018009095a 0x4ac02140098006 0x474002800100f2 0x1ac42b87b68003) (w 0x47400580430292 0x1e402c8072800b 0x1cdc2bf8213000a 0x16420883f0b82)) (q (w 0xc0422985250c21 0xefc1e380750d06 0x1fac37e85730372 0x92400288490b2a) (w 0x24d43a485bd0d5e 0x170439b85cd1186 0xfa4420883d107e 0xf442440059042))) (q (q (w 0x15a420f857f0162 0x210442383e9000a 0x170439b8001107e 0xdc0018009023a) (w 0x6001804d0006 0x28a418483150159 0x1603e80408007 0x262e5809d05dd)) (q (w 0xce200ac06b10ad 0x1a940044017993a 0x32cc4174009926a 0xbc03b80428033) (w 0x4200fc079008a 0x10c48782b700d6 0x1e4017801f0272 0x7e0158001008a)))) (q (q (q (w 0x243c008815302e5 0x100c21a82b707fe 0xc2c1af88710c0e 0x10c05c80031282) (w 0x7fc07f80c901de 0x1c1c2de8ac5003e 0x11448b85b500f2 0x10a001c02b0002)) (q (w 0xac09c82b7004a 0x62008c04500f2 0x10f428481690a3e 0x18ec075876304ba) (w 0x662e689f30e0e 0x1ebc40482d11259 0x1c200fc7f70506 0x24d435288e70032))) (q (q (w 0x3bc0ff830b003e 0x40088bd7005e 0x1a9403c81c10056 0xe0228003126a) (w 0x38c464484f91519 0xe0008003008a 0x55c5ed81190261 0x1ac008c7070c76)) (q (w 0x13d44ee80888033 0x7e081807301e6 0xac00181110111 0x20040bb88028007) (w 0x200c00487f68047 0x20041d588088053 0x6c426a402f900e 0x11b40874031836e))))) (q (q (q (q (w 0x234030812f03be 0x45401681568067 0x10a016cdaf0006 0x1d8c03582831afa) (w 0x4088811502ae 0xb400187070c76 0x7401080908007 0xac022801e803b)) (q (w 0x14409e8060803f 0x964652821304e2 0x1a4403580910322 0x45402285bd10d2) (w 0x494066815d01d6 0x7c00780b1003a 0x37200ec0030056 0x2a00fc4010616))) (q (q (w 0x123c067402180ba 0x5740df84a3033a 0xc00e800f005b 0x2a2001c02b0002) (w 0x3b400ec36f0bfe 0x74019402b8206 0xd1450d802b0206 0x2e8407d811701e6)) (q (w 0x400180450a36 0xc1c29f401d895a 0x25041d78b430806 0x6406e80c90616) (w 0x1c1c56280010006 0x7a015c111003a 0xf0400880eb00d6 0x4443838ac50046)))) (q (q (q (w 0x70400c832e8023 0x74000802b0022 0xc1d28e3a8023 0xc04180110002) (w 0xe00080030146 0x317c2ad821104cd 0x46022806100de 0x35400887f1022d)) (q (w 0xdc256875f027e 0x1140018001001a 0x4603780d0801b 0x9a4083810114d1) (w 0x2042ad800b027e 0x19e413881ff040a 0x47415b8229116e 0x4406880f9006e))) (q (q (w 0x46001811d001a 0x99c13888b70251 0x1ac0ab815901a6 0x47403c807d0086) (w 0x6615b87070c76 0x640398b77027d 0x34400685e70ab6 0x10a00cc003023a)) (q (w 0x19e40ff8081002a 0xadc00c82d70452 0xdc006811d01a2 0xc02680110006) (w 0x5601689328023 0x3400080110146 0x2e1407f85628023 0xc08e80790086))))))) (q (q (q (q (q (w 0x1fc400083a501b2 0x600680110006 0x1de402e8bf102ad 0x474021813500d6) (w 0x408a800d0006 0x46383863b00f2 0x99a00cc04f0081 0x156c197821111a2)) (q (w 0x4383863b0032 0x66001800d0022 0x3c2ad80bf0109 0x408a80190282) (w 0x253a007c0030022 0x8a433c81ff15fe 0x4540ba87070c76 0x44006800f0002))) (q (q (w 0x16401089328033 0xc000811d0032 0x47402c813e8033 0x32c00180190002) (w 0x342558003001e 0x13400180110fe2 0xe4c12f40018006 0x155c496877f1042)) (q (w 0x33942ac8d4303fe 0x1abc15b8025116e 0x1cdc47b80870b7a 0xf22001c4b90b82) (w 0x2b141d789590782 0xc036400d8e0e 0x3418580ee8007 0x400188f90ef2)))) (q (q (q (w 0x4a46b8400381ea 0x179c014800901d6 0x142c2e94009856e 0xc2c00b80090452) (w 0x2b1415b802501de 0x1d4c01740098e0e 0x463a987f6801f 0x4416887531011)) (q (w 0x1b2007c2d7001e 0xc01f80f50012 0xe07a8003002a 0xc5c5eb8dc509ad) (w 0xc09a8009826e 0x2dc07a8001095e 0x12001c0730002 0x1fea002c003008a))) (q (q (w 0x22c672401183fa 0x3bc26e812b00ce 0x44006830b1806 0x16f449a86910e92) (w 0x5aa006c0f3008a 0x3c141819d193a 0x3402287070c76 0xc1098559000a)) (q (w 0x59408040058002 0x424163400d91f2 0x156400a800c801f 0x2dc00280450002) (w 0x327456540058002 0x360c1810906a6 0x18c008c027065d 0x2ec0074015800a))))) (q (q (q (q (w 0xc41198557016a 0x540ae8dc10422 0x2dc00280030002 0x52c00040038002) (w 0x1142578003000b 0x40898002801f 0xe00080b7001e 0x2024007c4550fc1)) (q (w 0x17402082d7065a 0x4540008009026a 0x114257800300fe 0x1e0038568802b) (w 0x1c16b800f1b29 0x4004813500ba 0x5402284af022a 0x12bc00240078006))) (q (q (w 0x405b8007008a 0x7fc059800c800b 0x370410880310016 0xcbc03580530ef2) (w 0xc4aa80b1056e 0x1e00280010236 0x25c0a38a1d015d 0x26070808d021a)) (q (w 0x1db435484030531 0x32740c080130ec2 0x1c0b980f10db2 0x2c62f81ff0166) (w 0x1de46e082110062 0x45466d832f00a6 0x2c400482b7024e 0x1400180010236)))) (q (q (w 0x46c058800905c2 0x1e00280030002 0x17402d811b0015 0x1c00880408013) (w 0x1154308400b800a 0x200c40088090a3e 0x2400582d7065a 0xc08a8001024e)) (q (w 0x140898007000a 0x2c449940078002 0x1400180010236 0x15400080b7000e) (w 0x801b0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4045,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1196,(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z347 u79 79),Z1413,Z2453,Z3553⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),Z2706,Z3773⟩,⟨(R (R Z824 u79 79) u96 96),(R (R u103 Z2008 103) u119 119),Z2947,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4070 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1254,Z2243,(R u63 Z3273 63)⟩,⟨Z406,(R (R Z1473 u31 31) u61 61),Z2499,Z3604⟩,⟨(R u15 Z632 15),(R u34 Z1802 34),Z2756,Z3813⟩,⟨(R u84 Z952 84),(R u103 Z2043 103),Z2989,Z3935⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4136,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1302 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3359⟩,⟨(R u65 Z450 65),Z1506,(R (R Z2616 u55 55) u59 59),Z3644⟩,⟨Z715,(R Z1875 u39 39),Z2859,Z3847⟩,⟨Z1023,(R u45 (R u43 Z2076 43) 45),(R Z3068 u107 107),Z3958⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1382,Z2349,Z3465⟩,⟨(R u43 Z522 43),(R (R (R Z1552 u86 86) u90 90) u96 96),Z2653,Z3738⟩,⟨(R u15 Z779 15),(R u98 Z1938 98),(R (R Z2909 u119 119) u128 128),Z3876⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3121,(R (R Z4019 u23 23) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4049,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u84 Z1214 84),(R u43 Z2227 43),(R Z3229 u128 128)⟩,⟨Z373,(R u84 Z1428 84),(R Z2459 u47 47),Z3572⟩,⟨Z612,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),Z2025,(R Z2959 u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4075 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1273,Z2266,Z3319⟩,⟨(R u1 Z420 1),Z1490,Z2525,Z3616⟩,⟨(R u45 Z638 45),(R u98 Z1826 98),Z2767,Z3826⟩,⟨Z963,(R u103 Z2047 103),Z2994,Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1341,(R u45 Z2330 45),Z3397⟩,⟨(R Z483 u2 2),Z1512,Z2624,Z3690⟩,⟨Z720,Z1905,Z2875,Z3858⟩,⟨(R Z1046 u23 23),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3088,Z3983⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4162,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R Z1389 u95 95),Z2369,Z3491⟩,⟨(R u43 (R u15 Z530 15) 43),Z1623,(R Z2673 u20 20),Z3745⟩,⟨(R u15 Z783 15),(R u98 Z1948 98),Z2920,Z3881⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3194,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1232 u86 86) u96 96),(R u43 Z2231 43),(R u63 Z3265 63)⟩,⟨Z384,Z1447,Z2474,Z3579⟩,⟨Z616,(R Z1769 u39 39),Z2736,Z3794⟩,⟨Z917,Z2029,(R Z2964 u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,(R (R Z1282 u81 81) u90 90),(R Z2270 u107 107),Z3325⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3620⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1836 98),Z2779,Z3831⟩,⟨(R u84 (R u82 Z999 82) 84),Z2054,(R (R Z3016 u90 90) u114 114),Z3945⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1355,(R u45 Z2335 45),Z3439⟩,⟨(R (R Z510 u66 66) u90 90),Z1516,Z2640,Z3718⟩,⟨(R u15 Z725 15),(R u34 Z1916 34),(R Z2882 u55 55),Z3862⟩,⟨Z1069,(R u34 Z2122 34),(R Z3094 u59 59),Z4005⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4166,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1394,Z2375,Z3498⟩,⟨Z546,(R Z1630 u31 31),Z2681,Z3759⟩,⟨(R u15 Z787 15),(R u103 Z1989 103),(R (R Z2933 u59 59) u61 61),Z3885⟩,⟨Z1167,(R u98 Z2163 98),(R Z3198 u61 61),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1242,Z2236,(R u63 Z3269 63)⟩,⟨Z402,Z1464,(R Z2485 u128 128),Z3593⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1796 u97 97) u107 107),(R (R Z2750 u119 119) u125 125),Z3803⟩,⟨(R u84 Z948 84),(R u103 Z2039 103),Z2971,Z3926⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4099,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u18 Z1293 18),(R u45 Z2283 45),Z3335⟩,⟨(R u65 Z443 65),Z1501,Z2594,Z3637⟩,⟨Z695,Z1850,Z2793,Z3839⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2064,(R u127 Z3051 127),Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1367 u31 31) u59 59),Z2342,Z3460⟩,⟨(R u15 Z517 15),Z1525,(R Z2645 u119 119),Z3724⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1924 34),Z2901,Z3868⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2132 34),Z3111,Z4013⟩⟩,⟨⟨(R u103 Z333 103),Z1401,Z2435,Z3517⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),(R u84 Z2692 84),Z3763⟩,⟨Z814,(R u103 Z1999 103),Z2940,(R Z3900 u23 23)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u43 Z2185 43),Z3220,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,Z2223,(R (R Z3225 u125 125) u128 128)⟩,⟨Z353,(R Z1415 u20 20),(R Z2456 u47 47),Z3559⟩,⟨Z590,(R u98 Z1735 98),Z2710,Z3774⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u103 Z2009 103) u119 119),Z2952,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4071 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1256,Z2261,(R u63 Z3274 63)⟩,⟨(R u1 Z411 1),Z1478,Z2511,Z3613⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1810 34),Z2757,Z3816⟩,⟨Z960,(R u103 Z2044 103),Z2990,Z3936⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1303 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3375⟩,⟨(R u65 Z452 65),Z1507,(R (R Z2619 u55 55) u59 59),Z3651⟩,⟨Z717,(R u103 Z1881 103),Z2870,Z3848⟩,⟨Z1032,(R u45 (R u43 Z2077 43) 45),Z3071,Z3959⟩⟩,⟨⟨⟨Z275,Z4159,Z275,Z275⟩,Z1383,Z2355,Z3467⟩,⟨(R u15 Z524 15),Z1617,Z2655,Z3739⟩,⟨(R u15 Z780 15),(R u98 Z1942 98),(R (R Z2910 u119 119) u128 128),Z3878⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),(R Z3122 u128 128),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4050 u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u84 Z1215 84),(R u43 Z2228 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z374,(R u84 Z1429 84),(R Z2460 u47 47),Z3574⟩,⟨Z613,Z1746,(R (R Z2726 u55 55) u61 61),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),Z2026,(R Z2960 u125 125),Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4076 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1274,Z2267,Z3321⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3617⟩,⟨Z650,(R u98 Z1827 98),Z2768,Z3828⟩,⟨(R Z969 u81 81),Z2051,Z2997,Z3941⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1343,(R u45 Z2331 45),Z3415⟩,⟨Z486,Z1513,Z2628,Z3691⟩,⟨Z721,(R u34 Z1906 34),Z2878,Z3859⟩,⟨Z1063,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3091,Z3985⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,(R Z1390 u95 95),Z2370,Z3493⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z1627 u31 31),Z2678,Z3746⟩,⟨(R u15 Z784 15),(R u98 Z1950 98),Z2921,Z3882⟩,⟨(R u18 Z1095 18),(R u98 Z2158 98),Z3195,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R u43 Z2232 43),(R u63 Z3266 63)⟩,⟨Z387,Z1452,Z2479,Z3582⟩,⟨Z617,(R u103 Z1778 103),Z2745,Z3797⟩,⟨Z937,Z2031,Z2965,Z3923⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4091,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,(R (R Z1285 u81 81) u90 90),(R Z2271 u107 107),Z3327⟩,⟨(R u65 Z437 65),(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3632⟩,⟨Z671,(R u98 Z1837 98),Z2781,Z3833⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2055,(R (R Z3017 u90 90) u114 114),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1363 u31 31) u59 59),(R u45 Z2337 45),Z3451⟩,⟨Z512,Z1519,(R Z2641 u119 119),Z3719⟩,⟨(R u15 Z735 15),(R u34 Z1917 34),(R Z2883 u55 55),Z3863⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2125 34),(R Z3096 u59 59),Z4007⟩⟩,⟨⟨⟨Z329,Z4167,Z329,Z329⟩,Z1395,(R Z2377 u109 109),Z3500⟩,⟨(R (R Z560 u79 79) u107 107),(R Z1631 u31 31),(R u84 Z2682 84),Z3760⟩,⟨Z793,(R u103 Z1991 103),(R (R Z2934 u59 59) u61 61),Z3886⟩,⟨(R Z1176 u95 95),Z2166,(R Z3199 u61 61),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1247,Z2240,(R u63 Z3270 63)⟩,⟨Z403,(R (R Z1469 u31 31) u61 61),(R Z2486 u128 128),Z3595⟩,⟨(R u45 Z628 45),Z1799,(R (R Z2752 u119 119) u125 125),Z3805⟩,⟨(R u84 Z949 84),(R u103 Z2040 103),Z2972,Z3931⟩⟩,⟨⟨⟨Z185,Z4101,Z185,Z185⟩,(R u18 Z1296 18),(R u45 Z2285 45),Z3337⟩,⟨(R u65 Z446 65),Z1502,Z2597,Z3639⟩,⟨Z701,Z1852,(R (R Z2802 u86 86) u114 114),Z3840⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u45 (R u43 Z2065 43) 45),(R u127 Z3055 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1370,Z2343,Z3462⟩,⟨(R u15 Z518 15),Z1536,(R Z2646 u119 119),Z3733⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1932 98),Z2904,Z3873⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),(R Z3118 u128 128),Z4015⟩⟩,⟨⟨(R u103 Z336 103),Z1404,Z2446,Z3521⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R u84 Z2693 84),Z3764⟩,⟨Z816,(R u103 Z2002 103),Z2941,Z3901⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3221,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1202,(R u43 Z2224 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z356,(R Z1418 u20 20),(R Z2457 u47 47),Z3560⟩,⟨Z602,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3784⟩,⟨(R (R Z828 u79 79) u96 96),(R (R u103 Z2010 103) u119 119),Z2953,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4073 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1259,Z2262,Z3317⟩,⟨(R u1 Z414 1),Z1479,Z2512,Z3614⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1811 34),Z2761,Z3817⟩,⟨Z961,(R u103 Z2045 103),Z2991,Z3937⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4138,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1305 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3382⟩,⟨Z455,Z1509,(R (R Z2620 u55 55) u59 59),Z3661⟩,⟨Z718,(R u103 Z1894 103),Z2871,Z3849⟩,⟨Z1043,(R u43 Z2080 43),Z3085,Z3960⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1387,Z2367,Z3488⟩,⟨(R u43 (R u15 Z525 15) 43),Z1618,Z2664,Z3741⟩,⟨(R u15 Z781 15),(R u98 Z1943 98),(R Z2911 u128 128),Z3879⟩,⟨(R u18 Z1088 18),(R u98 Z2152 98),(R Z3123 u128 128),(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1218,(R u43 Z2229 43),(R u127 Z3258 127)⟩,⟨Z380,Z1430,Z2465,Z3575⟩,⟨Z614,(R u43 Z1754 43),Z2732,Z3792⟩,⟨(R u18 (R u1 Z840 1) 18),Z2027,(R Z2961 u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4077 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1277,Z2268,Z3323⟩,⟨(R u1 Z423 1),(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3618⟩,⟨Z652,(R u98 Z1828 98),Z2776,Z3829⟩,⟨(R u84 (R u82 Z997 82) 84),Z2052,Z3003,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1344,(R u45 Z2332 45),Z3432⟩,⟨Z498,Z1514,Z2635,Z3692⟩,⟨Z722,(R u34 Z1910 34),(R Z2880 u55 55),Z3860⟩,⟨Z1064,Z2117,(R Z3092 u59 59),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4164,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1392 u95 95),Z2371,Z3495⟩,⟨(R u43 Z532 43),(R Z1628 u31 31),Z2679,Z3756⟩,⟨(R u15 Z785 15),(R u103 Z1986 103),Z2922,Z3883⟩,⟨Z1156,(R u98 Z2160 98),Z3196,(R Z4030 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,(R u43 Z2233 43),(R u63 Z3267 63)⟩,⟨Z388,Z1453,(R Z2482 u128 128),Z3589⟩,⟨Z618,(R u103 Z1779 103),(R (R Z2747 u119 119) u125 125),Z3799⟩,⟨(R (R Z938 u20 20) u23 23),(R Z2033 u39 39),Z2966,Z3924⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,(R (R Z1286 u81 81) u90 90),(R Z2273 u107 107),Z3328⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3633⟩,⟨Z674,(R u98 Z1839 98),Z2782,Z3835⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2057,(R u127 Z3045 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1364 u31 31) u59 59),(R u45 Z2339 45),Z3456⟩,⟨(R u15 Z513 15),Z1520,(R Z2642 u119 119),Z3721⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1918 34),(R Z2884 u55 55),Z3864⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 Z2128 34),Z3099,Z4009⟩⟩,⟨⟨(R u103 Z330 103),Z1398,(R Z2380 u109 109),Z3505⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),Z2690,Z3761⟩,⟨Z796,(R u103 Z1993 103),(R (R Z2935 u59 59) u61 61),Z3895⟩,⟨(R (R Z1177 u95 95) u119 119),(R u43 Z2172 43),(R Z3200 u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1248,Z2241,(R u63 Z3271 63)⟩,⟨Z404,(R (R Z1470 u31 31) u61 61),(R Z2487 u128 128),Z3596⟩,⟨(R u15 Z630 15),(R u34 Z1800 34),Z2753,Z3806⟩,⟨(R u84 Z950 84),(R u103 Z2041 103),Z2977,Z3932⟩⟩,⟨⟨⟨Z194,Z4133,Z194,Z194⟩,(R u18 Z1297 18),(R u45 Z2294 45),Z3339⟩,⟨(R u65 Z447 65),Z1503,Z2604,Z3641⟩,⟨Z703,(R u45 Z1860 45),(R (R Z2804 u86 86) u114 114),Z3841⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u43 Z2067 43),(R u127 Z3057 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1371,Z2344,Z3463⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2647,Z3735⟩,⟨Z777,(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3874⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),(R Z3119 u128 128),(R Z4017 u23 23)⟩⟩,⟨⟨(R u103 Z342 103),Z1406,Z2448,Z3524⟩,⟨Z568,(R u34 Z1719 34),(R Z2694 u114 114),Z3765⟩,⟨Z818,(R (R u103 Z2005 103) u119 119),Z2942,Z3902⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3222,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1205 u20 20) u23 23),(R u43 Z2226 43),(R (R Z3227 u125 125) u128 128)⟩,⟨Z363,(R Z1420 u20 20),(R Z2458 u47 47),Z3561⟩,⟨Z603,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z2958,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4074 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1260,Z2265,Z3318⟩,⟨(R u1 Z417 1),Z1481,Z2513,Z3615⟩,⟨(R u45 Z637 45),(R u34 Z1813 34),Z2762,Z3823⟩,⟨Z962,(R u103 Z2046 103),Z2992,Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4139,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),Z2329,Z3385⟩,⟨Z459,Z1510,Z2623,Z3670⟩,⟨Z719,(R (R Z1903 u97 97) u109 109),Z2872,Z3854⟩,⟨(R Z1044 u23 23),(R u45 Z2083 45),Z3087,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4161,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1388 u95 95),Z2368,Z3489⟩,⟨(R u15 Z529 15),Z1620,(R Z2670 u20 20),Z3742⟩,⟨(R u15 Z782 15),(R u98 Z1944 98),Z2912,Z3880⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3177,(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4056,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1227 84),(R u43 Z2230 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z383,(R u84 Z1440 84),Z2472,Z3578⟩,⟨Z615,(R u43 Z1766 43),Z2733,Z3793⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2028,(R Z2963 u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,Z2269,Z3324⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3619⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1829 98),Z2778,Z3830⟩,⟨(R u84 (R u82 Z998 82) 84),Z2053,(R (R Z3015 u90 90) u114 114),Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4145,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1349,(R u45 Z2333 45),Z3437⟩,⟨(R (R Z509 u66 66) u90 90),Z1515,Z2636,Z3716⟩,⟨Z723,(R u34 Z1911 34),(R Z2881 u55 55),Z3861⟩,⟨Z1065,(R u34 Z2119 34),(R Z3093 u59 59),Z3999⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4165,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1393 u95 95),Z2374,Z3496⟩,⟨Z541,(R Z1629 u31 31),(R u84 Z2680 84),Z3758⟩,⟨(R u15 Z786 15),(R u103 Z1988 103),Z2932,Z3884⟩,⟨Z1158,(R u98 Z2161 98),Z3197,(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1239,Z2235,(R u63 Z3268 63)⟩,⟨Z392,Z1455,(R Z2484 u128 128),Z3591⟩,⟨(R u15 Z621 15),(R u103 Z1791 103),(R (R Z2748 u119 119) u125 125),Z3800⟩,⟨(R (R Z940 u20 20) u23 23),(R Z2034 u39 39),Z2969,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4097,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u18 Z1290 18),(R u45 Z2281 45),Z3333⟩,⟨(R u65 Z441 65),Z1500,(R u34 (R u18 Z2561 18) 34),Z3635⟩,⟨Z694,(R u98 Z1840 98),Z2787,Z3837⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2063,(R u127 Z3049 127),Z3952⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1366 u31 31) u59 59),Z2341,Z3458⟩,⟨(R u43 Z516 43),Z1521,(R Z2643 u119 119),Z3722⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1922 34),Z2897,Z3866⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2131 34),Z3105,Z4011⟩⟩,⟨⟨Z332,Z1400,(R u127 (R u103 Z2416 103) 127),Z3506⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),(R u84 Z2691 84),Z3762⟩,⟨Z797,(R u103 Z1995 103),(R (R Z2938 u59 59) u61 61),Z3896⟩,⟨(R Z1178 u119 119),(R u43 Z2174 43),(R Z3201 u61 61),(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4065 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1251,Z2242,(R u63 Z3272 63)⟩,⟨Z405,(R (R Z1471 u31 31) u61 61),Z2488,Z3602⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1801 34),Z2755,Z3810⟩,⟨(R u84 Z951 84),(R u103 Z2042 103),Z2978,Z3934⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4135,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1299 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3341⟩,⟨(R u65 Z449 65),Z1504,(R (R Z2615 u55 55) u59 59),Z3642⟩,⟨Z713,(R u45 Z1872 45),(R (R Z2805 u86 86) u114 114),Z3845⟩,⟨(R u84 Z1021 84),(R u45 Z2070 45),(R u127 Z3062 127),Z3957⟩⟩,⟨⟨⟨Z244,Z4157,Z244,Z244⟩,Z1381,Z2345,Z3464⟩,⟨(R u43 Z521 43),(R (R (R Z1548 u86 86) u90 90) u96 96),Z2652,Z3737⟩,⟨(R u15 Z778 15),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3875⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),(R Z3120 u128 128),(R Z4018 u23 23)⟩⟩,⟨⟨(R u103 Z345 103),Z1407,Z2450,Z3546⟩,⟨Z575,(R u34 Z1723 34),Z2700,Z3771⟩,⟨Z821,(R (R u103 Z2007 103) u119 119),Z2946,(R Z3903 u96 96)⟩,⟨Z1182,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3223,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
