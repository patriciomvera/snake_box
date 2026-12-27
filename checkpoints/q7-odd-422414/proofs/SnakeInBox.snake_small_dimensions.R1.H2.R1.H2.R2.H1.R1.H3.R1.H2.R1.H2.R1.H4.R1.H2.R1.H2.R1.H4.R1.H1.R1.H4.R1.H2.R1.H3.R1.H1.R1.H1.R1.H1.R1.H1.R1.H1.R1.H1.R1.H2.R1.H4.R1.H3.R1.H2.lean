import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469531676) (lf 90119) (lf 90119)) (lf 11745435793) (lf 62127843434513) (lf 8389566579)) (node (node (lf 113811198697611) (lf 15369453626) (lf 113811198697611) (lf 113811198697611)) (lf 100617327796375) (lf 729161) (lf 3195139)) (node (lf 3959660571) (lf 68723839311901) (lf 123709890961617) (lf 3162439)) (node (lf 1876149) (lf 7047159881) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 63225878454323) (lf 123709085573265) (lf 16577880295)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (lf 4362543157) (lf 14967087259) (lf 3391773)) (node (lf 103914654638235) (lf 139101174472877) (lf 1089997568963535010) (lf 3342675)) (node (lf 8486322021408760414342) (lf 12175328511995280900106) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 16309199059) (lf 68727329366077)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 864792845495894168) (lf 53332555767837) (lf 3309867)) (node (lf 157231907782670) (lf 106115490054304) (lf 1612345848116068390) (lf 3162467)) (node (lf 10994736873683535806474) (lf 7315628109) (lf 1657395039200706664) (lf 113259361976336))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 12685090997) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 100065759912070) (lf 131956831289446) (lf 100065759912070) (lf 100065759912070)) (lf 103366643826858) (lf 139103322218709) (lf 3522875)) (node (lf 417827) (lf 6912811079) (lf 7047274537) (lf 3457387)) (node (lf 1417387) (lf 1504246261309030414) (lf 1666395090623021106) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 15369207836) (lf 1335431) (lf 1335431)) (lf 16174669969) (lf 62128917192777) (lf 8389566549)) (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 1107986675685277846) (lf 6510288969) (lf 3293443)) (node (lf 102814874558611) (lf 106115557187765) (lf 8302034753247350751392) (lf 3162443)) (node (lf 10846928731713944436742) (lf 15638012103) (lf 129758144315562) (lf 3342709))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 63225878437907) (lf 132505178579089) (lf 7852597337)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 4362543129) (lf 14967005387) (lf 3473695)) (node (lf 121506572181645) (lf 7084401006900703232156) (lf 860261) (lf 3539287)) (node (lf 7046766631) (lf 13758980235) (lf 139104127639725) (lf 3408255))) (node (node (node (lf 2885902347) (lf 12886327360) (lf 2885902347) (lf 2885902347)) (lf 8929043885775664726162) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 3691192343) (lf 138553498501216) (lf 3691192343) (lf 3691192343)) (lf 33539064487963) (lf 68725718556701) (lf 3359031)) (node (lf 106113677893777) (lf 811075) (lf 135805190037671) (lf 3359079)) (node (lf 129204227498123) (lf 13758980237) (lf 13577380161132188991568) (lf 126453501706256))) (node (node (node (lf 1140973579) (lf 12214640694) (lf 1140973579) (lf 1140973579)) (lf 9002857885867424759956) (lf 5973270551) (lf 1056893)) (node (node (lf 10330573028832560988180) (lf 133056611369066) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1548349) (lf 139103322218653) (lf 3408193)) (node (lf 1466531) (lf 127007486189767) (lf 132506789404873) (lf 3309933)) (node (lf 1941677) (lf 999913480378728646) (lf 134706483716275) (lf 15369175064)))) (node (node (node (node (lf 89070240874630) (lf 133051376877596) (lf 89070240874630) (lf 89070240874630)) (lf 12953395345) (lf 101553901283135817486237712) (lf 139104664576181)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 123709622395033) (lf 3482023)) (node (lf 12550643867) (lf 103916399665309) (lf 1013430876934635680) (lf 3440975)) (node (lf 100616656707719) (lf 14027399305) (lf 62129722712141) (lf 3449251))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 102816619602099) (lf 132506252353681) (lf 7047159865)) (node (node (lf 7748434236364146507923) (lf 15369617486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974297) (lf 122060556353738) (lf 3195173)) (node (lf 8117414155484147122316) (lf 1581121) (lf 1908965) (lf 3293533)) (node (lf 15637749927) (lf 15772246155) (lf 139104127393965) (lf 3539327))) (node (node (node (lf 13624254603) (lf 1425509) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 7852466261) (lf 139104664527069)) (node (node (lf 188435) (lf 15705350250) (lf 188435) (lf 188435)) (lf 1414163272303001626) (lf 15101305037) (lf 3178809)) (node (lf 123705863905425) (lf 1745097) (lf 1108013067185963174) (lf 3178857)) (node (lf 129205167022219) (lf 15906611405) (lf 132506990739664) (lf 138548129792016))) (node (node (node (lf 5301723147) (lf 131953610063926) (lf 5301723147) (lf 5301723147)) (lf 1396146674501828646) (lf 188022394503190) (lf 1056881)) (node (node (lf 7969714099905612644488) (lf 138554706460786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 15101321423) (lf 3522881)) (node (lf 1384611) (lf 113263121064070) (lf 1080992018976014504) (lf 3408241)) (node (lf 11745452199) (lf 999912930287337614) (lf 135805995212979) (lf 133051108442136)))) (node (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 1080959579624636560) (lf 123709085573321) (lf 1135041812513980596)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 4362543159) (lf 119311240331416) (lf 3244303)) (node (lf 1286173) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3211601)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 133603213615283) (lf 1728595) (lf 1693417238545760312)) (node (node (lf 117108257235091) (lf 133054732320846) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703129) (lf 120960373571738) (lf 3326245)) (node (lf 157231907782670) (lf 175930450911288) (lf 57731273482311) (lf 3440993)) (node (lf 15637881001) (lf 6241755211) (lf 9298240007367613317292) (lf 11678122000))) (node (node (node (lf 11476885643) (lf 16107552880) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 16443416787) (lf 139104597409980)) (node (node (lf 100615582834835) (lf 16242221170) (lf 100615582834835) (lf 100615582834835)) (lf 103916399648923) (lf 14832803997) (lf 3359035)) (node (lf 1008894837687255184) (lf 1876181) (lf 1908841) (lf 3342697)) (node (lf 1417261) (lf 44535523106831) (lf 64329148424243) (lf 11678187544))) (node (node (node (lf 113809185431691) (lf 12482797626) (lf 113809185431691) (lf 113809185431691)) (lf 101717107957927) (lf 729173) (lf 8657969217)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 12987084341976316444752) (lf 3227973)) (node (lf 1482921) (lf 5973286983) (lf 1630362445917274154) (lf 3506545)) (node (lf 12953444525) (lf 53331750412361) (lf 1108019665060905138) (lf 11678220316))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174669993) (lf 62128917192781) (lf 7852679253)) (node (node (lf 113811198697607) (lf 126456320278586) (lf 113811198697607) (lf 113811198697607)) (lf 135801968418967) (lf 729113) (lf 3227907)) (node (lf 3959644179) (lf 68723570810909) (lf 123709890896033) (lf 3211591)) (node (lf 1026919682631073954) (lf 99135754527527676485877768) (lf 129207851638955) (lf 3506547))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (lf 32439284424723) (lf 132505178595473) (lf 16577880247)) (node (node (lf 14161191059) (lf 1876035) (lf 14161191059) (lf 14161191059)) (lf 3825639449) (lf 14832787659) (lf 3359007)) (node (lf 121506840682651) (lf 139101174472861) (lf 1089999767986790562) (lf 3359063)) (node (lf 1384489) (lf 13893214411) (lf 132507057873101) (lf 3441021))) (node (node (node (lf 1812062219) (lf 16912769148) (lf 1812062219) (lf 1812062219)) (lf 133603213598867) (lf 14295916691) (lf 68727329235005)) (node (node (lf 1237015) (lf 128657893703776) (lf 1237015) (lf 1237015)) (lf 864792845361676440) (lf 68725987057741) (lf 3162419)) (node (lf 88521223381137) (lf 581699) (lf 1612345298024710182) (lf 3260771)) (node (lf 102816082665643) (lf 14027432139) (lf 1657386792527921232) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 12214362166) (lf 112710479126669) (lf 112710479126669)) (lf 16443187381) (lf 9003002018649834406036) (lf 3129472)) (node (node (lf 100065692762246) (lf 133056342933606) (lf 100065692762246) (lf 100065692762246)) (lf 103366643826842) (lf 123709890928797) (lf 3326269)) (node (lf 811043) (lf 6912860231) (lf 7584161865) (lf 3539307)) (node (lf 12684992683) (lf 1504245711217672206) (lf 135806129692883) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 12953428113) (lf 53331750363153) (lf 8389566517)) (node (node (lf 10805715087) (lf 138550948364346) (lf 10805715087) (lf 10805715087)) (lf 1107986675685179542) (lf 6510288921) (lf 3326211)) (node (lf 10537361555) (lf 106115557187757) (lf 1013431976714764448) (lf 3342667)) (node (lf 10847144904496058220550) (lf 13490512009) (lf 129207784521898) (lf 3252619))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (lf 92484965266054652776169490) (lf 132506252353737) (lf 7852597305)) (node (node (lf 12013756563) (lf 16241279043) (lf 12013756563) (lf 12013756563)) (lf 3825541145) (lf 14967005339) (lf 3490079)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 893029) (lf 3178845)) (node (lf 7046897705) (lf 15772278987) (lf 130307900154029) (lf 3441023))) (node (node (node (lf 5033385995) (lf 1425475) (lf 5033385995) (lf 5033385995)) (lf 8929061900174174208146) (lf 5973385299) (lf 14020102025498824769596)) (node (node (lf 204823) (lf 15435874405) (lf 204823) (lf 204823)) (lf 33539064422427) (lf 12839366271999003951132) (lf 3424567)) (node (lf 123705863938193) (lf 696393) (lf 127008828350631) (lf 3424615)) (node (lf 102816082649227) (lf 14832771277) (lf 132507057856721) (lf 128652524994576))) (node (node (node (lf 1140973575) (lf 15369420854) (lf 1140973575) (lf 1140973575)) (lf 1499191) (lf 5570617367) (lf 8658067569)) (node (node (lf 10330573028832560988168) (lf 138554169589866) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35738222026805) (lf 139103053717661) (lf 3440961)) (node (lf 1859747) (lf 113812943986823) (lf 132506789404841) (lf 3342701)) (node (lf 12684992653) (lf 936862535504150670) (lf 134706483585203) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 16174817449) (lf 123709085573325) (lf 134706483601589)) (node (node (lf 1812127763) (lf 12885729344) (lf 1812127763) (lf 1812127763)) (lf 3825655861) (lf 123159866671304) (lf 3514795)) (node (lf 12550627475) (lf 139100906021045) (lf 1859683) (lf 3457359)) (node (lf 127005875314855) (lf 15638143177) (lf 62129722712109) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100617462112403) (lf 8265082710607389065360) (lf 1693423836420964440)) (node (node (lf 1220629) (lf 126457662455886) (lf 1220629) (lf 1220629)) (lf 106115288719529) (lf 999920077649821850) (lf 3227941)) (node (lf 8117414157133615890572) (lf 1441222253865304120) (lf 1941733) (lf 3318163)) (node (lf 1515689) (lf 1053955576194228362) (lf 9298240007368016167116) (lf 83572547584016))) (node (node (node (lf 10403045515) (lf 1876142) (lf 10403045515) (lf 10403045515)) (lf 4094107701) (lf 7852499029) (lf 139104664395965)) (node (node (lf 3691175943) (lf 16107044965) (lf 3691175943) (lf 3691175943)) (lf 1414163272302936090) (lf 16980386013) (lf 3211577)) (node (lf 123708011454617) (lf 1876169) (lf 1044962122311188646) (lf 3211625)) (node (lf 6862972516324592599178) (lf 15906480269) (lf 1990771) (lf 85772107743256))) (node (node (node (lf 5301723143) (lf 133053121708086) (lf 5301723143) (lf 5301723143)) (lf 1396146674501828630) (lf 188021991850006) (lf 1056865)) (node (lf 7969822190145161576596) (lf 68723570860085) (lf 1827023) (lf 3547567)) (node (lf 1417379) (lf 126457260597382) (lf 1925227) (lf 3441009)) (node (lf 11745452175) (lf 1712209) (lf 133605898215603) (lf 138548666662936)))) (node (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 1080969475229286544) (lf 132505178595529) (lf 1103514964915290292)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 3825655849) (lf 123159866572952) (lf 3424537)) (node (lf 33537051025429) (lf 106115557138589) (lf 106994141370980030466244642) (lf 3162451)) (node (lf 127005338427527) (lf 1663051) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 16107462768) (lf 110511187435657) (lf 110511187435657)) (lf 133602810945683) (lf 7718215763) (lf 1693423835615526968)) (node (node (lf 99516339626131) (lf 138552290541646) (lf 99516339626131) (lf 99516339626131)) (lf 106115288604825) (lf 122059885199514) (lf 3211559)) (node (lf 19193348118) (lf 12953559225) (lf 57731273252903) (lf 3490145)) (node (lf 1400875) (lf 7315497035) (lf 1974385) (lf 100065222246416))) (node (node (node (lf 13624369291) (lf 16241770610) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 14832836821) (lf 139104597278908)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 103916399583387) (lf 16980353229) (lf 3391803)) (node (lf 1008911880453062800) (lf 125358554317000) (lf 7584161895) (lf 3359083)) (node (lf 4094009387) (lf 43435743043599) (lf 1666395641519816786) (lf 100065759117336))) (node (node (node (lf 96216999387271) (lf 113262180548666) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957911) (lf 6510288969) (lf 8657838145)) (node (lf 1269787) (lf 68723839311925) (lf 1585337444088905816) (lf 3260741)) (node (lf 1876137) (lf 7047028807) (lf 1630361895557480490) (lf 3539313)) (node (lf 11745468561) (lf 62127843434569) (lf 1099011914909499570) (lf 100066027552796))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 12953444497) (lf 53331750395921) (lf 7852679221)) (node (node (lf 783705509597364358) (lf 128655343566906) (lf 783705509597364358) (lf 783705509597364358)) (lf 828762948696850582) (lf 6510288981) (lf 3260675)) (node (lf 3959644171) (lf 68723570745373) (lf 123709622460577) (lf 3342663)) (node (lf 1368103) (lf 14027399367) (lf 129758144512202) (lf 3539315))) (node (node (node (lf 11208302727) (lf 13825064995) (lf 11208302727) (lf 11208302727)) (lf 63225878470707) (lf 132506252353741) (lf 16577781943)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 35737953443865) (lf 14832787611) (lf 3408159)) (node (lf 121506840682645) (lf 139100905971869) (lf 1876069) (lf 3424599)) (node (lf 3825541159) (lf 129206509478091) (lf 132507057873069) (lf 3359103))) (node (node (node (lf 2885804043) (lf 12215238710) (lf 2885804043) (lf 2885804043)) (lf 6863008549520194945170) (lf 16309182611) (lf 68726792364093)) (node (node (lf 1677910035) (lf 131956428636256) (lf 1677910035) (lf 1677910035)) (lf 1531963) (lf 53332555702301) (lf 3277107)) (node (lf 106113677893785) (lf 614467) (lf 135805324288199) (lf 3309923)) (node (lf 129204361732267) (lf 14832738507) (lf 1657395039200706640) (lf 9664503824))) (node (node (node (lf 918828891648401546) (lf 113261912113206) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685058197) (lf 5973368903) (lf 2023647)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 103366643761306) (lf 139103322218701) (lf 3350935)) (node (lf 1368227) (lf 5302181895) (lf 7584161833) (lf 3178861)) (node (lf 15906218155) (lf 114912858300615) (lf 135806129692851) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 16174817453) (lf 62127843385361) (lf 112434676543674628493180980)) (node (node (lf 114908697043081) (lf 12885450816) (lf 114908697043081) (lf 114908697043081)) (lf 1107986125593821334) (lf 5973286937) (lf 3350935)) (node (lf 102814874558603) (lf 106115557187741) (lf 1013431976714698912) (lf 3359055)) (node (lf 100617059377319) (lf 14564335817) (lf 1941613) (lf 3375481))) (node (node (node (lf 11208417415) (lf 1876003) (lf 11208417415) (lf 11208417415)) (lf 92487031301390908245950482) (lf 123709085524113) (lf 7852466233)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (lf 94298575369917379513745432) (lf 14966939803) (lf 3522847)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 958565) (lf 3244381)) (node (lf 1384615) (lf 13893197963) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 5033517067) (lf 13825851470) (lf 5033517067) (lf 5033517067)) (lf 1482805) (lf 6241820755) (lf 14020102025498287898684)) (node (node (lf 3691192343) (lf 15436914790) (lf 3691192343) (lf 3691192343)) (lf 32439015923739) (lf 12839492372788570325020) (lf 3506487)) (node (lf 123708011454621) (lf 11953940565911115726914) (lf 135805189808295) (lf 3457383)) (node (lf 129205167055019) (lf 15906513101) (lf 16175177937) (lf 131951059927056))) (node (node (node (lf 43431850270727) (lf 126456051843126) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796951) (lf 188022394601542) (lf 8658067553)) (node (node (lf 88520954929301) (lf 133057014022256) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026797) (lf 139103053652125) (lf 3473729)) (node (lf 434217) (lf 127007486173319) (lf 128108608430249) (lf 3285391)) (node (lf 15906349229) (lf 999913480378728590) (lf 135805995344083) (lf 128653061865496)))) (node (node (node (node (lf 1006706695) (lf 1425443) (lf 1006706695) (lf 1006706695)) (lf 16174620817) (lf 132505178595533) (lf 139104664330421)) (node (node (lf 3422740499) (lf 15369502784) (lf 3422740499) (lf 3422740499)) (lf 35737953558569) (lf 1008925627771322520) (lf 3547567)) (node (lf 12550627467) (lf 103916399599773) (lf 63229100089443) (lf 3490127)) (node (lf 127004935774343) (lf 14564270217) (lf 68726792478797) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 133602945179827) (lf 8855378520966094717072) (lf 1693423836420964408)) (node (node (lf 86321931657363) (lf 128656685744206) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719513) (lf 122060556353690) (lf 3260709)) (node (lf 1812127759) (lf 1441222253865304120) (lf 2007269) (lf 3375457)) (node (lf 1384585) (lf 1679437) (lf 8855504637150434525356) (lf 85771570872336))) (node (node (node (lf 11476787339) (lf 15436464230) (lf 11476787339) (lf 11476787339)) (lf 7852204085) (lf 14564368595) (lf 139104127525053)) (node (node (lf 188423) (lf 16108003440) (lf 188423) (lf 188423)) (lf 1414162721943142426) (lf 15101304989) (lf 3309881)) (node (lf 123708011454609) (lf 1745101) (lf 1108013067185733798) (lf 3260777)) (node (lf 8633859947400709554314) (lf 1695823) (lf 64329148555347) (lf 10200834072))) (node (node (node (lf 9961593089371192508422) (lf 138550679928886) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501730326) (lf 1777753) (lf 1056833)) (node (lf 7969822186296669536392) (lf 68723570860077) (lf 1843297) (lf 3178821)) (node (lf 1482915) (lf 1646665) (lf 1630362445917470794) (lf 3457393)) (node (lf 11745419407) (lf 53331750412365) (lf 1108019665061036242) (lf 10469269532)))) (node (node (node (node (lf 2617434119) (lf 12482723875) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 114912858284177) (lf 9298262528114529304756)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 3825655833) (lf 14967087315) (lf 3522841)) (node (lf 51131384569883) (lf 139101174472885) (lf 133606435250403) (lf 3195219)) (node (lf 127005875298439) (lf 58829174300683) (lf 110016824868412175078228012) (lf 3375485))) (node (node (node (lf 900812294115631238) (lf 16241279011) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816619585683) (lf 7718199315) (lf 2072701)) (node (node (lf 117110136283283) (lf 15033213024) (lf 117110136283283) (lf 117110136283283)) (lf 864792845495992488) (lf 1810525) (lf 3260711)) (node (lf 19193348110) (lf 12953559201) (lf 1612345848116297798) (lf 3514795)) (node (lf 58827831877675) (lf 6241787981) (lf 62129722695761) (lf 102264245534736))) (node (node (node (lf 13624500363) (lf 16912859260) (lf 13624500363) (lf 13624500363)) (lf 12148170901) (lf 16443449557) (lf 139104060407996)) (node (node (lf 83573018345606) (lf 16913309820) (lf 83573018345606) (lf 83573018345606)) (lf 102816351084699) (lf 14832738461) (lf 3440955)) (node (lf 319523) (lf 1630279) (lf 62129454243913) (lf 3391851)) (node (lf 7315234859) (lf 1504246261309063238) (lf 1666395641519816754) (lf 102264782405656))) (node (node (node (lf 113809185431687) (lf 123157785346106) (lf 113809185431687) (lf 113809185431687)) (lf 135802102669491) (lf 794713) (lf 3162371)) (node (lf 1946378259) (lf 35738221912093) (lf 1585337444088905808) (lf 3293509)) (node (lf 1482925) (lf 5973352521) (lf 130307900334283) (lf 3359091)) (node (lf 16174669997) (lf 62128917192783) (lf 1108019114164240562) (lf 102265050841116))))) (node (node (node (node (node (lf 1204359) (lf 10469810204) (lf 1204359) (lf 1204359)) (lf 16174817455) (lf 62127843418129) (lf 68727329415253)) (node (node (lf 927820697673220230) (lf 131953878499386) (lf 927820697673220230) (lf 927820697673220230)) (lf 1107986675685277862) (lf 5973385241) (lf 3285391)) (node (lf 10404224881745549475850) (lf 95507501207548606221221916) (lf 1013431976714764496) (lf 3424585)) (node (lf 56628540153895) (lf 14564270279) (lf 129758144512170) (lf 3309941))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 63225610002451) (lf 123709085556881) (lf 135805928259766)) (node (node (lf 12013723795) (lf 15704342595) (lf 12013723795) (lf 12013723795)) (lf 4362543145) (lf 14832722075) (lf 3440927)) (node (lf 121508719763613) (lf 139100905906333) (lf 827491) (lf 3490135)) (node (lf 2751782921) (lf 15772262603) (lf 139104127639757) (lf 3383707))) (node (node (node (lf 5033287691) (lf 12483674170) (lf 5033287691) (lf 5033287691)) (lf 8929061901273753084066) (lf 133055135768722) (lf 14020102025498824900700)) (node (node (lf 1677910023) (lf 133055940280416) (lf 1677910023) (lf 1677910023)) (lf 33539064487979) (lf 68725987057693) (lf 3309875)) (node (lf 123705863938201) (lf 680003) (lf 135805190037703) (lf 3342691)) (node (lf 129205167038635) (lf 15906480331) (lf 1657395039200673872) (lf 15369109520))) (node (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 5973368855) (lf 2015454)) (node (node (lf 48932092846103) (lf 131957099724906) (lf 48932092846103) (lf 48932092846103)) (lf 102816283967642) (lf 123709890863261) (lf 3375425)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1548461) (lf 113813078204559) (lf 134706483716307) (lf 10201374744)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 16174653585) (lf 62128917192721) (lf 139104664576213)) (node (node (lf 7674566190327676371080) (lf 113262583201856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1515577) (lf 123709622493337) (lf 3449251)) (node (lf 10537361547) (lf 139101174472891) (lf 1013431976446263456) (lf 3408207)) (node (lf 127005338443943) (lf 15638077641) (lf 68727060930667) (lf 3424633))) (node (node (node (lf 13355901063) (lf 1876131) (lf 13355901063) (lf 13355901063)) (lf 92487031319405306755432466) (lf 132505178546321) (lf 8657772601)) (node (node (lf 14161436819) (lf 13825253454) (lf 14161436819) (lf 14161436819)) (lf 106115288719541) (lf 14161633435) (lf 3178789)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 1876195) (lf 3277149)) (node (lf 12416524455) (lf 129206509461643) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 11476770955) (lf 15033811040) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 7852433491) (lf 114852675792886373586534460)) (node (node (lf 3691175955) (lf 15704342629) (lf 3691175955) (lf 3691175955)) (lf 1414163272303001642) (lf 15101305045) (lf 3522871)) (node (lf 106113677861009) (lf 1679561) (lf 1108013067185963206) (lf 3506535)) (node (lf 129204361715851) (lf 14027432077) (lf 16175145169) (lf 133050571571216))) (node (node (node (lf 5301739535) (lf 128655075131446) (lf 5301739535) (lf 5301739535)) (lf 31339772698647) (lf 188022394601494) (lf 8658067521)) (node (node (lf 6789122479188201341064) (lf 138554572243056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 1843423) (lf 3506497)) (node (lf 10773348927599370633250) (lf 126457663258823) (lf 1049465172316979368) (lf 3375473)) (node (lf 15906218125) (lf 999913480378695822) (lf 135805995344051) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 1425571) (lf 1543626759) (lf 1543626759)) (lf 16174817425) (lf 114912858316945) (lf 1135041812513980628)) (node (node (lf 5570224147) (lf 126456722931776) (lf 5570224147) (lf 5570224147)) (lf 35737953558553) (lf 123159866671256) (lf 3383707)) (node (lf 837755303000948874) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 100617059360903) (lf 15638012041) (lf 68726792478765) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 15704809578) (lf 110511187370119) (lf 110511187370119)) (lf 102816485367955) (lf 8855446076609772716176) (lf 1693423836420833336)) (node (node (lf 99516071190675) (lf 131955220676686) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 122060556288154) (lf 3309861)) (node (lf 157231907782670) (lf 175930450911292) (lf 1892455) (lf 3408225)) (node (lf 1908905) (lf 5436448843) (lf 9298226494919463764140) (lf 10939924496))) (node (node (node (lf 13624270987) (lf 15704899690) (lf 13624270987) (lf 13624270987)) (lf 4094074901) (lf 14832804051) (lf 139104597410012)) (node (node (lf 450583) (lf 16241279077) (lf 450583) (lf 450583)) (lf 103916399648939) (lf 16980353237) (lf 3326265)) (node (lf 864779649611399312) (lf 1876173) (lf 1108012517094375590) (lf 3309929)) (node (lf 8633913990596238000266) (lf 44535523139655) (lf 64329148555315) (lf 10939990040))) (node (node (node (lf 96216999387275) (lf 105565599039546) (lf 96216999387275) (lf 96216999387275)) (lf 1396146124410372118) (lf 6510288981) (lf 8657969249)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 53332555800657) (lf 3195205)) (node (lf 1417385) (lf 5436416071) (lf 1630362445917470762) (lf 3482023)) (node (lf 96218677297294) (lf 62127843434573) (lf 1108019665061036210) (lf 10940022812)))) (node (node (node (node (lf 4764917767) (lf 12483584058) (lf 4764917767) (lf 4764917767)) (lf 32439284441139) (lf 132506252353743) (lf 1135041811574325428)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 35737953542169) (lf 14967087307) (lf 3244315)) (node (lf 10478164998020038606868) (lf 106115557073053) (lf 1053968771944571042) (lf 3277139)) (node (lf 6715398561535624495238) (lf 12175202411205714526218) (lf 110016824881924623227781164) (lf 3391869))) (node (node (node (lf 900812294652559497) (lf 16241680498) (lf 900812294652559497) (lf 900812294652559497)) (lf 133603213631667) (lf 12470512450370236071954) (lf 68727329366109)) (node (node (lf 99516339658901) (lf 15369764960) (lf 99516339658901) (lf 99516339658901)) (lf 864792845495992472) (lf 68725987057749) (lf 3309863)) (node (lf 19193315342) (lf 12953526433) (lf 1612345848116297766) (lf 3539297)) (node (lf 58827831861259) (lf 7315529805) (lf 13577380161132188991568) (lf 105562780467216))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443154611) (lf 14564368533) (lf 1139544861982818492)) (node (node (lf 100065759912082) (lf 128658296356966) (lf 100065759912082) (lf 100065759912082)) (lf 846779546229620890) (lf 16980353181) (lf 3506491)) (node (lf 352291) (lf 5302198343) (lf 7047274569) (lf 3441003)) (node (lf 7315365933) (lf 1504246261309063182) (lf 1666395641519685682) (lf 105563317338136))) (node (node (node (lf 113811198713999) (lf 12483076154) (lf 113811198713999) (lf 113811198713999)) (lf 135802102669479) (lf 6510288921) (lf 3187075)) (node (lf 1946378251) (lf 68723839311917) (lf 1585337444088873040) (lf 3342661)) (node (lf 1876141) (lf 7047094345) (lf 130307900334251) (lf 3391859)) (node (lf 12953444521) (lf 53331750412305) (lf 2007157) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf72479c52b0b39 0xd2429e48f587fa 0x58c29f48f78686 0xe341ad48f982ba) (w 0xfc41c283ec91f7 0x23fe3d3874891fb 0x1b9c480c7a70d45 0x2302482c13b1207)) (q (w 0x122c3f549078ab6 0x242e3d386e69213 0x2436462848b0fdd 0xfb2487c0550109) (w 0x1bc2488c07f082e 0x242446046f18d2a 0xce434986ee9213 0x1e443c749138d56))) (q (q (w 0x1dca48bc6eb122b 0x246e3c789198f22 0x1ce248ec51d0a9d 0x1e3e3c7891f8f22) (w 0x18ca490c63709fe 0x240439a49238ab6 0x1a5c3d28662924b 0x24a63d3878c924f)) (q (w 0x1cd4495c7a70f49 0x13fc497c663125b 0x14f447f878c9263 0x1b6247fc55b1246) (w 0x103c3e446d98f4e 0x1ccc35b493391c2 0x24d61a6816f0dfa 0x150c49bc6910e99)))) (q (q (q (w 0xa340d782889273 0x24ae495878c9277 0x24fe491893d8cc6 0xa224a0c3ab0961) (w 0x6c42b84943851e 0x251e1e188fa928b 0x1e9c3b7494987de 0x198c2e387a51297)) (q (w 0x105c20e835a929b 0x254634a86ac929f 0x1674359878b0ecd 0x7340fb459d82de) (w 0x36c0cb828a8d67 0x254e11f82e08ecf 0x1ec24aac7af0cc5 0x1ab44abc6630d2a))) (q (q (w 0x2566177880e8d5b 0x11b24adc35d07dd 0x30c144495d86ba 0x25264a483f092bf) (w 0x24c24b0c55b0b8d 0x18c42e3496388fa 0x1dbc19c84ff12cb 0x424b3c6e70e6a)) (q (w 0x1b0a4b4c1690486 0x8b435786c38f32 0xbc4199422d82de 0x25b6131861e92d7) (w 0x19a430582f30c91 0x16fc4a5874892df 0x18ec48d85c092e3 0x25ce334858f0ab6))))) (q (q (q (q (w 0x22424bac6d90dcd 0x227a4bbc145028e 0x17424bcc89109a6 0x11544a3497b8b42) (w 0x12dc25a850b0a1a 0x1e2c37c497d89de 0x132e265834d0e5a 0x16124bfc1990aa1)) (q (w 0x240c09f49818b42 0x1e8439b4983866e 0x1a5c3ce47378f3e 0x261639e873a8d2f) (w 0x1ddc38949878dde 0x198c1f087ad1313 0x2636215850e9317 0x1b2a38ac73d0e29))) (q (q (w 0x249427e468f8d1e 0x1e7c3d086e88d97 0x42c0878010931f 0x1b6e3d086da9323) (w 0x137c46449938d4a 0x265e4218010932b 0x42411c8230021 0x207c008482b9056)) (q (w 0x266620c835a903f 0x142c28784e509c2 0x266626889989337 0x14324cec7ab0cc5) (w 0x123c1ad84e50826 0x267e278899b0922 0xd6a4abc9570d9d 0x19724d0c4e509c2)))) (q (q (q (w 0x269619089a383d2 0x269e26d83a3096d 0x223c4d4c41306b5 0x20bc00849ab912a) (w 0x1e9c364482f86b6 0x26b648b86368d93 0x1b324d7c6c90dcd 0x1aac13a89b18d26)) (q (w 0x14cc29a86569367 0x14342588947136b 0x1c924dbc4ef09a6 0x26ee35389b98f22) (w 0x1e9c39149bd88e2 0x1a8a4e0c78d137f 0x1a3c35346a39296 0x186c1e686569387))) (q (q (w 0x206c00849c586b6 0x1c464dc87109037 0x66414649c788e2 0x272e26d835a9393) (w 0x1cd24e6c47d10cd 0x1e843cf49cf937e 0x1a4e34986aa93a3 0x2242355c90b0e45)) (q (w 0x60a4e9c8670532 0x210c42e89d583f2 0x26f409c49d791ba 0x8bc34386c493b3) (w 0x7fc42e46878d6a 0x1bd41a649d793ae 0x14cc29a865893b7 0x2374421818293bb)))))) (q (q (q (q (q (w 0x5bc34686b89087 0x1ae631186668d1b 0x9e4008805303ed 0x70c17282e10156) (w 0x27861d684b693bf 0xb824eac1ff13a9 0x17da4f1c30b03c2 0x279e29789e58a6a)) (q (w 0xb824f4c30f05c5 0x7342c449eb80b2 0x27be4dc847093db 0x199a4f8c51d0b0d) (w 0x1e9c38649f389e2 0xf844fbc73513eb 0x4de4e1813693f3 0xf844fdc9890d51))) (q (q (w 0x19d4339889093fb 0x5940b4828693ff 0x21344fe813e9403 0xfa402b80849407) (w 0x96c1434a0587de 0x28264de813e940f 0x28040cc8a0713a9 0x28061d684b093ab)) (q (w 0x7da503c1990aa9 0xbbc4094a0b8332 0x242c3d24a0d85e2 0xc04485c663066e) (w 0x220c177880a941f 0x204417788889423 0x28560e581f69427 0x285e3fc830110b9)))) (q (q (q (w 0x4fa50cc55b0a81 0x205c00849139226 0x209e41380109437 0x17d250ec5151185) (w 0x202a50fc52f0a6a 0x1eba510c8830202 0x1ab409f47af8e7a 0x19c433988c49447)) (q (w 0xc2411882e0944b 0x36411e8288944f 0x28ae34887749453 0x16242914a2d8b8e) (w 0x7b42c44a2f80b6 0xf342dc4a3183c6 0xd5421b4a338a66 0x1e9c3ad4a3586a2))) (q (q (w 0x28e61b683ee946f 0xafe1608179057d 0x1e02160c3e50ba1 0x1b7636e87818f22) (w 0x1df23adc94b0eb5 0x1d6c2bb4a3b8f4e 0x12ec1e283b2947b 0x263c19a4a3f896a)) (q (w 0x1a5c3be4a418c96 0x1d6e3ad85788d2f 0x16da3bec3f307dd 0x9841714a438a66) (w 0x1b9c19a4a4584b2 0x29263cc867c948f 0x292e0b780030d5e 0x1dfa526c6030c6d))))) (q (q (q (q (w 0xe5401e477f8f42 0x29461cd8574949f 0xa529c21d0509 0xdca33ec67f0cfa) (w 0x7840ea467f870a 0x1dc64e8877094ab 0x177a52bc02f07dd 0x19fc1f64a598c02)) (q (w 0x7840eb467f87e2 0xb06160855294b7 0x7da52dca5b03ed 0x296c52ec16502ce) (w 0x297e4ba82d294b7 0x298642282991091 0x1b82531c41b06b5 0x180432546958d2a))) (q (q (w 0x5ac29785208dc3 0x1b6636c879c94cb 0x162a533c4c70c8d 0xfc2534c05900b6) (w 0x15c2c54a6b8756 0xa6419c4a6d80aa 0x29c62d0858694df 0x171c4a5c94b0e19)) (q (w 0x1a4634886ec94e7 0x7da53ac5ff0cad 0x1dd253bc1850376 0x29e619c86918d22) (w 0x89443e4a7b8b8a 0x17fc174865a94fb 0x2a0620785c694ff 0x1482541c5a10cad)))) (q (q (q (w 0x272a290c6230c4a 0x2a1625889cb89ae 0x9ca543c45d0c35 0x4de14e80c9026e) (w 0x29d62ed858d14e9 0x12d2544c5ff0cb5 0x1ddc3b04a8b8226 0x197413386568ec3)) (q (w 0x2a3e02c81f6951b 0x29760088a5d102d 0x1d72548c22505a1 0x1104258475d8f42) (w 0x111a549c66509ae 0x106c1f74a9588b2 0x17362e685b4952f 0x174254cc695059d))) (q (q (w 0x118432e4a9b8ad2 0x1c6e3cc871a953b 0x1bd4384c7990e11 0x22ea1cfc34d073e) (w 0x133c4cc4a9f8c02 0x1994285850f1333 0x2a8e20f85069543 0x1932552c30f0cb5)) (q (w 0x163c2e24aa78b1e 0x1d2e3c8874a9553 0x26ae44784191355 0x1ffa555c4d106b5) (w 0x116c1ad4aad85ee 0x2ac626884b0955f 0x86a494c9290e19 0x6dc2b74ab382fa))))))) (q (q (q (q (q (q (w 0x79c194456f8ba2 0x2ade1c3835a956b 0x2aaa55cc1770585 0x120c31b4aab899e) (w 0x225c28a88989577 0x29d653a8574957b 0x154255fc1cf03ed 0x10644d44ac1833e)) (q (w 0x2b0e20f83e89353 0x1bd23ebc7d70021 0x29261a680031492 0x87e10f82231495) (w 0x194e32982670c3d 0xd6a0b8c1710021 0x8fc1464ac58856 0x2b2611f82e6958f))) (q (q (w 0x2b2e286838d0a15 0x195a566c2e90cb9 0x11542584acf88ba 0x147e297851e95a3) (w 0x1de2569c40f09fd 0x188c1464ad58e7a 0xeac1f44ad7847e 0xd8c42689a915b3)) (q (w 0xd74429851d10aa 0x134c32d4adb89de 0x1a1e343816e95bb 0x2b7e25d83c50969) (w 0x17f2570c0cb0275 0x152c5324ae3847e 0x2b9611982888a97 0x2b9e331892b0c6d)))) (q (q (q (w 0x24bc27d4ae98c02 0xe3c1c2855495d7 0x2b844c982d295db 0x16c1d94aef8202) (w 0x4fa578c4b50962 0xcd2579c2731386 0x186a57ac66f0602 0xcd257bc25f0bd6)) (q (w 0x10d257cc675135a 0xd44283850b0296 0xf442db4afb86aa 0x15ec16685e08b6f) (w 0x15642ff863295fb 0x2c062c7857495ff 0x13fa561c4f11585 0xd02581c471139e))) (q (q (w 0x1eb43314b05828a 0x1d34584c777160f 0x1244247835a8e9b 0x2c3615483389617) (w 0x16da562c4251589 0xb82587c5d103d2 0x13fa588c25f04ce 0x2c5609e8b13924a)) (q (w 0x4ea58bc06f07fe 0x11fc4de4b198202 0x7da58dcae10196 0x14c1f64b1d835a) (w 0x169c2c24b1f80b6 0x2b5656a873a9643 0x15762ae84090b7d 0x184c0c185a50ae1))))) (q (q (q (q (w 0x2c961d8858a9647 0x184c1224b278a3a 0x2c9c2fa85fd03a2 0x2c33288170a3a) (w 0x2cae4ab82729653 0x1c4a4d8c9b10e4d 0x2cbe1f18b2d9612 0x9ca598c6ad0275)) (q (w 0x2cce09d89c39386 0x288a59ac5a110b9 0x2cd442c4b3780de 0x13ea59ac6710cd2) (w 0x35c2388725123e 0x213c25e836308fa 0x213459a84ef0972 0x247e4228b2910aa))) (q (q (w 0x2ce623789bb027d 0x4ea48fc4f3123d 0xff42df4b139626 0x26f64de813a9677) (w 0x11f407d8b3d81ae 0x2d06277884e967f 0x247c4228363167e 0x2ca442a84f3109a)) (q (w 0x7460e88ac8923f 0x64c594c56b0aa1 0x184c30781830b72 0x147459385f50392) (w 0x19941aa8853102e 0x2cfe1fc84fe964f 0x2d0e25c84bd15d5 0x6225a2cb4108fa)))) (q (q (q (w 0x1d3c2a1853d0352 0x10fc23687270e7a 0x1ccc37286bf0e42 0x34400186890d16) (w 0x26f440a884b01aa 0x21341b180fb0082 0x11242e98b4108fa 0x1642c5851304d6)) (q (w 0x2d142798b2710aa 0x198a48fcb35123e 0x1e7c3d08b278f52 0x247a5a4c649168f) (w 0x19c511491f8762 0x198c3d787269697 0xd8c5a6c4710f5f 0x2d462638aea969f))) (q (q (w 0x205c23e89910ff2 0x17e4307885d1682 0x443328b450156 0x2d1659a8817123e) (w 0x1eac23e80d713dd 0x21541b189ef8cc6 0x9045aac84516a7 0x213c42688170022)) (q (w 0x17f459a84f309de 0x247c5a286650afa 0x155c0d88b22923f 0x13cc48f83710a9e) (w 0x205c5a2857d0bea 0x191a48fc66510a6 0xadc1454b45968e 0x2c125acc19116af)))))) (q (q (q (q (q (w 0x1e843d44b5b861a 0x28c40c1479f8f3e 0x17e40c882e10c26 0x2b8c11f8ac70afe) (w 0x1bfe37f834c8f53 0x4440c182b3065d 0x184c30782871462 0x17e401682e105ce)) (q (w 0x2b8c11f87a90afe 0x16940c881828f53 0xa3c42c80c30516 0x1c9431b892308e2) (w 0x1eac3d387910f1a 0x17fc30986630f4a 0x4ca3d5c853102e 0x50c0c18a3103de))) (q (q (w 0x1ee406d8b590182 0x128458d8b170fb2 0x205c5a180fb022e 0x1c002866510a6) (w 0x1ea43d585f9046a 0x19944298817108a 0x13ea099c84d06c6 0x35c5a644a1897a)) (q (w 0xd8c23e81330f53 0x247c2798b41109a 0x1eac2fa413390aa 0x131c18687f88f57) (w 0x1e7431b864f14c2 0xba439187a70f1a 0x91406b82e508e2 0xd8c23e87ab108a)))) (q (q (q (w 0x13cc256884f109a 0x184c307885d09de 0x16042fa85fd0bfe 0x205c42a81330afa) (w 0x247c00386650b1a 0x16e40ca8b288267 0xc42a841958306 0x5dc591854f0c9f)) (q (w 0x17d4309860f032a 0x4ca0cac3550a3a 0x199448f8195166a 0x162a099c853102e) (w 0x1d3429e41958a26 0x199a3d5c8590ab6 0x7940ca491f8266 0x263e4c7864c832b))) (q (q (w 0x14f2518c153133d 0x2c243ba497192e2 0x156c1fe89708eeb 0x2c2639e8726958f) (w 0x1e7e331879f0c99 0x1ea258dc1510a1d 0x35c5014b2386c6 0x5441f987b900de)) (q (w 0x280e426850b0a0e 0xb54594c6950f61 0x1b643264b438cc6 0x45442382f705a2) (w 0x3ec10e80ab0022 0x1b6640b89910ff2 0x35c25089250275 0x17e4311884508fa))))) (q (q (q (q (w 0x1184427885d0db2 0x3ec25e84cf09ae 0x4cc2c684bb0962 0x1b3e37986ce8943) (w 0x1b66066829d1655 0x1e7a4c8c2f70ff1 0x17ec4b4884705ee 0x12f426c84610ff2)) (q (w 0x2d7e50187d896bb 0x11d423e8483109e 0x2d765ae87a916c3 0x183c25a80ab0bf5) (w 0xd8c5ae885d09ae 0xeac1d8884d0022 0x15f448f8623108a 0x4cc2c688170942))) (q (q (w 0xfcc1f444a190aa 0xac1f44b5d86ba 0x24bc27c4b6387da 0x25c25b3c3f316cb) (w 0x10dc03e83f106ba 0x25c62ad8b6307e6 0x25c44268363158d 0x271a4b8c84f10b2)) (q (w 0x1f641ee8483019a 0x213c2838a0307e6 0xeac426836316a6 0x117423084b10736) (w 0x271e311884510aa 0x280e1f7835d0f51 0xd025a9c41f16c5 0x6542dc4b6982a6)))) (q (q (q (w 0x21542c6885312e2 0x25c616e81d2832b 0x211a2f7c5ef0b16 0x1e7c17482f705c2) (w 0x16942f785fb0afe 0x133c42e87f9032a 0x12c454984bd09b2 0xd542c688170976)) (q (w 0x128448f89c7000a 0x252c2df41958266 0x4ea2f7c3fd11ea 0x2a4e39287910d4e) (w 0x2d7e23a848316bd 0x133c25a80fb167a 0x21642ad85ef109e 0xd8c31188450b1a))) (q (q (w 0x27bc42245ef909a 0x9cc1098a6093df 0x11c4393873d0d9a 0x205c11c818301ae) (w 0x2dae10e884510a6 0x1b64231848f0fb1 0x2d7c5b5824504ba 0x16944f7884f099e)) (q (w 0x213410e83630bde 0xe6c2be83ab0bf6 0x188c42289c7032a 0x21542508007123e) (w 0x247a099c133102e 0x4ce59a81330c42 0x6561f48b6306e5 0x1286018802f0515)))))))) (q (q (q (q (q (q (q (w 0x25c22f7c37307d5 0x17f42c5891f80b2 0x25c42898ac692e3 0x13cc427884d06c6) (w 0x205c25884b909de 0x16ac1e883c70b1a 0x169c42e88590cd6 0x4cc1ad85a310aa)) (q (w 0x1994258497190a6 0xd6c1e883c712e2 0x187a4b8c8530266 0x271e2fa85fd04be) (w 0x25c44f7c51d0c42 0x214c099835b0b4e 0x1e9c3b785c48267 0x25c61fe846d0e46))) (q (q (w 0x141a5b5c0d70275 0x1bd25b6c3d1079a 0x146c1a687410f32 0x248c29e83fb0c12) (w 0x1dbc3c6874f0b7e 0x1c8c39387a70e7a 0xfee1b1855b08da 0x25c237ac4f30ccd)) (q (w 0x1bd4426836308fa 0x215409984390b1a 0xd6a393c8590cee 0x156c29e474f8882) (w 0x1c9448c85be96df 0xd8c1fd846d07ee 0x5443dc43fb8ab6 0x24660d9828a8e4b)))) (q (q (q (w 0x1c9e33387271681 0x2dc639c89b908dd 0x1c9c5b9c5a30e9d 0x1542393c13310a6) (w 0x247c25b4b758326 0xf1c1e885ab0b16 0x16ae28e844106b6 0x9ca37cc6f90699)) (q (w 0xc41b8491f81ae 0x2de62a78b778aa2 0xdb42ab4b7b8ab2 0x153c4a2855696fb) (w 0x18cc5b18b7a928b 0x17dc02c85ff0022 0xf4422285ab096e 0xd6c1e3858b079a))) (q (q (w 0x21325bdc51d0882 0x1e345bd84f312e2 0x11f423687230f4e 0x4cc21c858d102e) (w 0x14744a2835d10b2 0x193a391c8530e4e 0x1640bc80110ae2 0x17dc2c584b70c3e)) (q (w 0x16ac1e385a707a2 0x110422284ef06b6 0x205c4a28723109e 0x1c9c28e813310a6) (w 0x2cd4099885316e6 0xd8c5b083fa8b57 0xf340ca885d109a 0x212c1e385a707a2))))) (q (q (q (q (w 0x16342b98851102a 0xfee42c8b3510aa 0xa74327c1530fb1 0x1d3a391c84514c2) (w 0x10e42e9885307f6 0x211431081330cca 0x11ba1fdc5ab0c46 0x285c19a45ab81ae)) (q (w 0x4cc5b983fa8e4f 0xe940ca413390a6 0x21221d2c35b1352 0xe9c55843fb942e) (w 0x298606587d892e3 0x171a37ec6fd0699 0x1cee39d873d0ef2 0xff42ad867109f2))) (q (q (w 0x198c495863a8e7b 0x13e425e86569257 0x1d242ff87a70e6a 0x156c338853d11fe) (w 0x2ac642c83fd10aa 0x156c338876f0b8d 0x2d863c78632966b 0x14f43a487a71669)) (q (w 0x2134289836307fa 0xe9c279884f0b0a 0x21642ad866709de 0x214c1ad88550266) (w 0x1ddc354813c8e93 0x1bc1f08b738e26 0x1bc4fc84fe96f7 0x11f433983630f72)))) (q (q (q (w 0x213c42683f30852 0x199c27784f30ade 0x4cc429835b0e92 0xcdc424474990aa) (w 0x2dfe08a84ba93f3 0x2162594cb290cc5 0x1eac42a4b81927e 0x2e065c088548f57)) (q (w 0x24a647a89291245 0x1e943d3876f12c1 0x1e9642c88550cc6 0xb425c1c4d70cad) (w 0x18fc47f4b299652 0x1cf61b1873d158e 0xfcc20087250a11 0x23fe27086568e4b))) (q (q (w 0x19cc42e884f0c1e 0x1bc1f04ac78cd2 0x1ddc1f987b90e26 0x1eac3d6856f0862) (w 0x1c4e56388530cc6 0x216439e8ab110b9 0xd8c2fa8513158e 0x35c422477790aa)) (q (w 0x60c58182350f5b 0xfcc2198215041e 0x213c23e87770ade 0x205c42683630e26) (w 0x2b1c42a835510a6 0x13cc2fa85130bf2 0x1c4e09987490cce 0x21343bbc3630f55)))))) (q (q (q (q (q (w 0x2e16037898a9563 0x24a4289839b0b09 0x60a39ec3630e7a 0x15bc2198215041e) (w 0x205c426873d10b2 0x213c23e885510a6 0x184c307885d09de 0x2b1c33387130bfe)) (q (w 0x13cc099874906aa 0x24b427e47138cce 0x2d7c591473d8cc6 0x188c4228665099e) (w 0x2154389884d06c6 0x24a61b18b848e93 0x24b6286845b0a1d 0x133c4a04b858cca))) (q (q (w 0x1d2638986650e92 0x2d525c3c30d05c5 0x2d9c0ca4b558c46 0x21344a083ab097a) (w 0x213c23e866516aa 0x21523a4c7130e92 0x268432b4b239646 0x2d9e562856e96ab)) (q (w 0x144c1e581951561 0x21541d385850962 0xf0c1e584b09563 0x1d241ad8ab10ade) (w 0x1c4c332813310a6 0x1d261b188f48e27 0x2b1c42c8b67109d 0x214c38986710ce6)))) (q (q (q (w 0x15c456047138266 0x440e9824102ee 0x199a558c36d12d2 0x13c45514ac189de) (w 0x2b1e3108ac09547 0x15643194b678e26 0x1e9c3c68b7908fa 0xe6c42688f50e1a)) (q (w 0x214c4a2835d10b2 0x214c40b89451562 0x199a386c05d0c42 0x7840c147a78c42) (w 0x97c4298b790ad6 0x17fc427870d102e 0xeac31085fd0bea 0x4cc28e858513e2))) (q (q (w 0x213a386cb670e26 0x1c4c3868ac70ce6 0x1c4e037813c8e1b 0x205e144802d050d) (w 0x147a47ac06f0f71 0x5a4125451f82d6 0x67e0b2819e8497 0x186a30bc5350c2d)) (q (w 0x14d430e461b8a6a 0x148e0b585228c3b 0x74a124c1690491 0x59c0eb41d382ce) (w 0x7560b381d483af 0x18620d0c1650341 0x5a412346198a6a 0x9160b48244848f))))) (q (q (q (q (w 0x187a4b6c53512d9 0x14cc2da461f8a6a 0x15c629885708b6b 0x16ca2dcc5330b71) (w 0x13cc4d345b38a66 0x281e3128a06934f 0x1482543c535150d 0x188c571452182d6)) (q (w 0x2b8e29a8af69563 0x702329c4610ca5 0x19c449141c182be 0x159e29485669247) (w 0x13fa306c52d0c19 0xd141d04af78cf6 0x8be0b0822e8743 0x622115c1610455))) (q (q (w 0x14ac2cf418982ba 0x10fe1a3843e8b3f 0xd9a0c5c15d0315 0x58c28c43678686) (w 0x145e0b185168a33 0x280228dc1630a35 0x14cc2e64a0189e6 0x2d4e2788b528b9b)) (q (w 0x25025acc0db16b1 0x13c44cd494189e6 0x29560b38a549337 0x8b2569c67715a5) (w 0xcec4ea422d82c2 0x2bee2718afa93ab 0x277a517c16b145d 0x19bc50749df82e6)))) (q (q (q (w 0x259e33a896696cf 0xa4e2c9b51389 0x1a2c00146898d12 0x1a0634080028d17) (w 0xa341c6830005 0x1abc0b740038d0a 0x1abe358816e8d0b 0x5ba358c6b502dd)) (q (w 0x1bdc1a6416f8d6e 0xd3637d834c8d6b 0x198a1c1c7070705 0x1e8435046638f62) (w 0x1a6e3c8869a8d43 0x1a721c1c7910705 0x1e643a0469d8de6 0x1bce3cc87008d6f))) (q (q (w 0x1a0237bc79b0e39 0x1e6c35746818f36 0x1ad63cd86b48d5f 0x1be2341c78b0d05) (w 0x1db43a146f98f16 0x1af63b686bc8df7 0xa380c76d0ea9 0x1db435840038eda)) (q (w 0xd363b6834c8d63 0x1a22383c7330e61 0x1ccc37e46898e66 0x1b5e37286d68dfb) (w 0x1a2a371c6e50dc5 0x594008468b8dca 0x5d60ba801082cb 0x420b5c16b0021))))))) (q (q (q (q (q (q (w 0x5a4008416782ce 0x5ce0b9801082d3 0x42372c8330021 0x20ec008471d907e) (w 0x1cce3fb80108e63 0x423a0c8370021 0x240c140118f6e 0x3600681828013)) (q (w 0x1462007c00f0305 0xd2428b41838692 0x14661a4851a8a2f 0x145a0c1c5270305) (w 0x149c28c45178a4e 0x146e29785228a33 0x194a291c45915c5 0xf342e646538a6a))) (q (q (w 0x1d0e337896a8b9b 0x25823aac62513a9 0x164517476d8ce2 0x1c34429874e8f17) (w 0x120423c86fc8e9f 0xd8c5af8b228f23 0x21744268669078a 0x21145aa83a50b0a)) (q (w 0x199431185e30bda 0x21543a783551582 0x1e9c386813310a6 0x2d5442e43a589de) (w 0x156c2df858d0b1e 0x1e661d2885710a6 0x290a3cdc6db05a1 0x1ec62b787a183d2)))) (q (q (q (w 0x1ede5838a2b0b81 0x1fde006800902d1 0xfcc212879910b1 0x20de17783349067) (w 0x24d241dc5ad0add 0x192a41fc55f0ac2 0x78c0ea49619322 0x1b9a0eac2e705c6)) (q (w 0x1dd42e24991924e 0x1a4634885c493ab 0x1b1a517c06f1411 0x27042374ae38d12) (w 0xe8c0ca49c18c6e 0x2d5633888589647 0x1e6c3524b5f884a 0x1a9c48a863a8f37))) (q (q (w 0x54c3ec8ae10906 0x212453c876c9713 0x29e62ad87231712 0x8743bd86cf04e5) (w 0x17ec3cc80cd053a 0x2a84247845d0fb2 0xfcc20f885914f2 0xe9428f885510a6)) (q (w 0x1e662208623108a 0x9cc366869315c1 0x1f642fd80cd043a 0x141c391848f08ba) (w 0x2bc428f8799170a 0x110425a80fb074a 0x2114429835b099e 0x9123ccc6670c46))))) (q (q (q (q (w 0x17ec18e830f0156 0x2174424860f0cb6 0x12d43cc86690cea 0x214c1ad8441099e) (w 0x199c31183a50a3e 0x1c4638883e2874b 0x19c442e883b10b1 0xe944298b5f0cd2)) (q (w 0x178c3ba88328f33 0x20ce26883c30962 0x5443dc80d7145d 0x213423a849906c6) (w 0x20cc591850d0a0e 0xe941aa879909a2 0x21543338623108a 0x17dc22c85fc874b))) (q (q (w 0x20ce5b983e28f33 0xe963d384ef0749 0x2c1a517c7a10ba1 0x215c42c8b010ec2) (w 0x2d7e0f685b494f3 0x23fe47f8b858cb6 0x2e2606a80d10d15 0xbfc3464b8b827e)) (q (w 0x2e3e50b8336971b 0x2e461b2835f1491 0xfcc21888f507bd 0x2e4e51585c491eb) (w 0x29ea5cac5130ae9 0x1f643dc82a90802 0x29ee42481470296 0x2cda4c7c98f066d)))) (q (q (q (w 0x2e663dc8b978196 0x6741454b9b8fb2 0x2e7e3458746973b 0x139c213814b0a19) (w 0x1a4634883369743 0xce23b8c7710c91 0x1b9c19b4ba39322 0x257621c895c974b)) (q (w 0x156419c89170c75 0x1a2c39049178ba2 0x3c0048a1a974f 0xa9c5254ba9801a) (w 0x1a406882f905fa 0x4ec19b8339002e 0x249c34986e7027a 0x2dcc1ef4bab92aa))) (q (q (w 0x2eb614e8ae696e7 0x1e7a5d7c0670279 0x2ec642b88590b1e 0x28224a1c21d1285) (w 0x13bc1d24bb38196 0x2ed6187865c874b 0x211a5dbc58f13a9 0xcd43fc82f10222)) (q (w 0x1f625dcc2a915ea 0xe8c1f64bbb95c2 0x2efe21c84b4977b 0x2f0e2378bc181f6) (w 0x192a5e2c6ad15c1 0x1bc43934bc7968e 0x214c267835a8e4f 0x270606689c09793)))))) (q (q (q (q (q (w 0x1ee25e5c9910669 0x1aac19c4bcd8802 0x120c15480cb08de 0x5340a388490fb2) (w 0x2f3e2c685c48d57 0x16e25e8c4590cb5 0x16142c58bd383ca 0x257e10e895e97ab)) (q (w 0x25545ebcb0908dd 0xa744e04bd98196 0x2f6e065846e9383 0x2ce25eec78d137e) (w 0x18da59cc4830196 0x2f76154860117ba 0x1e3419a8a7f0c6d 0x2f7e39489bf0de2))) (q (q (w 0x4fa5f0c6250ccd 0x1d4c2b34be380de 0x2e7c28b4be58d5e 0xd8c03789d8973f) (w 0x11c4033895a93b3 0x12d407d8baa92b7 0x1ee440a884b10a2 0x3440348b9e97cf)) (q (w 0x4ec09e85db01aa 0x1db42e480fb0c52 0x240451d8a2b096e 0x1b9c37685730756) (w 0x7b42c683370b6a 0x217456e865705d2 0x2f9c21c8459141e 0x21243dc84350ff2)))) (q (q (q (w 0x1f640a98151028e 0xd6c40a884b0906 0xe9442d8bc910a6 0x1bb61f9885909de) (w 0x1c9a4c8c9911771 0x10e4237872917be 0xaa45e280fb096a 0x54442487d90196)) (q (w 0xd6c21a8afb02aa 0x142c28386ed10a6 0x1fe2393cbc909de 0x54c0a388491756) (w 0x1ee440a884b10a2 0x3ec33189511776 0x2e7e21084ef096a 0xd7409e806707e1))) (q (q (w 0x12dc5d5c46d01f6 0x1b9c1d58901137e 0xba40f683370b6a 0x283c42e8add0cae) (w 0x1fe427781531092 0x1aae5cf84390d56 0x11643558bd90fb1 0x1bb43938b9f0872)) (q (w 0x214c1ad850b0a0e 0x286a355c4ef1792 0x12be2578b1f16c6 0x1c8c13985d90c6d) (w 0x1a3c48a8be1108a 0x276459c86a710aa 0x120c065806f15c2 0x1c4a376c1530fb2))))) (q (q (q (q (w 0x283e07d87278d5a 0x54c3ec806f1671 0x255438a88f4973f 0x12dc1cd884d11eb) (w 0x1ee4551884d141e 0x2f24507c5070862 0x2112355c6ab09de 0x18045c08bad17c2)) (q (w 0x195c2c689d49777 0x21642778bbb10ba 0x2b741748bca97b3 0x2646154899110ba) (w 0x13bc5ec83f30a19 0x5545e68bd897bf 0x12d442689911092 0x26465ef885909de))) (q (q (w 0x13bc25a80fb1789 0x55437687b8979b 0x3ec27788f50a1a 0xaa44d68bb88ddb) (w 0x217430086ed1092 0x12d44268af11506 0x1bb627784b10736 0x11542478bcd0fb1)) (q (w 0x2f24429835b0d56 0x23d608087128d57 0x5540a687b90ff2 0x2ee61788336935b) (w 0x25445e4c9ad1092 0x2f6649386630dce 0x2f7e2cd85991269 0x8625f3c62b0b8d)))) (q (q (q (w 0x18ea10cc34103ce 0x18cc3b7878d17ce 0xba41a04be78f1a 0x262e1b1898a97d3) (w 0x288a5f5c4ef0a15 0x2e1432b4bed8196 0x2fbe07d84b6970b 0x2daa5eac3ab17a9)) (q (w 0xbc44854bf181f6 0x212458687d897e7 0x19725fac14d028e 0x99c30d4bf784ce) (w 0x3ec10e82e297f3 0x2ff615a8b0497f7 0x19725ffcbbb0fb1 0x2ea25fcc65717f2))) (q (q (w 0x6142a84ba990a6 0x2d961fe8b649803 0x300e31981ab0acd 0x13b41ad4c0595ce) (w 0x1bc438b44eb89d6 0x1dae346876a89db 0x124a5abc19316ad 0x116c5674c0786aa)) (q (w 0x8541078ba8959f 0x302e5678bf89813 0x15ba606cacf0925 0x15942e34c0f87e6) (w 0x304e2c786469823 0x174260ac5690a9d 0xf8a60bc389070a 0x30661b28471002e))))))))) (q (q (q (q (q (q (q (q (w 0x183260dc51d0b09 0x3076319863b04aa 0xf8a60fc6110bed 0x1bfc345839d00e2) (w 0x35427f83f907ea 0x212c42885a110ae 0x9bc0c4439d902a 0x150431d81a7002a)) (q (w 0xfe42af838307c2 0x212c42886bd069a 0x29820d3c9150e96 0x5bc17f8849160a) (w 0x157c17482530dfa 0x18cc324828f0356 0x1c7c21f860115d2 0x131c26187f9034e))) (q (q (w 0x21442c6839d10ba 0x274448a88151096 0x25544c28715164e 0x11b42388097089a) (w 0x9be1b1899d1372 0xe0e1de83b907b9 0xd542e88c090865 0x18cc2ac8bf906a2)) (q (w 0x197432b85ff04ce 0x11c036868a873b 0x10bc1f083dd0f72 0x205442585d107e6) (w 0x14dc4298c0e80db 0x11c00b868a8a83 0x150235ec3e107ba 0x11b404b86bd00da)))) (q (q (q (w 0x20541b1847d08e2 0x15642af86ff1096 0xe7442e86010c66 0x69c38f843f0ba6) (w 0x113404b826f0706 0x245438a846d08e2 0xd8c4ce89551372 0x13d41ea884b10a2)) (q (w 0x2b9a036c47d097a 0x159c0b681ab0c1a 0x1bf43a98787183a 0x5b64ce89150d6a) (w 0xd741eb8b950a9d 0x11341ad846d0ad2 0x216c310816d0892 0x16ec425885110a6))) (q (q (w 0x1d744ce89b910aa 0xa9c0b741a7964e 0xcdc19c824d05fa 0x85c10a88491752) (w 0x1cb4266881510a2 0x212c42886f90dfa 0x153a137c63d0f72 0x9b41ae88450c4a)) (q (w 0x177c237846d0ad2 0x180c2268a4d06b6 0x174c28d826f0892 0x16842d68857034e) (w 0x2154429863d0b5e 0x1e044dc86630de2 0x69e2c6899d122a 0x28bc4f7895d1239))))) (q (q (q (q (w 0x18841a783510ad2 0x11c404b843e84df 0x15d41eb854188da 0x60c137813310ae) (w 0x163442a885310b6 0x300c574426f87e6 0x1d1438d826f0c02 0x1ad437e89db0ea6)) (q (w 0xffc0d3885d097e 0x212c42883f907ea 0x26e403685bb08fa 0x2c9c3ae899d122a) (w 0x10fc35e8720834f 0x9be2368471012e 0x188409985691239 0x11f40d384fe87af))) (q (q (w 0xeca0d3c955130a 0xd7c137460d878e 0x190c19b495d87f2 0x156410b86331092) (w 0xfcc1ff87b90ba2 0x267448a86630de2 0x267448a8c0494c3 0x5b453084fe972b)) (q (w 0x25744c285bb10a2 0x26744dc89550e2a 0x13fa0b6c84b102a 0x25544c2816d077a) (w 0x1ad43a98b9482db 0x21742618601167e 0x21440b685d3073a 0x12f427a83d51096)))) (q (q (q (w 0x245403685bb08fa 0x69c4aa8985133a 0x15540d68ba882db 0x156419383250c42) (w 0x18cc32e839d06ba 0x114c3fc885d08da 0x5b426084bf089a 0x26744dc8915034e)) (q (w 0x11f425e84f507aa 0xd32036c06d10aa 0x10e438f870d06ea 0x212c428846d0a82) (w 0x1d4c602416d90b6 0x166c2e241a78d6a 0x145c2ee824f02de 0x18cc2b186fd0e8a))) (q (q (w 0x1e043008ae91822 0x2c1c515899d122a 0x18841ae891c873b 0x15cc1ce885b02da) (w 0x26e440a884b10a2 0x215a0b6c855133a 0xf042e2439d9552 0x25760858a1a8e1b)) (q (w 0x1be637c872d0999 0x24c2396c98509fd 0x1b442c8a6187fa 0x1894144406d88fa) (w 0x177c10e826d108a 0x16125cac28f0186 0xe82601c5a3074e 0x30261f083dd008e)))))) (q (q (q (q (q (w 0x303e1e083b90ae9 0x11ba036c06d15d5 0xe9c3a74b95972a 0x24741eb85691836) (w 0x180460943d78c42 0x304e31685de8e9f 0x1a2a036c47d00d9 0xe6c1ef4c2180e2)) (q (w 0x7941a785b89847 0x147460d858b0266 0x155c1c485508267 0x309e18782e4984b) (w 0xb8a5b8cb7109f5 0x99c30f4c298222 0x30b626384fa9857 0x922617c1110ff2))) (q (q (w 0x30c617382e504b6 0x30ce1c6839312f5 0xb9261ac3930ba1 0x2d4058410d821a) (w 0x12dc0568446986f 0x13441d389711873 0x1f624b8c4ef06aa 0x141c23a84910dda)) (q (w 0xd442778853158a 0x5b42cc85c48ddb 0x26443ec8b0b0e4a 0x2c1c51584ef10a6) (w 0x180431985591246 0x1bb442c899d122a 0xf54036884f0d56 0x2e045738b950876)))) (q (q (q (w 0x26743c089b90c02 0x1b442786ab0dda 0xbd4324416d87aa 0x1d1c3c8868d0b32) (w 0x177c28b82210e8a 0x30441b184650bb6 0x120c3ec872507ba 0x2054425885108ea)) (q (w 0x28ac0b687258c02 0x2c1c3c089d10e2a 0x21644ce8b2712aa 0xf54258839b0dda) (w 0x213c35584ef0ae6 0xbdc5e3416d80da 0x180425e84d50ff2 0x1ee24c8c06d109e))) (q (q (w 0x2f744248155173e 0x141c23a84910fb2 0x13bc4298ac512fa 0x2f1e1a8806d109e) (w 0x1c945c08b9515cd 0x1e044e887151456 0x2c9c4aa8b071372 0xe6c5e38859133a)) (q (w 0x10e422380ad096e 0xd4430b899102da 0x213c27789710d56 0x217442d860100da) (w 0x2b14286416d8ae6 0x214c1aa8bd90e4b 0x2646036884f09de 0x10e422380ad178d))))) (q (q (q (q (w 0x1aac5788351178f 0x13bc42d83d51322 0x12c24c8c06d109e 0x42c1aa8bd9888e) (w 0x14344be86ab0786 0x1fe4424814d1596 0x163c32482f705e2 0x1804429899110b2)) (q (w 0x215c59389d110b6 0x2646036884f09de 0x264425e84d512c1 0x216c300806d109e) (w 0x21740b68b2713a2 0x2f24427416d908e 0x1bc44a88acb00da 0x213c27783a50cc6))) (q (q (w 0x26b44fc496180da 0x16342e883930a1e 0x1bc44a889d10c9a 0xbdc2778663164e) (w 0xe941a88853158a 0x258426a87f9097a 0x2174036884f02da 0x1ddc42a4991908e)) (q (w 0x1d1428c87a70eef 0x192c2cc86090dfa 0x15cc59389d10c9a 0xbdc4c888591762) (w 0x258425e84d50ff2 0x2174425885109de 0xe941ba85d3108e 0x5b6036884f02da)))) (q (q (q (w 0x54c3fc8b671091 0x141c4b0c499028e 0x10941aa88530e4a 0x213c35584d10d56) (w 0x2f1c376499180da 0x216c036884f07aa 0x193a376c351069e 0x2b9a327c8490906)) (q (w 0x143c1a08475051e 0x27e60658be2935b 0x5543ec8bc78f72 0x285c42489ad02a6) (w 0x12f426a864b05d2 0x10ac42d86010dda 0xd4430b806d109e 0x198c4a8885d1322))) (q (q (w 0x213c2778b2713a2 0x3345a646ed80da 0x1ae442a884506c6 0xd8c23643d787ae) (w 0x1f641eb8a2e9323 0x11d424883870726 0xe94215834f0a0e 0xe1c1eb87d8935b)) (q (w 0xf5e1d284750922 0x54c3ec84830f51 0x143c3918af51092 0xd8c33186f107ae) (w 0x1ae442287a710aa 0x1b442783a50856 0x2f2621c846c87af 0x2f764298393161d))))))) (q (q (q (q (q (q (w 0x156457a864f0c75 0x217435c8a2f0e46 0x143c1d2842b069e 0x2674378891517ba) (w 0x13543fc83d70cc6 0xe94215885d135a 0xf5e036884f0dda 0xf5a376cb970fb1)) (q (w 0xf5e036884f09de 0x12640a3815307f5 0x111a1fdc50d0a0e 0xf0c25884b70226) (w 0x215c2c7864907f6 0x216c30084d112e2 0x213c355835510ba 0x2c9c4e8816d00da))) (q (q (w 0x2ffa0b6c3d710b2 0x217428784750922 0x2e5421c8bcc87f7 0x12445c08ae90fb2) (w 0x1e044dc850708ea 0x2eea4d6c601133a 0x21240a987d90906 0x12f426a864b142e)) (q (w 0x2c9c4e883fb135a 0x193a1fdc85d0c02 0x1c8a327cae915ea 0x2fd43fc864f17c2) (w 0x193e42d8acb0f4a 0x10ec5268b951701 0x16640b78bdf0f22 0x191c3fc81df0606)))) (q (q (q (w 0x193c25e84d50c96 0x21441fd83f31822 0x1bc442c88151096 0x24543c089b90cc6) (w 0x28ac59389d1133a 0x217442d8601160e 0x1b4427816d06ea 0x190453d416d87ae)) (q (w 0x2b9c57a83350ff2 0x1b442788490552 0x2e62327c6630de2 0x12443ec864f02aa) (w 0x193e036884f08ea 0x1bb2526cb8f1091 0x1ee45fa8a4d02a6 0x2b2c3278507085a))) (q (q (w 0x216433186f110ba 0x213c0b683a507ae 0xd8c238464f80da 0x211431080cd10aa) (w 0x12443ec86b90cce 0x26744dc850f08ea 0x1b4427816d074a 0x28ac1ce88588ddb)) (q (w 0x188448e439d960e 0x1d141dd8790923b 0x14641ee85bf17ce 0x21543bb83630ab6) (w 0xe141ce8573123a 0x214437683f3071e 0x1c54493885d1096 0x21645838a2b12aa))))) (q (q (q (q (w 0x5b41d285d307ae 0x2e6a0b6c06d109e 0x5b4526815302aa 0x1bc4036884f09aa) (w 0x213c277864f0cc6 0x128c4f7416d80da 0x28ba099c8530266 0x2fe21cec34f0ad2)) (q (w 0x143435583cd06aa 0x213c0b684d31596 0x30e425843bb80da 0x2fe4327c3c707af) (w 0x2fe2376c35502da 0x1bb435547778b5a 0x2752376c06d109e 0x283c283885907e6))) (q (q (w 0x213c0b68bf90b1a 0x2936376835100da 0x2b453dc3b3096d 0x2e0657884470016) (w 0xcd42ff82e915b9 0x198c37882a915ce 0x21240aa8bc6971f 0x213c4aa8693171e)) (q (w 0x1f645c7c16d00da 0x29345cbc4750922 0x1bb41dd806d109e 0x1b4427816d09a6) (w 0xeee036884f09de 0xeec1d284d31595 0x1bb60b6806d109e 0x2936311823f050d)))) (q (q (q (w 0x5025ccc56912f5 0x13bc3764b9b80e2 0x2d02376c06d109e 0x29fc19a4bbb80da) (w 0x2e3c3764a7f95ce 0x283c24887d908ea 0x213c1dd83a51776 0x2e7c4244a0f80da)) (q (w 0x2474578890b0872 0x163432e82e90f4a 0x10b41c289d50f72 0xf5428383f3071e) (w 0xeec1d2834f02da 0x13bc50788590dda 0xe945cb806d109e 0x1bb4036884f0776))) (q (q (w 0x5b4036884f09a6 0x137426c835a80db 0x162c1e88bd282db 0x1c244ed43bb8b0a) (w 0xe6c53a44d99812 0x1bb625a84b70872 0xa3414582590495 0x10f406884728e13)) (q (w 0x116c1e588fa8f4b 0x168e2d185d091f7 0x1972507c10b0969 0xe9c5904a75979e) (w 0x16a418b865c9643 0xb940558248971f 0x1a2c3854b9785c2 0x302403880731777)))))) (q (q (q (q (q (w 0x2f1e1b187a507c2 0x2f364ce87810bb5 0x19725e7c06f1225 0xd543554bd3864e) (w 0x2b142d14bdd86a2 0x2fd622285fc8b47 0x19625ffc1ed0cb5 0x32409d4c098b1a)) (q (w 0xf441e384b09873 0x2e7606d8b9c9877 0xd6a396c72d0ef1 0x8fc17147798796) (w 0x30fe17d8334987b 0x19625ddcbbb0741 0xd541eb4c418b5e 0xe7a621cbd50776))) (q (q (w 0xe1c0ca439f809a 0x11544a04c4587d2 0x31261d183d6988f 0x10e425d80fb0279) (w 0xfb41ae806708da 0x7940e94c4b87d2 0xd7428a853c989b 0x1f403c8a1a989f)) (q (w 0x314e2d4865898a3 0x315623084591281 0x2e2a62bc3551891 0x310a62cc13d01fe) (w 0x285c4c74c438756 0x285e07d8bae931f 0xd9a56acad50b89 0x316e237846d003e)))) (q (q (q (w 0x169e1ad85a717f1 0x303262ec05507d9 0x311a606c5a11866 0xda41f44c4788b6) (w 0x197e291865e98bf 0x12dc257c0ad095d 0x2eaa630c3ab1282 0xeac4a084b70872)) (q (w 0x1e3e3c784fa9757 0x318e2b081870a7d 0x4fa632c30f05c1 0x11f45754c6781ae) (w 0x2a0a635c84f18d3 0xd02636c9cb18aa 0x2b5c4234c6f8292 0x31ce00d836698e3))) (q (q (w 0x74263ac3c5155d 0xebc1f641d1822a 0x111408984ba98ef 0x31ee1e385d098f3) (w 0xd6a20ac41514c5 0x298e2d08c33159e 0x124a567c34f180d 0xf1c3d04c078726)) (q (w 0x31f612d82448f43 0x15ba63dcc7b145d 0xe6c1f847a18f42 0x320612182e698ff) (w 0x1e1a641c6c50455 0x1cb42df47878dfa 0x15dc2ae839e8e5b 0x2c1c53c875d1456))))) (q (q (q (q (w 0x212c4288515164e 0x215c42c858f00da 0x11c46398a22873f 0x4f22aec99d1372) (w 0x6fc0828579008e 0x1bcc5c4855c808f 0x13dc20486ff13b6 0x13fa2aec4c3097e)) (q (w 0x15645174a7988fa 0xfb41ae83a30a7a 0x28ba5c4c4f307de 0x28241f98067177a) (w 0x1df2504c4f31606 0x11c427f806706ba 0x25444df8985027e 0x2ef63cb878d0f2a))) (q (q (w 0x18cc2ac837b1411 0x212c4288bbd034e 0x16ec036884d09e6 0x2ef61b683f09413) (w 0x43c51a8a1b18a2 0x12dc1eb8a65015a 0x31844a083ab1886 0x30bc5df4a3589e6)) (q (w 0x1bcc1b3884708da 0x15744ed8001008e 0x212c42884ff0812 0x130c25f84bd102a) (w 0x21344278c6b09e6 0x249c39a858f00da 0x1d744aa8b090d26 0x13dc4ea4001964e)))) (q (q (q (w 0x215c1cf858f0002 0x1b44268859146a 0x1fe426184bf097a 0x216c4278c6b098e) (w 0x26fc5d5400190ba 0x13fc39f873512a2 0x12f463083f3109e 0x1b442684f318d6)) (q (w 0xe7e427847d008f 0x13fc319837f034d 0x12d20d3c7350f1a 0xdb421c8a0112ba) (w 0x18dc2ac854f172a 0x12d22aec4f30c66 0x4f450d80fb0886 0x15a4033802906b6))) (q (q (w 0x214c2a783ef0aae 0x10e4507495d89e6 0xdb42368a1b1403 0xeb41d1895d06ba) (w 0x261427f83f31896 0x1fe425e855d0f2a 0x1b442684f3098e 0x69c51d89bf1202)) (q (w 0x130c2dd85370c02 0x212c4278c6b097e 0x1eb450441a790a2 0x14dc30081a70c4a) (w 0x213c63584c3097e 0x442e839f0a36 0xdfc4ed400190b6 0x11ac022853d0cfa)))))))) (q (q (q (q (q (q (q (w 0x3ec598813d01aa 0x176c04e8439096a 0x15ec2ba863f0bba 0x13fc1f98c4b0736) (w 0x2c243ae877f0e96 0x2c9c4ce87350d26 0x215428a892712aa 0x205442588510002)) (q (w 0x13cc26184bf097a 0x1b4426884f18d6 0x216c42e839f10ae 0x2df2000c84f08fa) (w 0x111450741a7833a 0x13cc3d38000873f 0x31c22aec06d109a 0x35c5c58845020a))) (q (q (w 0x1bfc0338baf0052 0x30c1ae836107de 0x212c428846f08da 0x1145a14795902a) (w 0x1c7c3cc8003043a 0x25c2a0835b0c46 0x4f41ae836b108a 0x211c1f78b6b0276)) (q (w 0x12d407d8111175e 0x286c00987950872 0xfcc62583ad0746 0x1cd43498b0909fe) (w 0x11c28f892712aa 0x212c429855d10aa 0x174c26184bf102a 0x21342798001073e)))) (q (q (q (w 0x217426387f900da 0x11f463584bd109e 0x6b42aa4001909e 0x15763c68632873f) (w 0x1e0a3cacb6109fd 0xd543bb47839612 0x1b437a884c8eef 0x20563568b6a8f5b)) (q (w 0x1eb43128847908a 0x12f421c84b501f6 0x1b442684f318d6 0x255458485aa9097) (w 0x25760d6819e90a3 0x1eb431288511089 0xfcc498484b9096 0x213c23e884a90a3))) (q (q (w 0x16f42e888589097 0x16341ae853d0ab2 0x285c2ba83f307de 0x1a4c3ae874b09fe) (w 0x2554593899d0e6a 0xe6c42b8515124e 0x213c25884b51282 0x21342798c6b097a)) (q (w 0x216c425885500da 0x1bb41f984ae9413 0x1cd43ae877f09fe 0x215c28a8927164e) (w 0x12f44278a09008e 0x2134279800118d6 0x216c425885500da 0x283e1e6835a9413))))) (q (q (q (q (w 0x2826504847d109d 0x196c32b83cd16bd 0x2d7e1aa85b4946b 0xe8c4d384af0961) (w 0x2e561e68b6189e6 0x17ec05582d918f9 0x1a4c6334bab896a 0xdac1f7806712aa)) (q (w 0xd6c25b83ad1436 0x2eac2208445095e 0x214c3d68623108a 0x1b44268b9509e6) (w 0x213c42886570cb6 0x11c28f8c6b097a 0x642580011412 0x178c25a80fb108d))) (q (q (w 0x31ac25e87ad0c46 0x4036884d09e6 0x1cec56940019412 0x11f40004047881e) (w 0x13542864001909e 0x1cee4b482e2895f 0x13c41f783870931 0x214c0008bdd1352)) (q (w 0x2fb23d6c06d109a 0x1f643d6884780ce 0x13c4283850d028e 0x21340008bdd1352) (w 0x426a885300da 0x13441fd86aa8f5b 0x2f744d484f107f7 0x214c036884d0002)))) (q (q (q (w 0x2f741a789609097 0x26b435548518002 0x13c4425850d10a2 0x21340008bdd1352) (w 0x212e42e885300da 0xe4c1c38ad9145d 0x2f744d484f10d56 0x111c259485190a6)) (q (w 0x544042800b163e 0x14345b183ed0932 0x21441a784d10746 0x2f744d484f11096) (w 0x214c036884d0002 0xfec28340858ba6 0x214c5ee89a9010a 0x4036884d09e2))) (q (q (w 0x12ce4c7884887f7 0x29942c5808b121d 0x2d8c1f483ed06d2 0x2f744d484f10756) (w 0x18ca045c5d310a6 0x245429e85db08ca 0x14544ce874b0f02 0xe7458788550ab2)) (q (w 0xfec300808b10ae 0x143c28384d10d56 0x2f744d484f1010a 0x214c036884d0002) (w 0x32c09f408590ba 0x1f6442383ee8117 0x26a42788491070e 0x214c036884d17ba)))))) (q (q (q (q (q (w 0x4042885b074a 0x144c56d87aa87f7 0xe941a7813317aa 0xfec283808510b6) (w 0x13c44298bdd1352 0x4ce000806d109a 0x32c570811b01d1 0x1ae43ec87230906)) (q (w 0x254434e884902a6 0x4cc5d886630602 0x143c3d687f910ba 0x2f744d48507097a) (w 0x21442d83fb10a6 0x1b4426800109e2 0x1f642418bb28237 0x19c2c684b302a6))) (q (q (w 0xfa41f6835d182e 0x214c5ee89a909e2 0x319c422413390ba 0x198c311806712a2) (w 0x147c1c489c707de 0xeac251839d161e 0xe943d6811b0266 0x12f4287808510b6)) (q (w 0x2f744d483fb0a0e 0x1b442684f110a6 0x26842d340858002 0x2c2c5f687d88237) (w 0x1aac1c383ef00ce 0x214269850716c2 0x13c44298bdd1352 0x6000806d109a)))) (q (q (q (w 0x1962036c0c915e5 0x1a5416940858c22 0xfee22a8af08267 0x11962d685a106b6) (w 0x111a259c6730001 0x119460545a7815e 0xe962698853074a 0x30cc5788439173d)) (q (w 0x5543dc83a5069e 0x19d4338884910b2 0x19a442e84d30a1a 0x442684b3109e) (w 0xe341d28b5488cb 0x213c334885d08ca 0x2b721d2c0010966 0x14341ad845d067a))) (q (q (w 0x214c269841f16c2 0x2c4408b84b488cb 0x2b7452a8611152a 0xcf41d680071752) (w 0x2b0c50281e90426 0x11941c983870ba2 0x1434630814d02aa 0x212442c84d3083e)) (q (w 0x19d4338884f10ba 0x41d286730cd2 0x134c334885c874b 0x4339884f0a0e) (w 0x26246114465874a 0x22c21c86a90962 0x54c3ec83f3173e 0x2174269850b00de))))) (q (q (q (q (w 0x19d442483a50cd2 0x216421887b9109a 0x19cc42784650ce2 0x134c551408b8002) (w 0x213c42e885908cb 0x22c33986690ce2 0x1962045c001074a 0x19cc5a043a583d2)) (q (w 0x1872000c0010116 0x2b54569408b88ba 0x146429e44b3881e 0x182c3048bde8d57) (w 0xf261e480648e47 0x5923d5c51d1289 0x16223d6c02d0152 0x72c17247b9839e))) (q (q (w 0x1fe60e682e68fb3 0x1932423c51d0b15 0x15945ef484b85ee 0x414345484d8ac6) (w 0xa8461f484f8206 0x139c271835a90a3 0x215e1df859e90ab 0xa7e175829f0669)) (q (w 0x2176172825b05cd 0x243e49382ef1749 0x21ac007800d1035 0x258608882e4928b) (w 0x257601481f512b9 0x17d24a2c0091289 0x2b624c7c45d08aa 0x73417249ad89e6)))) (q (q (q (w 0x263e28e898e940b 0x7da504c08107e1 0x263a0d0cb1d0342 0xc40fb498f8c42) (w 0x12dc05684b09437 0x2b0e192865a94ab 0x199422d84550969 0x147c2fd862695b3)) (q (w 0x2c3e11c82e095b7 0x126a5a0c9f707bd 0x307224bc49706a2 0x21ac4a2449b8f0e) (w 0x2516210850c8f0f 0xc6c5aac2b90681 0x2e56102884496c3 0x2ada5cfc24305c5))) (q (q (w 0x19941f683ef078a 0xc64084812c878b 0x2e9618d8340956f 0x2eae18f831b0f0d) (w 0x248a4d1c1e71345 0x2ac1704bb1922a 0x7ac0324bdd85ca 0x7da5f6c12b025a)) (q (w 0xba419b4c23830a 0x30ce4e584b4985f 0xcba52fca5f066d 0x312e0f38c3f84b6) (w 0x1de2628c0a702d1 0x1de625d84b708ae 0x17f42fa825f0489 0x165e2cb864898c3))))))) (q (q (q (q (q (q (w 0x7da635c1990515 0x67a638c16702ca 0x67e2a785570362 0x1612639c2ef066d) (w 0x1de2626c58b189a 0xe161f883ed070a 0x177a3bcc3ab0b15 0xf2c21b46dd8dba)) (q (w 0x32163bf85de8797 0x292a138c22504e1 0x16e2293c3490a4e 0x180431a4c8783da) (w 0x322e20788ec9913 0x12da646c3f30b89 0x323e5bf844708ae 0x2a5a648c457088d))) (q (q (w 0xe241f74a9786d6 0x30ca649c41b145e 0x135e1a884d717a2 0x2f4628784e31351) (w 0x19222d8c5b10cb9 0x96c1254c958b1e 0x326628a85dc992f 0x326e2c383c70b15)) (q (w 0x171a64ec40116f5 0x7340004c9f8802 0x19dc1fe872c9943 0xff45a084fe8e5b) (w 0x4044014b418cee 0x4044074ca390f6 0x16942c34ca5910e 0x2bce06b8af28b4b)))) (q (q (q (w 0x2cea653c3fd07bd 0x321c1724b3b8cee 0x198a643cc9b0b0e 0x1b0254cc2f11532) (w 0x81444e4ca98d12 0x2438e4cab8f9e 0x22656c8d9001a 0x1fda657c1ff03f2)) (q (w 0x207a658c1ff03f2 0x3c440800d0012 0x32d60e581669967 0x32de32c84610c35) (w 0x3c4114cb98cba 0x70c0e580091977 0x3465d4cbd912a 0xa3265dc8950012))) (q (q (w 0x25b265fc19701b6 0x18da4b6c5f70f32 0x2bc25d478f8f1e 0x330e31285569983) (w 0xb82662cc2506e1 0x148413e858703da 0x14742ab4cc7838e 0x332e1b188969993)) (q (w 0xb82666c51d0aa1 0x32dc5c74ccf84c2 0x2e5a5c7c3170b52 0x2a7430d4cb7862e) (w 0x2ffe5ff8656953b 0x33460fb81c514b5 0x334e0e285a90b0d 0x33560e181e705c9))))) (q (q (q (q (w 0x1862667c259199d 0x103c45b4619953a 0x65c0fb4a9d87fe 0x336612c828c99af) (w 0x336e34687470305 0x23443e581fb0fed 0x337e62882e699bb 0x23a2670ca9f1171)) (q (w 0x18043e74ce38c02 0xd8c4324ce58fa2 0x33a628a886c99cf 0x16d2675c3090681) (w 0x19640e68ced87a2 0x98c6678cef8cb6 0x33ce18982e099e3 0x2b6a67ac1cd0b15))) (q (q (w 0x2cc1344cf78c42 0x188428d855299f3 0xf3e1e7850c99f7 0x33b632c8ced0cb5) (w 0x11d42854cfd84c6 0x33c41a04cff897a 0x122c2594cf18612 0x109c216835a8967)) (q (w 0x34064e5865c884f 0x17022d2c1c50b49 0x43c25b4d038cd6 0xff427e4d058762) (w 0x34262ad85c09a0f 0xe724b0c31912c1 0x2a0a1cec351158a 0x2bc25fbc5a117ee)))) (q (q (q (w 0x16c08b4d0b89de 0x343e56285069a1b 0xd6a688c5a10cb1 0x44425a4d13885e) (w 0x345e1c985709a2b 0x34661c983871239 0x270268dc1b70aa1 0x12f432e49c18906)) (q (w 0x347e1d583ec9a3b 0x13c4210807f07d9 0x19a433988c89a43 0x145449c8b069a47) (w 0x349624187dc9273 0x15c2693c4830fb5 0x120c3f24d29871e 0xd5421a4d2b88fa))) (q (q (w 0x1dbc2df4d2d86a2 0x1a5e34b86488b7f 0x11fe3f8847f118d 0xa2c14380a70495) (w 0xf61c8803c9a5f 0x26321c8c3d300c9 0x324a698c34f1616 0x72c6284c93869e)) (q (w 0x2c42699c2e305ca 0x12f453a4d35839a 0x8343c34d378ede 0xff4432420d8426) (w 0x8443c34d3990e2 0x156c4364d3b8416 0x34fe26a897c9a7b 0x2cc10e85ff04d1)))))) (q (q (q (q (q (w 0x47c168864b0167 0xbdc35086db13a2 0x1a8630a835a823f 0x1732290c52f0a41) (w 0x1441e445cd83d2 0x16de29985b68793 0x2e0a5b0c14516c1 0x19bc5dc4b838c1e)) (q (w 0x2aa63358aa89773 0x1b823fbc00f0fed 0x19ac55346e18cd2 0x1e2e297878a954f) (w 0x149a428c66910a1 0x5fc663452782c6 0x341e33b8d06998f 0xcd25c7c17d171d))) (q (q (w 0x287c4e34d418cf6 0xf1622d83c4938f 0x33c226bc35909ad 0x19c449f4cf182fa) (w 0x2ba63348ae8927f 0x2d92591c34f1645 0x19c46084b658cee 0x29063378a409823)) (q (w 0x1eaa5efc52b17bd 0x14a442647ab8c42 0x1c8e2958722909b 0x20fa1c2c4f30709) (w 0x19cc3ca483f8a52 0x12ce33984b28f2b 0x1eda5f3c67117cd 0x19d448b47b78cd2)))) (q (q (q (w 0x2c3633a8b0c922f 0x37e06f800701c1 0xf12070c6710e9d 0x13cc59143c591f6) (w 0x23ee2798c428e9f 0x2a62591c66f17e5 0x7942da4a998cde 0x32ce4408cb29887)) (q (w 0x350e3cc861f0bed 0x45a6a2c1970e11 0x34826a3c005000e 0x134c52a4d218756) (w 0x352e25e84b49a93 0x2474310851d16ed 0x353628a853e96ef 0x1f426a7c3ab0709))) (q (q (w 0x200a6a8c8bb07fe 0x75a6a9c7b507fe 0x35562c0805d03ca 0x355e15982af1751) (w 0x356645d836311c9 0xa2c1428623192d 0x15c264bc007004e 0x281a6adc551184a)) (q (w 0xab26aec55906ba 0x2392369c6af0da6 0x10d42834d5f8ab6 0x35861a8835508ae) (w 0x74a6b1c4f307dd 0x74e2c3858500ba 0x22b26b2c6bb0311 0x295a6b3c7c30802))))) (q (q (q (w 0x18946354d698106 0x35ae17b86e098d7 0x16e26b6c3ab11f9 0x238a64dc5871936) (w 0x156c46f4d6f8ab6 0x35ce0078c709ae3 0x7e40ff8caf001a 0x3400786e49aeb)) (q (w 0x35de0ff81f9195e 0x35e64668897055e 0x19fa662ccc50aad 0x12da6bdc005075e) (w 0x2941714d7d89de 0x24d615589349aff 0x25b26c0c4d31769 0x1864620496d847e))) (q (q (w 0x134c32e4c418b5e 0x331e66386669b07 0x5ba351c6a30271 0x7cc6ba4d85860a) (w 0x23726c3c33b05c2 0x362646c88dd8c02 0x3c4cb86011959 0x362e6c48009001a)) (q (w 0x5aa6c6c1cd0b0d 0x14bc004800d001e 0x18940cc8d5a9b1f 0x364e11887f69b23) (w 0x22e26cac00f02c9 0x23b26cbc7cf0802 0x6ccc8ef0c02 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(30,941344690761965702),(35,4722875446808653004817),(54,252231819058159630),(66,1139544312226742453),(69,1135041812513890484),(89,6936804533559882047509),(111,12215058583),(112,14020088509202183315548),(134,846779545692643467),(141,76473487373228242582012104),(143,69289822828910869462437631637948964890),(153,1950091627960025114),(155,247725469041106958),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,125359158263965),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,194621209362531),(196,1324087979945549830),(197,1324114368224616454),(202,8486502187386772472008),(207,74357461319984127709397126),(208,8486322025257252274310),(211,9076838540037728952455),(224,1342130966025822218),(232,1094503914618151051),(233,8707921672960638042284),(234,8633918497494601515146),(235,1053944578930204810),(262,1085473625283657782),(268,72542670448848202592682128),(271,16616688732438838669006218255830958086),(277,11289668611578937106450),(278,282280554095039643588122443794),(279,11289920815357093109778),(290,837769598330101906),(291,1089973376620331187),(292,1089971177462849682),(293,1089973376486105234),(311,56831271426889701649070910516559888418),(312,11437499272096421175334),(335,11806492703664504217625),(351,105565532897432),(352,596758434119240261596547211430),(422,14794739153262386675778),(435,12027736546106405347334),(449,1504253408134668358),(450,1026934528051200142),(456,1067447679351627914),(462,76171219020334487710736585),(463,1108013067185733801),(464,1486246156249423882),(466,139104597016749),(477,9298240006267967611082),(482,9113718514638158160014),(484,111611974123661),(485,8855446083207178027152),(487,8302034753246612160653),(491,1089993170380030154),(509,70730351792735763090227404),(522,1085492868750647503),(531,1026944424327389329),(543,1522279351851835410),(562,1139543211977146575),(575,1089994265327452249),(587,15034163352),(589,511805950012325080320407124920532285849666),(592,1107994922089635975),(599,1013431975908999325),(601,508966138030530577),(613,247617025508219547944967749660),(619,1139532765811146906),(620,55497419007051623021921723318199173186),(629,1139536064882999453),(630,2744641),(651,194620672491619),(652,194621209395299),(653,16242262243),(655,15705358563),(656,16577749175),(657,16443400371),(659,29922832695026112912244742),(672,12619095225769453584454),(677,133056142303399),(686,1855553423006302296),(691,13282160193960348811304),(695,8892393619499203035336),(696,131957033337000),(715,114852675792886373519163437),(718,2515288693821595256373964144181282),(719,13429788193594314162220),(721,72846451646456524242059469),(722,1085496717980590253),(723,133055135768755),(725,188022394601527),(728,1139531665762648237),(729,1135039063399416012),(730,1080994218401956012),(731,1135037413930541228),(732,1135039063399170220),(735,15200693639618629533776),(742,15906717905),(759,69520909405732027682111622),(774,1067481768373346442),(779,138554908754132),(780,1103514965451964596),(781,134706416484532),(782,1135041812513849524),(783,138554908508340),(807,8929291606847666159821),(809,16443482301),(815,9335115471769533120691),(817,3539072),(830,14351864145614343323654),(831,8486502186836680622214),(832,14499438098204019736582),(833,14647012050793696149510),(834,14315123789751604543522),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,4722875449006535221308),(841,3514655),(842,3547451),(843,13688060632172052971580),(845,3449113),(846,3547417),(848,9335156008563756302517),(849,202861640335374),(853,108211921663782136115421254),(854,2351232),(855,14499591230488700059682),(856,14794739135668052885538),(857,1058448728514674830),(858,14499591248083033849922),(859,3187043),(860,16309272759),(862,8296332496021207130562548075782162),(865,3186995),(868,3383607),(869,1292603468309823568),(871,3547447),(873,2028399433919380983149711151349784),(875,3350841),(876,70372435574809),(877,3416379),(878,1418697662014308402),(880,1711436585595797564),(881,3350845),(882,1035908187906162790),(886,7505387898412310108050120418091106),(888,3547457),(889,3187015),(890,2015439),(891,3219795),(892,307039356319737415769300418588),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3285353),(899,3318109),(900,74357866968201516813566098),(902,13577380161131182161997),(904,1544778107864006670),(905,157235464585233),(906,3514703),(909,3187027),(910,1089951383434608754),(913,309520375071023889232731373602),(914,72846193360510996046315680),(915,70374045990929),(918,4169450606599229603919),(920,1080944184179867760),(921,702641815480746012),(923,3121505),(925,8965964399367460831366),(926,70375254491216),(928,1053922586415644778),(929,1441220604597854264),(932,12322934004627232383050),(933,3449191),(934,2941056),(935,126457797533901),(938,8523422688884410474671),(941,1661887643308867626),(942,3416427),(944,3481963),(947,9076626847213594812551),(949,13466573562360965169186),(950,202317723656272),(952,13614273655877214765116),(954,3022976),(955,1139543762806735053),(956,129207784562858),(958,999912930018443345),(959,3416435),(960,3449203),(961,3039575),(963,819754099772031030),(965,1090000867430719627),(967,4722888953758908874808),(968,1824012830639751234),(970,522474737889902672),(972,1108019114164265138),(973,1292566082363998234),(975,576529479028670524),(976,623994626214575619725585899720),(978,188024206442515),(979,16309346526),(980,70374650331191),(981,73451099037217024275710150),(982,116009685147786),(983,2809984),(984,623994626214575619725585907912),(987,68727060922472),(988,1062978718233125003),(1003,684627416971264024),(1004,846779546028163211),(1019,1026919683100868776),(1020,1058448728716075162),(1034,8590385178),(1035,1107986675685277831),(1037,819735405792378934),(1039,837749804301860922),(1041,864771402066083904),(1043,927821796849270862),(1045,1008886590141939808),(1047,7822338331537795268742),(1049,355825057190330382),(1051,11806492703664504242205),(1053,76473450457222095885148360),(1055,259998541189180248672323338274),(1057,1135006073687965820),(1059,1094503917571096746),(1061,114852675792881974466011165),(1062,309519165997612314212440637474),(1063,15089733922307694616582),(1064,175930249584693),(1066,1026944424931295389),(1067,13429788193594314203180),(1070,102816485294234),(1134,138553833988211),(1145,13429788191944845393964),(1146,1288072928096919569),(1147,196819561537603),(1148,196819561537571),(1149,9298249016216605442255),(1150,999912930287362190),(1151,626471413208890032881827225804),(1152,3383583),(1153,2629919),(1154,21542158358),(1155,1035951067181686880),(1156,1035951069798907993),(1157,8590467132),(1158,1080987066072694873),(1159,70373106737181),(1160,8191286726563405881489),(1161,576496490189602830),(1162,3449209),(1163,8892393607395178717240),(1164,1107986124989841558),(1165,3088753),(1166,1094503917638443206),(1167,170428060852274),(1168,4722888953758640373816),(1169,1693417239149863000),(1170,2892063),(1171,3383424),(1172,576517382521610257),(1173,70375724220472),(1174,1013431976244936864),(1175,2891904),(1176,70375254458448),(1177,8855473062466563088465),(1178,16617053857906804222971016431100248089),(1179,3481959),(1180,4722884455657577693222),(1181,1107986125593845910),(1182,3088512),(1183,63779258556504),(1184,129207381934287),(1185,1107986123713880115),(1186,8302034753246746378385),(1187,1026940026280878283),(1188,68916963049800271264268430),(1189,3023183),(1190,70376328331344),(1191,1026937277300465809),(1192,3547423),(1193,1094478076094898346),(1194,3506304),(1195,2547840),(1196,8855139778499468304443),(1197,103371348868282049330593807),(1198,12215181455),(1199,1107986675684237335),(1200,139100771664029),(1201,8590729296),(1202,13577380161130913726521),(1203,1855545175393828929),(1204,1094477525801844870),(1205,11806492736650255753272),(1206,76171403528304869921726647),(1207,1711436585125765173),(1208,133056679387341),(1209,4612194984016065790008),(1210,2629947),(1211,725165861937872960),(1212,995401079087431744),(1213,1139543212648366288),(1214,1026944424863858842),(1215,9076843046387410460847),(1216,1139543212648317130),(1217,576496490458038286),(1218,3514721),(1219,2892097),(1220,3481935),(1221,576517382521610254),(1222,8892344075504450085024),(1223,1094503917571219669),(1224,1540287703315791951),(1225,2580767),(1226,1008927823102967904),(1227,1134987379708313724),(1228,1026944424931369167),(1229,9335079445721628926112),(1230,3440768),(1231,9335079445721024561305),(1232,1139536065151606984),(1233,16980345005),(1234,139102986444973),(1235,139102114128026),(1236,1026944424327389391),(1237,8301989711202151415872),(1238,129206576603334),(1239,2629943),(1240,2810167),(1241,1292563883072208918),(1242,16980418780),(1243,9335065930524431892640),(1244,3449175),(1245,2810143),(1246,48383209455638),(1247,3383639),(1248,576524529481211929),(1249,1292563883072307222),(1250,76473487305665451004592308),(1251,9298267032263778271442),(1252,9076838516396282732694),(1253,139103523545288),(1254,123157516853302),(1255,2892119),(1256,3416445),(1257,1008911881861857337),(1258,70376328364112),(1259,138551418585212),(1260,3800425639383830544401),(1261,14315123807345938333762),(1262,16980418748),(1263,56826413437437686706446470),(1264,999920077448102027),(1265,106115422896301),(1266,1108019114365698226),(1267,135256239546546),(1268,1139516821147631770),(1269,846779546229497995),(1270,1062978718233223343),(1271,76171292811814382176207058),(1272,1094504467595583658),(1273,16510623951),(1274,3383631),(1275,2892111),(1276,157235464577041),(1277,2744607),(1278,1292577078822617102),(1279,15033958529),(1280,999920074092601427),(1281,67103057766469779151585335),(1282,1058449279075868826),(1283,1044962120432017583),(1284,8191286724913870004363),(1285,1040432130981970062),(1286,1134992872366907451),(1287,1067478470241165512),(1288,8486340029205837258813),(1289,8929061886975671803965),(1290,842269348726947979),(1291,19194405007),(1292,1612350795918393382),(1293,896312544523829383),(1294,8634085096041432768608),(1295,135256239546578),(1296,1035930179346415643),(1297,8590114830),(1298,16107962497),(1299,869297544702107818),(1300,9076640358562769608851),(1301,3481969),(1302,1914100217960792144),(1303,9298244509318241714380),(1304,9335079445721024831641),(1305,1135039063399211180),(1306,9335151511563212128465),(1307,3383659),(1308,8523395675534191083655),(1309,3383667),(1310,1661887643309064234),(1311,8634076141075893010570),(1312,4612208486566060326968),(1313,1135037413930401964),(1314,102816753819802),(1315,1855553419583389752),(1316,2028448957264014187361744988487686),(1317,2028404384168011861222355525255174),(1318,1094477526137757862),(1319,977373487780929670),(1320,1630414672786972770),(1321,828762947891413043),(1322,122060556288147),(1323,8191291231259122057351),(1324,1666400589322010674),(1325,8633913992245169733770),(1326,80273879416966),(1327,4722659249834732896282),(1328,576522881220673615),(1329,9335137998015148269772),(1330,16242229475),(1331,114852675792886373586575389),(1332,129207784136843),(1333,1058467972115906702),(1334,129207784038539),(1335,175930450911287),(1336,1139543212648317098),(1337,1508776251497447504),(1338,111230510447942461811466320),(1339,96216797241383),(1340,193522637217872),(1341,70730351792729715171868810),(1342,8264979077780931534899),(1343,96723400612533923681411128),(1344,13577380161131920498705),(1345,1139544862318485724),(1346,9335079444071958790344),(1347,134706416525492),(1348,139102986403957),(1349,999920077649698963),(1350,139104060407989),(1351,788221204657979531),(1352,11585073225236054728730),(1353,23018553366),(1354,134706416476306),(1355,8892330556458223648903),(1356,562985691509047338),(1357,1085497268072218825),(1358,1080977166776803345),(1359,1135020363647705166),(1360,9113718516837114306720),(1361,1085491220020134095),(1362,1139544860908855483),(1363,14020088508102268911676),(1364,1657393389933256784),(1365,125359426871496),(1366,7084252354570109820987),(1367,1026942225639637192),(1368,1094498968359362743),(1369,1080969475833266320),(1370,864795044787683484),(1371,76472675500278829288685715),(1372,864792845361717400),(1373,1693423836420571161),(1374,8634112159971199967296),(1375,1058442130840731787),(1376,2015457),(1377,1139544860908757149),(1378,1085492869623087313),(1379,16309346529),(1380,1094477526070542490),(1381,1013431976714641568),(1382,139104060407869),(1383,15034163405),(1384,999920078119674058),(1385,1585329197751664657),(1386,1589841044790149200),(1387,1094477526070509718),(1388,135804250398874),(1389,74660172426280092535537842),(1390,139104597319868),(1391,122059885224090),(1392,19193348121),(1393,11326598117525976858630),(1394,9076626847213997441171),(1395,70376529526840),(1396,68727194976312),(1397,70375254491224),(1398,1108012515953549478),(1399,270248416054059033),(1400,8634076146573720010956),(1401,30790016974862),(1402,1441220604597829661),(1403,1585320401054597185),(1404,522465939649167416),(1405,72543851211628798608523421),(1406,7505387856700126030729720984199195),(1407,1693488165703123032),(1408,13356005721448725102666),(1409,4722803380417381056534),(1410,869298094524833945),(1411,3473536),(1412,3514711),(1413,1026944424662892697),(1414,21475368985),(1415,1094478076094881962),(1416,134702725243050),(1417,4722803380417380696086),(1418,4722803380417380696078),(1419,4722803380417313587217),(1420,157234122432534),(1421,8302034751047790174353),(1422,96218677321870),(1423,999913480378343563),(1424,139103993348301),(1425,8389140539),(1426,129207784259723),(1427,3408000),(1428,576493741612089370),(1429,576491542320398358),(1430,2744448),(1431,576504187979350030),(1432,8590147606),(1433,252231819058167830),(1434,226506979467344),(1435,70374045958161),(1436,5503131662),(1437,13577312604388730871887),(1438,48383209693210),(1439,12987084341976047935561),(1440,4169401058206027431950),(1441,576493191252230170),(1442,576529479565672540),(1443,3121280),(1444,576529479565672508),(1445,9597616150),(1446,70374650331158),(1447,576517383058481174),(1448,576529478290440221),(1449,1085491219147604103),(1450,869298094323531929),(1451,9076838516395678572694),(1452,1107986124989735047),(1453,869297544769020057),(1454,999912930286379079),(1455,1080994218402029740),(1456,106115020071065),(1457,999913480378728583),(1458,508960090381549647),(1459,8389140509),(1460,1013416031648415897),(1461,19193585690),(1462,1067476821644869837),(1463,1612350795918622790),(1464,4722803382616941281302),(1465,360331405865205774),(1466,9076843046387410460841),(1467,8966176093294126809288),(1468,9076843046387410649288),(1469,360331405596770321),(1470,9076838540037728813191),(1471,999914579554689163),(1472,73148646162831638923952332),(1473,139104530301141),(1474,9335151511563212128460),(1475,869297544366366874),(1476,7261726632733512488302100442046562),(1477,15090724718074006716426),(1478,1012672734756945604285477224482),(1479,1139543762403811501),(1480,2028448958170856148560897942634506),(1481,1914100217960824912),(1482,106115087081526),(1483,8929070911221921120426),(1484,9335137998015349522633),(1485,1288072925882269707),(1486,9076838516946373910663),(1487,1094478076094660755),(1488,1013431975707648145),(1489,8590467128),(1490,869295895300276381),(1491,12507189738243388162054),(1492,98967724851368),(1493,7121294492848293650486),(1494,576524529883865113),(1495,19194306586),(1496,1896079222381535320),(1497,48383209447438),(1498,1139540462862344379),(1499,576529479364337744),(1500,175930249584699),(1501,262466260686382163557678661638),(1502,8523395674984099725447),(1503,122060555894867),(1504,122060555313179),(1505,12618572866486794412054),(1506,8590147609),(1507,56831271429371022594806211699009929250),(1508,188030649040966),(1509,70373106745400),(1510,576524531696156754),(1511,4722722302978093662225),(1512,564568668182836511250916311197),(1513,1139540462862180509),(1514,9298240006267967496396),(1515,235851150409750),(1516,8929224051753207021714),(1517,188022394601497),(1518,103366643761299),(1519,2535581007851665260734022372622370),(1520,15503966391),(1521,157235464552465),(1522,2271889873848535090615370251567138),(1523,1855545175863656528),(1524,106115221422141),(1525,123709823844512),(1526,544755278406032920444406988938),(1527,122060556288027),(1528,19194404919),(1529,70377133318203),(1530,1108019114163978387),(1531,1139543212648267957),(1532,1139543762471190740),(1533,103366642786331),(1534,869298094457725081),(1535,139104597278893),(1536,1108013067185963047),(1537,132506923581645),(1538,931039717589260245355782144072),(1539,128108138799316),(1540,139104597016685),(1541,1139543762471190745),(1542,1139543212648300761),(1543,1630361895557636173),(1544,202317723467817),(1545,13651108577435986632754),(1546,9076883578784056942790),(1547,132506990485703),(1548,12619077197076688879623),(1549,1094504467595583690),(1550,931043344366755119139971072084),(1551,9335160520411197120690),(1552,123615579938415747535069190),(1553,96218677100583),(1554,1108012517094400166),(1555,1139516821147566234),(1556,103366643826845),(1557,138554908508349),(1558,12987084357369814777885),(1559,175934545068097),(1560,8929066404872709161106),(1561,9335079444071958773914),(1562,1085497267132694729),(1563,63475173277808086433841299),(1564,157233853972505),(1565,130307027779789),(1566,1094478076094898330),(1567,9298023808193931870364),(1568,9335142504910625865901),(1569,1080994218401956011),(1570,8486502192334641946826),(1571,129207180632271),(1572,8929224051753207062733),(1573,1135012671898673308),(1574,8670987639222433071242),(1575,13208765036330985783399),(1576,98416425255046),(1577,1139544861915447469),(1578,134705946730703),(1579,1089993170379989197),(1580,15090724718074006839310),(1581,103375185313602399072010312),(1582,8191291231262544846987),(1583,8523395675534191575241),(1584,74357904041848494076903570),(1585,1612345298024587305),(1586,1139516821147631786),(1587,19193585678),(1588,8590729308),(1589,1040432681274695830),(1590,76473450479740094357561544),(1591,869298094524833937),(1592,788210208669253766),(1593,1441222253865295901),(1594,1026942225639629000),(1595,8670969628123867496587),(1596,1094496768799236243),(1597,9298244509318241714379),(1598,851282596369686674),(1599,999912930018443339),(1600,1094477525197996179),(1601,14757656497436332810258),(1602,1878064824006098994),(1603,76171182131347188388020378),(1604,13872528072909081346104),(1605,8929305058264664907793),(1606,1657439570428305516),(1607,73148203350883731512639627),(1608,133055739748498),(1609,76171219020329538498928782),(1610,114852675792886373922201660),(1611,57128607994349596349423751),(1612,13651113095330943262770),(1613,9298240006267967209642),(1614,508950193299996689),(1615,13577380161131920351249),(1616,15772115115),(1617,927843788289327131),(1618,1080966175620202523),(1619,12322934001327489499150),(1620,11031450212346624032774),(1621,1089967324742025232),(1622,8929034874177625145458),(1623,1026926829993582727),(1624,8412584591307698462866),(1625,837768498281513018),(1626,842269349062525062),(1627,76473487157030168680571050),(1628,1139543762470928564),(1629,864790096045736000),(1630,58035339234529919429312576),(1631,9076622340865188372615),(1632,999910179964403859),(1633,1040455772025577638),(1634,9076838540037661704326),(1635,8670969616577519345837),(1636,9076892588182670459046),(1637,1035933472713662528),(1638,9076892588182737838246),(1639,102816753819818),(1640,6862977020473640075402),(1641,1139539913509036205),(1642,102816082665626),(1643,824254950485901447),(1644,9076631350813624942742),(1645,282281160255261575416230772770),(1646,579410346652163227657236725776),(1647,6899847980176555196550),(1648,1135040160829710414),(1649,1089999761073676394),(1650,1135040156668960784),(1651,927841585709244470),(1652,8486321992267675230262),(1653,869297544769216672),(1654,9335151511563211866284),(1655,626471413208682846405227020459),(1656,76473413397078220452782240),(1657,1139513522210095274),(1658,1058470170803527855),(1659,74660172466814688205127858),(1660,9002857885867424759829),(1661,9113745542284175786150),(1662,76473413581726355199271084),(1663,1013431972687224921),(1664,1139540463399272636),(1665,1657393389933265000),(1666,1058467972987986059),(1667,1585329197751697487),(1668,1657395039200706663),(1669,8634089657372602122444),(1670,914332989407846546),(1671,72846193360510996046348500),(1672,1139544862318485692),(1673,8892357580805304320145),(1674,999920077649698973),(1675,131957033476264),(1676,1094503917571219657),(1677,1108012517094138022),(1678,139104060145757),(1679,1058467972183089294),(1680,1058469621383159953),(1681,16913268865),(1682,102264782659642),(1683,100065759404086),(1684,131957033410728),(1685,15033630809),(1686,1080981022584717456),(1687,74357866968202067710476454),(1688,72846193360510994770821273),(1689,6936818041062713122950),(1690,1103511113872875695),(1691,124528694319555208301748304),(1692,8855364996965891448886),(1693,869294795721416758),(1694,1035927977437503542),(1695,1026944420837302426),(1696,1441205211435073592),(1697,9298267032263778009266),(1698,609139646203506830684535799943),(1699,102265051635847),(1700,1139534415682683027),(1701,122059884806237),(1702,13208386729564038815782),(1703,1058471270650429582),(1704,9298086833846011830353),(1705,7600761199081552486428),(1706,130305752514731),(1707,869296445190422700),(1708,1135033563760001095),(1709,9076879075184429301926),(1710,1040432130981437511),(1711,1135033558256984169),(1712,594279229125663118201359810704),(1713,114363102445710),(1714,1765440743427858438),(1715,8265069165717538734161),(1716,8191291231260732743815),(1717,14020088509200773636125),(1718,1058467972115931278),(1719,1089997561312190569),(1720,1053968764226060393),(1721,564555066033151200969620537478),(1722,1026926829993582734),(1723,8486529200736387326054),(1724,8486335540454516113472),(1725,8671005664617467854987),(1726,123709823729818),(1727,846779546229465235),(1728,1139540463197888699),(1729,139104060448956),(1730,1000293334364073782189368819741),(1731,68915893003521162070081711),(1732,138554707320949),(1733,9298248983227028275317),(1734,1062978719843836079),(1735,124806650757288),(1736,8855477611151603654824),(1737,8412557571359201657000),(1738,68915413320611904489603206),(1739,8929151952371149840465),(1740,1135040163111411824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31126cdc1f1144d 0x18d26cec4f10a0a 0x33041714d9f8ab6 0x20c5de4cc18226) (w 0x368627984ba977b 0x368e07f80fd0d15 0x17e26d2c111096d 0xec45bf4da78c46)) (q (w 0xb9418a8d9296ff 0x1ec0fb4da985ce 0x293401682889b57 0x5f467e4dad847e) (w 0x71c4a98b8e99fb 0x2d7c30d41c78616 0xa2a5afcced1972 0xfaa5c7c029004e))) (q (q (w 0x1e0c2ef4daf86d6 0x1e0e05282e68bbf 0xb826d8c23d0512 0x16342e04db3847a) (w 0x2d7c0f48cb89b6b 0x326c0f485869973 0x36e63578d649b6f 0x18946ddc199050d)) (q (w 0x352e21c8d4a9b7b 0x24fa6dfc1931989 0x2d1c3704dc18906 0x156c29f4b478cd2) (w 0x13ec39b86e09b87 0x9be1b1826e8e6f 0x371627983ab0329 0x2f7c42684810c65)))) (q (q (q (w 0x8941394dc78cd2 0x1a5e34b85dc9b93 0x372e66781b31b1d 0xdc26e6c31305c5) (w 0x3c3eb437189e6 0x1fa400487e9001a 0x10e436e82d49b9f 0x1b7625b84b101f6)) (q (w 0x3c00680090e81 0x6341454dd191a2 0x2f726e9c665056e 0x240b34dd58386) (w 0x363c6a14dd7801e 0x3400488269a87 0xa1a6ecc8b1001e 0x81c0004ddb8466))) (q (q (w 0x377e1038ba89bbb 0x1cf26f0c30f0cb1 0x122c5754de38ce6 0x244154de58ce6) (w 0x24c26f3c00d001e 0x32c3ee4de98ce6 0x35c06587da9bd7 0x37be00680109bdb)) (q (w 0x1b926f3c8bf1bcd 0x2334006800f0012 0x37ce18e83409be3 0x217a656c00f1959) (w 0x19ac5834df581ae 0x37e606b82749bef 0x20ca6fdc1011871 0x79c6e54dfd86c6))))) (q (q (q (q (w 0x69412a816e9bff 0x19946dd42558a5a 0x185e22e86169b77 0x2e8a273c4e71615) (w 0x8fc6d34e018532 0x380e22e84989b4f 0x2ae2702c36307c1 0x13cc68f4ab982fa)) (q (w 0x381e25f86fc9a3f 0x2e326a0c2a91a81 0x6ec2bc42fb85f6 0x130c25f86fe971b) (w 0x2cfe2448b3e9c13 0x34ba703c4c31c0d 0x66c5be4e0b8ba6 0x15440db8d5a96fb))) (q (q (w 0xa6c149868c9c1b 0x170431586489c1f 0x384e0338d1e9c23 0xfba70ac07f1a3d) (w 0x11145454e1780ce 0x386e3b085769c33 0x296a70ec3ab14a9 0xeac5b14e1f8106)) (q (w 0x388e427813c9c43 0x2d4a712c1050cf9 0x386c6fb4e278756 0x4cc3314e298b1e) (w 0x142c27184268267 0x2e845858e2b8a1e 0x38be01d835a9c5b 0x1d3a718c1cf0b15)))) (q (q (q (w 0x2c2c5504e338826 0xfcc5164e3582a6 0xd542688c48945b 0x34c33e4c4989de) (w 0x38e62098b0a9c6f 0xb4a700c6751c01 0x945274e3b837e 0x98413280f301de)) (q (w 0x38f62778506804b 0x141a71fc3cd1615 0x4041684e419352 0x96c12f865a9c87) (w 0x391e27784b49c8b 0x109a724c4270a21 0x392e285850d091e 0xf2e47e83cb07d9))) (q (q (w 0x367a726c2b916d1 0x40c7124e4f8ce2 0x38da728c6851c4b 0x146429f4e37819e) (w 0x395635b85169ca7 0x5bc28b86050bb9 0x2bc1224e578e8a 0x25160aa8944848b)) (q (w 0x14342858e3f1815 0x26842854e3f89a6 0x396e33d8bca9cb3 0xe1272ec51d1989) (w 0x397e2c58a6d00b2 0x39860f081e90b11 0x1962214c4291a25 0x2dd2689c26304c2)))))) (q (q (q (q (q (w 0x307a5bac6250372 0x189428e8c1f846a 0x10be2178a9a9cc7 0x167a60fc623183d) (w 0x2fc096476b8ed6 0x2c9c3ae857a9ccb 0xa1a734c5151ccf 0x24fa735c25b04c2)) (q (w 0x2f8267fcb4719fe 0x19d46844e6d89de 0x39c60c68d2e9cdf 0x3982725c1511c95) (w 0x941424e7380ae 0x204a012c25b02f2 0x1fea73ac8110c02 0x2b8c1174e778532))) (q (q (w 0x2b8e0378c66845f 0x4321c8c3910261 0x19943b3410d8396 0x340b2828c8ecf) (w 0x19946c9800f0012 0x39ee23e84fa9cf3 0xb8c17381e3065d 0x1a0c34f81069cfb)) (q (w 0x58404c822e820f 0x1a7e22384b8845f 0x2c72599c0d71665 0xa443424e7f8102) (w 0x1c403981069d03 0xb9461f82e69d07 0x7346d54c3f839a 0x11ec1fc8b029d0b)))) (q (q (q (w 0x20c0fb4b0386be 0x3a266a98a789d0f 0x3a242638d5114f1 0xff43e64e899cf6) (w 0x231254eca9d0f82 0xaa43ed4e8b8cd6 0xa743ef4e8d8532 0x199440b4e8f8532)) (q (w 0x375e0068dd6902f 0x1fda748c44d0df1 0x39e2749c20f042a 0x199414482b70562) (w 0x287e50f88d89cf3 0x161a74ac8d91959 0x1eea74bcd8f1bae 0x2e4c3544e998532))) (q (q (w 0x1742c0860c9727 0x3a6e0b282868c1b 0x23ba74ec009001a 0x1d9274fc80f0602) (w 0x130437f4ea18cfa 0x364c73c4ea3898a 0x3a960c98d2e9cf3 0x14b629685290c65)) (q (w 0x3a5e2d0820f1d2d 0x37ba753c2fb1c11 0x1fda6f7c009001e 0x16d432e4ea984be) (w 0x19943fb8e9c9d57 0x3a6e0b48e9a9d3b 0x394a756c4bd17ed 0xbbc3da4e538d6e))))) (q (q (q (q (w 0x199428e8dbe9d5f 0x3ace1128b289d63 0x9be4fa89bf04dd 0xb8a75ac3630a85) (w 0xa644324eb78472 0x3aee14c87869d73 0x34004800f0e65 0x11ec1fc89309d7b)) (q (w 0x2400787309d7f 0x19ec4874ec1801a 0xcac0f5812a9d87 0x17d412285f683d7) (w 0x10ec524432b8cca 0x30762af8c1c9d8b 0x375a5abc66516ad 0x40409e4ec783c2))) (q (q (w 0x220c6cf88869d93 0x5f418e8cec9d97 0x96c13385f69d9b 0x19b44774ecf8cca) (w 0x1fdc6a14ed18cee 0xc245aa4d438cca 0x3a760078e9c96ab 0x327a2e1c5590b85)) (q (w 0x3640b24ed3920e 0x19941448287102e 0x5f43088cec9dab 0x221c10e8c649daf) (w 0x3b6e1928cba9db3 0x2382760c8d51d81 0x375c6324edd86c6 0x1f1e3e38dee9dbf)))) (q (q (q (w 0x2b826f7c48b0fe5 0x203a770c7e31946 0x32b2771c8ef098e 0x2ba474a4cad9a86) (w 0x2cc44dc8bc29a87 0x26e44ad4bc3933a 0x32c4adc99d1446 0x24c41f9895a9dcb)) (q (w 0x31be1918c6e92b7 0x74a24dc4530935 0x29b46bd41d38b42 0x3b9e0138ad69af7) (w 0x345417184d70b4d 0x210a2d3c11109be 0xffc3e74d439a86 0x2ba44764ee99172))) (q (q (w 0x131c6af4eeb91de 0x2454573863b1cea 0x248c4054eed933a 0x3bb47754e759cea) (w 0x18947524eed89f6 0x248c4664ea582f2 0x8c47608d931b16 0x1f3467289229ddf)) (q (w 0x24fc4664ef19266 0x8c47608d931b16 0x340048d949de7 0xe961d28cec9b2b) (w 0x24aa629c32118a5 0x97c1254ef58ab6 0x16a430c8c529def 0x298476046198642))))))) (q (q (q (q (q (q (w 0x18fc2df4c539bb2 0x156c49f8b65124e 0x102424d45bf87fa 0x2bac49f878d0806) (w 0x126e2ad89271bd2 0x18fe5b0831f1d81 0x3132572c0d915c9 0x163c6844c4d8756)) (q (w 0x3be63e887cb0f9a 0x23b44738d991931 0x338e2c78ce29933 0x238c46f86011929) (w 0x23c264ac8e111ca 0x84475e4efb8baa 0x3bfe28a86ec9dfb 0x28840808811101a))) (q (q (w 0x163c5a24f0181f6 0x18940c98d1a9e07 0x346e26380e08327 0x3c1649387351d11) (w 0x3af2783c1670b15 0x103c7714ebd9012 0x1e3457589311de2 0xf5a771c47d124e)) (q (w 0xe9e1aa83a70776 0x3bf2784c9331551 0x20241a083090616 0x2d8c0084efd96b6) (w 0x354a008c3f3081e 0x2bac4988d51098e 0x1ed4207880e9e17 0x3c3e300893e9e1b)))) (q (q (q (w 0xe7212ac15d04a9 0x13cc535439d86a6 0x35de4668d7694d7 0x327a67ec26119f9) (w 0x13c44a24f118cf2 0x18660be8618928b 0x325a2d1c3570b45 0x29c6bf4c978052)) (q (w 0x299e3368a669aff 0x23fa684c6711a11 0x5f462044e189c2 0x310622a8d6091ff) (w 0x926b0c6251b7d 0x50c716402584c2 0x1dae295876a9b7f 0x2482716c14f1df9))) (q (q (w 0x19dc02349218ce6 0x87e0b0821e808f 0xb922d3c3190b4d 0x13bc71f4efd894e) (w 0x2e2668f8b889c7f 0x3c4e28e86210be9 0x25fa6d6c6231b59 0xd4c698497f8c4a)) (q (w 0x2cfe3398b3e9a63 0x25b2270c60f09c1 0x19ac5db460f8c46 0xe9e60183a692db) (w 0x1fda5dbc3ff1c09 0x289c2c382e10a66 0x3af42c78a669e2b 0x374476088431b16))))) (q (q (q (q (w 0x22cc670892294cf 0x32644704ce1916e 0x3bc62078ef09e2f 0x111c22b835514f5) (w 0x366455d4457947e 0x5a41734a7b8fde 0x7960f28dd69e33 0x1a8276fc7f71dbd)) (q (w 0x6044e5865b0eee 0x37ce1578df29e37 0x192278ec58f1185 0x27442648633109a) (w 0x2c9c5a382a3122a 0x180417b8ae9133a 0x1f944bb88048993 0x1fca78fc0cb0202))) (q (q (w 0x3c7c09e4f218906 0x3c7e4aa86931446 0x186c2838c551a59 0x3c8e2698add150e) (w 0x3812792c0cb1631 0xabc6754f279312 0x9f613e82e099d7 0x24b6287892d0931)) (q (w 0x373c6c5848315cd 0x24ac5748d5e9e53 0x3cb621c8d149e57 0x3cbe18583091d29) (w 0x251e286894707ad 0x1c92798c31b1bcd 0x196a799c50b091e 0x342279ac50b150e)))) (q (q (q (w 0x10047024f378b1e 0x34ac483892a9e73 0x3cf624187ec9e77 0x26d279fc4d30a19) (w 0x246c4914f4189a6 0x7fc000491b9a12 0x3d1611e81689e87 0x246e2c786011235)) (q (w 0x231c46288c31182 0x3b943f74f479192 0x1e341f98a9d1de2 0x34ac7a389271262) (w 0x1dbc79b4f47840a 0x232446288c31182 0x3d1c5828ee3124e 0x3bc27a3c001040a))) (q (q (w 0x249c4988eeb0f1a 0x3bb27a4cd2b051e 0x3d240a489270e6a 0x3bb615a8d2b051e) (w 0x3bb44648ae9118d 0x3d1c15a8d2b051e 0x47a1851b1b22 0x3c560e68f149ddb)) (q (w 0x34aa7a3c47d10f9 0x2a747828931028a 0x1f0c76988ac9e0b 0x249c3b78f05118a) (w 0x3bb41028a6511f6 0x3bea769cbe10002 0x15e42bd89230b1e 0x26fc51b891508de)))))) (q (q (q (q (q (w 0x156c2e3876f0ee6 0x163c3ad8aa89ddb 0xfcc1cd8eed11ca 0xbc0618d6907e2) (w 0x15e41ed8ce08eb7 0x28dc48a813908e2 0x1dbc3b98951137e 0x1f421edcd090ef6)) (q (w 0xf6c2c788bb13b2 0x100435185c487b7 0x1f24459858f00de 0x30c3ad83db11ca) (w 0x10f40018c8287b7 0x4e42378c9900d2 0x1d7c4a889b90f02 0xfc41cd857b0ec6))) (q (q (w 0x145412689d9116e 0x20e44548ec10f9a 0x30c1ed88e111da 0x35a2001c02f0026) (w 0x248c45a8793145a 0x237c30089d90ab6 0x23a447388eb0f96 0x3422001c0c30006)) (q (w 0x1fcc28a858f147a 0x4e624187eb0fe2 0x3721edc4830fdd 0x3ec08982850006) (w 0xb8c0dd81f103e6 0xb141358ef305c2 0x275c79b8d768007 0xf6c09c81bb144e)))) (q (q (q (w 0x7e419f80031e7a 0x35ba001c9270ede 0x1faa09cc92b1e56 0x3d0c00146a38906) (w 0x3b4c0a9800102aa 0x220c241891a8007 0x1f744458889110e 0x3c943f9475b910a)) (q (w 0x32523afcd090b1e 0x23aa3b1c8e505ee 0x342449f875f19c6 0x3c823afce750ec6) (w 0x3cf43518d090b1e 0x3294570475f8ebe 0x1a4c3af87638fde 0x25543b7878d0f3a))) (q (q (w 0x2cc23adc75b124e 0x1dce065875f8202 0x54c0a680030eb5 0x7e478a40039da6) (w 0x21ea3c9c0010ef7 0x26fc238836311f6 0x120c30089230f1a 0x222444388831bd6)) (q (w 0x246e53287dd1116 0x1e3464f88fb19c1 0x24fc4938ce50ede 0x22ca516ca650ab6) (w 0x28843e4872711f6 0x22da516ca65145a 0x329406589d911f6 0x28b447087cd0fde))))) (q (q (q (q (w 0x35ac3f949d994ca 0x12f424187d30fe2 0x1e742e383f30a0e 0x11d42ad89270ede) (w 0x246c4ec86a307b6 0x299400187931237 0x5540a9814d1e86 0x379a001cbe11da6)) (q (w 0x1e4e184830b1dc6 0x1f9440284c910f9 0x20a446488c7118a 0x34ac3c98ee31142) (w 0x314c065895a8993 0x326a3c9cde71b9e 0x37c24ecc30b039a 0x19243d189151246))) (q (q (w 0x3b046e7858f0906 0xc2c6e88d8b1086 0x2dba516c2e90612 0x1fc458c851508d2) (w 0x28de79e84830fa6 0x2ea23adca2d0eb5 0x28f6184830b13b2 0x2ea63f78ca51789)) (q (w 0x29943ad8a3d1235 0x377419e80028eb7 0xa3c1578d428007 0x246e0fc81ff0682) (w 0x246c516c9d91459 0x246e6958a6503fe 0x35dc3d1847d1761 0x3b046f38a671b16)))) (q (q (q (w 0x7e40ff830913b2 0x299448d82b50682 0x25cc6e847a38002 0x34ac4eb877b1d82) (w 0xabc0d981f91af2 0xc341a08bfd051e 0xcc45f08a650f46 0x3ca23d1c0010006)) (q (w 0x7e40ff828f055e 0x246c26483409237 0xd02264c20503fe 0x14bc6c78755055e) (w 0x28f60fc81ff1b22 0x201443e86931631 0x940618ee312aa 0x132415a8341065a))) (q (q (w 0x132610281f9147a 0x3b046c5893f1aed 0x34ac48d83410636 0x28f40fc81ff0992) (w 0x2ec623e893e94cf 0x18fc6f38d8b1aee 0x28f45338bfd16c2 0x1e8c26481ff03f2)) (q (w 0x25ca264c0030002 0x275c6e78ec10906 0xa3c1578d791ba2 0x7fc19883410ef6) (w 0x40ff8a2d03f2 0x1dee5f0800314ca 0x37442c787711a11 0xba45328d7713b2)))))))) (q (q (q (q (q (q (q (w 0x79c18481ff1d82 0x40ff8d8b17c2 0xd040f3830913ae 0x1dc6001877b056a) (w 0xd040ff82050eb5 0x13240008a3d1236 0x362c6e0475b8006 0xc6c6bb8dcf1d82)) (q (w 0x7fc48d83410eb6 0xc0008a3d03f2 0x31142488c748eb7 0xfcc670850d0a1e) (w 0x1dbc3c68be7193e 0x156c49f892719ca 0x1dec6528b308ef7 0x143c01e80f88ef7))) (q (q (w 0x1dec5108b30807b 0x30c06d803d08ea 0xcb40c08265004a 0xd040fc820503fe) (w 0x33fc74a4025856a 0x18fc4eb8d771b16 0x7fc26480250636 0x1dc40008a3d03f2)) (q (w 0x1d6c15a834105d2 0x4e477540038006 0x1ae46ee8002804b 0x1fac792880a8007) (w 0x2d443fe403d9106 0x1bf207cc88b10fa 0x3b943d94139881a 0x103623e88c8865b)))) (q (q (q (w 0x132630085150d2d 0x4e60b784070271 0x340a31fc1791ce1 0xbdc721469797be) (w 0x1dc60808c9c8eb7 0x2cc23bdc2af1749 0xa1406187a381f6 0x32e46e6833f1b36)) (q (w 0x40ff81f91b26 0x246e001830f13ba 0xc3c30c81ff1e29 0x246c6758cb892e7) (w 0x45328973061e 0x410386b90006 0x230c4838d4c9237 0x25ce46288c71182))) (q (q (w 0x276619e8c091a11 0x2b4c1f9832d1539 0xcb64aa89851262 0x180c09cc5930271) (w 0x24fc68482ab0b8e 0x1f9479d87c3120e 0x22f445088291186 0x28ac19688c71182)) (q (w 0x2a72516cd2b160e 0x1fbc49880cb12b6 0x934516895b918a 0x7e40ff8d2b0f26) (w 0x28b600082050002 0xab420486d71d45 0x181447b853f034a 0x156c77a893109f6))))) (q (q (q (q (w 0x379c28a852d1246 0x3a546e88ec11be2 0x24544aa89851d7a 0x3aaa36bc99d0e96) (w 0xfcc54e84bd0e9e 0x25544c2893109f6 0x180c0d28138947b 0x24fc77a8d090b8e)) (q (w 0x23045838a2b120e 0x231441488a1117a 0x231c46189730f86 0x1b5c126831d147a) (w 0x26743a5833104d6 0x400181f903fe 0x25ce23e8de68273 0x28f675180690d15))) (q (q (w 0x145458c84690a79 0x23044618805120e 0x11f443e88c5118e 0x3940a781450272) (w 0x1d2c4aa8693145a 0xe9209cc91b133a 0x245449185ff067a 0x53401e8763133a)) (q (w 0x28b64aa869302a6 0xf45168a371a49 0x4e40a681530ec6 0x1d2c4aa86930006) (w 0x56209cc91b133a 0x2762516c001040a 0x230449f89d98bfe 0x28ac695832d146f)))) (q (q (q (w 0x31bc695895b160e 0x37c2196c003145a 0xabc1598ec11dea 0x1864695832d051e) (w 0x42196c0030272 0x12f41d58d7b14aa 0x29944988aeb153a 0x2c1c5158a370023)) (q (w 0xcb40a780030272 0xfcc7098a9c8c33 0x23146528931027a 0x5144aa86930c32) (w 0x246c09c832d029e 0x276c20385c68273 0x5c03480d10cfa 0x120423c8b190c33))) (q (q (w 0x20143e189071e3e 0x21f445e88a11052 0x28ac4aa869308fa 0x11f4462495b960e) (w 0x51409c895b145b 0x246c198832d029e 0xf44ec89228273 0x2c1c34989151456)) (q (w 0x54c0a68955133a 0x246c0a9814d1752 0x4f2196c1390006 0x1a4c5158b310c32) (w 0x1ecc4aa8b070202 0x1f9c3ea87e10fa6 0x11e435184830ab6 0xcb41ed8d250902)))))) (q (q (q (q (q (w 0x4e40a6815302aa 0x1b5a09cc6b91236 0xa3c07283410646 0x7fc6f88ef50f26) (w 0x7e46f9833104d6 0xcb600180010272 0x3b0419682050021 0x40fc81ff1bce)) (q (w 0x1ae400181391be6 0xc0fc8df312e6 0x46000813903fe 0x249c5f383f31e7d) (w 0xfcc4a6432d8ab6 0x4419684750a1e 0x7fc7608df10ab6 0xc09c8df303f2))) (q (q (w 0x61452d40038002 0x4e658c880a8023 0xe5f08ddd0005 0xcb627483231e69) (w 0x3741edc0a51a65 0xa1c0f882e08c33 0x1b5e0e18dd68d47 0x32c2351cd930d45)) (q (w 0x3be23c9c23d0462 0x237a3f0c55b1502 0x1f863f088e51e12 0x267448a8ef11261) (w 0x220c78788889237 0x32224adc88b110e 0x24343c687f10ab6 0x249c24589091bde)))) (q (q (q (w 0x59c64d4909804a 0x208c15487d693b3 0x227c787889c946f 0x248a533c8971136) (w 0x1fcc3f587f10c02 0x2f72540c78d0fde 0xaa45404ba583da 0x13d46958909124e)) (q (w 0xc27a8d2b14ce 0x3c3c4cb49098d72 0xb7a540c71d0dca 0x7ec777890b05d2) (w 0xfcc6708b1f1cfe 0x37a448d8a610f1a 0x72c0018a67124e 0x2f165348c869753))) (q (q (w 0xe2c6f880b701e9 0xd741b98a19070e 0x6140c681fb07de 0xfcc670828500fe) (w 0x29843c6874b051e 0x26740128de91236 0x2a0406c823d124e 0xe2e48480011752)) (q (w 0x12f44078f2d1799 0x239c5758b510a2a 0x72c5e2490991c2 0x326c5d287309237) (w 0x242448d81cd0b0e 0xe2c4778d9911da 0xe2e23e8a650002 0x188c0b5860f1d35))))) (q (q (q (q (w 0xe2e35c838a9213 0x242a48dcb2311c9 0x114c37e816f05da 0x156c47b88f9127e) (w 0x100c204852d1236 0x1e343a582a70542 0x26740128de915d6 0xe2c533895b124e)) (q (w 0x2fcc47740258006 0x256c012800314ce 0x9635c847d0716 0xe2e1738dcd1979) (w 0x337a48dc3ad1165 0x59a4adc0d902ce 0x299e17282e3047a 0x278644784bd13c1))) (q (q (w 0x12dc21c84bd16e1 0x1e463b4a818976 0x2bac53089e080f3 0x2d40a180ee93c3) (w 0xfac627889896e3 0x29841f9888f00f2 0x224c4468de90936 0x1e64ce874b0ab6)) (q (w 0x34224f0c47d13c1 0x1bfc346890b03be 0x24fc15382a108a6 0x156c47b88f91dea) (w 0x14b44ce874b0ede 0x12da47cc9270f1a 0x102425e88f91236 0x29846f48aeb0806)))) (q (q (q (w 0x246e00189e108fa 0x23e24f0c1cf1649 0x37a457584030812 0x2c7c45948f988fa) (w 0x1efa592c3f307fa 0x249c39a807915a6 0x259a03cc89708fa 0x16c0298079124e)) (q (w 0x1e447c8b250006 0x16c012863d0006 0x1efa03cc91b00a6 0xe2c23e8ad30402) (w 0x249c39a8823047a 0x242a1c5c00311f2 0x225c533891b85d2 0x11b21c5c0030716))) (q (q (w 0xfbc1ae8b6f0baa 0xfcc44787bf00fe 0x126c6f48a6115a6 0x2c244938735127e) (w 0x26743a588f712aa 0x23e423e88930ab6 0x87461b8a108bab 0x4f40228b4305a6)) (q (w 0x3543f58e250d16 0x11344ed86ff0196 0x11c423680c30872 0x22cc03f83ef06ba) (w 0xfcc20184091266 0x29843498b090d2a 0x25543318de915d6 0x225c46588a51062))))))) (q (q (q (q (q (q (w 0x11f400180911106 0xc1c585d50dca 0x1e400080250c7a 0x73411e82e68717) (w 0x208c47c86e49267 0xc03c81130dcb 0x3b0c40548f98716 0x225c1c586e50216)) (q (w 0x403c85d51106 0x23e400180250c7a 0xe2e26f84b480f3 0x17560798a4f01dd) (w 0x1b960e5891b05c9 0x1a6475f840b00e9 0x34434586830dfe 0x25433e4075802e))) (q (q (w 0x4f459489db002e 0x32941778b190982 0x234c4548839101e 0x1a0e44389550d26) (w 0x1fbc0a1803b011d 0x114c1ad8ae70552 0x1a0c08c86f90892 0xea445b8a9d167e)) (q (w 0x12dc02b83ad00a2 0x37a425e83f3077a 0x235446988a915d6 0x28b449387350082) (w 0x226c31e84f50dca 0x256c14240518006 0xa3c154818d0fde 0xc4c18b8e5b1d82)))) (q (q (q (w 0x94533823d05d2 0x1cc4001889b0002 0x2bf409e408f80f2 0xfbc47380670a2a) (w 0xd741b188b70756 0x10e422288ed08da 0xfcc52a84b50736 0x1a4c5758de9097a)) (q (w 0x1dfc3ae89551612 0x1cc427a8a2d164e 0x2384028808f110e 0x96012800100f2) (w 0x3b0c4074051822a 0x144443810f011f 0x9403c80031136 0x221c085808e80a3))) (q (q (w 0x226c02887310226 0x9601280790006 0x2fd2028c2ed0d19 0x317203cc6230482) (w 0x73478c408f80ba 0xa9c19c43a99266 0x5845a1881c8d07 0x20ec1ad416182be)) (q (w 0x2a0c57f897a8d33 0x37a448a84bd07e6 0x23fa372c99d15d6 0x20ee0e98a7103c6) (w 0x29fa454c2090f9d 0x74a47cc9270dce 0x299a0e9ca7103c6 0x12f479647d98fb2))))) (q (q (q (q (w 0x2d445758bcd0ffe 0x227444b88990a2a 0xec4647495b8006 0x256c42489330752) (w 0x11f4001889d0c02 0x11b2499c003113e 0x242c499495b9ab2 0x24ce00087d905d2)) (q (w 0x1f62527c2031975 0x1f641898a4f1236 0xc499800103fa 0x14e42364933804a) (w 0x12f425a8439179a 0x1e343008aeb0c66 0x225c4aa8b09124e 0x29fe44e847d113e))) (q (q (w 0xd2470482fb1215 0xdfc21c8bcd02c6 0xa9c319852d096a 0x24c4574878d097a) (w 0x2bfe300892715d6 0x2c9657f8b231111 0x6f419a82a70ed5 0x15ec2ba8605058e)) (q (w 0x10e41cd8bcd0bc2 0x12f41de84b5096e 0x145437387810eba 0x26745938aeb1262) (w 0x23c444588eb124e 0x16ec59288e51082 0x110c7178b70964b 0xeac38e8ee90152)))) (q (q (q (w 0x12dc3f8828f0762 0x20446a08335096a 0x24c45a886e7097a 0xbc446c892715d6) (w 0x29946018aff1112 0x256a1d8ca7f164a 0x12d425b84390756 0x25545758b09097a)) (q (w 0x24cc53f8b250762 0xec623e8003004a 0x256e78083250261 0x28c09e83c91ba2) (w 0x1d04033807f0406 0x221445a83ad07de 0x12dc25a83631dfe 0x11244ed4a7f86ba))) (q (q (w 0x2c02084470cfa 0x19c711870495ff 0xecc1ea83ef18b6 0x20c444180d115fe) (w 0x11b400f835d0686 0x3a00fc43908de 0x80c09e83c912b6 0x1c74033807f0146)) (q (w 0x222445c83ad07de 0xddc00f836314fe 0x26d421c846d06ba 0x14b425a84b70eee) (w 0x1d7425e83f3077a 0x1e343498b090f02 0x2c9c3728aeb1262 0x7f44938955133a)))))) (q (q (q (q (q (w 0x9400083b108fa 0x332c447401f9266 0x7e35c801e8763 0x2d1a372c41507d1) (w 0x265c4118301098e 0x44c08a87330e3a 0x131c3ff47338222 0xfcc58f4933913e)) (q (w 0x410489311e16 0x2c8c411495b821e 0x242a40fc81f132e 0x3e45758933141a) (w 0x256c40f810b09ea 0x94001847d0e66 0xa3c14240f9803e 0x12f447c816902ca))) (q (q (w 0x11f45988aeb0186 0xc08981151046 0x1cce07c801f01f6 0x31c240fc46b1799) (w 0x256e07d8b1f175e 0x11b4174890b0761 0x2bc422c84390cb6 0x1ddc000895b1702)) (q (w 0x12f43498b0907e6 0x7c57589551262 0x256e00180f9004a 0x4f426081bf00e9) (w 0x22643ff8e691786 0x223444b8877113a 0x255434984bd02c2 0x29fe5758931077a)))) (q (q (q (w 0x2f0c09e804500e9 0x22143fe8e690982 0x58443c88831112 0xef44aa8693097a) (w 0x3a4203acaeb1262 0xdd44878161868e 0xfbc1ae837308da 0xe6c53f8075175e)) (q (w 0x29543bb8af10a5a 0x1a4c58483f3077a 0x255449884bd0f1a 0x2b40858aeb124e) (w 0x18f400f80fb12b6 0x1ccc00180f9004a 0x42c194407588fa 0x129c0b38bf70cba))) (q (q (w 0x20ec534858503fa 0x1ccc03a85a114e2 0x940018a6501f2 0x17f200fc6b9003e) (w 0x1fda03ac0ab015a 0x10f476240ad83fa 0xcd44a182d081f3 0xa1236fc6ef0dbe)) (q (w 0x183c6d646ef84c2 0x1cce0cb8e1e8c1f 0x1b5e0fb81b30dad 0x323a43cca951709) (w 0x2b724a1c00b022a 0x302c0be81ed150e 0xd54327495b89a6 0x1e842988c7a8c9f))))) (q (q (q (q (w 0x28bc29887b08f43 0x14c429985d08f63 0x2a1e31286f494ff 0x2bfe1d68b1f096d) (w 0x161a592cb751d49 0xeb44a14b719942 0x104c27089a89287 0x1fa25d4c41f174b)) (q (w 0x11045784bc382a6 0x5cc4ec4bc586aa 0xc043008a4093b3 0x27660b589d89483) (w 0x6825f9c58f0af1 0xf0c1d94bf58396 0x302667b85f897fb 0x29625e2caab1789))) (q (q (w 0x3a3c4304bbf977e 0x19c433488ee986f 0x21ac06487e8988b 0x314e03787d0989f) (w 0x1c4a62ecbb9111d 0x187a637c3ff0d96 0x10b4287461f849a 0xa6c0c3827498ef)) (q (w 0x320e78e88c498f7 0x2d840fc81ff1b1d 0x2c6e2168b1a990f 0x226a644c675111d) (w 0x2182647c6710cea 0x4ea64acc371656 0x19c445b49b39366 0x31de0aa8c769933)))) (q (q (q (w 0x226a64ec67111c1 0x3a3419c495992b2 0x19a433a889e99bf 0x8e40e187f699c3) (w 0x1cee086873a99d7 0x33ae1728ceb05c5 0x83e10782151965 0x25a4084816705c1)) (q (w 0x2322084c10d0e76 0x2d94448410d9906 0x3a2c464473b9136 0x16846804cf79da2) (w 0x1644a94cff93ba 0x9c0fb4d03987a 0x350611e828102d2 0x23b266bc02719ad))) (q (q (w 0x356633b8d439bba 0x343a4dec0cb1379 0x7f40004d6b89de 0x35e64dd84729aef) (w 0x36da6bdcaf310c9 0x1bc4c14d9b839a 0x37be1ae83e09b83 0x384e19c898709fd)) (q (w 0x40463989030279 0x1dbc38684fc98e7 0x4c2386c4030e6a 0x4446d440a38146) (w 0x388e0d9863e9b53 0x38be002800b01b9 0x29221f5c3eb1171 0x23c2524c44d0136))))))))) (q (q (q (q (q (q (q (q (w 0x19744784e718b1e 0x12f4174858d0c8a 0x1f3c102885a9ceb 0x3a2e35681409cff) (w 0x2c72747c84d0b89 0x2c2c2884e91839a 0xe341c389ac9d4b 0x3af623e88c6935b)) (q (w 0x2bdc33b8d431139 0x4ec48087351626 0x3afe0cb86b29a87 0x5a2762c1971d0d) (w 0x1e0a768ce870102 0x19946d84783847a 0x3b4e66b80dc9b63 0x3b8e08980a9147d))) (q (q (w 0xa046c98e7303ed 0x107c5c44e738396 0x3b96300889e9713 0x2db2776c1cd0341) (w 0x6646614eef8932 0x2aee3008aba9de3 0x3bce33282b10511 0x20a0cd790281)) (q (w 0x80c0004ef9940a 0x3bfe0808b329df7 0x27fa780c4f31159 0x3a842cf4f0589de) (w 0x212410487be9d43 0x3c2e3498b6a9e13 0x2dce1cd80fb16e5 0x35ca787c42b1555)))) (q (q (q (w 0x7f46b9c00d0012 0x3c664a88be29e2b 0x27f603789fd17c5 0x5fc65d867b1bcd) (w 0x227278ec18102f6 0x11946474f1f8cea 0x3c72790cce113fe 0x221a78eca7f083e)) (q (w 0x20402f4f29844a 0x17e1d68b1f011e 0xe3478281570a19 0x3c842488ce109a6) (w 0x2c7e33a8898811f 0x12d2795c6751975 0x5d4051c10b0146 0x80c0418f2b064a))) (q (q (w 0x2524269808f0002 0xe1c782835306a2 0x17442d783c9075a 0x323c670838d0726) (w 0x323c37289ff1e42 0x3c141a88353070e 0x4840ab408f9e42 0x27fc20f850d1616)) (q (w 0x30cc4e5845d0cb6 0x3c841d1835b08aa 0x3384782808f1e3a 0x1b960fb8000811f) (w 0x3caa047c08f191d 0x29540b9817102ea 0x107c2698b5315fe 0x3c140478c8f13fe))))) (q (q (q (q (w 0x204000408f99c2 0x2d4e192815695ff 0x278eca8d1e55 0x23c6478f218412) (w 0x6fc0de8ea0811f 0x3cb65318af09d43 0x27fc2808f1d19c1 0x1c9278ec1fd0406)) (q (w 0x3c7429985a107f6 0x14040478ce11e0a 0xfee4ff8505084a 0x17ec2fc85211811) (w 0xfee1fd80008a03 0xd5422d84551e59 0x23c6708f0506b2 0x77c0ee82d288b7))) (q (q (w 0x30267468c368a0b 0x338478284d31701 0x3caa61bc08f13fe 0x3c760c0817b02fe) (w 0x2182796c4e50eed 0x298c61b4f358cea 0x116c6708f1d1e5a 0x14dc34c4c3793fe)) (q (w 0xfec78e845b19c2 0x19d444b43938726 0x15ac0f38f2a88b7 0x1974546839308b6) (w 0xe4e1fd85d119c2 0x3cac3088b530cb5 0x2c2c00082090406 0x33841c985af0b5a)))) (q (q (q (w 0x3c142868c371e3a 0x338426989ff07f6 0x2a4c237439393fe 0x30ec25b843901f6) (w 0xe4c64743fb878e 0x15ae35980008727 0x396234cc0cb13f9 0x168457849fd931a)) (q (w 0x2a6c4d04a938b5a 0x1efa54dc5070ca2 0x2dcc6194b538cea 0x18bc2d54b738962) (w 0x18940c28f351bf2 0x26e422d8b790aa6 0x1a9c1ae83630d1e 0x23c07d813d16f6))) (q (q (w 0x146c21c843116a6 0x195c2e58a830882 0xfcc2158b7308b2 0x3c744fe8503158a) (w 0x3c14670839313fe 0x18945bc462f991e 0x1bb479a851508b6 0x25443ae877f18ce)) (q (w 0xe6c1ef87170e1e 0x2c7c2e5862f096e 0x2a0c32b8f1f0a36 0x23c5b984590882) (w 0x27f4281842b07e6 0x2b147828ce10726 0x116e4ff8f1d191e 0x116c2e5c4d30a0d)))))) (q (q (q (q (q (w 0x3c14670839313fe 0x2d4c21885ca88b7 0x3c144ff845b00de 0xe4e647839319c2) (w 0xf8a22dc3630d31 0x16bc5e9462f8736 0xe4c0478c888d33 0xe4e1478ba2811f)) (q (w 0x224443e88371009 0x1e044ce46ed811e 0x804000470f8bba 0x27fe0c780008e2f) (w 0x14f258fc18d0001 0x146628c836186c2 0x2f6a5a9ceb9111d 0x31ac0004b738906))) (q (q (w 0x2e8c515896496f3 0x19947064965960e 0x30ce0fc800097b7 0x16c261bcb0908e5) (w 0x70c00045b1862e 0x32266ea80009877 0x17e2642cc85164d 0x99e332826704b6)) (q (w 0x7e433281ff0d45 0x323e0c083090d47 0x33860af81630af5 0x1f4a72ccbe30f69) (w 0x13b41ef49f993f2 0xcc4047833889db 0x36861d58da09d73 0x3c1669888551e65)))) (q (q (q (w 0x2d2278ec2bb16b5 0x15525a4c58f0cd6 0x6dc0338def9bde 0x17f278fc18f03ee) (w 0x8e476782e30956 0x1d363a6853e9e57 0x2c6a79ac40f09f9 0x392c4d08b1b8922)) (q (w 0x1a1e12886869343 0x315a79dc3fd09fd 0x66c7434c5789e6 0x3d262c68e6e9e7b) (w 0xfba782c1471e09 0x17f24aec55312ba 0x4f2252c2e3094a 0x16846c14f4b8d5a))) (q (q (w 0x35263328d489e9b 0x5343dd88f50ff5 0x2aac28548f582aa 0x3d465b788969e9f) (w 0x292a7a9ce870001 0xb4c0228017037a 0x25543498b31027a 0x1bfa525cb270db6)) (q (w 0x2c327aac47708f6 0x6cc7634b0d8dce 0x6dc6944f578682 0x3d6e2a985cf1eb3) (w 0x3d7633684c70e79 0x2d123cfc2f10f3d 0x37b44894f5f8c02 0x102c4ed49139812))))) (q (q (q (q (w 0xe1c63a4405880a 0x3d861f683ef18eb 0x1bc3e6820510b1 0x31d42874f63811e) (w 0x13bc1f683ef0a1a 0x19c46a8f63116e 0x3d8e2698c4498eb 0xe8c3338ad906b5)) (q (w 0xe1c4de88d501f6 0xd747b1850708ea 0x22dc27783ed07de 0x54c3e687ef00de) (w 0x23c1f98c7502aa 0x3d8c28649bd80ce 0x134c277850c95b3 0xfcc2778ad898eb))) (q (q (w 0x15f42fd4ad9918a 0x134c2ff865715b6 0x9d41f4853b0c72 0x87448a868f116e) (w 0x1b4353835d06c6 0xa7463384391766 0x199c4708b390906 0x1ae43d388711bda)) (q (w 0xeac2da453b8fde 0x302c45b895b078e 0x134c1b184b10a0e 0x2ce424184391766) (w 0x1fbc4de8c4507e6 0x23c0a98c450a76 0x3b622bec3f3137a 0xa7409b85811b92)))) (q (q (q (w 0xf1c43880fb0b6a 0x302c31284b512b6 0x199c34784b10a0e 0x4fc21c86a709a6) (w 0x15f447080cb1672 0x26f41f9853b11da 0x311404781530fde 0x12d429182e2826f)) (q (w 0x14ee269830f154a 0x231456c84ef026d 0x12c468684b4826f 0xc0c18286848afb) (w 0x256e10280008c73 0xe924dec6251391 0x14543c085dd0bfe 0x162c04788e7133a))) (q (q (w 0x23b4532805b03f2 0x254c398821d1b26 0x63446a8bdd05c2 0x65c3ec819911c2) (w 0x27260898730874b 0x65c3ec83a50396 0xc4c18b8ec0874b 0xe960c683a515b3)) (q (w 0x145405884391799 0x1fe40e588e70e62 0x2cc256dc8e105ce 0x239c28a8939103e) (w 0x2b6c07d82db1936 0x188c29088ed1b32 0xc241328289011e 0x23546c98ec104c2))))))) (q (q (q (q (q (q (w 0xe940cb818d030a 0xe960f3819911c2 0x207e1d281970fb1 0x207c05581150e61) (w 0xe940e182e1032e 0x364c4f589c895b7 0xe940c688d515b6 0x36ca1d2c197103e)) (q (w 0x246c44d481f83e2 0x32c43ec89c9811e 0xa140fb823100a6 0x2c00283a511aa) (w 0x79c76049eb8396 0x311256dc2610366 0x27aa5d9c08f061e 0x14c3ec49eb95b6))) (q (q (w 0x72c4f5800503ee 0xc2c76049eb874a 0xa32686c2610566 0x1e4a13ec28504fa) (w 0x1e0478b479391aa 0x22da6d9ccb9133a 0x20c07d839b1bfa 0x734502858b00ce)) (q (w 0x29944708db30d66 0x2b5c635821d1236 0x8f43988231074a 0x1e4c44d808f13d6) (w 0x36ce0478ba293d7 0xa3c3c98dfd9136 0x2b6c13e479393d6 0x9f61d28793050a)))) (q (q (q (w 0x34344938a471135 0xa1414782e91766 0x3b024f5c793074a 0x2d7a523c2b1056e) (w 0x120c7758bb399fa 0x70c4f58a470fde 0xa14147827d039a 0x9f61d28ad70f26)) (q (w 0x3b04159828f1bf9 0x7dc03b821a874b 0xe941578dfc8f27 0x2b6c17043a5851e) (w 0x9f413d83a50386 0x335c029873084f7 0xcda1d2c27d03ee 0xc24622889b120a))) (q (q (w 0x23540f38d730626 0x1cc402980fb05d2 0xb9c1d2818d032e 0xe9613e87830186) (w 0x32c404789831135 0x8c414081f700ce 0x30c46a82e9074a 0x35021d2c27d0f06)) (q (w 0xb9414081f700a6 0xe9613e83a505c2 0x23544e483091ae9 0x18623c1c3a503e6) (w 0x72c013873101b2 0xaa46fe461984fa 0x252472049059136 0x116c30a84d3116e))))) (q (q (q (q (w 0x19cc09b87cd19da 0xc1028a25188a 0xbc3f789051aea 0x2384052873101b6) (w 0x1994312828305c6 0x9f40e581c311aa 0xe943c18619039a 0x36c48287ee88b7)) (q (w 0x8f41188c511962 0x72c46a845b050e 0x9ee1d2827d04f6 0x9ec0cb881f0e61) (w 0x9ee1d281cb0f06 0x21da13ec08f164d 0x319c43943a58532 0x18663fc800088b7))) (q (q (w 0x12d23c1cc831a11 0x17942f182e30ca6 0x19542db45e58cca 0xbc45a445b783da) (w 0x24160dd8a98903f 0x28624a4c0d71b91 0x8945a1498388d2 0x137c56e81589393)) (q (w 0x1d6a32ac6550ca2 0x19ac4aa49eb9326 0x320e1578c8e95b7 0x3722647c6211999) (w 0x14024d8c4711362 0x44c22285e50ff2 0x37244d7896a8a03 0x26be175816e92d7)))) (q (q (q (w 0xa541768e510279 0x242c4a880d30522 0x23c3318a231746 0xbac3424cb18662) (w 0x333609a8e3705a2 0x2cc45958e251d01 0x198c34a821f199a 0x38c210fc331011e)) (q (w 0x1cc10f4ccd875e 0x32c4176829500e2 0x249c37383370672 0x105210fc331011e) (w 0x397a20dc41b18da 0x1b040e04c6d8756 0x231c0a987f08d83 0x6cc1318e949963))) (q (q (w 0xdc07a4cfd8682 0x27de4fb84fe806f 0x1b92686c1b712f5 0x51c2864d4180ce) (w 0x151c5044dfd89d2 0xd0412c8f569c63 0x1b614b806c9cbf 0x3bc0798395155d)) (q (w 0x123c248811a955f 0x123e56a84fc8237 0x2b5606b8d7918cd 0x2b26e0c6791b81) (w 0x3a0611880ad8406 0x25b2387c5150e1d 0x177c2374ed987fa 0x287650e88c08bbf)))))) (q (q (q (q (q (w 0x26e45758d4b08dd 0x9ec42c4d4b933a 0x139627285b090b3 0x16c644d8e9f066d) (w 0x3a7e54e8d671189 0xc3c4ee8f430fed 0x1e52775cc330462 0x103c466855b12e6)) (q (w 0x362445f87c71b22 0x8140ff827b0a5e 0x8c411f80010d46 0x377a351ceeb1866) (w 0x30cc11886a30426 0x37442c784c88d47 0x363c6c88c9b119a 0x8743fb88431d2a))) (q (q (w 0x8c411f827b03fe 0xba416b8ddd0002 0x3bac6918c330d46 0x14546c688d08993) (w 0x18dc3c68a3b0bba 0x154424588cd1aae 0x362c6e785310a66 0x1fdc74a8d8f1bce)) (q (w 0xa3c13c82b50566 0x8743328d230992 0x3bac6198231047e 0x320c0c68e9c84f3) (w 0x199414389e30002 0x7c46d844c984f2 0x72c08a82e68d47 0xa1c351816513c7)))) (q (q (q (w 0x132442988170cca 0x3bd446a44c984f2 0x355c4bf88cd040e 0x22fc3f486730916) (w 0xa3c297817f0a62 0x361a351c4c9056a 0x13243518001055e 0x19cc634427984f2)) (q (w 0x1974351c4bd0993 0x1e3e339878e902f 0x214e332849d0be9 0x235219dc33b1d39) (w 0x26d425e820716ca 0x25cc190831d0676 0x7fc19d84f31162 0x205e40b8321063a))) (q (q (w 0xc8418e81ff0675 0x12cc6e7433b8a66 0x81415a8ec10f8e 0x123a15ace9d040e) (w 0x1b2c09f448f953a 0x2afc0408067153a 0x3a6c06d86548967 0x376c10286730966)) (q (w 0x3b346f9828b0186 0x12f440b820704be 0xabc33282871c8a 0x9a432883908967) (w 0xa240ac80a5013e 0x199474d823315ca 0x17bc54e89d4813f 0x19cc1a783cd078e))))) (q (q (q (q (w 0x7d40cc8197040a 0x7fc15a82070966 0xe4640b85330b1a 0x196c3088a6513c1) (w 0x49407681588cab 0xa2432a865104d2 0x333424740ed8cca 0x8d47228a65097a)) (q (w 0x19cc1c885b501da 0x65c103809f0332 0x37cc15782050966 0x14cc2c681ff056a) (w 0x1cf2092c8170676 0x299425e8ccd153a 0x3b607682351c8a 0x198c0618f19116d))) (q (q (w 0xd3c1e382890bde 0x3b342e685b504be 0x27c09287cd01da 0x12cc0cb819903ea) (w 0x37cc1578207040a 0x14cc3398665056a 0x205c19d81ff0b1a 0x24bc79a409f83f2)) (q (w 0x496492813e81db 0x2b6a134c2351de5 0x1ab476442b58d26 0x1eb21c8c0670677) (w 0x99c28f84a90f72 0x377467b42679d9e 0x123e46088c31272 0x6ec76a8aef0fc9)))) (q (q (q (w 0x2994247858713c2 0x22b41b18267118e 0xc74174887d09e6 0x39ac0c2831b100a) (w 0x96c1448dbb1182 0x7fc6f382af0cca 0x22b2133c1f904f2 0x33da247c4f3166e)) (q (w 0xa24061848f010a 0x123a042c665046a 0x19c414484b38186 0x17be332865904be) (w 0xa2c0f88c9b0f05 0x33dc6fb8a2b0966 0x230453285ef1192 0x21604288c50cca))) (q (q (w 0x123a259cbe31e01 0x97c061865919ee 0x1f0c0428dbb18d6 0xabc1338207040a) (w 0x2160fc81ff1bce 0x2afc11a851b1b21 0x99e15781991b76 0x23041ae85c3140d)) (q (w 0x23146b38f3907c2 0x13cc456806f040e 0x12cc3548a2b1312 0x30c042858d0f86) (w 0x1dbc684448f840a 0x231433884b3924e 0x123c63582071182 0x16340ff8de7055e)))))))) (q (q (q (q (q (q (q (w 0x3c5a042c1f9010a 0x267451587810fc2 0x8140f88c9b160e 0x8d4532809f144a) (w 0xa24635821d040e 0x2140fc86650516 0x13cc54e448f855e 0x22da2e1c55b0b8e)) (q (w 0x170c3e684f317c6 0x2c1c4aa8a2b0d26 0x13cc59b88b28b87 0x21451285c30f92) (w 0x123c0618205040e 0xd541e8869e8b87 0x15c28d85890b72 0x14c04f8d9103e6))) (q (q (w 0x7e43b3817504ce 0x81c6ed8179010a 0x36ec11a81990cca 0x3662133c2af0b86) (w 0x2a743ca8ce5008e 0x34ac2b88d291b5e 0x160c32c8559010a 0x296c5038cc30afe)) (q (w 0x38bc7698b8f005e 0x1d540bc827901ba 0x97c1038ddb0302 0x123c1338dbb046a) (w 0x170c0cc8665040a 0x16fc6ec4267855e 0x25cc4218df109e6 0x19dc6c7809f1b22)))) (q (q (q (w 0x99c0ff8ddd1d82 0x4042c08503f2 0x99e20083e0813f 0xabe0d78a451bad) (w 0x199a1f0c39b1601 0xa042c9f3010a 0x3bf4722448f8cca 0x34022bfc30f18ca)) (q (w 0x16fe47e83ed0b9a 0x129c5da83c71885 0x35d412f82e30b7e 0xc3c0fc81cd19da) (w 0x356c69e8046878f 0x3b5c3dd851b139a 0x21ac6ba820503fe 0xfba023c8670cca))) (q (q (w 0x2c622dfc3f10786 0x6b410c45c393d6 0x17be3388ec08433 0x5541088df30416) (w 0xcb2105ca25188a 0x2196c14d0ef6 0x38cc7554085810a 0x2dcc21c84d31282)) (q (w 0xc743b186a71372 0x289451887ef1d82 0x268a328c8d5188a 0x19c4328865589a6) (w 0x2143118625065a 0xc64c8a25188a 0x19a447840859e86 0x194620f8f3e865b))))) (q (q (q (q (w 0x1a7e598895f1651 0x212365c07f07dd 0x13bc04f40859bba 0x28942474085810a) (w 0x123c13c8666891f 0x19c40014279810a 0x9e4277808504f6 0x29fa042cddd0002)) (q (w 0x129432e4279883e 0x8fc31183170b5e 0x129665f8000891f 0x3b9a3aac1970001) (w 0x363c4f2477b8052 0x2b240f182af0f07 0x9840d7823f0c46 0x254c6bf8166835f))) (q (q (w 0xa340d78c3c83c7 0x6be11f86230512 0x226444b870f1139 0x136c62b42af811e) (w 0x1eb60be8cb68e1f 0x248a3dcc1150e39 0x1eb42da47e188fa 0x44c3dc48179886)) (q (w 0x249618b8e948f73 0x1cc1ec80f908d9 0x254e7518c5900e2 0xa124afc4ef1341) (w 0x64606d8191056e 0x251a4d0c7550065 0x24a3c50b08ba 0x20c00049e580f6)))) (q (q (q (w 0x79629981e493d7 0x3723c1c7831bad 0x12442834a3b888a 0x36ec0004a9d871e) (w 0x2bbe04f800295b7 0x23a614c3191851 0xd542d14c3d9ab2 0x31666ee808e8b47)) (q (w 0x1382105c20b011d 0x19b461644e186aa 0x2b961588ae4985b 0x78a26dc4db0eed) (w 0x19dc79d41e39a06 0x31a6339801e8eef 0x250a327c3d10c9d 0x19a455d494389e6))) (q (q (w 0x1c3633b870c9577 0x3caa641c00b1dc5 0x13bc29d4c998cca 0x1a0e33a86828a77) (w 0x194264dc1e91b19 0x29fc2b7465189e2 0x32de6868e968adf 0x2f3a1d3cb21074d)) (q (w 0x23c00f4bcf8cf2 0x25ae337896a803f 0x29ea2d9c8170b65 0x19ac7814817988a) (w 0x2d463368b5094f7 0xcda39bc6690e6d 0xd1c5244ccd8cf2 0x3e61a380f89493)))))) (q (q (q (q (q (w 0x2e8a2d8c08f0b61 0x23c64a467b8cf6 0x33960af8ea0992b 0x3c8a54dc5351535) (w 0xf441fd4cf789de 0xfee33a88f887a3 0xcda023c04710e1 0x1b9c33ac331011e)) (q (w 0x17a47cc13f1202 0x19c477a405f89e6 0x19a63348f5e9a03 0x1402337c66f0f3d) (w 0x19dc53042438486 0x7b60f68a428a03 0x17962fe85e50bf5 0x19de18b83131b1d))) (q (q (w 0x1e7e5518ba50a0d 0xbe40218019045d 0x319c5b58df9123e 0x1bc44a886cf066a) (w 0x23f450783ec85f3 0x165e17a8596941f 0x27e04f8c590005 0x23fc0e3851f091d)) (q (w 0x2894577448f861e 0x3774622409f813e 0x13bc00184d31487 0x290c0014a61813e) (w 0x1e0a521c09f09de 0x2a5463286230c22 0x123c1098a931b26 0x26d404283d517c2)))) (q (q (q (w 0x29845da8aa509de 0x290c04f853b0226 0x31942918af08427 0x17bc0f281c709ca) (w 0x13bc001808507aa 0x29845da8aa5013e 0x2f620e3c2131486 0x185451386110c1a)) (q (w 0x2ed4552808507aa 0x36b467b8cb8891f 0x123c0e382b302e2 0x14ec08a81130426) (w 0x27c2778a43061e 0x19c409b417194c2 0x71e3388ca4826f 0x3272109c6710f99))) (q (q (w 0x84c5bd8be106c6 0x13d40428137038e 0x5c40a684ef0006 0x4de6ee809f02aa) (w 0x109422a8a631a15 0x31d427789b50e4a 0x864291828682e3 0xacc0ff86570c46)) (q (w 0x17bc1e689c5136e 0x5c410584351a5a 0x26942858df31596 0xc04283d518ea) (w 0x298404f84ef1486 0x1bc3e34003826e 0xc3c4ee8ede810b 0x4de3388886813f))))) (q (q (q (q (w 0x18ba105c39b1af9 0x28743a6421386c6 0x1fda10cc8c1118e 0x1b643f242b39c8a) (w 0x1452d43cd90ce 0x7ae0f5812c884b 0x246221ac2a90fb9 0x2c043448f835a)) (q (w 0xffc39e44e5800e 0xe961d2885e8a47 0x14ee43882991135 0x359a317c2990e85) (w 0x1f0a392c3df194e 0xc04445474d97c6 0x2b0a3c1ca0d0ffa 0x3b440fb49198c22))) (q (q (w 0x12dc64884ba934b 0x316c3798750936f 0x27161298d848de7 0x36462881cf1349) (w 0x28366358dbd0332 0x162a513ccf50001 0x24d20f2c58503ca 0xa8e243848d0546)) (q (w 0x29942f0821d1379 0x3a6a243c5d30a26 0x19941588ae50ece 0x160c0f88f5a891b) (w 0x24d676e88b68ecf 0x223a521c0d710d9 0x1362530c89b07fa 0xd161ee83b9068a)))) (q (q (q (w 0x290a1dcc0d71631 0x11bc23685ab19ce 0x1e4e0e787929527 0x13ec27f83f91c11) (w 0x2b961e084ca9587 0x3aba577c31d1c99 0x29bc4374b7b80de 0x14545b74ba59132)) (q (w 0xbbc4474bd986c6 0x1c4c3dd4c599006 0x255406b869310ca 0x17fc49f4c919662) (w 0x329e0c78bda993b 0x24ea673ca5b0001 0x284095493b8cca 0x1f3a681c24b0156))) (q (q (w 0x342e44e88ed1e22 0x345e68b8d290a1d 0xaa43fd80030ffd 0x18945ce4d23853a) (w 0x34b66e98e78973b 0x2caa691cd230fa5 0x15d25fdcb3117f6 0x14fa69ec3b7077e)) (q (w 0x1d26abc1ab034a 0x2dd46ad4d598a3a 0x19b63368b449acf 0x2d1644285151105) (w 0x126a674cce910dd 0x3c9c3544d7f88fa 0x2f8c1ff806f1b0b 0x1e7e277879e9b0f))))))) (q (q (q (q (q (w 0x26b662389ad06b5 0x311e0478ccb165d 0x4f2664c6211991 0x27943df4ccb9b0a) (w 0x225c0338ccb07fe 0xa40158cc9111e 0x1c444c84ccb93d6 0x1c463858f550742)) (q (w 0x41438883f51315 0x218456b8877109e 0x2234449808f15aa 0x119c51147119042) (w 0x27dc7024d85811e 0x403d87bf07fe 0x19c66587111b0a 0x9c009808f0ae6))) (q (q (w 0x33241d8888f112e 0x1c464f580290056 0x12ec4fbc39b188d 0x332e44884ef00ce) (w 0x1ebe04787af1321 0x12c456b84d51a8d 0x20cc59e839b10c2 0x1ebc21c8ccb01f6)) (q (w 0x225c014802700ce 0x1aaa3d7c89109de 0xe644ed85590d6e 0xfcc1db837d1556) (w 0x26241cd8e050962 0x1a9c35488330e96 0x112c665813f01f6 0x174c033843908ce)))) (q (q (q (w 0x223444988950ae6 0x224427788970046 0xec438887af08ea 0xac66489eb111e) (w 0x23c7a543998052 0x3ec4fb84b68963 0x1ffa258c4ef0962 0x21dc25884d50676)) (q (w 0xe6456a886115ae 0x223c1d887111122 0x9c047806713d6 0xa6014802b1992) (w 0x208a1ccc2b11975 0x311a258c0530216 0xe6c6d0888f00ce 0x12c601484b10976))) (q (q (w 0x26441fa8b8b1ea9 0x254438a8b091c0a 0x19c447866312aa 0x20844468893011e) (w 0x135457f88910082 0x10e422288231a0a 0x12c629b80290962 0xe844c483b71c09)) (q (w 0x40476488330d52 0x34406a868b0e16 0x208444681010282 0x2c6c55541418ffe) (w 0x2b2456a88608743 0x223c1d8814110ee 0x15c25d843915fe 0x15cc033804100aa))))) (q (q (q (q (w 0x223a02ac4b10a6e 0x11146d084bb13ee 0xa403380551046 0x23c19d40558a6e) (w 0x44c3ff806710ee 0x12c402a80531046 0x30c0d740558052 0x506633813f10c2)) (q (w 0x381402583b71775 0x1c5406880d5027a 0x198c4aa8a2312a2 0x23c2b98067188e) (w 0x13cc4478821111a 0x9da02ac53700aa 0x87406b818512ae 0x36842fe8861198a))) (q (q (w 0x208c2228d5900f2 0x225c310851d14da 0xa6014808f00aa 0x2c3a02ac3091d6d) (w 0x1064284433b8612 0x3ec6a743b78922 0x263c68c835a8963 0x351c0b689408a13)) (q (w 0x1aae1a88d4f0882 0x2385ce1f0001 0x30c51147118e66 0x20ce00187af811e) (w 0x1c4600187111045 0x64414282b11d8d 0xb543ef821d01b6 0x22544a8869515c2)))) (q (q (q (w 0x23c33181bb0006 0x208c0cb8e8710ee 0x225425841918006 0x208c04181910006) (w 0x64600087110006 0x416ac0831d7d 0x12c600181911046 0x1b5a0d3c625034d)) (q (w 0x2b8414287df0562 0xfc407d82dd005e 0x25541cd8693136e 0x146c0d388971cd2) (w 0x6ec27986b9113a 0x404181971d0e 0x208c0c884b11132 0x646001808f112a))) (q (q (w 0xe4e001808f0725 0x2304388c2a91c25 0x1c4446149578fd6 0x34ac4ab8e690fda) (w 0xfc41f9841f0736 0xa1406d802f1ad2 0x23c0bc82310436 0x3a1c0e181bb0006)) (w 0xb5428d81a70106 0x388c1970d72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,1581239),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,8633913992243559088167),(15,8486502178589068279905),(18,72544035679051388459941985),(20,1094503914953367616),(27,65289410679054060817121415),(30,10552573540341210349670),(35,2821370977570830616968795586596004453548146742),(40,1012665177679282912195445588002),(42,1094480824873951386),(47,936862533691736203),(54,292764215704494094),(58,1108019114163789971),(60,133605830877331),(66,6641602578039987363855),(69,1135041812513890484),(71,1572993),(79,9334921798841533825192),(81,8191345264009692733580),(86,1085492866602918063),(89,6936804533559882047509),(111,12215058583),(112,14020088509202183315548),(118,576522881220706321),(124,284756435243629658348332335110),(131,163425615864559321056148537350),(132,8965964399368870273158),(134,9298240005718076661856),(141,76473487373228242582053017),(143,69289822828910869462437631637948964890),(146,23689609230),(153,576493741612023834),(155,131953878638650),(156,10552573523844911292438),(160,86447162084859751961198606),(176,37480390175748646505087004),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,125359158263965),(183,14905419600110310195234),(184,76473450434699700305772704),(185,95117554827398),(186,99515601338502),(193,194621209362531),(196,1324087979945549830),(197,1324114368224616454),(200,932345737978658880),(201,127008761110697),(202,8486502187386772472008),(207,74357461319984127709397126),(208,8486322025257252274310),(211,1040455772629557383),(215,1094477526070411414),(224,1342130966025822218),(227,1080966175620341787),(232,1094503914618151051),(233,76473450479738993235148974),(234,8633918497494601515146),(235,1053944578930204810),(241,8965964399369407094918),(242,1058470170803470504),(245,5111711971772808855189187672096916),(246,1135037413930401981),(261,123709823336523),(262,1085473625283657782),(263,1085469776858456122),(265,1504313882884825102),(268,599233709661082659456545456166),(271,30226060373202688971038754),(277,11289668611578937106450),(278,282280554095039643588122443794),(279,282270278373146871828672757766),(289,1112522711174078611),(290,950361788171845811),(291,1089973376620331187),(292,1089971177462849682),(293,1089973376486105234),(298,1819518574713471015),(307,12322933991431280402446),(308,8966122023157207605398),(311,8376917447770183812172920377589794),(312,11437499272096421175334),(316,132506520920271),(317,1080966727188471920),(318,3408064),(335,11806492703664504217625),(337,247614909260764848597254815769),(343,73148646198845036336513074),(345,9335079442970366541992),(346,19261268081),(351,105565532897432),(352,596758434119240261596547211430),(362,8670902062582974505095),(380,8782600305488051472920060497420317),(381,123617277192009961460531234),(405,73753441132048326315131060),(406,138554706501746),(413,1094480824873951402),(418,6774587281134563385326454354542662),(422,14794739153262386675778),(432,1612345848116297801),(435,12027736546106405347334),(440,122608969900166),(449,1504253408134668358),(450,1026934528051200142),(453,1139532765609566362),(456,78623671803933),(457,12416639041),(460,58035265461062774004326464),(462,9298244509318174744777),(463,1108013067185733801),(464,8412728729588336894097),(466,864793395250806841),(467,1090000317608345805),(468,71031291808897980798419078),(472,1035941176878358592),(475,68010268698597349083316377),(476,157234122645533),(477,9298240006267967611082),(482,9113718514638158160014),(483,42041703709570601816428006954790903950),(484,111611974123661),(485,594278926894230729243063615630),(486,8264961083725534986290),(487,8302034753246612160653),(488,1067475171235528726),(491,1089993170380030154),(493,6936818041062511763590),(496,13356357008817132494946),(501,73147686842055714153578574),(509,1139531657909903416),(514,117269494288329120636485649),(518,138553498501209),(522,1085492868750647503),(525,9335137998015148204239),(530,8633913992245169733767),(531,1026944424327389329),(532,1085492868750647441),(535,1085497268072161425),(538,837753097937174585),(543,1522279351851835410),(555,73148646162823938449752202),(557,1288162546549669902),(562,1139543211977146575),(575,1089994265327452249),(579,111834013960417611940257874),(582,8228072115123816439946),(583,135252212523158),(587,15034163352),(589,2596455472855711875676756696039490),(592,1107994922089635975),(594,1107986125593714823),(599,1013431975908999325),(600,8670902060381467918400),(601,70376328364135),(612,794716),(613,247617025508219547944967749660),(619,1139532765811146906),(620,55497419007051623021921723318199173186),(621,139104463233229),(624,9335147007963584798933),(626,113259563843727),(627,8412728729038312677529),(629,1139536064882999453),(630,1445699466153246734),(640,62128917250127),(642,1414190210337841178),(644,8966176092744169758924),(651,194620672491619),(652,108211921663782136115421257),(653,16242262243),(655,15705358563),(656,16577749175),(657,576514084792033297),(659,29922832695026112912244742),(662,206716776783960),(669,1080969475899916345),(672,12619095225769453584454),(677,133056142303399),(686,1855553423006302296),(691,13282160193960348811304),(693,129205166981262),(695,1085497268005109960),(696,131957033337000),(702,8191345276106266869906),(703,9334966838136812249258),(715,114852675792886373519155245),(718,2515288693821595256373964144181282),(719,13429788193594314162220),(721,1085496718383653069),(722,1085496717980590253),(723,1139543761531396253),(725,188022394601527),(728,11807051246234491912304),(729,73148867591322213893497014),(730,1080994218401956012),(731,130307833176253),(732,1135039063399170220),(735,999912930488664206),(737,562982392370012182),(741,1139534415682797776),(742,15906717905),(746,455612715245090992391564951686),(751,4280162587441778540566),(754,8966135548799899549850),(759,1080962878159519873),(774,130305953980587),(775,9298253512116429840519),(779,138554908754137),(780,129205167079578),(781,134706416484532),(782,1135041812513849524),(783,138554908508213),(791,1441220604597854263),(796,117270416639030957860732957),(799,74357866968202067710435497),(807,133056813580493),(808,1139543211977072800),(809,16443482301),(810,16980385965),(815,9335115471769533120691),(817,3539072),(820,68727195140188),(822,563013732344275036),(823,563009333223759931),(826,21475369020),(827,1139535512979595432),(829,6510092344),(830,14351864145614343323654),(831,8486502186836680622214),(832,14499438098204019736582),(833,21475369001),(834,14315123789751604543522),(835,2312442301262406305528384630046738),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,4722875449006535221308),(841,3514655),(842,3547451),(843,61147023387112470661561340508800090146),(844,1139543211641249949),(845,3449113),(846,3547417),(847,74355727132347923939418138),(848,9335156008563756302517),(849,1810529),(853,601709891897271851209110700167),(854,2351232),(855,14499591230488700059682),(856,14794739135668052885538),(857,1058448728514674830),(858,14499591248083033849922),(859,3187043),(860,16309272759),(862,8296332496021207130562548075782162),(864,1819512526527094794),(865,3186995),(868,3383607),(869,8191291231262276444305),(871,3547447),(873,2028399433919380983149711151349784),(875,68915671633582329186009230),(876,70372435574809),(877,3416379),(878,549711875815794733221132255274),(879,8681480432176134195632561986166810),(880,1711436585595797564),(881,3350845),(882,11409866894),(886,96722330575308749361905720),(887,6973693518111768363158),(888,3547457),(889,109118173252582246357516360),(890,2015439),(891,3219795),(892,307039356319737415769300418588),(893,3285347),(894,14942313105852063088706),(895,15052993570294320398402),(896,3285353),(899,3318109),(900,74357866968201516813566098),(901,8634008573884658434183),(902,226506979418189),(903,139104462954701),(904,302205139393450503386042183559470082056257),(905,157235464585233),(906,3514703),(907,1384593),(909,3187027),(910,1089951383434608754),(913,309520375071023889232731373602),(914,827011653689239581708784320526),(915,70374045990929),(918,4169450606599229603919),(920,1080944184179867760),(921,70729798237272470224715911),(923,4612203985717024194620),(925,72543814182964484257734720),(926,70375254491216),(928,1053922586415644778),(929,1441220604597854264),(932,12322934004627232383050),(933,3449191),(934,10552546495649674813462),(935,126457797533901),(938,12282290311),(941,1414199006430904349),(942,3416427),(943,70372703838230),(944,3481963),(945,10552618576337484054640),(947,71032915239485453666476203),(949,307042983687456028022492430370),(950,202317723656272),(952,4169319983515787567121),(953,70372703838233),(954,3022976),(955,1585329197751664719),(956,129207784562858),(957,1094477526070321287),(958,999912930018443345),(959,3416435),(960,3449203),(961,1135009371148263485),(963,819754099772031030),(965,1090000867430719627),(967,522470889263661112),(968,1824012830639751234),(969,594282250333222840224126910603),(970,522474737889902672),(972,1108019114164265138),(973,1292566082363998234),(975,626471110756047178742254731471),(976,76171219020333936612565192),(977,10402922518),(978,188024206442515),(979,16309346526),(980,70374650331191),(981,73451099037217024275710150),(982,9335142475223409205418),(983,12886138894),(984,76171219020333936612573384),(987,68727060922472),(988,1089973924563828850),(995,810742502202146832),(1003,684627416971264024),(1004,6936818045462168944774),(1008,1693417239149863009),(1019,1026919683100868776),(1020,1058448728716075162),(1034,8590385178),(1035,113648325292791353456853048),(1037,819735405792378934),(1039,4612208498113751031867),(1041,864771402066083904),(1043,927821796849270862),(1045,1008886590141939808),(1047,7822338331537795268742),(1049,12282159118),(1051,11806492703664504242205),(1053,76473487400253688703828142),(1055,259998541189180248672323338274),(1057,1135006073687965820),(1059,1094503917571096746),(1061,114852675792881974466011165),(1062,309519165997612314212440637474),(1063,15089733922307694616582),(1064,175930249584693),(1065,1099011914909606109),(1066,1026944424931295389),(1067,13429788193594314203180),(1068,131953946189936),(1070,102816485294234),(1084,626470808745980222817856749714),(1108,1090003612719792144),(1134,138553833988211),(1145,13429788191944845393964),(1146,708169711669853796233432752182),(1147,196819561537603),(1148,35738154614798),(1149,9298249016216605442255),(1150,999912930287362190),(1151,1139543762806472877),(1152,3383583),(1153,2629919),(1154,770184260119650354),(1155,1035951067181686880),(1156,76171292595615206279823494),(1157,8590467132),(1158,1080987066072694873),(1159,70373106737181),(1160,8191286726563405881489),(1161,7084369463008123428878),(1162,3449209),(1163,8892393607395178717240),(1164,1139544311152943261),(1165,12684623937),(1166,1094503917638443206),(1167,170428060852274),(1168,522470888995160120),(1169,1693417239149863000),(1170,76473487166040116714340466),(1171,3383424),(1172,576517382521610257),(1173,70375724220472),(1174,8302034746649206849688),(1175,2891904),(1176,70375254458448),(1177,9298023790046486437952),(1178,1080990368231456839),(1179,3481959),(1180,4722884455657577693222),(1181,1004403334164324502),(1182,3088512),(1183,63779258556504),(1184,129207381934287),(1185,133054800027787),(1186,1013430876330533009),(1187,74055635702472137372303520),(1188,1396179110363332663),(1189,3023183),(1190,70376328331344),(1191,1026937277300465809),(1192,3547423),(1193,255940908327386692459856056725201117263151383617749021),(1194,3506304),(1196,8855301932278463569979),(1197,1581201),(1198,574474002033427427185128947894),(1199,1139536065151049873),(1200,139100771664029),(1201,8590729296),(1202,576522880683737153),(1203,1855545175393828929),(1204,1094477525801844870),(1205,37783174906860530037088278),(1206,68727060914256),(1207,1711436585125765173),(1208,133056679387341),(1209,1008905284121591897),(1210,2629947),(1211,725165861937872960),(1212,995401079087431744),(1213,1139543212648366288),(1214,1026944424863858842),(1215,1044962122311065775),(1216,1139543212648317130),(1217,13208377720164753653783),(1218,3514721),(1219,2892097),(1220,3481935),(1221,576517382521610254),(1222,8892344075504450085024),(1224,1540287703315791951),(1225,2580767),(1226,1008927823102967904),(1227,1134987379708313724),(1228,1026944424931369167),(1229,9335079445721628926112),(1230,3440768),(1231,9335079445721024561305),(1232,7305734894393693896839),(1233,16980345005),(1234,7637758287067730985106),(1235,139102114128026),(1236,1026944424327389391),(1237,8301989711202151415872),(1238,1058471271321952460),(1239,1000285777286429109445917474850),(1240,34759864256161974921388054),(1241,252231818252861462),(1242,16980418780),(1243,1089993169171595410),(1244,3449175),(1245,2810143),(1246,1040432131183337622),(1247,3383639),(1248,576524529481211929),(1249,1292563883072307222),(1250,1000293334364073784938147889181),(1251,9298267032263778271442),(1252,4722884429266077171738),(1253,139103523545288),(1254,123157516853302),(1255,2892119),(1256,3416445),(1257,1008911881861857337),(1258,70376328364112),(1259,138551418585212),(1260,9298240006262598221958),(1261,14315123807345938333762),(1262,16980418748),(1263,56826413437437686706446470),(1264,129207784300683),(1265,102816284008587),(1266,9731956871),(1267,135256239546546),(1268,1139516821147631770),(1269,13892706439),(1270,1062978718233223343),(1271,76171292811814382176207058),(1272,1094504467595583658),(1273,16510623951),(1274,3383631),(1276,10552240255271918862353),(1277,2744607),(1278,76473450448213248302579872),(1279,15503532199),(1280,999920074092601427),(1281,67103057766469779151585335),(1282,1058449279075868826),(1283,1044962120432017583),(1284,8191286724913870004363),(1285,1040432130981970062),(1286,581901641567992283501677453446),(1287,71637267527380069558861966),(1288,8486340029205837258813),(1289,8929061886975671803965),(1290,842269348726947979),(1291,19194405007),(1292,1612350795918393382),(1293,896312544523829383),(1294,8634112177563386011744),(1295,135255299866738),(1296,1035930179346415643),(1297,8590114830),(1298,16107962497),(1299,129207784521915),(1300,9076640358562769608851),(1301,3481969),(1302,131956428636249),(1303,9298244509318241714380),(1304,9335079445721024831641),(1305,1135039063399211180),(1306,9335151511563212128465),(1307,7084234351721439084601),(1308,8523395675534191083655),(1309,1094490718129545350),(1310,136129065544266653944101778672672598777862),(1311,8634076141075893010570),(1312,4612203982966432923677),(1313,126456051843095),(1314,102816753819802),(1315,8855270421928506237040),(1316,2028471242300489109506482273075206),(1317,174242352316368503129464844244816872292370),(1318,1094477526137757862),(1319,8892195433624250974272),(1320,1630414672786972770),(1321,828762947891413043),(1322,122060556288147),(1323,8191291231259122057351),(1324,1666400589322010674),(1325,8633913992245169733770),(1326,80273879416966),(1327,4722659249834732896282),(1328,8855365002463449587776),(1329,9335137998015148269772),(1330,16242229475),(1331,6936818045460759527558),(1332,129207784136843),(1333,129206509420686),(1334,129207784038539),(1335,175930450911287),(1336,1139543212648317098),(1337,1508776251497447504),(1338,111230510447942461811466320),(1339,96216797241383),(1340,193522637217872),(1341,563013732679901276),(1342,8264979077780931534899),(1343,16175112400),(1344,67102836166842415724560406),(1345,1139544862318485724),(1346,9335079444071958790344),(1347,15503843511),(1348,139102986403957),(1349,999920077649698963),(1350,139104060407989),(1351,788221204657979531),(1352,11585073225236054728730),(1353,12618608887593540714578),(1354,134706416476306),(1355,8892330556458223648903),(1356,562985691509047338),(1357,626471715477224913887792136400),(1358,8597196170325365694617),(1359,1135020363647705166),(1360,9113718516837114306720),(1361,1085491220020134095),(1362,1139544860908855483),(1363,14020088508102268911676),(1364,1657393389933256784),(1365,125359426871496),(1366,7084252354570109820987),(1367,564567458592767445992035500180),(1368,1094498968359362743),(1369,1080969475833266320),(1370,864795044787683484),(1371,76472675500278829288685715),(1372,105565532823704),(1373,1693422187086020633),(1374,8634112159971199967296),(1375,1058442130840731787),(1376,2015457),(1377,8276094666767776804783863443873858),(1378,1085492869623087313),(1379,16309346529),(1380,1094477526070542490),(1381,1013431976714641568),(1382,139104060407869),(1383,15034163405),(1384,999920078119674058),(1385,1585329197751664657),(1387,1094477526070509718),(1388,9335133469124001595504),(1389,1040454121818611890),(1390,139104597319868),(1391,122059885224090),(1392,19193348121),(1393,157235464822801),(1394,269901155251897008759276847132),(1395,70376529526840),(1396,68727194976312),(1397,70375254491224),(1398,1108012515953549478),(1399,1139534413736353945),(1400,8634076146573720010956),(1401,30790016974862),(1402,1441220604597829661),(1403,1585320401054597185),(1404,522465939649167416),(1405,72543851211628798608523421),(1406,7505387856700126030729720984199195),(1408,13356005721448725102666),(1409,576514083919568918),(1410,869298094524833945),(1411,3473536),(1412,3514711),(1413,1026944424662892697),(1414,27649384473),(1416,134702725243050),(1417,4722803380417380696086),(1418,4722803380417380696078),(1419,4722803380417313587217),(1420,157234122432534),(1422,96218677321870),(1423,12282306727),(1424,139103993348301),(1425,8389140539),(1426,8929264587446643253417),(1427,3408000),(1428,576493741612089370),(1429,576491542320398358),(1430,2744448),(1431,576504187979350030),(1432,8590147606),(1433,30790016974874),(1434,226506979467344),(1435,70374045958161),(1436,5503131662),(1437,13577312604388730871887),(1438,48383209693210),(1439,193520556695625),(1440,4169401058206027431950),(1441,576493191252230170),(1442,8634112156672665083962),(1443,68727195009084),(1444,563013732679901244),(1445,9597616150),(1446,70374650331158),(1447,576517383058481174),(1448,68725987016733),(1449,927847088569040953),(1450,869297544567718041),(1451,8523400165387373060246),(1452,1107986124989735047),(1453,869297544769020057),(1454,999912930286379079),(1455,76473487395749536770457772),(1456,106115020071065),(1457,999913480378728583),(1458,508960090381549647),(1459,8389140509),(1460,1013416031648415897),(1461,19193585690),(1462,1067476821644869837),(1463,1612350795918622790),(1464,129758144512187),(1465,22951903257),(1466,1040455771153162409),(1467,8966176093294126809288),(1468,127005942538390),(1469,47153419983083874948702223),(1470,9076838540037728886919),(1471,1058467972317143179),(1472,73148646162831638923952332),(1473,139104530301141),(1474,9335151511563212128460),(1475,869297544366366874),(1476,886441239347312065718925451362),(1478,1630397080600928330),(1479,1107986675684991111),(1480,2028448958170856148560897942634506),(1481,1292603469383696464),(1482,106115087081526),(1483,8929070911221921120426),(1484,9335137998015349522633),(1485,1288072925882269707),(1486,1040432681274515591),(1487,1094478076094660755),(1488,1013431975707648145),(1489,8590467128),(1490,11806970155052248858730),(1491,12507189738243388162054),(1492,76473524262212790373720271),(1493,7121294492848293650486),(1494,576524529883865113),(1495,19194306586),(1496,63779258556513),(1497,76473487395749536770498732),(1498,1139540462862344379),(1499,12322888965331215327246),(1500,175930249584699),(1502,8523395674984099995783),(1503,111833829659598514507636786),(1504,122060555313179),(1505,1031448022679298072),(1506,601709589665870998995495141576),(1507,56831271429371022594806211699009929250),(1508,188030649040966),(1509,70373106745400),(1510,576524531696156754),(1511,4169319980766807113745),(1512,564568668182836511250916311197),(1513,1139540462862180509),(1514,9298240006267967496396),(1515,235851150409750),(1516,13208386732862775025743),(1517,1080990919330357414),(1518,103366643761299),(1519,2535581007851665260734022372622370),(1520,15503966391),(1521,157235464552465),(1522,2271889873848535090615370251567138),(1523,1855545175863656528),(1524,106115221422141),(1525,123709823844512),(1526,544755278406032920444406988938),(1527,122060556288027),(1528,19194404919),(1529,13356005721448724906026),(1530,69520134529876093897367686),(1531,1139543212648267957),(1532,1139543762471190740),(1533,6936818015217612414998),(1534,1053957225595887754),(1535,139104597278893),(1536,1108013067185963047),(1537,132506923581645),(1538,931039717589260245355782144072),(1539,128108138799316),(1540,105565331324985),(1541,1139543762471190745),(1542,1139543212648300761),(1543,1630361895557636173),(1544,202317723467817),(1545,13651108577435986632754),(1546,9076883578784056942790),(1547,132506990485703),(1548,12619077197076688879623),(1549,1094504467595583690),(1550,7627107077052457935994093266698313),(1551,1139544311555612853),(1552,123615579938415747535069190),(1553,96218677100583),(1554,1108012517094400166),(1555,1139516821147566234),(1556,139100771729565),(1557,138554908508349),(1558,1585335794821431325),(1559,175934545068097),(1560,8929066404872709161106),(1561,1581229),(1562,1085497267132694729),(1563,235850747658262),(1564,157233853972505),(1565,12550774955),(1566,133049564938337),(1567,623992811276126011666770133146),(1568,72543851211627149206864016),(1569,1080994218401956011),(1570,16913399937),(1571,8486367008470524755982),(1572,133056008151245),(1573,1135012671898673308),(1574,8670987641971212140682),(1575,125906296438807),(1576,98416425255046),(1577,1134986279256711183),(1578,134705946730703),(1579,133055672606925),(1580,7600923335263932358715),(1581,103375185313602399072010312),(1582,11806844054258856869947),(1583,8523395675534191575241),(1584,74357904041848494076903570),(1585,1612345298024587305),(1586,1139516821147631786),(1587,19193585678),(1588,1035949972367917153),(1589,1040432681274695830),(1590,1058471271925932171),(1591,4722803382616336842769),(1592,788210208669253766),(1593,576496490390986766),(1594,139103322112160),(1595,8302034751047320739985),(1596,1094496768799236243),(1597,1396172513025007638),(1598,851282596369686674),(1599,999912930018443339),(1600,1094477525197996179),(1601,8634076138875594662035),(1602,576524531696025650),(1603,1022423230030520473),(1604,103366643785875),(1605,8929305058264664907793),(1606,1657439570428305516),(1607,1094503917638443174),(1608,927841588461174810),(1609,76171219020329538498928782),(1610,7084369463003828338710),(1611,6973707030560253272199),(1612,1094498969231777973),(1613,1058470169796796589),(1614,134697758548056),(1615,13577380161131920351249),(1616,15772115115),(1617,927843788289327131),(1618,1080966175620202523),(1619,8855477611154288009385),(1620,11031450212346624032774),(1621,1089967324742025232),(1622,76170739355420934056247410),(1623,1026926829993582727),(1624,8929093414921842720792),(1625,837768498281513018),(1626,842269349062525062),(1627,76473450479740094021795985),(1628,9335142504363957125300),(1629,864790096045736000),(1630,58035339234529919429312576),(1631,9076622340865188372615),(1632,999910180568653971),(1633,1040455772025577638),(1634,9076838540037661704326),(1635,8670969616577519345837),(1636,1094503917571063974),(1638,175929444278332),(1639,102816753819818),(1640,6862977020473640075402),(1641,1139539913509036205),(1642,102816082665626),(1643,824254950485975175),(1644,9076631350813624942742),(1645,282281160255261575416230772770),(1646,579410346652163227657236725776),(1647,1441251946518282305),(1648,199018785882147),(1649,8929278042715557077101),(1650,20605305834445075151186452002658992134),(1651,1053944578527314058),(1652,8634112154473641828406),(1653,73450656103665879947215002),(1654,9335151511563211866284),(1655,626471413208682846405227020459),(1656,76473413397078220452782240),(1657,1139513522210095274),(1658,1058470170803527855),(1659,626470808745984729164719489168),(1660,9002857885867424759829),(1661,9113745542284175786150),(1662,74055635544825806093287538),(1663,1139543212648104124),(1664,62129319903288),(1665,599229476797202399425694245004),(1667,1585329197751697487),(1668,202317723697255),(1669,911197017781428493072353525839),(1670,1139543212648169641),(1671,72846193360510996046348500),(1672,1139544862318485692),(1673,139104060121269),(1674,999920077649698973),(1675,8855486617803719770272),(1677,114852565067384285721010205),(1678,139104060145757),(1679,129206576603278),(1680,1058469621383159953),(1681,85772107980828),(1682,102264782659642),(1683,100065759404086),(1684,131957033410728),(1685,15033630809),(1686,564568062428483459448483029142),(1687,74357866968202067710476454),(1688,8892344075503443116185),(1689,6936818041062713122950),(1690,1103511113872875695),(1691,124528694319555208301748304),(1692,8855364996965891448886),(1693,869294795721416758),(1694,1630361895557537869),(1695,1026944420837302426),(1696,11409866767),(1697,73144218381231418582974486),(1698,609139646203506830684535799943),(1699,102265051635847),(1700,1139546510511915155),(1701,8191047993444910432278),(1702,13208386729564038815782),(1703,1058471270650429582),(1704,9298086833846011830353),(1705,7600761199081552486428),(1706,130305752514731),(1707,1612345298024603689),(1708,9076892588182670106771),(1709,9076879075184429301926),(1710,1040432130981437511),(1711,1135033558256984169),(1712,8523413688831578546310),(1713,114363102445710),(1714,1765440743427858438),(1715,74357793383910845982367910),(1716,8191291231260732743815),(1717,8892357587952868196564),(1718,1058467972115931278),(1719,1089997561312190569),(1720,1053968764226060393),(1721,8412526041763293757582),(1722,1026926829993582734),(1723,1974445),(1724,157785422086166),(1725,7600878256385228685326),(1726,123709823729818),(1727,316950130963832016073822838850),(1728,1139540463197888699),(1729,139104060448956),(1731,463924093234888721),(1733,9298248983227028275317),(1734,1062978719843836079),(1735,124806650757288),(1736,8855477611151603654824),(1737,8412557571359201657000),(1738,1026919682631073959),(1739,8929151952371149840465),(1740,1135040163111411824),(1741,9298240006267967332527),(1742,8486515703133456908449),(1743,13872528067961144795192),(1744,129206710821018),(1745,15089733908563463725062),(1746,999920077112828061),(1747,1099011913835569335),(1748,8412557571358597644445),(1749,788223404419457159),(1750,1094477526137757831),(1752,8228090131172130373779),(1753,12885434424),(1754,1657454963591094376),(1755,1135039063265132714),(1756,247604330274300416515931127814),(1758,1040432681274720431),(1759,8412728729584041926801),(1760,4169319980767075549201),(1761,1612350795918622758),(1762,1058472370229600456),(1763,62476251390327747775662809015124295714),(1764,11437499272096421175318),(1765,1022419932166848682),(1766,1139513522210095258),(1767,810742502202212376),(1769,8228072111824878903446),(1770,846779546028318867),(1771,1026919682631098536),(1772,927840490828922958),(1773,9076626847213997572243),(1774,1974465),(1776,1139544861982597307),(1777,6510313552),(1778,6510313497),(1779,1008905284121591904),(1780,6510280784),(1781,102264782405655),(1782,12215058455),(1783,827018303740869996306848407566),(1784,1035926881885814886),(1786,102266795671575),(1787,28455182449),(1788,170428060852262),(1789,1288061932712206361),(1790,9335065933272942092441),(1791,1022421031812800682),(1792,532535),(1793,134704738664600),(1794,1504258905759932430),(1795,122408351372412926619615298),(1796,123315045737123898500644930),(1797,74355800923858063028699251),(1798,1108017465232474278),(1799,15089887043596923011106),(1800,940945655755223049760129122361),(1802,1058460275534323857),(1803,999913480378695695),(1804,1094496770007195795),(1805,1914089222441812010),(1806,1058467972988395667),(1808,1058467972183089287),(1809,9076888057641786794153),(1810,14351864159359312551942),(1811,1085496717913743495),(1812,563012083009732650),(1813,68917073752784907527233681),(1814,7121285486747543805980),(1815,10201784459),(1816,611612203248882323029430231179),(1817,126458938384589),(1818,74659582089924692397269145),(1819,14351864157160289263626),(1820,8412728726838752960665),(1821,11585037196439035527179),(1822,123709823844560),(1823,9335142497766283149465),(1824,68917073752787110309036239),(1825,1414163272303001629),(1826,139102986346675),(1827,123709823795354),(1828,68917073743777711762178193),(1829,8412728729588269785233),(1830,1013416031648391321),(1831,1693417239149862968),(1832,2028404386283927211470834052063238),(1833,117581244339748101895807014),(1834,213862125977699),(1835,67133518563449852033142546417290903586),(1836,10552240250873872351254),(1837,53330676514872),(1838,74357904082392436937375878),(1839,8412584595705744941216),(1840,15772237997),(1841,9335147005214604058805),(1842,66497856869815823421882521),(1843,576519582752784426),(1844,4722884455657577725994),(1845,1107989424464371878),(1846,15503990967),(1847,1657386792527913025),(1848,9298248946939184652395),(1849,4766930814040091064588401508540555),(1850,1089933789302071357),(1851,819740898450939932),(1853,193522637217884),(1854,76169411027718040785748122),(1855,133053859905552),(1856,8892357567059663937711),(1857,195614475623089175148057739279),(1858,8670811983992216232071),(1859,932341341542989959),(1860,106394770212927811798171745),(1861,70370489188366),(1862,100065759207481),(1863,61147084264054563417333173852626649122),(1864,1058448728514699406),(1865,1085492866602918033),(1866,1089970077414260850),(1868,819734301381173264),(1869,9076626847211648532614),(1870,68916999794653686249390248),(1871,1080987069696835665),(1873,123314123386407213708361757),(1874,68917073743773313178796185),(1875,20771215915288153484462613428554760226),(1876,1103507265045233832),(1878,1139543212647948381),(1880,601709892007997351097684795526),(1881,4722884429816101527578),(1882,1612345298024783910),(1884,21475369016),(1885,6715425585332478287929),(1886,133055940280409),(1888,1080962878159519856),(1889,53330676506653),(1890,932345739925078151),(1891,125356406562984),(1892,157234122432526),(1893,931003453578122858288237723704),(1894,9335151511563211907253),(1895,1094498969231794357),(1898,8228076619823156764810),(1899,9335147007963584495797),(1900,563012083009724495),(1901,76471642491624498616574016),(1904,10552465453950153457742),(1906,1135012667066310720),(1908,8929151952371149709393),(1910,71032878246906568029356166),(1911,71637156846915627167318168),(1912,1040455772025577647),(1915,1103514962096447634),(1916,129205234262170),(1917,1974441),(1919,265743168031834141),(1920,123160268374094),(1922,8892357587953001930905),(1923,8670987639219748421766),(1924,132504036573200),(1925,28790153242),(1926,8855139796093801996316),(1927,1085492869623161041),(1928,13577312602188029632529),(1929,1099011915513651410),(1930,8892357563210836279438),(1931,916151800327122249307646722098),(1932,238049569194001),(1933,9335142504911431237813),(1934,869297543762387097),(1935,827018303703724308785292509263),(1936,1974417),(1938,157234122432537),(1940,8855274888140710928435),(1942,1139543762806776013),(1943,8929093430319905046642),(1944,67706967192906584519057504),(1945,72846193360510996045889689),(1947,1657393389933256807),(1948,12322934004626023915534),(1950,1040445325121503367),(1952,16980418785),(1953,1581225),(1954,842273747645841542),(1955,123157785288762),(1956,1657454962584379457),(1958,1139543212648308924),(1959,8412728729588001734816),(1960,108207347222536474969292864),(1961,113810863341703),(1962,15052993577442018426946),(1964,16108036305),(1965,1040455772763898022),(1966,68725986951197),(1968,68916963067817418620002446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc416e802f0509 0x20c27986b9136e 0x23924abc1971d0e 0x263e2bc8e690b1e) (w 0x342467188511b8d 0x229c41a88df11d6 0x32e41ad8449131e 0xa1401982d706d6)) (q (w 0x69c0dd8003011e 0xaa45d148a78a36 0x35c473487eb11bf 0x36c6b483f30b8e) (w 0x1dbc3c68761114e 0x198c4938b070de2 0x68c10181b504f6 0xc04787111ae6))) (q (q (w 0x20c74381c30376 0x1ae416a851b034e 0x39c413d41a3832e 0xa1411880ad1972) (w 0x1d843f8857901b6 0x242c58382a905d2 0xe8c0d188e91746 0x23c1c989570736)) (q (w 0x65c74381bb0006 0x68e27986b905aa 0xe6c5d1828f12ad 0x236446688d11cd2) (w 0x3a1c0dd8003011e 0xb5428d81a7032e 0x40d184f30d72 0x315432d41a38322)))) (q (q (q (w 0x14cc50782db1396 0x108c2c2858b11f6 0x347c6b689b714ca 0x13cc35c83ab150e) (w 0x21e454241b580fa 0xb564e584f30d72 0x37a21c9c2a91a01 0x2e12388c8c5145a)) (q (w 0x230243cc423082e 0x249c3c689311246 0x36c01a89a0914f 0x17fc38888a71a56) (w 0x10841f9807d10f2 0x13cc35c851b034e 0x108c4e58003011e 0xb52388c41d036a))) (q (q (w 0x108c0da871107ca 0x26d216ac417083a 0xb5445f873d097a 0x10841f98003011e) (w 0xc047896285ab 0x6ec76243e587e6 0x230c50e85770002 0x146c0d3810d118e)) (q (w 0x23c583876107ca 0x1ae421184210006 0xb560da82d509e6 0x3a521f2cae10fe1) (w 0x8040dd8cdd131e 0x3c5c0008e8703f6 0x1d84044821d0462 0x69c593877f160e))))) (q (q (q (q (w 0x1ec4001808f0a36 0xe8c51c86b9036a 0x1f416a8b6306d6 0x13cc00280070346) (w 0xbc1478031050a 0x105e53f8e92834f 0x474382d71971 0xa1411881a7082e)) (q (w 0x6d435c8031005e 0x1c0d182d5051e 0xe6c1f784f3000a 0x68c03e82d516c6) (w 0xc62798005000e 0x64401880031b65 0x11b2018c007000a 0x3cdc47441a388fa))) (q (q (w 0x23020d3c8e311e2 0x1c6a241b594f2 0x105e0138a5685ab 0xa2c14286230495) (w 0x1c460028732883b 0x2399c28f0941 0x13cc71047b18e22 0x229e504800090f3)) (q (w 0x248e002808117e9 0x2aca4abc07f0001 0x12145b2498f82f2 0x248c00049a1897e) (w 0x27de0cd8e0c9247 0x283e0ce8d670515 0x295e2a881b91ab5 0x1a5a53cc6fd1cad)))) (q (q (q (w 0x2a1e15082a70c62 0x3a3a16ac0db05a9 0x1dbc14983fd1342 0x2ace493878d0c66) (w 0x1cd427c85bd0cd1 0xbd43fe44f9924e 0x94c3ff868d1c5a 0x3c342de864905f6)) (q (w 0xa3c2dd87f5100e 0x93c72b45bd8356 0x17142c7859b109a 0x158c7048e070b7a) (w 0x201c49f86330356 0x12fc30088010fea 0x1e743c6876f1a46 0x19c44ce8781124e))) (q (q (w 0xc70787fa8b7b 0x17143ff859b15ab 0x122427b8e09150e 0x201c493876f0b7a) (w 0x12fc33888010fea 0xbd456a87fe89ef 0x1fd440387fd0f06 0x11f457445bd8c7a)) (q (w 0x395a27bc80509ee 0x367c2b2884d04a2 0x166c30086710c6a 0x16f4162830695ab) (w 0x1b8c56a8a8704a6 0x166c2cc86ff0dfa 0x2d1c334876f0f02 0x1fd44038927133a)))))) (q (q (q (q (q (w 0x180453d86711002 0x1224493878d060f 0x13dc4028671090a 0x249c27c855c8b7b) (w 0x19c440284f70b7a 0x10ec5e644f78c02 0x213434687470a2e 0x2d1c33482530b36)) (q (w 0x19c440087f5100e 0x18cc0d5860114f6 0x180449f86710c6e 0x171a27cc671127a) (w 0x1576338856306fa 0x1e342ae8479060d 0x19c427c89270ede 0x39bc736880a860f))) (q (q (w 0x242c70086450ff6 0x249c3b781530ffe 0x323428644f98ce2 0x1dbc25e864509de) (w 0x157627c8671124e 0x13bc28589711615 0x20242ae8b49101a 0xc1c27c84bd0ba6)) (q (w 0x2ba2183c60109ee 0xc1c69187d30906 0x13de14c891e860f 0x24aa27cc4750b55) (w 0xa6c63d81871306 0x19c433186cf0ab6 0x143471c850a8abb 0xc6c18f800e8b7b)))) (q (q (q (w 0x19c0fa8dee863f 0x1b8e4a58c9e83eb 0x4fc09d806b1c49 0xa7e14f8e509003) (w 0x3a1445c87270f9d 0x23c43358f3d0336 0x3ec53287b9039a 0x22e249ec1cd05ca)) (q (w 0x23c43358f3d0e4e 0x152c39383ea9297 0x16c3c58abf1466 0x3ec4a5816b00a6) (w 0x3cbc5ee82e51956 0x19ac19881f903fe 0x29940e688ed11e2 0x11f4616405b9b36))) (q (q (w 0x30e414e89c287d7 0x4445c3454b8192 0x13a467e865a8cd7 0x34c45558f328f17) (w 0x31b4626494b89de 0x270e26f8da49307 0xd8c519c47d08e1 0x1cf44938d3694f7)) (q (w 0x8ba55fc40f187a 0x3d6a00ac0150592 0x3cf451c83f10b06 0x2b56041836d0336) (w 0x2dac21c80fb1b41 0x95c00a4aff8b56 0x3a407582730086 0x1a74367845b16d6))))) (q (q (q (q (w 0x21cc06b88ab12a2 0x28c4700889c802b 0xeac54040eb91b2 0x95e4638d4301f6) (w 0x103c3e7807f1405 0x231c23e825707e6 0x35c42d867101d6 0x95e23e850081d7)) (q (w 0x231c4af8b370f9d 0x35c07588b904ae 0x21ca075c67111b2 0x3ae47680eb17c2) (w 0x5234ec67111bd 0xc439829d0906 0x19c4331869d113a 0x5647680eb0fe2))) (q (q (w 0x73467a857f172d 0xefc2ce40eb8006 0x17042e382a7077f 0x20f417682eb0672) (w 0x36d46c6433991ae 0x216c2ad83391112 0x249c373876f0ae6 0x23b431e808f113a)) (q (w 0xce600a8a6511c6 0x23e22bfcc510ff1 0xc748889d00ce 0x1fe461882e91ce6) (w 0x2c06188d9140a 0x1e8a2cec85b0396 0x2c071469d987a 0x30bc16f48df800a)))) (q (q (q (w 0x237c0018281113a 0x2040fb89270dce 0x1a7442d81cb187a 0x39d419b469d8186) (w 0x32ac68383fd0b8a 0x1cd43b7820911da 0x2cdc49387cf0dce 0x30f4061869d1172)) (q (w 0xcdc44e469d90b6 0xb7c1748f2f11bf 0x7dc0d6802d18a2 0x288c37380fb00ce) (w 0x30c42d89271662 0x1ac2084a03987a 0x1bfc35a868b0e32 0x2a9c1be859508a2))) (q (q (w 0x2bac39e85790c96 0x34cc25e839b05d2 0x320c54583d5070a 0x236446b88ab107a) (w 0x280c0dd88e910b6 0x1c7405480a50122 0x1d84493879d0d3a 0x288c0218067160e)) (q (w 0x104661e80c31662 0x27a444e891b1a65 0x3144052841111e2 0x1a7461e885b0e3a) (w 0x341c10488ec8823 0xfcc6b488b91dd2 0x249c39a885b0e7a 0x2b3419b4451987a))))))) (q (q (q (q (q (q (w 0x15e42c68bb5113a 0x114425e84b70736 0x2cc4373876101f6 0x30f40618927160e) (w 0x1a7450181bb11d2 0x81c44e46b58822 0x163c32288ed1216 0x12dc478839b0af2)) (q (w 0x1d8407d84bd0d6a 0x10445838b3108a2 0x23a461e80c310b6 0x104634e8a030376) (w 0x114601680270d65 0x1c7462880a50ff1 0x1a7420886b588a2 0x1ad442d441190b6))) (q (q (w 0x199a2cec59d0d3b 0x29a43598a650a92 0x216c34e859d00a6 0xa0413b887280a7) (w 0xa060c280c3043a 0x3cbc2cec90b1139 0x6b414082df05d2 0x1b3c511806703ee)) (q (w 0x216c0e580c30cc6 0x23c613832c835b 0x216c0e587b9035a 0x23c4f4832c835b) (w 0x1c740298c828503 0x28bc47642df835a 0x23c41f78aa70712 0x12f426989991556)))) (q (q (q (w 0x288c0338e4715be 0x30c46c89270f3a 0xba4054805311d2 0x1c7405282811a66) (w 0x104446381ad18a2 0x23c20d6c85b05be 0x107c1e388ed1552 0x22e420b8e8707e6)) (q (w 0x25543b7869317c6 0x30c42d88d9124e 0x39fc029802d11d2 0x104446381ad004e) (w 0x6b633888ec80a7 0x14e029885b040e 0xa0c140ce0110e5 0x199c48582e905c6))) (q (q (w 0x23c59880fb113a 0x336a029c0c300a6 0xa7413a42838aca 0x62c37b86ba85bf) (w 0x2c8c4784389887e 0x264c76444119112 0x131c658469d8eb6 0xcf4439811f1bf6)) (q (w 0x22740018d75067e 0x198c5938b2312a2 0x23c4080885b11b2 0xe444448811065a) (w 0x47e4448811065a 0x3d721c8c20711bd 0x25465446b587fa 0xb4c16885050382))))) (q (q (q (q (w 0xb4e18989248383 0x1bde27881530b79 0x143a38cc14d023d 0x4ca3dcc4f11ec2) (w 0x21ca46fc89d05e2 0x18f41968003102a 0x205631e832d11be 0x4ea1c8c39110b5)) (q (w 0x235c341822d012a 0x216c103889d0532 0x81c44e82ed1746 0x1bc44aa869310b6) (w 0x22e2116c2510cc6 0x8b4099425189e6 0x81c047422d9686 0x8b642d822d11bf))) (q (q (w 0x1fc44af8d7f118d 0x21cc6de88e30552 0x2e8c10e828f0532 0x235c455821b1686) (w 0x2054478885b11b2 0x2274047822d11da 0x13bc55f88c69237 0x231c27489a2924b)) (q (w 0xb1452f8a13157e 0x8b4476881511e2 0x1f3c0f3889d011e 0x246e48d885b03f6) (w 0x297c17489250671 0x8b4476881511e2 0x8043e7889d011e 0xf9219cc85b1236)))) (q (q (q (w 0x13a432e85cd1bfa 0x249455f8693118e 0x297c1748a1312aa 0x246c10087cf0672) (w 0xb1442d808f113a 0x8b4476881511e2 0xc740a6878a8673 0x216c0ff81f91d2a)) (q (w 0x103c61e89d487cb 0xcc4655822d11da 0x7e474a8a8d0b1a 0x23c442d833903fe) (w 0x35bc2e345cd902a 0x173425e80ec8f17 0x8b447688c7187a 0x216c19c83311956))) (q (q (w 0x25543498dfa81db 0xf943f88811035a 0x21cc74a80ed15de 0xce400181f903fe) (w 0x8b440a88f110b6 0x6b633c8ba281db 0x11a435e83831ea9 0x2c1c598898901a2)) (q (w 0x20f41fe87771a0e 0xce661e88d71156 0x1ab442d87131151 0x231c61e892e87cb) (w 0xce447645cd89de 0x17341288c3d07ca 0x258a128c4ef118e 0x13bc4638339987a)))))) (q (q (q (q (q (w 0x17362798ee887cb 0x322a33cc4ef1d79 0x216c44e8cab040e 0x50c7328e94902b) (w 0x20442e6885b0402 0x205448582e9023a 0xf9433c8aeb097a 0x231c12880fb187a)) (q (w 0xf645a6411d89de 0x11fc06589311446 0x231c61e84f31172 0x47608e87f109de) (w 0x4721f2c4bd07f5 0x2494478447f83ce 0xb943e788891646 0x7840fd88ed113a))) (q (q (w 0x47423f81fd03f2 0x47642d825101f6 0x216c0fd82011d29 0x11fe12c89bc84a3) (w 0x23a22e6c06708b5 0xe6c50282e5171a 0x12f43228da50222 0x2044444847d15d6)) (q (w 0x216c47883011772 0x2c1c3b089270dce 0x47461e890b05d2 0x169e08e85a70cf3) (w 0x1bf43c48c1d11c5 0x21cc0b7868d18d6 0x22ac41e8e01054e 0x267448a885b11ae)))) (q (q (q (w 0x2e8c147890b04a6 0x169c40884c105fa 0x19e431e890b00a6 0x30f408e8aeb077a) (w 0x5f415945a78672 0x65c20e828502f2 0x11ba159c00701b6 0x31ac06184cd089a)) (q (w 0x5bc38382b318d2 0xaa415388730fe2 0x222417782ed1c02 0x2bac25e83bd0b4e) (w 0x216c46c88d7107a 0x94c19c899d1372 0x30f45d1828f1216 0x11f433c863d023a))) (q (q (w 0x65c0cc8c688b4f 0xce42d388148cf3 0x169e46c8d4e8673 0x231a1cfc1b7073d) (w 0x9d23c4c33912e2 0x88c2b2846f0712 0x2c24367860906ca 0x2b9c5a68b2b1256)) (q (w 0x33414e89550cc6 0x2c2c4d687f11172 0xce446388d908ea 0x327a111c6710a6e) (w 0x212c304860b109a 0x2c9c51589d10c96 0x20443e782f71bee 0x2aac26a88b9085a))))) (q (q (q (q (w 0x142c2878aa1097a 0x1c6443986670446 0x2364455883d0006 0x222419c88c7023a) (w 0x23c447686710f12 0x88c208889c8447 0x5343b988108447 0x231c14e8bcb113a)) (q (w 0x22721c4c6710672 0x257c0a987cf1b82 0x231c46c83890fe2 0x25f21c4c0d70672) (w 0x22e406b83890f46 0x134c338888911b2 0x31b21c4c339118e 0xeac6a4871d1c62))) (q (q (w 0x54439838915aa 0x2364111866717c2 0xce4463811d10b6 0xc3c44e422391da) (w 0x1c7406b8bdd11f2 0x151c3598a0900ce 0x199c0e68cf50a92 0x4745f0887310b6)) (q (w 0x2f74187859c8713 0x2b541c483af0e3a 0x19c41118015039a 0xe26476885b023a) (w 0xa6419a8d9709d9 0x3a4444e825100ce 0x541698313061e 0x19c41118be110e6)))) (q (q (q (w 0xe2445c885b023a 0x97c56e425191da 0x9441d7c2e1172e 0x2f8442d81cd0736) (w 0x88c08e8339118e 0x216c0e683ae84a3 0x1a421d7c339118e 0xc3c100889d1b2e)) (q (w 0x27b42c683af05a6 0x2f84338838904a2 0x23b408e885b002a 0x24042e640158446) (w 0x152453786b30dce 0x366c196811d0cce 0x216c00a805b113a 0x31aa02dc8730446))) (q (q (w 0x474029805b1bfe 0x88c00a8d9b039a 0x546cd893d10b6 0x5642d88ed0446) (w 0x87444e82991665 0x2814170820701f6 0x2b202dc85b039a 0x24045f887f910ba)) (q (w 0xcb444e8a6f0dce 0x21cc02d82d31e5e 0x23640e68be10406 0x16e00a885b023a) (w 0x7da111c1851bf1 0x1b2448082230b9a 0x21cc14c83350dce 0x216c44e82e9011e)))))))) (q (q (q (q (q (q (q (w 0x3cb453189fc84a3 0x34fc0a587ce85a7 0x40445c881100de 0x240446c845b0b4e) (w 0x231c14c83350dce 0xba404788730672 0x6ec11680fb113a 0x16c444801504a2)) (q (w 0xcd437389010b9a 0x227404782e90532 0x81c08e8be110e6 0x2a6a116c01510b6) (w 0x3cb45318d110a06 0x47446c811f17ee 0x7f41018e9500b6 0xce44638015045a))) (q (q (w 0x26347a7411f90b6 0xce4463811d11b2 0x3a410e8cf884a3 0x1fc415f80cd04e6) (w 0x18ec2ac85a31616 0xa6412884750c2e 0x1b9c3648be110e6 0xcdc375869b122a)) (q (w 0x81c44e8a13011e 0x8b40fe82031d2a 0x231c00a811f05a6 0x236442d811d0672) (w 0x2cc139411f80b6 0x1b2434d80e915f2 0x1b9c37580cd0906 0x2ee443982bf1812)))) (q (q (q (w 0x227474a8be105e2 0x23c4103820303fa 0x16c444885b05a6 0x47c78287f1045a) (w 0x231c08e801511b2 0x2bfc45c405b8672 0x1b9c0378901137e 0x21cc66f89130906)) (q (w 0x236478287f117c2 0x52c3e7811d002a 0x16c0a6889d011e 0x5619c88c7023e) (w 0x2cc45e582c91655 0x1fc202dc331011e 0x3cbc059ce4d053a 0xc4398339118e))) (q (q (w 0x216c0ff81f91d2a 0x2044196875e81d3 0x2cc08fc31b063a 0x21cc19c88c701ae) (w 0x7fc0fc8e950006 0x2ce074888910b6 0x23b403386711445 0x21cc06b885b040e)) (q (w 0x29dc4d940e98006 0x2cc42d810101da 0x2044001887301ae 0x3a419c88c7029a) (w 0x22243388bfa81d3 0x81c476833d01d2 0x21cc06b80b310b6 0xcb45fd40e98006))))) (q (q (q (q (w 0x21cc42d8f2f19e2 0x88c2a940ed8006 0x2d34331835d0d9e 0x1fc468b84830ce2) (w 0x3b4444811f1c9a 0x146c08e80d701d2 0xc4398339118e 0x23b40ff81f91d2a)) (q (w 0x2cc00a885b040e 0x284c0a380dc8167 0x31ac2508053014e 0x18940cc82871986) (w 0x146c42d8339118e 0x545d1828f1216 0x2cc047811d113a 0x3a6059889d0502))) (q (q (w 0x4746ad841f1259 0x64c0748339118e 0x146c0cc8625184a 0x2e8a076c85b002a) (w 0x22740478cc50e66 0x66466186250166 0x5642d80150a36 0xa3c444805318d5)) (q (w 0x47442d8ba31646 0x23c4059889d011e 0xce446380ed133e 0xa0400a80e911b2) (w 0x199a00ac0b3113a 0xc3c07540538c4e 0x9ac08e80528167 0x134c5464053802a)))) (q (q (q (w 0x231c10181fd1d2a 0x1fc2074c85b0672 0x236458580eb961a 0xc44e8339118e) (w 0x1194076c05310e6 0x23c49380e90b5a 0x21cc19c88c70006 0x12cc47640e980a6)) (q (w 0x23c00a88e301d2 0x163402988730006 0x2c2c1c987f0823f 0x238c19c88c711b2) (w 0x21cc001889d002a 0x2fe2111c47500a6 0x141c1118355023e 0x23b419c88c7023a))) (q (q (w 0xce446384d301d2 0x47c1f9878a823f 0x3a447689270ede 0x21cc001808f002a) (w 0x120c1fd40e980a6 0x23c494411f8552 0x238c07488b90006 0x14c43983f3002a)) (q (w 0xce446384310f9e 0x249c3b7878a8447 0x23c1f9822311da 0x5402988730006) (w 0xc0d6889c8447 0x1fc20d6c05310e6 0x156c1548d0b12be 0x238c19c88c711b2)))))) (q (q (q (q (q (w 0x21cc001889d002a 0x16ec07488b900a6 0x23c493876f035a 0x3a602988730006) (w 0x6b61a785ad0add 0xce4463811d0b95 0x6b4076422d8446 0xc04789270446)) (q (w 0x8b400a805310e6 0xe42074c0e911da 0xc04789270dce 0x3aa076c05310e6) (w 0x3b418088111e0a 0x23c08e88d9124e 0x14c4398003113a 0xce446380e911e2))) (q (q (w 0x22246cd81a681d7 0x2274532885b1646 0x249c3b780e911e2 0x23c00a80eb11da) (w 0x5602988730006 0x7f46de8ccf1975 0xc44a8e810406 0x36f46ff82e080a7)) (q (w 0xf7c2ac8a7281d3 0x1efc01584010aaa 0x39840fd89df0736 0x23c0d98d9303ce) (w 0x1acc0338625112a 0x66411e89a5111e 0xc0e680531136 0x2f8c4fd8f1e81d7)))) (q (q (q (w 0x1dc73987bf0802 0x31ac5c780c31d36 0x8f44d2888f01d6 0x6643598625112a) (w 0xc0e680531136 0x335c534882280a7 0x26f43fc80e9014a 0x14e00181cd00a6)) (q (w 0x7d203bc2b11c5d 0x2d2c50540e98ab2 0x3ae0618003011e 0x49473d40ed937a) (w 0x12ec25e84ef1122 0x368466285830972 0x6640618625011e 0x73c41180a50152))) (q (q (w 0x47600189bd01da 0x13bc39d412580ce 0x12e425d8209097a 0x331403785830f7e) (w 0x120c6a7811d111e 0x29406c87df024a 0x3b40e788230152 0xc0cc8625112a)) (q (w 0x120c49540ed937a 0x36c2aa87df0ab2 0x36f414780ed005e 0x1894001808f137a) (w 0x23c49540ed8332 0x1efc0378832823b 0x1a12092c0030412 0x38942e082cf03be))))) (q (q (q (q (w 0x198c5a1876f0d2a 0xaac092889b124e 0x15540dd8559023a 0x4c0178cd7111e) (w 0x1c2441184b1049a 0x2234410808f0496 0x21dc0cc86251126 0xc02980ed043a)) (q (w 0x34bc24782c2823b 0x18940018233014e 0x39407680530332 0x1c24717811c814f) (w 0x14c0cc8625014e 0x2cb413340a781ca 0x262407485c6823b 0x10044938b070ede))) (q (q (w 0x3a46d0888e81d3 0x120c05340e98f7e 0x282c0fd80e8814f 0x2b47638cbb1136) (w 0x23c11980ab015e 0x14c71180ed112a 0x2ae00188490c4a 0x18042ee8f190f09)) (q (w 0x33143df889f0a26 0x28341048d11111e 0xac412d80c30f26 0x92c384816902fa) (w 0x66471180ab1dee 0xb5400a80ed043a 0x212402980a70fbe 0x27c2029c6250006)))) (q (q (q (w 0x6dc7638cbb03d2 0xc44a8c8f046a 0x212402980ed0332 0x7cc42440538006) (w 0x17c66240a78006 0x140278d5b0b9e 0x189459280a714b6 0x14c28d897f0332)) (q (w 0x364a053c0031092 0x225405381c30326 0xc42480530a36 0x5d473583da814f) (w 0x2ae00181cb197a 0x75c0b980d91571 0x2cdc44740e98006 0x8242e787bf00be))) (q (q (w 0x23c52b80e9009e 0x2dd405580c312fe 0x29c4de8dbd005e 0x664029851b1de2) (w 0x13e00186251092 0x3aa02fc6e304cd 0x13e0018849009e 0x26f412c80ad14ad)) (q (w 0x225428d804f18d6 0x14c42481990c4a 0x1ebc4de404f8006 0x20c04088230482) (w 0x29e0018849009e 0x32055cd5d08e1 0x225404381fd00ee 0x2b2074c003004e))))))) (q (q (q (q (q (q (w 0x6e407489bd04b2 0xc42480a7112a 0xac471789bc81d3 0x80c0fe800d046a) (w 0x3a4503802b010e 0x29c424804f112a 0x8d4056400d8006 0x225400680e99b7a)) (q (w 0x36001804f1092 0x23c2ac8775193d 0x472075c7bf1136 0x23c0758a0706ba) (w 0x223c006889b1092 0x3600187bf014e 0x29e1ae808f0239 0x23c448840f12c5))) (q (q (w 0x27cc00180eb8f7e 0x6dc50380a7111e 0x1efc312889b0436 0x21240068a0b03c2) (w 0x1dc07440a78006 0x32ec11a89bd112a 0x282c0f080a70406 0xc424804f001a)) (q (w 0x369c21c8b3880ef 0xac43ef807714b6 0x3a41018cbb04c6 0x3450581e1014e) (w 0x14c4248199112a 0x223a006c003009e 0x2914052819100de 0x296c5268ad70dae)))) (q (q (q (w 0x1de0338003112a 0x29e00181b30731 0x22540378385111d 0x1efc03b805d00b2) (w 0x19c5058199009e 0xc0298849001a 0x24ac58480aa801b 0x29c3ef848312aa)) (q (w 0x26f46de80c3051e 0x7ec1008cbb046a 0x13c0018849011e 0xe6c57e400d801a) (w 0x137c21c84b700a7 0x1de07d80598716 0x1b82053c4751759 0x391c33e84bd0c72))) (q (q (w 0x3fc07e801b0872 0x4ec09f8b7301f6 0x1e744a88b090556 0x198c4aa8b4d15d2) (w 0x218c43487fb124e 0xc23a80a71032 0x2ae3008b48814f 0x52074c4e90a15)) (q (w 0x37743f740ed9992 0x27245e08c8481fb 0xd3c777411d844a 0x2192092cd810b6a) (w 0x33ba0c9c7bb00de 0x7e404f833b0c22 0x69e187820703fe 0x73479e894302d1))))) (q (q (q (q (w 0x45450241b994ca 0x11d458a41e1861e 0x23145c98b6a83eb 0x3d451281f510ce) (w 0x8c26981591d3e 0x11440cd86b300ce 0x29940dc81e102d2 0xb845ee825d0166)) (q (w 0x28140e680fb0246 0x37845528ced0b1a 0x8140d3830f0006 0x7fc04f8cf1067e) (w 0x289464840b3840e 0xb8c07d82050006 0x2cc103830f04be 0x492091c1ff013e))) (q (q (w 0x33c409184ef02a6 0x2cc30a8d35040e 0xf1a091c1ff013e 0x11a092c30f13ba) (w 0x13bc51289551e16 0x7c407d8123024a 0x34d458882e303e6 0x7fc04f80b304be)) (q (w 0x11e001830f040e 0x69c02381c30f59 0x2ce00080478006 0x27f2091c67309fd) (w 0x134c277865102e2 0xc3388870824b 0x1e9c00a4159811e 0x69e29a8ea882e3)))) (q (q (q (w 0xfb20dcc4d31c8d 0x17f400a41c3883e 0x7d6059808e83c3 0x3b3210dcbc50029) (w 0xc742f742238c22 0x1fba116c08f0642 0x10e45eb424b8ce2 0x41038a2484a3)) (q (w 0x71c2a54281811e 0xd0400a814d044a 0x92c0ac82630c22 0x7e40ff85ef15de) (w 0x81c0fa81370502 0xa0456e808f0002 0xeac0f988fc826f 0x3ce20acc6650ef2))) (q (q (w 0x7fc11641c780de 0x23c09b8001040e 0x4de07d8d3e811f 0x31120facac70029) (w 0x23e000808f11be 0x1ab2116c7990029 0xa065b5824b811e 0x242a15fc08f1695)) (q (w 0xc8617482d3811e 0x52196c08f0e4d 0x2ac44d43359902 0x242a19bc89f1132) (w 0x23c443889b12b2 0xcf600683b08673 0x4f219fc3f31821 0x3d5406a80d11842)))))) (q (q (q (q (q (w 0x2bac59883f50d26 0x2084047873d12aa 0xe264478893111a 0x3d540a080731b45) (w 0x255457583f50d26 0x3ec08088770e7a 0x224c44688210712 0x3a8a0a0c08f111e)) (q (w 0x1cc09a8da31606 0xec42a04389811e 0x1a2c00687211eaa 0x2cc45b580d110c2) (w 0x208403880730712 0x13044478893111a 0x1a4c4ce89b9098a 0x21821c4c08f12aa))) (q (q (w 0x30c07d8877035e 0x288c09e8ec918ce 0x174c4aa86930712 0x1ffc2798141011e) (w 0x20a0c4ef1122 0x3b644434389987e 0xe46445888510f6 0xe4e10081fb1ae5)) (q (w 0x25521ccc19b0001 0x23c4a643af811e 0xf6e0478a22878f 0x262a200c08f166d) (w 0xc1c4074411811e 0x10b67a8889a860f 0x116e4438b6f1105 0x123e4f786131e25)))) (q (q (q (w 0x52250c9f10029 0x8d400a44b18c46 0x8e611c8014846b 0x5211dc23b0029) (w 0x184400a44b38c26 0x13b62fb80148983 0x5227fc5f50029 0x17ec00a45358bf2)) (q (w 0x147628e80148a8f 0x18722a4c5d30c35 0x25a400a454b8ba6 0x146e2e9851a8acb) (w 0x522cec5e90029 0x17b400a45a38be6 0x172e2f380148b4f 0x922199c08f0665))) (q (q (w 0x23c27d42498ba6 0x1736047863689f7 0x18ca2f3c08f0c75 0x23c31a45e9811e) (w 0x110622080148bdb 0x52223c5d3088d 0x17c400a4445888a 0x17ae2f580148bdf)) (q (w 0x17222e2c08f0b89 0x23c32345c9811e 0x17ce047864c8be3 0x19222e0c08f0b81) (w 0x23c27e45f5811e 0x17de047864a89fb 0x189a2fcc6210029 0x178c00a45fb8ba6))))) (q (q (q (q (w 0x8fe11f80148bc7 0x52123c5d3048d 0x23c2e342418482 0x17f62e98a948b8f) (w 0x2baa308c5d314c9 0x2ac400a4613811e 0x185e4e380148c2b 0x2c5a30dc6b90029)) (q (w 0x23c595461d811e 0x188e56b80148c43 0x2c4a313c08f0db1 0x23c3d44633811e) (w 0x138627080148c6b 0x5231bc5d317f1 0x23c4934639923a 0x191e0478ae68c77))) (q (q (w 0x198a324c08f1809 0x23c4ce464b811e 0x198e0478b268c9b 0x2702338c08f160d) (w 0x23c5a14673811e 0x1a6e5c180148d23 0x52356c08f1661 0x174c5c046b99836)) (q (w 0xf5e2e983d68daf 0x25c236ccc790029 0x174c60546e38ba6 0x1c663d580148dd7) (w 0x1c2238ec5d311f5 0x23c49c47098ba6 0x1c9e5cf80148e43 0x327a399c08f1799)))) (q (q (q (w 0x23c487473b811e 0x1d7e5bb80148e7b 0x36623b9c5d311fd 0x36b400a47758ba6) (w 0x1e162e98d8a8ef3 0x523c4c5d316bd 0x318400a478b9b4e 0x1e8e0478b288f33)) (q (w 0x22a3d3c08f165d 0x174c71f408b8ba6 0x1eae73180148f53 0x31223d6cc1f0029) (w 0x211c00a47af8ba6 0x1fc670c80148f9f 0x14b2408c08f1cd1 0x23c099452d811e))) (q (q (w 0x20560478e888267 0x3b2a419c5d3172d 0xcac00a483d811e 0x211e76780148657) (w 0x3aca424ceb10029 0x3b5c00a484b811e 0x126e047849a90b7 0x33da40bc5d3102d)) (q (w 0x3c4c00a48738ba6 0x22362e98f1a9113 0xe9a44ec5d31e2d 0x174c31f43a78ba6) (w 0x9604780248c7f 0x1b7a03cc0790029 0x174c41d46df811e 0x22a60478a809077))))))))) (q (q (q (q (q (q (q (q (w 0x136a327c5d30c9d 0x183c00a44db8ba6 0x22ae48480148c1f 0x5245cc5d31649) (w 0x23c637407580ea 0x4260848014918f 0x5246bcceb0029 0x174c71148d99592)) (q (w 0x115e2e9845691bf 0x20da471c08f1745 0x326400a4837811e 0x23b60478c7291d3) (w 0x292a478c08f1391 0x23c5a748fb811e 0x23fe0478e6691fb 0x315a121c2430029))) (q (q (w 0x23c73d49098ba6 0x243e0478d4a9217 0x3a2a2d9c5d30b65 0x23c5a64913811e) (w 0x214e42980149237 0xbe23cfc79f0029 0x23c34f42f9811e 0xabe2e982ae8d3f)) (q (w 0x520d7c1af0029 0x174c38741e383c6 0x24762e98c308e1f 0x862492c5d3128d) (w 0x46a10cc08f0ba6 0x23c642411b8ba6 0x17962f28014924f 0x52494ca3b0029)))) (q (q (q (w 0x279c00a477b8ef6 0x165e04785969257 0x2c52497c5d3136d 0x23c6484931811e) (w 0x246648c80149273 0x259249ec08f1795 0x23c5fd4943811e 0x25360478bac928f)) (q (w 0x2b0a1e6c08f0799 0x174c6814955811e 0x25a60478a7492cb 0x524b8c08f1749) (w 0xcec00a405580aa 0x262e6ac80148677 0x52284c5090029 0x23c0da40298052))) (q (q (w 0x148e0478522836b 0x5216ac5d305a9 0x23c14f41d183a2 0x26362e98ef6853f) (w 0x524c9c08f1565 0x1aac00a499d9752 0x17e047805e8d57 0x258a027c5d3009d)) (q (w 0x397400a4963811e 0x29e04780a6933f 0x4724d1c08f1c21 0x174c5d9408f811e) (w 0x88e1118014823b 0x52134c2690029 0x123c00a41418282 0x123e74c87be802b))))) (q (q (q (q (w 0x19d21d0c3a11c95 0x269634285d385da 0x1fdc6c785310aa1 0x256444345518cca) (w 0x26ce4838f1092b3 0x33c24dbc63b0f39 0xa6452049c1840e 0x2726291888e938f)) (q (w 0x197432d85ad0d41 0x145470d45ad8302 0x1c8444146a18ce2 0x156c6a649d5910a) (w 0x1df6033877c93bf 0x221c43e850110f5 0x27b6112862093cf 0x34ea4f7c50110e1))) (q (q (w 0x15224f8c5b5151a 0x2e1422e89f102fa 0x21943dd8909135a 0x21ac2dd850115a6) (w 0xf5a4f8c475097a 0x377443849fb95a2 0x2cfc4a949f193e2 0x206443484f310ca)) (q (w 0x131609184c510c6 0x254e57884550dad 0x117432d82e90ce9 0x2574674445d897a) (w 0x301c1cd83870aea 0x254c22e83d706b6 0x25445848761098a 0x192c1d786710de2)))) (q (q (q (w 0x30342c6886f0a36 0x13d44358acf0dd6 0x48c1f987fb097a 0x21c44f8886108ea) (w 0x1a3417e82d288bb 0x3a8c33d82a70542 0x27c4430845d0812 0x218c40c88690246)) (q (w 0x1cd217ec7fb08ea 0xbf617e845d8c76 0xbf4262c4750c25 0x254e0a98dec85fb) (w 0x47c3278b0b0fb5 0x134c277886b0dd6 0x37b24f8c2fd10ce 0x21ac375864f1616))) (q (q (w 0xbf443384ef09a6 0x2cc58c885e85fb 0xebc4f8869310c2 0x1ab217ec2fd0ff6) (w 0x2ac43849f181f6 0x1b8c4a5886f13fb 0xc143694a0390d6 0x21840a98a030606)) (q (w 0x37b40658b0b16ce 0x1fec435881910d2 0x18ec3c685e90356 0xbf443a8ae90c02) (w 0x11d45a8430588ea 0x281e17e88750ff6 0x18043ed80a71811 0x281c433830515d2)))))) (q (q (q (q (q (w 0x29e23a82fd10ea 0x21844e281531405 0x2c2c1da8b670dfa 0x11bc1bd843b014e) (w 0x281c43383051236 0x180457485e90356 0x18ec1d7878d1612 0x21a43fd82fd10ea)) (q (w 0x11d443588631032 0x3e47128b9a814f 0xdec1b2843b13b6 0x2c24349891b08de) (w 0x64c13342fd875e 0x252c5d088710f76 0x51c38a886b09de 0x165c72a426790ca))) (q (q (w 0x88415686d30da2 0x11ac1b18a590e66 0x219442f82fd04ce 0x21a419886f716b6) (w 0xa3c1d788631032 0x6ac32687810f3a 0x180431d878d0bd2 0x2154072847515d2)) (q (w 0x2c2c1da80a70922 0x38ec28b426790d6 0xbf635b867d1c4a 0x1d44342859b0c91) (w 0xbf617885f505fa 0x145c32482ff0155 0x1b1437d87010d62 0x1ccc29c82fd0456)))) (q (q (q (w 0x21a4235837b14b2 0x1e043ce88631032 0x6ac32586950c9a 0x180431d878d0bd2) (w 0x35423a8ae90542 0x207c42f42fd81a2 0x3c1468a886f10e2 0x11b427786e30872)) (q (w 0xbec5a3430590d6 0x11bc21d86ff0996 0x2184182837b05fa 0x2c2c42a83b504ce) (w 0x218c40c88690922 0x13d4053811910d6 0x17a40d583af1612 0x2ba4300863b0f1a))) (q (q (w 0x2b942fa426788ea 0x211217dc6010dc2 0x5341a08bab03fe 0x2ba414782671812) (w 0x12d2133c0a708ea 0x2c245b9843913e2 0x13bc2748ded075e 0x29c13388750fb6)) (q (w 0xbf40a387a885fb 0x29c435826710ea 0xbf64dc864c84cf 0x219c23a8ded121d) (w 0xc16053811104ce 0x3bc43a828f15d1 0x124c05a8395156e 0x30c68a8455088e))))) (q (q (q (q (w 0x11d4309890f097a 0x29c088826710ce 0x219a182c30506cb 0x12f41bdc267098a) (w 0xa3c544864688d7 0x124e23a83230682 0x158c2cd822114f1 0x21c4426893f0156)) (q (w 0xba418d85f5041a 0x218c40c88690682 0x12fc2f4828f0356 0x21d43008ae90986) (w 0x11d4430837b0926 0x1e341338867014e 0x19343c0863b0f3a 0x1bfc2268c5a841b))) (q (q (w 0xbb4357868d0e06 0x21c449f87770cea 0x217c431881910d2 0x2c2431d87350dce) (w 0x219c30983bd075e 0xa841bf847504ce 0x19d218dc62b054e 0x14620486ff00a2)) (q (w 0x4cc16785d700ed 0x13321bdc1bd05da 0x21bc1bd86b10e5e 0x21d402888711506) (w 0xa9c2ff86030c02 0x21a42f385e90542 0x29c08c88631032 0x1e043c686e710be)))) (q (q (q (w 0x1d8432586950c9a 0x2bdc30983bd0ce2 0x219c31d873508ea 0x18ac471405184ce) (w 0x1ccc4bd8ce886f7 0x192422688750a6e 0x1a343a986ff1c12 0x218c40c88690d5e)) (q (w 0x1e34133886708ea 0xc6c2e985bb0c76 0xdec32382a1054e 0xef4028855906fe) (w 0x83457b861307e6 0x11d431d86e70e6a 0xc1442f826710ce 0x1cd4091405188d6))) (q (q (w 0xdee5ca87ba841b 0x30606081291c91 0x3a92094c2610579 0xec42a8063011a) (w 0x2c2c06080f0811b 0x87429a406380c6 0x3c628e88528183 0x2f9a15ec14b1c55)) (q (w 0x11ae31d886d0ab6 0x21ac23585090435 0x109c210887104ce 0x2e841f9838d0862) (w 0x13bc15e8dbf1a4e 0x37b41ed421b90d6 0x52c10d84ae871b 0x37b415f421b89de))))))) (q (q (q (q (q (q (w 0x266c5658e0288d7 0x21846048742895f 0xc8c257865a898b 0x47c43044af829a) (w 0x13543ed886b095e 0x37b44f88d3e895f 0x18ec37384c5029a 0x21ac42f84af10ea)) (q (w 0x10e417e8b72895f 0x1f6c26a84af1a2a 0x1bc1c644af89e2 0x13165e88bea871b) (w 0x13bc26a82670a0d 0xf7c07d820a8997 0x21943dd81930e26 0x86c38a869309aa))) (q (q (w 0x132e26583f3075e 0x142c284c147095d 0x106442a84f104ce 0x143a28bc86b0996) (w 0x145c27882670a12 0x135410544cb8996 0x16f427384c48417 0x13c443584af028e)) (q (w 0x21ac09b832c895f 0x12bc10d87bb10ca 0x4dc0a3838c826f 0x12bc10d87bb10ca) (w 0x19b43168612826f 0xdfc0d58ea68437 0x238c2e0821b0b8a 0x86e31d876f05a6)))) (q (q (q (w 0x3052193c3270ee5 0x274c376438d982e 0x28ac25e8968895f 0x2f92262c6711bc6) (w 0x17c42fb884d03be 0x34021c0c6290702 0xc746f344e788fa 0x113c4c8431d83fe)) (q (w 0x9be4df83fd04de 0x147a060c5ff0181 0x1dc43dd444f82e2 0x21ac09b83a10ff6) (w 0x1c541c184d88a13 0x11dc23d83af1bc6 0xff443188691bd2 0x26ec09e44d98ae6))) (q (q (w 0x1a2c38d80710a82 0x35437f89db109e 0x2e6443a451781a2 0x145c22484bf06b6) (w 0x2cfc09183bd07e6 0x218c40c88691216 0x14e628e8c0310d6 0x168434d838d06b5)) (q (w 0xe3628e8c030bf2 0x185c2ac83510ebd 0x22242ff838d0bd2 0x26fc48a846d0872) (w 0x273429c87350e72 0xf5443585f90a3a 0xfd428b435189ea 0x21a44e68963167e))))) (q (q (q (q (w 0x261427a88631032 0x11344c84517875e 0x13d44e685171216 0x21b41d789851612) (w 0x217c26c887106a2 0x64c476886086a3 0x21ac4a583a102a6 0x1fec2778ded07aa)) (q (w 0x21c226cc85f026e 0x219c27784d90a12 0xd466f6885f06a2 0x1c41ec81c10b91) (w 0x1fec08082f71d92 0x1b6c4338951026e 0x198c280864b1456 0x218c40c88751bee))) (q (q (w 0x134c54e41c190be 0x31f433044d989de 0x222427684a3088a 0x1e542c685ff0d72) (w 0x136443383fd0e5a 0x21ac43881c10e32 0x11a406a8ded0ae6 0x18e42ac851d0bf2)) (q (w 0xd441ae836310da 0x1c2d2819e8383 0x8b44448799034e 0x300c2b4835b0882) (w 0x3b431c81b10382 0xd8c43685f90a3a 0x3b6435835106ba 0x1cca0cfc7570c91)))) (q (q (q (w 0xd820d8c43b08a6 0x165c11541c186fe 0x17a4127843d107e 0x2ba436387330bba) (w 0x70437c86fd0c02 0x21a44368ce90362 0x29c08c88631032 0x11d46f48613077a)) (q (w 0x1d2c48a826710ce 0x198c4e8864d0f02 0x94c156435190de 0x1d5c32480ab1d4e) (w 0xdfc0d586fd0daa 0x12fc3008ae90bd2 0x11d4431881910d2 0xab61de826710ce))) (q (q (w 0x21a47038601033d 0x1bcc324419f90c6 0xef437c8453089a 0x19346f489151372) (w 0x14dc23a863d0c26 0x29c08c886310d2 0xd862dd826710ce 0x184c3268915033d)) (q (w 0x11d42dd836110ea 0xd8613388670a6e 0x21bc15680e5092d 0x21944358537135a) (w 0x219c23a8de90c26 0xab6326891504ce 0xd94229831b0bd1 0x218c43486f909e6)))))) (q (q (q (q (q (w 0x193448a88650232 0x218433d8409077a 0x1eec24b81430926 0x21d40538de9081e) (w 0x219c4388613097a 0xc6e156847504ce 0x8543c383251119 0xdd420583270f76)) (q (w 0xab418d887506c2 0x219c05384751bd2 0x8243dd42ad84ce 0xc9e1ff88710637) (w 0x13cc43283618a02 0x37a4028800106cb 0x146133886708ea 0x219415689ad06a1))) (q (q (w 0x1440a187bb07fe 0x37a4053886b092e 0x146133886708ea 0xd541a782670929) (w 0xffc43242ad80a2 0x1eec26e8de91212 0x29c23a82ad0286 0x29e028826710ce)) (q (w 0x37a443283fd064d 0x99c433847509e6 0x29e0538305108a 0xab623a83611bd1) (w 0x4f437f80d5109d 0x19c25f840b08e2 0xfb443a87bb06ba 0xe8c387891107d2)))) (q (q (q (w 0x21a41b282ad10ca 0x21141da88631032 0x184c02880a710be 0xebc349864d1372) (w 0x219c23a8de907e6 0x284124405184ce 0x29e171812d04ba 0x19ca156c25b048d)) (q (w 0x27bc43343058c02 0x1e04326432790ca 0xd864e7812286a3 0x31c466281cf0a35) (w 0xd9614c8332839f 0x227a21ecc37075d 0x2a9a249c783155a 0x2bd44044495936e))) (q (q (w 0x6a41c04497828e 0xd041478df90bda 0x120c23c87e902a6 0x21ac451882d0a4a) (w 0x2da43f441a98006 0x2ba41c0c94d051e 0x21ac2fd85370352 0xc0418188950006)) (q (w 0x2d1c17484d51012 0x245432586cf097a 0x1e1433189d10c9a 0x6040bf817b1086) (w 0xc0e1c086468353 0xa3c1c0c0d7128d 0x120c3f481530682 0xbdc44a88810606))))) (q (q (q (q (w 0x210c26a88090602 0x21ac0c0817b02fe 0xc0e17481a90962 0x172426ccddd11a9) (w 0x19940a9850f07e6 0x135440445099456 0x1fa42848cbb0602 0x60423a84830c52)) (q (w 0x1904338817f02f6 0x3aec1c088808a13 0x5ec0bf8cbb0cde 0xe06174886b0302) (w 0xd041478d0109b1 0x6040bd817f1be2 0xa7468088d489b3 0x54c28187e914fe))) (q (q (w 0x1904284838109b2 0x12f442182e90606 0x5ec0bf85f91be2 0x6a4258886b0302) (w 0x12c475d83328607 0xe060c0817b02fe 0x383c5ef87470a31 0x163c426855d0b36)) (q (w 0x22546ee88d51a02 0x228c41685250702 0x5ec0bf85f91be2 0x1bc4258886b0302) (w 0x17cc326874b0c96 0x12f42fb86090c16 0x1c8a1c0c66313a2 0x1366451882d0aba)))) (q (q (q (w 0x23546ee893d1975 0xe04240862d09b2 0x274418185f30bee 0x210c32686630e96) (w 0x5fc2fc8df1097a 0x12c4435818102f6 0x280440441a98352 0x220411282f7124e)) (q (w 0x6ec79e8833105e 0x2ac2c7857905d2 0x14bc38e88d1075a 0x16ec421835706a6) (w 0x604331875d04d6 0xf5c1cd817f02f6 0x220217bc3590cca 0x161c6c681bb011e))) (q (q (w 0xd5c29782f70dae 0x6a4332853306b2 0x5fc0bd81810f0a 0x142a047c26b0bf6) (w 0xc0e23a84831786 0x1a5a047c08f0001 0x393c23c84810526 0x156c451882d127e)) (q (w 0x15743388a2b122a 0xc0a1c0c64d0e96 0xfcc5f343038cca 0xa743f481530a1a) (w 0x156c33283031a02 0x125c3f443038c76 0x340423a84830a16 0x1bc41818cbb1d76)))))))) (q (q (q (q (q (q (w 0x5fc0bd81810c96 0x17e46f8826b0cca 0x5fc0bd8843011e 0x393a047c1a90302) (w 0x28ac23c8481150e 0x1934338893f122a 0x189465d87851be2 0x23c43580030962)) (q (w 0x5ec42188a3105a 0x3812047c18102fe 0x5fc0bd8181010a 0x14cc29885d107e6) (w 0x21633889891162 0xf741ae87670001 0xf5c36b839b0b0e 0x14cc1ac83570a5e))) (q (q (w 0x17e445883f30cca 0x19c44c48085119a 0x14c42e884310352 0x23c46a82790a66) (w 0x25cc30940859e82 0xd944c3890a811f 0x26d425e808e8353 0x6040bd8085117e)) (q (w 0x2f54458408f82fe 0x14bc0f2839b0e92 0x262404288bf06ae 0x5ec0c0808f0ce2) (w 0x654458427991aa 0x1454580839b07fa 0xd4c46a827911a2 0x210c04288bf0cca)))) (q (q (q (w 0x23c331875d1be2 0xfcc0bf817b0302 0x28ac32189a2832b 0xe04273861313a2) (w 0x23442c786630ce2 0xd4c6f889731b8a 0x5fc0bd808f1086 0x23541fe88b10302)) (q (w 0x21445f83f314fe 0x12f417b800084f3 0x17e43c289730c26 0x23541fe88b104f2) (w 0x21445f83f314fe 0x6040bf817b011e 0x22fa17bc00310d6 0xbdc181c08512c6))) (q (q (w 0x9e613c886a85ef 0x65457486251d75 0xfcc53f808f1086 0x5ec0bf818112e6) (w 0x12c413c4085810a 0x32ec18180850bf2 0x5fc0bd818105ee 0x1a7a047c667010b)) (q (w 0x135468a4195851e 0x214560427989de 0x1744790843285ef 0xd5c1a9808f09e6) (w 0xc0e17b85330a62 0x287a1a9c71118d1 0x2140c0892b048a 0xd6614c867a848b))))) (q (q (q (q (w 0x5ec1c0c2d31975 0x86a1ebc18102fe 0x26d442183d70c8a 0x228c4168525097a) (w 0x235417b88bf1976 0x5ec0c0817f0606 0x5ec0c089728437 0xc0e30982f702fe)) (q (w 0x86e10d82f7117e 0x202458c81010f35 0x277411282e90646 0xc43580d7048a) (w 0x5fc10d809f1102 0x247a04fc17b0302 0xc4358b5b051e 0xbde10d866b043a))) (q (q (w 0x1fa4627829d0c41 0x2024335821d05ee 0x192c3678303098e 0x210c10d800310d6) (w 0x6040bf817b013e 0x383c2b18e0885ef 0x2ba407085970bd2 0x20b4292897311ba)) (q (w 0x210c27a886b1146 0x5ec04f818102fe 0x220431d879d0f1a 0xc17b824511aa) (w 0x14bc5ea43038436 0x27c18188d106ae 0x20b44c98ae88607 0x5fc421886b1146)))) (q (q (q (w 0x27c46e817b0302 0x86c00182f7048a 0xd5e46a83031162 0xa4c3188bdf1675) (w 0x268443588a3105a 0x5ec0c0817f1086 0x27c31d876f1822 0x22c41fe821b0006)) (q (w 0xd5c24488d50606 0x9c460088cc82f7 0x1e34367817b1c9e 0x91446e863b0c96) (w 0x14bc46a82f71102 0xc43580850a62 0x86c6ee809f0436 0x21427788be810b))) (q (q (w 0x23e4af8085811e 0x1ec204fc2fd08dd 0x374018802714d6 0xafc63840dd8152) (w 0x30c06e80db0002 0x11041ad40dd8152 0x105c2df851b15da 0x9c2ab84f314d6)) (q (w 0xeb4453417b810a 0x10f206ec0dd09e6 0x3741ae80c30872 0x5fe2fd866681bb) (w 0x13cc20b89a90882 0x21406e80a901c6 0x107c0db85708303 0x5ec51c8cfb0832)))))) (q (q (q (w 0x29ac279802d0302 0x2a40718027005e 0x258c448418181ba 0x11bc5168943036f) (w 0x110420a83af1612 0x105c1f984390186 0x37405480e309e6 0x21da10dc0850302)) (q (w 0x86a122c4930f06 0x5fe06e84f302fe 0x230c23e836108dd 0x81c4b68a2c8437) (w 0x1c2a17bc40d0002 0xb400282f70166 0x10e4061821b013e 0x105c1f9818114d6))) (w 0x2a40718027005e 0x27e0bf80dd09e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(1,1581239),(4,1026919682631073927),(6,15503646784),(7,1026919682631073939),(8,8633913992243559088167),(10,76170997645893153838243954),(15,8486502178589068279905),(18,8855473105352952692833),(20,1058451475145834560),(24,113812004331655),(27,65289410679054060817121415),(30,10552573540341210349670),(35,139101174456495),(39,127005874872384),(40,119309226369078),(41,7505387883296789250697935456788507),(42,869297544567668850),(44,503678055741797515926379177390889671024667),(45,292766415130648598),(47,4169432578455012253710),(49,4624946511013085029141205778276488),(54,292764215704494094),(58,1108009763550158962),(59,61484137663793642080681188393480577051),(60,124257096065138),(66,229),(69,1135041810835865715),(70,564568665895151981096003018889),(71,139103321661585),(79,126457998860439),(81,8191345264009692733580),(83,544750443698991235197847158899),(85,563013182924087356),(86,1085492866602918063),(89,16980123835),(96,1108000964906729523),(110,116012369764503),(111,12215058583),(112,14020088509202183315548),(116,9335065933273478987933),(117,1008911879311859776),(118,71031254910872693613445143),(120,9003069580891253350514),(124,284756435243629658348332335110),(126,106113073545240),(131,163425615864559321056148537350),(132,6936818041062914310258),(134,9298240005718076661856),(141,76473229087284363451900019),(142,76473413581726355199197299),(143,139102985396249),(145,193520556769360),(146,1139543212178546848),(148,864795044720591016),(153,32989308600346),(155,123707273224246),(156,10552573523844911292438),(160,1004408280489803840),(172,9113750042583657685167),(176,37480390175748646505087004),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,125359158263965),(183,14905419600110310195234),(184,15503966322),(185,95117554827398),(186,99515601338502),(189,609136322579948193176297332871),(192,123709219790999),(193,194621209362531),(196,1324087979945549830),(197,1324114368224616454),(200,932345737978658880),(201,927841588460568591),(202,9076622275986216919066),(207,511814922321581516404204933545584669294646),(208,8486322025257252274310),(209,188022998581318),(211,134702188298408),(212,436899745752383543),(214,1139543212312625357),(215,842273745968218226),(216,63228496027733),(218,1585393527704830032),(219,123158187868224),(220,139103322128538),(224,1612345298024800329),(225,8892344075503846113422),(227,1504264404861575185),(231,40878446617088799627378963224189780083),(232,1058448729051324530),(233,76473450479738993235148974),(234,8633918497494601515146),(235,1053944578930204810),(240,1108009767241400434),(241,6936818045460558168178),(242,1058470170803470504),(245,5111711971772808855189187672096916),(246,1135037413930401981),(250,15503990898),(261,123705595478091),(262,226505905602640),(263,1085469776858456122),(265,1504313882884825102),(268,70730646958599258543751206),(271,30226060373202688971038754),(273,9335133493863415980146),(277,11289668611578937106450),(278,1108009767442727026),(279,282270278373146871828672757766),(282,100617462112370),(284,102816485367922),(285,99517816004722),(287,102816619585650),(288,100617327632498),(289,1112491924042965106),(290,1135012671697158205),(291,837769598330101875),(292,819754100241612915),(293,287),(296,235859404849174),(298,1819518574713471015),(299,7584096335),(307,1013429225384730678),(308,8228072115122340020338),(311,68623768606604394096035633998395359266),(312,11437499272096421175334),(316,123709152518301),(317,1080966727188471920),(318,3408064),(320,450586),(321,2312474501003235275361558485893154),(335,435578046347548528560927475474117658091526),(337,247614909260764848597254815769),(342,851282596369686643),(343,70730646814484620961644594),(345,5132014196879569847026981633466503),(346,19261268081),(350,8412728729588001382545),(351,1171478),(352,596758434119240261596547211430),(361,532540),(362,74355800919350063542624371),(367,1396146123604959254),(380,1072090530842261318589156352029),(381,63140865385740396145014861833674653724),(382,343),(386,563013180843286553),(387,1080949680865435676),(397,1085467577498910736),(398,76472823101268960856080480),(399,8412584596254762442899),(400,1548353),(403,8855446074959027961910),(405,73752813929218680074698866),(406,5301813265),(409,175926223011896),(410,842266599142613106),(411,76171182126824892230271036),(412,1080969476168712304),(413,869297544567799922),(414,927847088636092480),(415,202324166189097),(418,6774587281134563385326454354542662),(422,14794739153262386675778),(424,371),(425,579425459811472525947106091105),(428,6510092343),(434,175926223011895),(435,12027736546106405347334),(440,122608969900166),(445,106115086336016),(448,864790096045735996),(449,1504253408134668358),(450,1026934528051200142),(452,76170997470230225832083610),(453,1139532765609566362),(454,9335137998015349686386),(456,76171182126832593576665146),(457,1026919682832212110),(460,15503515783),(462,9298244509318174744777),(463,135255433986217),(464,1026944424998019217),(466,864793395250806841),(467,1058470172145852531),(468,71031291808897980798419078),(471,428),(472,1035941176878358592),(475,68010268698597349083316377),(476,157234122645533),(477,9298240006267967611082),(479,2515288693821595278891962281033762),(482,9113718514638158160014),(483,7584153680),(484,111611974123661),(485,594278926894230729243063615630),(486,1008906382290452530),(487,8302034753246612160653),(488,1067475171235528726),(493,180238),(496,13356357008817132494946),(498,1139461838921539640),(501,193522435891229),(509,1139531657909903416),(512,5301780497),(514,117269494288329120636485649),(518,138553498501209),(520,56630218186766),(522,1085492868750647503),(523,999913480378310791),(525,9335137998015148204239),(526,56221839838157080735432850),(530,8633913992245169733767),(531,1026944424327389329),(532,1085492868750647441),(534,108207716328598165709701184),(535,1085497268072161425),(538,837753097937174585),(542,5503500310),(543,1522279351851835410),(544,14295916658),(546,14161174642),(547,116562393710707),(551,128658095980658),(552,1058448728514551943),(555,70730351729650729193914483),(557,108207716328594867174817850),(558,353),(562,1139543211977146575),(565,12215058575),(575,8523229028602338467990),(579,111834013960417611940257874),(582,8228072115123816439946),(583,864791193677406224),(586,563012083009683516),(589,307043588298061411508531429442),(592,1062978720179241074),(594,1107986125593714823),(599,96722330575308751107227744),(600,16577388658),(601,134704470073458),(608,139104664068210),(610,1139514067401842768),(612,794716),(613,1013409982253522998),(619,1139532765811146906),(621,139104395829363),(624,9335133493865563725938),(626,113259563843727),(627,62129319977016),(629,1139536064882999453),(630,1108019663919792242),(635,170428664832050),(636,188031051644983),(637,193520556802136),(638,193520556802128),(639,1108019663920054386),(640,62128917250127),(642,1414190210337841178),(653,15705333875),(654,129208120270962),(655,15705358563),(656,16577749175),(657,53332488609809),(659,29922832695026112912244742),(662,25233760344),(666,1108019662846050418),(669,1080969475899916345),(672,12619095225769453584454),(675,1099002567986659442),(676,134704402956403),(677,1135041810500321395),(680,69823694141348060060778662),(690,842271545871089778),(691,13282160193960348811304),(693,129205166981262),(695,1085497268005109960),(702,8191345276106266869906),(703,71031291772857638706036870),(715,14020088509751536082989),(718,134705409581170),(719,13429788193594314162220),(721,124808731189362),(722,1085496717980590253),(723,135804921471090),(725,188022394601527),(726,9335137989766931775669),(728,11807051246234491912304),(729,72544293987523164351414387),(730,1080994218401956012),(731,130307833176253),(732,1135039063399170220),(734,68917073752787109704630425),(735,999912930488664206),(736,202317723697256),(737,562982392370012182),(738,202317723697232),(739,202317723664464),(740,1657386792527921232),(741,134705409843314),(742,206715971371064),(745,175926223003693),(746,455612715245090992391564951686),(751,4280162587441778540566),(753,135806129430642),(754,8338874180054748971122),(755,206715166064696),(756,206715971502168),(757,134704335839346),(758,206715971502136),(759,135803847467122),(762,1711436585663037500),(763,1711436585662906428),(764,16577781874),(765,135805122560115),(766,134704335569011),(774,130305953980587),(775,9298176929482018971762),(776,15436898419),(777,6510313560),(778,1017928977057505394),(780,129205167079578),(781,14899667058),(782,436897547668373521),(783,138554908508213),(784,30790016974870),(785,842273746773524594),(787,3691397145),(791,1441220604597854263),(793,436897547735482390),(794,5906153527),(795,1139540462862499955),(797,413),(799,74355800923858062693179507),(803,7785349176),(804,113652309221987349571502152),(805,432),(806,420),(807,130307027738739),(808,1139543211977072800),(809,16443482301),(810,16980385965),(815,9335115471769533120691),(817,416),(820,68727195140188),(824,424),(826,21475369020),(827,1139535512979595432),(828,999899734335610977),(829,6510092344),(830,14351864145614343323654),(831,8486502186836680622214),(832,14499438098204019736582),(833,21475369001),(834,14315123789751604543522),(835,2312442301262406305528384630046738),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,32438948806682),(841,3514655),(842,3547451),(844,1139543211641249949),(845,139104060350578),(846,562982392370012174),(848,517973337956999210),(849,1810529),(853,581900735095092085852793266290),(854,213014),(855,14499591230488700059682),(857,1058448728514674830),(858,563012082338488349),(862,8296332496021207130562548075782162),(864,1819512526527094794),(865,3186995),(868,3383607),(869,8191291231262276444305),(871,3547447),(873,2028399433919380983149711151349784),(875,70730351792733013841379443),(876,999910180501217394),(877,3416379),(878,549711875815794733221132255274),(879,1059751029318375721667851149338),(880,1711436585595797564),(881,129207717437555),(882,11409866894),(885,1139540462862540915),(887,6973693518111768363158),(888,3547457),(890,2015439),(892,307039356319737415769300418588),(894,14942313105852063088706),(895,15052993570294320398402),(899,3318109),(900,74355800919345115539062899),(902,226506979418189),(904,8634008573885799587975),(905,157235464585233),(906,3514703),(907,1384593),(909,3187027),(910,9298240006267967496307),(912,517972787932479526),(914,827011653689239581708784320526),(915,846779544618819698),(920,1080944184179867760),(921,63779392733266),(923,4612203985717024194620),(925,1657386792259280913),(926,4362559517),(928,1053922586415644778),(929,1441220604597854264),(933,3449191),(934,10552546495649674813462),(935,126457797533901),(938,12282290311),(941,1414199006430904349),(942,3416427),(944,3481963),(945,10552618576337484054640),(949,307042983687456028022492430370),(950,202317723656272),(953,1139543209493766259),(954,1135039055345377392),(955,1585329197751664719),(956,842274297670066290),(957,842273745229897842),(958,999912930017943567),(959,3416435),(960,3449203),(963,819754099772031030),(964,76473413581726354863652979),(965,1098993770350174322),(967,522470889263661112),(968,1824012830639751234),(969,594282250333222840224126910603),(975,626468390451578603394167332978),(976,76171219020333936612565192),(977,32989308665882),(978,188024206442515),(979,43435675926542),(981,9335110974215340597362),(982,1139534962821079154),(983,123708951339123),(984,1053956124741918855),(987,68727060922472),(988,68917073748276913007493262),(995,810742502202146832),(999,1058472919582457970),(1003,684627416971264024),(1004,6936818045462168944774),(1008,1693417239149863009),(1016,999920076105867378),(1019,1026919683100868776),(1020,1058448728716075162),(1024,117578587792402862385053713),(1032,517972787932512298),(1034,12987642848257789526113),(1035,113648325283735773207461944),(1037,819735405792378934),(1041,864771402066083904),(1043,927821796849270862),(1045,1008886590141939808),(1049,6936818044912748806259),(1051,1441187618846343197),(1053,76473450479738993033724019),(1054,113647882516860699668856888),(1055,259998541189180248672323338274),(1059,1017936124017287282),(1060,581901642158387173051782447218),(1061,517946946456313882),(1063,15089733922307694616582),(1064,175930249584693),(1066,1026944424931295389),(1067,13429788193594314203180),(1068,131953946189936),(1069,9335133493863080435826),(1070,102816485294234),(1081,626470204098562424775260635251),(1084,129206576603271),(1092,1099007517198532722),(1102,916151800253308249208303517746),(1108,8191264180520675377174),(1109,76169226542244210798542962),(1116,8523413677836462268531),(1123,436899746691629073),(1131,68915708536074926610923634),(1132,842273747041992818),(1135,9076635854412849684595),(1137,532536),(1140,1017936123883069554),(1142,35738087563278),(1144,517946396431958042),(1145,13429788191944845393964),(1146,708169711669853796233432752182),(1147,196819561537603),(1148,35738154614798),(1149,17780452848009836217045239751548026898),(1150,56630755057686),(1151,58830449360938),(1152,3383583),(1153,2629919),(1154,770184260119650354),(1155,1035951067181686880),(1157,23623114844),(1158,1080987066072694873),(1159,999883786181869590),(1161,1745010702),(1162,3449209),(1163,8892393607395178717240),(1164,1139531664151781490),(1165,5906153494),(1166,6899902032168378056819),(1167,170428060852274),(1168,522470888995160120),(1169,1035941726299537547),(1170,74055119180125625220595827),(1171,63779392602162),(1172,950343094393421938),(1174,8302034746649206849688),(1175,999910178286616691),(1176,436897547735482382),(1177,9298023790046486437952),(1178,1080990368231456839),(1179,3481959),(1180,113261912653850),(1181,1004403334164324502),(1182,4362567736),(1183,63779258556504),(1184,129207381934287),(1186,1013430876330533009),(1188,1396179110363332663),(1190,63777580441625),(1191,1026937277300465809),(1192,3547423),(1193,1013416031245574167),(1194,1010265462141132823407404638274),(1195,13892722831),(1196,8855301948774091194429),(1197,1581201),(1198,574474002033427427185128947894),(1200,139100771664029),(1201,794704),(1202,544749838977813500052443857011),(1203,1855545175393828929),(1205,37783174906860530037088278),(1206,68727060914256),(1207,1711436585125765173),(1208,1441280536505401450),(1209,1008905284121591897),(1210,2629947),(1211,725165861937872960),(1212,995401079087431744),(1214,1026944424863858842),(1215,1044962122311065775),(1216,1139543212648317130),(1217,8670996659617236730030),(1218,3514721),(1220,3481935),(1221,9076856557181527548018),(1222,1103484175300837491),(1223,131954281717904),(1224,1540287703315791951),(1226,1008927823102967904),(1227,1134987379708313724),(1228,1026944424931369167),(1230,76473192193796215496368242),(1231,74357608916459112495104114),(1234,960738188240665844812469305378),(1235,139102114128026),(1236,1026944424327389391),(1237,8301989711202151415872),(1239,1000285777286429109445917474850),(1240,34759864256161974921388054),(1241,911193390413318028064933290001),(1243,381),(1244,3449175),(1246,1040432131183337622),(1247,3383639),(1248,9334921798841600958624),(1249,1139532765072941213),(1251,4612203982966432915485),(1252,7600923302829278887953),(1253,139103523545288),(1254,123157516853302),(1256,3416445),(1257,1008911881861857337),(1258,70730646787462470421659686),(1259,138551418585212),(1260,9298240006262598221958),(1261,14315123807345938333762),(1263,13208386732862775025702),(1264,129207784300683),(1265,102816284008587),(1266,9731956871),(1267,8855446074959296397370),(1268,1139516821147631770),(1269,13892706439),(1270,517946396499173398),(1273,16510623951),(1274,3383631),(1275,9076879075184429359239),(1276,10552240255271918862353),(1277,999920078119583859),(1278,72542264354733763280207926),(1279,15503532199),(1282,1058449279075868826),(1284,8191286724913870004363),(1285,1040432130981970062),(1287,74357793383910845847879815),(1288,8486340029205837258813),(1290,842269348726947979),(1291,19194405007),(1292,1612350795918393382),(1293,896312544523829383),(1294,8634112177563386011744),(1296,1035930179346415643),(1299,129207784521915),(1300,9076640358562769608851),(1301,3481969),(1302,131956428636249),(1303,9298244509318241714380),(1305,188022998482966),(1306,9335151511563212128465),(1307,7084234351721439084601),(1308,8523395675534191083655),(1310,136129065544266653944101778672672598777862),(1311,8634076141075893010570),(1313,126456051843095),(1314,102816753819802),(1315,8855270421928506237040),(1316,2028471242300489109506482273075206),(1319,8892195433624250974272),(1320,1630414672786972770),(1321,828762947891413043),(1322,122060556288147),(1324,1666400589322010674),(1325,8633913992245169733770),(1326,80273879416966),(1328,8855365002463449587776),(1331,6936818045460759527558),(1333,129206509420686),(1334,129207784038539),(1336,1139543212648317098),(1341,1540287703919747094),(1342,8264979077780931534899),(1345,1139544862318485724),(1346,9335079444071958790344),(1347,61147023387107937189737785650267496482),(1349,999920077649698963),(1351,788221204657979531),(1352,11585073225236054728730),(1353,12618608887593540714578),(1355,8892330556458223648903),(1356,562985691509047338),(1359,1135020363647705166),(1360,9113718516837114306720),(1361,1085491220020134095),(1365,125359426871496),(1367,564567458592767445992035500180),(1370,864795044787683484),(1373,1693422187086020633),(1374,8634112159971199967296),(1376,2015457),(1378,1085492869623087313),(1381,1013431976714641568),(1385,1585329197751664657),(1388,9335133469124001595504),(1389,1040454121818611890),(1390,139104597319868),(1391,122059885224090),(1392,19193348121),(1393,157235464822801),(1396,68727194976312),(1400,8634076146573720010956),(1401,30790016974862),(1405,72543851211628798608523421),(1410,869298094524833945),(1412,3514711),(1413,1026944424662892697),(1414,27649384473),(1420,157234122432534),(1422,96218677321870),(1423,12282306727),(1424,139103993348301),(1425,8389140539),(1433,30790016974874),(1434,226506979467344),(1437,13577312604388730871887),(1438,48383209693210),(1439,193520556695625),(1440,4169401058206027431950),(1442,8634112156672665083962),(1443,68727195009084),(1444,563013732679901244),(1448,68725987016733),(1449,927847088569040953),(1450,869297544567718041),(1451,8523400165387373060246),(1452,1107986124989735047),(1453,869297544769020057),(1454,999912930286379079),(1456,106115020071065),(1457,999913480378728583),(1459,8389140509),(1461,19193585690),(1462,1067476821644869837),(1463,1612350795918622790),(1464,129758144512187),(1465,22951903257),(1468,127005942538390),(1469,47153419983083874948702223),(1470,9076838540037728886919),(1471,1058467972317143179),(1474,9335151511563212128460),(1476,886441239347312065718925451362),(1480,2028448958170856148560897942634506),(1486,1040432681274515591),(1491,12507189738243388162054),(1493,7121294492848293650486),(1495,19194306586),(1496,63779258556513),(1499,12322888965331215327246),(1500,175930249584699),(1502,8523395674984099995783),(1503,111833829659598514507636786),(1507,56831271429371022594806211699009929250),(1508,188030649040966),(1511,4169319980766807113745),(1513,1139540462862180509),(1514,9298240006267967496396),(1515,235851150409750),(1516,13208386732862775025743),(1517,1080990919330357414),(1518,103366643761299),(1520,15503966391),(1521,157235464552465),(1524,106115221422141),(1526,544755278406032920444406988938),(1527,122060556288027),(1528,19194404919),(1529,13356005721448724906026),(1531,1139543212648267957),(1534,1053957225595887754),(1535,139104597278893),(1537,132506923581645),(1540,105565331324985),(1543,1630361895557636173),(1545,13651108577435986632754),(1547,132506990485703),(1548,12619077197076688879623),(1553,96218677100583),(1554,1108012517094400166),(1556,139100771729565),(1557,138554908508349),(1561,1581229),(1562,1085497267132694729),(1565,12550774955),(1568,72543851211627149206864016),(1569,1080994218401956011),(1571,8486367008470524755982),(1573,1135012671898673308),(1576,98416425255046),(1577,1134986279256711183),(1580,7600923335263932358715),(1582,11806844054258856869947),(1583,8523395675534191575241),(1585,1612345298024587305),(1586,1139516821147631786),(1587,19193585678),(1588,1035949972367917153),(1589,1040432681274695830),(1592,788210208669253766),(1594,139103322112160),(1595,8302034751047320739985),(1597,1396172513025007638),(1599,999912930018443339),(1601,8634076138875594662035),(1603,1022423230030520473),(1604,103366643785875),(1609,76171219020329538498928782),(1610,7084369463003828338710),(1611,6973707030560253272199),(1613,1058470169796796589),(1614,134697758548056),(1616,15772115115),(1617,927843788289327131),(1618,1080966175620202523),(1619,8855477611154288009385),(1622,76170739355420934056247410),(1623,1026926829993582727),(1625,837768498281513018),(1626,842269349062525062),(1627,76473450479740094021795985),(1629,864790096045736000),(1631,9076622340865188372615),(1632,999910180568653971),(1634,9076838540037661704326),(1635,8670969616577519345837),(1638,175929444278332),(1639,102816753819818),(1640,6862977020473640075402),(1641,1139539913509036205),(1642,102816082665626),(1643,824254950485975175),(1644,9076631350813624942742),(1648,199018785882147),(1650,20605305834445075151186452002658992134),(1651,1053944578527314058),(1652,8634112154473641828406),(1657,1139513522210095274),(1658,1058470170803527855),(1661,9113745542284175786150),(1663,1139543212648104124),(1664,62129319903288),(1667,1585329197751697487),(1668,202317723697255),(1670,1139543212648169641),(1671,72846193360510996046348500),(1672,1139544862318485692),(1673,139104060121269),(1677,114852565067384285721010205),(1678,139104060145757),(1679,129206576603278),(1680,1058469621383159953),(1681,85772107980828),(1682,102264782659642),(1684,131957033410728),(1685,15033630809),(1686,564568062428483459448483029142),(1690,1103511113872875695),(1692,8855364996965891448886),(1694,1630361895557537869),(1695,1026944420837302426),(1696,11409866767),(1699,102265051635847),(1702,13208386729564038815782),(1703,1058471270650429582),(1704,9298086833846011830353),(1705,7600761199081552486428),(1706,130305752514731),(1707,1612345298024603689),(1709,9076879075184429301926),(1711,1135033558256984169),(1712,8523413688831578546310),(1713,114363102445710),(1714,1765440743427858438),(1717,8892357587952868196564),(1718,1058467972115931278),(1721,8412526041763293757582),(1722,1026926829993582734),(1723,1974445),(1724,157785422086166),(1725,7600878256385228685326),(1726,123709823729818),(1729,139104060448956),(1731,463924093234888721),(1735,124806650757288),(1736,8855477611151603654824),(1737,8412557571359201657000),(1738,1026919682631073959),(1741,9298240006267967332527),(1742,8486515703133456908449),(1744,129206710821018),(1748,8412557571358597644445),(1749,788223404419457159),(1752,8228090131172130373779),(1755,1135039063265132714),(1756,247604330274300416515931127814),(1761,1612350795918622758),(1764,11437499272096421175318),(1765,1022419932166848682),(1766,1139513522210095258),(1767,810742502202212376),(1769,8228072111824878903446),(1770,846779546028318867),(1771,1026919682631098536),(1772,927840490828922958),(1773,9076626847213997572243),(1774,1974465),(1777,6510313552),(1778,6510313497),(1779,1008905284121591904),(1780,6510280784),(1781,102264782405655),(1782,12215058455),(1784,1035926881885814886),(1786,102266795671575),(1789,1288061932712206361),(1792,532535),(1794,1504258905759932430),(1795,122408351372412926619615298),(1796,123315045737123898500644930),(1797,74355800923858063028699251),(1798,1108017465232474278),(1799,15089887043596923011106),(1802,1058460275534323857),(1803,999913480378695695),(1806,1058467972988395667),(1810,14351864159359312551942),(1811,1085496717913743495),(1812,563012083009732650),(1817,126458938384589),(1818,74659582089924692397269145),(1819,14351864157160289263626),(1822,123709823844560),(1824,68917073752787110309036239),(1825,1414163272303001629),(1826,139102986346675),(1827,123709823795354),(1831,1693417239149862968),(1833,117581244339748101895807014),(1836,10552240250873872351254),(1837,53330676514872),(1839,8412584595705744941216),(1851,819740898450939932),(1854,76169411027718040785748122),(1856,8892357567059663937711),(1857,195614475623089175148057739279),(1858,8670811983992216232071),(1862,100065759207481),(1864,1058448728514699406),(1865,1085492866602918033),(1869,9076626847211648532614),(1870,68916999794653686249390248),(1871,1080987069696835665),(1875,20771215915288153484462613428554760226),(1878,1139543212647948381),(1882,1612345298024783910),(1884,21475369016),(1885,6715425585332478287929),(1888,1080962878159519856),(1889,53330676506653),(1891,125356406562984),(1892,157234122432526),(1894,9335151511563211907253),(1898,8228076619823156764810),(1900,563012083009724495),(1901,76471642491624498616574016),(1904,10552465453950153457742),(1906,1135012667066310720),(1910,71032878246906568029356166),(1912,1040455772025577647),(1916,129205234262170),(1917,1974441),(1919,265743168031834141),(1920,123160268374094),(1922,8892357587953001930905),(1923,8670987639219748421766),(1924,132504036573200),(1926,8855139796093801996316),(1927,1085492869623161041),(1930,8892357563210836279438),(1934,869297543762387097),(1936,1974417),(1938,157234122432537),(1940,8855274888140710928435),(1944,67706967192906584519057504),(1950,1040445325121503367),(1953,1581225),(1954,842273747645841542),(1955,123157785288762),(1956,1657454962584379457),(1958,1139543212648308924),(1961,113810863341703),(1962,15052993577442018426946),(1964,16108036305),(1966,68725986951197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da0bfc4231eb1 0x33ec1c7817f0b9e 0x105c2df809f02f6 0xbc53584f3005a) (w 0x37405480e3004e 0x1804206402d8302 0xd6a017c5ed0bce 0x2144be409f810a)) (q (w 0x38e0428aa081bb 0x26a20bdc0851395 0x214562417f810a 0x86e0428b0a8303) (w 0x22007c085001d 0x2140b64009810a 0xbde04284ea82db 0xe12181c0850789))) (q (q (w 0x2143fb4357810a 0xd860428a8486b7 0x109a1c2c085195d 0x21468743c5810a) (w 0xf76042899887af 0x35d220ac0850829 0x2146c94417810a 0x108e0428e348833)) (q (w 0x375a213c085196d 0x2146564433810a 0x12060428e9c88f3 0x3a4a249c08511ad) (w 0x2145554497810a 0x13ae042885489b3 0x10a2281c0851e29 0x2146b94429810a)))) (q (q (q (w 0x145e0428da88a13 0x34fa28cc0851e09 0x2147634525810a 0x14c60428aae8a5f) (w 0x106a299c085129d 0x214787441b810a 0x155e0428d948a73 0x3a022aec0850f3d)) (q (w 0x2144924563810a 0x46e042811a8ae3 0x34b22dfc0851ad5 0x21405645d1810a) (w 0x175e0428d4e815b 0x39022f8c0850f71 0x21418f45f3810a 0x16f604285bc863f))) (q (q (w 0x260a301c0851339 0x21472f4609810a 0x185e04286aa8c17 0xaca1d0c0850741) (w 0x2141c942b3810a 0x49604281248727 0x23200ac0850029 0x214031408d810a)) (q (w 0xaf604282bc80c7 0xb7a042c0850719 0xc741a042df819a 0x7fc798431d83f2) (w 0x379a1c6c1f90682 0x270453e462b83f2 0x88e00188670446 0x383215fc2bf03ed))))) (q (q (q (q (w 0x231468488c10bf2 0xafc0dd85770a26 0x88c464810d1576 0x1dbc3ae8275030a) (w 0x198c1e689150d1e 0x1f94064864d0c76 0xc46188670572 0x88e0d9862b051e)) (q (w 0x170215cc38d1009 0xb1c7148d090506 0x13b42ff85971692 0x18ec3ce896f0ede) (w 0x15dc1668b6a8507 0x22f441482830a26 0x198c3ae83af0d26 0x21f408688671192))) (q (q (w 0x23140018223063a 0x342446042839186 0x1d6c15c42bf8bf2 0x1a5446482830573) (w 0x18ec3b782bf0c96 0x88c18e887d021a 0x87415c4283918a 0x1a54464887d0506)) (q (w 0xa0e111831d0c96 0x7c42bb85131ab5 0x379c460833b0376 0x23140ff81f91a12) (w 0x43415f82830573 0x198c3ae863b0ede 0x230c4628223063a 0xa0c5f480aa8507)))) (q (q (q (w 0x2314111831d1192 0x3422111c2071186 0x18ec3b788c1021a 0xa0e10380b3118a) (w 0x153a15cc5f90571 0x10f41ae895d0cca 0x319c021806b01f2 0xae428d80d716d6)) (q (w 0x15641f9837f080e 0x17044b687c31d3e 0x1a4c3b7875d040a 0x20a41d7863b0cc6) (w 0x23140018867117a 0x43446482831186 0x1bc392410d840e 0x432141c8ad0f86))) (q (q (w 0x61416f4047808e 0xd5c1d6810d94b6 0x5243f2874d115a 0x4040338805028a) (w 0xf6c349868f01f6 0x35c1d7864d0d5a 0x11c43e800310ce 0x2e9c21f40478446)) (q (w 0x23f421e844b0136 0x1ab4021807306c6 0x274c48f409b87b6 0x88e32984b88293) (w 0x4b215cc0d70879 0x3ae2096c16d0216 0x17bc33342bf8532 0xc7627784d31c8e)))))) (q (q (q (q (q (w 0x68a1c6c74b0c99 0xae20d1c3470686 0x178215cc3470686 0x12c4560435186a2) (w 0x101e15c8863079b 0x68a21fc2030865 0x101c0d1c8a105fa 0x112e1778e42880f)) (q (w 0x11b22a7c6f11d71 0x2c243a588f70c52 0xd0c1d787330c9a 0x229420383470692) (w 0xae45f088628687 0x68e0d184ef0686 0x27841d4811302c9 0x35546d542b9832e))) (q (q (w 0x17f422386571882 0x13bc26981b9096e 0xd7431a4343800e 0x19c42e8392868f) (w 0x15cc55e88fe8693 0x4ec48183328727 0x4f44818eb88753 0x15de13d8886880f)) (q (w 0x8322e0c6ef05c1 0x45a106c3df13ea 0x297208bc4b714aa 0x66c30843df80ce) (w 0x18a63598c7119ea 0x1422315ce450491 0x7347488cd510ba 0x18e6591887c8c5b)))) (q (q (q (w 0x18bc44346419192 0x1916477889b10e2 0x157c29e83790bd1 0x157e306863686f3) (w 0x5600a84c11111 0x5740b18eb51061 0x21f4080832c82c7 0x13cc45687c3100a)) (q (w 0x334c6db466b89de 0x13fc0f081a7038a 0x27846ad8165088a 0x596332851d13ee) (w 0x237a27fc47d0245 0x258c335466d8cca 0x13bc2798e9f0cdf 0x245c0f485508ce7))) (q (q (w 0x31ac4de828f0562 0x1eec0cc800d16ae 0x435680c301ae 0x6560ca893c8aa3) (w 0x1eec00187bf05de 0x15443e48363167a 0x354c1ff87bd0202 0x199423e866f07e6)) (q (w 0x1546339866b09e6 0x242a0cac6650329 0x1a4c4c28ec9147a 0xc4478c590dbe) (w 0x35c06a80d110ca 0x209445786650186 0x13cc651880310f6 0x328c20586ad0346))))) (q (q (q (q (w 0x19ac27985510f82 0x223c62c86de8817 0x30c06b88650006 0x102c0918633130a) (w 0x154443d8ca308fa 0x102e33584f30cca 0x37aa2a8c1fd0f8d 0x27e40378be31d92)) (q (w 0x92c20584f31dc2 0x1ed41258f248cd7 0x102c33587b30f7a 0xbbc08081948497) (w 0x19ae0d18b90832b 0x28e26f83250145 0x18b2337cddb1c15 0x319c5b5806701f6))) (q (q (w 0x2420c8cf28d2f 0x1aae48588c48d3f 0x226a358c4bd09a6 0x17e44c546b7840a) (w 0x44c00183388d73 0x3ec140410b8216 0xe82085c10b10e2 0x9ec0ea43a189de)) (q (w 0x68c400840483ab 0x1b1606b890e880b 0x231406b810b121d 0x329435646c7945a) (w 0x1b1c06b84d50da3 0x1b1e222810b096a 0x19140d4838b12b1 0x1cfc37888711136)))) (q (q (q (w 0x26dc2fb41a99216 0x226c29a82f10bfe 0x111400182410962 0x1b1c43845f791de) (w 0x17de2fb88868d8f 0x134c4628a2d0c25 0x42c25a84bd0bee 0x18622fbc4450d8e)) (q (w 0x17dc00386c78aca 0x236ac00b0216 0x113c2f241098212 0x17dc00385650daa) (w 0x113e005810b088a 0xe6c2c188ff11cd 0x144c0dd86530972 0x179419a87270a6a))) (q (q (w 0x42c00580070aca 0x17de2278665088a 0x194e25e84ef0d55 0x1a12355c1fb1d3d) (w 0x339433e863d0c3e 0xd541da81bf037a 0xecc2bd85751832 0x1c54048800b0736)) (q (w 0x19c43b083af1612 0x194c25c43b58346 0x17a432381ab076a 0x234c41c88e7145a) (w 0x221c27788b70216 0x14d42ff85130bee 0x78431d878d0e6a 0x113c27984450cca))))))) (q (q (q (q (q (q (w 0xa3c14288708357 0x29ec32386350186 0xebc58488c5145a 0x238449a8543030a) (w 0x19c449b81ab0a3a 0x78429a85130bfe 0x13cc45b8665088a 0x203a0d5c44f09de)) (q (w 0x14ec58c8001190e 0x189c31086930fde 0xed643880d7075e 0xd7c14d87590acd) (w 0x11c42e685e91c1e 0x3b04584878d03b2 0x9dc0c786cd0d92 0x33142ff81850002))) (q (q (w 0x23f447083b50656 0x8ec43880d7145a 0x1c0d5821d0482 0x13bc33288d31072) (w 0x221c22784f3116e 0x81412541ab8bee 0x203c5a888ee8477 0x13bc4628b5b0166)) (q (w 0xab4582823a8483 0xa743f780010482 0x9ac0d5828f0a76 0x87431084ef145a) (w 0xf646f4424181ae 0xf6c486832b9236 0xd7e46287ef0196 0x12f4030814312c9)))) (q (q (q (w 0x258c309880f1d3e 0x374c7608a2d032a 0x226c443835f0002 0x21c40018f450466) (w 0x13bc45b88c50482 0x2c62881ab09e6 0x32943d14061800e 0x656001888712b2)) (q (w 0x137429881fb148d 0x3144050814303d6 0x8cc00180070016 0x7ae057810b0716) (w 0x38142ea81471d3d 0xebc49e8715051e 0x33421dac8b711c2 0x2840bb83b50332))) (q (q (w 0x226c003800b18a2 0x24140fb43b58006 0x1bc1da8ec1031a 0xbc40f587cd09ca) (w 0x42c0ca838b11de 0x22dc44380af043a 0x4001889b0466 0x231425e88c683d7)) (q (w 0x1a7447781b9096a 0x221c4078ca500de 0x23e2119c7cd116e 0x226c06b806f05e2) (w 0x8cc1c5814511de 0x42c00387cd0baa 0x8ce43888b7110e 0x50c1dac5c3101d))))) (q (q (q (q (w 0xec09683b48287 0x28410e814301de 0xee003800b18a2 0x12f4298814f0351) (w 0x23c56f84b5118a 0x8cc06b803b11de 0x3144050821d0216 0x221c05780070016)) (q (w 0x9640bc82ad10e2 0xee0f581ab048e 0x13ea077c1b91189 0x1d8a0a1c8c5121a) (w 0x12d425e814309aa 0x18ec1d787350d26 0x18401d80af0216 0x17ec63480ee8287))) (q (q (w 0x198c3bf821d113a 0x6ac00386671b42 0x2562077c10b015e 0x1b120d4c38b1d9a) (w 0xed426a88c5145a 0x21c406b84b5110e 0x14ec1d441eb97c2 0x3b340d48ca51136)) (q (w 0x35c0f588ef0716 0x3bc5f08871048e 0x50c6d08061043a 0x3be0d580af0216) (w 0x50e0fc81ff1d81 0x6a607782370002 0x49c19781b902b5 0x1fc03687ef0a62)))) (q (q (q (w 0x20cc58e81b300ce 0x49e760889b10e2 0x9e44628a2d0f1d 0x12f40d589c7101e) (w 0x6ac3ba82991516 0x49c16b865911de 0x21c454580a1043a 0x8f46d085b3046e)) (q (w 0x42c0d5806115be 0x226c003800b18a2 0x28605780ef0352 0x3bc05081e71ba9) (w 0x17cc51640a18002 0x110c25185ab08ea 0x752093c4f30872 0x23120d4c00b047a))) (q (q (w 0x1c19c84d5004a 0x296a0eac00309e6 0x4778819907ce 0x12d400581a903aa) (w 0x368428d84f30976 0x23820eac1ab0216 0x128c1ab41eb8aa6 0x6141c781ea8467)) (q (w 0x178413b83ef0a2a 0x10f43bf868f06ba 0x13cc06b86630c9a 0x175c28d88e70872) (w 0xd420f5c1ab0216 0x21c45f088e10a2a 0x239c21c84f303d6 0x27c0d5810b0bae)))))) (q (q (q (q (q (w 0xb4a0f5c4430746 0x226c4708811058e 0x13cc0018be10aee 0x6ac08585d711ce) (w 0xab603381eb0736 0x1cd44628a2d0245 0xfbc4df83f302fe 0x20444708369024e)) (q (w 0x89444382e70376 0x27c0f582ad10e2 0x110c279839b0746 0x19c2eb88e7015e) (w 0x8cc25b81ab0216 0x49e08584f300ce 0x1dfc09e80770ee9 0x1ccc19c86930ec2))) (q (q (w 0x14541d786710cc6 0x203a03bc8e10006 0xeac1dd84df11da 0x184403b88e71c3a) (w 0x26f413d85771136 0x10e427981ab0006 0x1de09380a9015e 0x21c406b812707b5)) (q (w 0x198a03bc00100ee 0x641ed41278db6 0x3894326868f04ee 0x20e414a82910d0a) (w 0x68c443889b11a6 0x239c0de822513da 0xb4416788871b42 0x6ac11280c3024e)))) (q (q (q (w 0xe2c477889b05e2 0x221c279810b00ee 0x326064896a824f 0x6ac077825f048d) (w 0x1fbc14b80c883d7 0x226c09380b1016a 0x9ac0f588870356 0x42c03b838b11de)) (q (w 0x2ec0a140c989e6 0x7ac03b810b0162 0x2c600080c904d6 0x2ee058826b01bd) (w 0x2ec58281ff063d 0x2ee0648001051e 0x32651687750b99 0x2c406180bb13d9))) (q (q (w 0x12d2058c8870356 0x240447787350d62 0x13cc06b8b6b0b86 0x32944078887044a) (w 0x6ac08580770162 0x2c40ea88708163 0x7fc0d340b180ee 0x2d1a05dc1f90142)) (q (w 0x1dc54582e9097a 0x27a447781ab09e6 0x2c408580bb05c6 0x2ec49e889a8177) (w 0x6a417182e90a76 0x2c408580771b42 0x11842a440bb8176 0x6ac05d80a1046e))))) (q (q (q (q (w 0x1dc27980b11516 0x90451f40778002 0x1dc0578001140a 0x42c0058a6710e2) (w 0x28608582e3000e 0x39f2058c10b0c31 0x2ee0be830b062a 0x3b0418483110b61)) (q (w 0x1b9c0508ad90176 0x1f3205dc10b0c76 0x22dc5f180010402 0x2ec06b83af0d26) (w 0x1dc05881a910e2 0xd243e640b18216 0x22dc00083db00de 0x3d1416b887101ae))) (q (q (w 0x2c00380a10162 0x2bea050c0770216 0x6541c5854b0116 0x7ac030803b06be) (w 0x87405780ef04be 0x28403b88b70216 0x120c47e403b8356 0x32c03b88b711c2)) (q (w 0x1492030cbe10fde 0x2840858339028e 0x234031408b8006 0x186045806080c7) (w 0x4ac03183cf17d9 0x2c05a814709aa 0x112c0a9889a80c7 0x1a9426986db01ba)))) (q (q (q (w 0x203c1da8b1911de 0x18c05484b48117 0x221c085808b09aa 0x1bc03640638142) (w 0x5340a5889b0f9a 0x21c411288b70a4a 0x35c03187ef0da2 0x42c0308871044a)) (q (w 0x6ac050888700ee 0x18e1af88b680c3 0xfd41b183831bc5 0x1a2c35f8f550316) (w 0x414039832b0d12 0xebc38a86ad07b6 0x9dc0d2806d8346 0x1934310868f0117))) (q (q (w 0x22dc46988390122 0x89403b8061118a 0x35c0d580a1110e 0x44de8024811b) (w 0x18c046887101b2 0x1dc0038061118a 0x1ac41fd40618076 0x226c1478a2d0192)) (q (w 0xec00580031daa 0x1dc03084ef00c6 0x6ac31d878d0e6a 0x35c0458dc88017) (w 0x1a3c0058871044a 0x18427788c50c9a 0x22dc46988390122 0x6ac050888700ee)))))))) (q (q (q (q (q (q (q (w 0x16f424884ea8017 0x142c271817e8077 0xee0a3803b0a1e 0x2030c0c30d59) (w 0x68c3c840638c5a 0x2360d186888117 0x1be2048c1a30d15 0x68c1a640b18346)) (q (w 0x3260d186fc8177 0x1bfa06fc1a313b5 0x68c33e40ef8346 0x49e0d186808217) (w 0x2f1a095c1a30d79 0x68c42741438346 0x69e0d1883e832b 0x38220d4c1a31c0d))) (q (q (w 0x68c71b41ab8346 0x7ae0d18e2483ab 0x8ba083c1a3020d 0x68c74142018346) (w 0x8ce0d1849a845f 0x23ea120c1a319c9 0x68c10f42478346 0x97e0d18f54843f)) (q (w 0xa8a13dc1a305f1 0x68c4aa42918346 0xa5e0d18a86852b 0x200214fc1a3053d) (w 0x68c75342a38346 0xbe60d182fa855b 0x26a137c1a304dd 0x32d4000409b8346)))) (q (q (q (w 0xbee04087308347 0x30632380c10c41 0x2b2a185c0031755 0x13cc6b6431589de) (w 0xce627883b6863f 0x23d21a4c00312a5 0x13c42de434d8006 0xd7e2fc899e86a3)) (q (w 0x3ae21c7c625141d 0x67438443a9851e 0x404099419d8c4a 0x21dc4258860876b) (w 0x15345478356876f 0x14040867f1412 0x20637a84f3075a 0xeb606b8d7916d5))) (q (q (w 0x21bc44c862f1109 0x35c1ed43cf91d6 0x206040800087cf 0x2042798e1d1e0d) (w 0x13cc52a808102d6 0x236c12388ea889f 0x35c47e44619082 0x13cc28088ba8907)) (q (w 0x124627788c9081a 0x1cd409182091aa1 0x13bc464840d0002 0x18ec279849111de) (w 0x126e70088748923 0x3532251c10b01bd 0x78c144438d871a 0x78e11f84b10ef2))))) (q (q (q (q (w 0x361a0e5c1cb0001 0x314c20844dd81ae 0x372044c3ff0112 0x143a071c0e30606) (w 0xc0e278850b07ba 0x18841d785d917ad 0x33614e80cd129a 0x10461bb83bd1491)) (q (w 0xa642e685d904e5 0xcae19583da84e7 0x225c44d81c70f7d 0x13ae0dd86e489c7) (w 0x238c17f82a70d09 0x18ec373885105a6 0x14c614788e289e3 0x391a223cc41088d))) (q (q (w 0x9141694543942e 0x2b742a184d50a93 0x14c464b8285131a 0x111c32589510006) (w 0x20c1e68027032e 0x150e00384ef00f6 0x1c542a184e3111d 0x20c03d8003075e)) (q (w 0x1c01383cd033a 0x1f8c109892e89c7 0x4f406580fb0fd6 0x1c54325895107b6) (w 0x84e0038519075e 0xf8c1b18a210279 0x21ec764880287c7 0x24bc1cd83e387c6)))) (q (q (q (w 0x254438a82131a8e 0x84e003864b075e 0xccc168828f14a5 0x67410984e285a3) (w 0x20c1e68007004e 0x22109c4ef00ce 0x7f410185630b82 0x331c0044333832e)) (q (w 0xccc4c784ef0366 0x73403d8003004e 0xb6472343cd8426 0x366c22384d310e6) (w 0xf3463582850c22 0x7343bd8333131e 0x9c03d80830426 0x65c27780070006))) (q (q (w 0x10740d98508804f 0x227c3008e4e80f7 0x84e40b88e3112e 0x26f4258863b0f1a) (w 0x98c12c8add051a 0x1ec14782b104c2 0xc003800519a2 0xc1094259832e)) (q (w 0x149a109c63b0f1a 0x10b417a80710556 0x311c3ef82cf0f4a 0x21dc44783b1113e) (w 0xaa454c87f284c3 0x192c34a8261086a 0x19c449b83af1612 0x16e42c2839b0426)))))) (q (q (q (q (q (w 0x96c1d083a715ba 0x1484258821d131a 0x964635828b050a 0x6ec27780131a42) (w 0x1ec4c7824d03ee 0x1c359800519a2 0x84e0cb80270006 0x24b41ca83870065)) (q (w 0x134c5fb42598a1e 0x160461a856e84b7 0x249a130c50713f6 0x10e410e82d31dca) (w 0xac4122857d050a 0xdbc019803f0a32 0x7dc00182610856 0x389c0ce820902f2))) (q (q (w 0x14668807b04b6 0x65c01386b3000e 0xfe27782130c36 0x86c142825d006d) (w 0x96201bc1970562 0x136426a803702ae 0x186c371803f0a72 0xc03d82130412)) (q (w 0x1acc66884ef000e 0xde0cb8027000a 0x1ffc23a82bd0f7d 0x225c58c88fd17c6) (w 0x21dc0c8888f001a 0x13bc00380050006 0x4ec152829e807f 0xbb43f988db1082)))) (q (q (q (w 0xb4c47184351646 0x192c3738951007e 0x36c06180130c76 0x65c01386b3006e) (w 0x355416486dc80f7 0x196c32e86ad0bfe 0xb4c47182e9086a 0x13a43258951007e)) (q (w 0x391a01fc1bb09de 0xd0a09dc65b0bfa 0xc09d832917ee 0x334401f8d47000e) (w 0x30c06d807b000a 0x9c359803703ee 0x175c03d84d3032e 0x30c0fb803f1a8e))) (q (q (w 0x1acc01b80db00f6 0x13bc30d8027032e 0x75434240278002 0x1e8c13686ac806f) (w 0x21e41d5844e807f 0x4ee10486b680f7 0x1e9a0cbcd8f03c9 0x3ca4438419d86c6)) (q (w 0x79623f8c6a83ab 0x84e548897506c9 0x96619282f70b59 0x9863328cd90515) (w 0x204a062c0c50119 0x11c0004263860e 0xa7e1c2800084db 0x6ce0fb81b30a5d))))) (q (q (q (q (w 0x1c42152c00b0e61 0x23436042ab8062 0x16d433983d0857b 0x81c23e8b05040a) (w 0xba432e800103f2 0x1a9414786db1522 0x89406b8b6b1666 0xbde001886f110a)) (q (w 0x7bc1e98ddd0b69 0x514191812f0cba 0xbdc07d8101101a 0x1cd4485412f910a) (w 0x203458c81ef9202 0x35c09784bd09be 0x4be001886f110a 0x177a17bc1ef16d5))) (q (q (w 0xc1e21d860708ee 0x1014194c95b0f95 0xcce366898509fa 0x5bc13b80190119) (w 0x1b8439f82f50d9e 0x26dc485829b0526 0x40c08281ef18ce 0x89409788eb05ee)) (q (w 0xc43780d7110a 0x247a149c835119e 0x20d40f782930666 0x4bc4758307119e) (w 0x21bc06b8885044a 0xa8c19441ef8006 0x233c41a847b01be 0xa4e001886f01ae)))) (q (q (q (w 0x48c1bb801b1491 0x35c4d885ab0547 0x2c245998af30086 0x89448f86cd130a) (w 0x247c36686930526 0x89418388cf106a 0xc43780d7110a 0x4bc47581ef0986)) (q (w 0xfcc6b188b48527 0x11c4091835d07b2 0x1a9c48089b90e6a 0xa8c23842f780ce) (w 0xebc58489850b56 0x11f417b8b6b020a 0x2214467883501ae 0x7bc261800310de))) (q (q (w 0x48a151c12f11d6 0x6ac12f847106ee 0x8451941ab8986 0xbde001886f01ae) (w 0x2a4417a82f30d19 0x6940d582f7032a 0x1a3c4dc873504ee 0x1a9435389010db6)) (q (w 0x7bc14982a318ce 0x2214112812f11d6 0x21bc06b88cf106a 0x12f4485412f8006) (w 0x5141868111014e 0x20320d5c12f0006 0x240439a81ab07d6 0x23ac001886f16d6))))))) (q (q (q (q (q (q (w 0x29a0d5c12f0166 0x131c4068145061a 0x6ac07d84c9097a 0xc09780b311d6) (w 0x4be0398194814f 0x1b3c033801104ed 0x23fa0d5c64b07b6 0x9da024c0490096)) (q (w 0x16c43e41ef844a 0x4aa149c89110ce 0x2095c0d108d2 0x124c00042a399aa) (w 0xbde591849085e7 0x184a183c4ef1a55 0x18ec586432987ca 0x32c48d833d0667))) (q (q (w 0xcf6183800309e6 0x334432832b10cd 0x13cc183833d1bda 0x16a40e484a08687) (w 0x1eac1af88490aae 0x137c54141c9800a 0x10a4490824b0bfe 0x168434d891707e6)) (q (w 0x191c321893c8497 0x137c402436f8c26 0xebc12880c0870b 0xcac43240c18cca) (w 0xcf46f684f3060e 0xa7614e80c084a3 0xcf41a18ded060e 0xa74433425184a2)))) (q (q (q (w 0xd0c1838ded04a2 0xcaa128c4ef067a 0xa7612887e5060e 0x1a3c4dc827308dd) (w 0xa743f14273922a 0x88a14ec4ef09e6 0x1e2c0528db10b06 0xa2449487d70c2a)) (q (w 0x944332877903c6 0xa72052c1d1047e 0x34346e741d184a2 0xfcc722865d03ce) (w 0x18444c08de9093e 0x30c332828916f2 0x14043f785a11bda 0x1f8c27787e5060e))) (q (q (w 0xca20f1c25109e6 0xc1c0f18223851e 0x9443ef84ef0fca 0x109c3f741e383a2) (w 0xfcc1ff83fd0f66 0xa3c14482351bd2 0x13cc3f183070cca 0x30c12884ef0fca)) (q (w 0xcf60f181d11bda 0x72403c838f0fad 0x13cc128851d010a 0x24ec68982c2810b) (w 0x1684125823f014a 0x1f7c27787e5060e 0x7446f680c304a2 0x2482052c33d03c6))))) (q (q (q (q (w 0x1ddc1fe873504de 0x2143f580a50fde 0x1f5418381e3067a 0x13bc3f284f30fc6) (w 0x7446f680c304a2 0xfe415682d2810b 0x29615386131bd2 0x2942e6854f0f2d)) (q (w 0x1f543f383070c02 0x1f9c18380a48393 0x1f8c24887e50faa 0xdbc12884ef09e6) (w 0x13bc3f280850922 0x21612887df060e 0x1f94183850101f9 0x216128808509de))) (q (q (w 0x214052c4f30fc5 0x391424b408584a2 0xffc25e82890f66 0x1fbc0618ded051e) (w 0xcac1948de90c26 0x1f9418386650a02 0x1f7c052825109de 0x9440e440fd84a2)) (q (w 0x13bc3f28251014a 0x9443ef80fd0fe6 0x6fe0df810a8393 0x60c024c0490279) (w 0x3441b183d90cd6 0x1d1438f832b0a82 0x2c2425f81a90176 0x184c1fa83f90d26)))) (q (q (q (w 0x1f9c1838de9075e 0x1fcc0e487ed0faa 0x294042825101fa 0x13bc3f2408584a2) (w 0xa72042c251010a 0x21400182511bda 0x22bc4128410810b 0x6c19586131bd2)) (q (w 0x11bc35683db0086 0x246c00dc3af1612 0x22b400d8470814b 0x2ee1d788fd1612) (w 0x2ec459832b1181 0x150438d80de81fb 0x26241c184bf07f2 0x19c43098de91372))) (q (q (w 0x12c0ce41a98c9a 0x264407c8071027a 0x26e44c4838307f2 0x184c6f480d512a2) (w 0x23f4325864d0ce2 0x28a474d41c986c6 0x153c033828f142a 0x7460428665027e)) (q (w 0x2e7463580d9039d 0x153c033828f1416 0x6640428665027e 0x121c0568d90839f) (w 0x119c5ab81e5137a 0x400681cf0186 0x238c44841e3810a 0x78c23e824b93a6)))))) (q (q (q (q (q (w 0x1dfc1d786930c96 0x3ae20f1c4f30cc6 0x1a5c48086e713a6 0x30c2988c6a84a3) (w 0x192c000800d039e 0xc6a0e7c3af0d26 0x35c193886507fe 0x73c00080a51bd2)) (q (w 0x13cc0f181cf0496 0x62c04686be814b 0x41448940198032 0x62c35d812700e2) (w 0x8946e482770536 0x5ba093c64b0d9e 0x4fc06a808d0ba6 0x1cfc37889510d06))) (q (q (w 0x18740918103020a 0x21a40c987bb07fe 0x32ca091c8651032 0x2143328e0b056e) (w 0x62e45c8d90827f 0x4fe659818d027d 0x174466b80870d65 0x123409f81cd0572)) (q (w 0x1ef209fc9e1010a 0x636441885f09ba 0x12b431684e51239 0x21ea0e7c1cd19ea) (w 0x4fc30881cf031a 0x3646e9418d8c22 0x2142468c710a06 0x21433282d5010e)))) (q (q (q (w 0x21a40e441e393c2 0xf6c6338a43139a 0x1d2c0b183af0d26 0x11f407e426f8c9a) (w 0x219214ec1350513 0x24e414e8c6704de 0x78c137c3af0d26 0x18440fe818d058a)) (q (w 0x258a0c6c001014a 0x6360c6829d9d3e 0x443e813f039d 0xb140f1824a827f) (w 0x184400081fd027e 0x17a09fc0a5031a 0x1bc09f88c5120e 0x22b446087c306c6))) (q (q (w 0x72209fc0a5031a 0x21ec7a3887f103a 0x73e43e818d9106 0x4fa0f1c0d703dd) (w 0x3a142bf41ef9e42 0x33d415c85d1095a 0x73c4f080851936 0x35ea15cc6110002)) (q (w 0x8740508b4116a6 0x1fe448e847d00ce 0x33d41cd84ad0c5a 0x1844000818d039a) (w 0x29409f81ef0572 0x21f412888668143 0x415c80a11122 0x50a050c13f014a))))) (q (q (q (q (w 0x341c1fe83630706 0x374c5ff8dd8827f 0x36425e85ff153e 0x209c246890b0fc2) (w 0x21400082571166 0x7142c34143854a 0x3646e9800f03d2 0xb540a1882b091a)) (q (w 0x430889e10cca 0x234c0e44143810a 0x58c12b847d11c2 0x21920e2c64d0e96) (w 0x714447825186b2 0x1cd43c681430496 0x7bc05082c50c76 0x2b8c3e440a1814a))) (q (q (w 0x64c5db414390da 0x1f1403641ef8f76 0x35c0f18d87030e 0x1d2c0b1814303de) (w 0x40c34987150d9e 0x24e41d7864b0c9a 0x50e10f886680db 0x1f22050c4f30141)) (q (w 0x22cc0da83ff0412 0x14b40e441878002 0x18ec3c6816308fa 0x42a0dac64d0e96) (w 0x10407e80d101aa 0x242c0e081b101be 0x145469e848d08fa 0x209445a89631bb2)))) (q (q (q (w 0x19b40c381b5115e 0x18ec39a80850002 0x19343a586630eba 0x40fe80a50142) (w 0x30c20087c28083 0x46f382610412 0xd8c390818503fa 0x10445688c31182)) (q (w 0x433680a1014a 0x30c144404189e6 0x61e04280010ba2 0x6d6279800103fa) (w 0x406180db03a1 0x7f42e841c1810a 0x70604280010382 0x61439083631e01))) (q (q (w 0xebc32586930382 0x6d444888c31182 0x10605080a50082 0x104000820904dd) (w 0x21920dac4f3014a 0x21a406b88190392 0x10412541c181ae 0x6141304041836a)) (q (w 0x22cc28088e0836b 0x1d2c0b181c883a3 0x6d44ef41ef8c9a 0x7bc45a88b71bb2) (w 0x1d2c31d878d0a5a 0x3f406181d10c9a 0x294050804108fa 0x9520dac0010cda))))))))) (q (q (q (q (q (q (q (q (w 0x139c49f81b10192 0x22dc28a89df0812 0x1e3429681ef116a 0x744326874b0c76) (w 0x11f43098de9077a 0x76405280a10082 0x1aac6f441b1836a 0x40d8818708fa)) (q (w 0x61e27980a50082 0x19343a58bd91e01 0x61c46188c1118a 0x61e05080a50082) (w 0x7420d8c4091bd1 0x11f40dac0fd0382 0x13cc0c380a50082 0x19343a58bd8830f))) (q (q (w 0x29446080a11186 0x3c040c38041118a 0x81c020c4ef030e 0x2964e683268143) (w 0x102a0c3cf4713cd 0x8ec02041c1840a 0x242ab8cc483a3 0x7e464381ff03b3)) (q (w 0x8ee042866516c2 0x28ac49885c91189 0x3d42ac86a908ea 0x8c0158555027a) (w 0x66c228858d00ce 0x5a412e85890c52 0x3ec25681151d3e 0x21741028bdd05c2)))) (q (q (q (w 0x7fc6c78dcb0612 0x2cc6cd81cd03f2 0x284279823b03a2 0x13bc02080850cca) (w 0xae0fc80408047 0x3a7c4b68f5d101d 0x1040428b55029e 0x66e33281d881eb)) (q (w 0xac24880f5194e 0x8ec05081d10166 0x11c053851b09e6 0x13bc0118041010a) (w 0x377402040238002 0x32cc102806c8143 0x7e40ff8dd91bce 0xc27981d116c2))) (q (q (w 0x21400080230082 0x2145b080f480db 0xac4b940f58082 0x29c07a8003036a) (w 0x43088d9b008e 0x2cc24880a1010a 0x104011806d09e6 0xac108826e8057)) (q (w 0x13cc0508d9b008e 0xc000806d0166 0x13bc01186110082 0xac411a82868047) (w 0x8c04286650332 0x1060f48bd28057 0x8ca036c1b318d5 0x35c06040a188fa))))) (q (q (q (q (w 0x30614c805a814f 0xc9426080f110b5 0x8ca078c0231232 0x344207ac86d10d2) (w 0x17520dac4c1064a 0x8244fb415b82b6 0x12a422287cf02ce 0x199428e801513c2)) (q (w 0x39da0e8c0010046 0x50449e83a50e7a 0x76612281418046 0x7a60428f210815) (w 0x7620a0c2e90281 0x7440f4814110b6 0x4015840b0046 0x7ec6c74141810a))) (q (q (w 0x66a0ecc2091b22 0x5040fd81e99b1e 0x21420584f30002 0x506042840b0e2e) (w 0x5940988c0300c9 0x211c4f084ab093a 0x8c28e801503a2 0x21405f817d0002)) (q (w 0x217c4e68122802b 0x6c31a40bf90c2 0x2fc00dc0d708fa 0xac12684f3017f) (w 0x48e00082090002 0x1bc41c88ed918b9 0x124432283cf0c96 0x3c4279864b0de2)))) (q (q (q (w 0x401580150246 0x274c14940158282 0xac00a886701ae 0x137c02040158002) (w 0x7646bb829c8057 0x5427981e90002 0x13cc1f380a48083 0x214405f40f180ce)) (q (w 0x6da05fc64b0de2 0x2fc44787bf07fe 0xd6453081b6817f 0x7a40208d77014a) (w 0xbda020c01509e6 0x21f444881e90056 0x1040a0801509e6 0xae57187be802b))) (q (q (w 0x18e2020c4df0cad 0x16d4020849112c6 0x16741cf8371069e 0x358456d835f1d3e) (w 0x3415b8b590406 0x5dc27980230cca 0x1c5c0428001031e 0x14741018bda8083)) (q (w 0x48e000818f0046 0x12e41a785cb1709 0x14087805d06e2 0x137c0788a5b03ee) (w 0x2f6c0a080410046 0x63c091839f0406 0x17633280150002 0x17424880bf0495)))))) (q (q (q (q (q (w 0x1c5c0a084f30082 0x12a40f04015802a 0x19946c7835b032e 0x3b443240418046) (w 0xffc2a8405d81ae 0x13cc4b18e9f0002 0x2fc0fe8dd8817f 0x13cc00089631d3e)) (q (w 0xa240618dd304d2 0x13cc04280010046 0x13cc14440bf802a 0x32ec4b9822281db) (w 0x7ec01184790902 0x9a40008dd3017e 0x21400a80ed0186 0x7f446240bf8046))) (q (q (w 0x13cc45680011366 0x1f0a076c63b0ede 0x9a46f380ed03f6 0x22b404d80c31ba6) (w 0x2fc44888291182 0x5427980850002 0xfd40b040bf8046 0x184c54981a9167e)) (q (w 0x27341b1873d1bd2 0x2184432886910be 0x2c244c280d71486 0x13cc01183af0512) (w 0x2fc12580bf002a 0x185425588d8802b 0x2fe011816b02ce 0x2fc06c8113035d)))) (q (q (q (w 0x199411f89e3197e 0x2fe04280010046 0x123a06cc47d0655 0x37a447183ff0412) (w 0x35c43089cd014a 0x2fc279800101b2 0x11f405340d9802a 0x8c06c886516a6)) (q (w 0x29e00a80bf09e6 0x48c64d88e90335 0x13cc00080230a3a 0x2fc053824a81b3) (w 0x4ac12f4015802a 0x21742558534814f 0x8c33282391a6a 0x205fc001039a))) (q (q (w 0x3b600a80850382 0x2052078c95b0029 0x2cc078810f88ba 0x13cc000823b01da) (w 0x3640e04123802a 0x411d8123008e 0x36600a84f3010a 0x1e1c4b980d70175)) (q (w 0x2d840fc81ff1be2 0x36427980850002 0x3b607680150006 0x7e405f81ff0081) (w 0x1060768001002a 0x11e44c28f1d1029 0x147c02388e9075e 0x36427980230082))))) (q (q (q (q (w 0x3c4042800103f2 0x13bc00a80ed0166 0x6640f2806c802b 0x10600a861a8047) (w 0x4f406180670045 0x8e1d786930d5a 0x2322036c01517c1 0x5c2042c8670c5e)) (q (w 0x24045f140bf802a 0x206cc6e70f7a 0x2ba444540238046 0x5433340ed874a) (w 0x1a0c17689ae81e3 0x5ba091c08d0cea 0x103c4b341318116 0xe9433d887c8283))) (q (q (w 0x59626587fa82c3 0x14320bbc08305f5 0x5427084e9078a 0xfd426184fc831f) (w 0x66e700885e832f 0x3ab429141a980da 0x2d4c4e9848f1d76 0x1b410181fd11c6)) (q (w 0x2c8c24d41af8002 0x1b40d481af0383 0x6be59188ba8353 0x10bc0bd8bf7041d) (w 0x1b2448f417b8b42 0x6a20e6ceb90dce 0x61e0c381a99e42 0x754438853b0399)))) (q (q (q (w 0x7360d4806d04ae 0x19bc74d82d50fc5 0x1e4a0e8c28f0552 0x744705863f02fa) (w 0x18940cc867b051e 0x6a40e6800104a2 0x62e0c5800082fb 0xe2c21c85e10a26)) (q (w 0x3ec16488c9100a 0x333401182f105de 0x54462863b0dce 0x22b413e877f0286) (w 0x61c0be8829117a 0x97a011c0bf0352 0x1cc39a8195032e 0xf6c195863b0d5a))) (q (q (w 0x5f600a8bbc8287 0x9ca0c3c0d712d5 0x5f4000419981ae 0x1a8c0e6c44f0353) (w 0x265440241d18756 0x113c06b8eff12d6 0x274c112800102fa 0x1b40e8887d10ce)) (q (w 0x36820bec0230756 0x2df40b384450d72 0x17e428e87cf0c12 0x8c1d5808102fa) (w 0x5f62d086368047 0x2244027801b10c1 0xcaa0e8c0230037 0x74423e800d00ba))))))) (q (q (q (q (q (q (w 0x36011888f1122 0x3ec3198b5d1679 0x218423e80d71152 0xeac011889100da) (w 0x222a006c015001a 0x13542698245168e 0x4041094023897a 0x1b8444588751026)) (q (w 0x91433a86e913a2 0x74625e84d509a6 0x391a0eac2451279 0x1a9c21c8b6b01f6) (w 0x34943ee8199060a 0x5444581d50a32 0xafc0bd80d883b3 0x217c1d280d703b2))) (q (q (w 0x3403681d110f6 0x391c0908ab481b3 0x2a0c5fb865d08b2 0x48609285a102fa) (w 0x1fec73b81871025 0x10c40c988ec82f7 0x40410980510a0e 0x5ee00a824502f6)) (q (w 0x30240bec0d700b5 0x4840bd85190996 0x1b400681d101b2 0x1cf43fd40d9802a) (w 0x5ee69283fa8243 0x89c1174187811e 0xf6c310811903a3 0x1ef40c381d50d5a)))) (q (q (q (w 0xe9406b8023179e 0x207443d888710be 0x61e26581208047 0x61c060c0d70181) (w 0x3403680d90046 0xf7462f40d9817e 0x7340c3c01509b2 0x36600680d90756)) (q (w 0x134c4bc82450dc1 0x73627a84bd09aa 0xf6c0818073024d 0x13c43080d70d5a) (w 0x223c43b88210a6e 0x76605f80d903ab 0x61c52a81a91045 0x3640ec83ab0102))) (q (q (w 0x27b2006c015001a 0x12ba06cc9d301ae 0x18ec37387351216 0x20c3c06d097a) (w 0x6a628d856912fe 0x2120eccf4701d9 0x18ec37387351216 0x21600681a903b2)) (q (w 0x230c46480e11189 0x18ec39a879d1216 0x61c26f816d010a 0xa52042c4bd001a) (w 0xc8432d416d84be 0x61e57886d708b2 0x7620d4c01509b6 0x3403681a90382))))) (q (q (q (q (w 0x146c0c54085810a 0x21c20d4c085001a 0x14ac59d41d99c02 0x95c0ec41e18a52) (w 0x7645a98eb883b3 0x219a0ecc63b0dce 0x6a40ec81e59c02 0x65c0b64085810a)) (q (w 0x6e042801a82db 0x1d4c12c83750c91 0x1abc3fd8ebb0bfe 0xbb417787730cb6) (w 0x206429685bb05d2 0x80c16982a1054e 0xfec31d878d0a6e 0x1cd448584bd0002))) (q (q (w 0x193423e81990c76 0x67c1bf85e8810b 0x66404288750c02 0x14dc4b1890b08fa) (w 0x1e3439a864d0b76 0x36443340858c76 0x216036819b010a 0x2c41ae843b08d9)) (q (w 0xfcc204852d07de 0x258c485847d0e1a 0x2c2431d878d0e6a 0x62a06cc015075e) (w 0x62e006851b010a 0x1b9c5dc8ec301b1 0x5043dd89570c76 0x193423e819910e2)))) (q (q (q (w 0x274c4a440d98c76 0x62c0b080d910ce 0x6c042864d0d1e 0xfcc1a38e16810b) (w 0x25440db847d18ce 0x2184448801b0c96 0x2140278015010a 0x20da00dc01502e2)) (q (w 0x1b9c08082ef007e 0xaac000403f8c76 0x1ab407d890e809f 0x130475d4085802a) (w 0x36632e865b0b5e 0x4be1ed812f0d59 0x4bc06980cf0121 0x11f406b808481a7))) (q (q (w 0x15c451a8c7482c3 0x62e00a84d3024a 0x31d20ccc39d09b1 0x134c0cc419b8c06) (w 0x39da0ccc00d0036 0x24f449c83a50202 0x2b7428382e90862 0x2bc436b845908aa)) (q (w 0x6c036800d09b6 0x64a0ccc0150332 0x39dc76483a1007e 0x24f434983a51d1a) (w 0x67e036801b075e 0x21ea0ccc199048a 0xf6c356881d03a2 0x35c08c89ed0c42)))))) (q (q (q (q (q (w 0x14640d4cc090233 0x1b400d81990996 0x1b40114199802a 0x87a011c01b0332) (w 0xbbc09087f5100e 0x1b40cf802318b2 0x132c0a381a88047 0x1b400d818b0046)) (q (w 0x2ac43a4023801a 0x4620cfc24506ca 0xf3c0cf84cb0532 0x18ec37380230c8a) (w 0x1b400d800d0332 0x4660c98ec88047 0x8e00a802302e1 0x10e448f8c130b55))) (q (q (w 0x66600a84db15e2 0x1ffc28c80d71929 0x8940cc889f0eb6 0x218443b801b039a) (w 0xebc584863b0f3a 0x1a5432687810d1e 0x54036800d0c96 0x66600a802302e2)) (q (w 0x1efa0cfc02303a9 0x37ec19687df011e 0x52c0c741a98202 0x21dc0d487ff0056) (w 0xee43ff402b90c2 0x60c1f0418f90ee 0x4bc07d87471afa 0x63c26a80d70d5a)))) (q (q (q (w 0x226c0cf802b113e 0x9f4349875d0332 0x22644478861075e 0x14dc011882110ee) (w 0x8e036801b001a 0x1b4015c3a511c5 0x48609b8120825f 0x16c746803b1ced)) (q (w 0x48406b8015007e 0x6c0368023025e 0x55c1d1821a8037 0xee00a8081022e) (w 0x89400080d70355 0x3443b80230102 0x2fc036801b10c2 0x1bc1ff820c801b))) (q (q (w 0x21f410487bd1e8e 0x2dec62c401b90f6 0x1c541f1820905a6 0xe6c00683af0d26) (w 0x184441d85a10b0a 0x2fdc21f4023801a 0x1694538802309be 0x8e00686111076)) (q (w 0x6a01fc2ef0769 0x20ec2c2839b0046 0x6e00686110b42 0x404403847d0391) (w 0x19e421240239442 0x8c09e806718d2 0x1d2c1d7869302c6 0xb42011c0150c9a))))) (q (q (q (q (w 0x3b84634867901b6 0x1b9c0118c591946 0x1a541d786930c76 0x8e00a800d0c96) (w 0x4011873d1009 0x8e006801b039e 0x8c00a84df030d 0x1fea011c4db0036)) (q (w 0x91a02dc8671d86 0x396c35082a7059a 0x196c32b82e90b1a 0x176c11482210bfe) (w 0x137c57884390bc2 0x20644378ce900b6 0x8c436886710d2 0x6c3268781039e))) (q (q (w 0x380400a800d09b6 0x18441d589808037 0x31a2011c01b001a 0x45e00a805b8f62) (w 0x4861d28f470651 0x6c006887d022e 0xfcc4b1412f8046 0x5402d886e82c7)) (q (w 0xd2c408836680b7 0x10e426681bd08da 0x12d439586850e0a 0x3ec08081eb032a) (w 0x15e20c1c015097a 0xbb43b58685037e 0x3540688183048e 0xca404282a1054e)))) (q (q (q (w 0x11f448583bd0a5a 0x16ec31e8ce112c6 0x18ec3c6873507aa 0x16e02d83af1612) (w 0x2d8c52a8c691035 0x258c48583f3097a 0x1cd4040805b0736 0x13da02dc0150c76)) (q (w 0x1d7402d8183844a 0x34326827d0d1e 0x61e00a835280b7 0x6c011805b025d) (w 0x14e21c805280b7 0x3ec08080591009 0x28c0ad418f802a 0x3c13f8065016e))) (q (q (w 0x20ac52d8b1d0412 0x7f4388866703ae 0x1f9400080150102 0x19c35680c315c2) (w 0x7941d78693027a 0x9f43c0875d031e 0x16c50e88c30c9a 0x6c011812f09b6)) (q (w 0x18ec59a401b801a 0x6c443887b07fa 0x3852011c00d1106 0x5042e487bd07e6) (w 0x16142c6863b0ede 0x156c01186090756 0x6c30888871106 0x71445b4023801a)))))))) (q (q (q (q (q (q (w 0xacc3f1405b801a 0x340425e80cb051e 0x11f448588b30176 0x19600a8c69038a) (w 0x1db205bce0110d9 0x380443240bb87fa 0x403280b70176 0x1dbc39a801b00b6)) (q (w 0x2f2202dc00d0c76 0x29ac1b0835d145a 0xeac03b8177063e 0x58c43c4065802a) (w 0x175a097c01518d2 0x23c403f817781f6 0x3c320ccc86d0f92 0x347c03d807f09be))) (q (q (w 0x6642ad85c907e6 0xfc0328141025e 0x16142c5858d0376 0x2c2402d86090756) (w 0x8c31d83af0ede 0x8e006801b0c22 0xe6c21e81350339 0x137c1c584b70872)) (q (w 0xd8c07d8101100a 0xfdc4794065802a 0xf1c68482ed0eca 0x35403882d10216) (w 0x194356813d0186 0xd8c3d28a19030a 0x156c41485730c7a 0x18ec3b786e71182)))) (q (q (q (w 0xebc584869310fa 0x192c34a864d0e96 0x6c46281e5115a 0x1ea085c00d0046) (w 0xfc1f9880509be 0x162c2c681bb0b92 0x1dbc08583ab0b0a 0x2304462863b0ab6)) (q (w 0x34308802310fa 0x1ec401240238036 0x217a01fc015001a 0x20c008410b86b2) (w 0x21c4398800104e2 0x193434780770a76 0x5436540118102 0xd740b180778002))) (q (q (w 0x5043dd8ce916de 0x19343a580b70c76 0x42c0088359001a 0x6c011805b007e) (w 0x22b41ec85c68023 0x339a01fc63b0ede 0x614033803f0102 0x2dbc4ef8907027a)) (q (w 0x21f446088c5031e 0x1d740088a1d1186 0x9f4349874b0f02 0x6c01183af0c9a) (w 0x340c64011801a 0xa9c282868c8037 0x1d0c42885f5032a 0x2394300816d05e2))))) (q (q (q (q (w 0x1f42011c8cb1062 0x16e104803f8112 0x31a400980230002 0x1cd43ce864b0d2a) (w 0x2c8c00a863b0dce 0x4400d81c1035e 0x6e0088641001a 0x17b433485610559)) (q (w 0xe942c6848906ca 0x4bc2c280ed10be 0x222c44186010756 0x1b9c308887f103a) (w 0x702011c63b0f1a 0x19040068023025e 0x17b200dc01b0022 0x1e342428489052e))) (q (q (w 0x180431d893f0ede 0x221c44588830ab6 0x1c7445d4023903a 0x23bc31d876f0176) (w 0x8c591861111ca 0x1904008801b001a 0x1b0c278401b8022 0x69c69e8de28047)) (q (w 0x17b417f82ad090a 0xa641b28c6301da 0x274011822b04d6 0x1d7442883790bba) (w 0x1bc43c6874b0f02 0x1ccc31d864d04fa 0x220c5a2864b0c02 0x21fc40e88851116)))) (q (q (q (w 0x61c02d88ba8047 0x21d202dc00111ca 0x192c367805b0306 0x34008801b0046) (w 0x4400d80231646 0x36c019405b801a 0x22ec3f9807d006a 0x10342f385010552)) (q (w 0x1f600a8d5f18d2 0x1f443a8299005d 0x2dbc3e8818506ba 0x14546af814113be) (w 0x1e3447288eb11de 0x2c8c326874b0c76 0x44006802300b6 0x4600886410036))) (q (q (w 0x5440585190fd5 0x441908f4c8037 0x146419987f28047 0xb4c017c015048a) (w 0xf5a011c0110046 0x136c26984d70436 0x16e00a871301f6 0x107c0d6821b08c9)) (q (w 0x1ef402d887b00fb 0x20e1d78693011e 0x20c044c43511c5 0x3400882d305d2) (w 0x18c400e88fc8107 0xd8c390853d0312 0x2040ba401d8a2a 0x80c1e48dcf0146)))))) (q (q (q (w 0x1c44551814b1b3a 0x1aec00e87e30ca2 0x1f4c3ed86af09d2 0x1d2c3f687e70faa) (w 0x540fe801b0c9a 0x16c03e88028037 0x6c28c808f0f6a 0x5400683af0d26)) (q (w 0xa6415482a70002 0xbac17782e90022 0x20c01188e305da 0x8a4230401b85a6) (w 0x146440981010896 0xa8415482a70fe6 0x192c34a802f127a 0x44011801b1116))) (w 0x1b802a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,1581239),(4,98967590600839),(5,16107331696),(6,15503720634),(7,98967590600851),(8,1008911882130448449),(10,223),(12,30829084315358019092340746),(13,8892195436919362838593),(15,8486502178589068279905),(18,8855473105352952692833),(19,129207717257351),(20,1058451475145834560),(21,864793395250864186),(22,14161666199),(24,113812004331655),(27,247604632505755320172889169930),(29,4564086920030774943642629478514832),(30,10552573540341210349670),(31,9297807599672589295695),(32,1499250),(35,1053965471060451424),(36,1288088323876831243),(39,128656753483911),(40,119309226369078),(41,7505387885717887552917912582316059),(42,869297544567668850),(44,503678055741797515926379177390889671024667),(46,8670897558433523712023),(47,4169432578455012253710),(48,1237018),(49,129205166882958),(50,76472822695893860658667547),(54,1892535),(58,1108009763550158962),(59,114363102445713),(60,124257096065138),(61,129207381917903),(64,1695883),(66,6510280726),(68,102264782463034),(69,222657816240204),(70,1823976541990764550),(71,139103321661585),(72,1841990940500246534),(77,513466987670945814),(79,14228750536),(80,4575306002766809038945),(82,1080987069697146934),(83,6774572424947250004084645540675607),(85,563013182924087356),(86,132503232209071),(88,37480390175749196260900892),(89,16980123835),(93,1657386792192319567),(95,1892466),(96,4362559543),(98,14942015835837506338822),(100,1824012830304206920),(102,63227824627737),(105,15089792469104259776522),(108,5132046383320665044874974162591801),(110,123709823385754),(111,1747451636638908488),(112,14020088509202183315548),(113,9113704996138869014670),(116,9335065933273478987933),(117,1008911879311859776),(119,1837523629186318408),(120,246),(122,569507428771373394847452561462),(124,284756435243629658348332335110),(126,1035951073422671894),(131,17530678889124769464139782),(132,846779544820039794),(134,767593553380360229673507414041),(135,1135020366265188449),(139,8634112168222302593121),(140,86445796980738655305252893),(141,9335110970919087186035),(142,76473413581726355199197299),(143,139102985396249),(144,626465366808688332229967355962),(145,792311850686476202317969440774),(146,139104395993248),(147,2332729668066418217236309926363142),(148,864795044720591016),(149,123624987881501423697149975),(150,7379544394185233825939),(152,30226429353113011603439650),(153,32989308600346),(155,123707273224246),(156,10552573523844911292438),(157,96216999133248),(159,58492969225599454308442043683881738274),(161,37782621648664502143827990),(164,93700016026269973375017010),(172,9113750042583657685167),(173,37222278560234260659545035361985101958),(176,794679),(178,1013409979434450972),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,15054128499942016950351),(183,14905419600110310195234),(184,15503966322),(185,95117554827398),(186,99515601338502),(187,129206508961819),(189,76472675495770825440051256),(190,35738087784503),(191,123709286916303),(192,132506252378321),(195,70730646882077102843486305),(197,1139539363685990515),(200,932345737978658880),(201,927841588460568591),(203,1585335794821357645),(205,9335106467318788784242),(206,56630151036942),(208,8486322025257252274310),(209,102815814008966),(211,31738103172507353634668578),(213,70729023424457031457062934),(216,62128917250121),(217,833264898855452814),(218,9335137998011993661554),(219,123158187868224),(220,139103322128538),(225,8892344075503846113422),(227,1504264404861575185),(229,12550758539),(230,114856254893624024143650880),(233,76473450479738993235148974),(240,1657386792058101839),(241,1396179110363324454),(245,1751932692922064902),(246,1135037413930401981),(247,69517477842903874453307471),(250,15503990898),(256,34456525915544701768908806),(261,123705595478091),(268,70730646958599258543751206),(269,123709622419609),(278,1108009767442727026),(281,37480906774665699647037528),(282,100617462112370),(284,102816485367922),(287,102816619585650),(288,2515296122368783587787465577086982),(289,1112491924042965106),(291,2170465433734650055646644197867538),(292,819754100241612915),(301,1139543212648308917),(305,1135039057962623004),(307,1013429225384730678),(310,128657894416480),(316,123709152518301),(317,130870426123698279314546717),(318,3408064),(320,450586),(321,100953571006987253626699850),(328,30226429353115760382459929),(334,1080987069696835681),(335,12953485447),(337,12550774938),(343,70730646814484620961644594),(345,626464157661498782072014315655),(346,19261268081),(350,32038157726939636452900870),(351,21475369015),(352,596758434119240261596547211430),(361,532540),(367,170427993604121),(377,846779545558401138),(380,7707625169157763201295759501131804),(382,343),(385,123709555335328),(389,869298643206905910),(394,123709823721632),(398,1139534412796608626),(399,129206509445262),(400,1548353),(403,8855446074959027961910),(404,1139464037944795192),(410,842266599142613106),(411,76171182126824892230271036),(412,8302025738900263403673),(413,869297544567799922),(415,202324166189097),(418,6774587281134563385326454354542662),(419,13355384887),(420,123708011454487),(422,86446498006562399360344118),(424,1013430876330262681),(427,113813010727054),(434,175926223011895),(444,13873563895874768879689),(445,106115086336016),(448,864790096045735996),(449,1504253408134668358),(450,1139533865858891804),(452,76170997470230225832083610),(453,1139532765609566362),(454,517972787999858726),(457,69520318695538267999698986),(460,15503515783),(462,9298244509318174744777),(464,15100747921),(468,21476352065),(470,45084674809882),(471,428),(472,1035941176878358592),(475,58035302350015978734583834),(477,9298240006267967611082),(479,2515288693821595278891962281033762),(482,123709286916241),(485,594278926894230729243063615630),(493,180238),(494,123709890896079),(495,80273610948623),(501,193522435891229),(512,5301780497),(515,35737886212110),(518,138553498501209),(522,132505379938511),(523,106114953109646),(524,842273747646120104),(525,1139543212648177871),(529,9113704996141822124185),(534,108207716328598165709701184),(537,98967590625448),(538,837753097937174585),(544,14295916658),(546,14161174642),(552,1058448728514551943),(555,70730351729650729193914483),(557,108207716328594867174817850),(565,12215058575),(577,56630755057719),(586,563012083009683516),(593,247613398103517339262421909510),(594,1107986125593714823),(600,16577388658),(601,134704470073458),(608,139104664068210),(610,1139514067401842768),(612,794716),(613,1013409982253522998),(620,15101305032),(624,9335133493865563725938),(629,11141234731),(630,1108019663919792242),(636,188031051644983),(637,193520556802136),(639,23623114832),(640,62128917250127),(642,1414190210337841178),(644,810744151738220686),(651,842273747042107549),(652,1085491220153868441),(653,15705333875),(655,15705358563),(658,123705796829338),(662,25233760344),(663,12080996520),(665,116562259992721),(669,1080969475899916345),(675,1099002567986659442),(676,1135012671697158209),(679,29058670648),(683,98967590600871),(686,76473192180282668304949362),(687,76472675612894111827583091),(689,1085470326815875247),(690,842271545871089778),(693,129205166981262),(715,14020088509751536082989),(719,13429788193594314162220),(721,124808731189362),(723,135804921471090),(725,188022394601527),(728,11807051246234491912304),(729,72544293987523164351414387),(730,1080994218401956012),(731,130307833176253),(735,1085491220020134100),(738,202317723697232),(739,202317723664464),(741,134705409843314),(742,206715971371064),(747,129206509060238),(753,135806129430642),(754,8338874180054748971122),(755,206715166064696),(756,206715971502168),(757,134704335839346),(758,206715971502136),(759,135803847467122),(760,8302030243050049241230),(762,1711436585663037500),(765,135805122560115),(769,9335106467318923386994),(773,869298094189404320),(774,130305953980587),(775,9298176929482018971762),(776,15436898419),(777,6510313560),(778,1017928977057505394),(779,71032251147682251260616818),(780,129205167079578),(781,14899667058),(784,30790016974870),(785,842273746773524594),(789,9335043393282626437235),(795,1139540462862499955),(797,413),(803,7785349176),(805,432),(806,420),(807,130307027738739),(810,16980385965),(815,9335115471769533120691),(817,416),(820,68727195140188),(824,424),(826,21475369020),(827,1139535512979595432),(828,999899734335610977),(831,8486502186836680622214),(835,2312442301262406305528384630046738),(839,3449143),(840,32438948806682),(841,3514655),(842,3547451),(844,1139543211641249949),(847,76471457997162163891142791),(848,517973337956999210),(854,213014),(855,14499591230488700059682),(858,563012082338488349),(867,8670811972445465002098),(871,3547447),(873,2028399433919380983149711151349784),(876,999910180501217394),(882,11409866894),(885,1139540462862540915),(888,3547457),(899,3318109),(905,157235464585233),(906,3514703),(907,1384593),(910,9298240006267967496307),(921,63779392733266),(923,4612203985717024194620),(925,1657386792259280913),(928,1053922586415644778),(933,3449191),(935,126457797533901),(938,12282290311),(942,3416427),(944,3481963),(949,307042983687456028022492430370),(950,202317723656272),(958,999912930017943567),(960,3449203),(963,819754099772031030),(964,76473413581726354863652979),(976,76171219020333936612565192),(977,32989308665882),(982,1139534962821079154),(983,123708951339123),(987,68727060922472),(1004,6936818045462168944774),(1016,999920076105867378),(1034,12987642848257789526113),(1037,819735405792378934),(1041,864771402066083904),(1045,1008886590141939808),(1053,76473450479738993033724019),(1054,113647882516860699668856888),(1061,517946946456313882),(1064,175930249584693),(1067,13429788193594314203180),(1068,131953946189936),(1070,102816485294234),(1109,76169226542244210798542962),(1132,842273747041992818),(1137,532536),(1144,517946396431958042),(1151,58830449360938),(1155,1035951067181686880),(1157,23623114844),(1159,999883786181869590),(1165,5906153494),(1166,6899902032168378056819),(1169,1035941726299537547),(1171,63779392602162),(1174,8302034746649206849688),(1175,999910178286616691),(1177,9298023790046486437952),(1179,3481959),(1180,113261912653850),(1182,4362567736),(1183,63779258556504),(1184,129207381934287),(1186,1013430876330533009),(1192,3547423),(1196,8855301948774091194429),(1200,139100771664029),(1201,794704),(1207,1711436585125765173),(1208,1441280536505401450),(1211,725165861937872960),(1212,995401079087431744),(1220,3481935),(1224,1540287703315791951),(1227,1134987379708313724),(1234,960738188240665844812469305378),(1235,139102114128026),(1237,8301989711202151415872),(1249,1139532765072941213),(1252,7600923302829278887953),(1254,123157516853302),(1257,1008911881861857337),(1258,70730646787462470421659686),(1259,138551418585212),(1260,9298240006262598221958),(1263,13208386732862775025702),(1264,129207784300683),(1266,9731956871),(1269,13892706439),(1273,16510623951),(1278,72542264354733763280207926),(1279,15503532199),(1288,8486340029205837258813),(1293,896312544523829383),(1294,8634112177563386011744),(1296,1035930179346415643),(1299,129207784521915),(1303,9298244509318241714380),(1307,7084234351721439084601),(1308,8523395675534191083655),(1311,8634076141075893010570),(1313,126456051843095),(1314,102816753819802),(1319,8892195433624250974272),(1320,1630414672786972770),(1324,1666400589322010674),(1325,8633913992245169733770),(1326,80273879416966),(1328,8855365002463449587776),(1333,129206509420686),(1334,129207784038539),(1336,1139543212648317098),(1345,1139544862318485724),(1353,12618608887593540714578),(1355,8892330556458223648903),(1374,8634112159971199967296),(1376,2015457),(1385,1585329197751664657),(1390,139104597319868),(1392,19193348121),(1393,157235464822801),(1412,3514711),(1420,157234122432534),(1422,96218677321870),(1423,12282306727),(1424,139103993348301),(1425,8389140539),(1439,193520556695625),(1442,8634112156672665083962),(1443,68727195009084),(1448,68725987016733),(1449,927847088569040953),(1459,8389140509),(1461,19193585690),(1462,1067476821644869837),(1463,1612350795918622790),(1464,129758144512187),(1465,22951903257),(1470,9076838540037728886919),(1471,1058467972317143179),(1476,886441239347312065718925451362),(1495,19194306586),(1496,63779258556513),(1503,111833829659598514507636786),(1514,9298240006267967496396),(1516,13208386732862775025743),(1521,157235464552465),(1526,544755278406032920444406988938),(1527,122060556288027),(1528,19194404919),(1529,13356005721448724906026),(1534,1053957225595887754),(1540,105565331324985),(1543,1630361895557636173),(1547,132506990485703),(1553,96218677100583),(1554,1108012517094400166),(1556,139100771729565),(1557,138554908508349),(1561,1581229),(1565,12550774955),(1569,1080994218401956011),(1573,1135012671898673308),(1580,7600923335263932358715),(1586,1139516821147631786),(1587,19193585678),(1588,1035949972367917153),(1595,8302034751047320739985),(1597,1396172513025007638),(1599,999912930018443339),(1601,8634076138875594662035),(1604,103366643785875),(1609,76171219020329538498928782),(1614,134697758548056),(1616,15772115115),(1617,927843788289327131),(1629,864790096045736000),(1632,999910180568653971),(1639,102816753819818),(1641,1139539913509036205),(1661,9113745542284175786150),(1663,1139543212648104124),(1667,1585329197751697487),(1668,202317723697255),(1677,114852565067384285721010205),(1678,139104060145757),(1679,129206576603278),(1681,85772107980828),(1682,102264782659642),(1684,131957033410728),(1685,15033630809),(1692,8855364996965891448886),(1694,1630361895557537869),(1696,11409866767),(1707,1612345298024603689),(1713,114363102445710),(1714,1765440743427858438),(1723,1974445),(1726,123709823729818),(1729,139104060448956),(1735,124806650757288),(1741,9298240006267967332527),(1756,247604330274300416515931127814),(1761,1612350795918622758),(1764,11437499272096421175318),(1766,1139513522210095258),(1774,1974465),(1777,6510313552),(1778,6510313497),(1780,6510280784),(1782,12215058455),(1786,102266795671575),(1806,1058467972988395667),(1817,126458938384589),(1822,123709823844560),(1827,123709823795354),(1831,1693417239149862968),(1833,117581244339748101895807014),(1836,10552240250873872351254),(1851,819740898450939932),(1858,8670811983992216232071),(1871,1080987069696835665),(1884,21475369016),(1888,1080962878159519856),(1892,157234122432526),(1901,76471642491624498616574016),(1910,71032878246906568029356166),(1916,129205234262170),(1917,1974441),(1924,132504036573200),(1936,1974417),(1950,1040445325121503367),(1953,1581225),(1954,842273747645841542),(1955,123157785288762),(1956,1657454962584379457),(1961,113810863341703),(1964,16108036305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34242e381df077d 0x762ad82a1054e 0x20f4011c5ff15b9 0x1dbc174801d005f) (w 0x21fc008863b0f1a 0x220c00d8887103a 0x36e202dc573001a 0xa841538d090b26)) (q (w 0x21fc31d876f0532 0x116c010802f103a 0x16c4428b4513be 0x220c44382d305d2) (w 0x18ec3c6801b0022 0xbe006864d0e96 0x1f9c3ea801d0fd5 0x3a202dc2a90fde))) (q (q (w 0x202c03ec11b028e 0x201c00e4083802a 0x20c03e89590fea 0x238c00a857300b6) (w 0xb4c31d876f05de 0xbc008800d0036 0x19840458c9c80b7 0x5bc274858d0b22)) (q (w 0x1f543f58d231a12 0x1f63f687ef0fce 0x1abc5b780211ac9 0x1fd4403851513be) (w 0x1d2c4ac8a11101a 0x20e15382990c9a 0x1f404181470315 0x18ec3b782a9054e)))) (q (q (q (w 0xbb417582ef05d2 0xbc02d82d311c6 0xbe006801b0022 0x18ec3b7801d11c5) (w 0x23bc42088db11ca 0xbc00682d30ae6 0xa9c6dc401d8036 0x8442088db0532)) (q (w 0x238c44582ed05d6 0x23ac28a8b6f13be 0x23bc326874b11ca 0x34017801d05a6) (w 0x14642a4401b8036 0x6c008863d0112 0x4600d8b23002a 0xa9c2cc859b0261))) (q (q (w 0x1e342f687b710a2 0x24fc31d855b0dce 0x21fc40e8883110e 0x340088b230c02) (w 0x5644e440118036 0x4ec25e87bf0cce 0x16842dd8cff0cba 0x80c76d401b802a)) (q (w 0xba409981010ffe 0x29c40fe81bb0036 0x4443b86111076 0xb2c570401b801a) (w 0x77c3b5401d8d42 0x1f7c6f28c0f003a 0xebc34988771042 0x1d2c6ab827d0eba))))) (q (q (q (q (w 0x3400888970c9a 0xdc369401d84a6 0x13416581db0d5a 0x1d2c6ab85750d42) (w 0x378a010c2530c9a 0x77c3b58d3d0782 0x94c00e80e50042 0x1d7443b88931042)) (q (w 0x19343a58d5704fa 0x760068011112e 0x224c0c381ef111d 0x122c000802f912e) (w 0x4400687df1812 0x16e00a8bee806f 0x16c1db82b318d1 0x41cd84c9097a))) (q (q (w 0xa3c13e875d0aea 0x1f600a8899157a 0x14141c9839b00b5 0xaba041c87703ba) (w 0x20c3b586050442 0x1f426484bd181e 0x22646ab801d006e 0x21dc410801b157a)) (q (w 0x1d2c2dd889f112e 0x1d7432586950c9a 0x76006801104fa 0x20ec0fe825b149d) (w 0x31201bc00d0c22 0x76c356816f018e 0x1a84010804d0596 0x19343a58d570aea)))) (q (q (q (w 0x25e432e402184a6 0xba4010858d00fb 0x1d7444f88931042 0x134c02d408984fa) (w 0x25411082468117 0x6e204ac6ad0f46 0x14e07d808b00a6 0x22646ab8089012a)) (q (w 0x744488037157a 0x225c43b88931042 0x19343c0874b113e 0x34008827d0eba) (w 0x6c01b8890803b 0x11f42f3401b8022 0x25c046816f0ac2 0xabc2f080170c0a))) (q (q (w 0x76c16386ad027a 0x15d4350804d0596 0x225c43b88931042 0xebc349863b0f1a) (w 0x9f43ae864d0f02 0x1da201bc899157a 0xdf442b84850192 0x1366f186131a7a)) (q (w 0xdc2c681df1a3a 0x227c2dd889305d2 0x226455e827d0eba 0xedc23e802e806f) (w 0xe6c26484bd00b6 0x9f43ae85750002 0x1ffa017c899157a 0x1414041810109be)))))) (q (q (q (q (q (w 0x112431b405b90ee 0x227c43b8101099a 0x8a41204083897a 0x4cc3d1813d002e) (w 0x1da438380830d5a 0x16c0268c0f0b3e 0x224c01b802f0b1a 0xebc34985bb10ee)) (q (w 0x9f43ae864b0d2a 0x22640068abd003a 0x76008889f0036 0x1a841638023055d) (w 0x8e1748899112e 0x1634017c07d113d 0x3443b82e90046 0x74448889f0036))) (q (q (w 0x14c43b40238022 0x9f43ae864d0f02 0x1584611838c806f 0x25400081bb00ce) (w 0x8c01b8133027a 0x2af444c801d1122 0x20841d786930036 0x3444b88771126)) (q (w 0x6da00dc011113e 0xeac2c2401d87e6 0x8c2c68d088047 0x184444880bb111e) (w 0x18ec3b788971136 0xde008800d0036 0x225c026cd091135 0x3400d863b0ede)))) (q (q (q (w 0x116431b40538022 0x3ec0dc84d30cae 0x163427a802e80b7 0x4cc0dd8586805f) (w 0x163402d802f05d2 0x21dc308803700a6 0xbe0068011113e 0x3ec08080590ffd)) (q (w 0x1d74326878110ee 0xe4a01bc01504fa 0x13ac00a806718fe 0x4f4033835d0762) (w 0x6141d78693006e 0x19343a5855b0a7e 0x10b444c8897157a 0x19343a5802f157a))) (q (q (w 0x4444f801b1136 0xb245df401b801a 0x180433485f5097a 0x2182017c01501f6) (w 0x2440698013003e 0x1634011888f02da 0x18440828103005e 0x6c43b88931042)) (q (w 0x1e0431d879d0e6a 0x5400680110c9a 0x69c23e85e8803f 0x25bc26184bf05ea) (w 0x21dc41086690bea 0x18ec3ce878d0c02 0x1c41148090806f 0x6ec447869102da))))) (q (q (q (q (w 0xdc2c685870046 0x7c356813d002e 0x21dc44988210c22 0x18ec39a801b112e) (w 0x3400883af0d26 0x10e45b987de803f 0x3743ff8e47028e 0x21dc07d8101039a)) (q (w 0xebc584863b0f3a 0x223c3898f088047 0x14c20f8d1e80a7 0x2244011813d00ce) (w 0x441d78693003e 0x225c5d8889a803f 0x4400d8601001a 0x1b4c19f85108047))) (q (q (w 0x1f7c112822112ee 0x166c21c829114b2 0x1ffc0178e470b32 0x208407d8101039a) (w 0x1e743b788771126 0x11d432687810c76 0x2f4411402f9122 0xe401a83c51976)) (q (w 0x3cc07b851103f6 0x43df89e102a2 0x347a01ac88f0e26 0x73401a8bd50826) (w 0x30c07380670fbe 0x224401786ad027a 0x393c23a828f0046 0x184400f889b127e)))) (q (q (q (w 0x6c300863d112e 0x1a4c31d879d0f1a 0x7e0068011075e 0x13ec2f484bf034d) (w 0x208401b859508fa 0x165c3c68735112e 0x88431d879d0c02 0x113417c402390ee)) (q (w 0xbe08082c9168e 0x224431e8b8900a5 0x8c017813d00ce 0x1d2c3c683791132) (w 0x2af439988970c9a 0x1e74300801f055e 0x224c43b801b0c76 0x3400883af0d26))) (q (q (w 0x393c2c780208047 0x2264011889b066e 0x1e343ae801f157a 0x224c410863b04fa) (w 0x18f4006889710ee 0x46008801b0c02 0x5ea00dcf470465 0x542748519086a)) (q (w 0xf1418a892c803f 0x54274808f0296 0x13d402081208043 0xec43d40238022) (w 0x11d43ee8991011e 0x10e422085bf023e 0x7c0dc84d3024a 0x220c008802310fa))))))) (q (q (q (q (q (q (w 0x7e00683af1612 0x6e43f84f50035 0xb4c1748f490cb9 0x221c00d887d09a6) (w 0x220c31d876f003e 0x6e008800d1116 0xa9c40c81eb1349 0x14b406b80d50542)) (q (w 0x10423e890f0652 0x18ec3c686e701f6 0xe2c402401f802a 0xe12011c0150372) (w 0x5f43fd402f89a6 0x5f443340359cee 0x13e409b403793a6 0x10401a80370b7e))) (q (q (w 0x8c21c8441005e 0x40407d8011003e 0x45a00fc3af1612 0x10e44c888bb0756) (w 0x35c25a84b710ea 0x1034485890f097a 0x18ec39a80fb09ea 0x5447283af1612)) (q (w 0x391c21c8b728073 0x232428c84d50fe6 0x40400f88130072 0x3ec00d83af1612) (w 0xa2a00fc015001a 0xe600a84b10cf2 0x401c80f50a75 0x2c42298647051e)))) (q (q (q (w 0x12d421c846d06ee 0x12f41de80c301ae 0x258c485852d121e 0x1e3439a810108fa) (w 0x6c1d78b090c76 0x7c006801101f6 0x27cc62c403b802a 0x23c3da82d30e76)) (q (w 0x203c51087d30ab6 0x18ec3b78101100a 0x204027882a80b3 0x230403288ad0756) (w 0x3ec080802f096e 0x27cc3f1404f802a 0x1ecc3f787eb038e 0x13c2928021028e))) (q (q (w 0x1c5400684b100b2 0x445b98441088a 0x3ec08080230872 0x4da010c3af1612) (w 0x8401a80370182 0x3ec00d81010076 0x10341194021803e 0x23bc46d88e509ea)) (q (w 0x67409a809a806b 0xee19c809e806f 0x51c01b88bb0746 0x11041cd8b730fe6) (w 0x135472384b70872 0x210440980351192 0x2c2400f802111ca 0x3400d8101075e))))) (q (q (q (q (w 0x6e00a80fb0022 0x2a0c32e85cb03a5 0x1a4091401f8b42 0xe433c81b28043) (w 0x440204035802a 0xd411a828c8073 0xd600a84b10cf2 0x21c2027cb6b0149)) (q (w 0x128a02cc47d01ea 0x2a4c0388b3f089a 0x36202dc90b16a6 0x21bc12382e9042a) (w 0xa84153805b1a3e 0xca41f984bd077a 0x219c4e689631216 0x206401087bb011e))) (q (q (w 0x37b45b580d110d2 0x5c0338b090e6a 0x37d41d78693027a 0x6c356863b0dce) (w 0x16e00680110072 0x84433808f0f75 0x21a443888190142 0x37b45b58a4301a2)) (q (w 0x1b9c0088df500b6 0x1a4c09e80170c76 0x3401c86ad075e 0x35c43a40218036) (w 0x6c01c86ad0042 0x17420d8d1e8037 0x12f41f9807a8043 0x24202dc90b09fe)))) (q (q (q (w 0x54634816d0026 0x543d081c28027 0x19600a841f1926 0x41c03dc3010ce9) (w 0x26c025809301aa 0x12e31d86e7006e 0xbfc04c8c7b0d0d 0x193449e86210d1e)) (q (w 0x2c8c01c802a80fb 0x1a64527401b8036 0x6d41c584df003e 0x34c430401f802a) (w 0x4e44f816d0026 0x41408187ff003e 0x224c41080fb0202 0x7e31d873510ee))) (q (q (w 0x84069816d113d 0x4038803510c2 0x7c356813d0186 0x18ec1d787350d26) (w 0x3443b88931042 0x2244008801b0052 0x258a00fc01b111e 0x224400f802194c2)) (q (w 0x185c33f401f8036 0xae00a80290756 0x64421c83ad10c1 0x14cc1e58e1d1282) (w 0x3ec1ae802b082a 0xeac2eb8a6b1a3e 0x7c00a80290102 0x7e006801b0022)))))) (q (q (q (q (q (w 0x5404d861b00b9 0x12dc1cd8036806b 0x3ec08087ff09aa 0xe600a88771042) (w 0xe4356804100b9 0x3444b8011111e 0x26aa01cc01b003e 0xa41ea8d1f0056)) (q (w 0x44006801f0072 0x11f44c8401f8036 0x4c00a838b0872 0x40408281030ffe) (w 0x21dc449882101f6 0x2c2431d8735112e 0x1044304013875e 0x1a4c008801316d6))) (q (q (w 0x4e006801b075e 0xae43080790321 0x20423e808501ae 0x147c0088013111e) (w 0x4e00d801f001a 0x40425a84d50ffd 0x1ffa01cc01501f6 0x3ec08080370416)) (q (w 0xe843df40379042 0x32c3ef80370e26 0x21dc410888f0136 0xde1d78693112e) (w 0x1f7c1d189770075 0x110426a8b73096e 0x40401c87ff0872 0xe600a889101f6)))) (q (q (q (w 0x20401c8b6b0055 0x2c240098891006e 0x7c28f83af0d26 0x34008801b10ee) (w 0x461de876c801b 0x12da009cabd0859 0x69400c401b8776 0x65c053401f82ba)) (q (w 0x21d41938d390286 0x2194434885f1032 0xebc38a863b0e6a 0x40c00f81e28057) (w 0xf6c356868f0086 0x35c11286210c9a 0x1f7469280cc803f 0xf6c03787bd0742))) (q (q (w 0x14dc00f887b01ae 0x142c63b84d8803f 0x3b241a68193006f 0x217c1d787fb0d26) (w 0x7c265826710ca 0x149200fc0150006 0x55401b4039829a 0x7c0fa4037802a)) (q (w 0xffc10b87ba803f 0xee00188651a72 0x40c13b815d024d 0xf6c356868f00e6) (w 0x1c629b82250c9a 0x4039c2050f79 0x1c41ed806f0107 0xa6c00c406f81ae))))) (q (q (q (q (w 0x188413b80430206 0x1a3c06b83db0d5a 0x21ec41282250c9a 0x6605f853700de) (w 0x64a021c47d0109 0xe0c077406f840a 0x11dc23d84690256 0xebc6f18de90e2a)) (q (w 0xec40c886910ca 0x64001801f10ce 0x7c200837a803f 0x66001801910ca) (w 0x541ed877d1bd1 0xd441ee85f0803f 0x61416f87dd02a6 0x11c0d58a5b044a))) (q (q (w 0x1a3c03380fb0bae 0x20432683db0d5a 0x3d1c1a3801e8077 0x3ec2eb81ab044a) (w 0x2041ed86ad00ce 0x35c00c803b09ea 0x54c181403b8002 0x53c03487ba80e3)) (q (w 0xa3c1bf80f301f2 0x118c2ff85cd0bd2 0x27c23684430172 0x206c1d1835d06d2) (w 0x19c51c83ed07de 0xc028881910d2 0x21600a83f30102 0x4b407982bb0615)))) (q (q (q (w 0xfbc40d8369016a 0x51404080031472 0x2b4c4384089802a 0x403f82070f76) (w 0x21476487fb0112 0x242c1f984bd077a 0x1c443389cd12c6 0x1cd406180d51bda)) (q (w 0x1a4c42f863b0f1a 0x6402883af1612 0x7a038c03b0006 0x219c4e6891b06ba) (w 0x1c458c87fb026e 0x641d7869310be 0x540b880030076 0x251421085f08033))) (q (q (w 0x17fc493401f80fe 0x6e00a801a8077 0x541f88a1b0341 0x1eec4e68ad280e3) (w 0xc31d8735040a 0xc4388001008e 0x40b0804680ff 0x21b203fc07f008f)) (q (w 0x21600c800302c2 0xee32d84390075 0x21600c80851181 0x1cd40b0805b0149) (w 0x22603f80030c76 0x4620180111bc5 0xa0a045c9cd01e9 0x6c1cd83ab040a)))))))) (q (q (q (q (q (q (q (w 0xea00dc8c501f6 0x6c01780230646 0x219c07d8611044a 0xebc38a8101100a) (w 0x175c456401b8006 0x35c633809b00ce 0x20a41d786930036 0x64001808910ce)) (q (w 0x6e04280fb00fe 0x57c02281db0579 0x5c42588f1019e 0x184438e802a8047) (w 0xebc349813d0046 0x15cc00d80190d5a 0x347a015c00300fe 0x2194102831f086e))) (q (q (w 0x21c40158b21027e 0x19c011886d1032 0x1a4c38a8b09027a 0x18ec1d786ad0e6a) (w 0x15cc00c80030c22 0x172011c01b00fe 0x18ec356873500b6 0x1fc00d80030046)) (q (w 0x8c14088668047 0x6c200dc01b0006 0x6c00040238912 0x27c30b83728037) (w 0x6a015c31f14d6 0x2b8c459401b840e 0x6c000402f8f92 0xee0018df48037)))) (q (q (q (w 0x10c43e40458036 0x4200dc0450036 0x1ab2008c63b0ede 0xec1ed806702ee) (w 0xec5f18082808b 0xebc349804510f6 0xc2fd8ac08077 0xaa022c0190036)) (q (w 0xc719842308d6 0x6c02286670032 0xdc08c402b802a 0x35c13384cb0ff6) (w 0x1a4c01d801b0006 0xc02e802b075e 0x396440140378056 0xb3c1748341029a))) (q (q (w 0xa3c0c281f70376 0x8946e48277040a 0x193434783af0d26 0x1ab4080864b0d2a) (w 0x594022c3db00ce 0xc35680010202 0x1fd404d405d8036 0xbc041c80300ff)) (q (w 0x6c0a983a10a4a 0x1ab407d83af0d26 0x20c01e402f8032 0x3ec080802f0072) (w 0x641d786ad0d26 0x2192017c05d0036 0xbc4368819006a 0xdc00c800300ba))))) (q (q (q (q (w 0x2fb2015c03b0056 0x104c22f86ad01f6 0x5fc040801f01ae 0x53426a850d0a16) (w 0x21ea00fc0150036 0x142c23a801f0906 0x220c00d814d09aa 0x54001885f0032)) (q (w 0xfc42c98a50803f 0x27546ab835d02de 0x1ac0468201168a 0x9d412782050f7a) (w 0x3fc0338a5b030a 0x6ac35683db0132 0x192c367808101ae 0x198c3ae864d0e96))) (q (q (w 0x64441881d10fe 0xac442800310be 0x2f8c039402f802a 0x1ff4017887b01ae) (w 0x1a4c42f8887003e 0xe200fc003075e 0x4dc06b86ad01f6 0x199a017c0030036)) (q (w 0xf6c07d806701c6 0x5400d80d70d5a 0x2c6410d8dec806b 0xc0c01a87fb1c66) (w 0xc00c83af0d26 0x4343e940358036 0x35c1ed8b1900ce 0x192c36783af0d26)))) (q (q (q (w 0x2c62015c0810056 0x54c01587fb1bda 0xc1d78693006a 0xae017801f0036) (w 0x11409c807f1945 0x1a4c06b86ad1632 0x7c00d8019075e 0x3b2200cc02b005e)) (q (w 0xac00c87fb00de 0xebc349801f005e 0x666ee80010006 0x341c1b181e10689) (w 0x6e23d847707fa 0x8cc242801101bd 0x541f440118046 0x8e00a84ba803f))) (q (q (w 0x12d2015c01507d9 0x5436c402f802a 0xde00a8b6c806b 0x28e201cc015152d) (w 0x5451f403b802a 0x11600a8b7e807b 0x1fc202ec0151981 0x54634406b802a)) (q (w 0x9600a802480df 0xe2a039c0150c9d 0x5422b407f802a 0x21600a8c828107) (w 0x19e2044c015125d 0x544e1408d802a 0x2460f98000802b 0x2049c1f10001)))))) (q (q (q (q (q (w 0x105c0004095963a 0x2667428000812f 0x204dc7d90001 0x1424000409d93c2) (w 0x28e66980008143 0x2053c2430001 0x158c00040b19e7a 0x2b60568000816b)) (q (w 0x205bcd9b0001 0x23400040b988a2 0x2ee5be8000811b 0x205eceed0001) (w 0x1d2c729400180e2 0x462ad864d0022 0x1efa006c0190019 0x224200cc9331392))) (q (q (w 0x1a402440218042 0x37b2024c64b12a2 0x1bc41540698742 0x200c5a888ba80df) (w 0xfc4724071915a 0x306162800c807f 0x163445b8d091165 0x32842c583ab16e2)) (q (w 0x19c0ce40c5801a 0x18442c5839b017a 0x319205ec00d1942 0x2474253804d0c56) (w 0x162c05b80bd000e 0x3145b8858d1942 0x1312026c00d0c22 0x225c460830f07fa)))) (q (q (q (w 0x1dbc062804d11c2 0x3430880b70c76 0x2ce059800c809b 0x1b940c28011112d) (w 0x224c44d88910052 0x32842b9863d0166 0x3d0c6c74011801a 0x2dc6508c330676)) (q (w 0x370c44b40bd801a 0x226c01486e5030a 0x4405b8513017a 0x1346508671126e) (w 0xec402f4011801a 0x15ac44787bf00ce 0x940468f530132 0x216444888970ab6))) (q (q (w 0x3465080110006 0x2d4c00d85008023 0x3ae429d89d300b6 0x1cd437383310ae6) (w 0x19c44c4863b0ede 0x328419082e08037 0xafc4364029801a 0x18ec37380110036)) (q (w 0x289c4f5816a8037 0x248c1d58001006a 0x3a7a000c00d1942 0x1dbc20c85c50e2e) (w 0x3442c863b0052 0x162c051858d0756 0x32843088b71016e 0x104006801b0022))))) (q (q (q (q (w 0x10400040118036 0x341d58a270c22 0xd7400e801e8003 0x2af41c9842d0736) (w 0x6e33889371132 0x197a00ec5fb01e1 0x30a426f807f0c1a 0x340888319002a)) (q (w 0x7e118800c802b 0x32014c2370019 0xc2400640358472 0x16e189800c809b) (w 0x3202fc3110019 0x1594006408d9942 0x28e08a800c8133 0x3205ec1130019))) (q (q (w 0xb7400640c58222 0x32616c800c818f 0x32065c30d0019 0xb9400640cd85c2) (w 0x346171800c819f 0x32069c3190019 0x8fc00640d585ce 0x36e61d800c81b3)) (q (w 0x3206ec1cb0019 0xb5c00640df847a 0x39618b800c81c7 0x32073c2db0019) (w 0x185400640e9948a 0x3be311800c81db 0x32079c3350019 0x258400640f58546)))) (q (q (q (w 0x3fe667800c81ef 0x32080c4190019 0x1740064045808a 0x40e6e6800c80bb) (w 0x32082cc890019 0x183c006406b80d6 0x42e455800c820f 0x3204dc09b0019)) (q (w 0xbcc00641098212 0x44646c800c821b 0x32089cef90019 0x21400641158c32) (w 0x45e28b800c810b 0x3208cc8590019 0x16cc00640a7814e 0x47e614800c8237))) (q (q (w 0x9ea090c6770019 0x2d400641238182 0x49648e800c816b 0x32093c5e50019) (w 0xcec006405580aa 0x4b6363800c8257 0x3205bc0b70019 0xc4006412f8712)) (q (w 0x2e605c800c8063 0x32098c85d0019 0x9e400641338346 0x4e67a2800c826b) (w 0x32031c0630019 0x304025400d8d3e 0x1f6060807c8097 0x218204ac0950141))))))) (q (q (q (q (q (q (w 0x3d404a40c185a6 0x19c09dc13101eb 0x4fe5b58c6701f6 0x23ac40686b51169) (w 0x310c2f586608283 0x47c26f89a700fe 0x22a03fc0c501a6 0x2012045c63d02c2)) (q (w 0x219c44889d30246 0x14ec091880e81a7 0x34c04588711136 0x74325807f0166) (w 0x15414f407f8022 0x31406581090117 0x26422281268197 0x3d0c21940998266))) (q (q (w 0x15606d80550213 0x47e43a83eb0ff5 0x32c02a80fb16d6 0x2fcc437405584da) (w 0x1d8402180d710ea 0x35c03e40cb8ce2 0x23bc29d807d96d6 0x20e4469889b11c2)) (q (w 0x48e325895110e2 0x20a44e9807d1191 0x219c46088bd1122 0x1f632589510196) (w 0x3141f9896301a5 0x1f41cd83570056 0x29c0b389eb0246 0x1cd44a8805501e2)))) (q (q (q (w 0x74008863b0c96 0xae03f80dd0376 0x29406b804301a5 0xac00a80b30c96) (w 0x12c5b54015803a 0x224441488ad1192 0x25440b0826d1182 0xac00a864b014a)) (q (w 0x16200ac011003a 0x192c4a880d3027e 0x7431e80f70166 0x27ac09d402b802a) (w 0x20408f881b018a 0x242c25e806b027e 0x10c09f88668087 0x18ec325873512a2))) (q (q (w 0xae0158015003a 0x3f2021c50100e1 0x84136847d01ae 0x1b9c06782e906ca) (w 0x2944a88bf10c76 0x4400a802b0c96 0xa3c0168284802b 0xba41cd893d0046)) (q (w 0x86406888ff030a 0x2f44618907143a 0xc409980250272 0x46400180410036) (w 0x20a00dc0dd0376 0x94003802b81ba 0x18408e8284805b 0xb407d80c701ce))))) (q (q (q (q (w 0x12e012875501b6 0x10c0a08d1b0819 0x12c01680c504c6 0x10408c863b0f3a) (w 0x230c5ec88c0805b 0x1f92021c671126e 0x59c252843916e6 0x12c406c807901da)) (q (w 0x22b41d78b090086 0x4428f801b005a 0x6e06e80150232 0x4e403780bd01a9) (w 0xa72016c0810062 0x943aa86e513ca 0x22b45ec88c2804b 0x19c449b80251182))) (q (q (w 0x6c01680410232 0x2242008c011002a 0x5613689d3127a 0x10ca00dc47d1525) (w 0x10e02d80259df6 0x6679082d30031 0x12e1d78b090035 0x105401c874f013d)) (q (w 0x59c025803993d6 0x10e42228441002a 0x44068812705d2 0x23428f801d01ba) (w 0x11042598546802b 0x2677d80390012 0x2052012c4c10049 0x10e42a380251e42)))) (q (q (q (w 0x18ec39a80c50036 0x59c00483af1612 0x7406e8015017a 0x2340088d770a3e) (w 0x6c5b588668037 0x5407d864b12a2 0x7477d810c802b 0x4400a80c701c6)) (q (w 0xb4c00c8890802b 0x6e09880ac8033 0x2182012c12114e1 0x1bc44a8867516d6) (w 0x12e2d380f08073 0x1e1c0338299080d 0x3bec6ee80951976 0x377401c864a80ab))) (q (q (w 0x33406a82e901f6 0x1662f780f08073 0x7401c80350159 0x22ea00ac011002a) (w 0x226201fc8c9007e 0x24e2035c2d30726 0x1e607d80719e42 0xa1203ec0b50229)) (q (w 0x3fc0ba80b90eaa 0x4040668025065e 0x1f405180bd1aee 0xc0468efb022e) (w 0xd5c1cd806a804b 0x26c0dd82e90122 0xc018802d0082 0x1ae0088015004a)))))) (q (q (q (q (q (w 0xba4021805f0031 0x40406a80d10a5e 0x1ac0018d771df6 0xb200cc0150022) (w 0xa12016c03102ce 0x14c471828f00c2 0x254400180fb0126 0x28c05e802d0c96)) (q (w 0x3bec6bb81010032 0x1bc00680150022 0x35dc00c80a3017a 0x3600880151df6) (w 0x43c4488b671009 0x314790800d007e 0x28c05e802d0006 0x3600a80110032))) (q (q (w 0x3540b489eb01e9 0x252008c0f30262 0x35c0604015975e 0x66174806707b6) (w 0xb600780e50209 0xfe269855f1af9 0x5fc04f836b1ac5 0x133c2208e4680a7)) (q (w 0x38cc4f5805280cf 0x4008851f0132 0x4600680670102 0x116022804b0139) (w 0x4bc05b85a30269 0x4b414f81e7015a 0x44c098831d008a 0x116006808d022a)))) (q (q (q (w 0x352025c0dd0131 0x147c025806b80b2 0x4ea037c01d008a 0x1bc011805780ae) (w 0x12c07980d502d2 0x8e00e80450a3e 0xebc23a8b091525 0x35f41d983c31c7a)) (q (w 0x1be01e843909a6 0x1f66be8bfd1c79 0xb4c2d8849512f1 0x12f431d86e712e2) (w 0x30c1d8847280ff 0x24c1cb803305a6 0x16dc0c08a2f182e 0x135426884d900fe))) (q (q (w 0x2c24549847500fa 0x13d406882e9075e 0x1bc01e843900ce 0x340088045000a) (w 0x16400e80230116 0x1140118005007a 0x1ac048801d0022 0x1140118005007a)) (q (w 0x1e22002c01d0022 0x1ec43a401181c6 0x8e43081370ff6 0x1efa019cc2b09d9) (w 0x21d2022c88f0e26 0x197202cc86f13fa 0x39c2698e331886 0xa7c5b5802280cf))))) (q (q (q (q (w 0x14c22085470966 0x2f4719813313d6 0xebc349851f01f6 0x19c063864b0de2) (w 0x34002801d0002 0x2f4004813280a7 0x1402980c701b6 0x26000851f003a)) (q (w 0x86c1c3807702ad 0x134c0cd809f0aba 0x14e27080b30c06 0x3d0c76082b50029) (w 0x19e0958c3313ae 0x192c14086f10045 0x314719805300ce 0x7400280fb001a))) (q (q (w 0xe2011c0010012 0x8c6bb8055006a 0x7400280fb0012 0x24e403486ac8013) (w 0x1400480fb003b 0xcc0664005801a 0x4e1d880128013 0x44409c861114d9)) (q (w 0x340138063022a 0x101a011c08d000a 0x2764043808f146e 0x28c1ef882314ba) (w 0x340138003017a 0x8c07d8001000a 0x18da000c005004a 0x8e26981b90886)))) (q (q (q (w 0x8c012c2d3066d 0x310c04d82e90006 0x354099800d1c66 0x10401880810272) (w 0xb2013c001000a 0x192016c05b1df6 0x354099802d0122 0xc4040809b0272)) (q (w 0x352016c00d000a 0xb401340338202 0x129424c40278002 0xd3c07185e30096) (w 0x115432e86570dd6 0x35f403e860d0766 0x147c002800d09a6 0x92016c0dd007a))) (q (q (w 0x14001809b05d2 0x9c28f804b005a 0x20c08340358002 0x3740168035000e) (w 0x4013851f000a 0x22402b8082805b 0xb408880d501be 0xb60028001004e)) (q (w 0xa12019c6550065 0x24c77d80a101d2 0x20c05480df0122 0x36c0028041007a) (w 0x4013802d01ba 0x33c62580d4804f 0x3bec0198003022e 0x14006802d004e))))))))) (q (q (q (q (q (q (w 0x126425884a4804f 0xd3c1aa803700e6 0x2f46c181330b6a 0x31c06d8001000a) (w 0xb6006802701ce 0x1a4c09e80170d59 0x3ae40094017875e 0x1ab40618285051e)) (q (w 0x2f409987550062 0x9c06380fb0006 0x19c449b864b0de2 0xa12019c001000a) (w 0x1d408540358752 0xb401984b1020e 0x374000851f000a 0xd4022402d804e))) (q (q (w 0x1a4c00186ad0186 0x3c8432586f1075e 0x3ec05e81330062 0xb40498027018e) (w 0x5d400a402d800a 0xb4c00940158062 0xb400180cd05d2 0x40028671126e)) (q (w 0x7c06487888027 0x28c00a8012803f 0x1a4c01680fb017a 0x3432a801f075e) (w 0x560028001004e 0x155a00fc06101dd 0x543d6801f163e 0x3ec28f800d0caa)))) (q (q (q (w 0x560008005004e 0xc44cb80ab0e81 0x28c06682e90026 0x4640168027017a) (w 0x4e0008005002a 0xebc3498d410279 0x28c09c401f8eaa 0x9c01680fb003e)) (q (w 0x22009c0050026 0x4c25880d9045a 0x428f8005002a 0x16c1c04009805a) (w 0xc32a80cd05d2 0x3e402487be8027 0xde42ed8c0f1e42 0x2af400b8601168e))) (q (q (w 0x225c4498899113e 0xc17483211042 0x24dc31d878d01f6 0x19343c086710ec2) (w 0x4c01380cd0082 0x401680091df6 0x2405a800d000a 0x1340844001800a)) (q (w 0x3aa002c0db0007 0xcda004c7170cea 0x10cc081805906ca 0x192c37880050012) (w 0x344174811501b6 0xc06840058016 0xa6449e400381b6 0x344174833700b2))))) (q (q (q (q (w 0x1ebc08d8023022a 0x160028003022a 0x27ac6b18f590aa5 0x4cc004c39906da) (w 0x454000851b000a 0x82002c001017e 0x14015400d85a6 0xba40064013822a)) (q (w 0x3606880050006 0x37401e8443007d 0x141748025022a 0x4c0068003022a) (w 0x35400080bf01a2 0x1604680468007 0xec006cd2919f5 0x25c014813306da))) (q (q (w 0x9dc0c280911e86 0x144f9860b0692 0x38c10e864b0d9e 0x1604680010006) (w 0x27ac01d81790019 0x4cc124839906da 0xba006c08d0002 0x38452c84bd0872)) (q (w 0x1e04438886f10ea 0x18ec32680050f3a 0x2340598003043a 0x4cc00680ba800b) (w 0x36046851b0002 0x1604680050055 0x36c00280290211 0x1600080bf0006)))) (q (q (q (w 0x34014808d0021 0x219a008c0db0006 0xe6c06540138292 0x1b3c009805d0016) (w 0x2e04681bb0c96 0x4e1b4856d19f5 0x4c00ac4d9005d 0x4c61280148027)) (q (w 0x2c057808d0a36 0xa421989ff0022 0x38c002800d01b6 0x160008003043a) (w 0x2e04680dd0106 0x1400580af0079 0xe046800301ba 0x2fa002c08d0055))) (q (q (w 0x3a001c0010006 0x3d0c09881251866 0x6409d400b8006 0x2fc0058003019e) (w 0x2e6ee80038002 0x27ac2a985cf1ac5 0x1cda006c39906da 0x227c448893308fa)) (q (w 0x219c2638736801f 0x4643a87fb139a 0x173c07885451ac5 0xd5c1d181ed0582) (w 0x23400080910126 0x344001808d0a36 0xc77d84330206 0x34099802901b6)))))) (q (q (q (q (w 0xc0008efb0866 0x4e046851b01b6 0x16ac394854f001d 0x3c840ad8c091a56) (w 0x17c09482e90022 0x36c77d843304ca 0x14417e85aa801f 0xe7426c85bf08ea)) (q (w 0x1c0428443001e 0xf40218439000a 0x37406d80030002 0x344046800b0026) (w 0x10cc0148004800f 0xc00980071df6 0x6c06a800581b6 0x405f80050006))) (q (q (w 0x2405e81328007 0x23428d80030002 0x1a4c00e804e800b 0x1407d8007875e) (w 0x3403840058006 0x3ec00080bd0266 0x14046851b0006 0x206a002c001017e)) (q (w 0x28c00380b10502 0xc07d8001017a 0x5cc02a4007800a 0x3ec05e80a302ea) (w 0x1c00180010162 0x1e40014005800a 0x40368005000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h23 h31 h43 h55 h59 h60 h61 h79 h88 h95 h97 h107 h109 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3947,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u88 Z1214 88),Z2021,(R u60 Z2966 60)⟩,⟨⟨Z342,Z4058,Z342,Z342⟩,Z1381,(R u60 (R u43 Z2231 43) 60),Z3319⟩,⟨(R u15 Z621 15),Z1516,Z2472,Z3642⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),Z2736,Z3837⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1242,Z2046,(R u127 Z3055 127)⟩,⟨⟨(R u65 Z440 65),Z4085,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u60 Z1407 60),(R u109 Z2306 109),Z3452⟩,⟨Z700,Z1541,(R Z2538 u97 97),Z3706⟩,⟨Z967,(R Z1877 u45 45),Z2781,Z3875⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,Z1277,(R u109 Z2096 109),Z3195⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,(R Z1445 u124 124),Z2342,Z3524⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R Z1046 u23 23),(R u34 Z1922 34),(R (R Z2881 u24 24) u55 55),Z3906⟩⟩,⟨⟨⟨Z287,Z4035,Z287,Z287⟩,(R u82 Z1325 82),(R u98 Z2160 98),(R Z3229 u128 128)⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4154,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,(R (R Z1495 u95 95) u125 125),Z2367,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1754 43),(R u60 Z2656 60),Z3806⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z1983 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 Z1218 88),Z2028,(R u60 Z2977 60)⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,(R Z1390 u95 95),(R u60 Z2240 60),Z3325⟩,⟨Z650,Z1527,Z2483,Z3661⟩,⟨(R Z938 u23 23),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1254,Z2053,(R u60 Z3085 60)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u60 Z1413 60),(R u109 Z2313 109),Z3464⟩,⟨Z715,Z1547,(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨(R u18 Z974 18),(R u109 Z1887 109),Z2788,Z3882⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4019 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1285,Z2117,(R Z3199 u61 61)⟩,⟨⟨(R u15 Z518 15),Z4140,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1453,Z2348,Z3572⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),Z2635,Z3784⟩,⟨Z1059,(R u98 Z1938 98),(R Z2885 u24 24),Z3912⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4042,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1337,(R u43 Z2179 43),(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨(R Z588 u16 16),Z4159,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1500,Z2371,Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),Z1778,Z2679,Z3816⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2005 u119 119),Z2947,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3958,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 Z1225 88),Z2034,Z2998⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,Z1395,Z2267,Z3335⟩,⟨(R u109 Z654 109),Z1532,(R Z2487 u128 128),Z3683⟩,⟨Z951,(R u98 Z1838 98),Z2756,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1262,Z2057,(R u60 Z3091 60)⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,Z1423,(R (R u109 Z2323 109) u125 125),Z3489⟩,⟨Z722,Z1606,(R u98 (R u82 Z2583 82) 98),Z3747⟩,⟨(R u82 Z1000 82),(R u109 Z1898 109),Z2799,Z3886⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4026 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3220⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4144,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,(R (R Z1470 u31 31) u61 61),(R u109 Z2357 109),Z3581⟩,⟨Z821,(R u98 Z1736 98),(R Z2642 u119 119),Z3793⟩,⟨Z1069,(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4046,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u43 Z2195 43) u47 47) u59 59),(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,Z1504,(R u127 Z2416 127),Z3619⟩,⟨(R u82 Z901 82),(R (R Z1794 u97 97) u107 107),(R Z2699 u124 124),Z3827⟩,⟨(R u88 Z1156 88),(R Z2010 u119 119),Z2954,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 Z1231 88),Z2042,(R Z3013 u124 124)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u60 Z1401 60),(R (R Z2273 u107 107) u124 124),Z3385⟩,⟨Z671,Z1536,Z2512,Z3690⟩,⟨Z961,Z1850,Z2767,Z3866⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,Z1268,Z2064,(R u60 (R Z3095 u59 59) 60)⟩,⟨⟨Z489,Z4111,Z489,Z489⟩,Z1432,(R (R u109 Z2327 109) u125 125),Z3496⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2597,Z3760⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),Z2805,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4030 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1479,(R u109 Z2362 109),Z3589⟩,⟨(R Z825 u79 79),(R u98 Z1742 98),Z2647,Z3800⟩,⟨Z1076,Z1965,Z2922,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z330,Z4051,Z330,Z330⟩,Z1369,(R u60 (R u43 Z2226 43) 60),(R u63 Z3273 63)⟩,⟨Z617,Z1512,(R Z2456 u47 47),Z3635⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u88 Z1210 88),Z2016,(R Z2961 u125 125),(R Z3943 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 Z1215 88),Z2025,(R u60 Z2968 60)⟩,⟨⟨Z345,Z4059,Z345,Z345⟩,Z1383,(R u60 (R u43 Z2233 43) 60),Z3321⟩,⟨(R u15 Z630 15),Z1519,Z2476,Z3644⟩,⟨(R u82 (R Z916 u66 66) 82),Z1824,Z2745,Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3988,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1247,Z2047,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u60 Z1410 60),(R u109 Z2307 109),Z3460⟩,⟨Z701,Z1542,(R Z2539 u97 97),Z3716⟩,⟨Z970,(R u109 Z1880 109),Z2782,Z3876⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4016,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1280,(R u109 Z2097 109),Z3196⟩,⟨⟨Z512,Z4136,Z512,Z512⟩,(R Z1446 u124 124),Z2343,Z3553⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3771⟩,⟨Z1051,(R u98 Z1932 98),(R (R Z2882 u24 24) u55 55),Z3909⟩⟩,⟨⟨⟨Z288,Z4036,Z288,Z288⟩,(R u82 Z1329 82),Z2166,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4155,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R (R Z1496 u95 95) u125 125),Z2368,Z3604⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z1763 43),(R u60 Z2664 60),Z3809⟩,⟨(R u82 Z1107 82),(R (R Z1984 u47 47) u55 55),Z2941,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1222 88),Z2029,(R u60 Z2978 60)⟩,⟨⟨(R u88 Z387 88),Z4064,(R u88 Z387 88),(R u88 Z387 88)⟩,(R Z1392 u95 95),(R u60 Z2242 60),Z3327⟩,⟨(R u109 Z651 109),Z1528,(R Z2484 u128 128),Z3670⟩,⟨(R Z940 u23 23),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1256,Z2054,(R u60 Z3086 60)⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u60 Z1414 60),(R u109 Z2315 109),Z3465⟩,⟨Z719,Z1548,(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨(R u18 Z985 18),(R u109 Z1892 109),Z2789,Z3883⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4020 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1286,(R u34 Z2119 34),(R Z3200 u61 61)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4141,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1455,(R Z2351 u45 45),Z3575⟩,⟨Z818,(R u34 Z1720 34),Z2636,Z3787⟩,⟨Z1063,(R u98 Z1942 98),Z2897,Z3913⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4043,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1341,(R u43 Z2185 43),(R u63 Z3266 63)⟩,⟨⟨(R Z590 u16 16),Z4161,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1501,Z2374,Z3616⟩,⟨(R u82 (R u65 Z866 65) 82),Z1779,Z2680,Z3817⟩,⟨(R u82 Z1119 82),(R Z2007 u119 119),Z2948,Z3934⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u88 Z1226 88),Z2039,Z3001⟩,⟨⟨(R u1 Z417 1),Z4071,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u60 Z1398 60),(R (R Z2270 u107 107) u124 124),Z3337⟩,⟨(R u109 Z663 109),Z1533,Z2488,Z3684⟩,⟨Z952,(R u98 Z1839 98),Z2757,Z3862⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1264,Z2059,(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,Z1425,(R u109 Z2324 109),Z3491⟩,⟨Z723,(R (R Z1628 u24 24) u31 31),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u88 (R u82 Z1007 82) 88),(R Z1901 u97 97),Z2800,Z3895⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4027 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3222⟩,⟨⟨(R u15 Z529 15),Z4145,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2358 109),Z3582⟩,⟨Z822,(R u98 Z1737 98),(R Z2643 u119 119),Z3794⟩,⟨Z1070,(R u98 Z1950 98),Z2912,Z3918⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4047,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1364 u31 31) u59 59),(R (R (R u43 Z2196 43) u47 47) u59 59),(R u63 (R u60 Z3270 60) 63)⟩,⟨Z614,Z1507,(R u127 (R u109 Z2422 109) 127),Z3620⟩,⟨(R u82 Z902 82),(R (R Z1796 u97 97) u107 107),Z2700,Z3828⟩,⟨(R u88 Z1158 88),Z2011,Z2958,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 Z1234 88),Z2043,(R Z3015 u124 124)⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u60 Z1403 60),(R (R Z2274 u107 107) u124 124),Z3434⟩,⟨Z677,Z1538,Z2513,Z3697⟩,⟨Z962,Z1852,Z2768,Z3868⟩⟩,⟨⟨⟨Z185,Z4010,Z185,Z185⟩,Z1271,(R u43 Z2067 43),(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z491,Z4113,Z491,Z491⟩,Z1437,(R (R u109 Z2328 109) u125 125),Z3500⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u88 Z1643 88),Z2604,Z3762⟩,⟨Z1023,(R u34 Z1911 34),Z2859,Z3901⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4031 u23 23),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1481,(R u109 Z2363 109),Z3591⟩,⟨(R Z827 u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2652 60),Z3801⟩,⟨(R u18 Z1081 18),Z1971,(R (R Z2933 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨Z332,Z4053,Z332,Z332⟩,Z1370,(R u43 Z2228 43),(R u63 Z3274 63)⟩,⟨Z618,Z1513,(R (R Z2458 u16 16) u47 47),Z3637⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3832⟩,⟨(R u88 Z1211 88),Z2017,(R Z2963 u125 125),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1216 88),Z2026,(R u60 Z2969 60)⟩,⟨⟨(R Z347 u79 79),Z4060,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1388 u95 95),(R u60 Z2235 60),Z3323⟩,⟨(R u15 Z632 15),Z1520,Z2479,Z3651⟩,⟨Z917,(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3993,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1248,Z2051,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1411,(R u109 Z2309 109),Z3462⟩,⟨Z710,Z1545,Z2541,Z3719⟩,⟨(R u18 Z972 18),Z1881,Z2783,Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4017 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1282,(R u109 Z2109 109),Z3197⟩,⟨⟨(R u15 Z513 15),Z4137,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1447,Z2344,Z3559⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),Z2628,Z3773⟩,⟨Z1053,(R u98 Z1936 98),(R (R Z2883 u24 24) u55 55),Z3910⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4038,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1331 82),(R u43 Z2172 43),(R u127 Z3258 127)⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,(R (R Z1497 u95 95) u125 125),Z2369,Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),(R u43 Z1764 43),(R u60 Z2665 60),Z3810⟩,⟨(R u82 Z1109 82),Z1985,Z2942,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1223 88),Z2030,Z2990⟩,⟨⟨Z392,Z4065,Z392,Z392⟩,(R Z1393 u95 95),(R u60 Z2243 60),Z3328⟩,⟨Z652,Z1529,(R Z2485 u128 128),Z3680⟩,⟨Z948,(R u98 Z1836 98),Z2753,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1259,Z2055,(R u60 Z3087 60)⟩,⟨⟨(R u65 Z450 65),Z4105,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1415,(R u109 Z2317 109),Z3467⟩,⟨Z720,Z1551,(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨(R u88 (R u82 Z997 82) 88),(R u109 Z1893 109),Z2793,Z3884⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4022 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1288,(R u34 Z2122 34),(R Z3201 u61 61)⟩,⟨⟨(R u43 Z522 43),Z4142,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1464,(R Z2354 u45 45),Z3578⟩,⟨Z819,(R u34 (R Z1729 u2 2) 34),Z2640,Z3789⟩,⟨Z1064,(R u98 Z1943 98),(R u88 Z2901 88),Z3914⟩⟩,⟨⟨⟨Z307,Z4044,Z307,Z307⟩,Z1344,(R (R (R u43 Z2191 43) u47 47) u59 59),(R u63 Z3267 63)⟩,⟨⟨Z592,Z4162,Z592,Z592⟩,Z1502,Z2375,Z3617⟩,⟨(R u18 Z891 18),Z1791,Z2683,Z3823⟩,⟨(R u82 Z1120 82),(R Z2008 u119 119),Z2952,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3981 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 Z1227 88),Z2040,Z3010⟩,⟨⟨(R u1 Z420 1),Z4072,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1399,(R Z2271 u107 107),Z3339⟩,⟨(R u109 Z664 109),Z1534,Z2499,Z3686⟩,⟨Z953,(R u98 Z1840 98),Z2761,Z3863⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,Z1265,Z2060,(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,Z1426,(R (R u109 Z2325 109) u125 125),Z3493⟩,⟨(R u15 Z735 15),(R (R Z1629 u16 16) u31 31),(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u88 (R u82 Z1008 82) 88),Z1905,Z2802,Z3896⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4028 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3223⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4146,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,(R (R Z1473 u31 31) u61 61),(R u109 Z2359 109),Z3586⟩,⟨Z823,(R u98 Z1739 98),(R Z2645 u119 119),Z3797⟩,⟨Z1072,Z1958,Z2920,Z3920⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4049,(R Z323 u23 23),(R Z323 u23 23)⟩,(R (R Z1366 u31 31) u59 59),Z2223,(R u63 (R u60 Z3271 60) 63)⟩,⟨Z615,Z1509,Z2435,Z3632⟩,⟨(R u82 Z903 82),Z1799,(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u88 Z1161 88),Z2013,(R Z2959 u125 125),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3985,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2044,Z3016⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u60 Z1404 60),(R u109 Z2303 109),Z3439⟩,⟨Z681,Z1539,Z2525,Z3699⟩,⟨Z963,Z1868,Z2778,Z3873⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4011,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1273,(R u43 Z2080 43),Z3177⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,(R Z1442 u124 124),Z2329,Z3503⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u88 Z1646 88),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨Z1032,(R u34 Z1916 34),Z2871,Z3902⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4033 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1322 82),(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4152,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1490,(R u109 Z2364 109),Z3593⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2653,Z3803⟩,⟨(R u18 Z1083 18),(R (R Z1979 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z333,Z4056,Z333,Z333⟩,Z1371,(R u60 (R u43 Z2229 43) 60),Z3317⟩,⟨(R u15 Z619 15),Z1514,(R (R Z2459 u16 16) u47 47),Z3639⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2732,Z3833⟩,⟨(R u88 Z1212 88),Z2019,(R Z2964 u125 125),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1217 88),Z2027,Z2971⟩,⟨⟨(R Z348 u79 79),Z4061,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1389 u95 95),(R u60 Z2239 60),Z3324⟩,⟨(R Z643 u45 45),Z1521,(R Z2482 u128 128),Z3654⟩,⟨Z926,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3848⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1251,Z2052,(R (R Z3068 u107 107) u124 124)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u60 Z1412 60),(R u109 Z2311 109),Z3463⟩,⟨Z713,Z1546,(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R u18 Z973 18),(R u109 Z1886 109),Z2787,Z3881⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4018 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1283,(R (R Z2114 u97 97) u107 107),(R Z3198 u61 61)⟩,⟨⟨(R u15 Z517 15),Z4138,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1452,Z2345,Z3560⟩,⟨Z816,(R u34 (R u1 Z1668 1) 34),Z2634,Z3774⟩,⟨Z1058,(R u98 Z1937 98),(R (R Z2884 u24 24) u55 55),Z3911⟩⟩,⟨⟨⟨Z300,Z4041,Z300,Z300⟩,(R u82 Z1332 82),(R u43 Z2174 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z575,Z4158,Z575,Z575⟩,(R (R Z1499 u95 95) u125 125),Z2370,Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2670,Z3813⟩,⟨(R u88 (R u82 Z1113 82) 88),Z1997,Z2946,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1224 88),Z2031,Z2997⟩,⟨⟨Z401,Z4067,Z401,Z401⟩,Z1394,Z2262,Z3333⟩,⟨(R u109 Z653 109),Z1530,(R Z2486 u128 128),Z3682⟩,⟨Z950,(R u98 Z1837 98),Z2755,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1260,Z2056,(R u60 Z3090 60)⟩,⟨⟨(R u65 Z452 65),Z4106,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1421,(R u109 Z2320 109),Z3488⟩,⟨Z721,Z1552,(R u98 (R u82 Z2577 82) 98),Z3746⟩,⟨(R u82 Z998 82),Z1894,Z2794,Z3885⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4025 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),(R u34 Z2125 34),Z3203⟩,⟨⟨(R u15 Z524 15),Z4143,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1469 u31 31) u61 61),(R u109 Z2356 109),Z3579⟩,⟨Z820,(R u98 Z1735 98),(R Z2641 u119 119),Z3791⟩,⟨Z1065,(R u98 Z1944 98),(R u88 Z2904 88),Z3915⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4045,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1349,(R (R (R u43 Z2193 43) u47 47) u59 59),(R u63 Z3268 63)⟩,⟨⟨Z612,Z4164,Z612,Z612⟩,Z1503,(R u127 (R u109 Z2411 109) 127),Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1793 u97 97) u107 107),(R Z2697 u124 124),Z3826⟩,⟨(R u82 Z1121 82),(R Z2009 u119 119),Z2953,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3982 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1228 88),Z2041,(R Z3012 u124 124)⟩,⟨⟨(R u1 Z421 1),Z4073,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1400,(R (R Z2272 u107 107) u124 124),Z3341⟩,⟨(R Z665 u79 79),Z1535,Z2511,Z3688⟩,⟨Z960,(R u98 Z1841 98),Z2762,Z3864⟩⟩,⟨⟨⟨Z176,Z4008,Z176,Z176⟩,Z1267,Z2063,(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,Z1428,(R (R u109 Z2326 109) u125 125),Z3495⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R Z1630 u16 16) u24 24) u31 31),Z2594,Z3759⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u34 Z1906 34),Z2804,Z3899⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4029 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1305 18),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4147,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1478,(R u109 Z2361 109),Z3587⟩,⟨(R Z824 u79 79),(R u98 Z1740 98),(R Z2646 u119 119),Z3799⟩,⟨Z1074,Z1959,Z2921,Z3921⟩⟩,⟨⟨⟨Z329,Z4050,Z329,Z329⟩,(R (R Z1367 u31 31) u59 59),(R u43 Z2224 43),(R u63 Z3272 63)⟩,⟨Z616,Z1510,Z2446,Z3633⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R (R Z1181 u95 95) u119 119),Z2014,(R Z2960 u125 125),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1236,Z2045,(R Z3017 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1406,(R u109 Z2304 109),Z3445⟩,⟨(R Z694 u16 16),Z1540,(R Z2537 u97 97),Z3703⟩,⟨Z964,(R Z1874 u45 45),Z2779,Z3874⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4012,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1274,(R Z2089 u45 45),Z3194⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,(R Z1443 u124 124),Z2341,Z3505⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u88 Z1649 88),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z1043,(R u34 Z1917 34),(R Z2880 u55 55),Z3903⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u82 Z1323 82),(R u98 Z2158 98),(R Z3228 u125 125)⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4153,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,(R Z1494 u95 95),(R u109 Z2365 109),Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u43 Z1751 43),(R u60 Z2655 60),Z3805⟩,⟨(R u18 Z1094 18),(R (R Z1982 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨Z336,Z4057,Z336,Z336⟩,Z1376,(R u43 Z2230 43),Z3318⟩,⟨(R u15 Z620 15),Z1515,(R (R Z2460 u16 16) u47 47),Z3641⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),Z2733,Z3835⟩,⟨(R u88 Z1213 88),Z2020,Z2965,Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
