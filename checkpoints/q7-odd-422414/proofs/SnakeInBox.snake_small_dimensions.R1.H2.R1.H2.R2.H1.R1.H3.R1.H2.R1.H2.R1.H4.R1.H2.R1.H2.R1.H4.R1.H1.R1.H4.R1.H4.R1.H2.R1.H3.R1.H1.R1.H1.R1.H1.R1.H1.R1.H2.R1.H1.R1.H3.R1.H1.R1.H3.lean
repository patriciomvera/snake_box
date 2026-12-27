import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677769774) (lf 90119) (lf 90119)) (lf 127005875314855) (lf 129206375243915) (lf 136905641320661)) (node (node (lf 43431850270727) (lf 15436914790) (lf 43431850270727) (lf 43431850270727)) (lf 25841409253391) (lf 12470512450370236071954) (lf 3309863)) (node (lf 100615582834835) (lf 1396146674501828646) (lf 123709890977949) (lf 3342697)) (node (lf 8117414157133615890572) (lf 499765) (lf 136905372803303) (lf 133051108442136))) (node (node (node (lf 10134560903) (lf 16107618358) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 7315628109) (lf 136905574121656)) (node (node (lf 113811198697611) (lf 16242311282) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 7852433429) (lf 3522871)) (node (lf 828750302635278484) (lf 31339772813337) (lf 6375989279) (lf 3187075)) (node (lf 2214846481) (lf 680003) (lf 1630362445917274154) (lf 136349911810076))) (node (node (node (lf 900812294115631238) (lf 15033172035) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 3293443)) (node (lf 3422740499) (lf 102816619602099) (lf 53332287332377) (lf 3227973)) (node (lf 85231410240267290920763402) (lf 136901614297241) (lf 106994141352965631956762658) (lf 9663963152)) (node (lf 1335331) (lf 13893181639) (lf 1974479) (lf 16643981342))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 132506252353743) (lf 3391773)) (node (lf 10182981059645284720658) (lf 3825639445) (lf 120960977551514) (lf 3293523)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 1876137) (lf 13490512009) (lf 1666395641519685682) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 16107552814) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 129207314768011) (lf 1117027413064843444)) (node (node (lf 25840603750411) (lf 1966309) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 133605361361107) (lf 3359023)) (node (lf 12282175639) (lf 101717107957927) (lf 123709890863261) (lf 3309933)) (node (lf 10551960966121102983190) (lf 103916399599773) (lf 136905372803241) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 12416524425) (lf 13758980237) (lf 7852499005)) (node (lf 927837190347636870) (lf 797232803100295312) (lf 16443482325) (lf 3473723)) (node (lf 1269787) (lf 66524279136297) (lf 12986944728738600517712) (lf 3416479)) (node (lf 2214830097) (lf 1679561) (lf 1941613) (lf 12214255646))) (node (node (node (lf 2885804043) (lf 1966147) (lf 2885804043) (lf 2885804043)) (lf 129205167038635) (lf 936862535504150670) (lf 3482023)) (node (lf 5570453523) (lf 102816619585683) (lf 1794139) (lf 3162439)) (node (lf 120407060603027) (lf 1116994424628740264) (lf 1876069) (lf 102264245534736)) (node (lf 811043) (lf 13893165191) (lf 1925295) (lf 12215148598))) (node (node (node (lf 9887797121270329483274) (lf 128657491050586) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234445) (lf 123709085556881) (lf 3440927)) (node (lf 99516339658901) (lf 12685058227) (lf 53332555817037) (lf 3490139)) (node (lf 121508719730843) (lf 103366643826842) (lf 15638257863) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 1044949476249747592) (lf 134706483585203) (lf 1966115)))) (node (node (node (node (lf 89070240874630) (lf 12214362166) (lf 89070240874630) (lf 89070240874630)) (lf 3825541159) (lf 1053962173263995018) (lf 1693419988130267224)) (node (node (lf 43432789794823) (lf 16644874360) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 133605361344659) (lf 3211569)) (node (lf 1253401) (lf 828762948696850582) (lf 1008927827197264028) (lf 3391859)) (node (lf 1318945) (lf 4094107681) (lf 8855486620552901755048) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 14832738445) (lf 208914457788476)) (node (lf 6493974569610265067656) (lf 63225610018867) (lf 14161600663) (lf 3375425)) (node (lf 50029859676187) (lf 3825541145) (lf 123709890896033) (lf 3408255)) (node (lf 6509830169) (lf 1876173) (lf 132507057873101) (lf 14630469662))) (node (node (node (lf 5033517067) (lf 123159127523406) (lf 5033517067) (lf 5033517067)) (lf 8633859947400709554314) (lf 53331750412305) (lf 3178765)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3342667)) (node (lf 120409073868947) (lf 33539064487963) (lf 958565) (lf 123154966773776)) (node (lf 1859747) (lf 5436416071) (lf 1080992568866095278) (lf 13825064995))) (node (node (node (lf 112711552835723) (lf 15033213024) (lf 112711552835723) (lf 112711552835723)) (lf 12684992653) (lf 132505178546321) (lf 3178789)) (node (lf 1237015) (lf 12416622741) (lf 6241869853) (lf 3490145)) (node (lf 121506572181645) (lf 4094124085) (lf 15504007335) (lf 113259898847256)) (node (lf 56628540153895) (lf 58829979639883) (lf 134156727763122) (lf 16643981347)))) (node (node (node (node (lf 4764852231) (lf 12214640694) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 7315497035) (lf 136905641238713)) (node (node (lf 96216999387275) (lf 136354877866086) (lf 96216999387275) (lf 96216999387275)) (lf 3288702993) (lf 6241820755) (lf 3326259)) (node (lf 101715631349911) (lf 101167352037526) (lf 6510338127) (lf 3252619)) (node (lf 53328528793629) (lf 175925887369248) (lf 59930564976683) (lf 126454307012636))) (node (node (node (lf 110511187370119) (lf 133053390143546) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 44535523106831) (lf 3195139)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 14094483606) (lf 3522881)) (node (lf 32437673615371) (lf 101717107974297) (lf 15101198496) (lf 3539327)) (node (lf 123705863938193) (lf 56630151028807) (lf 1067481769849749676) (lf 15435874334))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 7315234859) (lf 123709085573325) (lf 3277079)) (node (lf 14161240211) (lf 3825639475) (lf 120410684874907) (lf 3539279)) (node (lf 981886983818403986) (lf 1414163272303001642) (lf 2007269) (lf 128652524994576)) (node (lf 1417379) (lf 7047094345) (lf 1990771) (lf 15033172003))) (node (node (node (lf 918828892453707914) (lf 16107962464) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 1728595) (lf 3309861)) (node (lf 30238650327059) (lf 1499191) (lf 53332555702301) (lf 3424615)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 66527500755017) (lf 15369175064)) (node (lf 56628540137479) (lf 120410416455883) (lf 7852679253) (lf 11677491246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 129207314800843) (lf 136905641320629)) (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 14698586323) (lf 3162411)) (node (lf 10268893331) (lf 1396146674501828630) (lf 121510733455517) (lf 3391851)) (node (lf 18144022454295) (lf 499757) (lf 136904835915977) (lf 136349643374616))) (node (node (node (lf 11208302727) (lf 133053121708086) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 7315496973) (lf 16712007864)) (node (node (lf 783705509597364358) (lf 16644964472) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 14832804051) (lf 3211577)) (node (lf 828746454143238280) (lf 3825655849) (lf 1843297) (lf 3219847)) (node (lf 53328528793617) (lf 811075) (lf 1630361895557480490) (lf 286750))) (node (node (node (lf 900812294652502150) (lf 1876035) (lf 900812294652502150) (lf 900812294652502150)) (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 3326211)) (node (lf 5570224147) (lf 133602945179827) (lf 66526963769417) (lf 3260741)) (node (lf 85232590831888008332066826) (lf 136901614280857) (lf 1053968771944571042) (lf 10939924496)) (node (lf 319523) (lf 15503794375) (lf 1974447) (lf 11677319203))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 7315234829) (lf 123709085573265) (lf 3490077)) (node (lf 86321931657363) (lf 7852204085) (lf 120410617757850) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 103916399648923) (lf 1612345848116068390) (lf 10200793112)) (node (lf 1482925) (lf 15638077641) (lf 1666395090623021106) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 1053962173398221003) (lf 2039929)) (node (node (lf 43432789794827) (lf 16241279077) (lf 43432789794827) (lf 43432789794827)) (lf 11879702699) (lf 16309248211) (lf 3457327)) (node (lf 12282159251) (lf 101717107957911) (lf 1008927827197329612) (lf 3285391)) (node (lf 10551960966121102983182) (lf 103916332548268) (lf 132506789159081) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 119859250413626) (lf 13355835527) (lf 13355835527)) (lf 15637881001) (lf 14832771277) (lf 208914994790492)) (node (lf 1187857) (lf 1080961229026328744) (lf 14832803989) (lf 3506491)) (node (lf 17044376608787) (lf 66524279136281) (lf 12986944728738600517664) (lf 3539325)) (node (lf 6509830173) (lf 1745097) (lf 7315742797) (lf 12482723870))) (node (node (node (lf 5033287691) (lf 16241279043) (lf 5033287691) (lf 5033287691)) (lf 102816082649227) (lf 1712209) (lf 3514795)) (node (lf 10403094675) (lf 133603213631667) (lf 51133398278171) (lf 3211591)) (node (lf 102814874558603) (lf 1116994424494424216) (lf 827491) (lf 9664225296)) (node (lf 1368227) (lf 15503777927) (lf 1892559) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 16107913306) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 132505178579089) (lf 3473695)) (node (lf 117108525703317) (lf 12148170901) (lf 6510321755) (lf 3539291)) (node (lf 103914654638229) (lf 103366643761306) (lf 15638257831) (lf 100065759117336)) (node (lf 1368103) (lf 1663051) (lf 133605898215603) (lf 1966243)))) (node (node (node (node (lf 1105927) (lf 113261912113206) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 1679437) (lf 1693419988130267192)) (node (node (lf 43433863536647) (lf 128658296356966) (lf 43433863536647) (lf 43433863536647)) (lf 3288719405) (lf 1089990970819895442) (lf 3162419)) (node (lf 88520954929301) (lf 101167352135846) (lf 995415378645057692) (lf 3424627)) (node (lf 18144022470681) (lf 3825606689) (lf 9150634525732254580904) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 58827026571307) (lf 8707854109071898132620) (lf 3129438)) (node (lf 7674566190327676371080) (lf 63225878454323) (lf 1720518) (lf 3408193)) (node (lf 50031738724379) (lf 8120639529) (lf 15101296848) (lf 3441023)) (node (lf 6509830161) (lf 1876181) (lf 132507057627309) (lf 15033171998))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 1417261) (lf 53331750395921) (lf 3244303)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3359055)) (node (lf 120409073868939) (lf 33539064422427) (lf 1876195) (lf 9664503824)) (node (lf 827445) (lf 5973286983) (lf 16175145169) (lf 13825761358))) (node (node (node (lf 95118293082253) (lf 15369764960) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 132506252353681) (lf 3195173)) (node (lf 17044108140563) (lf 16443187381) (lf 6510321749) (lf 3514795)) (node (lf 121508719730837) (lf 4094124077) (lf 127008828350631) (lf 119856968712216)) (node (lf 30239724199943) (lf 50033081278475) (lf 133605831098546) (lf 16644333688)))) (node (node (node (node (lf 2617434119) (lf 15369420854) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 6241787981) (lf 16712106216)) (node (node (lf 113809185431691) (lf 16108044394) (lf 113809185431691) (lf 113809185431691)) (lf 3288670225) (lf 7852466261) (lf 3424567)) (node (lf 101715094462601) (lf 100617260679318) (lf 6510338079) (lf 3375481)) (node (lf 18144022437905) (lf 175925618933792) (lf 58830516477995) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 58827026554891) (lf 43435743043599) (lf 3227907)) (node (lf 7674638256168252833928) (lf 92484965266054652776169490) (lf 1622166) (lf 3547567)) (node (lf 50029859659787) (lf 136901614297269) (lf 123709823778976) (lf 83572547584016)) (node (lf 123705863905425) (lf 56630151012359) (lf 1080994217999302828) (lf 15704342558))) (node (node (node (lf 10403045515) (lf 16107814990) (lf 10403045515) (lf 10403045515)) (lf 4094042157) (lf 114912858316945) (lf 3244315)) (node (lf 14161436819) (lf 4094074931) (lf 120960977617098) (lf 3260753)) (node (lf 981886983818403978) (lf 1414163272303001626) (lf 1892455) (lf 16107307024)) (node (lf 1482915) (lf 7047159881) (lf 64329148424243) (lf 15033720928))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 63228026200147) (lf 3326245)) (node (lf 30238650327047) (lf 31339772796967) (lf 6510321693) (lf 3457383)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 66527500754985) (lf 126454038577176)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 7852679221) (lf 113261375242286))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 120410416439435) (lf 136905641074869)) (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 16309199059) (lf 3244331)) (node (lf 100615582834823) (lf 1396146674501730326) (lf 121510733389981) (lf 3457387)) (node (lf 18144022454287) (lf 499741) (lf 136904835915945) (lf 10469228572))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 11879653513) (lf 14027432139) (lf 7852630109)) (node (node (lf 927837190414786698) (lf 136355683172466) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030833297) (lf 16443416787) (lf 3359035)) (node (lf 828750302635278472) (lf 3825655833) (lf 53332555800657) (lf 3375485)) (node (lf 6509830175) (lf 696397) (lf 15772442795) (lf 1335326))) (node (node (node (lf 1138699) (lf 15435874371) (lf 1138699) (lf 1138699)) (lf 102816082665643) (lf 114912858300615) (lf 3350935)) (node (lf 3422773267) (lf 102816485367955) (lf 53332287234073) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 1089997568963535010) (lf 95667175669776)) (node (lf 352291) (lf 13490512007) (lf 1925351) (lf 11678277678))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 11879686315) (lf 132505178595473) (lf 3359007)) (node (lf 117108257235091) (lf 7852236853) (lf 1810525) (lf 3391835)) (node (lf 85837127663781805736230924) (lf 102816351084699) (lf 1612345298024710182) (lf 10200834072)) (node (lf 1876141) (lf 14027399305) (lf 134706483716307) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 136351119769646) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 981897982156300426) (lf 66528306077785)) (node (node (lf 43433863536651) (lf 16242221170) (lf 43433863536651) (lf 43433863536651)) (lf 11745452199) (lf 14698569875) (lf 3522863)) (node (lf 12282159239) (lf 101717107859607) (lf 8265136760400524181660) (lf 3482023)) (node (lf 10551960966121102950414) (lf 103915929829532) (lf 136904835670185) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 123157785346106) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 15906513101) (lf 208914994790460)) (node (lf 97316510998665) (lf 1466419) (lf 16443416725) (lf 3522875)) (node (lf 17044376608779) (lf 3825639449) (lf 12986944728738600452128) (lf 3359103)) (node (lf 2214797329) (lf 1876169) (lf 7315742765) (lf 548894))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 129205167055019) (lf 53331750412365) (lf 3547567)) (node (lf 12013707411) (lf 133602945163411) (lf 12765570287955625001034) (lf 3342663)) (node (lf 120407060603019) (lf 1531963) (lf 860261) (lf 113259361976336)) (node (lf 1400995) (lf 1035941177416278150) (lf 1892527) (lf 12483584058))) (node (node (node (lf 95118293049483) (lf 133055537627226) (lf 95118293049483) (lf 95118293049483)) (lf 12685025453) (lf 132506252353737) (lf 3490079)) (node (lf 954862087250813074) (lf 16443154611) (lf 53332555816989) (lf 3318163)) (node (lf 121506840682645) (lf 102816283967642) (lf 128108608413863) (lf 102264782405656)) (node (lf 30239724216359) (lf 50033081294923) (lf 134156727894226) (lf 16241279011)))) (node (node (node (node (lf 1543626759) (lf 119858981978166) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 5436448843) (lf 1693419988130136120)) (node (node (lf 43433863667727) (lf 16108011622) (lf 43433863667727) (lf 43433863667727)) (lf 3288719401) (lf 1744981) (lf 3277107)) (node (lf 84122774184073) (lf 101167352135830) (lf 1008927826794610844) (lf 3539315)) (node (lf 18144022470673) (lf 175925887434800) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 128655343566906) (lf 110510650499207) (lf 110510650499207)) (lf 58827831877675) (lf 1695823) (lf 3162371)) (node (lf 7674638247921714299016) (lf 32439284424723) (lf 14094483606) (lf 3473729)) (node (lf 32437673615379) (lf 8120639513) (lf 15101296800) (lf 3473791)) (node (lf 88521223381137) (lf 125358554317000) (lf 1080994218402152652) (lf 827422))) (node (node (node (lf 10403029131) (lf 15369617486) (lf 10403029131) (lf 10403029131)) (lf 3288703019) (lf 53331750363153) (lf 3277077)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 121510733439179) (lf 3457359)) (node (lf 837755303000948874) (lf 32439015923739) (lf 1908965) (lf 15369109520)) (node (lf 10773348927599370633250) (lf 7047028807) (lf 16175145137) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 8855378520966094717072) (lf 3227941)) (node (lf 17044108140551) (lf 12685058197) (lf 53332555767837) (lf 3539297)) (node (lf 121508719730829) (lf 4094124061) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 56628540203047) (lf 58829174300683) (lf 2007157) (lf 100067235512366)))) (node (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 7315529805) (lf 136905574121656)) (node (node (lf 96216999387271) (lf 133056611369066) (lf 96216999387271) (lf 96216999387271)) (lf 11215841098488869093392) (lf 5973385237) (lf 3473719)) (node (lf 6789122479188201341064) (lf 1515577) (lf 6376087631) (lf 3424633)) (node (lf 2214846489) (lf 581699) (lf 1630362445917470794) (lf 16107405340))) (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 12322848423588720623686) (lf 3260675)) (node (lf 1204243) (lf 92487031301390908245950482) (lf 14094483606) (lf 3178821)) (node (lf 50031738740763) (lf 101717107875993) (lf 1859683) (lf 85771570872336)) (node (lf 88521156264080) (lf 12027628456416746422278) (lf 1974507) (lf 1966110))) (node (node (node (lf 11476787339) (lf 133054732320846) (lf 11476787339) (lf 11476787339)) (lf 3288702989) (lf 123709085573321) (lf 3293467)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 990912328639266970) (lf 3162451)) (node (lf 981886983751221386) (lf 1414163272302936090) (lf 57731273482311) (lf 133050571571216)) (node (lf 1417385) (lf 14027399367) (lf 1666395641519816786) (lf 1876003))) (node (node (node (lf 17043571204107) (lf 136354475212896) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 63228026183699) (lf 3162407)) (node (lf 10256524826167014998022) (lf 31339772796951) (lf 123709890978005) (lf 3178857)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 13282128667113555558440) (lf 128653061865496)) (node (lf 100617059377319) (lf 129207314784459) (lf 8121131061) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 129206509461643) (lf 1103514964915290292)) (node (node (lf 43433863553039) (lf 1966181) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 14295916691) (lf 3309867)) (node (lf 10268893319) (lf 1396146124410372118) (lf 123709890928797) (lf 3244397)) (node (lf 17044242358287) (lf 103916399665309) (lf 136905372803273) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 14832738507) (lf 7852630077)) (node (lf 927837190414786694) (lf 132503030800529) (lf 14295916693) (lf 3391803)) (node (lf 828750302635262088) (lf 8120639543) (lf 53332555735073) (lf 3391869)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 11677319198))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 14027448523) (lf 3449251)) (node (lf 5570256915) (lf 133603213615283) (lf 66526963769369) (lf 3342661)) (node (lf 102814874558611) (lf 833265998702641304) (lf 1089999767986790562) (lf 100065222246416)) (node (lf 417827) (lf 15503843527) (lf 1925327) (lf 12214255651))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992683) (lf 132506252353741) (lf 3408159)) (node (lf 99516339626131) (lf 12416622771) (lf 53332555817045) (lf 3473755)) (node (lf 121506840682651) (lf 103366643826858) (lf 128108608643271) (lf 10939990040)) (node (lf 1876149) (lf 15638012041) (lf 134706483716275) (lf 15704809578)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 1053955576194228362) (lf 66528305946681)) (node (node (lf 25840603750407) (lf 16643981413) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 16309182611) (lf 3178801)) (node (lf 819738705199775878) (lf 100617327796375) (lf 1008927827197329564) (lf 3359091)) (node (lf 10551960965571011592206) (lf 4094107697) (lf 9150666052579048063144) (lf 102265050841116))) (node (node (node (lf 13355901063) (lf 12483076154) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 15906611405) (lf 208914994659388)) (node (lf 114910844559497) (lf 32439284441139) (lf 1098999269653364884) (lf 3350935)) (node (lf 32437673631771) (lf 8120639541) (lf 12986944728738332016672) (lf 3383707)) (node (lf 53328528744465) (lf 1745101) (lf 13429720636300764741676) (lf 13825064990))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 129205167022219) (lf 53331750412361) (lf 3383707)) (node (lf 14161191059) (lf 133603213598867) (lf 12765570287955625000986) (lf 3244363)) (node (lf 120409073885339) (lf 33539064487979) (lf 893029) (lf 119856431841296)) (node (lf 1466531) (lf 1646665) (lf 1695919) (lf 1335363))) (node (node (node (lf 112710479093899) (lf 136354072559706) (lf 112710479093899) (lf 112710479093899)) (lf 15906250925) (lf 123709085524113) (lf 3522847)) (node (lf 954862087519248530) (lf 12685090997) (lf 6241869909) (lf 3375457)) (node (lf 121508719763613) (lf 1548349) (lf 15504007367) (lf 10201096216)) (node (lf 56628003282983) (lf 58829979623499) (lf 134156727894194) (lf 16241680498)))) (node (node (node (node (lf 2617368583) (lf 123157516910646) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 6241755211) (lf 1693419987324829752)) (node (node (lf 81605370723237347941498886) (lf 133056342933606) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288719377) (lf 5973385299) (lf 3309875)) (node (lf 88520954929289) (lf 828762948696850582) (lf 6510338139) (lf 3309941)) (node (lf 2214846493) (lf 175925887434784) (lf 59930565173323) (lf 15369207836))) (node (node (node (lf 92919001325703) (lf 16107651130) (lf 92919001325703) (lf 92919001325703)) (lf 32438747488267) (lf 44535523139599) (lf 3187075)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 1720470) (lf 3506497)) (node (lf 50029859659795) (lf 94300641405253634983526424) (lf 123709823778976) (lf 3506559)) (node (lf 123705863938201) (lf 1630279) (lf 1080994218402152620) (lf 1875998))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 4094009387) (lf 12396576851988690042896) (lf 3211543)) (node (lf 12013756563) (lf 1482805) (lf 121510733439131) (lf 3490127)) (node (lf 981870491076804746) (lf 11584825526706189451290) (lf 1941733) (lf 126453501706256)) (node (lf 1384611) (lf 5973352521) (lf 1085497268139327664) (lf 14631067738))) (node (node (node (lf 112711552966797) (lf 128657893703776) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 3260709)) (node (lf 30238650343447) (lf 16443220149) (lf 6510321741) (lf 3342691)) (node (lf 6936696433977169445004) (lf 499771) (lf 1908841) (lf 10201374744)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 8121131123) (lf 102266258800686)))) (node (node (node (node (lf 9597689991) (lf 128655075131446) (lf 9597689991) (lf 9597689991)) (lf 11342766217) (lf 5436448781) (lf 16712106168)) (node (node (lf 113809185431687) (lf 136355146301546) (lf 113809185431687) (lf 113809185431687)) (lf 97318524526737) (lf 7852499029) (lf 3506487)) (node (lf 720660063086346376) (lf 3825655861) (lf 6376087583) (lf 3449251)) (node (lf 53328528793625) (lf 614467) (lf 1630362445917470762) (lf 133051376877596))) (node (node (node (lf 110512261177481) (lf 14630469699) (lf 110512261177481) (lf 110512261177481)) (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 3285391)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3195205)) (node (lf 50031738707987) (lf 136901614297257) (lf 63229100089443) (lf 9663922192)) (node (lf 123156108116120) (lf 12027736542807803314182) (lf 1974503) (lf 16241279006))) (node (node (node (lf 13624270987) (lf 136353267253326) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 114912858284177) (lf 3375389)) (node (lf 46732801187861) (lf 4094107701) (lf 120960977617050) (lf 3277139)) (node (lf 1286173) (lf 1414162721943142426) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 1482921) (lf 15638012103) (lf 1666395641519816754) (lf 1335397))) (node (node (node (lf 17043571204103) (lf 15435874405) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 12470404363979179180050) (lf 3211559)) (node (lf 10256632912558071889926) (lf 31339772698647) (lf 123709890977997) (lf 3211625)) (node (lf 8117414155484147122316) (lf 4094074909) (lf 13282196222757233557544) (lf 16107372568)) (node (lf 100616656707719) (lf 120410282221707) (lf 112434528969722038816768052) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157a453c48b0965 0x1992454c39d0746 0x22ae35886658e5e 0x131c3bd48ad8312) (w 0x22c639786b0915f 0x228c43c84c70efd 0x22d609e81889167 0x1ae245bc05d0145)) (q (w 0x22bc43a46b98c9a 0x192c35b48af9132 0xda245cc66d0736 0x1c7c38e48bb8252) (w 0x22f609e882c8e3b 0x1bba45fc72f0d11 0x1cb431948c18cca 0x1cbc39648c38c9e))) (q (q (w 0x18cc463c6ef118b 0x1a92465c52f1193 0x1bb433c46a58e5e 0xe9c466c1d50d8a) (w 0x234632486fa919f 0x87418a48d38aca 0x2316462871a91ab 0x22c434448d78c66)) (q (w 0x236618e83148d13 0xed246dc48b09b5 0x17ca22dc45b08be 0x193433748dd81ae) (w 0x237e0fa82828cdf 0x238643584ed0f39 0x192c471c7370c65 0x19aa473c66d11cb)))) (q (q (q (w 0x1e72474c68b0e1a 0x41c25d48eb86ea 0x23be09e818a91db 0x8e414248f1834a) (w 0x6940d0875091e7 0x73c167801091eb 0x23e61e3886691ef 0x19c4349c7210d25)) (q (w 0xc0215ec1d5057a 0xddc1ca48fb864e 0x23fe179860891fb 0x22ea480c3dd0975) (w 0xb9c16848bb86de 0x241635286b09207 0x6941bb839706b2 0x24262c08622920f))) (q (q (w 0x1bc2327c64f0e49 0x1c3436a46f18de6 0x243623685389217 0x1a6a36bc6f30dad) (w 0x2304296490f8c8e 0x1c9c39486b29183 0x5240a680109223 0x1b8e39786e29227)) (q (w 0x1a9a48ac64b0d55 0x245e33386a78e52 0x20aa48ac9150dd1 0x42489c7cd1226) (w 0x51c0a587d78fae 0x1c92489c913029e 0x1f6c00849198dc6 0x1f363e680108fb7))))) (q (q (q (q (w 0x246e27f845d0769 0x191c399c7330c65 0x2476324868a8c8f 0x56235ac6b5050e) (w 0xed20acc15b0016 0xab41ad415b88b2 0xc14325869e923f 0x243c334469f8cda)) (q (w 0x1f263e480108cd3 0x18cc345870d0e69 0x1a32490c2870d17 0x81418d468d8c9a) (w 0x249639487269247 0x21f2325c64b0cd9 0x19ca493c817064e 0x1a8e0ea86a30e46))) (q (q (w 0x19dc15f863f0d29 0x24a635e83a68c7f 0x19160ea86450cf5 0xb861d382e11199) (w 0x154c33dc5590bdd 0x24ae24684b6919b 0x24b60e581cf0635 0x1b4a35ac6b50731)) (q (w 0x24be37786d38e5e 0x19aa498c7290dc9 0x5cc07749339216 0x1e9a17ac2f50956) (w 0x136a255c7fb0a42 0x22c43964935880a 0xe14396c6330732 0x24de1c2878a9163)))) (q (q (q (w 0x24e63e0852110bd 0xcda45cc8b90319 0x4219bc88f0d46 0x24b400846a38f8a) (w 0x1f4e3e98010925b 0x1efc49dc53f0f75 0x24fe29f8876927b 0x21824a0c2eb01dd)) (q (w 0x17b24a1c7950262 0x12da4a2c5530ab2 0x72c1054947890e 0x19b437987368417) (w 0x1cde473818c8cdb 0x25262aa85590c39 0x252e08082c90629 0x25363ca84f110c1))) (q (q (w 0x11de1d583af08ed 0x253e1be823906b9 0x1c4a4a8c2970735 0x17405847138e3e) (w 0x1cbc387495380ae 0xaa611182a88e5f 0x18bc488c911072d 0x219a4abc38512ab)) (q (w 0x1c3a4acc81503ea 0x1c3e317864f8c9e 0xda24adc22b07d1 0xe5a4aec2e705de) (w 0x24141ad495f8d62 0x1c8431a4961872e 0x754001867112c7 0x259e119823b12cb)))))) (q (q (q (q (q (w 0x1c424b4c5f70f81 0x8e414447118e52 0xa14344839892d7 0x25be14b837712db) (w 0x18d631b86350005 0x145231bc5f70bc1 0xc9c3c149718946 0x24141ae4973864a)) (q (w 0x20ec11c880c920b 0x25de19387f492eb 0x1592326c64d0d59 0x154c2a246ad83ea) (w 0x1a94392454583a2 0x192434e497986b6 0x1a764bc862e8c93 0x1eba4bcc3270735))) (q (q (w 0x1eca4bdc5190a36 0x25ee4bd88510a42 0x1ecc4bec0830ea1 0x1c16386870492ff) (w 0x192437d46a98d52 0x1bee15b835a8c93 0x16862d086a906b9 0xd62354c7290e05)) (q (w 0x1c8436e47038c9a 0x246a4c0c6bd0dbb 0x1184299491b89fa 0x261614b875a9307) (w 0x8bc1b649879012 0x262e1e084ba9313 0x1be24c6c48b09c5 0x235410546f98e3e)))) (q (q (q (w 0x235627f83b48e3f 0xc6a4c7c0310975 0x7741a54991855a 0x265625183b49327) (w 0x186c31182f30c0d 0x235627e88d4932f 0x12ca4ccc2ad06d9 0x15dc3114445888a)) (q (w 0xb9c1a3499b863a 0x187c1158590933b 0x89c311499f8c36 0x56e22e815a9343) (w 0xc6a22ec21d0415 0x1d9c00849a38e3e 0xc4b186bc8ecf 0x17242a146bd874e))) (q (q (w 0xad44b249638b9a 0xbdc30442af855e 0x12dc2518534934b 0x75e0eb8010934f) (w 0x265a4d4c46d0769 0x17ba4d5c61b0ab2 0xb2c18d49ad8a7a 0x14e42158534935f)) (q (w 0x26ce18e83129363 0x1fea4dac2cb06d9 0x261c2e0874d052e 0x150e2a98542936f) (w 0xfe0f0803f0769 0x143e28783af0a21 0x12da288c48b09bd 0x12a42f649b98916))))) (q (q (q (q (w 0x26f624484df1377 0x26fe30d822b0c3d 0x27063fa80830e8d 0x2d231fc63f03a9) (w 0x233a4e1c42b0862 0xccc250842304c6 0x58c3178631065e 0x197c392839702c2)) (q (w 0x109c26f42638d62 0xb2c2f9442389c6 0x197e39486668943 0x231631988c50c29) (w 0x232429549c58bee 0x27264988730938f 0x13ac4e5c633099a 0xfcc35e49cd8a2e))) (q (q (w 0x4c413149cf87da 0x103a131c197070a 0x274626f84db00c6 0x19a618186690319) (w 0x16e24e9c385072d 0xd542f145b9885e 0x12c425749d58b46 0x941f08042895f)) (q (w 0x197e32f86e493af 0x13424d4c4671351 0xd9a4ecc3f10262 0x6224edc2ed05ee) (w 0x7c02149dd825e 0x12f200fc0bb016e 0x13ac26849df878e 0x18cc336818a93c3)))) (q (q (q (w 0x278e16585ee8cdb 0x191e18186470d35 0x239c0c4469b855a 0x2796035806691cf) (w 0x14ba4f3c24f1369 0x67c3b449e9889e 0x27b6398863293d7 0x271a4f7c4fb138d)) (q (w 0x1ca439849f189d6 0x18ac393c6330e4e 0x1b1e36383a693e7 0x23da4fac1090ed1) (w 0x193439c49f7849e 0xd7e319835f13f3 0x171c4fdc3cd0965 0x27fe35c89d293fb))) (q (q (w 0x1e2a350c6bb0d41 0x4c43d346bb86fa 0x12cc01784b69403 0x28160d889c69407) (w 0x27f62e28a0313f9 0x27ea503c6a1060d 0xcfc31149fb9406 0x282e016820a9413)) (q (w 0x282a506c313062a 0x282e189831503be 0x267a507c7350c65 0x185a508c3b5094a) (w 0x1b041d3461791ae 0x235e2c0861a8d83 0x1e9a509c4a50c35 0x4408189eb93d6))))))) (q (q (q (q (q (q (w 0xd0418c47c58f8a 0x285e01980b2942b 0x18ba50cc2210b21 0x1b141d34a1b8bea) (w 0x287628f86328d8b 0x17b42f982ed0c11 0x1594109857e943f 0x6943d342138abe)) (q (w 0x12dc08187689443 0x24bc2964a23898e 0xe9a512c085087e 0x1bcc37449819302) (w 0x28a60a984e2944f 0x157a4fcc9f90c65 0x27e41ad4a2b8aee 0x25dc19a89f493f3))) (q (q (w 0x2874463852c92ef 0x232429648c789d6 0x27d609484ce9193 0x272631989c9099d) (w 0x1ba250ec3c70965 0x4a44e446e991ca 0x28b6042873691cb 0x133a517c4250a65)) (q (w 0x1cc439486e51402 0x14243c584e50c66 0x12141da84790dcb 0x1fec3fe851d1006) (w 0x62a398c9fd0b8e 0xedc2204a01810a 0x3c438684bb0daa 0x21431987370e6a)))) (q (q (q (w 0x1d140c887a70dab 0x14cc29a844b08d2 0x171c3fd87fd0a3a 0x200c24283b50e62) (w 0x1c364fe848b13fa 0x1d12398c0630819 0x112c2398441010a 0x33606689408e6b)) (q (w 0xb522a1c1d10a85 0x72c10442d5839e 0x181e2ac86068413 0xb4a2a3c1d10a8d) (w 0x73412842d3839e 0x8360e5820c84a3 0x23fa168c1cf05a1 0x156430448ff8ab2))) (q (q (w 0x163e2aa858e8c13 0x16ea2c8c5550b21 0x155c2da45bb8aae 0x16de2ab85b68b6b) (w 0x240a2c9c5550b25 0x7444b14903839e 0x258e25489a49283 0x15f2120c1c50481)) (q (w 0xe741df457d8a9a 0xfde1cf83f6877f 0x15fa121c1c50485 0x15442ff457f8a9a) (w 0xafe0e382be8bff 0x16ba15dc1c70575 0xe8423f45af8a9e 0x12061d0848088ff))))) (q (q (q (q (w 0x7ea11fc1c5047d 0xe741de41fb8386 0x15060e48540877b 0x22d24a3c103128d) (w 0x145c4f048b58a3e 0x23c628d88f0934b 0xcda15ec1c70579 0x7144b343378fe2)) (q (w 0x273e1cf89ce92cf 0x231a4f0c51713e1 0x190400148c78a36 0x190e32180028c83) (w 0xa31cc6390005 0x18f4001463b8c76 0x18f633881d48007 0x752338c67303a9))) (q (q (w 0x19dc0ea46738cea 0x75633c81d48ceb 0xe9a33bc6bf074d 0x1ce431943a78d86) (w 0x198639486608c67 0x1b22331c6f30cc5 0x1c8433e46798e42 0x1a0e39086828cfb)) (q (w 0x19c231cc7230c71 0x1c8c33b46718e46 0x18ee38c863a8cef 0x1b02339c7190ce5) (w 0x1c2c36d46bf8e32 0xe38580028d83 0xe9a33ac70b0ce9 0x1bb432e43a78e16)))) (q (q (q (w 0x1b0e37686e08cbb 0x1b12320c6ed0c81 0x1abc34c46c58dda 0x190e35786428d33) (w 0x420e5c1cb0021 0x74400841db83b6 0x7060e0801083a3 0x420e6c1cd0021)) (q (w 0x76400841cf839e 0x1abe3e7801083b3 0x42364c7df0021 0x1f8c00846db8f4a) (w 0x1bb63f780108dc3 0x42379c7eb0021 0x1fcc008470b8f12 0x1c863f380108e33))) (q (q (w 0x7a2008c7430021 0x340f440098012 0x3e00781e8801b 0x7a62a583a30a81) (w 0x25022a0c5530a8d 0x15644b145478aa6 0x1ca621385328e47 0x17b239cc30b1205)) (q (w 0x12da3a1c70d0a86 0x147c3d3478981a6 0x20223e7c8c30f4b 0x12a44fd87df9306) (w 0x121440183b50e86 0x82a3f1c803076a 0x240e740238046 0x119c40447e7801a)))))) (q (q (q (q (q (w 0x1fac37285328fd7 0xe5a372c4790f4a 0x1b943f147ef86ea 0x1e2a372c7430ffa) (w 0x139428484cf0266 0x1fce1f889ca8e87 0x2506299845913f5 0x116623384590ba1)) (q (w 0x258e2bc857b119d 0x1f3e3fe87cf0e49 0x1e2c3e783850c5d 0x1b942fa84e50a12) (w 0x1f3e3f189410fc6 0x139428486bb0c5d 0x250603082508d77 0x268a4e5c45d0635))) (q (q (w 0xe324f8c00701aa 0x99c1284a3184ce 0x364519c36d06d2 0x230c3584a358016) (w 0x116622c8532946f 0x24c431788bb099d 0x28e646189ed0e4a 0x1e9427284790ffa)) (q (w 0x26dc1cc4a3b8ffa 0x1b8c3d28742947b 0x28ec3fb86bb0e4a 0x1f8c22c84790ffa) (w 0x1f3c2f485f50e1a 0x17044fd44598dca 0x1b9607884b68d77 0x1a5a386c65f0315)))) (q (q (q (w 0x28bc26d47438c82 0x11643e7c48b09fe 0x128c4dd44598fc6 0x17bc25285f28fc7) (w 0x28be4ec87a69377 0x191251dc56f0965 0x180446b4a3f8706 0x290e27889d89483)) (q (w 0x1164522c5bf1011 0x14de0dc853688b3 0xe6a523c05d04a1 0x243514a49946e) (w 0x17c2525c00d001e 0x293e1568a4d88f2 0x23624d6c2ad1359 0x86c18948d9855a))) (q (q (w 0x294e24784bc94a3 0x12f23d2c7a50ff9 0x24943174a558796 0x2041dd844094af) (w 0x296e23e89ce94b3 0xed440484a30d75 0x12ca35dca451006 0x28dc1cb45698ad2)) (q (w 0x297e393862e94bb 0x18ba530c90b0885 0x6243d345db8bb6 0x299635d853494c7) (w 0x19b2533c0f10975 0x1e9c3c580850262 0x1c22336c191036e 0x1c2613085af0d8a))))) (q (q (q (q (w 0x260c534c5bf13f5 0x1fea535c4790d76 0x11cc3a289830cda 0x1bfc2be466d8a66) (w 0x1cd43d34a6d8ce2 0x17dc30985dd0aba 0x238c38d87110dae 0x201239ac8c313da)) (q (w 0x1da419a87350b7e 0x1fec2998a6b0cda 0x116440586bb1306 0x19b6406880914ca) (w 0x1a8a39ac48313f5 0x29ae25b8a0301a2 0x29be26d84df00c6 0x200c1da8a718906))) (q (q (w 0x19b43fe86bb14e7 0x19b453887a48cdb 0x19b635d8803076a 0x27ea53ac2ad0bbd) (w 0x16fc2e9861b094a 0x200c1da853308ea 0x284e2e98a1294ef 0x16f42e28a1113f5)) (q (w 0x1e2a508c66d1006 0x6e451387a71486 0x19b435d8a7711c6 0x284440387fb14ca) (w 0x29c435d87df0ffa 0x19b640183b50d76 0x187a3efc479096d 0x18bc508c31d0bea)))) (q (q (q (w 0x1cb253bc9d314cb 0x29cc3d24a7986ee 0x133a336c6bb0cda 0x27c235dc13109e2) (w 0x24c451747a581b6 0x20242de89ed100e 0x19b427285090f16 0x19b24f8c7fd0ff6)) (q (w 0x1fae4f885330fd6 0x12ca4f8c2ad06d1 0x200c5254a2f88f2 0x29ce4c084809497) (w 0x1fca1dfc019077d 0x29ee4fd880708f2 0x10fc29681850f4d 0x24c436b86f109a2))) (q (q (w 0x29f61f889ed11c6 0xefa53fc2a51495 0x19dc21f843d0d96 0xe5a1dfc4c30a4a) (w 0x35424946778362 0xf0c540c4bb0966 0x18bc13085ae9507 0x1afc38385f70c56)) (q (w 0x2004510852d089a 0x130c4f689250ff2 0x16ba542c80d097e 0x24432145af8e0e) (w 0x1e9c1db813b0886 0x1b5c3e187f90966 0x238c51383f109a2 0x1b1c3f9847d08f2)))))))) (q (q (q (q (q (q (q (w 0x12fc5428a7d089a 0x1bc43fc88010986 0x752383c80d11c6 0x18bc16f82190b5a) (w 0x271436286110c56 0x201c3f9847b0bee 0x14a4227844d0b7a 0x1bc438e89250e0e)) (q (w 0x2004471873313da 0x202440687c30ff2 0x1b7c240470789d6 0xe9c3d38137150b) (w 0x29f4498844d09a2 0x20041f887f313da 0x16f44034a7d8ff2 0x202426184bf14fa))) (q (q (w 0xe6a383c80d0e0e 0xf2c4764a7d8522 0x288651089c6950f 0x12ea383c4eb0e0e) (w 0x16f44e84a898212 0x2a3617e82ba9517 0x177c2ee80c908fd 0x137c2048a6a951f)) (q (w 0x5343514a6b89b6 0x2a4626d84e1091a 0xe0c316825f0731 0x2004293832f03aa) (w 0x12c1fb45278f86 0x14fc549c441087a 0x1b742938a8f0aba 0x1afc36289290d9e)))) (q (q (q (w 0x17dc308857b0af2 0x1ae43fc8801138a 0x1ccc38e87130c66 0x238c36b89ed124a) (w 0x2ca293c4f309ee 0x122c537455d8852 0x201254ac4e514df 0x202c40685bf0a4e)) (q (w 0x202438387fd152a 0x1f1408389ea8a4f 0x27ae0868a548f8b 0xefc1f58a871521) (w 0x12fc3fc8801100a 0xefe27284c70ed2 0x29ac476848d0d45 0x41c5484a558812))) (q (q (w 0x2a4c1db84bb14aa 0x14941df853f100e 0x1fe440086bf0d9e 0x131c3b484c3097e) (w 0x18b21dfc7fd09ca 0x13dc1df46bf86ee 0x1b5c54784fb0f16 0x1b7439988e30e26)) (q (w 0x200427b85f71252 0xefe25f84c30ff2 0x12ea367c0f114c5 0x105c2ce4a55876e) (w 0x1c1c1df4a638842 0x29bc405880d0a4e 0xefe38387fd09ca 0x1452293c6450e01))))) (q (q (q (q (w 0x12ca535c98d029a 0xefc5104a938786 0x2a5e54989fc9443 0x18d4281812b0f15) (w 0x137c2118091076a 0x1e9c0948443008a 0x280c36783b70d46 0x200c51184b70966)) (q (w 0x2a3a367c7c30ff2 0x201c29f85ab1302 0x1c4c492862b0b7a 0x16fc402873313da) (w 0x1fe4400880b0bee 0x29aa4c0c4bf0986 0x27f420483a90756 0x10dc3674a6b8916))) (q (q (w 0x12dc078852d031a 0x16ac49481a50f4e 0x130c3fc88010c56 0x18cc33787a7097e) (w 0x1bc436b89ed124a 0x1b3e25983c311c6 0x17d4307869b0be1 0x150c3f18a1e8d37)) (q (w 0x29ac403869b0d9e 0x3c408486a30fea 0x29bc51184b71406 0x148c40189810916) (w 0x1da438387fd077e 0x20244068a21098e 0x1a6e0a6898c877f 0x1b3e0a9840909c1)))) (q (q (q (w 0x282a383c0cd0245 0x12ea4c0c60911fe 0xba41694a0b8796 0x12ea510c36d06d6) (w 0xf141da4a23878a 0x23064608188951f 0xdb254cc06506d5 0x52c1b54a9b80c6)) (q (w 0x2a7e358839a953b 0x2a8608381030d45 0x175a551c0e301b9 0x183c3174aa58b52) (w 0x98e2788262954f 0x19b251ac0db1469 0x2aa6299846d08ce 0xefc3ff8aab9012))) (q (q (w 0x140449b8a5e955b 0xefc3ff8aad09ca 0x24de406880b0bee 0x2abe1d583dd1501) (w 0x2a0a558c90d0fd5 0x15dc5524a838756 0xe6c309862b0522 0x27b435c871d124a)) (q (w 0x1da419a86330e66 0xea41d58513036e 0x2ac40c885310fd6 0x17dc1df87ff086a) (w 0x2024272880d1016 0x2022298c937155a 0x1ffc2988459121a 0x28dc4e947eb877e)))))) (q (q (q (q (q (w 0x140425b878b12ee 0x644298880d0916 0xefc3ff8aad0fd6 0x25de07887de926f) (w 0x16f440387370fe6 0x6e43a287a7010a 0xea449b87fd0a26 0x139429884590756)) (q (w 0x1ffc55687eb0322 0x17821dfc809077e 0xc4a298c2ad08f2 0x140c1da47eb8596) (w 0x17d430e49378a0a 0x19cc3428240954b 0xc6417382d48483 0x263c18d4aad8636))) (q (q (w 0x2ace1e184ba9563 0x282a53eca7d0bad 0x16f44044ab5821a 0x2ae62548996956f) (w 0x265a55dc58111ae 0xe5a55ec3ab0b0e 0x15b418c4abf86ee 0x4243118ac18976)) (q (w 0x52426f4ac38682 0xffc351848d158b 0xddc1cc46a39522 0xebc2528a8a9523) (w 0x2a2e40189970c36 0x239c062808b0c69 0x1a8c3c54ac78e6e 0x2b1c3e28199000a)))) (q (q (q (w 0x178c20985f91252 0x11e41da80f10bba 0xee42598a710976 0x15dc2af83b70776) (w 0x20044018abd1516 0xefc21a87c30ff2 0x1ccc38986f90a7e 0x202c3ff8a45100a)) (q (w 0x1e9c3fe8809100e 0xc3410446a3956e 0x12ec2ba802d043a 0x12ec0788ac68413) (w 0x157c49483b70776 0x17e42bb8413089e 0x178c4cb83b50a5a 0x11e425181990bba))) (q (q (w 0x2af449b89fb0f16 0x1ccc37786f90e26 0x201429f88091186 0x1fe44008803148a) (w 0x202c1df84350f86 0x188a2fcc4e5100e 0x1a8a3c5c3c30412 0x1ffc3fe8ab70bf2)) (q (w 0x35c16945f98f4e 0x1512351c36706d6 0xf8c4cb45458b8a 0x11a43364a718756) (w 0x1e9c36a8a710e8a 0x112c29a81911006 0x1b562fc83bf0a66 0x13fc3368abd1011))))) (q (q (q (q (w 0xefc2fc87fd0daa 0x1c4c2ee45f99006 0x2a2e29f86d58e66 0x42c564c2c90635) (w 0x2b3619d861e9597 0x239a567c2f70c0d 0x16145044ad18252 0x2b5601d812495a7)) (q (w 0x19b61d583af0cd9 0x267c2c881df0c0d 0x1342d586bc95af 0x168c2ce83bb0772) (w 0x1604402853f0abe 0x1be435489a51012 0x27b423d847d144e 0x20043f988e30e66))) (q (q (w 0x202c1df87c30ff2 0x17e4275880707e2 0x29a44044ad98aee 0x1fcc23c89970756) (w 0x201c1df84351006 0x1ffc56c85f909d6 0x16044044ad9956e 0xefc401899715b7)) (q (w 0x2a02401cad90cda 0x15dc4d54add876e 0x1ccc37c8add0abe 0x132440188050a7e) (w 0x17e455b88071016 0x17e656c866d077e 0x2b32401c47b14b5 0x9241b34a5b8c06)))) (q (q (q (w 0xdbc1bb87f70596 0x292c3b481b112aa 0x292e18e833f0682 0x175a55bc4910be5) (w 0x3dc0c44acd854a 0xf7c56d89fa95b3 0xda256dc4b3086a 0x11e44fd4add8596)) (q (w 0xc2c32387f495bf 0x2b8e15680f115c3 0x20242c385bd14f5 0x1ffc27583bf086a) (w 0xf4c5394a45948a 0x29ee294843d092e 0x175c3a2822314fd 0x31c53d844b08a2))) (q (q (w 0xfc43f985ab134a 0x16a440485bd100e 0x188c2fa86030c56 0x1b5c5138a450c36) (w 0x230c47186ef0e4a 0x17e42ec87f91002 0x1d163ff84eb077e 0x24a2403c48b15b5)) (q (w 0x1e9c26081f9158e 0x1da41818305089a 0x20143fa852b0a5a 0x292c3e28aa1079e) (w 0x200453589fd152e 0x1ccc48787c30ff2 0x122c25b80f114de 0xc7430d86030bea))))))) (q (q (q (q (q (q (w 0x1d143fe88070c46 0x17e43ff88c30dde 0xab457041f9877e 0x20242df85430be6) (w 0x201c311831d03f2 0xefc24584b701e2 0x2a542fc87450ffa 0x7e62fc87450ffa)) (q (w 0x28323a2c0730161 0x3dc32347c38596 0xda415682cb0fea 0x1da44aa83770fee) (w 0x6dc0b3816f0f4e 0x1e9e0c881f90bf2 0x122c25b8ae30be5 0x1e9c289831d0bf2))) (q (q (w 0x16fc2a18aa9121a 0x188c2fa831d0b7a 0x19b440485870c36 0x7e42fc84590752) (w 0x139455543bf877e 0x187a0fcc1f9077e 0x19c434843bf8c0a 0x160410545f9853a)) (q (w 0xf8c30d46058b12 0x1a4606983688cdb 0x13823d3c2f706d1 0xac42ef47c5926e) (w 0xf0454047f78bf6 0x39406e47ff8756 0x20062fb862e81cb 0x1582402c4790979)))) (q (q (q (w 0xaf2403c57b03e2 0x1c5c2ff49fd85b2 0xb9424d85ff8d8a 0x123c08584b68e2f) (w 0x292e30085ec948b 0x1c5c3154a6b890a 0x1c7c4d747178c62 0x123c25b471f8596)) (q (w 0x7e42e087fa94df 0x109c4ca41f99012 0x265634a82ba8ff7 0x2b1211ec23d0b45) (w 0x3444ef4a7b8922 0xd1431149df81b2 0x56c29c4a7f8b0a 0xf0424784b2952b))) (q (q (w 0x2a8647b8368952f 0x14ca554c103023d 0x24541ae4aab82b6 0x2b1626a84b2922b) (w 0x122c563c3c10965 0x2b8625189fa95b7 0xd72386c70d1485 0x4cc2674ae38c9a)) (q (w 0xb406a81ca95cb 0x2ba61e484ba95cf 0xb82575c24b06d5 0x85412e841f093a) (w 0x20920b0c16302c2 0x9341b64163866a 0x107e263882485c3 0x127609a81390c85))))) (q (q (q (q (w 0x2bb61978381072d 0xe041cb82e30c5d 0xa4c14a863c95df 0xddc4828a9095e3) (w 0x4dc09d8640920b 0x142428383b495e7 0xe5a57bc53315eb 0x75257cc371065a)) (q (w 0xdb257dc293052a 0x1f2257ec36b05d2 0x2bfe40d800f001a 0x2c0628483850f19) (w 0x2bfe40d800915fd 0x5ea581c2cf06d1 0x602073c0e7028e 0x1f22582c17d0196))) (q (q (w 0x2ada583c09f0136 0x17ba584c7c911ee 0xd9a585c2c70c06 0x62a586c36b01ae) (w 0x1122587c1310a3e 0x12da04fc3c9013e 0x7ac1434b1181a2 0x2c462468b109627)) (q (w 0x1ef255ccab90c35 0x2c5e4bd8b158b82 0x265a58cc2b70bbd 0x1a34589499795ae) (w 0x12cc57384ba95af 0xc14324856495cf 0x146c2e088788c93 0xe324bdc97b162e)))) (q (q (q (w 0x2c5e1368b1385d2 0xc5258dc0d3039d 0x123c46e4b1d8682 0xdcc2d6862c91bb) (w 0x2c8624585f2963f 0x122c2f682ed0be5 0x2c9612b89649647 0x122c59182d10be5)) (q (w 0x2c9e1258a2085a3 0x2a8a594c2050631 0x10bc2dd4b2b891e 0x87416a8314965b) (w 0x2cbe556820b03be 0x2cc60fb81ef12c9 0x1772599c485096d 0x8bc4cc4b358a7e))) (q (q (w 0x22424ccc283060e 0x1c442f04b379292 0x2cee34682829673 0x12ea59ec2b70601) (w 0x1a2414143c7878e 0xe8c2a589648d13 0x2d061ef84ba967f 0x2d0e1da83c3114d)) (q (w 0x2ab25a2c3cd0975 0x18da014cb2f0052 0x36c25b4b47855a 0x25be11c896e9693) (w 0x2a425a5c2cd1345 0x25bc44d4b4d852e 0x25be41b875b1012 0x56a5a7c1f510e9)))))) (q (q (q (q (q (w 0x26425a8c5390a0e 0x14fc2ef499183d6 0x21c04a873e96a7 0x1ebc041874c96ab) (w 0x12ac0fc4b5596aa 0x7d4345828896af 0x2d6e04a873696b3 0x205a490c1f51241)) (q (w 0x13fc2704b4f969e 0x122c2f643fd87fa 0x1ebc097879096bb 0x4bc3ce4b5f9052) (w 0x23d25b0c8370f7a 0x22e25b1c1910176 0x2d8e4bd8b63130e 0x2d8c3d889cd0f65))) (q (q (w 0x2d545b14b6596aa 0xc740ec805b016a 0x19a25b1cb5701e2 0x2d540c8882112f6) (w 0x55c07680b50302 0x2d8c00288ed004e 0x142c078831d16ae 0x19a432387a88cd3)) (q (w 0x19a6078831d12f6 0x14cc29c81670a25 0xb9c156866896c7 0x240c139836b16c6) (w 0x14cc5b28b568cd3 0xe2402f8513016a 0x169c13b83eb081a 0x172418e84790cd2)))) (q (q (q (w 0xf7c1d583a90b8e 0x3c424583e307ce 0x16f42e2899f1682 0xb9c3f389030492) (w 0x17b406d89bf0c3e 0x19a630d85550bde 0x9b42d3873106d5 0x1032398c24904de)) (q (w 0x19a413a85a700b2 0xea42e3848b0e62 0x9242de85c5133e 0x187c17387e71206) (w 0x17bc2f680db137e 0x18ca206c61b0aaa 0x1c0e1bb86698e06 0x8fe11f86410d0d))) (q (q (w 0x223400680090dd9 0x3400487cc8e63 0x173410649039062 0x3c481420d851e) (w 0x2400686da9207 0x2d963db800f0f6e 0x2d9e2f789bb11fd 0x17c25b4c2ef06cd)) (q (w 0xe408f4b6b81b2 0x13ec27587928073 0xb9e1738b6896db 0x2da6111821d051d) (w 0x17ba5b7c45110b5 0x131c3b04b718a8e 0x131c3b94b738f42 0x13b43c74b7590de))))) (q (q (q (q (w 0x1bdc0f44b77905a 0xfc421e41e98c8a 0x2da65b4820c8def 0x103a5bcc3b70885) (w 0x1b9a5bdc4e30846 0x1b9e26683b714c2 0x2172530c2030635 0x16fc2a14b7d8bee)) (q (w 0x26c42894b7f8b7a 0x14fc40e4b818a6a 0x29362fa8a4c9707 0x2e161d483ab0a25) (w 0x14d24a6cb6d1299 0x2dac5814b87970a 0x12dc501810e96d7 0x11a423783b49713))) (q (q (w 0xeac50c862288d3 0x13825c5c61f0c0e 0x1841b44b8d829a 0xa941538b64971f) (w 0x2e4e01e811e9723 0x2a3616c80c11519 0x164a0aac06302a9 0x178a2c9c5d70b7e)) (q (w 0x26a42994b958e26 0x2e661f884d0972f 0x297a5cdc4710769 0x53c26f4b9d8bea) (w 0x2a0400383cc973f 0x13ac3d84ba18926 0x2e965b383149747 0x17ca5d3c6930c79)))) (q (q (q (w 0x160c1da4ba9891e 0x2eb6031815c9757 0x2ebe0d883251491 0x234e29f88d3141d) (w 0xbb42f480db05a9 0xc4a5d9c4b71763 0xf7c4fd4bb585da 0x34c16a4bb78966)) (q (w 0x4925dcc3190626 0x2d525ddc037020e 0x2b625dec46108e6 0xf7c3114ad98326) (w 0x6cc3d94bbf8966 0x14d20d9c8f50e7e 0x25440948f58a02 0x1b1c04486429783))) (q (q (w 0x2f162548ace9787 0x28622dcc5570b71 0xe1c0734a198aaa 0x1f9e00787e681cf) (w 0x2762530c10d14c1 0x147c35d49d98a3a 0x28062908a008d77 0x23ba521c51d1485)) (q (w 0xeb455e48ef8a3e 0x2f1e28d88e2957b 0x287a59fc1c9167d 0xe845394a1f928a) (w 0x17fe2a885fe94e7 0x2cc211fc1c5047d 0x15344b14b318386 0x29400280a692c7))))))))) (q (q (q (q (q (q (q (q (w 0x29e1678b6a814b 0x1fca593c00b164d 0x194c04b47f38a3a 0x20c448140978c76) (w 0x26ec30485ee8ca7 0x2dae1018aac9207 0x15825e4c0f11371 0x1c1054bcb8a7e)) (q (w 0x42c0e64bcd85aa 0x128c23a8532979f 0x17ba5e8c3ab075e 0x4243b14bd38ae2) (w 0x2f5e1f885a297ab 0x246635d89190c5d 0xc521f3c3e70085 0xb2c5b34bd98212))) (q (q (w 0x240c100854297b7 0x26225eec2cb0fd6 0x17dc44649898252 0x17dc3984bdf9122) (w 0x24006800f0e32 0xc241b34be197be 0x3c0e84309851e 0x2f8e2a98009001a)) (q (w 0x181a5f2c2c10fcd 0x187c5db8be7894a 0x2fae2fb88a097d3 0x55a5f6c5f71049) (w 0x2fbe586836b00c6 0x2e225f8c4a9132d 0x122c5014bf38bd2 0x4b4095864297eb)))) (q (q (q (w 0x2fde07a86428257 0x28a25fcc14f09c1 0xe245f24bfb8812 0x169a5fec36d06d6) (w 0x1a40b245458a8a 0x2ffe165836680d3 0xc52600c10b0629 0x300e16587eb005a)) (q (w 0xb40ff8be50629 0x30161f18622805b 0x301e16582c10c0d 0x30025f4cbe90c45) (w 0xfac2714c098592 0xc641008be49817 0x1c9c4004c0d862a 0x133c526862e8e4f))) (q (q (w 0x230c5138725149b 0xadc1814c0f91c6 0xcec19f8be29823 0x181c2528a029827) (w 0x1e9e3d389e28c0f 0x305603080651319 0x1d8a60bc09b0379 0x2c3260cc7710a42)) (q (w 0x240e64c1b848a 0x243e94c1d801e 0x307e42a800f001a 0x308642b81f51025) (w 0x23bc611c12f0f25 0x4bc3cd4c258316 0x1a9c1ac835b0472 0x1682613cc250cce))))) (q (q (q (q (w 0x4f461145a18472 0x1e0426389c69847 0x1e12614c97b10f6 0x1eba615c133027a) (w 0x1e3a616c51d0a3e 0x3dc3bd4c2f8262 0x67c3a84c3183ea 0x340084c338336)) (q (w 0x3c00486e0986b 0x1cc261bc881001a 0x2cec3194731801e 0x20940fa88989677) (w 0x30ee1ef88a69873 0x2eda61ec3dd114d 0x159c06981cf080a 0x1f8c5fa88a70be2))) (q (q (w 0x263461d83b50952 0x122c26f84231372 0xa0c0248b24987f 0x17d44d64c41850e) (w 0x1be430988fb0ac2 0xe5a4d6c71d121e 0x732621c325033a 0x2142622c103020e)) (q (w 0x1d42854c47812a 0x22e2624c17b02ee 0x186a45cc2970106 0xaaa625c5590aaa) (w 0x8941554c4d8446 0x2922627c0b70166 0x13c448c4a49864e 0xb2c2f84919870a)))) (q (q (q (w 0x151c2d2825098a3 0x264e0f1899298a7 0x2da62ac91509a1 0x1b1213ac27504de) (w 0xcd433b4c5789e6 0x28fe1c08a3e8cef 0x316627b84f30d8d 0x315a4f4c4c313d1)) (q (w 0x41418c4c5789ee 0x17f40f44c5b840e 0x1ac0bb41e98bee 0x317e382859e98bb) (w 0x230c3928aa7138d 0xe5c4f4864518b2 0x1ac446186ef15da 0x125c2404c619186))) (q (q (w 0x319609c863498c7 0x18ca2d7c6730b5d 0x69452e467395c6 0x118c29c4ae38a36) (w 0x14d4283846898cf 0x24c45264c698a72 0x3ec31a4a4d924a 0x280432f89d898d7)) (q (w 0x15941ea857e93b3 0x61c1834c6d8ac2 0x4d46324c6f8512 0x31aa638c63d18cb) (w 0x130c2944c6b81f2 0x31d6275862e98e7 0x14e2334c2390cd1 0x2243204c7788e6)))))) (q (q (q (q (q (w 0x8c41414c79811e 0x14de239853698f7 0x31f6275813d1499 0x31f263fcc5715f5) (w 0xa0a48fc13d123e 0xa0e15e8b31052a 0xd6215ec46b1735 0x3144fe4b9b8472)) (q (w 0x10f24fec35d06b2 0x1b1c1fb83b9089e 0x1cc05b43b98da2 0x187c1768b8a87ef) (w 0x1b460da817c85db 0x19145c5c70118d9 0xba4177831298fb 0x320e04a88ee9903))) (q (q (w 0x14d2642cc7915f5 0xc9c3c64c878376 0x1d0e3a182be9913 0x25e2645c4eb10dd) (w 0x92c54e4979852e 0x32360a58bfc953b 0x28c61b48a3106d9 0x323e31d865b0289)) (q (w 0x2bec362841d0c61 0x23a41444c91863e 0x190457d48e9831a 0x325652686669927) (w 0x325e57f85891041 0x1d0e0e380c50e85 0x1e4264cc29b0735 0xc7c31e4c9b870a)))) (q (q (q (w 0x295e2fa8a56993b 0x1d6a64fc0830e79 0x12a46034b6f96de 0x297e2758a5e9943) (w 0x1daa5e0cbc10f51 0x323a0b1c97302c6 0x2540c649738faa 0x30760068c1c9947)) (q (w 0x3296007800d02ad 0x125c20a808f1785 0x133c2688b0f08fa 0x271c49883d70cde) (w 0x13b44f688c90c66 0xa9c3f344ed8262 0x1f942764bc3854a 0x22743cd8883108e))) (q (q (w 0x1cc64468730994f 0x21e14b808712d9 0x32a63af83270e8d 0x2692655c1cb0625) (w 0x12b406649a587e2 0x254651b8950819b 0x21aa51bc3850f39 0x231a656c79d0262)) (q (w 0x13d436348c788a2 0x2de425c44f589f2 0x20fc3f988468973 0xc9c52e44f98742) (w 0xc625bcc7a90f82 0x19bc5874ad795ae 0x32c61998a3e995f 0x239a659c3850e4d))))) (q (q (q (q (w 0x22ac4e94cb5827a 0x18cc0788ad6996f 0xab44fc4ad78e6e 0x213c09987909973) (w 0x192c13e88ee8267 0xddc4718a790ce6 0x15343084cbb827a 0xc7418c4cbd8aa2)) (q (w 0xd4c1424cbf83d6 0xa1c65f839a86a7 0x28560848a14997f 0x1aac1cc827d06b9) (w 0x10743844cc18d6e 0xfda384c62b0c5e 0x1c0ab43f7854a 0x28dc1cb4cc3800a))) (q (q (w 0x54c0a887d2998b 0x332651f8c58998f 0x30d6004800f1869 0xfda066c0cd024d) (w 0xdbc13b43f788ca 0x333609e880e9997 0x2eb2667c07502f1 0x5e2582c433160a)) (q (w 0x472668c50301d6 0x73c6554cd381d2 0x25d64ba889e9957 0xd1466ac5890c45) (w 0x2b5619e8ad499af 0x2bc207fc65701fd 0xb0c5ec465798d6 0x3a409042c38672)))) (q (q (q (w 0x2bc433e81fa99b3 0x337603580b299b7 0x5f266fcc070c3d 0xadc4fc4b05960a) (w 0x18ec32d814099c3 0x14f42b24141818e 0x196e2278c728a7b 0x200e2688803099d)) (q (w 0x31ce1a186030c3d 0x1e82671c0490c81 0xc9c42f4c899912 0x3c3794ce59026) (w 0x233a673c00d0012 0x33a643187d5107e 0x1fa44438849119d 0x8e10f802299d7))) (q (q (w 0x5e2676c4eb10d1 0x3072677c38b04e2 0x7d45e54cf184ca 0x32be65786ea99e7) (w 0x253a67ac2f70bdd 0x20ec3d087c1025e 0x2bc056843299ef 0x20dc11c889a815b)) (q (w 0x32be6578a42815f 0x1c1e084870717b1 0x33e641480950f55 0x120267dc19913b9) (w 0x6c43b144818dba 0x243eb46dd834a 0x339a67ec00f001a 0x131c42f4ce79112))))))) (q (q (q (q (q (q (w 0x219467e4cff8ee2 0x3406263883a99fb 0x1d2261ac7551869 0x34043b64d038106) (w 0x341627d87909a03 0x1e42683c4fb0f39 0x6bc3b14d098262 0x67c39d41af8346)) (q (w 0x2e620d7c1af0e7e 0x239a685c18b0cbe 0x19a5afcb5b16be 0x33ec5b94d0d884e) (w 0x10ac2854b739a02 0x1d3c09e874899f7 0x343e0c681890106 0x3446085810d03a1))) (q (q (w 0x2282689c14d09b9 0x1340c54d15938a 0x18cc325868d0512 0x201268bc08911c6) (w 0x34544514805876e 0x1f9c00489a29a2b 0x33e409e884e9a33 0x346e0c68189012a)) (q (w 0x1ec25bbcb771055 0x4c44154d1d93c2 0x42456a4d1f8f1e 0x1a6e204869a9a43) (w 0xc64691c0310415 0x2f345dc4d258976 0x2fac5a94bb9941a 0x1e4a5e6c8a11136)))) (q (q (q (w 0x2b5a693c9dd116a 0x43458d4ad78106 0x10146554d298626 0x16d421682749a57) (w 0x8b41f342758b6e 0x10b62aa8c3e87cf 0x1e9a2dbc51d0ded 0x14644f446f78582)) (q (w 0x27a61d68a708f4f 0x16ba0f4c1c903d1 0x6d463445af8a9e 0x25ce41f897294e3) (w 0x230245cc1a11171 0x71c157451b8a36 0x23062908b5a855f 0xbb25adc1df17b9))) (q (q (w 0x145c48f42ed9292 0x13b628b84ec923f 0x2e6232dc5190cb5 0x15440f44b998a3a) (w 0x145e28b8a5e83d3 0xee228ec51d1005 0x66427643b98a32 0x228c5e6889489db)) (q (w 0x200e13282508a33 0x137c26d82cd02a9 0x64c3ce4a5f8be6 0xb240e741938f7a) (w 0x26560018994979b 0x2f7641689ef0f1d 0x299a0c9c1930efd 0x293c5724a67876e))))) (q (q (q (q (w 0x1a9635286e306b6 0x293e5c38c3d0a71 0x86c572c98f0415 0x280210dc1090632) (w 0x4bc1ad4c3f8252 0x269c2344d2d86fa 0x34be34688f2934f 0x268a549ca930769)) (q (w 0x1f8c50f4d319562 0x297e2458a5f1a67 0x10ca528ca511419 0x26442b2407180e2) (w 0x12ec23c83b70bc6 0x308c3d84991896e 0x14fc4c84d359856 0x22ce4598d149a6f))) (q (q (w 0x6fa68ac10b1255 0x34e605c80b500d6 0x1dfa10fc21f0415 0xa344ed4d3b866a) (w 0x2dc45ed89030fd6 0x240a146c2cb0a8e 0xb2c4f385430dee 0x1dfc1bb86768def)) (q (w 0x34ec4594d3d906e 0x42c4d148b38a46 0x62468e4d3b8592 0x2db429586f50cde) (w 0x1bdc09481530296 0x2b4437b4d1d8de6 0x347426387670ec6 0xa3452289a301e2)))) (q (q (q (w 0x22ce45982cb0dba 0x22cc46186b11a79 0x252c22e8ac89167 0x6943de494b8202) (w 0x28fc57d872c9593 0x2b464e38c5918ae 0x42425b85311345 0x3476084892c8a63)) (q (w 0x1c445f585311141 0x34da298c8b313da 0x11e45454d378212 0x172408484b71136) (w 0x14c444a8beb1142 0x52c37b45319166 0x6ac0d286db0f0a 0x7445ed8caa9517))) (q (q (w 0xa34084871e9a7b 0x20e269fc8b30a62 0x183c2fb839706ee 0x350e0a687c49a83) (w 0x1bcc1e780af0812 0xa4c53d8ad113fa 0x13943ce886b052a 0x278453c8aed072e)) (q (w 0x1fa42ec89c713de 0xddc44488871092 0x18cc32688c30d62 0xbe40fc8ac9106e) (w 0x26403580b69a8b 0x1bcc2e78b6f036a 0x1e74435829114f6 0x278453c84e50896)))))) (q (q (q (q (q (w 0x2b244e388cb13de 0x34fc45988371a8a 0x7bc6754a7b8a62 0x158c47e825f0832) (w 0x183430785fd0c62 0x145c35887250df2 0x7e44e688c30e66 0xddc44a84c3097e)) (q (w 0x157a0f7c4eb106e 0x1be430686310b2e 0x230c39985170e4a 0x7bc2e4889b139a) (w 0x20dc435837709d6 0x11e424583b7112a 0x29ec08484b70976 0x7be4598d3f0a62))) (q (q (w 0x1d843b984ed0f01 0x1ddc3b2876f0ec6 0x219c27688968833 0x211443f87b90f32) (w 0xdbc4b644ed8fc2 0x14c61b68369045e 0xdac1b482c90399 0x22ce0a58784912f)) (q (w 0x2cba344c6890731 0x2dcc3b14a7b8bb2 0x2dd25b9c0f10212 0x4243b18d01116a) (w 0x239c5ea4d3f81e2 0xcf45ec4d4581e2 0x347668e87669a8f 0xd2a6a4c1b502ed)))) (q (q (q (w 0x32ac0eb81db0222 0x6943c24d1d9a3a 0x64462e81ab8356 0xbae16a82e905d6) (w 0x1ee262ec1a50f5d 0x69436d4d4b834a 0x353e0d581471a9b 0x338a6a8c03d0165)) (q (w 0x2d2a671c1d5002a 0x173c42f4b4b8216 0x2ade1668ab69aa7 0x289c6aac7df099d) (w 0x7bc4514d5791c6 0x239c0788d5683df 0x356e0d287c09ab3 0x2d12256c4ad02fd))) (q (q (w 0x357625b84930756 0xab423c89690bc1 0x1d8c08489a3096e 0x1ccc4e38713098e) (w 0x357e0f785c30f7e 0x19dc3b14d619746 0x230c38f86b10212 0xdb41b4824b06de)) (q (w 0x1e7a6b0cd610596 0x131c09884191a6e 0x1c4c5b689c71ab2 0x1ccc2768ca70df2) (w 0x34dc3cd441983f2 0x4c43b087990f3e 0x2db44e38d59098e 0x16f439986f90e26))))) (q (q (q (q (w 0x2b5a276cd6103de 0x2b5e14b8951063a 0x42446085c119fd 0x1be429f899101e2) (w 0x1c22653c7330e26 0x211c67688c90bee 0x230c3928ca71106 0x5fa653c4c3097e)) (q (w 0x124c25383890946 0x268c25b8ad517ca 0x33fe0358109036a 0x2c446875d0f02) (w 0x22bc67f87569a6f 0x2b5c69b8ca71102 0x148c0fc89e1098e 0x13b46b0800b03de))) (q (q (w 0x22be2e181ee89db 0xec05a44ed89da 0x7bc2de84ec994f 0x230468488e689db) (w 0x13b637b84ec99ff 0x213c46080f11321 0x14fc2e0886710da 0x1be443681ef10d2)) (q (w 0x13b443387330e26 0x26460f785bd1ac2 0x32ce3c9894d1965 0x7bc4c885c30ff9) (w 0x3472276c6f709da 0x170c27689919a76 0x15e456844ed83de 0x271457686110666)))) (q (q (q (w 0x1ac4399871d0bee 0xccc64c4d099186 0x71c1af87ca9933 0x32c41cd4d37838a) (w 0x1b1c3628afb0e5a 0x1ac457689cd07de 0x1f2c41a83ef9186 0x130c25f882f104e)) (q (w 0x1eec11c87029963 0x35862758d57027a 0x358e3d787f30f75 0x11e41568d611961) (w 0x131c69f84b71346 0x13b40fc88e30c96 0x32c60f785c313c2 0x1b143078afb0735))) (q (q (w 0x273446484150e12 0x1c9435884eb15da 0x358626184bf1186 0x32c46b2c5bd03dd) (w 0xb343d285f29963 0x18b412f89629acf 0xddc53c8aed0c22 0x1c6c35884f30bee)) (q (w 0x271c20d88c30e4a 0x130c63f4d699196 0x342453c8aed0e4e 0x35ae46186b106ee) (w 0x130c27b833319d1 0xe5c316825f097e 0x29e46b48aed0e4e 0x1f5441f85f706ee)))))))) (q (q (q (q (q (q (q (w 0x219c46187250d62 0x13b4658882b10da 0x33a41e885629adb 0x9ec3ea883f12c6) (w 0xe5c149829513fa 0xddc53c8aed09e6 0x1be446186b110c6 0x106c319864d0e66)) (q (w 0x176417c89c71196 0x315c3174ce990ce 0x2bb41cb8afb0c1e 0x1c94358837714f2) (w 0x33a46b7c4c31186 0x1f54431883f03f2 0x35b42e18ce99056 0x13b60f784ed1962))) (q (q (w 0x318244bcaeb112d 0x17dc5be884b0fda 0x212c3f68ad095d7 0x2bac30885e107b2) (w 0x32f439987131196 0x1cb414a82930e36 0x230c3588397065e 0x1abc68486ec95a3)) (q (w 0x1b2636486e10382 0xdb41b782ad15a1 0x11e4202806506d6 0x271c27284df09c2) (w 0x170c276899103f2 0xa9c6534ad183de 0x18dc398875d1852 0x23246af844b15ae)))) (q (q (q (w 0x138c270847909ca 0x15c02e82ad0582 0xdac1b4824700ca 0x1ccc38981ef0a46) (w 0x318442e4ad789da 0xab42f0884b0fda 0x11e4695806506da 0x13942a784df09c2)) (q (w 0x1c4c392862f0c5a 0x1ac41cb831d0e66 0xa4c14a860f1186 0x2b5c1b7872d072e) (w 0x230c3588d3b1322 0x170c56884ed03f2 0x18a4462460f83de 0x1ac44e383350cee))) (q (q (w 0x1d946b546299186 0x1db43bd87810ede 0x1c6c65e81090c52 0x7e40058b2f1186) (w 0x2bb463f46298c1e 0x2b463f088331522 0x137c314848d0d91 0x13b40fc89c709ca)) (q (w 0x20e459a88348c53 0x350431783771066 0x14fc6b588348d93 0x17740e383a30a96) (w 0x1fb46b74ad78c6e 0x2bae41c888b1096 0x2b5c1d1854b15a1 0x35043648aeb0bba))))) (q (q (q (q (w 0x230c39286b10986 0x3402364c7330e26 0x1394084872706ee 0x1b2423c84df096e) (w 0x10243b34ad195d6 0x131c25b84e30212 0x16f45684ad79a2a 0x13b430781f90c52)) (q (w 0x183e0f785c303de 0x34f2314c7a5165d 0x144430746f78dee 0x1c8c628451189da) (w 0xb2c37b83690922 0x150c2818a1e95a3 0x122c25b8ad716e6 0x271c47184c70c96))) (q (q (w 0x1394276860f15a2 0xfc1f444ed8a22 0x32cc436403f8b16 0x52c5b68d5f0832) (w 0x106627685231322 0x14462638d3f096d 0x20fc4338d0910d9 0x230c38d89e1197a)) (q (w 0x144469f86288c1f 0x238c325860f098e 0x4a420c81f91a6e 0x10660f785c309da) (w 0x1bb41c284fb0e4d 0x53c0a881530e16 0x8e44f7879a8a23 0x148c5ee83770ce6)))) (q (q (q (w 0x1c2e2e181f88c1f 0x4a40a6860f8c1e 0x1b840e08d689323 0x7063e686ed0d5e) (w 0x26440e081490c1d 0x1c2a0e0c5110252 0x351425b84790d92 0x14440e084c70252)) (q (w 0x16f427681ef0832 0x170c59741c183de 0x1844ed89028833 0x12844f180d91a3a) (w 0x150c0e084ed0596 0x14444f08ce88a23 0x13ac6ab460f8382 0x4a4319866f1a7e))) (q (q (w 0x14440e08ce909da 0x7bc2e1860f098e 0x73c0a68a5e8a23 0x23742458b210942) (w 0x13b40e085430a22 0x2e643d741c19aca 0xddc28b44ed8f76 0x1ec43df87ab12d2)) (q (w 0x4242e08d5c8a23 0x694288460f8dba 0x7040f7860f1a76 0x6ac0a58d4e8a23) (w 0x1b744a58a8a8c1f 0x252e2758d548d93 0x8e433485ad0505 0x16f43dd428386ee)))))) (q (q (q (q (q (w 0x18c409f85fd0506 0x2e8c1bb894b0a2e 0x1a3446187250bb2 0x1144f689310c66) (w 0x1eac3d687b50f62 0xbe46a68109034a 0xa0e6a586dd03de 0x40459545fd8382)) (q (w 0x6ac36485fd059a 0x14440e081f90dba 0x70430782828bfb 0xc5c10f811c8507) (w 0x35c06880cb1396 0x17f436e81f90506 0x32e0e081910a22 0x2b5468c824717f9))) (q (q (w 0x1edc08489a30582 0x148c0d98d4d034a 0x4760d581910dba 0xbac36e81091345) (w 0x148c0d98d4d023a 0x4760658d150382 0x138c2048543143d 0x6440358cd10916)) (q (w 0x6ac29181b30dba 0xb340808aa2843f 0x47410f8d4d0922 0x70406581ab0dba) (w 0x5340a48d4c8203 0x70406581ab0202 0x40629f8bd68197 0x32e0f785c30195)))) (q (q (q (w 0x227a08ec1a50f6d 0xab42f1853f0b7a 0x3c425b89a308f2 0x22942e0885f1946) (w 0x1ccc38988e30c96 0x6940f78899101a 0x247a0e0c0cb0f82 0x320c33386a706ee)) (q (w 0x1bdc41d85c110be 0x1f040d281ef10de 0x87e0e080cb101a 0x170442f8bc91945) (w 0x20340d288e30c96 0x1f040f781c1043e 0x7060f785c30196 0x32ec41d421f9a76))) (q (q (w 0x1f040d2886f043e 0x33da141c0cb101a 0xfac1e084dd126e 0x42c24685a3097a) (w 0x16f444f89750a7e 0x18cc32688a51122 0x226440689ed0d52 0x2304078892a85d7)) (q (w 0x7bc10f82eb10be 0x20340e087c1034a 0x7045a582830196 0x87e08589b88383) (w 0x1aac1cb88d906b5 0x22bc0e042838d6e 0x1ec4290884e8383 0x12ec1e482eb985a))))) (q (q (q (q (w 0x4345744317821a 0x1edc29088548a23 0x12ec2418a8e8bfb 0x148442b460f9406) (w 0x148442d46ab8f72 0x22be28886c98f7a 0x183c1d784ff172d 0x25ec2e085fd021a)) (q (w 0xe143c7460f915e 0x183c18b48af86ee 0x183e4c789ae862f 0xdb246cc9570f1d) (w 0x2efc1da492b8496 0x13fc27e8a1f1297 0x25ec1858d2b09b6 0x17cc55b8945062e))) (q (q (w 0x264624584b70916 0x272e36d85210fa5 0x10b44de8623143d 0x252c52f49db8916) (w 0x53426d84ff09fa 0xc2c4e589db00c6 0x17cc2508991096e 0x251418b897b156e)) (q (w 0xddc4aa494b8916 0xddc1ad48d991b2 0x1b6c28f87d69323 0x297e60b844893b7) (w 0x147e435851f0f79 0x56a545c601133d 0xb345d44a8f9666 0x136c2418aaa859b)))) (q (q (q (w 0x111426d4aa392f6 0x345418b86f2888b 0x12dc2e787a495a3 0xbac18b89db0216) (w 0x222455149db95a2 0x297a551c9db080a 0x56c1da85390782 0x222408489db12f6)) (q (w 0x13f427f89db080a 0x276e4bd8aa30a02 0x276c4c588890769 0x25ec55184ff09fa) (w 0x297e1ff84da93b7 0x2162551c52110b9 0x1efa568c7bb0a42 0x193c59a4aa39546))) (q (q (w 0x276c364464f8c56 0x236619a88d893b7 0x147a56bc4a7023d 0x27a423a49db93b6) (w 0x1e963d284b688eb 0x188a574c5c113b5 0x54c2704aeb861a 0x14cc4bd4b2b87fe)) (q (w 0x42446c8c18965f 0x64418b8d150832 0x2dfc4a58aa30bee 0x106657482eb13b6) (w 0xab41b7870f16a5 0x6f2387c36d06d6 0x175c15382a90436 0xda416087e70b16))))))) (q (q (q (q (q (q (w 0x1cbc392880106de 0x138c2dc8479166a 0x54c3878065048e 0x2af449c85f70832) (w 0x13f428083b50a72 0x2a8c59784e509fe 0x170c5bf8ad11296 0x17f44bd89db0b7a)) (q (w 0xbac68a89cb0d56 0xf3210dc31715d2 0x1cd44d442a987be 0x11b457485fd05d6) (w 0x86e4bd89db0436 0x15040e88d1114a5 0x1b242e5821a862f 0x162e52f89d08833))) (q (q (w 0x86e10d85bf0831 0x10664e8840909b5 0x86c3d485211025 0x1c3e488862c8a43) (w 0x272a400c9a90d91 0x12dc26f841901a2 0x119c4d484831406 0x148220cc5fd12f6)) (q (w 0x10643644467864e 0x11145974419965e 0x22240ad44458832 0x2cbc23084450906) (w 0x147a20cc41912f6 0xbac4bd8b2f08c2 0x2af436444198832 0x119e23384459272)))) (q (q (q (w 0x12aa46cc5bf0d91 0xedc32485c303ea 0x148425b84b301e2 0x15dc53e44ab8d56) (w 0x16a435c871b0c26 0x2cd432787150e5e 0x139436484ab08f2 0x25ec2fb85390322)) (q (w 0x2b44355853f0832 0x119c551844511b2 0x13fc2fe84fd076a 0x1b22222c41912f6) (w 0x1ad2222c4450b7a 0x1e8440683851872 0xdac4b744678436 0x26dc233861f159e))) (q (q (w 0x9c08781bb116e 0x172c2e7844900f6 0x12cc24684d509ae 0xed41e0898b0b8e) (w 0x140410d85c1166e 0x14e40c88445086a 0x25ec20c84ff09fa 0xb4c1b6896e88cf)) (q (w 0xfa4305858f03be 0x46408b88b708ce 0x1ec013810f0376 0x135426b85cf0892) (w 0xf044c584b3091a 0x172c2e38889076a 0x13f427f821b0b82 0x106422285390322))))) (q (q (q (q (w 0x4645c4411792f6 0x2c8450f80d3177e 0xed452784b70436 0x122c4a284fd09fe) (w 0x2dfc4bd84190a02 0xed210dc6c9022e 0x86c245894515b6 0x106427e84ff022e)) (q (w 0x13f4400411792f6 0x45c2fe897b0832 0x1184444891a8437 0x45c20c821b12f6) (w 0x45c2e082ea822f 0x267a08bc1170a3e 0x6dc5c2421b97e2 0x10660fa88fa85d7))) (q (q (w 0x14e2222c2b111f5 0x25e439e44678322 0x208420c88948957 0x147e2468b7a8833) (w 0x14ca25ac3c50969 0x106440444d589aa 0x26fc4ce85ee8a43 0x253c407458f8c3e)) (q (w 0x27ea2fec81f0f1a 0x193e5208649890a 0x14d2355caf50a69 0xf7425946c991aa) (w 0x103e212840e8e2b 0x3b2397cc3d11a9 0x17a420640cf819e 0x49417880ee81db)))) (q (q (q (w 0x45c46140ef823e 0x20063748b98881b 0x2972404c4270815 0x29e2406c11706ee) (w 0x133c43548b7822e 0x2de246cc1171262 0x9c25d4911822e 0x320c42c491b8056)) (q (w 0x1ac411c866510d2 0x2ac249cc399120a 0x65c39e494b821a 0x4f4400496f8342) (w 0x219442a87b7110a 0x358c3d848019352 0x45c09e84ce92f7 0x26fe23c87f2933b))) (q (q (w 0x1eca400c1171001 0x6be0d787751866 0x207c44980951241 0x24424e5c1170f76) (w 0x317442849db86ee 0x293e0d288769483 0x2362529ca270505 0x1ec246cc0f10fbe)) (q (w 0x293c3dd4a5f834a 0x125c09b8a7294f3 0x2a8e08b86e894fb 0x45c1f88c2b18a9) (w 0x2b3e0ce87609563 0x303a568c117138d 0x21a574c1171972 0x21a43a7823906ee)))))) (q (q (q (q (q (w 0x22144df8944965f 0x1ac42fa86a4966b 0x45c1be8abf12aa 0x11e4529899c8d4b) (w 0xcd43b88109096e 0x65c1be885f19ca 0x160456f891894a7 0x294c30f86230bea)) (q (w 0x4cc0cb86a5063a 0x4ce42787af0f22 0x32522c0c2391561 0x65c6138c83055a) (w 0x16043dd879b012a 0x1c2c08b83771856 0x45c2728b850266 0x253c48b8c248b03))) (q (q (w 0x1c2c08b8c23012a 0x1ec44348793032e 0x13945c281330b02 0x2412099c5bd022e) (w 0x216409e8239136e 0x16065ab884f0f5e 0x3154043813d0e7d 0x45c11c83f106ee)) (q (w 0xddc14b89388d4b 0x1a943dd8759027a 0x6440dc8581165e 0x20042e1853916ae) (w 0x22b22c0c50709ca 0x1a9608b8c4301ee 0x4ce09985bd0b01 0x16061d483ab0a15)))) (q (q (q (w 0x2ba2385c7f30eb1 0x23ba400c13d06ee 0x1bac513866f1982 0x27f2456c13d133a) (w 0x25ea482cabf0c9a 0x27ec5ab8479115a 0x160427285bf0b86 0x2a9a456c3770266)) (q (w 0x27b44e38ae3124a 0x45c5ac4939822e 0xb8c16e8906929f 0x18bc227849b0bfe) (w 0x1bd4395852d0a56 0x24122ffc11706ee 0xa4c4a785ff0d72 0x8e404a896d052a))) (q (q (w 0x142c20985c316ae 0x16fc2a188670fc6 0x1ec4434884f1272 0x22b4430883f10c6) (w 0x4cc2ec84e506ee 0xfc411c8c548bff 0x11e44bd8a4f027a 0x16fc2e189fb16ae)) (q (w 0x29042c084e506ee 0x22b608b81330bfe 0x22b4482ca5f10c1 0x4ce2de81330bfe) (w 0x17fe15382a519f9 0x22b609e89151339 0x1ef248ac5891411 0x25145494a098266))))) (q (q (q (q (w 0x13944008a08928b 0x240a099c13310d6 0xc12400c1e70aa6 0x186a194c32903e2) (w 0x141c2848c4b1756 0x188c2e682089413 0x11342278a728413 0x34c39c4a53892e)) (q (w 0x2a4e1a08bd88e73 0x247a4cfcc4b133d 0x2a9e333891f8d4e 0x2ac630d85670bd9) (w 0x12ca574c0f70f19 0x128c2548b2f9562 0x2d5e08b88c89697 0x2b3a50bc91b142d))) (q (q (w 0x6ec29c4acf832e 0x23b2237c46f16b3 0x65c3d94b6d878a 0x6223cac1ab0f2a) (w 0x2aa234fc1170d3e 0x1f7c4ce4aa981c6 0x288e0868a22933b 0x21525b9c0991a99)) (q (w 0x58c1cd4b35966a 0x2ea608b872c96f3 0x227c3ac8979103d 0x45c0fc8a3d0fe6) (w 0x33fc574876092f3 0x24c4267897b0262 0x45c0fc819113da 0x16fc4df89fa947b)))) (q (q (q (w 0x26fe2728829106a 0x26064f182cb1301 0x150c23c85c3147a 0x26fc27285bf13f6) (w 0x4cc5c2850f1702 0x1d2409889d8937f 0x20a441a878f0f56 0x18cc35c897893b3)) (q (w 0x12ac3d04979822e 0x2c0435c866f161e 0x25ec4c089790c66 0x11e42e1845916aa) (w 0x27642df89fb0a86 0x2e040c889bf0376 0x2e1409984e50a26 0x29a2255c1170a1e))) (q (q (w 0x12ae5c284ab0946 0x28dc08b816314b9 0x293435949798322 0x1ef4656833513a6) (w 0x45c451879d0efe 0xdbc5c78bfe937f 0x2ad41658d3d137e 0x2e040c88979148a)) (q (w 0x143c2728133106e 0x1d8c0d3878492f3 0x12ac4bc41a7959e 0x1e443f9879a92f3) (w 0x27b449884cf0262 0x26024dfc11712f6 0x11e44df428d851a 0x25e42a18a1f137f)))))))))) (q (q (q (q (w 0x26fc4fd497989ca 0x27b446c88e6937f 0x28dc4888cad022e 0x15cc5d248d989ca) (w 0xb2c084831b0976 0x25e45c289bf11b2 0x13942558133106e 0x1e740cb87bc8ae7)) (q (w 0x12ae255857311b3 0x1f8c259856f13f5 0x12ae5c284ab0946 0x11e43d586e90d75) (w 0x1e3c2e28b8513f6 0x27fa2b9c1170266 0x12aa374c633064e 0x263c38f45738ae6))) (q (q (w 0x58c1cb4979935e 0x17ac1b6498f946e 0x2614142822f0b4e 0x4a44c781bb16aa) (w 0x24c435c868d099e 0x64427289ed0c66 0x45c217842708f2 0x169447289b4931f)) (q (w 0x1164272898f1302 0x143c5c285130b92 0x16f44fd811708f2 0x12ac2e28ae10ae6) (w 0x17145708b81170a 0x12ae2558b850a1e 0x2b8414686e91029 0x20ac5c285bf0a86)))) (q (q (q (w 0x12ac3c9886f0266 0x2b845c04573822e 0x2e142b981910b7e 0x45c4f645738a1e) (w 0x12ac2b9886a8dd3 0x23962de886a8ae7 0x34ca255c4ab0ae6 0x29da2b9c4b30ade)) (q (w 0x1bac37186b90e4a 0x1e3c1f88385099a 0x45c4158829106a 0x27661928772931f) (w 0x1ac43a789d30376 0xe1439688c3052e 0x6444df8793102a 0x170c22c864f1702))) (q (q (w 0xe14459472d822e 0x19bc39281890c5e 0x4a426786eb0dc6 0xf9c2eb48b3822e) (w 0x16c45985ff1386 0x3c408681bd02ae 0x2a4c51885f512f2 0x10bc39682cb13c6)) (q (w 0x263c2e18b0b0a26 0x150c4fd8479091e 0x64462589a90b7e 0x1394099864f1702) (w 0xf9e5c2850f0956 0x17fe3c886bb0f5d 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,515043509127709532471063355532),(17,126455515504777),(20,599232499111764944048062873743),(22,68915671629080378624761991),(28,7416311777694326096007),(31,596751179678757247349001887889),(52,386605299826214757733571640212996262854666),(56,71334740861516989502693515),(67,2914855805465093472273),(75,1582191371073917348503010435743750),(79,936862535503716487),(82,113261375783055),(83,1099011912359174291),(86,71334740848004539675189385),(87,1080992565912002603),(101,74961887142613322434355294),(102,74053495659447466765525128),(103,954879131560116373),(114,64383048328715367900954771),(115,8117409665079062012051),(118,75264598447100660375011507),(119,64078972100324597892792456),(127,14462490561363849658374),(128,109412029908202684592807978),(139,95),(142,15368724513),(149,123615100178952994481725446),(153,1094496220117319739),(160,1683603422718953213516427619811334),(170,914332989407846546),(172,119859250954395),(173,1026944424327389391),(176,212523165492200682788326650029407069528578917757329434),(177,136351656902713),(201,131951865561121),(211,10470228001),(213,10469777441),(215,123155504037921),(217,15033565217),(224,74961887142624318423048286),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,4464639043075850993704),(247,74962256289190918019096670),(252,11677712430),(253,10847144912192706764806),(260,1121523866068074694),(261,1035923583082487942),(262,55012618834602977764950150),(265,891425031574011810672575840326),(269,75264561576132711257186504),(271,133605361115283),(286,13355924648406880313355),(287,163425616307353245215308726278),(288,2150183021712667094620374800023562),(289,10994736881380184383498),(296,1053937981860438154),(305,8356652368420498398775396960296989),(314,8855504637145870639246),(321,129361814882669232803545114),(326,74962366969679005011632311),(340,1049465170840576134),(343,2028404386284037923462673126735878),(349,11289668611578937106450),(350,1085492868750647441),(351,11289920815357093109778),(353,133602945179801),(358,133605830877331),(360,8966135553747634798738),(361,1089971177462849682),(362,1089973376486105234),(368,1058448728716075162),(371,102816753819818),(373,8302030248547204735129),(374,75264561576132708304052391),(378,121508719665298),(388,465521978879489530049099808910),(395,8634098652475416461446),(404,11437526317883373985814),(411,614054529363309102598229131288),(425,91276150149420264703877134),(431,423370803921633306),(467,14794739153262386675778),(476,4549806655356813774617112663118893514687528970),(478,1468216364308684806),(479,136903493353653),(483,15503843478),(499,73451135926196073838264476),(503,11053799358312140271849549419528039948636249145376),(507,72845418363038630533013646),(510,1058469622188712090),(518,413),(519,1053957225595887754),(524,93700606493217119598428207),(527,9150404769024406110233),(529,120410617782426),(534,133606300934298),(546,11437526324480443850790),(556,1094498417932353582),(557,1026937277300465809),(558,1035929630799093894),(563,15101198369),(564,1026944424327389329),(567,123708548259985),(570,75264561576121164908560528),(571,1080987070167130256),(575,1522266157712302098),(576,1751962932847730706),(590,123615100291544634567647238),(592,1094498968359362743),(597,9150679556780054921372),(598,74054823978158554413744268),(599,9003002016999626956948),(602,115462211027079),(604,100953054245924120553930766),(618,1013430326843277515),(630,104580717400684026562592794),(634,123314123386407213708361757),(636,1053962165746786371),(647,123160135155868),(648,13893034119),(651,63778184716348),(652,111834788989416825522274354),(653,29319845686869884500394006),(654,57491443542417847953778846112267059206),(655,8634062628074497925258),(656,93700606493217123155779634),(659,13318999609771288756258),(664,56523849801454888566390798),(667,1085491220019650705),(670,1612413468081176614),(672,16242262243),(673,15705358563),(674,1090000867967975594),(675,1859759),(686,62871706699349633019265160),(692,15638257874),(697,1117026313754616018),(702,1621353597059530792),(703,1621361843598065704),(704,123160135155913),(709,8634067138824709456011),(711,9187577560622265974936),(712,1080992019110232232),(713,74962293209714411527602344),(720,32644945066126123295170586),(727,32947139636544433371283490),(730,131957302051020),(731,12322906976431257542726),(732,130307833176236),(733,131957301805228),(749,14020043460559512240179),(764,247603725700719154157431570448),(766,777497073694674804761036185626),(767,12766074726298262585422),(770,9187564044322335940742),(771,134706416222343),(772,136355885252788),(775,1094477526070378631),(779,544992735825428536),(788,599232500034115663481835536518),(793,3539038),(794,14351864145614343323654),(795,1666398390298755122),(796,14499438098204019736582),(797,14647012050793696149510),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,423369154989801494),(804,1094501167584100552),(805,3514655),(806,3547451),(809,837768498281513018),(811,16616688722534411586584996290064736266),(813,12987052816778924777545),(814,3318043),(815,2842911),(816,3416349),(817,3514653),(818,3383583),(820,3948026603128125538351),(822,136905573933257),(823,3547423),(824,14499591230488700059682),(825,423371354281426970),(826,14794739135668052885538),(827,1441218407722090521),(828,3187015),(829,133606032556210),(830,3186983),(833,3186987),(836,2213825487468602114080),(837,2482270),(838,3547439),(840,846779544618852499),(841,3186995),(844,3350835),(845,1094503916765421707),(846,4280058989255642726426),(847,16926990787607296603275286),(848,3547447),(849,8929070911221921120426),(850,2213857004418918203417),(851,3416379),(852,3416427),(853,1026944423521681565),(854,13208332681418425950255),(855,80273610948675),(858,2213825487468333629454),(860,3547457),(861,1558295504352436253),(862,2028448957264014187361744988487686),(863,208914994790459),(864,3285329),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(868,1026944424797077664),(871,1058466873409495179),(872,66497856761726133561598092),(873,3383631),(874,522480785271013458),(875,3514703),(877,80273610948638),(878,10201341985),(880,1035908187906162790),(881,3383643),(882,1720343),(883,492728548786953075409384194062),(884,416),(886,1089951383434608754),(888,3514721),(889,131951194357894),(891,614091710215434752724690944134),(892,3449191),(893,11585073225236054728730),(897,51681006338090),(898,3481963),(899,7822248250200070234248),(900,7707602883516972952303497768403010),(901,70727473524130234071900176),(902,2170450587824091512782729209135118),(903,522476934429868064),(904,3416435),(905,3449203),(906,14094573769),(907,63140763971218915807341201539184787522),(908,1116972981198831736),(910,3449209),(911,73450729886136376067539078),(912,1053922586415644778),(913,136355885326525),(915,544998783139414076),(916,123709018448075),(919,8966144564247773536465),(920,1089970077414260850),(921,3440734),(922,1035948325114331336),(923,423355959239426062),(924,102266997989527),(929,282270278373146871828672757766),(930,53199119357155448965939336),(947,684627416971264024),(964,14094327955),(965,9187523510829667917998),(970,15033663521),(978,1035928531287326867),(979,12987052816778052313120),(993,73450729886136926427529384),(994,8412701696994047139994),(996,819735405792378934),(998,837749804301860922),(999,133605764063437),(1001,927821796849270862),(1003,981864992377716826),(1005,1008886590141939808),(1007,1228883),(1009,133605831188693),(1011,1026919683100868776),(1013,1094477526137757862),(1015,1441184320109936669),(1017,481935743771099215),(1019,1666395090622799925),(1021,1026942225236975816),(1023,133055538389193),(1024,136355751174322),(1025,1053939631262097546),(1026,10067009607),(1027,13208413748962376736809),(1028,1053963823470985419),(1030,3959881760),(1099,6936818045462168944774),(1107,16309248198),(1108,196819561537603),(1109,2629919),(1110,27808651527886044909617183),(1111,12483526717),(1112,51680267993117),(1114,10551947470165694996502),(1115,3959816224),(1116,3468240113277132259345),(1117,102816283074587),(1118,8264979067335235330075),(1119,3383599),(1120,355810211233259542),(1121,3383390),(1122,544999332895195192),(1123,3579078221298600763409),(1124,436900847076114464),(1125,436900846807679008),(1126,16309330098),(1127,2028448957264014187371642338213922),(1128,3481959),(1129,4243233078744483151910),(1130,1026944424931451080),(1131,136905574195431),(1132,16107405345),(1133,133605428519114),(1134,133605830647955),(1135,11142297321521979711530),(1136,1080983767806124125),(1137,3506270),(1138,15772368986),(1139,423355959239458838),(1140,232746933813729620145547165710),(1141,131951864815675),(1142,13288808583),(1143,10551947470165694996494),(1144,10551974509357457203214),(1145,11142315338119512449038),(1146,123709756276893),(1147,1094477525801844870),(1148,981898531575742554),(1149,1396182408629731366),(1150,175925820325936),(1151,136355885252793),(1152,14027399318),(1153,1117026313418735794),(1154,123159932780577),(1155,3578934093467349237791),(1156,136905372786872),(1157,3481935),(1158,132506252288160),(1159,3449143),(1160,1116992767172804638),(1161,707150362641645626),(1162,136905372393641),(1163,2580767),(1164,522467590057222173),(1165,1171591),(1166,3481903),(1167,126039482249344109966221343),(1168,3800452647788931833870),(1169,1040432131183337622),(1170,3416445),(1171,1117015865104793657),(1172,14315123807345938333762),(1173,842270998598467723),(1174,824241204979908742),(1175,2892111),(1176,3416411),(1177,2744607),(1178,990912328639307915),(1179,1026942225773822109),(1180,4464548965583128100895),(1181,1053905541636317214),(1182,1089999759597133854),(1183,8634085096041432768608),(1184,1053937981860438171),(1185,8265123215508995563547),(1186,1094501717272838348),(1187,14295441555),(1188,16711983288),(1189,12282380423),(1190,123159933321309),(1191,463901001343385614),(1192,423369154452783121),(1193,6494024117452704669832),(1194,522468138336845856),(1195,522468138068213789),(1196,8486484158686758821927),(1197,7674750867052342616200),(1198,102816753819802),(1199,226503422312480),(1200,2213875032012842336282),(1201,2454431560583041301546289728946210),(1202,2028404384168011861222355525255174),(1203,2170465435547780508135207559380998),(1204,136347294523422),(1205,11142315338119445266446),(1206,2213825487468602064910),(1207,85771570913311),(1208,1008927826727501980),(1209,539769060099315557196938428422),(1210,9150639005139001606187),(1211,679959),(1212,8966153550553756844182),(1213,8634058124470709272606),(1214,8264789916147932979215),(1215,1008885487811026959),(1216,614091710215610409055291891886),(1217,132506252443855),(1218,131951059410991),(1219,131953073455153),(1220,102816282927131),(1221,13893181590),(1222,133605361270938),(1224,172627285393434),(1225,136351858401432),(1226,1338782651207984607975840436797446),(1227,75264561576132711257112776),(1228,6288294749438710112992674367979542),(1229,16710967353),(1230,12765822489534757560351),(1231,1121530463741853896),(1232,136901547139241),(1233,8486326530506415587462),(1234,12765628837499559862298),(1235,8412728722437417648273),(1236,1085492869623087313),(1237,136905439903956),(1238,1042418959786412277014991396902),(1239,1094477526070509718),(1240,15101173920),(1241,100617260679225),(1242,1094477526070542490),(1243,95667175931953),(1244,16309248150),(1245,133605831123122),(1246,1094498968963555482),(1248,6715398548333900587023),(1249,8154384215269987958920),(1250,544998783139381304),(1251,436900847076180000),(1252,423388948615282714),(1253,70730646769443124713750575),(1254,53332421525578),(1255,2028466290842674116885172300431366),(1256,8634067138824709456076),(1257,175925618802717),(1258,7505387856700126030729720984199195),(1259,109412682498185),(1260,981868287690743863),(1261,1116992767105695774),(1262,86441664356061815668711446),(1263,127007485812883),(1264,53332421574688),(1265,1099011914909311159),(1266,61057026490673648194666635),(1267,8966176068551893532811),(1268,136905439715529),(1269,127007687368839),(1270,3407966),(1271,436900846807285789),(1272,103366643630131),(1273,63778922938460),(1274,12765845008632473411666),(1275,8966176068551625236614),(1276,423371354281492506),(1277,126457931743432),(1278,52174511276858908223245567086349860904),(1280,10551893412126692425745),(1281,1720455),(1282,436900847076179993),(1283,1950088878576943126),(1284,9187577554025129418909),(1285,15503376519),(1286,8486331036855090659496),(1287,3473502),(1288,16711065657),(1289,1121528812662317265),(1290,136901479940249),(1291,7674566194725924208775),(1292,1080992019110232231),(1293,208923651702844),(1294,15503868111),(1295,1117026313418997970),(1296,8929066404872709161106),(1297,13490380935),(1298,1967626492089843368627883596832785),(1299,3514715),(1300,986403780672577675),(1301,1612416766616289350),(1302,3468343687822224572433),(1303,1622099),(1304,842272098311438490),(1305,8633918497494601515146),(1306,1053958323832209555),(1307,16107405373),(1308,56523849630343394514133074),(1309,15504007378),(1311,1842027227269890082),(1312,123159127375905),(1313,12765628834200219279389),(1314,16308953235),(1315,1053937981860438159),(1316,544987235649716256),(1317,1121529913046376658),(1318,1032515441575013017177448480794),(1319,1053965465220816927),(1320,8486331036855090684078),(1321,282280555681626284708025982994),(1322,1228871),(1323,229264616816700),(1324,100949106390483070995275783),(1325,136905506611381),(1327,119853277724705),(1328,100617260753031),(1329,1630361895557636173),(1330,1711504753772953657),(1331,581655),(1333,136905506963669),(1334,259998239548003133278107533346),(1335,16308682899),(1336,1026944420635943057),(1337,34458075586179676921987090),(1338,1666430276203339874),(1340,128657893703713),(1341,569508639874179046496250413171),(1342,2312442310330493794903455841902619),(1343,136904701190297),(1344,133055538430150),(1345,133056410894537),(1346,1801502528748806162),(1347,15503401095),(1348,13289054361),(1349,75264598469620858676224200),(1350,1378133375638200343),(1351,8966144564246968131734),(1352,175925820260384),(1353,136901480038553),(1354,1026944424327372960),(1355,133604555956371),(1356,914334090999840907),(1357,914333540640178315),(1358,846779546028187787),(1359,226503153811488),(1360,8965964399367460831366),(1361,347),(1362,136904768422005),(1363,86749393111868661788270623),(1364,720662262310920328),(1365,1026944424864284879),(1366,8929061901822569136274),(1367,133055538405577),(1368,9187577560622601748679),(1369,15503794326),(1370,15503646855),(1371,1094498968963309715),(1372,1121529363693338845),(1373,9187568552323835527389),(1374,136905439977673),(1375,175925820325920),(1376,1049465719119863958),(1377,136904701304985),(1378,121510733373638),(1379,14094557385),(1380,16106922017),(1381,102816619479187),(1382,8892393620597372199057),(1384,53332488683552),(1385,136904701305001),(1386,6752269527285920612497),(1387,7859263322892843270280),(1388,86441664338046867269173273),(1389,133605361311945),(1390,1094478076094898330),(1391,126457663258707),(1392,1035949424625959112),(1393,53330340937759),(1394,1035923583082487958),(1395,13288923274),(1397,1121523862846365847),(1398,175929981050912),(1399,1711543786435682336),(1400,14315123789751940145186),(1401,122407096840658888262115334),(1402,1026944424931295389),(1403,1026944424058880157),(1404,1441184319908610073),(1405,14905419600110645796898),(1406,102816485294234),(1407,819754099772031030),(1409,1094478076094660755),(1410,39216688545572550453213186462837874828),(1411,7637771781922016583734),(1412,601707171482019217629267410998),(1413,1121529913046163637),(1414,103366643761299),(1416,14698111123),(1417,103915862720668),(1418,1695774),(1419,103915862761628),(1420,13651113095330338922551),(1421,98416425255046),(1422,1121496924475826326),(1423,1711431637256331309),(1424,133605831172274),(1425,133605831172277),(1426,16616688737389691836617105506075492358),(1427,8929066404873044705419),(1428,1040432681274695830),(1429,990912328303599755),(1430,131957301944492),(1431,1121530463943188690),(1432,2089335797133173826439968242941962),(1433,16309198998),(1434,8966171588043553341531),(1435,15369437304),(1436,1878064824006098994),(1437,423364756406353958),(1438,11437499272096421175334),(1439,29922832695026112912244742),(1440,15638012054),(1441,8966158076695788814540),(1442,1035941177415876742),(1443,1666430276538884178),(1444,12013715603),(1445,1121529913381986517),(1446,1441184319505956881),(1447,8486511180284925698087),(1448,8412728729037641613469),(1449,13651113095330943262770),(1450,113259361722383),(1451,53332488618016),(1452,123709018022033),(1453,74962366987671961165291689),(1454,134156727894235),(1455,510087516991996268718086938646),(1456,131953878859803),(1457,8302016734450257854619),(1458,98967590600734),(1459,1117026313418776754),(1460,55919534564749182701256838),(1461,73146875099735434166681735),(1462,13490135175),(1463,1080977169931051089),(1464,134156727500975),(1465,52895891710510119625957409),(1466,9150566928848098377817),(1467,8265123232005697019962),(1468,11807033199947459985440),(1469,8634062630277010899082),(1470,1089984367642452046),(1471,1974499),(1472,1013429777154179228),(1473,8486321992267675230262),(1474,121510666248348),(1475,1013429776415981724),(1476,115460935975058),(1477,123323642009937538569273382),(1478,990912328102027403),(1480,1085466478122246174),(1481,7416311777694326096017),(1482,1896078671618916402),(1483,1085492869623152852),(1484,12765628834750780792858),(1485,11585037196439035723823),(1486,134696483389500),(1487,990912328639144093),(1488,73148498570860252624437448),(1489,119853277749278),(1491,11326751249810657181730),(1492,4026925088),(1494,981896331680506002),(1495,436900844592824345),(1496,134704335896755),(1497,134702658117782),(1498,1103483076057931942),(1499,128108541395150),(1500,599232499111769452597506064552),(1501,828755250907390087),(1502,1085491219280551951),(1503,136903292166328),(1504,927841582420713487),(1505,8892357563211104788625),(1506,134706416558269),(1507,28723388447),(1509,13208386729564038815782),(1510,842273747645841542),(1511,824252750187544710),(1512,8855450582408893153424),(1513,1099011915244781735),(1514,100615447625752),(1515,13355924648408021327914),(1516,101167352135833),(1517,9150679559526753444023),(1519,136355684065397),(1520,9150675030637351862389),(1521,124806650757288),(1522,8412557571359201657000),(1523,134706416476340),(1524,9187568546274843492532),(1525,133057014079605),(1526,1116992770998689846),(1527,8043694750228364476572),(1529,9039999070894703181970),(1530,16309248135),(1531,1012654900665982928595003260938),(1532,990912328102273181),(1533,1058466323049701515),(1534,68915671624569631903293594),(1535,1094478076094898346),(1536,101167352135827),(1537,1094477526137757831),(1538,136903225057464),(1539,1103498469489172659),(1540,102816686727315),(1541,120410617364555),(1542,69823878640316744065187990),(1544,11437499272096421175318),(1545,1121521114201645228),(1546,133605361016971),(1549,846779546028318867),(1550,1026919682631098536),(1551,927840490828922958),(1552,8486430115490425069607),(1553,981870484633411611),(1554,708167594684214036332414230542),(1559,6862891406993494630427),(1560,69518842685763405895426071),(1562,810742502202146832),(1563,1035926881885814886),(1564,9150620988537844391975),(1565,133606300934345),(1566,133605361328329),(1567,10552235711536962986001),(1568,3367548648892260790728930442054176270729756678),(1569,1441184869798633497),(1570,94018513068170),(1571,8265069139324829949967),(1572,4543799557155107736773363735101585),(1573,2040037),(1574,1080965627274182828),(1575,594274089419844137426158207116),(1577,124806113878154),(1579,14942313113000029519938),(1580,15052993577442286829634),(1581,1040432681274515591),(1583,1914089222441812010),(1585,1522279352187379730),(1586,117570471193471488694116358),(1587,123708950970513),(1588,1026944420837302417),(1589,117570471175457090184601610),(1590,108816532174561988472799270),(1591,6288294709540321106910483858055195),(1592,16616688732437931716369072554770653190),(1593,136905506594969),(1594,1711431636585504828),(1595,132506251952273),(1596,122406174417886809864421391),(1597,11142099159290017587238),(1598,59485386955573298366970991795922845730),(1600,103916131229862),(1601,86441553765684210439553055),(1602,2028404384168196360188290884845583),(1603,123709823328401),(1604,1116992773615460380),(1605,1117012562409168989),(1606,68915671624569631903293579),(1607,1825580289944514897476308764278790),(1608,34711779049106740402409148945044988408885317853218),(1609,2028404384168196360188290012364806),(1611,9187527987488173162550),(1612,1441218403963764753),(1613,113260167282749),(1614,117269494108169190139822114),(1615,5756032695184325312527),(1616,1103503417291497651),(1617,86441664446142054620454934),(1618,68916815309192502525001883),(1620,1116992772810154000),(1621,828762946549137542),(1622,1080983767805583387),(1623,32342123337914710390710286),(1626,3468397745861227175958),(1627,157783676944413),(1629,3468397745862233817119),(1631,792372905794208177751364730894),(1632,129357276573792385525563407),(1633,119857237680263),(1634,1441283832623333408),(1635,8080601748622762098766),(1636,247617327739620402908436430882),(1637,8707655931444491026493),(1638,6863008500583537827867),(1639,66498483964537087903039633),(1640,66196547657538609962229900),(1641,55617266144289887205113992),(1642,136905372401833),(1643,136905372278937),(1644,6789217058629136621718),(1645,16949685320931284633034605010952142854),(1646,62870046285209169762017416),(1647,9187433414645045977267),(1648,4243174508307478405146),(1649,16616688715104353277841031299877453839),(1650,1117005969499996217),(1651,131953476337832),(1653,72538648572195291275821096),(1654,1053962166686457949),(1655,544750745893543643508466991252),(1656,1026919682966642856),(1657,108203104088588605979025455),(1658,1094498966950027442),(1660,927843781712404495),(1661,1008927827197329617),(1662,981883686357368922),(1665,6862837345655286128655),(1666,927827291655610446),(1667,131951865110621),(1669,2170450588126765901213887908495374),(1670,66800715464475091397607563),(1671,5801308944721869864786460504481814),(1672,124806851911818),(1673,8117553796212875042955),(1674,14698340499),(1675,3468199575932750782475),(1677,5801308950768048489361797980348438),(1679,8043618171433854951451),(1680,824251651280019601),(1681,1035937327380496551),(1682,8486331036854822174870),(1683,708167594684214036332414230550),(1684,828762947891421322),(1685,66196326490279354777616518),(1686,1414162721943052317),(1687,15975362285431414972430),(1688,1035928531555958934),(1690,119857236893723),(1692,554660008236408864685138469000),(1694,74962366776000577105117318),(1697,8412701696994047139979),(1699,100617260703897),(1700,56825306493165181198278796),(1701,126450683093025),(1702,657601420891791393),(1704,62871558931738411075223692),(1705,136351186878542),(1708,3468402267053040590874),(1709,136347495702561),(1710,73148498570856949995421830),(1712,1349339380851994751774655781594989149255122976),(1715,8966153571994233585811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc43cd86bb0f75 0x17fe08b84cd0bfe 0x1334327c3f11135 0xe141cc86b10dc6) (w 0x295c35946bb822e 0xe1423c8399165e 0x261442d879d0d76 0x1dfc19288208d77)) (q (w 0x17d4597472d93a6 0x24942ff862f08f2 0x1cb435886b30dc6 0x2ffa396c79d070a) (w 0x16c03089c304da 0x28c40218157194a 0x296c1658a45156a 0x1aec0dd872d15a6))) (q (q (w 0x13942e68459106e 0xf9c6258b850266 0x12ac5a585130322 0x11661f3886b0a1e) (w 0xa3c2c88aeb0419 0xd9c1c6826d03ba 0xf3402d80610976 0x20dc5188cc302ae)) (q (w 0x267c2f486030ba2 0x4cc22c89fb091e 0x11661f384ab170a 0x1aee6258b4b1515) (w 0x226c3de8cad0e19 0x11645c0470d822e 0x12ac5c283e70d76 0x11662de83e78a1e)))) (q (q (q (w 0x143e3ab81f50e8d 0x28c235dc9190f79 0x1e3a0abc24f02ae 0x4cc0ab882b0d76) (w 0x180c2f485e50b4e 0x10bc22c899f0bea 0x11e424787fb0a26 0xf9c2e289fb15c2)) (q (w 0x55e5c284ab1896 0x2e221f3c4511449 0x2a7455044598f12 0x144e08b868a8957) (w 0x2e6402380810281 0x1b4c371843f099a 0xfc4228852d0dde 0x45c1f34081822e))) (q (q (w 0x29cc09b8b988283 0x12fc2618a27089a 0x27845e388c90fe6 0x3c425c43e7822e) (w 0x283c51684791216 0x1d441f880850fe6 0x45c42888770f66 0x130c22988ce8973)) (q (w 0xe041c1829b097e 0x24e452489e11192 0x217c3d788130e9a 0x45c429883d0fa2) (w 0x1e8c040873e8d17 0xf9a040c7bb0f5a 0x231c3ac875f0ea6 0xf9e25c868b0102))))) (q (q (q (q (w 0x28ca25cc1171a15 0x2bbc649468b91ee 0x1ac406380fb0276 0x1fcc46084b9124a) (w 0x25452489ed1186 0x21dc43e87b3102e 0x21c442087d910a2 0x4dc24046e3822e)) (q (w 0xe046ac83ef15e2 0x2b8c52484bf0986 0x1ebc6728813138e 0x20f43e8885f10b2) (w 0x7e437185d910a6 0x201422143ef822e 0x120608b83f10fe6 0x3584371c4bf14e5))) (q (q (w 0x12043f28883113e 0x192c078818b026e 0x13e41eb844d1216 0x232450788e31182) (w 0x45c04a85d9138e 0x10fc529852a8903 0x24c448586ef099a 0x45c333866b0cca)) (q (w 0x12ec23c86e68e5b 0x26ba373c117096e 0x7323c4c207021a 0x2ffc56e8061028e) (w 0x20b40d287aa9167 0x263e3f98876918f 0x20d24dfc7f3149d 0x26da4e1c8290fe6)))) (q (q (q (w 0x58c5bc89510e16 0x45c46186b103f2 0x24340db81b90322 0x55c1468b3515ea) (w 0x287c23c85c31386 0x4cc2df85430fc6 0x12044c7428d89ca 0x287c23c897b07de)) (q (w 0x260408b81f90a86 0x26fc4bd44818a86 0xa342408a410e17 0x287c23c85c31386) (w 0x150c3f1813309ca 0x3c445c428d8b7e 0x188c3a486e7063a 0x161c0dc87ab19f2))) (q (q (w 0x139457a89a90a72 0x120608b88291062 0x1cb465180f10dcd 0x33e40d284b9026e) (w 0xfc4240882d0f56 0x20a441a882f03f2 0x55c09985d909ca 0xa342df85430fc6)) (q (w 0xda2240c1170b86 0x6dc56e8b0317e6 0x24345b1861b02de 0x312c57a89a90b0e) (w 0x643a1472d8a12 0x16642b2894f18de 0x27ec23c89cd0b2e 0x24741eb871715de)))))) (q (q (q (q (q (w 0x2494358890f0df2 0x283c6ac89c71192 0x345c4f688c30e66 0x215c3d788131842) (w 0x2144429883d10b2 0x2b7c4c74599822e 0x272c02786569193 0x23043f28883103e)) (q (w 0x25ec3f989cd099e 0x1ac44fd8aef08f2 0x230c27c8931124a 0x1664464811713da) (w 0x45c0fc860b0bb2 0x104c2c0813309ca 0xa34240872d0a16 0x16fc2a187e302ae))) (q (q (w 0x11e438544f98b86 0x139427c8a4113f6 0xa34240872d0b02 0x16fc2a187e302ae) (w 0xe240068a3289f3 0x25e408688b302d2 0xec427c82cb122a 0x1204585872d0a16)) (q (w 0x1f8c0ab828d0b86 0x2e9a146c5bf0a86 0x18bc15f857b04c2 0x17d416b861313e6) (w 0xab406085ef1206 0x1c6c48788fb060a 0x1ccc19381f5124a 0x260440a89ed1186)))) (q (q (q (w 0x139443785c30ffa 0x1f5443187e30bb2 0xafe08b88671056 0x62c07c80fb191d) (w 0x297c04a8d171182 0x7d4471864b0f62 0x45c3ea883f02be 0xd9c13285d68903)) (q (w 0x33f43e183890c32 0x205416589e3122a 0x10bc2e187fd0902 0x1cb428588610856) (w 0x20ac43382bf1616 0x150c3f1828d109e 0xa360ab81330b7e 0xafe28385091289))) (q (q (w 0x27b41b4893113e9 0x13e63f9889a8903 0x15ee23c84e510b6 0x1c8c45942bf857e) (w 0x7422ccc78913c6 0x6cc1f34657828e 0x774132801e87cf 0x59c6298c4507ce)) (q (w 0x13941b483670296 0x313c1f3401f82be 0xe240b7836d148e 0x10ac218801f02d2) (w 0x128c2f584bb0a16 0x176427285730ade 0xafc2c085cd02be 0x4cc0ab828d106e))))) (q (q (q (q (w 0xf9e52083ee803f 0x6cc1f7cb5512d9 0x8bc4a981f9130a 0x26d45f18c4d0452) (w 0xe240b783170fd6 0x15c41b78169070e 0x7c3c488b30ade 0xa3441b82bf0b9a)) (q (w 0x7e08b813302ae 0x11e42cc84f907cd 0x173400f87e3143e 0x4cc2728837057e) (w 0x82200fc28d02ae 0x179457a85830786 0x142450489451896 0xec09342098a0e))) (q (q (w 0x7341b342bf868a 0x12ac18bc8f7028e 0x52c32b43e7953a 0x45c32784428957) (w 0x15be25583688a13 0x19bc0c580810f65 0x2cc37581b316aa 0x13940948167099e)) (q (w 0xda4040c11702be 0x282c48d802110b6 0x10c42b7811703f2 0x128c2f5850b0856) (w 0x173441b8a3b08f2 0xa340ab801f0412 0x2c519456f8266 0xfba2b9cb8908b2)))) (q (q (q (w 0x8bc02e8c4f130a 0x744285836d0856 0x15cc24784a30bd6 0x1b740fc8133106e) (w 0x14c21f7c11710f2 0xec4c281b316aa 0xd1431081270bce 0x20dc2c281f907de)) (q (w 0xc4a1f7c1170266 0xfbc1658c130402 0x5a41b78133106e 0x2f8c0b7817302ea) (w 0x20dc2b78389070e 0x4cc14681570412 0x280a0bac5cd003e 0x5d40028a330bd6))) (q (q (w 0x4cc41b856f02d2 0x5d62e68157051a 0xfbe0a581470fa5 0xc5a298c7891165) (w 0x17a42c743178296 0x29fc2b9cb890adf 0xdac47b8247183a 0xec418b8b0306d2)) (q (w 0xda218bc8371616 0x41c01080810ade 0x280c505891b08f2 0x10c421581f9062e) (w 0x45c104883710b6 0x1d6a040c8370a62 0x8bc02e8087189e 0x15cc15f80a4810f))))))) (q (q (q (q (q (q (w 0x296005836d00ce 0x17462781b3010d 0x2c2c345800d014a 0xe241b7811703f2) (w 0x1a2c569800c810f 0x21e1c48b0b010e 0x2457385850ae9 0x5bc04380050796)) (q (w 0x2040b481730712 0x10c421583b110b6 0x20610488371616 0x1ef43bf80f71945) (w 0x142a043c1171042 0x17340ba87e30102 0x55c099801f0412 0xa34435828d1012))) (q (q (w 0x2060d18140803f 0x150c3f1857b143d 0xa34435828d003e 0x163c2f48480814b) (w 0xf1450188ed08f2 0x50608b854307ce 0x14e41f18b9d0c35 0x13940a0836f02de)) (q (w 0x174408b8c4b15ea 0x7c0528133106e 0x7320a0c157051a 0x5a44da81758496) (w 0x288c16688b30ba2 0x312c57a81410a86 0x7c09980a5106e 0x267a052c157051a)))) (q (q (q (w 0x13e20a0c9fb0bd2 0x216c2c089fb08f2 0x1394146801f014a 0x7c146886a803f) (w 0x20da052c5c9003f 0x4ce099801f0b7a 0x1dfa104c5bd003d 0x248407b898514e2)) (q (w 0xc9c0fa8095060a 0x45c44a88210f7a 0x45c399890f10b6 0x5a41b3428d9146) (w 0xab4144822f06da 0x1ef420c81f5012a 0x26b215fc8951042 0xa340fc42cd864e))) (q (q (w 0x7c05282090b8a 0x824444811702ae 0x288c25586f6851b 0x20044c08af5148a) (w 0x141c14682cb0b8a 0x294099801f02ae 0x7d461887b8851b 0x1ccc48786470602)) (q (w 0x107c5024317822e 0x58c18b88170ed6 0x16944814317822e 0xf2e1b4836d070e) (w 0xd9c23c85a5143d 0xf2c0948169099e 0x30e21f3c11709ca 0x243c1808c21057e))))) (q (q (q (q (w 0x45c507891d0e66 0x2eec0b68122857f 0x311401b82bf063a 0x93c12489f7183a) (w 0xab44fd85eb0b4e 0x7e41568317058e 0x24c41f3811709ca 0x45c570882113da)) (q (w 0x2b84285842f084e 0x17142c0813302ae 0x2941468209003e 0xec41d9850a806f) (w 0x16940b48bfe8413 0x55c57089810796 0xb2c00f85c50b02 0x2941468209006e))) (q (q (w 0x3b45c440378266 0xdac58183690b4a 0x3b60b78167036e 0x24c41428989099d) (w 0x45c31989ed0d1a 0x186c25984790bd2 0xf8c1ee898516aa 0x1394076853908d2)) (q (w 0x7e46258af50a0e 0xdc09980a50b7a 0x29608b8157003e 0x732076c1a11401) (w 0x22cc0b489b513ce 0x2945228a230266 0x7c0ab8c4b15ea 0x17d451c40a5806e)))) (q (q (q (w 0x27ec4cf814108f2 0x7d44104141822e 0x13940a04157912a 0x171409980370b7a) (w 0xde00f80a50b02 0x7e01b88e5003d 0x292201bc1170e65 0x6a439f40a5822e)) (q (w 0x356c43e41338f0a 0x205c0d287a88283 0x5a620686ee82cf 0x2ffa0d4c1171391) (w 0x4ca104cadd00c2 0x14e4239813392de 0x2b845d042498322 0x217a146c01f13f6))) (q (q (w 0x2a0c57a42bf96fa 0xc6c5308bce862f 0xc7415689608797 0xf8e1028b290636) (w 0x6320c4c1170311 0x45c297418d822e 0x106608b852a87cf 0x63a0c5c1170315)) (q (w 0x45c268418f822e 0x10ae08b84ce883f 0x14b2218c1170999 0x45c2944481822e) (w 0x133e08b84d2899b 0x110221fc117087d 0x45c21e4441822e 0x110e08b8442887b)))))) (q (q (q (q (q (w 0x22c2268c1170e6d 0x45c4e244d3822e 0x141e08b89dc89f3 0x2312285c1170c8d) (w 0x45c3194529822e 0x14b608b88e28a57 0xd7a297c117141d 0x45c473435f822e)) (q (w 0x15be08b8a588a63 0x232a0fcc11703f1 0x45c3814573822e 0x160608b88d28af7) (w 0x2eba2c7c1170da9 0x45c56c4599822e 0x179e08b89f28b4b 0x1c9a2f5c1171849))) (q (q (w 0x45c4fc4633822e 0x193e08b86688c8f 0x2cea32bc1171499 0x45c4904669822e) (w 0x19ce08b86728dab 0x28b2375c1171171 0x45c65d46f7822e 0x1c2e08b8ce08e07)) (q (w 0x349a393c11711d1 0x45c687472d822e 0x185e08b86168e67 0x346a39bc11716bd) (w 0x45c4f747d3822e 0x32e08b80ca8ffb 0x7ba400c11712a1 0x45c65a41ef822e)))) (q (q (q (w 0x22c608b8ca29013 0x290a08bc1170381 0x235414641c19546 0x22e66258b969167) (w 0x77411185b90bad 0x62445a8c2e9187 0x23260f58c6c918b 0x632465c0850319)) (q (w 0x29c43cf48d38106 0x2396533844091c7 0xc5a473c06b02f1 0x131436343178a02) (w 0x22ac55f48e98982 0x17340fc492191de 0xcec5da861e928b 0x258604a844092a3))) (q (q (w 0x1202038c5b300e1 0x16422d9c44d09d2 0x4bc0c549799682 0x2606079864292f7) (w 0x1af24c4c14f17f9 0x2c924c7c499018e 0x2fc026801b0422 0x6340c58287050a)) (q (w 0xb7e16f866f0d1a 0x2fc00d804d0c85 0x22c40c58287050a 0x26b604a8665117e) (w 0xe62497c92f0901 0xb7e35c839b05be 0x26de35c868d197d 0x188c1ef8a190631))))) (q (q (q (q (w 0x1efa4dfc3410976 0x19bc29549c3834a 0x1efa4e3c18f138b 0x33724e4c75d0342) (w 0x65c47149cb8136 0x270c43d888d0f7e 0x103435848e39392 0x1efa4e4c3951387)) (q (w 0x238e4718781033a 0x10c24eec23906bd 0x3441b649ed89d6 0x92c1e549ef8592) (w 0x2c5c0ee820c93e7 0xedc4b0420d9626 0x27de29f889e93eb 0x1d6a32fc65f099d))) (q (q (w 0x19bc0c549f9810a 0x284c29949ff8db2 0x16fc4fd88b3172e 0xadc41b4a058b82) (w 0x98412c835c9413 0x235c5db861a84c3 0x27fe4ff843e91af 0x242c299844b087d)) (q (w 0x62c25c866b09ca 0x103454f4a0f87e2 0x245e48b835c9427 0x14c2512c40d12bd) (w 0x20aa516cb571286 0x2892396c72d118a 0x6b440048c586de 0x28ee30c8a0c9473)))) (q (q (q (w 0x120251ec713006d 0x6743524a4789ca 0x195e27886568d4b 0xe241cb81970f21) (w 0x2ce43744a4986de 0x169609885a4949b 0x2e2527c40309c5 0x1aaa529c09d0066)) (q (w 0x13ac20c4a57921a 0x22ae455818894b3 0x297603a846b0175 0x266252fc7050a5d) (w 0xb4a4ccc68d0d42 0x30431f4a6181b6 0x29a616d863e94cf 0x29b2190c3210e85))) (q (q (w 0x6dc52b4a6d842e 0x29de36b852c94e7 0x25061b4894106cd 0x78c2de8b7f19ea) (w 0x8d44b242c7858e 0x62c1ae8049002a 0x1a9c296864b0a62 0x13ec5ab49658dd2)) (q (w 0x2a0e2fb85e694ff 0x137a54fc46d11a9 0x14ca0aac4db02aa 0x65c3f74aa19166) (w 0x339c17783148fdf 0x2a8e0fe888917ca 0xc5418e89c313a5 0x1e741b187bd032e)))))))) (q (q (q (q (q (q (q (w 0x14624e1caa30712 0xc7418a82ad05da 0x14ac38986b9072e 0x172446c836f006e) (w 0x99c1c489c3136a 0x14624e1c2051546 0x80c44b4aa3947a 0x20140d44acf9386)) (q (w 0x1e7444d84f10b02 0x54c0a5886b0b92 0x22540f580d70de6 0x22841018acf0252) (w 0x8164e18bff040a 0x20160a3814b0de5 0x134a56cc9c31835 0xc24148829f12de))) (q (q (w 0x812184c2450f3a 0x16c1848315048a 0x1ef44e18ad90de6 0x8161018acf100a) (w 0x255a030c06106cd 0x64c05388a317d6 0xc7419c82f30676 0x21ac27883150f3a)) (q (w 0x339c03086f302a2 0x7f4444820517ca 0x2b3c402879d1386 0x29e18c80618406) (w 0x68414780990eb5 0x1ac41ca83970522 0x7f61b7831d081a 0x29c12580610f7a)))) (q (q (q (w 0x225c0a98d5c840b 0x144d785cf0b9a 0x81610280610016 0xbce2e685c91545) (w 0xc261568061135e 0xdac3ad8c3f0f79 0xe5c147836f013a 0x173c42d8a130522)) (q (w 0x14ac35c852d0c96 0x225c0ce87bc912f 0x9141a0877f063a 0x29c184833f19ce) (w 0x81416486f30582 0xcf467340a780c2 0x29c18d42058672 0x27cc147406180c2))) (q (q (w 0x1ef40ce84d100f6 0x184185830d01e2 0x814673877f0446 0xc2612582e6814f) (w 0x29c18483cb05cd 0x29e030830b061a 0x674173c8ab072d 0xdb43de836f0252)) (q (w 0xc2c18e80f106ce 0x1dfc053824500c2 0x7f437943098682 0xc243de8993020a) (w 0x29c122836713de 0x29e030830d0616 0x65c29841fd8626 0x2014184c79d0f7a))))) (q (q (q (q (w 0xdb409481fd0406 0xbca0fec06101e2 0xbce0fe82cb055a 0xdac0948a9d0611) (w 0x1ef40d086f68613 0x28404c885b0eb6 0xf2e60486f286cf 0x184053824b1a51)) (q (w 0x80c1e546f785e6 0xbcc053824b0dee 0x42c08686f285e7 0x177a37bc0610797) (w 0x226c29f8805947a 0xab445088950b92 0x29c3f585f50626 0x89c1b3828e912f))) (q (q (w 0x3c456988970c3a 0xbcc37b824b00c2 0x1ec26842f3814e 0x1e74147819706cf) (w 0xbcc5f28bfd04da 0x184078888906c6 0xc4c3de86f70496 0x92c18440a7814e)) (q (w 0x1bdc03080f1014e 0x1bdc12581fc814f 0x1860538061061e 0x20ea053ca5f0b45) (w 0x75c15541fd864e 0x4f441b41d783b2 0x281c29542ab90d6 0xc2615b835e85e7)))) (q (q (q (w 0xc8c1b98c710315 0x2ea433780fb063e 0xd7e29584d11426 0x31ac1ad83710c79) (w 0x319464e461d830e 0xabc30e85310a16 0x22c048852b0c9a 0xe6c1af83730646)) (q (w 0xabe20686b10732 0x2dea1afc4250ab9 0x15760058151146a 0x202230ec0d10d21) (w 0x6d45c9469181ee 0x225e0a381768def 0x234a455c0950885 0x25c427148d38342))) (q (q (w 0xab4323496f89c2 0xb045f44971862a 0x2b4c16580a10616 0x16441d58cde8143) (w 0x170c18589c38c46 0x21aa050c0a10b9a 0x6743d9470d8e1a 0x21d24f9c6dd0eea)) (q (w 0x9a4128493f927e 0x4345e64269816a 0x178c1e68a2e940f 0x1c442de893d0b82) (w 0x24242c387b90dd2 0x281c00282ad0c46 0x28be16587bf0616 0x6443ca85d30a75)))))) (q (q (q (q (q (w 0x28d64c189fa8ba7 0x1d643ae8b530ead 0x4a41b582710162 0x14c4388807b0106) (w 0x10c0df86e909a2 0x3c42e98a350212 0x16f40fc85890b0e 0x32342ea861f0bea)) (q (w 0xab430f8be71942 0x1f9c1238a2f000a 0xb0448486230b12 0xc2c4a485c30596) (w 0x2d4c43441bf940e 0x32842568c0684e3 0x1b603684ad8c3e 0x270a2e9c36f1751))) (q (q (w 0xc3c2e6828f1342 0x6fc503824b0616 0x124a050ca070142 0x2840fc428f894a) (w 0x175608481a6861f 0x1bc03584750a75 0x11d60a58af502fa 0x11d40d380cd0c3d)) (q (w 0x6444a4858d045a 0x160c23a85d4819b 0xb2c31180cd1386 0x6440df8949140e) (w 0x4244f940cd8616 0x12e443540cd819a 0x1ef223ac7bd1136 0x12ca23ac475012a)))) (q (q (q (w 0x16341e6861f17ce 0x188c50380050b0a 0x161616582c10616 0x54c4a6847510b5) (w 0x11d6123836b0252 0x1f9c23a814b00d9 0x6fc50382c10b0a 0x334187830b1292)) (q (w 0x16ec1d7899680db 0x17144e181dd0b1a 0x93c1b580630a8a 0x281c165862300da) (w 0x1b60df830b1292 0x27d223aca370731 0x242c29984b30896 0x216c07888b10cd6))) (q (q (w 0xc3c3de861f17ce 0x187c65080cd037e 0xc2c16582c100da 0x15e02b836a80db) (w 0x187a066cbc50c3d 0x187a2c2c4df17ce 0x15a42e845bb851e 0x3342c286230b76)) (q (w 0xc3c13c806d06c6 0xb2c16482c1037e 0x17145db430f8616 0x3342c285bb061e) (w 0xb24160806d06c6 0x1b618586230596 0x1eca066c1910a69 0x24cc455430f9746))))) (q (q (q (q (w 0x52c47343639162 0x15a60c887950366 0x2c208ec11d10e5 0x2ff4035822d044e) (w 0x6443ca81b30296 0x2dbc43c45858aaa 0x157c29f88a08bab 0x24cc27588f89267)) (q (w 0xdc37c887919da 0x52c4a648f9876e 0x26145d4493382a6 0x328429a49a18136) (w 0x12b24fac30b0c3e 0x1e540d9814b00d6 0x6441858a0713ea 0x6cc04d8584895b))) (q (q (w 0x281c185862313ea 0x12b41b0819100da 0x1ee449e880486c3 0x13443de44ad8f7e) (w 0x3c4402c07b0b0b 0x138249ec1bf06c2 0x140a98d2b0436 0x14cc69c49f59292)) (q (w 0x23e42408878945f 0x12cc517844b08c6 0x1bc431185770212 0x252410d85bb0a5a) (w 0x1ef4041875a91f3 0x27d447c85851293 0x270c113858d045a 0xd8450380f10592)))) (q (q (q (w 0xb2c0fc830b0c46 0x6fc050806d0b8e 0x1b603685cb127a 0xbb2050c3850e79) (w 0xcfc48a8319181a 0x1b416082cb0fce 0x89e4e288ee837f 0x1c32116c0f112e1)) (q (w 0x216c3ce87bd012a 0x8744ae8c1c8583 0xd861a0862285db 0x14c22c2c12902f1) (w 0x1b418c422d845a 0x175c30c890280db 0x2ffc1358cf10c33 0xb2c0ee8a0d0bde))) (q (q (w 0x9cc136861884d7 0x17bc0ee8a0d04d6 0xcfc481426b8596 0x175c2dc8b968c33) (w 0x18643f58a510442 0xb1c2de826b183e 0x26ec4d485c30b7e 0x170442a82cb16fe)) (q (w 0x8244a581d88443 0x170c1658b7f1ace 0x34144aa426b8b7e 0x6c4135836f0712) (w 0xc7448183410ee2 0xb1c2df81dd141a 0x170411088510b86 0xb2c5bf85ef0bea))))))) (q (q (q (q (q (q (w 0x19dc48a885e84d7 0x25041b7840d0d62 0xb1c1358c1f0b7a 0x170442882cb0b86) (w 0x351c3b842218442 0xb1c1358c1f0442 0x88616585c30b82 0xbe018802f135d)) (q (w 0x9ae4f782670c39 0x99c1768be30cf5 0xbbc10e82cb136a 0x1ec432b878485db) (w 0x1ac435986650316 0x18740e645b9872e 0x314c250461997fe 0x2c4f780d504d6))) (q (q (w 0xc6c1768adc84d7 0x1c7a176c2cb062a 0xbb446e85470ae2 0xb2c003826b0636) (w 0x348c0028ae684d7 0x8742a3857108ba 0x876165831b062a 0x213c3c889190f5d)) (q (w 0x52c0a985cb08bb 0x9ac30781cb0e3e 0x128423c831b05da 0xb2c10e85ef0bea) (w 0xfbc663845c8ae3 0x17d42b882030b9e 0x87425085ef08f2 0x80e165831b05da)))) (q (q (q (w 0x2924663831d1805 0x199432b86b1109e 0x1ebc0cb81890cce 0x28c4094836f0f22) (w 0x8760f182cb0712 0x24cc3de851b12f9 0x1124225845b02b6 0x18c02d84b10b72)) (q (w 0x69c08681d902a6 0x26ec5ed831d0682 0x7e42a18a0d0942 0x8742e785c70b96) (w 0x7741b780f104d6 0xe24518812903ca 0x82a0ecc1e30596 0xbdc6408b7117a6))) (q (q (w 0x52c1c6420b83be 0xb2c105822103b2 0x9ac11086f30406 0xcfc0f7897e843b) (w 0x25b434481eb0fd6 0x116c0ad8985035e 0x307408484b10892 0x12842f789bb0ab2)) (q (w 0x92c2a181f90ba2 0x73402e806513ce 0x9ac10e89b5045e 0x88410181d906de) (w 0x216a0e6c2cb0416 0x43411081cd0b96 0x43430c41cd8406 0x73610181cd0412))))) (q (q (q (q (w 0x28ea0ecc0350169 0x1b418942038b1a 0x7fc19e831080db 0x288c1da420b820a) (w 0x7fc19f806c843b 0x9ae2e182c68443 0x162a163c2090c31 0x6ec6334311926a)) (q (w 0xfbe6258ab8867b 0x2b8222ec3ab1515 0x8ac461451b8756 0x9060e282408457) (w 0x80a2b8c54d14d9 0xeac01f42038b06 0x162e1d0898e807f 0x86a2c6cc4b132d))) (q (q (w 0xe3c648421b9896 0x32e30580ca8b73 0x2d2222ec3b308b9 0x11c401f45ef81a6) (w 0x42e08587a4807f 0x24aa307c109137d 0xc9c3d4461982a6 0x15ae2b586228c3b)) (q (w 0x2ac2205c4250815 0xc9451244258c02 0xddc55388f08caf 0x56402a81808cef) (w 0x33bc0bd405582ba 0x1db419a883a82b3 0x213c09e88288cf7 0x1a4441646898f5e)))) (q (q (q (w 0x1ecc43088170eea 0x17ac68f818a8d67 0x123c16785f28bd7 0x57602d815c8e1b) (w 0x2d5a3d2c9c50315 0x11445ab48c3861e 0xb643a148dd8346 0x1e52478c307060a)) (q (w 0x1f0247cc19102fa 0x7f440749198c3a 0x208419388a283fb 0x24ce1938abe9257) (w 0xc74512493590de 0x230e46187b2927b 0x216a4a5cc470f65 0x3724aac7bd012a))) (q (q (w 0x1540bd495d8206 0x25c6275884e80ab 0x14c22b8c9630ae1 0xcc41cd497d8252) (w 0x19e633c86fc92ff 0x275a4c7c4051a85 0x265e05b80b5036a 0x2c6c06881d10be5)) (q (w 0x280c20484b709be 0x2ea24dfc8db0916 0x113c62c4987930e 0x18f24e1c41907ce) (w 0x8543188aef04be 0x9024ebc399072e 0xcd43e0424184aa 0xf5c0b049ef8ec6)))))) (q (q (q (q (q (w 0x38412e816482c3 0xe9c36386550c8a 0x596601871e81c3 0x225a0f4c1e90b3d) (w 0xdf4385425d81c6 0x4241a08ac086fb 0x19562df87bc874f 0x19543db85c11165)) (q (w 0x170400f471f8f7a 0x27d61f8843e912f 0xbc609282f1023d 0x19ca503cc231a3d) (w 0x17c2194a238472 0x28d60d08746945f 0xb7a51bcccd1029 0x21244c2875b0342))) (q (q (w 0x316a51dc7e9110e 0x58420c4a3d8682 0x1bbc1cc83970902 0x199c33286610d62) (w 0x263400f466186ea 0x297e2ec8abc9493 0xc8c5788c7b0c79 0x10742ce4a6d863e)) (q (w 0x8442b04415882a 0xbec47e42118432 0x103432786690d62 0x20ca10cc3770472) (w 0x207a20ec8350a7e 0x1c042bf4a8b9706 0x1a1e34382429547 0x2352553c8f705c1)))) (q (q (q (w 0xeec35e4ab188de 0x11f423d8bd7009a 0x2e64221841507a2 0xfc44fa87f30a7e) (w 0x289c29787051216 0xf4c26644438a5a 0x242c37881850882 0x113c297852d16ae)) (q (w 0x118c230898488fb 0x1d6c0d087bc899b 0x28d651a87a88d7b 0x68439d875514e5) (w 0x20c16f4755833a 0x212c3df875d1573 0x2ae614b8ab89583 0x1e62134c80304d1))) (q (q (w 0x69443c4803870a 0x2ae42954acf8f7a 0x2b760038b6a95b3 0x219a56fc1b918d1) (w 0x332a570c7b90e06 0x2b9e1cd83970522 0x5f219cc33919a5 0x1de03b8277085e)) (q (w 0x5ac0b68a9917f1 0x129c38384930296 0x48c0ff84b7125a 0x170c0118ae5024a) (w 0xb2c08483191812 0x65c3cb402397b2 0x14d44d3871f0247 0x4cc0c8846f0a72))))) (q (q (q (q (w 0x1eda0b5c795034e 0x4240b541238246 0x11bc364416d834e 0xdbc10488ae84ef) (w 0x1c1e4578a248d93 0xbf440c881112c9 0xa6c16c81c50182 0x289433986470a62)) (q (w 0x175214dc377116e 0x19222eac44b0a66 0x19224d3c9a908da 0x1c544fd46498756) (w 0x1bbc369843c8e2b 0xed421284b29533 0x7245eb87e4884b 0x13ac5ab41c9838a))) (q (q (w 0x62403f8c6495d3 0x2a7c29c4aeb831a 0x144c1424a9f8a6a 0x28fc1968a248a27) (w 0x2c0644587ed0c8a 0x15c2587caf918e1 0xb9412d849f07b2 0x289450985290c2e)) (q (w 0x5a420c83e70836 0xcd40d8884b0fda 0x19120b4c781098e 0x2bbc2d68afb12fe) (w 0x222c42587ed0e2e 0x23a4362889d1016 0x2494358844d0b7a 0x10345ab84c1098a)))) (q (q (q (w 0x170442e8ad10dd2 0x1e040d8888b1096 0x1efa1ecc1691142 0xedc25d80f11182) (w 0x14b436b880b0882 0x106604a87be87cf 0x202c2e0885d07ce 0xf643c081b10a4a)) (q (w 0xc941c789fc87b3 0x222c1498295157e 0x8e4295864d0d72 0x1ae4548880b113a) (w 0x270a1f3c1b10a56 0x6c4445884b1602 0x106c2e0885c8837 0xa54149852d0de2))) (q (q (w 0x1064143441b9016 0x1b42e081eb10ba 0x16641cd8823063a 0xf641f388390836) (w 0x5a445287810362 0x202c295868d0d72 0x22820b4c8a10b7a 0xf6642e81b18b82)) (q (w 0x15cc273844f0d8d 0x1bc42d988e915a2 0xcc450943e78a5a 0xdfc5124419852a) (w 0x4b431a8af1065a 0x3cc07a8adf0f3e 0x25446082df0316 0x2ae43ae866f111a))))))))) (q (q (q (q (q (q (q (q (w 0x1fb4425888b0f7e 0x5a443d88e30a56 0x5a61ec880b0f02 0x22843ae847316b1) (w 0xf660b4880b052e 0xb7c04a833d10b9 0x1fb41ec87bf1582 0x5a4405888b1096)) (q (w 0x133a1ecc8e30a56 0x289c09b85310186 0xc74462441b8a5a 0x1cc2220c12102f6) (w 0xed40158073007e 0xcc52e80b90176 0x1c224fc1b5111a 0xed4398807702e6))) (q (q (w 0x17402f803d0076 0x1bb403580b70176 0x3ac07482bd093e 0x1c60da888d01c6) (w 0x28fc62484950d8d 0x2d5c23e836f089a 0xc742728937144a 0x1c437b81210882)) (q (w 0x21ec0b4888d036a 0xa4446080f11142 0x14ac42582df052a 0x62c094888b0fda) (w 0x202c0d8885d012a 0x14b432583d911c6 0x37c1bf806880e3 0x1b1c27a8afb0ca2)))) (q (q (q (w 0x113409586410c6a 0x22ac21f83d1003a 0x4b405f8293012a 0x18bc24d80e080d3) (w 0x11f42268aef070a 0x13842728ad116ae 0x4c4436806907d6 0x4a405f80710f3e)) (q (w 0x230416f818b052a 0x1ac40d8885d012a 0x198c32586d7124a 0x14b4374840d0a56) (w 0x202c445884b0fda 0xf64471887b0222 0x10fa034c0ab02d2 0x137c1f584e5125e))) (q (q (w 0x291c26d407189c6 0x27fc33283eb0dde 0x1c603881290316 0x222c42587ed15b1) (w 0x202c034875d11c6 0x2894331816080d3 0x13ec29687fd14fe 0x1a603487be80ef)) (q (w 0x2282055c98111d1 0x32a034c0690b86 0x12ec59483190062 0x12fc17288ce8063) (w 0x185c309825b07ae 0x1ac401b871d072e 0x12fc56840df881a 0x114c0ea8c570d8a))))) (q (q (q (q (w 0x2bb464c829908aa 0x16da070c40d0d62 0x243457a412b94ee 0x28941a8850a82c3) (w 0x21447241698a62 0x66c46541739196 0xa662e181f88363 0x2e5a172cb5b0f85)) (q (w 0x2d742f68485112e 0x1de42fa85f700d2 0x1cea1e8c5430f06 0x6442398399052e) (w 0x18bc27285350a66 0x64456c876287b3 0x295c3bb876f0eca 0xe143b08adf0e76))) (q (q (w 0x1034358872507b2 0xf442e187790ed2 0x121438a43d18b7a 0xf664c18533172e) (w 0x1de4299846d1409 0x16f4115444187a2 0x22c2115cbd5068e 0x1dc42e18769196e)) (q (w 0x1d844dc80f10322 0x26e4115801f0a02 0x188c00f8603063a 0x2af4486846d0c36) (w 0x1de422088b30b0e 0x8ae2df85c107a2 0x2afa1a3c5cf03f1 0x188a1e8c37714ca)))) (q (q (q (w 0x17240fc44418e72 0x8ae115877e88a7 0x173c2a38b5d003d 0x11b6397801e88ab) (w 0x24a223eca6d1679 0xd6224dc4e709d2 0x127e15b8b3d04f6 0x2d0a260c2b70af5)) (q (w 0x1a2262c5050a06 0x247c03444c79642 0x139e115877489b7 0x13a63a380851025) (w 0x14a63af808510bd 0x340a2b8c5730f65 0x327c29884d1025e 0x3dc11545b789a2))) (q (q (w 0x185e37e8c6c8c07 0x33f2098c1310d3d 0x1a2328cc1f17ae 0x30f403445f38be6) (w 0xde4159835a8cc7 0x7c61d88d486f3 0x1bb648180688d3f 0x163a38ec5c31145)) (q (w 0x1c142ce87f30c4a 0x1a2312c3f10a5e 0x23645d4472f94de 0x321a398c83711d6) (w 0x9de6338277003e 0x1c942ed475d80d2 0x176e20686470352 0x4cc091819104ed)))))) (q (q (q (q (q (w 0x321a13bc795034e 0x1da648687618e3e 0x16ba3b7c0950f49 0x67439d478184be) (w 0x6843b1479f8e7e 0x27920d0c79f035a 0x24dc68941ad8132 0xa04179479f880a)) (q (w 0x1a2140c309056e 0x176416a43098916 0x122e2f6806885ab 0x1a22f6c5f100d1) (w 0x17642a045f191ee 0x17962f280688a83 0x124a169c5d905a5 0x121403444938bb2))) (q (q (w 0x12262448068890b 0x1a2248c49100d1 0x17a4034448f891e 0xb2e16580688bd3) (w 0x1a2300c60100d1 0x263403442cf859e 0x1efe2ec89aa8f4b 0x1a2250c4a100d1)) (q (w 0x287c03447ed937a 0x202e4f380688ffb 0x1a2411c9af00d1 0x176454047cf8f9e) (w 0x1f8e3f180689073 0x1a2425c9bb00d1 0x176455d485d94d6 0x21ee453806890db)))) (q (q (q (w 0x2aba445c5d913d1 0x2914034488d8bb2 0x227652d8068912f 0x1ffa3e1c7c300d1) (w 0x2a5c03447ff8bb2 0x229656d80689143 0x1a2168c2d100d1 0x176455648a79646)) (q (w 0x16362ec858c9167 0x2c9a462cb0b00d1 0x176401448cf8bb2 0x238e58480688053) (w 0x1a21f7c5d907dd 0x2d9c03448e59606 0x240e5ed806891ef 0x1a2486cbf500d1))) (q (q (w 0x17645ef491f96ba 0x25fe6018068925f 0x1a24c0c5d917c1 0x2ffc034498393c6) (w 0x1fae3f58068931b 0x1a2303c5d90c0d 0x10b403449ab982a 0x26be4dc8068885b)) (q (w 0x1a22a2c5d90a89 0x17645dc42c38586 0x14662ec85189373 0x1a222ec45d00d1) (w 0x176431449bb956e 0x26f654780688c53 0x1a24f1c5d91ab9 0x87c03449e59a7a))))) (q (q (q (q (w 0x7e00f8068843f 0x1a23c4c78900d1 0x82403448db91b6 0x279e5a180688413) (w 0x86a166c2cd00d1 0x1a2c034421b8bb2 0xafe2ec82be8d17 0x1a8a4dac9b500d1)) (q (w 0x17645d046a38bb2 0x27fe2ec8be693d3 0x1a2135c26b00d1 0x17642dd41cd839a) (w 0xbb617680688b77 0x2882163c2c700d1 0x17642564a058bb2 0x23364668068895b))) (q (q (w 0x1a2147c5d9051d 0x292c034402f805e 0x26fe4df8068943f 0x1a2510ca4900d1) (w 0x1c34034469b8d36 0x5960b280688e1b 0x1a233bc67700d1 0x109403446c98d92)) (q (w 0x269e4d38068884b 0x1a2522c5d915b9 0x2ccc0344a47954e 0x292e2ec8a609493) (w 0xc5a324c64900d1 0xb9403443178bb2 0xf661ec806885cb 0x1a222ac45500d1)))) (q (q (q (w 0x1314034446d88da 0x176634f8068898b 0x1a213bc27700d1 0x2ac4643406998e6) (w 0xd5c12a83988d3f 0xc7c17e863d06e6 0xd5e32686b90646 0x2eca475c8eb106d)) (q (w 0xd0430f8a930212 0x296e487803694af 0x6a2530cbd10925 0xdaa532c4b708f2) (w 0x2dea535c8e502ea 0x121c3df4a6d8612 0xa7c0064a6f896e 0x296c182429f8542))) (q (q (w 0x296e15b850a8543 0x29fe297853f18bd 0x1afa540c9e913f5 0x33cc40746bf8bee) (w 0x296a547c8351066 0x2a463bf8821064a 0x1ea24eec2b713b9 0x17b254bc78d032e)) (q (w 0x31a2553c0d901ae 0x2a5e54b81911036 0x59a1c5c26d0715 0x2b7a0b3ca35152e) (w 0x222c3554a359036 0x2a5e5a885348d57 0x206456c85c30fe9 0x1ea40b388110f8e))))))) (q (q (q (q (q (q (w 0x1fd64108a350e8e 0x14d451ac501003d 0x6dc29a4aad836e 0x161c2388acc955f) (w 0x2a064468a8088e3 0x2ea558c29518f9 0x42152c2a500e6 0x218255bc7db0346)) (q (w 0x26ba55cc7930332 0xb4616884c701a6 0x20843a38bc30169 0x120255dc81b08a2) (w 0x2a660b38abb1532 0x1ff4311831d12ad 0x2a6440b87f50f1a 0xf84409805f00b2))) (q (q (w 0x21ec45287c9076e 0x13941f58663121a 0x137c3d28423076a 0xc240b3842d0fda) (w 0xb3c48f85f5114e 0x206c2a182d1098e 0x24344f387c917f6 0x131c16783090846)) (q (w 0x238a167c81b05a2 0xb443f6c153121a 0x238c3f182ce91c7 0xb3c3f684de859f) (w 0x26ba167c30905a2 0x2dfc41047ed81a2 0x3c44db42cf859e 0x255e645887c91c7)))) (q (q (q (w 0x22024dbc327072d 0xc744e448818b7e 0x175c2398c349393 0x7840f38291052e) (w 0x22242ab855503ca 0x294418e83949533 0x11cc2c985c30522 0x170442a80ed186a)) (q (w 0x79c0f08557075a 0x1034358888903ca 0x191c156852d0c96 0x2194418813d06ee) (w 0x7840f28c4b16ca 0x2a6414c40ed83ce 0x48c63b8754872b 0x7940f08b650322))) (q (q (w 0x8c3bc412383ce 0x48c1cd831d066a 0x14ac35c8889072a 0x8e625889101da) (w 0xedc44283f11155 0xa1c0f585750b8a 0x3b62aa8553012a 0x242c07685cb10a9)) (q (w 0x7e454c852f123a 0x7845b280230b9a 0x8e43281e503ce 0x206c1ca81230149) (w 0x3b64448c4b1122 0x123416a40238046 0x13943bc84df17b2 0x2894319831d066a))))) (q (q (q (q (w 0x156448f8c4b1122 0x8c41883770aa6 0xc7411643ad83ce 0x155e5128129045b) (w 0x20c41bb8b65075a 0xeb60f281e703c2 0xe565d483951111 0xda423c82ad1499)) (q (w 0x1e5c280814f173e 0x26041ca836f070a 0x7940f381e1075a 0x8c2ac891f1896) (w 0x2e7a011c0ed0aa6 0x48c44440ed8a02 0x156448f40238046 0x10ec4a741238aa6))) (q (q (w 0x53c502822f0b46 0xb4c2c08941071a 0x7940f382f903ea 0x1aa4442853f03f2) (w 0x47451243958dd2 0x2504506836f063a 0x47601181e503c2 0xab42ef87bf125d)) (q (w 0x1c4c1ca881b023a 0x21542ae853f006e 0x16fc2e08885186e 0x15541d985bd0b86) (w 0x79c0f281e10246 0x110c04a87b6823b 0x1f742a485c110aa 0x47443284eb1086)))) (q (q (q (w 0x170c0fc802310e6 0x4742de8884823b 0xc7459b411d9102 0xdc487830111f6) (w 0x7e42df8c3703ea 0x7940f381e10b86 0x23344c182ad1036 0x4762ac8553023a)) (q (w 0x79c0f089c91371 0x2334156857a8247 0x86440d8123072b 0x7e4418823906ee) (w 0x20c411c83948247 0x25ac04881428433 0x2cc432e864102be 0xfc43288afb12de))) (q (q (w 0xacc09483eb009e 0x29c34686a9018a 0x14ac374864f1446 0x48c14982190a7e) (w 0x221461b88550472 0x7e42de85bf0b82 0x47441883770b86 0x210c3ee85490762)) (q (w 0x8c0f281e703c2 0x4760868a448047 0x2222091c4eb0bb5 0x6e447a40238046) (w 0x7866a687da8287 0x11220f2c1b30136 0x21e20f3c09b08b6 0x12944cf821983de)))))) (q (q (q (q (q (w 0x172c231845b08be 0x8c28885c10892 0xeb60ce84d0872b 0xe5403d809b0ece) (w 0x42428880d501e2 0x64454a81b2872b 0xe5407884d10046 0x13421d8c07b162a)) (q (w 0xece03d8b1501e2 0xecc0c881790265 0x2c541ca805b00a6 0x16e1d884a3094e) (w 0x144402d85cf0145 0x1baa02dcb15072a 0xec60088cab063a 0x6841d9c08309a1))) (q (q (w 0xc4c0368bb088bf 0x187c60286231432 0x117c39d83350ebe 0x68450985cb063a) (w 0x26140848b1501e2 0x170422485cf03f2 0x16e58a839500b6 0x1ccc189c13d0cbd)) (q (w 0xdaa1cac74f0e92 0xecc1ca845f8ba6 0x101403280630342 0x17040fc89850762) (w 0xe561f584790b9e 0x22d21d8c3351449 0x3c41ca43138626 0x4242888b1501aa)))) (q (q (q (w 0x17041e5439580b6 0x199415581888a93 0x342da8ae70d62 0x170418e8951067e) (w 0x23da19fc02306da 0x2d411480430ffe 0x27ca2a9c993189a 0xcfc2aac1910a72)) (q (w 0x170422385430aa6 0x26c28885cf0b96 0x164203840507f6 0x42458a80f100c6) (w 0x15241ca830b061a 0x16c2a4806500b6 0x45c2998878861b 0x144441c85bb0946))) (q (q (w 0x45e08b8878867f 0x187c31185e90405 0x2b7c50385308407 0x12141da8203022e) (w 0x10d4288833f039a 0x170422385550046 0x101403185cf0b96 0x2c5406a80f107f6)) (q (w 0xc341ca805b0212 0x354288830d1956 0x164031817880b7 0x45e01181e680c7) (w 0x79e298812909c1 0x16a101c1b511cd 0x32a4509405b8962 0xc3623184cd0106))))) (q (q (q (q (w 0x1d1c3ab8cf30eb1 0x9440f182d2867f 0x1342128ca051466 0x35340c642d39292) (w 0x1ec01386db0fb6 0x2d5a1cac0d501e2 0x1ef443c81e709ca 0x116c3798107035e)) (q (w 0x192c1ca84490896 0x170406a80f10a5a 0x79e01184b10906 0x21e44a481a30319) (w 0x68c1d943958eb6 0x1ef20d1c75710ea 0x7e4296864b072a 0x17040f381170b9e))) (q (q (w 0x79e24184b101e2 0x192c078839503f1 0x3144ca43958a5a 0x178c4ea804705ba) (w 0x4c26885310b1e 0x1f240b3881f1516 0xdc38987c71022 0xe5216ec6e90d52)) (q (w 0x27721cac5c10b9e 0x1b843e6853f13aa 0xcac61c43b38e42 0x7d42fa877b0c3e) (w 0x304418385e1063a 0xfa42bb8a8f056e 0x7e41d98021020e 0x1c4c35485cf04a2)))) (q (q (q (w 0x1ba416e86a10df2 0xe5422d852b006e 0x12c406a847901e2 0xfe41da84d907d6) (w 0x79c20285cb0906 0x8c184805b0b8e 0x8bc50287aa85bb 0x1aa42f185a3056e)) (q (w 0xdc374893b0e26 0xb743d487bb0f72 0x79c1f584d90b96 0x16c06a84790612) (w 0x18c3ca41e78b8e 0x80c39642dd8322 0x170423b432b8e66 0x80c03180530892))) (q (q (w 0xa045bb405382f2 0x281c55c818f0856 0xcac0c8816700a6 0x59c1408836872b) (w 0x4a40c4818f0b82 0x14b43258a27072a 0x1408785cf03f2 0x35458a847901e2)) (q (w 0x12c441c84a3094e 0x2e520c7c05b03ce 0x1f3429f8037056e 0x27ca140c7210dc2) (w 0x59c1408395820e 0x171c02d85cb08f2 0x2dd21d9c0d5031e 0x1acc4cf857315d2)))))))) (q (q (q (q (q (q (q (w 0x41c22485c10896 0xa043e443e9804e 0x63c20883b307d2 0x35414787ff08f2) (w 0x79c2588839075e 0x63e02d85c70b96 0x173c298812904a1 0x16c58a80d501e2)) (q (w 0x782128c5c7031e 0x94606a8251072a 0xf5c4e985b909a5 0x1f5443188150f26) (w 0x10c45168ad1107e 0x103439286b1129a 0x14c44a1852d144e 0x2534240428187d6))) (q (q (w 0x250c14084490896 0x1ec298840d0dde 0x1884654428189a2 0xcfc08c83050aee) (w 0x80c02989c10a1e 0x134409480830502 0x1a8437c85690a62 0x43c0fc852b006e)) (q (w 0x63c12880050b9e 0x125425384a30b96 0x11e40788839051e 0x79c258805b01aa) (w 0x23c2029cb150b8e 0x20c047874b0a1e 0x1142e781f91382 0x1a842e5818f869a)))) (q (q (q (w 0x946295853109a2 0x2c54078814b0406 0x35402d8005021e 0x1a840c7428180a6) (w 0x63e295853109a2 0xf405a8b171535 0x19402c83b517de 0x116c04d811707f6)) (q (w 0xa0419fc2510046 0x121458a81e701e2 0x1408784b100a6 0xcfa140c0d500b6) (w 0xdbc4c3433f890a 0xe5402b817c872b 0x15e0a585c10b9e 0xcfc02b845b1395))) (q (q (w 0x3c41408113022a 0x121458a81e70962 0x16c002810f00a6 0x1fea02bc02301aa) (w 0x45c03581b51aa2 0xa06011845b0136 0x173c032839506d5 0x170467d814b0892)) (q (w 0x12141408367090a 0xfec08b8250867f 0x3c402b833f0a1a 0x14c2428b1503ce) (w 0x16c002810f0962 0x1ccc1a3405781aa 0xa04128c52d0c96 0xa062428531140e))))) (q (q (q (q (w 0x1ccc08981151395 0x281c2e781f90656 0x14b4298864b0252 0x116c128411381e2) (w 0xa040898023090a 0x2c540f380f100ae 0x1408784b100a6 0x6ca02bc0d500b6)) (q (w 0x15c029848508b6 0x35441da41138046 0x26c08b83fb00b2 0x121408981b300b3) (w 0x1408784b100a6 0x16c02b819101aa 0x116c02c40578046 0x41c0d740598046))) (q (q (w 0x3c41284113956e 0x2c5402b811303ce 0x20c1a341af81aa 0xc12008c01109a2) (w 0x1d2c39d83070642 0x11c4e0808303ea 0x14ac29884d10d42 0x41c2e781f90346)) (q (w 0x6bc1a680110026 0x16c06a80f10226 0x14c02b85cb162a 0x20544f688168023) (w 0xb6441387428227 0xc1c182899906aa 0x11c08981f511be 0x289c34686a10252)))) (q (q (q (w 0x14b4295853109a2 0x117a089c01308f2 0x197c0c441a38522 0xc4c41981a30252) (w 0x2d4148811310ce 0xfac20881f90852 0x9c04f85cf04d2 0x16c23c80f10042)) (q (w 0x172c58a85c703ce 0x1214008845b00ae 0x1a2a04fc02300a6 0x202409487cd0b9e) (w 0x3c404f87d70a62 0x2c542e381e701aa 0x75a04fc05300ae 0x10a41af80b70042))) (q (q (w 0x35422485c10822 0x171c02b81e70962 0x14c242801108b6 0x46011809f0322) (w 0x354008802703c9 0x1122008c5cf013e 0x8c241815b09aa 0x1124394841080a7)) (q (w 0x1ef416981f880af 0x118425185350322 0x14c02b846302b6 0xcf405140578046) (w 0x173c02b8027021e 0x12c402d80d501e2 0x1342013c5c70022 0x11840fc87bd061a)))))) (q (q (q (q (q (w 0x56c25185350322 0x63c2db40578046 0x22ba04fc4930f7a 0x135c02e89a1140a) (w 0x128c04f830900a6 0x17040c881bb036e 0x15c2e585390a66 0x43c0fc84b101e2)) (q (w 0x35402d8027000a 0x201402940578022 0x12c42e0801101e2 0x281c1c6894080a7) (w 0x1c7c2c8853103ba 0x124c17580690bd2 0x128c30f862300a6 0x17040c881b70232))) (q (q (w 0x172c29c85330b8e 0x9c002810f01e2 0x15c00880d500b6 0x16ec08c853480a7) (w 0x56c24184850946 0x43c008805700a6 0x35402d8027000a 0x2b1c008c5cf0046)) (q (w 0x14e00884b2804f 0x7a02bc02315ed 0x34340be405b8926 0x8c56f405d80de) (w 0x27e01183b480df 0x26a2051c02302b5 0x8c00740b58046 0x36011800c801f)))) (q (q (q (w 0x21b2004c0230011 0x8c49b40d58046 0x56e01187e68227 0x2e5a0c7c02308d1) (w 0x8c01641a38046 0x6be0118a70805b 0x1f120ebc0231839 0x8c4de41e78046)) (q (w 0x9a601189e684a3 0x2bd2140c02311a9 0x8c15e42d38046 0xbae0118988857b) (w 0x116a186c02314e5 0x8c0df43138046 0xc860118aa0837f 0x31a210ec0230439))) (q (q (w 0x8c4c7432b8046 0xd560118424867f 0x269a1afc0231555 0x8c54f43678046) (w 0xebe011869e872b 0x17621d9c02307b1 0x8c3ae43b58046 0xfa601184c487b3)) (q (w 0x58218bc023062d 0x8c23641618046 0xfee011879e87f3 0x1aaa14fc023053d) (w 0x8c54b44078046 0xcec016806c8047 0xbfc509402d83c6 0xe8c2fb858e83c7))))) (q (q (q (q (w 0x8e4053433b8742 0x209c1d1839f03f2 0x287400883c68823 0x1096468852e878f) (w 0x170c3fc81f50aca 0xe8c1ce85bf108a 0x10ae07889ae8853 0xc42214c4291091)) (q (w 0xf0c3578281137e 0xc244f5887b1a2a 0x2122223c4291022 0x16f442444498b86) (w 0xc24250841088b7 0x211c22484291022 0x111e223845b0a86 0x1fe2224c5c11091))) (q (q (w 0x26bc07883630b86 0xe7c1ce87ad034a 0x20f442484471082 0xe7c4e6439d8892) (w 0x21041ce883f0742 0x16f42088846873f 0x22e437644118b86 0x10d4135884b003e)) (q (w 0xb2c2de81cd0a86 0x20442df839f0822 0x14ca135c39d0852 0x9ac424439d803e) (w 0xcee426833b04d7 0x186a1cfc5bf1091 0x17d437c88a90aee 0xe7c422858f006e)))) (q (q (q (w 0xcec13583a10746 0xcee28a89d084d7 0xe7e045813b0315 0xe8613580f317ed) (w 0x221d1c18f0a65 0x344441144118442 0x1044004890303fe 0x3c417341ff92fe)) (q (w 0x72c496819d1366 0x1b6c4f28a930ece 0xb2c0a581470252 0xdbc1c3838903fe) (w 0x19120e5c14b131a 0x137a0ffc293052a 0x27a173c4830a36 0x100c3d244118906))) (q (q (w 0x69c03781a08807 0x392223c9f30853 0x245c0c440e5890e 0x24cc41b4449827a) (w 0x289222dc8211146 0x206416f445f9256 0x25414381c303c6 0x14bc48e852b1182)) (q (w 0x23431a446984d6 0x31aa046c26b0126 0x24e135876f009a 0x2bc404682890f7a) (w 0xc0405280c105b6 0x55c451892b060a 0x216c44387e91042 0x14bc48e8037121e))))))) (q (q (q (q (w 0x1340c5446d88be 0x1ef46358c790512 0x30416d8af115f6 0x24743258521060a) (w 0x14b422f80a5121e 0x9e40ab80370a5e 0x228c41087e9110e 0x184222fc26b1256)) (q (w 0xf4e2bc855f07a6 0x10f223bc54305a1 0x2892218c4310a4a 0x31ac24d422d845a) (w 0x2b44325844f073e 0x10f6135852d0ae6 0x7e443c819f010d 0x1ef43bf85cd00de))) (q (q (w 0x6c42d2875b0f3a 0x1ef43bf87891042 0x41c2e589c510b6 0x27320d8c86b01e2) (w 0x6c4505448788f2 0x6940d788788363 0x258224dc7bd0d7a 0x8a409044a794ee)) (q (w 0x8a607181b71552 0x12c60a881530de5 0x25ea262c8eb1449 0x1cc4339864b04fa) (w 0x1e7441b87bd0a5a 0x268a266c8d911d6 0x34400384d584f2 0x26ec2a381f901ae)))) (w 0x1a3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,14161666199),(15,121510666289266),(17,123708950970525),(19,13893181591),(20,569508639874179046496250486899),(22,1121499123834855559),(23,896319142465953906),(24,6789226074074258546785),(27,420),(28,7416311777694326096007),(31,8892249488366194991249),(41,13893157015),(42,544759510679549847462585991314),(43,123709018407069),(44,64080706283422559432220811),(45,8154442781860782784658),(46,507612241893141447603477659787),(48,131953946189999),(49,8117481711128026448011),(52,136901345615986),(54,1121499123901980838),(55,15100780689),(56,542281209391555010140188172302),(59,2028481140682278259793357674094618),(64,3579082724901046706193),(67,86447051359340066943393824),(70,14351922699557398528015),(73,7890052946971171092316472484290583),(75,1582191371073917348503010435743750),(79,14228750536),(80,85771571142672),(81,123709286916303),(82,66524144861216),(83,58830449360938),(85,136129065463146919049809389030130734678022),(86,71334740848004539675189385),(87,1080992565912002603),(90,132506252378321),(101,1035928528602734689),(102,15101296673),(103,954879131560116373),(104,8486488662840504901746),(106,1121528813870358643),(111,1349336658593059352075972732687357361057447968),(112,2454419179369148992811811387736081),(114,7859114700806605160595),(115,8117409665079062012051),(118,1013430326775996573),(119,64078972100324597892792456),(127,14462490561363849658374),(128,109412029908202684592807978),(133,126456119541907),(137,121510733349021),(139,7822351843439678726283),(142,837770147750010995),(145,4243188036148857888794),(149,481935193277063238),(152,225322014140726817328243908630),(153,10470162465),(160,136354475212833),(161,123709756252305),(170,8117553796211801292946),(171,1080990366620311591),(172,66497783078335928956305556),(173,98968060395688),(174,981886983751221391),(176,1085491220086784157),(177,136351656902713),(178,69520134538887693346193522),(179,12214255649),(180,2176968032515577339926),(181,10470211617),(182,12282200097),(185,100955857835763100998164497),(186,842269349062525062),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,123709286916241),(201,131951865561121),(208,10201727009),(209,132506252443860),(211,10470228001),(212,50583642456090),(213,10469777441),(214,61057211016662830317445259),(215,123705595469969),(216,8855477606753825251442),(217,15033565217),(223,1121499123834839212),(224,481935193209561117),(228,1630431714076123171),(229,6899906535768206827634),(230,102816619053134),(231,98416089710726),(232,124804368777350),(234,14905419600110310195234),(235,98967590625448),(236,62871559003791606865297543),(237,99515601338502),(240,1008886590141939745),(241,247724370401951767),(242,8265073670418691309601),(243,986399382491603098),(244,7342531893376476957884493351698472),(247,9150666050926625734753),(252,1425454),(253,10847144912192706764806),(254,1116994974383554617),(255,15089887040847741313058),(257,66496713050082214595928203),(258,1080965627676819609),(260,846779546564911218),(261,824256599686324359),(262,467996347579388811331085910150),(264,1612345298024603689),(265,891425031574011810672575840326),(268,9150666050929377599622),(269,9187559539076595515507),(270,116561924251783),(271,120408805367922),(272,1121499123834757255),(275,409860003831472142),(276,8301796027828255506579),(277,15100739608),(278,6751778579393078878234),(286,13355924648406880313355),(287,163425616307353245215308726278),(288,262473513392673069347169959946),(289,10994736881380184383498),(292,132506251919393),(296,1013424829016227954),(302,56826413324833400894414988),(304,1414190210337841178),(305,8356652368420498398775396960296989),(308,1040451924674576498),(309,67),(312,916146359274931756155043266610),(314,8855504637145870639246),(315,10469916705),(320,123709890977992),(321,129361814882669232803545114),(326,1035949424961503432),(327,1103501769634365555),(332,1974318),(333,55010072661427373574668305),(335,810745251450986635),(336,30790016876566),(338,72845455256526777952116872),(340,1049465170840576134),(341,1080983769818849307),(343,2028436574840827119644608366379039),(349,11289668611578937106450),(350,132505379938449),(351,1117005965138223182),(352,72544183235002225486323744),(353,100617461899378),(355,6936818045460558168178),(357,102816619585650),(358,127243907139973097386860582),(359,120408737988662),(360,1017933924792713330),(361,123709890822301),(362,837768498751094899),(366,8265132248550264102945),(367,8782530966338077492384473463119886),(368,1058448728716075162),(370,614088990132340620360750055538),(371,1035948325114331290),(373,8080516178031825715357),(374,842273745968218226),(376,815239503753166984),(377,30239925518358),(378,121508719665298),(388,14698569842),(390,132506251927705),(391,123159932805150),(392,1053963273782313099),(393,116562259992721),(395,1040455223813054579),(400,1035951623313670344),(404,11437526317883373985814),(405,123705796829329),(411,614054529363309102598229131288),(412,55315034689386229911437448),(413,579423646312085170754906849436),(414,123708950913169),(415,986402131270672523),(419,1695790),(425,91276150149420264703877134),(426,9187518995683692052594),(427,71952335094390630085134960507564015639),(431,123709823811791),(432,136904768413849),(433,23879015370789649801011222),(435,8892366595151384658034),(444,11585073224685896048666),(446,517946396431851546),(453,103916332548273),(458,132506252435616),(462,1013429776886120562),(463,10551947481160811274251),(464,15089589791725851959306),(465,123709823811729),(467,1121524415823536281),(470,17044108132366),(471,123709756219537),(472,66524480274457),(473,1085493969134780530),(474,1049462423068196978),(476,4549806655356813774617112663118893514687528970),(478,1468216364308684806),(479,136903493353653),(483,1892559),(485,131953677492362),(488,14020966784795389943840),(489,113652235457531251960594505),(492,1013397887357427826),(497,571983612963129055019895357466),(499,1010189298781438891347935494169),(500,1040453024655581298),(503,136904768725107),(507,72845418363038630533013646),(508,1013431426220671090),(509,8080619774019407945867),(510,1058469622188712090),(513,1058466322848104562),(515,9187491973533218873459),(517,1053962173599563979),(518,413),(519,1053957225595887754),(520,120410684883144),(522,1630361895557537869),(524,25841274978329),(525,409868250168680467),(526,8634112156672665083962),(527,1558296054712582170),(529,120410617782426),(530,359),(532,15100739617),(533,14697775127),(534,128107802738802),(536,7018540696129529434651006299881542),(542,16617317566374689056132723329823137815),(543,1504246261309063182),(544,1121523863047790743),(545,19109822912281631034617071769791774734),(546,11437526324480443850790),(547,1245217),(548,27505276271257128777539606),(553,1925166),(554,134155251081330),(556,115460936196248),(557,11807033231835579990048),(558,1121528264047370354),(559,9150666050926557913120),(563,15101198369),(564,6714970653592272502815),(566,74962256289203565623631904),(567,123708548259985),(568,9187564045973415370897),(570,1441283832623267872),(571,8634112174819372351602),(574,64473846090296095888964230058988584994),(575,1522266157712302098),(576,1585320401323032608),(578,14295916658),(579,116004987035722),(580,120410819158130),(581,134155586912370),(583,14161174642),(584,120410684416114),(585,981901281160478835),(589,131951932678177),(590,123615100291544634567647238),(591,6369444173129812637842476311650351),(592,1017928977057505394),(595,360331405596942367),(597,1022419930287661190),(598,8634112118189757710366),(599,9003002016999626956948),(600,1080984319642787974),(602,115462211027079),(604,264946977058585738679398121486),(608,63225878470698),(610,1080966175619743776),(611,124259512238194),(614,1080966175619670042),(615,1558295504352788506),(616,17594266599438),(617,3221487645),(618,8486326530504804843567),(621,126034722989373092901904415),(627,10201333784),(628,7600878292668978028559),(630,104580717400684026562592794),(634,123314123386407213708361757),(636,66528171720760),(643,10551803340134145040406),(644,100954161428869262558674958),(645,30790016974870),(647,8486322008206566809616),(648,13893034119),(649,26391433527310),(651,63778184716348),(652,111834788980406327463272498),(653,126458669998286),(654,57491443542417847953778846112267059206),(655,8634062628074497925258),(659,13318999609771288756258),(660,9150512881256066441231),(661,432),(662,428),(663,424),(664,17594266632214),(667,1085491220019650705),(670,1612413468081176614),(672,15705333875),(673,15705358563),(674,1062978718233084019),(675,1859759),(682,13959888929),(683,6752206421909246836767),(686,8634062628076712738963),(692,8265132239754171080737),(693,136904701313191),(695,12322888955985366491143),(696,1008854700411584542),(701,3959832618),(702,1621353597059530792),(703,1621361843598065704),(704,517972787932479526),(706,8117288054694178029595),(709,2028471242300489109506482273075206),(710,9187559539075991535731),(711,63779392733266),(716,53330005327897),(720,32644945066126123295170586),(727,32947139636544433371283490),(729,12986944727088460570656),(733,9187460449436949430387),(746,1080984870673580113),(754,134705409843314),(755,7785513052),(756,134704335839346),(757,86446239720617418101612558),(758,134154512908402),(759,1466515),(760,842271545871089778),(761,124258908258418),(764,247603725700719154157431570448),(766,777497073694674804761036185626),(767,104580717400719211002290258),(768,136905641074802),(769,1013393482733314071),(770,9187564044322335940742),(771,134702255104115),(772,136355885252788),(775,1121528264047124633),(779,117279012911864392695742502),(780,986391134678147211),(782,100063678767134),(786,4243233075995502854223),(788,569516195771272647961903939699),(793,66528171753532),(794,14351864145614343323654),(795,1666398390298755122),(796,14499438098204019736582),(797,14647012050793696149510),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,32989308665882),(804,126458133069938),(805,3514655),(806,3547451),(807,481918149437308975),(809,837768498281513018),(810,1892382),(811,32989040082969),(813,12987052816778924777545),(814,3318043),(816,47688082829932397457917331615655370778),(817,120410550640754),(818,3383583),(820,26391433527334),(822,136905573933257),(823,3547423),(824,14499591230488700059682),(825,32989308600346),(826,14794739135668052885538),(827,4206294548001371447310),(828,2957639),(829,1116994972370288697),(830,3186983),(833,3186987),(835,14905446625006609326090),(836,981897980947316763),(838,3547439),(840,3357573164031870754841),(841,3186995),(844,3350835),(845,1058466319492538482),(846,4280058989255642726426),(848,3547447),(849,6936818044912748806259),(850,270246216292581401),(851,3416379),(852,3416427),(854,13208332681418425950255),(858,2213825487468333629454),(860,3547457),(861,1080927688350908445),(862,16107307041),(863,1711434386572673083),(864,3285329),(865,3318099),(866,14942313105852063088706),(867,15052993570294320398402),(868,824244503044833341),(871,1058466873409495179),(872,66497856761726133561598092),(873,3383631),(874,463901001410535438),(875,3514703),(877,80273610948638),(878,10201341985),(881,2454453842597533747582325095989266),(882,1720343),(883,5534437603311664840718),(884,416),(885,252227419736555537),(886,1117016964482875506),(888,3514721),(889,131951194357894),(891,7416298266895443984529),(892,3449191),(893,11585073225236054728730),(897,409860004838113311),(898,3481963),(899,102265050824736),(900,7707602883516972952303497768403010),(901,517946946456313882),(902,124257364500594),(903,522476934429868064),(904,3416435),(905,3449203),(906,126457931768014),(907,63140763971218915807341201539184787522),(908,1116972981198831736),(910,16644431992),(911,123709890822174),(913,136355885326525),(915,14206428078128464511811598),(919,10067533938),(920,131953878859824),(922,1035948325114331336),(923,62266542601536204991356950),(924,102266997989527),(929,282270278373146871828672757766),(930,53199119357155448965939336),(944,1013419877589983262),(948,8892344041415361306654),(951,355810211233259546),(960,32947139636544433706827810),(965,9187523510829667917998),(970,15033663521),(978,120410080493682),(979,12987052816778052313120),(991,136904768651379),(993,69520134538887693346340978),(999,123709756645490),(1001,708167596529302768272017711126),(1007,1228883),(1009,124259646742642),(1013,842274297670320242),(1014,120406926319730),(1015,1441184320109928477),(1017,481935743771099215),(1018,123707273224246),(1019,1666395090622799925),(1022,1117016966630621298),(1023,119860660609139),(1024,30789479956497),(1025,126454307012669),(1027,13208413748962376736809),(1028,409860003831472150),(1029,8670811988389457387634),(1030,3959881760),(1041,842273746773524594),(1052,119860996128883),(1061,124259109585010),(1070,136904366006386),(1085,14698463346),(1093,136903225057395),(1094,119860794826867),(1099,12282126450),(1102,136901480063090),(1104,113812943560818),(1106,120410416423026),(1107,124259512262770),(1109,12322780866295170981919),(1110,27808651527886044909617183),(1111,12483526717),(1112,10551893420373096783894),(1113,6863013045421294633075),(1114,10551947470165694996502),(1115,3959816224),(1117,102816283074587),(1118,8264979067335235330075),(1119,3383599),(1120,355810211233259542),(1121,1008926168667389982),(1122,1121520564580032626),(1123,123157785034785),(1124,108816532386240517144068136),(1125,10551893412126692392977),(1127,6899902034917157068915),(1128,3481959),(1129,1288055334031769617),(1131,1121530463808798926),(1132,16107405345),(1133,120960977551474),(1134,436899746691670033),(1135,11142297321521979711530),(1136,1080983767806124125),(1137,130872971697813208642543630),(1138,846779544618819698),(1140,123314123386405014953541657),(1141,131953878859837),(1142,13288808583),(1143,10551947470165694996494),(1145,11142315338119512449038),(1146,123709756276893),(1147,1117016964818419826),(1148,8265132240304329556001),(1149,1396182408629731366),(1150,175925820325936),(1151,136355885252793),(1152,14027399318),(1154,123159932780577),(1155,3578934093467349237791),(1156,136905372786872),(1157,3481935),(1158,14697947250),(1159,3449143),(1160,1116992767172804638),(1161,707150362641645626),(1162,136905372393641),(1164,136351656124446),(1165,1171591),(1166,3481903),(1167,134155586986098),(1168,3357573164581626568718),(1169,1040432131183337622),(1170,3416445),(1171,1117015865104793657),(1172,14315123807345938333762),(1173,136355549462585),(1174,824241204979908742),(1176,3416411),(1177,1441218405171912736),(1178,96723216136065094663987232),(1180,4464548965583128100895),(1181,1053905541636317214),(1182,12415631392),(1183,8634112177563386011744),(1186,1892398),(1187,14295441555),(1189,1008919572671488015),(1190,123159933321309),(1191,463901001343385614),(1193,6494024117452704669832),(1194,131955220144143),(1195,1117015867520909405),(1196,8486484158686758821927),(1197,7674750867052342616200),(1198,7748434236364347834515),(1199,226503422312480),(1201,2454431560583041301546289728946210),(1202,1193225992035504769351963476334033625973735442),(1203,2170465435547780508135207559380998),(1204,136347294523422),(1205,11142315338119445266446),(1206,2213825487468602064910),(1208,981897974974750798),(1209,539769060099315557196938428422),(1210,9150639005139001606187),(1211,679959),(1212,1080992019109970070),(1213,10551803340134145040398),(1214,85214298890262),(1215,842274297670066290),(1218,131951059410991),(1219,1080959577744703520),(1221,13893181590),(1224,172627285393434),(1226,1338782651207984607975840436797446),(1227,515043206896254627164032450700),(1229,16710967353),(1230,12765822489534757560351),(1231,1121530463741853896),(1233,8486326530506415587462),(1234,12765628837499559862298),(1237,120407999996018),(1238,8377647825138995449960361045000223),(1239,14698070130),(1240,15101173920),(1242,842273747041992818),(1243,1441218405239021600),(1247,129207382007922),(1249,1010265461218782103974638534688),(1251,17044175241230),(1253,62871780292669494613074056),(1254,53332421525578),(1255,2028466290842674116885172300431366),(1257,175925618802717),(1259,960756330244685100811729256480),(1260,981868287690743863),(1261,1116992767105695774),(1262,4243233054552609906714),(1263,127007485812883),(1264,53332421574688),(1265,69521278336081311319507059),(1268,69521278363136448215449715),(1269,127007687368839),(1271,136349642858526),(1272,103366643630131),(1273,15033630753),(1274,12322906976431257542670),(1275,9150638968851158327395),(1276,1080943080707973135),(1277,126457931743432),(1278,52174511276858908223245567086349860904),(1279,134704335847539),(1280,10551893412126692425745),(1281,1720455),(1282,6899902032168378056819),(1283,981886983817388059),(1284,1080966172868272179),(1286,8486331036855090659496),(1287,557105359801759038414996586510),(1288,16711065657),(1289,3758489632),(1290,136901479940249),(1291,7674566194725924208775),(1293,208923651702844),(1295,1121520566325100658),(1296,995408780903792754),(1297,481918149437284378),(1298,4026990624),(1299,3514715),(1300,986403780672577675),(1301,1612416766616289350),(1303,71334740861516985543000203),(1304,842272098311438490),(1305,8633918497494601515146),(1306,1013431426018943090),(1307,8043618185727237677083),(1308,30789479899153),(1309,15975961310911032188942),(1310,1121523313090437255),(1311,1842027227269890082),(1312,123159127375905),(1313,12765628834200219279389),(1315,71031291772857637833588850),(1316,14295416946),(1317,950359589014364275),(1318,63779392602162),(1319,1058466323049865370),(1321,62870636662092568835793031),(1322,1228871),(1323,136901681406105),(1324,1585320401255989280),(1325,517946396499173398),(1326,72845344589573134576918664),(1327,136905372541043),(1328,594279228978066643760893263987),(1329,1630361895557636173),(1330,82469546844186),(1331,2312442300355490579888528234397719),(1332,2312442301262406305528384630046738),(1333,6936818041062712983666),(1334,8634062628074497851506),(1335,1121523860631609459),(1338,1666430276203339874),(1340,128657893703713),(1341,569508639874179046496250413171),(1342,2312442310330493794903455841902619),(1343,517973337956999210),(1344,8486484175187420495987),(1345,66528171884636),(1346,1801502528748806162),(1347,15503401095),(1348,13289054361),(1349,8634112154473641828406),(1350,1378133375638200343),(1352,8855256894083367919638),(1353,136901480038553),(1358,846779546028187787),(1361,1837534625711849512),(1362,136904768422005),(1363,134150821666930),(1364,720662262310920328),(1366,1013423176393367666),(1367,123709823361177),(1368,487304289940056460222226387314046782455842),(1369,15503794326),(1370,15503646855),(1375,175925820325920),(1377,136904701304985),(1378,121510733373638),(1379,14094557385),(1380,16106922017),(1381,102816619479187),(1383,16107962401),(1384,53332488683552),(1385,136904701305001),(1386,6752269527285920612497),(1387,7859263322892843270280),(1388,30225580672271335360290833),(1392,8486484114704213336096),(1393,53330340937759),(1394,1035923583082487958),(1396,53332421509152),(1397,7890565457472423925014783756255249),(1398,175929981050912),(1399,1711543786435682336),(1400,14315123789751940145186),(1401,122407096840658888262115334),(1404,1441184319908610073),(1405,14905419600110645796898),(1406,102816485294234),(1407,819754099772031030),(1410,39216688545572550453213186462837874828),(1411,7637771781922016583734),(1414,103366643761299),(1415,3568255355678995814374085643310471410817900550),(1416,14698111123),(1420,13651113095330338922551),(1422,1121496924475826326),(1423,1711431637256331309),(1429,990912328303599755),(1430,131957301944492),(1432,2089335797133173826439968242941962),(1438,11437499272096421175334),(1439,29922832695026112912244742),(1442,1035941177415876742),(1443,1666430276538884178),(1446,1441184319505956881),(1447,8486511180284925698087),(1450,113259361722383),(1451,53332488618016),(1456,131953878859803),(1458,98967590600734),(1460,55919534564749182701256838),(1462,13490135175),(1465,52895891710510119625957409),(1469,8634062630277010899082),(1471,1974499),(1475,1013429776415981724),(1477,123323642009937538569273382),(1478,990912328102027403),(1480,1085466478122246174),(1484,12765628834750780792858),(1485,11585037196439035723823),(1487,990912328639144093),(1489,119853277749278),(1492,4026925088),(1494,981896331680506002),(1499,128108541395150),(1502,1085491219280551951),(1503,136903292166328),(1504,927841582420713487),(1509,13208386729564038815782),(1514,100615447625752),(1515,13355924648408021327914),(1516,101167352135833),(1526,1116992770998689846),(1532,990912328102273181),(1533,1058466323049701515),(1536,101167352135827),(1540,102816686727315),(1541,120410617364555),(1544,11437499272096421175318),(1552,8486430115490425069607),(1553,981870484633411611),(1560,69518842685763405895426071),(1563,1035926881885814886),(1564,9150620988537844391975),(1568,3367548648892260790728930442054176270729756678),(1569,1441184869798633497),(1579,14942313113000029519938),(1585,1522279352187379730),(1586,117570471193471488694116358),(1589,117570471175457090184601610),(1590,108816532174561988472799270),(1594,1711431636585504828),(1596,122406174417886809864421391),(1598,59485386955573298366970991795922845730),(1601,86441553765684210439553055),(1602,2028404384168196360188290884845583),(1603,123709823328401),(1604,1116992773615460380),(1607,1825580289944514897476308764278790),(1611,9187527987488173162550),(1613,113260167282749),(1620,1116992772810154000),(1622,1080983767805583387),(1623,32342123337914710390710286),(1632,129357276573792385525563407),(1633,119857237680263),(1634,1441283832623333408),(1636,247617327739620402908436430882),(1639,66498483964537087903039633),(1640,66196547657538609962229900),(1642,136905372401833),(1643,136905372278937),(1644,6789217058629136621718),(1645,16949685320931284633034605010952142854),(1646,62870046285209169762017416),(1649,16616688715104353277841031299877453839),(1650,1117005969499996217),(1651,131953476337832),(1653,72538648572195291275821096),(1657,108203104088588605979025455),(1660,927843781712404495),(1662,981883686357368922),(1667,131951865110621),(1674,14698340499),(1680,824251651280019601),(1682,8486331036854822174870),(1686,1414162721943052317),(1687,15975362285431414972430),(1688,1035928531555958934),(1690,119857236893723),(1700,56825306493165181198278796),(1701,126450683093025),(1702,657601420891791393),(1705,136351186878542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95410a8ce312f5 0x1314398864b0566 0x14b429886470ce6 0x20dc3de88870fd2) (w 0x9ac46c88eb0f3a 0x4a405e80d101af 0xdf2068c14902a2 0x1e740a888370252)) (q (w 0x1fb406888210292 0x21e41d7875a81a3 0x1ef40c98199032a 0x25544a241938f3a) (w 0x14b4325897b13be 0x1e740a888370f7a 0x34606881490326 0xe641cb821513f9))) (q (q (w 0x114a0a8c6b90c9a 0x21e20cac7bd06c6 0x1ef40c9819f0a02 0x216c5bd83b7032a) (w 0x12a404f88a10966 0x40c069877f0bda 0x108c00589af01e2 0x34426f84e307d6)) (q (w 0x1c042be40d38922 0x66603a8d48832b 0x1dfa0cfc0f70f79 0x3b443c4491833a) (w 0x64e3de8193034a 0x35a0d2c46d08a5 0x321433440d796c2 0x9ac297891d12d6)))) (q (q (q (w 0x1fa405e87bd0953 0x344527889b110e 0x34c246857b0566 0x7ac1e5831a898b) (w 0x2c2bd82ad098a 0x293c0fc80af106e 0x2082262c0d1091a 0x7e405784c50982)) (q (w 0x3442468a4f01a6 0x1242260c5cf106e 0x40c25b44918936 0x2c2f78a328937) (w 0x3442608a4f0b9e 0x1b9446044c1891a 0x64c260885b0f7a 0x7e41708b7a898b))) (q (q (w 0x344260800b098a 0x226a170c5ef091a 0x111c55f44c18a7e 0x37460080e3063a) (w 0x2f400583cb01ae 0x1ac424685ef01a2 0xb8441b80d3081a 0x1dfc07b8a9081bb)) (q (w 0x35a262c8210f7a 0x374262895d01c6 0xb8441b80d1017a 0x2f624685ef01a6) (w 0x3460ce836f0cad 0x34e3de814711ca 0x1a440cd806f0eb5 0x2f443580d3106e))))) (q (q (q (q (w 0x40c39740d38f7a 0x34e069877f01af 0x208400583cb0e5d 0xddc35240d381a6) (w 0x216a06ec8370556 0x1bc3ad8a010b9e 0x192c05e87bd0556 0xaac00583cb0506)) (q (w 0x66e41b80bd0f7a 0x7e2141c1b70045 0x1ef41bb87030336 0x66e05e886b106e) (w 0x6dc102838902f5 0x14e2102c14701c6 0x39e073834b080e 0x39c0dc8a390eb5))) (q (q (w 0xc5c18e82050efe 0x2b2c4d18c090402 0xb2403081f90796 0x34c00580070336) (w 0x9ac56c81f881a7 0x1dfc0d786bc81cf 0x34e3de80d3033a 0x8a402083e50a71)) (q (w 0x6bc08180419552 0x27c20cdc007036e 0x51c192850b01a2 0x1ef441080bd01ba) (w 0x20840cd86030efe 0x14c2068c7bd01a6 0x2f43de80d1195a 0x2992069c0d111b2)))) (q (q (q (w 0x1e74078886b09e2 0x34c05e80d1195a 0x123c4ae40d18f7a 0x376135896681a7) (w 0x18ea0cdc26b04c5 0x9ac00141af84d6 0x80613586408007 0x1b12102c26b0c85)) (q (w 0x9ac494422984d6 0xb2613586c684c7 0x18e2170c26b0c69 0x9ac38b434b84d6) (w 0x101e1358af287cb 0x8fa24ec26b0939 0x9ac598423f84d6 0x13661358962898b))) (q (q (w 0x3102286c26b18ad 0x9ac1dc452184d6 0x14961358c788773 0x31922a4c26b18d5) (w 0x9ac27a455384d6 0x15661358c8e89eb 0x1d0a2afc26b0e11 0x9ac16f457384d6)) (q (w 0x15d613588e885bf 0x25922bcc26b1359 0x9ac157457d84d6 0x25e1358096855f) (w 0x19822c8c26b1385 0x9ac56c459384d6 0x110e13584428b4b 0x2c3a1f3c26b07cd)))))) (q (q (q (q (q (w 0x9ac4ca45b584d6 0x1de13580768b6f 0x37a2dcc26b15d5 0x9ac07040df84d6) (w 0x174e1358cc881c3 0xa82055c26b0155 0x9ae41081f902ae 0x284c16d825b0bf1)) (q (w 0x1ef40ce88cb1886 0xc1418181f503e2 0x216c44a87e9110e 0x1034358852d0c96) (w 0x2084192852b0d42 0x26d212dc821033e 0x1c9c1c6822f0396 0x77c0ee80f1058e))) (q (q (w 0x1fac3e1816503d6 0x1840fc831d12fe 0x19944af4165833a 0x43416388b106de) (w 0x59469881cb81e2 0xb2c0fc819d12aa 0x1ef442d825b00c2 0x4a4332818a82cb)) (q (w 0x72c1cb82ed0d62 0xc5407888c08397 0xdbc0ce81cb063a 0x1bcc4aa82090f7a) (w 0xb2c44b8ab503f2 0x1c8a0cec85b00c2 0xa7c5b484550c46 0xd8c0fc8a6b15fa)))) (q (q (q (w 0x2043ad84b3076e 0x26d442d87bd0326 0xfac02f840509ca 0x137c21680f11356) (w 0x12c44d786f309c6 0x2f41848879121a 0x18641068a6a8103 0x26ac02f81f9136a)) (q (w 0xedc379885b06c6 0xa04259890d114a 0x2f427184df07d6 0x204076879d032e) (w 0x1e740cb897d0612 0x3c4184808101da 0x9aa040c9af0f7a 0x20842e78325033e))) (q (q (w 0x3b60b28435039a 0x7e4296864b010d 0xf1c0ce885b0b9a 0xb02043c77f01da) (w 0x17344d881f9036e 0x17141e1809f0102 0x21c25b84850976 0xf34480853281db)) (q (w 0x12ec040801f01da 0x17d435d879c81db 0x7e422f899f00ae 0x262c05181cd0b9e) (w 0x21ac0768435078e 0x12dc24284790102 0x1ef40b9875a80af 0x3b62998c870896))))) (q (q (q (q (w 0x7c296864b0dae 0x21c02b83c910b6 0x1af202bc4bb0102 0x644043c53b031e) (w 0x7c051853882cb 0x121402b819102ca 0xf9202bc081096e 0xf6c27589cd0b2e)) (q (w 0x226c22f860b13c2 0x55c2b285630b8e 0xdc0fc89250df2 0x27c2e784130dd2) (w 0xf1c1e081cd112a 0x2044358887086a 0x5961db8acf10f2 0x171444d83f11399))) (q (q (w 0x21e4040886b079a 0x11e4242816510b6 0x64e25b80570976 0x226c54e88e10fe5) (w 0x26dc0d281f906de 0x14ac410846d0d72 0x216c43588a303de 0x169c2f2861a833b)) (q (w 0x226c1f2824f0b52 0x1fcc49283eb07da 0x11e444386e9139a 0x6744f084eb0c16) (w 0x64c1e783c307be 0x2b3c43c886b0de6 0x123c242816510b6 0x15c25d84b708f2)))) (q (q (q (w 0x152446041938102 0x7e43de86d515e2 0x226c57784370b92 0xfcc1f884eb15d2) (w 0x1fa444389e10862 0x216c567887910d6 0x14b451386d7112a 0x14ac35c86e9124a)) (q (w 0x6c401788210102 0x11e424281650326 0x20425d84b7076e 0x10dc0c5402f80ae) (w 0x17cc1db853c80af 0x1be418382ad0966 0x7e40ab8037121e 0x4407888950b9e))) (q (q (w 0x10d40e68821005e 0x151c2f941658b96 0x6440438ace8327 0x21e0408165003e) (w 0x21c0c488bb1449 0x142c1568193090a 0x192c3de802f01e2 0xdbc4eb40878a5a)) (q (w 0x21e453582e109d6 0x3b409481370122 0x1fa4443818909a2 0x1ef442d80f110d6) (w 0x1b5c3258165003e 0x1ae437489250a5a 0x1bcc02280810a56 0x3b60178103020e))))))) (q (q (q (q (q (q (w 0x2b3c13b832b0d79 0xc943bf41938322 0x20840c9808701da 0x3b646087bc810f) (w 0x7e401780f1159e 0x64e0b2885b010e 0x64c29a819101d9 0x20400f802f01e2)) (q (w 0x59442d808703f2 0x1ef44aa83ac8103 0x18408481f90efe 0xbc07881650102) (w 0x2060b08534805f 0x39a043c46106cd 0x22ca076c8870fd2 0xd4c1cc4161840e))) (q (q (w 0x1ae4346818b02cb 0x64e296852b0c96 0x20da0cec4050f49 0x17cc2fa82ad0d3a) (w 0x171c2a185c10916 0x2c0aa84e50252 0x10d40e68309115e 0x6762e5819d029a)) (q (w 0x7e409485c10999 0x4453d419f8b9e 0x1014005800509c6 0x173c0cf85cb033a) (w 0x69656383fa833f 0x140d280110c51 0x67c2e783c7033a 0x3b607687bc833f)))) (q (q (q (w 0x39a0d2c1b3130d 0x1d443d987d910e2 0xdac12381bf03de 0x140d981a506de) (w 0xf0410d8218834b 0x144d181a5022e 0xa020d2c3c70022 0x17040d241b19316)) (q (w 0x28a400881b10906 0x67c0a9840509c2 0x6c20cec5cf033a 0x101427184e10022) (w 0x6cc076875a833f 0x227a076c5cf033e 0x67e40f88351266 0x138a076c5c101d9))) (q (q (w 0x5ac22f41a5880a 0x138419f85cb0436 0x67420281a50022 0x462e785c103f2) (w 0x441d583c1022d 0x10143d280ed080a 0x54c2e384768023 0x17f2076c19d0022)) (q (w 0x14ac326814d0252 0x171c0ce801102a6 0x20da08bc5cf03f2 0xdf43cd419d93ba) (w 0x3b408b819d106a 0x173c0fc814d0252 0x440a985c70b82 0x3b615c83068023))))) (q (q (q (q (w 0x137a008c5cb0021 0x1c3416841178612 0x167412c823e833b 0x2f2a0d2c3f117ae) (w 0xccc31e41b1884a 0x2bb45d48a130706 0x13320dfc40d0d62 0xfd411e41cb96c2)) (q (w 0x18f42a487bc83bb 0x1fa4443883706e2 0xd64026835a83bf 0x1ef424888d88413) (w 0x191c17e8530841b 0xdec13086308433 0x8fe170863c847b 0x49a04ec09d16e5))) (q (q (w 0x1ac6a64259868a 0x1b740c880b714a6 0x148c0d9809d0356 0x27629181b3057a) (w 0x1de1c280771751 0x8120d5ca091041 0x13442988091026e 0x1f1c40c83e70742)) (q (w 0x96e296864b073e 0x113421f841716ad 0x1472130c52d0dae 0xe5a135c18b0122) (w 0x3cc10042a185b6 0xb1e284886a8583 0x24407fc34b01fd 0xbf61cf88ef116a)))) (q (q (q (w 0x152421e84bf04c5 0x98e296864b073e 0xdc41b9820f0bf1 0x83e4db80a511f6) (w 0xbc2195c2df0a55 0x502178c1070066 0xa8c04e433f8c66 0xd1629281d4813b)) (q (w 0x1b2a179cb4f05e5 0x223451a43538696 0x15244e3435985a6 0x3bc56b84b686cf) (w 0x18f42a9836686e3 0x8dc11881ed03e6 0x14ac3468285050e 0xe6083803883e7))) (q (q (w 0x14aa0f3c3ff03cd 0x8c643b882d1a5e 0x8de0e881cf0dd9 0x3f6001865901f9) (w 0x256a142c5430ff9 0x1cc04f8009078a 0x246c059436780ea 0xdf60c88a1686f7)) (q (w 0x6cc29d8b6d05a5 0xdea1bec19106fa 0x68429d82d3006a 0xd60c8837d13e6) (w 0x14ec16981710071 0x47c07583668073 0x6cc01982f1024a 0xd42aa81070072)))))) (q (q (q (q (q (w 0xcc1b840358322 0xd40d38133020e 0x21d201ac0070322 0x8425d40399a96) (w 0x16c25a4021804a 0x28c29a850105a6 0x47c01a800701d6 0x840c88429020e)) (q (w 0x644214810706e2 0x832012c021000e 0x41c08f80eb057a 0xd43ca89f30042) (w 0x8601281910366 0x96246814909b9 0x840128b8d03c1 0x7cc0fc40258f2a))) (q (q (w 0x296c0d682e30726 0x6140c1822f0c5e 0x1034323857b0e4a 0x21c43d98377056e) (w 0x6cc46387950fb2 0xe42e28a78806b 0x1ec14886d511e6 0x27405980bb03f2)) (q (w 0x7840358191057a 0x27cc01e87950042 0x14ac3468ac90366 0x840f088c7006a) (w 0x7bc11881f8806b 0x1ec04c82910a8a 0x2ec132826f054a 0x341e183410166)))) (q (q (q (w 0x2b5425d81251202 0xd40b381090672 0x1ac28184e50322 0x6cc4f98113007a) (w 0x53401280111442 0xd63ca802103c2 0x40c07186f70225 0x1e544f98025006a)) (q (w 0x3a41c540258366 0xd6035820302fa 0x2cc05883dd158a 0xffc668809f007a) (w 0x27cc0c8806b00be 0x2aa204cc1b30f2a 0x56204ec113007a 0x257404e817b05d2))) (q (q (w 0x2640f080e3091a 0x1e544f980210322 0x5240f040998366 0x1e540128099029a) (w 0x140406640258042 0xebc0994099804a 0x960128099034e 0x2cc05b82250085)) (q (w 0x8c1ac85348087 0x26669a870a8047 0x2643c781970f55 0x9dc457816d02ce) (w 0x296a04cc02500de 0x8a04ec70b0722 0x26409980250322 0x842e283cc8133))))) (q (q (q (q (w 0x4ac53c40a387ba 0x94482844b0146 0x28e1db80991482 0x272066c4850965) (w 0x12cc07884a30b0a 0x3ac06681910976 0x27cc5448167057a 0x8340d9879500d6)) (q (w 0x264463802103c2 0x40c25d412b8146 0x2644f980a30256 0x6cc2328ace8133) (w 0xa0c09940a38132 0x26405184630342 0xb4c013898a8133 0x1e72051c53b004f))) (q (q (w 0x2f64493412b832e 0x17041064149863a 0x5b604c846682b3 0x184a0b8c5bd0419) (w 0xd3c26c85170292 0x177c23d82ad0566 0x16ac2d681010c4a 0x1aa453c81c90a7e)) (q (w 0x5042fb86e90e22 0x50439286bf02e2 0x290401c840d0e36 0x231c012890502b2) (w 0xb220a4c44702da 0x57401a41718c8a 0xf840bdc0bb0166 0x6440c1c4bb079a)))) (q (q (q (w 0x1ac012801f0132 0x56422380d703c2 0x6cc0a482770042 0x1ec36a81f8830b) (w 0x2ec0598291053e 0x65e03580e9022a 0x10cc27585b110f1 0x6a41f88a79013e)) (q (w 0x241423c8485099e 0xf44fd852d144e 0x18c094815d0166 0x4240b3819702f2) (w 0xe40f0806b030a 0x840c881b31482 0x9400f82770132 0x564223814901ae))) (q (q (w 0x5640a4801f0a76 0x18e04c80250322 0xec00683f70419 0x27cc0c8809b1396) (w 0x7820a4c1b30f2a 0x7c034814901ae 0x64429c89f30042 0x1ffc2e0821a8293)) (q (w 0x296c0b341598292 0x188c0788109063a 0x20e455482a913c6 0x564146851b007a) (w 0x6cc3ca80210292 0x5260c8853913e6 0x16ec0accbb70c45 0x4240b38a5b063a)))))))) (q (q (q (q (q (q (q (w 0x61601089e301e2 0x251c25b86f713d1 0x1e540c2810301c6 0x333a0c2c9f30366) (w 0x251c25b809f01b2 0x186a0d0c10301c6 0x12ec14783b71456 0xbdc1c541a7896e)) (q (w 0x46c08a861f00aa 0x14fc01b86f9034e 0x171c4e580b714f2 0x6840f081e500d6) (w 0x1e5401081850ffe 0x5244f980390366 0x18c0c88539118e 0x27a08dc0250132))) (q (q (w 0x2eb413780eb015a 0xe2c01a800d0302 0x272c05b803b007a 0x6440f081e500d6) (w 0xd60d9879513e6 0x80c1c5815d016d 0x59a056c06b00aa 0x60c0c88109032e)) (q (w 0x78401a806b015a 0x52408d806901ae 0x6cc3ca80250042 0x14e44f98039118e) (w 0xd603181910132 0x29ba031c06b02f5 0x1fcc53c85a70ace 0x2dc05489230692)))) (q (q (q (w 0xbbc007838b04ce 0x11e406c80db02ee 0x12dc25d81210076 0x26401081911552) (w 0x38c081800b006a 0x7c5208025120a 0x1d42178427078e 0x251c01282d3013e)) (q (w 0x59a054c4e5006a 0x2a40d040d98e16 0x38c08181910dee 0x2a402081b28153) (w 0x5ac08180210322 0xe9c06c40418206 0x241409e833f07de 0x7c463837709ca))) (q (q (w 0x5b401a8025078e 0x50406a8ac88153 0xddc05487b30c66 0xf1c00f84e5118e) (w 0x2a60b68035004a 0x60425b80eb0925 0x1c2c04e836f01e2 0x45425b409d8322)) (q (w 0x80c075849300c6 0x2b0c0b3809d0252 0x231c04c80250322 0x8402081e100d6) (w 0x5b405481b30f2a 0x6c07e40d5806a 0x304409e813f0386 0xadc193809d11f6))))) (q (q (q (q (w 0x114463811102ce 0x8402081e100d6 0x1a8405481b30f2a 0x5b401289050a56) (w 0x15417780ac813b 0x12dc24980eb0242 0x26401281910212 0x5b40f081b30f2a)) (q (w 0x2b605480210082 0x5b406a809d0281 0x12bc066409d815a 0x168415181f8815b) (w 0x27c21985a904ea 0xbdc1778121015a 0x9b453c800d07e2 0x2dc2e2803b007a))) (q (q (w 0x4a40ae836f0166 0x6440bc82dd00aa 0x9448288c70132 0x1ac01a83c71482) (w 0x1e54010804103c2 0x274054816d0366 0x64408a806280ab 0x1040f080250132)) (q (w 0x15405481b30042 0x492031c16d0f2a 0x27601d80bb0446 0xe2c1398a2f016d) (w 0xf0c04f809d001a 0x2640c880630976 0x1040f0806b006a 0x3a405481b30042)))) (q (q (q (w 0x5b43ca805501d6 0x27c1378b04806b 0x2dc01d803d001a 0xd447c815d0166) (w 0x2a402a80e901d6 0x1e540d981e100d6 0x94010819102da 0x9622380410132)) (q (w 0xf4331805f19b9 0x1e9424d811303c2 0x6440a78309022e 0x6cc3ca89f30042) (w 0x7c0be4035804a 0x6440a585c700d6 0x38c069403d804a 0x840f085f1028e))) (q (q (w 0x1063ca89f3004a 0x1040a5824f06d9 0xc0202ac0250f2a 0x1b5429586a10726) (w 0x7e403d803903ea 0x1ac0d680670b8a 0xbca031c1b30f2a 0x3c42e284b3090e)) (q (w 0x2cc0fc890107ba 0x100402f809f0b92 0x154156806307d6 0xe241c3800d0076) (w 0x24144f98191007a 0x93c0d9806b006a 0x1040a5880b02ce 0x7a01ec0250f2a)))))) (q (q (q (q (q (w 0xf407585690b8e 0x104012803513e6 0xa9c05d403d8f2a 0x3401d8acf057a) (w 0x15a41c4838701d6 0x19c0f2801f11f2 0xd44f980210322 0x1ac012814b0016)) (q (w 0x2e0d987950082 0x156074838702ed 0x18e4a982a7159d 0x154123800d0076) (w 0x1040a581b300d6 0x64401289f30f2a 0xc4c075812680cf 0x2cc058840b0446))) (q (q (w 0xf0404f40998076 0x17400f80eb00b2 0x341c4817d02ee 0x19c005805f0132) (w 0x52c035803d00aa 0x940c880350082 0x2e0d9879513e6 0x7840a5824706d5)) (q (w 0x644039838904ba 0x1e544f980250042 0xdac01240358366 0x2b3c1538a5c807b) (w 0xd400689f30076 0x1060c887950366 0x15a412c84e5067d 0x6cc4f9803b0322)))) (q (q (q (w 0x2740cb803880b3 0x27c0b383dd0786 0x104690805901d6 0xd4006803d06de) (w 0x52c02a81b30016 0x64401289f30f2a 0xe401f8ace8073 0x10402c80eb013e)) (q (w 0x2c0d9803d06de 0x1e540a58055001a 0xd40c8802513e6 0x154006803b00c6) (w 0x27cc01281910296 0x2e01a81b30f2a 0x154007803b023d 0x7840a3810301c6))) (q (q (w 0x9401081910016 0xd40d9879513e6 0x3c16280e48017 0x38c37b803b013e) (w 0x78455481470206 0xd4005806b00ea 0x6444f987950366 0x8a005c0250042)) (q (w 0x4ac38f400d91ea 0x14d4099824908de 0x340058191088e 0x2e00581910a72) (w 0x3629889770351 0x9a2007c0910939 0x8e1aa80218756 0x5e00b80190b01))))) (q (q (q (q (w 0x66026804f014d 0x7e2012c40715f5 0xddc32b4035848a 0xee2448a1e8073) (w 0x336201ec8bd10c1 0x2f4379403f8686 0x15657881be8083 0xa2202cc20115f5)) (q (w 0x2bc202ec1c50386 0x10dc20f405f95da 0x1e9c131406396ae 0x16cc417883b101e) (w 0x18a033c52d0de2 0x14b4325818b09d6 0x26625f82c880c7 0x27641689a51069))) (q (q (w 0x1fca033c0671059 0x20ec41a865b0dc6 0x16cc2758a59105e 0x2a601e813d026e) (w 0x2b641283770df5 0x2a12058c8190481 0x24cc40940b38006 0x13e205dc82910be)) (q (w 0x15ca066c83b03fa 0x142c03e807f05b6 0x1fe51284d10a62 0x18a069c5490c79) (w 0x18e09e852d144e 0x2d5206ac5bf106d 0x13dc24040d980de 0x15d42c840db889a)))) (q (q (q (w 0x36c196864501c7 0x7ec57d86b481cb 0x1642075c331065a 0x1bc406d80ab8156) (w 0x19fc0758abf0d6e 0x3d41d0834b0402 0x39419b40eb86ee 0x17c45b40fd8566)) (q (w 0x23c42987d10aa6 0x15242dc405f812a 0x19bc36b8172822b 0x46e228852b0a5a) (w 0x104208fc3b7094d 0x4860a684df03ce 0x1ac437780e5157d 0x164c0788506824b))) (q (q (w 0xddc09784fb07c6 0xb2425f8590824f 0x7ea095c0db0f4e 0x23c29285210d02) (w 0x12a2099c1931752 0xccc197813319b6 0x8643f741338472 0x1034358812f06ea)) (q (w 0x25ec2728592827f 0x2f43ce8b6102aa 0x50604a87e9110e 0x3ec0c6414790b6) (w 0x39e07387488293 0x3e268800f0a61 0x3c07d80f90409 0x52e5de8298801f))))))) (q (q (q (q (q (q (w 0x192c0c680d90e6d 0x50c5aa40d98a5a 0x14b4325818d0e6e 0x5562a98af08287) (w 0x5760c5816500ba 0x1ac40c6805f0a61 0x17e296864b081a 0x2afc099801b12d5)) (q (w 0x17409a88871136 0x20dc02f89550316 0x16fc2e681f91146 0x14ac358864b0d1a) (w 0xbe42ad840d0a5a 0x13fc134405f8b8a 0x2c02f413389fa 0x1ac422d405f8b96))) (q (q (w 0x3042be4165881a 0x141c40c87c705b2 0x854097813f1a5a 0x22bc5128ba91912) (w 0x14ac326852d0c96 0x17c2df816482cf 0x474065405f8016 0x59628880ca823b)) (q (w 0x4f42a988630c79 0x4d457c80fe82d7 0x25543b7815d0272 0x4c08e81f91182) (w 0x103435882f90196 0x14ac346852d0c96 0x47644387e910b6 0x7c4500813903bd)))) (q (q (q (w 0x5a459e820f06e6 0x208449581ab136e 0x221c44a811d08da 0x1034358885b0fd2) (w 0xdc487852d0c96 0x1e04316411d80be 0x12fc261855e82bb 0x1c942758ae913c2)) (q (w 0x171c08e4169881a 0x21e42de88371146 0x38422b411d8b7a 0x6fc5418b570b56) (w 0x1a4c360850d0256 0x38634a86970d32 0x12fc26c841516ad 0x33430983830ba6))) (q (q (w 0xbe419389b7100e 0x177c06480e10576 0x1c4c3548aed07a6 0x1ae4378871b0df2) (w 0x163c20680370dd2 0x107429585f70a5a 0x1f2c41d88351066 0x3f42ef40cd905e)) (q (w 0x3863f8888f163e 0x3f611a85ad0b3d 0x38407285fb066d 0x12a2070c7f1111e) (w 0x4e409a82b3098a 0x7e44ba8a230c9e 0x5b644f87f1111e 0x1c4c17c80e11aa5))))) (q (q (q (q (w 0xddc5128215006e 0x4542fc40e1916e 0x2b418f81390c7a 0x5b413c80e1104a) (w 0x1934354821501fa 0x289432586f10e4a 0x14fc29586e9116e 0x226444f852d081a)) (q (w 0x3341bb888f0fe2 0x572056c05f023a 0x1c9427b832f0666 0x103445b8939144a) (w 0x8fa070c7e506ee 0x193c09c8135038e 0x3842e181f91446 0xccc316854f04be))) (q (q (w 0x22dc5128725065e 0xddc0658013081a 0x1f1c1e98170822b 0x2c7c545881d1032) (w 0x13cc193832f0666 0x1c6c39286f909ee 0xdc49c8a2501c2 0x4542fb8377081a)) (q (w 0x47406680ad0bee 0x14fc1e940ad80be 0x97c44d889519d6 0x24e431684f709e6) (w 0x85445185f715da 0x1be41bb88b7157e 0xdc358871b0e4a 0x17c06680ad081a)))) (q (q (q (w 0x12640b840ad823a 0xf4c58f821514c6 0x1aa4512863315da 0x1ac438d87250df2) (w 0x1ba41bb88b70b1e 0x21d42fb840d006e 0x20b43ec887110fa 0x474056893f10ee)) (q (w 0x97c2cf40ad80be 0xc343bd40cd846a 0x1f40c540e18f32 0x3d407985b50402) (w 0x75431e85f90b72 0x4562d4870e80fb 0x1f610a832d00f9 0xbe40978379066d))) (q (q (w 0x1e0c18681670f42 0x3340b6827900fa 0x192c358864d0d52 0x14ac3748a25042a) (w 0x22dc296840d0a7e 0x226441d889f06ee 0x2b402f888f0fe2 0x16b433a40cd8b7a)) (q (w 0xaec45786950c5a 0x19ec1938333061a 0x2a0a08ec7cb105e 0x125c26c85ab14c6) (w 0x289427c86130706 0x2bb42ef80c9023a 0x1c6c39287130d52 0xdc374858f0d62)))))) (q (q (q (q (q (w 0x20cc41a841d081a 0x3fa08ec5f70f96 0x1e4439e81390ade 0x62c05f80e10f0e) (w 0x17c0a584d112f6 0x112c29686d70c96 0x14cc557847308c2 0xc9c19a84e50456)) (q (w 0x4741bb8a250c66 0x17c05685bd019a 0x8543f485ae815b 0x18cc2108a25065e) (w 0x1034392862d04be 0x22dc45185f706ee 0xf4c24c8cea819b 0x33444a853f0b1e))) (q (q (w 0xcbc316842104be 0x1c6c39286f9042a 0xdc45b8a250c66 0x20dc1bb85f7081a) (w 0x2b602f80ad1146 0x15f2066c0f50581 0x14c432380c10566 0x4760f888fa81c3)) (q (w 0x14dc0fc85a50e9d 0x52e43187d50b86 0x5764d7810d0195 0x59e2f98311039d) (w 0x21f433b80950531 0x10d400f886f0766 0x2b441d805f1146 0x5b42e3885e82db)))) (q (q (q (w 0x4ac009820482db 0x170c07341738196 0x20dc3e5882f0a6e 0x4dc3778173007a) (w 0x1f2c415840d0276 0x10d400f8a07105e 0xf40a582aa81cf 0x218c20686ef02e6)) (q (w 0x4f409c81350faa 0x281c21a801f01ce 0x52e2e3868881cf 0x1dbc22940e781ce) (w 0x17c056816d01ce 0x5de2e3882882e7 0x5dc0bcc3770459 0x5b402f80e702e6))) (q (q (w 0x183406f40e7815a 0x2ba40b480db0652 0x1bbc01e806713c2 0xc9c0528037121e) (w 0x24cc41587cb105e 0x37e20686b1146e 0x37c0b4c3b30555 0x20cc2ca8435003e)) (q (w 0x10343588a371266 0xc3441b40df8296 0x19c4db8603115e 0x1ac43e5882b101e) (w 0xccc0584067881a 0x22dc55f89330ce6 0x1dbc045806706ee 0x10343588aed0b2a))))) (q (q (q (q (w 0x5b406f818b0a62 0x39c296864b015a 0x171c05d406780be 0x39c20686b100ce) (w 0x2c61c18ba880cf 0x10d4054801f02d1 0x2a6415840d0dde 0x59401e802702d1)) (q (w 0x20ec50380a90d12 0x133c27780b2804f 0x22c1f88b990836 0x192c0c58015144e) (w 0x20da054c5310a5a 0x9c05488290b82 0x17c3e5882b106a 0xaaa013c0ad00ce))) (q (q (w 0x7e2059ca07061a 0x32c018801300b2 0x1dcc08480b3007a 0x289418e832f066a) (w 0x21bc3ea8863116e 0xddc09e8139026a 0x17c0138377045a 0xca45348302804f)) (q (w 0x15cc08e863c8063 0x4dc01880fb0a92 0x13ac00640318276 0x6dc12880a2801b) (w 0x2ec3b6800d105a 0x14c405480f101ee 0x26dc45783830062 0x20ac40781fd15da)))) (q (q (q (w 0x20bc3e5883b1066 0x1ac40cf8037121e 0x9c033805f081a 0x4f449a4031815a) (w 0xbf440a4059946e 0x3040248015012e 0x62c5118219038e 0xa6c29886470ce6)) (q (w 0x2afc0b1811100b2 0x14b4325803106ee 0x19c20686b1033e 0x14043834015804e) (w 0x574084882d0cf6 0x4a441d8117135e 0x9e02f80ad002a 0x14941708afb037d))) (q (q (w 0x10343588aed0112 0x9c21585308063 0xa12013c015015a 0x1e8438c85030812) (w 0x5741d884e680b3 0x45c084810d00b2 0xc2410f89af0f4a 0x153c31640598252)) (q (w 0x4bc02c40678aa2 0xddc00a80ad00be 0x13943174059804e 0x17b42a185f5137e) (w 0x24941ad82ad098e 0x62204bc3090d4e 0xddc04b86670856 0x2b402f802700b2))))))))) (q (q (q (q (q (q (q (q (w 0x170c41b4027802a 0x21ec1db836303f2 0x3c41f584031052 0xb444d787a50a86) (w 0x9c056801500be 0x2b421585310252 0x40c38c4059802a 0x322434d89af020e)) (q (w 0xb4409f89330a86 0x1ac41bb8a25059e 0xddc5128163081a 0x2b400a802700b2) (w 0x164c0c5401580be 0x1664c5809e804f 0x5202fc4e51435 0xc7431140158016))) (q (q (w 0x17416f40979426 0x18c42d40a38d1a 0x522031c86b106e 0x16fc03140a98122) (w 0x27ea056c5bf10f2 0x2ba42688437090e 0x125400989ce8167 0x12ec37389e9079a)) (q (w 0x2cc078818713f6 0x113c1358a5f026e 0x14b4574864b144e 0x20bc3e5882909d6) (w 0x4f41bb81228167 0x194a05dc0150166 0x1fca06fc915113a 0x16f441a809d14fa)))) (q (q (q (w 0x2784513844d089e 0x20a4275852d15d2 0x3c44ce409d905e 0x199c66088b5144e) (w 0x172433b84db03f2 0x39e2758377027a 0x1bbc198823d01c9 0x220c3be86a7124a)) (q (w 0x199c3328a570fca 0x25464189210972 0x13ac09e85c303f2 0x25dc224410381ce) (w 0x170c0fc8239115a 0x13ac1bb810310b2 0x2b405d809d01ce 0xacc262409d802a))) (q (q (w 0x4d404a8b9b12d6 0x3f407081f903ba 0x16f443485c30a7e 0xddc45b8abf042a) (w 0x1ac4346864d0d52 0x20ac206852b0dd2 0x218c3ea80ad10ce 0x1312073c09d109e)) (q (w 0x3492081c139026a 0x3943b9810919aa 0x41e43187d5063a 0x7dc07f849d0155) (w 0x62c4b580c10272 0x1ac433288bf0fa6 0x36c0838abf120e 0xa5414981510dea))))) (q (q (q (q (w 0x7e404a823912da 0x1f5443382f90b86 0x20ac1bb884f10c6 0x2b407385bd10d2) (w 0x3204ec09d002a 0x27441b80ab827a 0x20b204ec09d10d6 0x27604e803d02f2)) (q (w 0x18a059c0b31055 0x2cc00a40e78b7a 0x17d423c88d68167 0xadc29f82710bc6) (w 0x2ec433881510d2 0x5401b87130166 0x20dc055886a8167 0x39c04e80ad0166))) (q (q (w 0x278463189cc815b 0xe7c05480030dbe 0x14b41f8864b0836 0x1f2c414880f106a) (w 0x33f2055c0ab0167 0x1a466a816b04a6 0xc7410c8323063e 0xddc01c8abf0ee6)) (q (w 0x2a420686b10faa 0x2054427852d0c96 0x2b403180ab1056 0x18e04e801501ce) (w 0x22c2a48357157d 0x14ac40482270d62 0x218401e8817081a 0x20b43ec887110a2)))) (q (q (q (w 0x1e7201ec09d00c6 0x44c5b08027804e 0x18e44387e909ca 0x1fa45b08d07004d) (w 0xf2c0b04027910e 0x3aa034c0bd0082 0x484034408b81e6 0x542c18063004e)) (q (w 0x16fc2e681f9012a 0x492013c03d01aa 0xa5414988b10cca 0xddc022896d0116) (w 0x221c05780690efe 0x2542ad82f90fd2 0x9c2e681f906c2 0x35401e80150b8a))) (q (q (w 0x9e2df885b0b7e 0x1fa4443812703f1 0xc241f4879d028e 0x861d4802080c7) (w 0x16fc03183110081 0x9c2e2830913d6 0x2e2a013c03d01aa 0x22cc3b681eb0742)) (q (w 0x20d420e801914ae 0xb7c07882950b7a 0x7e467c876f1182 0x20bc3058d150b86) (w 0xdc37c852b0f96 0x16d2031c0151066 0x7ac07f896b1106 0x17453d88b30026)))))) (q (q (q (q (q (w 0x4d407882950526 0x64c358868d0272 0x1034295876f1182 0x170c2de81f9012a) (w 0x9c03182f91a2a 0x29542c04063807a 0x22cc2e481eb1136 0x1a668a84d101e2)) (q (w 0x85414e85530d1d 0x22dc55f80fd045a 0x1fa444d853f06ee 0x46c045c40d0d62) (w 0x9e403480910b92 0x20dc44a86e90d52 0x1a601e802700c6 0x221c3bf80f50b69))) (q (q (w 0x1740c982950526 0x183c04a876f1182 0x1ac4346806903f2 0x20dc00a840d0a56) (w 0x40a031c02700c6 0x193c034c96b0566 0xa4c2de837710b2 0x192c41481930316)) (q (w 0x7e4295868d0a5a 0x27642988570b86 0x15ec33982b302a9 0x23c1bb88b704fa) (w 0x214c2e181f9013a 0xc5204ec7d11052 0x178c1568351127a 0x62c07884b708f2)))) (q (q (q (w 0x1c4c296864b09a2 0x27442d40ab806e 0x59a031c02700c6 0x1ce45df40ad921a) (w 0x44c2e48543098e 0x137c4d784230a2a 0xddc2ab83090c92 0x18c2e18027106e)) (q (w 0x1102057c015007a 0x27ea05dc9af085a 0x18ac2d480df08e2 0x35427280ac81ab) (w 0x4a40c58667124a 0x247c2f985f50176 0x11443a485bd0a86 0xc2444b8071106e))) (q (q (w 0xedc43d4071812a 0x26bc1f580f106c6 0x2642056c30909c6 0x16f42a185f3055a) (w 0xfac45540d58612 0x12f428283b711b6 0x53402083cb043a 0x1a9c48580d50282)) (q (w 0x4a40c586670cd6 0x2541848649015a 0x5405781f900e2 0x1c601e8063004e) (w 0x2ec26385bd0a85 0x8e42de8858815f 0x20a433386a706ba 0x2ec37281888177))))) (q (q (q (q (w 0x7e41bb80af0252 0x216c18488290b86 0x9c0318071002a 0x16fc43c4027807a) (w 0x295c3ba4063804e 0x1f64416827900fa 0x1a45cd407190e2 0x3f403881f91296)) (q (w 0x16f443b893f01c2 0xddc45b8abf042a 0x103435888710fb2 0x1a34296864b105a) (w 0x21e443a852b0c9a 0x9c03186e90d52 0x16f443b4063802a 0x199c353835d0472))) (q (q (w 0x214405681290316 0x170c0fc83771296 0x9c416803d00c6 0x1d62013c02710f2) (w 0x185a031c50f12d6 0x11a446082950126 0x7e467c81f5129e 0x203c2de841d0b86)) (q (w 0x182c3e588331052 0x265a034c0370df2 0x1d42c482a90056 0x1c63c687bf0976) (w 0xee41bb84f313ad 0x15ea03ec8931106 0x152403e80938472 0xaf403882b7001e)))) (q (q (q (w 0x4e4078805d00c6 0x230404a8291025e 0x170c0fc84690ede 0x1c9435884c90236) (w 0x1a3429686d7081a 0x16f420980690a56 0x3e52f8735013e 0xadc55f8a110bbd)) (q (w 0x216442b88130a7e 0x1ac403485bd001e 0x16fc01b8713081a 0x3e013803d002a) (w 0x11f2031c887055d 0x1dbc2a9888702ae 0x14ac3468037121e 0x1a6296864b0152))) (q (q (w 0x1c6013800f1041 0x8fa03ec00f106d 0xc8c18f8255026a 0x2afc2bd870b0412) (w 0x1fa4443806306ee 0x14ac326840d0d62 0xadc296864b0152 0x3c038807d00c7)) (q (w 0x20da007c00f10b6 0x18e42d882100c6 0xfa4090890d03a1 0x4fc01080bd0f3a) (w 0xb3c16885bf106e 0x860078027007a 0x8e18487cf0045 0x219a038c6010c3d))))))) (q (q (q (q (q (q (w 0x171c42d407d801a 0x213a056c42b1182 0xf541de40af801a 0x3e41a983bc8177) (w 0xb642b940bd81f6 0xb44059882a81ab 0x35418240b38a86 0x11c0fa808f060e)) (q (w 0x9541008686808f 0x61c4a786d5009a 0x162026c0f901f6 0x14e04f83c100a6) (w 0x1a840c480470319 0x21c1ce40478cde 0x35624484de80b3 0x29a06fc48d0935))) (q (q (w 0x1c4c2f184791816 0x25a458c40e1806e 0x39e3d587b91276 0x14d41ca8b870e3d) (w 0x9340fc40eb8102 0x3f612581f881e7 0x7e207fc2790ba1 0x151c0fc41038516)) (q (w 0x46e46781f8820f 0x1812014c2790051 0x9e4506411d84f2 0x42e13c810a8247) (w 0x1572030c06103f1 0x9e4572412584f2 0x4be52381f8824f 0xb9209ac71d03f1)))) (q (q (q (w 0x5d40fc413984f2 0x50613c878a827b 0x14a0a3c587013d 0x152c2ef41499492) (w 0x15dc552414b8aa2 0xedc23c8563149a 0xc1c07884bb096e 0xdc37c852b0d42)) (q (w 0x54632b822a829b 0x1fa43de806910b5 0x114c41b82f90b8e 0x1c0c43540698016) (w 0x20dc3de80ad02ab 0x50a034c06908a6 0x2c03440ad8856 0x1ac427583d080d3))) (q (q (w 0x188a0a1c40d0e4a 0x27a0a3c071028e 0x1a20aeca5f0e6a 0x127c47e40698b7a) (w 0xddc35c86a10c9a 0x1a62e2806882c3 0x58e3d9870310c1 0x18a0b2c0150f79)) (q (w 0x2c1a387bd05f2 0x5a6260889480c7 0x226a073c01501cd 0xadc049416d80d2) (w 0x18c41b816d0127 0x86416882aa80c7 0x18c17c8377157e 0x10343588543106e))))) (q (q (q (q (w 0xf1c0b6c7bd00d2 0x5cc01087bc82e7 0x86005887902da 0x4fc3ce82831559) (w 0x86010883700c6 0x1ef401080390efd 0x25aa010c00b106e 0xbe423b4039811a)) (q (w 0xad417d803880c7 0x1a345d4864f15e2 0x15fa01cc31f0a56 0xa4c46f408d8a4e) (w 0x7d40a6413f8466 0x39a0a6c31d056e 0x39e03480370e26 0x2ac20b6c2990041))) (q (q (w 0x1ac41cb8a130702 0x5ce01b86f9081a 0xc7c0bac32318f9 0x20cc0fa813f02e6) (w 0x1f2c4178835083a 0xdc37c852b0d1a 0x5340b0417780d2 0x5b40bb80931126)) (q (w 0x1a429580e70c16 0x1fc3a440938016 0x20418681b90c06 0x24c0108397115e) (w 0x68a03fc40d0d62 0x187c03888af00be 0xc74192876d061a 0x1c94049801500fe)))) (q (q (q (w 0x17e3d58021081a 0x8417c85c10165 0x299a038c0690126 0xc041828381052a) (w 0x103435883971426 0x1eaa03fc52b0d42 0x17e02f882d00e2 0x1c617c801513b5)) (q (w 0x18e034809300c5 0x25ac10c808f02d5 0x7d43d888690faa 0x18c0b18ae10286) (w 0xddc038852b0d1a 0x5b445b82950526 0x10343588abf063e 0x1eba031c05f00d2))) (q (q (w 0xe63d187bb0072 0x5b404985c1015a 0x1c941bb80670042 0x1a420686b1157e) (w 0x82038c06300be 0xc344ec40818b82 0x8438182191846 0x10343588abf06ee)) (q (w 0x18c03880810072 0x1ac41bb8067157e 0x17c034840d0e4a 0x65201cc00b02da) (w 0x16fc010405f947e 0xa0c3c240218072 0x297c1df809e8073 0x1704010882080c7)))))) (q (q (q (q (q (w 0x19c288804080cf 0x55441b40678022 0x19e03387bd068e 0x19a034c0110081) (w 0xf2033c5c10016 0x205a038c7a9059e 0x19c01087a9001e 0x19c01080708103)) (q (w 0x24e01387bc80e3 0x1c2040c08100ce 0x1c603380810126 0xc62040c5830281) (w 0x1bc3c24093824e 0x244042808a815b 0x216c3de88370156 0x19c2978705112a))) (q (q (w 0x84410845302d2 0x22e01082ce810b 0x424048c9ef1019 0x22c00a87ab135e) (w 0xc2c31140ab810a 0x26bc18484c7176e 0x21404580ab020e 0x7c1d1408b80ce)) (q (w 0x11bc3b040ab88ba 0x2ac4fc8a0e8167 0x226c155886b10b6 0x1c40b284530f7a) (w 0x216045808500ce 0x2d5441b81930f79 0x214038806f130a 0x21604281cb00ce)))) (q (q (q (w 0x22e18487150a65 0x284a042c9450109 0x1bc51d40e79336 0x14ac3de89550396) (w 0x2c038808500ce 0x24014874480e3 0xb540388b910416 0xcc0828339000e)) (q (w 0x32c14c80210f52 0xc343d980210f52 0x2600a87c100e2 0xa60388a490579) (w 0xa405c802b11d9 0x41419c8b910012 0xc343d980cb0066 0x543d487c100e2))) (q (q (w 0x16fc03840098042 0x1eaa004c0090053 0x2600480150122 0x1eac00481b50121) (w 0xa640384009802a 0x130c25f81708057 0x15c4197833306e6 0x1f0440082611752)) (q (w 0x114414b87b50f46 0x1cfc5aa87af0f66 0x21600a87ab00ce 0x21418689ef1001) (w 0x2439f80710056 0x6ec3b44009802a 0x2b442268098810b 0x1ecc3d384f516ae))))) (q (q (q (q (w 0xa4c39f8645010a 0x1bc41978333052e 0x1c42968a251752 0xdd43da87a30f82) (w 0x19c00a87af0f56 0x1e141ba8a2513de 0x5401587ab0012 0x3c16740098016)) (q (w 0x84013803d102e 0x3354049400f80ce 0x6ec1ec40158682 0x139404e83b2804f) (w 0x1c4033882907a2 0xf620687250d62 0x28d4042c58707dd 0x1c403385330642))) (q (q (w 0x68c04283208123 0x1c40338483016a 0x17ac2258090810b 0x192c01e8095094e) (w 0x3c425d83b70a5a 0x3c015806701b2 0x214184403d8012 0x36407884b7007a)) (q (w 0x3c033802b0012 0x1d8c5ea8014801f 0x2afc14980e4807b 0x106437886b1116e) (w 0x1e8c3d5852d081a 0xf403387af0f6a 0x3c01087a90056 0x3c3d980710012)))) (q (q (q (w 0xc84239873e810b 0x10343588a5f169a 0x24e03387ab00e2 0x11c418e85f50229) (w 0xddc0de86230c36 0xc8404883b516ca 0x21c1d9889d01d6 0x44404289150126)) (q (w 0x1c4033802b007a 0x8400787a90f56 0x36c07140098012 0x2c0148008801f) (w 0x22010c34d0013 0x292c5bd4029805e 0x2457e836d0236 0xbe1c380088057))) (q (q (w 0x2201ec24f0011 0x17c4004406781e6 0x2160a9800880e3 0x22043c14f0011) (w 0xdac004409186ca 0x2661b480088127 0x90a04ec36d0011 0x8415d40b58042)) (q (w 0x32e01081448173 0x2206cc2cb0011 0x3f40044035806a 0x3ce1c4800881d7) (w 0x2207ec0211225 0x208c00441118942 0x49e3678008822b 0x220a0cb0d0011)))))))) (q (q (q (q (q (q (w 0x231400441439452 0x46e08d8008828b 0x220a6c0211519 0x2fec004414f973e) (w 0x556010897282a7 0x220b0c0210ab1 0x2cac00441639812 0x5ae255800882cb)) (q (w 0x220b6ca310011 0x1a8c004417197f2 0x5e6175800882ef 0x22030c0610011) (w 0x7340044125824a 0x606110800882f7 0x22036c06d0011 0x2814004418385da))) (q (q (w 0x626010863e830b 0x16da097c12f0011 0x4e400441918042 0x4f609e80088273) (w 0x692004c02d0011 0x84026402d8042 0x64e0108a68809b 0x1fa023c021008d)) (q (w 0x114c44d40218042 0x2d5c0b0805680ff 0x5c407084e50572 0x2a4264815f010e) (w 0xfd41f5852b0cde 0xc8c2fc4057814e 0x11d44e98aef11ba 0x16b402b879d1a0e)))) (q (q (q (w 0x216c44a816914fe 0x1ac441087e9110e 0x21e43de840d0e4a 0xd1c117845300fe) (w 0x2a2c2f140578016 0x1fe07c80c10186 0x221c43c80770f39 0xac09480870fd2)) (q (w 0x2c2298057068e 0x131c0488a6c80af 0x114c2a180eb068e 0x280c11b407780ae) (w 0x246184819d114e 0x24430487e30621 0x246453891f0612 0x21ec0ad83e104b1))) (q (q (w 0xcec04f80f302de 0x108c002810f05ea 0x24c53689af022e 0x243403840058612) (w 0x24401d8005010a 0x150c0ce84c7114e 0xd1c03b805708a6 0x177202bc29900c2)) (q (w 0x226203bca8b17da 0x26dc410409f93ee 0x3841b7809281c3 0x3ae09a852b0d72) (w 0x207440a81011025 0x21ac080885a821f 0x2943d44135912a 0x5be12b839882b7))))) (q (q (q (q (w 0x152405e86fd0425 0x4d609a889a82e3 0x216c44d80a90059 0x3409b813b02d2) (w 0x1c14295866f08a6 0x1ef4410886b0a5e 0x2c02b83470052 0x179a016c29910f2)) (q (w 0x18202bc5510a9e 0x75a016c02d0532 0xbe0bc802f01e6 0x2a6033851f0279) (w 0x46c05484530055 0x2d1c04c4195868e 0x1ac445180e106de 0xa6401b8713081a))) (q (q (w 0x6140338b7b08f2 0x46c1a38195000e 0x35627e80d4800f 0x1ff42a18153025d) (w 0xb406a83091406 0x1384207853281ab 0x1e00380d481c3 0x14bc382822f0269)) (q (w 0x4043d840d588a6 0x4063dc87bb0f5e 0x1c1a3829901a9 0x1f02003c29901d6) (w 0x1c01440d582b6 0x290c40940078532 0x20543fa881f0f1a 0x3bc56b8a0281d7)))) (q (q (q (w 0x180c3ad80330376 0x192c2988a0101e2 0x208442d87bd0a5a 0x2c4409e82990067) (w 0x1c094802d010e 0x43c40f40ef868e 0x11bc6618b44821f 0x28043ad812f80de)) (q (w 0x3c4296864b10b6 0x4a4298810f0c06 0xa6429787050202 0x8bc033834701de) (w 0x14a2033c007005a 0xebc077c36f136e 0x43e410818b0c06 0x43c0bb803303b5))) (q (q (w 0x214094802d0a62 0x192c20686b11622 0x21c03383470a5a 0xce14c87bd000e) (w 0x3bc0a08a61096d 0x62c0788603025e 0x4a401680eb0a62 0x10343588067000e)) (q (w 0x114c2968a270c96 0xa643de8033068e 0x1c14c8028800f 0xc240ac40078016) (w 0x62c30184e88067 0x2ac296864b0a62 0xa045b680a880cf 0x114c015811b01c2)))))) (q (w 0x40c0ec40ab805a 0x1ec3ad818f0152 0x2ac301818d1196 0x208427e82810c96) (w 0xd4280807910b6 0x14b407084ff0056 0xb41a384530236 0x15c2990f7a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,22747228723079797425378802506495577448871864975474),(3,136354878373934),(4,136901480063111),(5,33),(6,436899193781739546),(7,123323420558933361697226777),(8,14698537099),(10,75264524637582724007378991),(11,517972787932028935),(12,58830448975883),(15,121510666289266),(16,2312442299751138332531257260654624),(17,1121523315909550194),(18,2028466281170160629202035841130502),(19,123705326968946),(20,1966194),(21,69521315121485264623878176),(22,15436873774),(23,986392234525261981),(24,2454419164255842100553733996929030),(25,9187514497032001093746),(27,420),(28,1013423725879738396),(29,1121520566727778418),(30,15771984011),(31,9187293788211378331798),(32,131956093304966),(33,515043508537341656271311437958),(35,1072090532207275337998464704534),(38,262474420197709230964178378775),(41,14228775116),(42,117270269065073420851757088),(43,827484),(44,8892366595151988637810),(45,8154442781860782784658),(46,166029410197518),(47,31738066351074601834184738),(48,16107626542),(49,9187564028380088541299),(51,2776769486509175642827398259833102526039973914),(52,131956093870214),(54,136901547188390),(55,15100780689),(56,98415552807026),(59,916150591106109664907825397814),(62,69521277867677805363585050),(63,916146359717950851494646571027),(64,1121523315976511535),(66,14698111115),(67,14698127515),(69,8486515704783529689202),(70,297137347420929252496962289698),(72,9150639027132254568562),(73,12617859226),(75,136904767307808),(76,12617924762),(78,11946770586),(79,9150639029324633497699),(80,85771571142672),(81,130869909538296972857040910),(82,66524144861216),(83,58830449360938),(86,123704789155868),(87,65894057664447705312911386),(88,3221594144),(89,123705326968862),(90,1342130966025822218),(92,1378131176279400466),(93,1468231208118312966),(94,193140409412957761349448032266),(101,10404368996933625331722),(102,14942015839136175546378),(103,954879131560116373),(104,16107970707),(105,2028377149487147582856308617043978),(106,1116992766367498270),(107,10268860530),(108,12282388594),(109,1585320400450592800),(110,264949393471234821048244518918),(111,14698094739),(113,1010265461218782099026634604569),(114,58488060295680909584238072413102014489),(115,136896244482080),(118,11437499269896189689875),(121,12684992669),(126,86322065752154),(127,1080992568866095151),(128,896339319089546946716262285342),(131,1859630),(133,126456119320623),(136,124258908299378),(137,121510733349021),(138,100616455241842),(139,120960977158258),(142,9187564044321865908271),(143,896260311613825055),(144,990912327967809675),(145,8486331036855090610223),(146,1053962723153567791),(147,129207382007947),(149,123323420653510604347793440),(152,225322014140726817328243908630),(153,1040455223813562482),(156,74962034928262586548764719),(159,11142315362309238022189),(161,120410617757835),(162,136904365744242),(163,1121528812058116210),(164,113813144911986),(165,203417369485362),(166,168229104672791),(167,120960977617053),(168,1013393483069055008),(170,65889777709046191922167814),(171,1080990366620311591),(173,819721655856398366),(174,75264524637602518773891187),(176,27202085446041802861789190),(177,12349530259),(178,120960977576075),(179,579424250811919991410277793906),(180,1080992568865349731),(181,124805107114118),(182,98967993155738),(183,1441178272057876512),(184,3991996743188942522148337431290417021144195082),(185,19940509272580542821514415495455195168),(186,487304289940056460222410881779130421264418),(188,986388935117963421),(189,12281856078),(192,136901479964807),(193,100615649935474),(196,282280554021248159845097685010),(197,1288047087694594062),(198,1288047087694561294),(199,123709286916241),(200,16322417255883433553510406),(201,282280554353289553171869614098),(204,61964384938171274156474513),(205,1020099166066955370942114816029),(209,132506252443860),(215,1787947744971800582),(216,517972787999858726),(224,481935193209561117),(232,124804368777350),(234,14905419600110310195234),(241,247724370401951767),(244,7342531893376476957884493351698472),(247,9150666050926625734753),(253,10847144912192706764806),(255,15089887040847741313058),(256,1823976541990764550),(258,1841990940500246534),(264,1612345298024603689),(270,116561924251783),(276,1824012830304206920),(277,15100739608),(287,247603725516224686323537100806),(301,450639494108667310295430193177),(304,436892599731879950),(320,123709890977992),(321,123708950945945),(332,1974318),(336,1441182670641324064),(351,1117005965138223182),(353,100617461899378),(355,100954161428939081547038734),(358,127243907139973097386860582),(359,120408737988662),(367,1072086298937728802744458010638),(368,1751918947952836614),(371,1035948325114331290),(388,14698569842),(390,132506251927705),(391,123159932805150),(392,1053963273782313099),(395,1040455223813054579),(400,1035951623313670344),(405,30224916589484681816432654),(414,123708950913169),(418,2028369720335754596056372753874959),(419,1695790),(431,123709823811791),(432,136904768413849),(464,15089589791725851959306),(473,1085493969134780530),(478,1468216364308684806),(483,1892559),(489,113652235457531251960594505),(498,7707612789455434058513330266013768),(503,136904768725107),(508,1013431426220671090),(510,1058469622188712090),(515,14942272545964605792262),(518,413),(520,120410684883144),(524,25841274978329),(545,2332742054721878788405404268511246),(546,11437526324480443850790),(556,115460936196248),(559,9150666050926557913120),(564,6714970653592272502815),(566,74962256289203565623631904),(575,1522266157712302098),(598,8634112118189757710366),(610,255045873156951779398740230154),(611,124259512238194),(616,17594266599438),(617,3221487645),(618,8486326530504804843567),(630,104580717400684026562592794),(647,8486322008206566809616),(648,13893034119),(649,26391433527310),(652,111834788980406327463272498),(658,14942074387581001416719),(661,432),(662,428),(663,424),(664,17594266632214),(672,15705333875),(673,15705358563),(674,1062978718233084019),(676,14351814606019314769930),(693,136904701313191),(698,15052993577442018426905),(700,1022662088029581465168818470943),(704,517972787932479526),(709,2028471242300489109506482273075206),(710,9187559539075991535731),(711,63779392733266),(712,123323420558933362301591584),(716,53330005327897),(722,3689560502618242146321),(727,32947139636544433371283490),(746,1080984870673580113),(755,7785513052),(756,134704335839346),(767,104580717400719211002290258),(769,1013393482733314071),(771,134702255104115),(775,1121528264047124633),(782,100063678767134),(793,66528171753532),(795,1666398390298755122),(802,15089887040847405711394),(805,3514655),(810,1892382),(811,32989040082969),(814,3318043),(818,3383583),(820,26391433527334),(822,136905573933257),(823,3547423),(824,14499591230488700059682),(828,2957639),(830,3186983),(833,3186987),(838,3547439),(841,3186995),(852,3416427),(854,13208332681418425950255),(860,3547457),(865,3318099),(868,824244503044833341),(872,66497856761726133561598092),(873,3383631),(874,463901001410535438),(875,3514703),(877,80273610948638),(884,416),(885,252227419736555537),(886,1117016964482875506),(888,3514721),(889,131951194357894),(892,3449191),(898,3481963),(905,3449203),(906,126457931768014),(951,355810211233259546),(999,123709756645490),(1007,1228883),(1018,123707273224246),(1019,1666395090622799925),(1023,119860660609139),(1024,30789479956497),(1025,126454307012669),(1027,13208413748962376736809),(1052,119860996128883),(1061,124259109585010),(1070,136904366006386),(1093,136903225057395),(1094,119860794826867),(1099,12282126450),(1109,12322780866295170981919),(1112,10551893420373096783894),(1120,355810211233259542),(1121,1008926168667389982),(1124,108816532386240517144068136),(1128,3481959),(1129,1288055334031769617),(1137,130872971697813208642543630),(1147,1117016964818419826),(1149,1396182408629731366),(1151,136355885252793),(1152,14027399318),(1156,136905372786872),(1157,3481935),(1158,14697947250),(1159,3449143),(1160,1116992767172804638),(1164,136351656124446),(1166,3481903),(1170,3416445),(1173,136355549462585),(1174,824241204979908742),(1176,3416411),(1181,1053905541636317214),(1186,1892398),(1190,123159933321309),(1191,463901001343385614),(1194,131955220144143),(1195,1117015867520909405),(1196,8486484158686758821927),(1204,136347294523422),(1208,981897974974750798),(1212,1080992019109970070),(1218,131951059410991),(1231,1121530463741853896),(1237,120407999996018),(1239,14698070130),(1243,1441218405239021600),(1254,53332421525578),(1257,175925618802717),(1264,53332421574688),(1265,69521278336081311319507059),(1273,15033630753),(1274,12322906976431257542670),(1279,134704335847539),(1289,3758489632),(1290,136901479940249),(1298,4026990624),(1299,3514715),(1308,30789479899153),(1309,15975961310911032188942),(1310,1121523313090437255),(1311,1842027227269890082),(1316,14295416946),(1318,63779392602162),(1327,136905372541043),(1338,1666430276203339874),(1343,517973337956999210),(1344,8486484175187420495987),(1345,66528171884636),(1347,15503401095),(1349,8634112154473641828406),(1353,136901480038553),(1361,1837534625711849512),(1363,134150821666930),(1369,15503794326),(1370,15503646855),(1385,136904701305001),(1393,53330340937759),(1396,53332421509152),(1398,175929981050912),(1399,1711543786435682336),(1400,14315123789751940145186),(1405,14905419600110645796898),(1407,819754099772031030),(1411,7637771781922016583734),(1422,1121496924475826326),(1430,131957301944492),(1439,29922832695026112912244742),(1447,8486511180284925698087),(1450,113259361722383),(1469,8634062630277010899082),(1471,1974499),(1477,123323642009937538569273382),(1480,1085466478122246174),(1489,119853277749278),(1492,4026925088),(1502,1085491219280551951),(1504,927841582420713487),(1509,13208386729564038815782),(1516,101167352135833),(1526,1116992770998689846),(1552,8486430115490425069607),(1560,69518842685763405895426071),(1563,1035926881885814886),(1564,9150620988537844391975),(1590,108816532174561988472799270),(1594,1711431636585504828),(1598,59485386955573298366970991795922845730),(1611,9187527987488173162550),(1613,113260167282749),(1620,1116992772810154000),(1622,1080983767805583387),(1623,32342123337914710390710286),(1633,119857237680263),(1634,1441283832623333408),(1643,136905372278937),(1650,1117005969499996217),(1651,131953476337832),(1657,108203104088588605979025455),(1667,131951865110621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x120c299888b0b19 0x14c407884b709ae 0x1c01687bd0252 0x267a015c2990056) (w 0x223438a8a81094a 0xfbc1ef8838806b 0xd419085330756 0x1c0168347006b)) (q (w 0x1162015c2990056 0xcc1fc85390232 0x22c18489af098e 0xac08383470067) (w 0x54203cc02d000e 0x2640b6836f036e 0x22e336899e80f7 0x17a40b6807b0fe9))) (q (q (w 0x14d429987150116 0x5141a38299003e 0x1c0158079020e 0x330c1e6407b805a) (w 0x14cc25d8901036e 0x14c400f80f10a6a 0x1ec3de812900ce 0xac14c834700f2)) (q (w 0x1e005802d000e 0xae64d86570ee1 0x1e14c8061000d 0x1e32016c9690959) (w 0x207c40988150382 0x13c427640618f52 0x1a033c7b10f0a 0x2c22f4007928a)))) (q (q (q (w 0x1340c54079800e 0xc7c180404d89a2 0x171c4aa407b8562 0x1ef43f48595009a) (w 0x4fc0ba81728117 0x1ec04581691136 0x192c48e88d1121e 0x55c296852f006e)) (q (w 0x1fa44438821112a 0x1e603c860b000e 0x335c3bd407b8016 0x2662de807a8117) (w 0x14b4325805d0099 0x17a026c52f123a 0x26dc309861507b6 0x17e19386b10e36))) (q (q (w 0x804403854d03a9 0x8ec119853f19e6 0x253c026807f01f6 0x234448e84d100ba) (w 0x7d422287130a5e 0x2e2a054c037121e 0x3ec10b823b040a 0x134436a894f00fe)) (q (w 0x7d42b080370e26 0x184a055c52f11a2 0x1fc19380310a9a 0xdc389840d0e36) (w 0x71c054808f0bee 0x243c19383050602 0x217a054c1f5006e 0x227c05580950b82))))) (q (q (q (q (w 0x2a605487f1013e 0x17dc052829500bd 0x2a43f0887f1132 0x8fa070c007081a) (w 0x29c00b85ad0096 0x1eba00bc94f14fe 0x5c06e83bb0b82 0x1ab42ef84450572)) (q (w 0x1eec49d81f5100e 0x1ed43dc89690f82 0x14bc46880e10f46 0x1c01b8713121e) (w 0x18b4210858a8097 0x3240c882db0c66 0x7dc00e8580814f 0x13440c58019014e))) (q (q (w 0x177c392852d0c96 0x23441e980370e26 0x29e206871b0a5e 0x29c070c5c11781) (w 0x2a2c4128bed103e 0x206440e87a900ee 0xdc389804b0f8e 0x3ae03d80070132)) (q (w 0x7d435680bb0ac1 0x134407b808a8177 0x2542e088568117 0x2ef40ae88c281df) (w 0x13429f80aa8207 0x136297891d00ba 0xb6410880dd002d 0x14c41828307018a)))) (q (q (q (w 0x33cc2c083d502e2 0x216442987d10a7e 0x23c04a80890b82 0x234430581f5009a) (w 0x1c01b890f0a5e 0x5f40898866802f 0x2bec0da8073080e 0x1d5c1b783811006)) (q (w 0xc742d28a251426 0x297c25b89ff0c3e 0x3c407d80f70ef6 0x22c268818b186e) (w 0x1f84003852d0c96 0x5c077801710fe 0x8cc046408b800e 0x23636a894f042e))) (q (q (w 0x16a42eb846b0205 0x2e4421d84390b3a 0x2342e08b550f5e 0x1ab42bb83d50fee) (w 0x1ee43dd893b19e6 0x1c4c04587a30f6a 0x14bc01b88d10e0a 0x3ac30580070132)) (q (w 0x534150408b80f6 0x94c26285fb0bbe 0x1c4c20686b11032 0x7dc0018695006e) (w 0x81455140038f8e 0xa1c00e83d5042e 0x289204cc5810362 0xc740518afb0702)))))) (q (q (q (q (q (w 0xc1008c970c46 0x1fc00c809903ee 0x1f1c30584d10316 0x14b4325852b1032) (w 0xdc389852f123a 0x38440f8a8b103a 0x3ac04587a90b7a 0xe005807b000e)) (q (w 0x19a203dc3d50179 0x16f403c408b83ea 0x2f607c80ec8157 0x8cc11d81ed01a5) (w 0x2474289828709a2 0x66403140d38a5e 0x1e641b7877b01d2 0x134c5d4831d064a))) (q (q (w 0x34c04187571426 0x21fc3f082d7000e 0x1e640da803e80c7 0x3dc2a4877b025a) (w 0x192c268818b01e2 0x149201fc7e10a5a 0x1d5c01f827f017a 0x18c2d28afb15e2)) (q (w 0x1e400182d70096 0x1f840038037121e 0x2ac44987b910fe 0x14fc0b780b4807f) (w 0x81434286cd0176 0x2f40478095035e 0x12602481c503ea 0x1243dd80e719e5)))) (q (q (q (w 0x1034358808b0daa 0xdc487852f11a2 0x2ac0258007007e 0x17043e8404980f2) (w 0x2cfc63686fd05c2 0x25404482950526 0xb5c05e804d011e 0xdc487852f11a2)) (q (w 0xa4c63e404d83ea 0x1e8c3da893b052a 0x12c3058049009a 0x234403c800305ae) (w 0xfc0fa80ab0a5e 0x1fc262403f800e 0xa1c268823b0466 0x1c4c297891d0a26))) (q (q (w 0xa4c2624049806e 0x1f1c16b860b0132 0x2fb4053404b9032 0x64025882500ee) (w 0x13440c5804900fe 0x14b432582d701c2 0xdc389852f123a 0x1ea440e88190f8e)) (q (w 0x2ac01f881f1516 0x2c001800700f2 0x1ab403d85608007 0x14bc46887e902d2) (w 0x170444a403f83ea 0x4a4003876f10ae 0x12400b80a88093 0xfc00180070156))))) (q (q (q (q (w 0x14c40c580890092 0x192c00181290ede 0x5e00380ab0a5a 0x201c2ef82b901b9) (w 0x1fdc4a7808d0bee 0x16041ea80370e26 0x14bc4688cf303ea 0x187400e8304807f)) (q (w 0x1e8c487808d007e 0xdc38987f70f6a 0x33cc0fa858107aa 0x35201fc52f11a2) (w 0x10ec2d1827d012e 0x1c1401f85c10f5e 0x234467985771276 0x7d43dd85810a5e))) (q (q (w 0x2ac00b87bd0f72 0x17044104017800e 0x5c3d4876f1026 0xe00380030252) (w 0xa1a00bc27f0609 0xf42a2403f83c6 0x171400140498812 0x2bc418f89d28097)) (q (w 0xfd41f8854902c2 0x226c25d83b71156 0x3c402e803f110e 0x1ae436b80fb01f2) (w 0x1344296864b0316 0x1c025852b0d1a 0x12e003895510b6 0xbfc026c0dd0511)))) (q (q (q (w 0x16fc0254063863e 0xc2df87bd0006 0x75407d84068097 0xc2e5804a80ef) (w 0x11a457681fe8097 0x208203cc52b0d72 0x12c001807b8b7e 0x24c1398b2c8007)) (q (w 0x49c042803d0092 0x14ac47188c0807b 0x2bb40124049812a 0x181c4bc861a804b) (w 0x260c08009021a 0x2b8c025ca3f01c5 0x106414986f101ca 0x1dfc13080490a5a))) (q (q (w 0x1fa44aa885b10f2 0x1c2e2860f110e 0x7fc095407f8006 0x228c195808995da) (w 0x221c4aa885b10f2 0x14ac37886b90fd2 0x1fe003807f0a5a 0xd401e80090de5)) (q (w 0x872004c0070216 0x62c09483fd05ce 0x192c01e89550082 0xc2e2807f0a5a) (w 0x4c2034035800e 0x2bb40788afb13c6 0x21ac268818b0656 0xd444389551146))))))) (q (q (q (q (q (q (w 0x14ac32586b90fd2 0x42c03f80090a5a 0x262e280070006 0x4e197837f072d) (w 0x1b2004c0090f79 0x12ec1a083610ada 0x221c2c885750efe 0x28f4067403590f2)) (q (w 0x1cc241804102fe 0x341c0a78121005e 0x17ec673862f09ca 0x2acc01a864505ae) (w 0x6340c580f10252 0x221c1cb86b10cca 0xa4c4c28ad30fd2 0x36c3958007052a))) (q (q (w 0x1dfa017c8790dea 0x16442ba80350212 0xd643c80db110e 0xbc2fd8c7510d5) (w 0x1cac01a8a3f0c8a 0x21e43f488870dea 0xbe00382950526 0x8bc00081fb0511)) (q (w 0xbe426481790196 0xb1c00e84068003 0x1bbc369800110d6 0x2bc401a865d0cfa) (w 0xe0451f80bf15f6 0xe5c662818d0316 0x1ae4346866f13a6 0x216c3f48887005e)))) (q (q (q (w 0x1c14a8ad30ab6 0x4242b684ba8003 0x3340c6402f86c2 0x39457d86f50cde) (w 0x114017877f065a 0x1b40b182070de6 0xa4c14a8001063a 0x216c3f48887000e)) (q (w 0xbc3bf400190f2 0x28fc18e833100da 0x15e435883990736 0x405186f5006a) (w 0x216c3f48887000e 0x641d080e28003 0x13443b7877f0de2 0x5a4307852d04c2))) (q (q (w 0x1fa444380070002 0x644d887910b6 0xcac35c86f10111 0x4451852b0a5a) (w 0x1fa44aa885b10f2 0x240038003110e 0xc440b284108003 0x1b644fa402f8502)) (q (w 0x1bc18b8a3b0baa 0xbc4358caf0f3a 0x1c0408ab50de6 0x226c068885b0a82) (w 0x2e43ef8636805f 0x2fc5768af10d26 0x1dbc35c871301e2 0x14ac01b832b09a2))))) (q (q (q (q (w 0x1c17c802f1146 0xbe42d87e9110e 0x3fa01ac0a70b1d 0xc0008955005e) (w 0x63de8009000e 0x12c51240098b7e 0x14b437880db01ca 0xbc00a877a805f)) (q (w 0x2304078887f10ea 0x17402482950526 0xf604a852b0d1a 0x10643b802f0ef9) (w 0xe040b980190989 0xa4c05f80410a7e 0x14ac346805d052a 0x3d40c84045944a))) (q (q (w 0x220c0a587770032 0xdc389854b03a6 0x7ac04c404b817e 0x14fc18e801900da) (w 0xbe40258041008a 0x1dbc46080bf0c16 0x17402482950526 0x5404a852b0d1a)) (q (w 0x16f446080f1007a 0x39451f8396802b 0x1bbc0078293052a 0x7ec026400f8d62) (w 0xf614a8af10cfa 0x31b41ea86790779 0x23c13f85811796 0x17ec53a40418a7e)))) (q (q (q (w 0x2640f584c50636 0x62c07880bf0032 0xa4c14a804109a2 0x1a34296864b0a7e) (w 0xdc38986f90a56 0x1b437f88c88083 0xe0418e82110ce2 0x182c5d48a130706)) (q (w 0x104022c0370df2 0x1f4442c853f0083 0x54024c85710a6 0x47a00ac5bd0c16) (w 0x297c19084bb0896 0x12400388c101e2 0x182c2de8009002a 0x560008003000e))) (q (q (w 0x22ac144859b0bbd 0x1a4c00e801b0172 0xa2200dcaf1007a 0x1b5c00d401d816a) (w 0x17401b87130a5a 0x6e04a852b0d1a 0x18da01ec5bd0001 0x23c01880c7018a)) (q (w 0xdc389853109a2 0x3040618a4c8093 0xc604780308097 0xe9424c85af1505) (w 0x1a4c05c863708fe 0xa5457d8af10d86 0x1a3402e82df0526 0x72026c6b915da)))))) (q (q (q (q (q (w 0xa4c57884c50d06 0x76346805d05be 0x62c00e813b0099 0xdc389852d0c96) (w 0x12c29586b915da 0x534512401d8092 0x17ec1c086970bbe 0x2640fb84c50402)) (q (w 0x27c16f80190526 0x1c4c447889f1132 0x1a3404a805d006e 0x23043b780bf0a56) (w 0x224c00d82de809b 0x1a3404a805d10fe 0x23043b780bf0a56 0x7429f80348037))) (q (q (w 0x17dc295868d00ba 0x640fb8190803b 0x152c441814b1796 0x2bb400d801d0a9a) (w 0x17405f804d0bee 0x1ae404a88c10ede 0x1c4c37c852b0d1a 0x12c0184019806e)) (q (w 0x217c15f801d0092 0x6442b88530fa2 0x1c00a80090b7a 0x56000800305f2) (w 0x2dec27180650139 0x1ec426584428033 0x1ed43d181290032 0x6e23c87bb0f5e)))) (q (q (q (w 0x6044e9831d0245 0x21404386db0f0a 0xc3a00cc1250032 0x1ec4033844300de) (w 0xab423c801b0032 0x289c3dd84ad0b1e 0x1cfc29586b90a5a 0x1e8c49d8045052e)) (q (w 0x1ebc00487b90f6a 0xc00380010b7a 0x189c512401b802a 0x9ec0368a7f063a) (w 0x19c437f8c6d03d6 0xdc37c860b0bf6 0x7602282950526 0x11e413e80190201))) (q (q (w 0x12b42c7801b055a 0x1ae43548045003a 0x1eec49d852b0dd2 0x1ed43d180010b7a) (w 0x243dc80070006 0x1a4c02a4001802a 0xb42c780c90172 0x24ec35c85f715da)) (q (w 0x43e0803d0a56 0x1e8c3da80090f72 0xc17c8007002a 0x2004c5c70003) (w 0x5a40204015878e 0x1fa4443889b112a 0x17043058435000e 0x240018001002a))))) (q (q (q (q (w 0x1ac19e80428013 0x146200cc4630372 0x14c407884d5055a 0x1bcc04d8019195a) (w 0x169443c87ff0eb6 0xdc389810b110e 0x1a40f780070fd2 0x400480150b8e)) (q (w 0xc00085110006 0x17043de80010b82 0x2892000c00b0002 0x284a001c8010142) (w 0x60a004c9851256 0x22c40c580f10252 0x254000817b000e 0x56000817b000e))) (q (q (w 0x663b883251025 0x16f400dc0010051 0xb6023852a803b 0x284c01ac2930041) (w 0x42df8028807b 0xa5403180208083 0x14ac234868d0526 0x30c43bb87650efa)) (q (w 0x230407c80f701f6 0x10e00380950002 0x205c167825b1029 0x10e00080430ed6) (w 0x6432b83830041 0x1f443b888131842 0x74000804310a6 0x6602089f3000e)))) (q (q (q (w 0x1e8c206800f0b31 0x1ebc4f980070f6a 0x643b187a90f66 0x8630188c08033) (w 0x10e16787f500c1 0x1bac3a6806f0055 0x10c30183250042 0x8ac003801d0002)) (q (w 0x2b2010c00b0032 0x28e432b873f070a 0x1ea43b18325000e 0x6600c80210016) (w 0x106400780b1005d 0x1e8c3da87630f66 0x14b4206864b002a 0x64000817b000e))) (q (q (w 0x16c0d1400f93e6 0x2dfc08884c71096 0xa400080d9112e 0x3e00780190002) (w 0x560008133022d 0x18a00cc00100b1 0x170400d40218646 0xd40ad400f801e)) (q (w 0x400387b50f46 0x30e401e402b8f52 0x4003888f0fe2 0x23040238856805f) (w 0xd600380010a56 0x1a022c0010121 0x3a016c001005a 0x11e00080d91526)))))))) (q (q (q (q (q (q (w 0x23ec2a681c70325 0x4aa024c1f5059a 0x204c29680790de2 0x1f1c40c8817104a) (w 0x7c1d9846c8097 0x1cf2026c001000e 0x1d3c2878ca90262 0x406b800e80ab)) (q (w 0x16e19e874680b3 0x59c0a184270a29 0xc2406f84c700e2 0x401d800f121a) (w 0x444d5800480c7 0x131c03180fd00e2 0x1324007890d01be 0x42a1803b028a))) (q (q (w 0x4600e8041000b 0x213c01e80950041 0x17fc3ea886912b2 0x3ec25b847900ae) (w 0x401a80f101f2 0x1704003852f123a 0x1444a74063929a 0x1dbc455886702aa)) (q (w 0x1464b884eb012a 0x174578804f0a91 0x2543b784691156 0x13e297890b123a) (w 0x27340c3859b0511 0x21640578c210aca 0x2bbc0278857109e 0xedc23c805100ae)))) (q (q (q (w 0x3e407d84bb096e 0x1034358803501e2 0x242c48e80370df2 0xd62e080070a5e) (w 0xc8c18f83450041 0x4fc01e80f901f6 0x21dc43a8b4f005a 0x57c01a88710fb2)) (q (w 0x24c4492891d00c6 0x400d86e90a5e 0x44020801d000e 0x1cc07986d08043) (w 0x2bfc00f80610252 0x3c66b85c1001a 0x1d1c0008145102a 0x1c40c87c70b4a))) (q (q (w 0x205c03d85431042 0x4600e80110042 0x2732010c5bf0f7a 0xf941148597092e) (w 0x2e8c46189e107ae 0x1c0463680050f62 0x51c0ea86450826 0xc74191831f027e)) (q (w 0xf449286f9123a 0x1ef437480370a5e 0x1eec01087b903ea 0x1e8c3da87a90f66) (w 0x4003860b0022 0x5c0524005803a 0x2304268885f19ca 0x112008c037121e))))) (q (q (q (q (w 0x104010c01d0a86 0xc8c03b4035800a 0xb409f800d15de 0x227c4378957005e) (w 0x223c44c87f110fa 0x14bc48e840d0d62 0x5c268402d800e 0x219c012807c802f)) (q (w 0x1034358887f0fc2 0x40248006804b 0x9443a402f921e 0x5c07c80fb005e) (w 0x2944db8293052a 0x1ba4492802d064e 0xdc487840d0d62 0x10400e8007006a))) (q (q (w 0x1d40a44017800a 0x134414880f1016e 0x4dc0da80310146 0x66c583800d0f1a) (w 0x1d1c261844b00b2 0x12c2d289e115d2 0x206440b8825102a 0x103429580170f8e)) (q (w 0x3c0008007006a 0x189c0f4400d800a 0x9ec14986a900be 0x1ba420681ed03ea) (w 0x1e8c015815b1222 0x24643d480070f6a 0x3400e87bb0f82 0x1b244964005800a)))) (q (q (q (w 0x81c0b58aa7072e 0x292418e88ff0a86 0x2f6437681150306 0x36400782c30212) (w 0x11c20686b10002 0x16005801d000a 0x622006c0010045 0x4fc07c88fb052a)) (q (w 0x1d6439e80a50026 0x15428787410ea6 0x1ac4000875f0eae 0x247401b890f081a) (w 0x234a009c0070a5e 0x4c0418297007e 0x14b4325852f123a 0x340024013800e))) (q (q (w 0x3c0008026801b 0x24240144017800a 0x40038003063a 0xf1c00f8535036e) (w 0x5c002800f0002 0x2140e8400d801a 0x2445438059002a 0x1400e800f0002)) (q (w 0x440214015801a 0x1400e8001000e 0x14ec0c78a4901e2 0xf1c00f800d0376) (w 0x400a8005001e 0x3c452481a28023 0x7c00684d10012 0x445aa8001002a)))))) (q (q (q (w 0x2600283c7000e 0xec3e780530065 0x242a180050002 0x6400d400d803a) (w 0x1e1c04182de8023 0x153c1c2838f0e7a 0x187c2fa85e70c5e 0xd7c00184e5063a)) (q (w 0x14ac00780070506 0x1437489250022 0x442e800d002e 0xe00e80090a86) (w 0x4a006c0090042 0x13400d830d067a 0xc00e800d001e 0x16a001c0050012))) (q (q (w 0x1f1c40c80430b4a 0x1c00780010006 0xe2001c005003a 0x1b545d48b55070a) (w 0x1cfc14b86550f72 0x1c00187a90166 0xe0058005001e 0x41408e856b01fd)) (q (w 0x2c741a08a1506c2 0x10d406c800f000e 0x4e2002c00102f6 0x14020854311ee) (w 0x1c00e800301b2 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4026,(R u1 Z8 1),(R u1 Z8 1)⟩,Z952,Z1888,Z2994⟩,⟨⟨Z307,Z4142,Z307,Z307⟩,Z1141,(R Z2088 u43 43),Z3505⟩,⟨Z541,(R (R Z1363 u31 31) u59 59),Z2359,Z3800⟩,⟨Z723,(R u62 (R u32 Z1513 32) 62),Z2678,Z3937⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),(R u34 Z1922 34),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z342,(R Z4162 u56 56),Z342,Z342⟩,Z1214,(R u34 Z2137 34),Z3579⟩,⟨(R Z614 u108 108),Z1397,(R u63 Z2402 63),Z3866⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3959⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4085,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1046,(R Z1983 u55 55),Z3325⟩,⟨(R u1 Z420 1),Z1262,Z2236,Z3635⟩,⟨Z639,Z1430,Z2512,Z3898⟩,⟨Z830,(R u107 Z1777 107),(R u127 (R u119 Z2840 119) 127),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z2045,Z3452⟩,⟨(R Z483 u2 2),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3704⟩,⟨Z694,Z1478,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,Z1898,(R Z3017 u126 126)⟩,⟨⟨Z314,(R Z4146 u56 56),Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z3536⟩,⟨(R u107 Z548 107),Z1369,Z2370,Z3816⟩,⟨(R Z747 u31 31),Z1534,Z2691,Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1010 82),(R u98 Z1938 98),(R u62 Z3196 62)⟩,⟨(R Z352 u79 79),(R Z1229 u96 96),(R u98 Z2160 98),Z3594⟩,⟨Z618,Z1403,(R Z2456 u64 64),Z3875⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2753,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4095 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1058,(R Z2006 u111 111),Z3335⟩,⟨(R u1 Z426 1),Z1273,Z2276,Z3642⟩,⟨Z651,(R Z1442 u96 96),Z2541,Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1790 107),(R u127 (R u119 Z2847 119) 127),Z3984⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4128,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1108 82),Z2052,Z3463⟩,⟨Z497,(R u82 Z1319 82),Z2331,Z3739⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),(R u119 Z2626 119),Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1850 u108 108),Z2948,(R Z4009 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4036,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z972 18),(R Z1903 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z318,Z4150,Z318,Z318⟩,Z1182,Z2109,Z3546⟩,⟨Z565,(R Z1388 u95 95),(R Z2379 u126 126),Z3835⟩,⟨Z777,(R u32 Z1618 32),Z2696,Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u98 Z1949 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z400,Z1239,(R u107 Z2211 107),Z3614⟩,⟨Z622,(R u32 Z1411 32),Z2476,Z3882⟩,⟨(R u32 Z796 32),(R u98 Z1740 98),Z2782,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4105,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1072,Z2020,Z3372⟩,⟨(R u65 Z443 65),Z1282,(R Z2300 u61 61),Z3670⟩,⟨Z663,Z1453,(R u34 (R u18 Z2561 18) 34),Z3909⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1800 34),(R u119 Z2855 119),Z3993⟩⟩,⟨⟨⟨Z283,Z4133,Z283,Z283⟩,(R u82 Z1119 82),Z2056,Z3488⟩,⟨Z512,(R u82 Z1328 82),(R u62 Z2339 62),Z3762⟩,⟨Z715,(R u32 Z1501 32),(R u119 Z2633 119),Z3928⟩,⟨Z926,Z1866,(R (R Z2961 u123 123) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4042,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u34 Z1911 34),Z3112⟩,⟨⟨Z329,Z4156,Z329,Z329⟩,(R u32 Z1196 32),(R u34 Z2122 34),Z3561⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3854⟩,⟨Z781,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2710,Z3955⟩⟩,⟨⟨⟨Z176,Z4062,Z176,Z176⟩,Z1038,Z1965,Z3319⟩,⟨Z404,Z1251,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3619⟩,⟨Z632,Z1423,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3886⟩,⟨Z818,Z1752,(R Z2804 u126 126),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1083 18),Z2039,Z3427⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2320,Z3688⟩,⟨(R Z667 u79 79),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨(R u82 Z902 82),(R u34 Z1811 34),Z2912,Z3999⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4137 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2064,Z3495⟩,⟨Z524,Z1341,Z2344,Z3787⟩,⟨Z719,Z1506,Z2655,Z3933⟩,⟨Z937,Z1880,(R u62 Z2971 62),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,Z1892,Z2995⟩,⟨⟨Z308,Z4143,Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2091 107),Z3517⟩,⟨(R u107 Z542 107),(R (R Z1364 u31 31) u59 59),Z2362,Z3803⟩,⟨Z725,(R u62 (R u32 Z1515 32) 62),Z2681,Z3938⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),(R u34 Z1924 34),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z347 u79 79),(R Z4163 u56 56),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1218,(R u98 Z2148 98),Z3582⟩,⟨(R Z615 u108 108),(R u32 Z1399 32),Z2435,Z3868⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4088,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1048,(R Z1984 u55 55),Z3327⟩,⟨(R u1 Z421 1),Z1265,Z2240,Z3637⟩,⟨Z640,Z1436,(R Z2537 u97 97),Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z1780 107),(R u127 (R u119 Z2841 119) 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1095 18),Z2046,Z3456⟩,⟨Z486,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z695,Z1479,(R (R Z2619 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R Z1899 u97 97),Z3071⟩,⟨⟨Z315,Z4147,Z315,Z315⟩,(R u119 Z1159 119),(R u107 Z2102 107),Z3540⟩,⟨(R u107 Z554 107),Z1370,(R Z2376 u126 126),Z3823⟩,⟨(R Z748 u31 31),(R (R Z1548 u96 96) u126 126),Z2692,Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1011 82),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z353,(R Z1230 u96 96),(R u98 Z2161 98),Z3595⟩,⟨Z619,Z1404,(R Z2458 u64 64),Z3879⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),(R u62 Z2761 62),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4097,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1063,Z2011,Z3337⟩,⟨(R u65 Z437 65),Z1274,Z2283,Z3644⟩,⟨Z652,(R Z1446 u96 96),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1792 107),(R u127 (R u119 Z2849 119) 127),Z3985⟩⟩,⟨⟨⟨Z275,(R Z4129 u56 56),Z275,Z275⟩,(R u82 Z1109 82),Z2053,Z3464⟩,⟨Z498,(R u82 Z1322 82),(R u62 Z2332 62),Z3741⟩,⟨Z709,(R (R Z1497 u95 95) u125 125),(R u119 Z2627 119),Z3923⟩,⟨Z917,Z1852,Z2958,(R Z4010 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R u18 Z974 18),Z1905,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z319,Z4153,Z319,Z319⟩,(R u32 Z1184 32),(R Z2115 u97 97),Z3553⟩,⟨Z592,(R (R Z1389 u95 95) u123 123),(R Z2380 u126 126),Z3837⟩,⟨Z778,(R u32 Z1623 32),Z2697,Z3951⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,Z1027,Z1955,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z401,Z1242,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3615⟩,⟨Z628,(R u32 Z1412 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3883⟩,⟨(R u32 Z797 32),(R u98 Z1742 98),Z2795,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1076,Z2026,Z3385⟩,⟨(R u65 Z446 65),Z1285,(R Z2302 u61 61),Z3680⟩,⟨Z664,Z1455,(R u98 (R u82 Z2577 82) 98),Z3910⟩,⟨(R u18 Z898 18),(R u34 Z1801 34),(R u119 Z2891 119),Z3994⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,(R u82 Z1120 82),Z2057,Z3489⟩,⟨Z513,(R u82 Z1329 82),(R u62 Z2341 62),Z3763⟩,⟨Z716,(R u32 Z1502 32),Z2636,Z3930⟩,⟨Z934,Z1867,(R (R Z2964 u123 123) u125 125),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),(R u34 Z1916 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z330,(R Z4158 u56 56),Z330,Z330⟩,(R u32 Z1199 32),(R u34 Z2131 34),Z3575⟩,⟨Z599,(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3858⟩,⟨Z782,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2719,Z3956⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,Z1039,Z1971,Z3321⟩,⟨Z405,Z1256,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3620⟩,⟨Z633,Z1424,(R (R Z2487 u108 108) u128 128),Z3895⟩,⟨Z821,Z1765,(R Z2805 u126 126),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4110 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1087 18),Z2041,Z3445⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3692⟩,⟨(R Z668 u79 79),(R (R Z1470 u31 31) u61 61),Z2594,(R Z3914 u56 56)⟩,⟨(R u82 Z903 82),(R u34 Z1813 34),Z2922,Z4000⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,Z1130,Z2070,Z3496⟩,⟨Z529,Z1343,(R u62 Z2345 62),Z3789⟩,⟨Z720,(R u62 Z1509 62),Z2656,Z3934⟩,⟨Z941,Z1882,(R u62 Z2972 62),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,Z1893,Z3007⟩,⟨⟨Z309,Z4144,Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),(R u107 Z2093 107),Z3521⟩,⟨Z546,(R (R Z1366 u31 31) u59 59),Z2364,Z3806⟩,⟨Z726,(R u62 (R u32 Z1516 32) 62),Z2682,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R u62 Z3194 62)⟩,⟨⟨(R Z350 u79 79),Z4165,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1224,(R u98 Z2151 98),Z3589⟩,⟨(R Z616 u108 108),(R u32 Z1400 32),Z2446,Z3873⟩,⟨(R u32 Z787 32),(R u34 Z1723 34),(R u119 Z2739 119),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,Z1051,Z1985,Z3328⟩,⟨(R u1 Z423 1),Z1267,Z2241,Z3639⟩,⟨Z643,Z1440,(R Z2538 u97 97),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1781 107),(R u127 (R u119 Z2843 119) 127),Z3982⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1103 82),Z2047,Z3460⟩,⟨Z489,(R u18 Z1306 18),Z2329,Z3735⟩,⟨Z697,Z1490,(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),Z2946,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R Z1900 u97 97),Z3085⟩,⟨⟨Z316,Z4148,Z316,Z316⟩,(R u119 Z1168 119),(R u107 Z2103 107),Z3543⟩,⟨(R u107 Z558 107),Z1375,Z2377,Z3830⟩,⟨(R Z749 u31 31),(R (R Z1552 u96 96) u126 126),Z2693,Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z391,Z1235,(R u98 Z2163 98),Z3596⟩,⟨Z620,(R u32 Z1406 32),(R Z2459 u64 64),Z3880⟩,⟨(R u32 Z794 32),(R u98 Z1737 98),(R u62 Z2762 62),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1064,Z2013,Z3339⟩,⟨(R u65 Z440 65),Z1277,(R Z2297 u61 61),Z3651⟩,⟨Z653,Z1447,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),(R u127 (R u119 Z2850 119) 127),Z3986⟩⟩,⟨⟨⟨Z281,Z4130,Z281,Z281⟩,(R u82 Z1113 82),Z2054,Z3465⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2333,Z3756⟩,⟨Z710,(R (R Z1499 u95 95) u125 125),Z2630,Z3924⟩,⟨Z922,Z1854,(R (R Z2959 u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4040,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z320,(R Z4154 u56 56),Z320,Z320⟩,(R u32 Z1187 32),Z2117,Z3559⟩,⟨Z593,(R (R Z1390 u95 95) u123 123),(R Z2381 u126 126),Z3841⟩,⟨Z779,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2700,Z3952⟩⟩,⟨⟨⟨Z174,Z4060,Z174,Z174⟩,Z1032,Z1958,Z3317⟩,⟨Z402,Z1247,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3617⟩,⟨Z630,(R u32 Z1413 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3884⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2800 u126 126),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4107,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1077 18),Z2029,Z3417⟩,⟨(R u65 Z447 65),Z1286,Z2307,Z3684⟩,⟨(R Z665 u79 79),Z1464,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1802 34),(R u119 Z2892 119),Z3997⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R u82 Z1121 82),Z2060,Z3491⟩,⟨Z517,(R u82 Z1331 82),Z2342,Z3764⟩,⟨Z717,(R u32 Z1503 32),(R Z2644 u123 123),Z3931⟩,⟨Z935,Z1868,Z2965,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4044,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z332,Z4159,Z332,Z332⟩,(R Z1205 u56 56),(R u34 Z2132 34),Z3577⟩,⟨Z612,Z1394,(R u63 Z2396 63),Z3860⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,Z1043,(R Z1979 u55 55),Z3323⟩,⟨Z406,Z1259,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3632⟩,⟨Z634,Z1428,Z2488,Z3896⟩,⟨(R (R Z824 u79 79) u96 96),(R Z1768 u43 43),(R u127 (R u119 Z2834 119) 127),(R (R Z3977 u56 56) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4111,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1088 18),Z2042,Z3447⟩,⟨Z455,(R u18 Z1297 18),(R Z2324 u111 111),Z3697⟩,⟨(R Z670 u79 79),(R (R Z1471 u31 31) u61 61),Z2597,Z3915⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨Z302,Z4139,Z302,Z302⟩,Z1132,Z2083,Z3498⟩,⟨(R Z534 u43 43),Z1344,Z2356,Z3793⟩,⟨Z721,(R u62 Z1510 62),(R Z2670 u56 56),Z3935⟩,⟨Z948,Z1886,(R u62 Z2978 62),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,Z1894,(R Z3016 u126 126)⟩,⟨⟨Z310,(R Z4145 u56 56),Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),(R u107 Z2094 107),Z3524⟩,⟨(R u107 Z547 107),(R (R Z1367 u31 31) u59 59),Z2368,Z3813⟩,⟨Z735,Z1532,Z2690,Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R u62 Z3195 62)⟩,⟨(R Z351 u79 79),Z1227,(R u98 Z2152 98),Z3591⟩,⟨(R Z617 u108 108),(R u32 Z1401 32),Z2450,Z3874⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),(R Z2751 u125 125),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R u119 Z1987 119),Z3333⟩,⟨(R u1 Z424 1),Z1268,Z2242,Z3641⟩,⟨Z650,(R Z1441 u96 96),(R Z2539 u97 97),Z3901⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1789 107),(R u127 (R u119 Z2846 119) 127),Z3983⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R u82 Z1107 82),Z2051,Z3462⟩,⟨Z491,(R u82 Z1316 82),Z2330,Z3738⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),Z2623,Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1841 98),Z2947,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R Z1901 u97 97),Z3087⟩,⟨⟨Z317,Z4149,Z317,Z317⟩,(R Z1176 u95 95),(R u107 Z2106 107),Z3545⟩,⟨(R Z559 u79 79),Z1381,(R Z2378 u126 126),Z3833⟩,⟨(R Z750 u31 31),(R u32 Z1617 32),Z2695,Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u98 Z1948 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z398,Z1236,(R Z2166 u108 108),Z3613⟩,⟨Z621,(R u32 Z1407 32),(R Z2460 u64 64),Z3881⟩,⟨Z795,(R u98 Z1739 98),(R Z2776 u56 56),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1069,Z2016,Z3341⟩,⟨(R u65 Z441 65),Z1280,(R Z2299 u61 61),Z3665⟩,⟨Z654,Z1452,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R u127 (R u119 Z2852 119) 127),Z3991⟩⟩,⟨⟨⟨Z282,Z4131,Z282,Z282⟩,(R u82 Z1115 82),Z2055,Z3467⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),(R u62 Z2335 62),Z3758⟩,⟨Z713,Z1500,(R u119 Z2632 119),Z3926⟩,⟨Z924,Z1860,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4041,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z323,Z4155,Z323,Z323⟩,(R u32 Z1190 32),(R u34 Z2119 34),Z3560⟩,⟨Z596,(R Z1391 u123 123),(R u63 Z2385 63),Z3848⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2706,Z3954⟩⟩,⟨⟨⟨Z175,(R Z4061 u56 56),Z175,Z175⟩,Z1037,Z1962,Z3318⟩,⟨Z403,Z1248,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3618⟩,⟨Z631,Z1418,(R (R Z2485 u111 111) u128 128),Z3885⟩,⟨Z816,Z1746,(R Z2801 u126 126),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1081 18),(R Z2034 u56 56),Z3424⟩,⟨(R u65 Z449 65),Z1288,Z2309,Z3686⟩,⟨(R Z666 u79 79),(R Z1468 u31 31),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R u82 Z901 82),(R u34 Z1810 34),(R Z2911 u128 128),Z3998⟩⟩,⟨⟨⟨Z293,Z4136,Z293,Z293⟩,Z1126,Z2063,Z3493⟩,⟨Z518,(R u82 Z1332 82),(R u62 Z2343 62),Z3774⟩,⟨Z718,(R u62 (R u32 Z1504 32) 62),Z2647,Z3932⟩,⟨Z936,Z1877,(R u62 Z2966 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z999 82),(R u34 Z1918 34),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,Z1211,(R u34 Z2134 34),Z3578⟩,⟨(R Z613 u108 108),(R u32 Z1395 32),(R u63 Z2398 63),Z3861⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3958⟩⟩,⟨⟨⟨Z186,Z4083,Z186,Z186⟩,Z1044,(R Z1982 u55 55),Z3324⟩,⟨(R u1 Z417 1),Z1260,Z2235,Z3633⟩,⟨Z637,Z1429,Z2499,(R Z3897 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R Z1770 u43 43),(R u127 (R u119 Z2837 119) 127),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4112,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),Z2044,Z3451⟩,⟨Z478,(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3703⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨Z305,Z4141,Z305,Z305⟩,Z1135,(R Z2086 u43 43),Z3500⟩,⟨(R Z536 u43 43),Z1349,Z2357,Z3794⟩,⟨Z722,(R u32 Z1512 32),(R Z2673 u56 56),(R Z3936 u56 56)⟩,⟨Z951,Z1887,Z2989,Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
