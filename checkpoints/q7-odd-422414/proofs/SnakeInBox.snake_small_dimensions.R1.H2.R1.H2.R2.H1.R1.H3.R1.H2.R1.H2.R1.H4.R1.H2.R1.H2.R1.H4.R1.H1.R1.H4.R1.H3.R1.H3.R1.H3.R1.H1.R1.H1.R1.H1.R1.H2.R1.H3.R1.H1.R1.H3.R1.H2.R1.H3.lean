import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2510390 : Store4 := (node (node (node (node (node (lf 90119) (lf 101717107974297) (lf 108807751456828358694338600) (lf 126456320278586)) (node (lf 47832446984211) (lf 98531217785703672605851654) (lf 6577340466) (lf 47832446984211)) (node (lf 3288670247) (lf 62127843434513) (lf 3309867) (lf 3288670247)) (node (lf 7583703081) (lf 136903762026649) (lf 10940022812) (lf 7583703081))) (node (node (lf 13356032135) (lf 32989308665882) (lf 59380809351242) (lf 128656685744206)) (node (lf 1286297) (lf 7047094345) (lf 66527500640313) (lf 1286297)) (node (lf 58827026571307) (lf 679955) (lf 3318163) (lf 58827026571307)) (node (lf 92484965266054652776169490) (lf 8389369941) (lf 12214255651) (lf 92484965266054652776169490))) (node (node (lf 1187975) (lf 8389107757) (lf 110016824868412175078228012) (lf 16108003440)) (node (lf 1384611) (lf 58829174300683) (lf 1925307) (lf 1384611)) (node (lf 4094009387) (lf 16443449557) (lf 83572547584016) (lf 4094009387)) (node (lf 12685090997) (lf 1859683) (lf 16643981347) (lf 12685090997))) (node (node (lf 1812127763) (lf 811075) (lf 62129655578672) (lf 1812127763)) (node (lf 56628003266567) (lf 14832771277) (lf 3326211) (lf 56628003266567)) (node (lf 3221610538) (lf 1777753) (lf 85772107743256) (lf 3221610538)) (node (lf 12349530290) (lf 57181517660198) (lf 102266795671606) (lf 12349530290)))) (node (node (node (lf 1335431) (lf 136901614297241) (lf 132506789404841) (lf 138550948364346)) (node (lf 1253401) (lf 127008023060679) (lf 8121131061) (lf 1253401)) (node (lf 7046832169) (lf 5436416017) (lf 3277117) (lf 7046832169)) (node (lf 132503030849705) (lf 6241804363) (lf 10469531676) (lf 132503030849705))) (node (node (lf 2885902347) (lf 12685107371) (lf 15906726115) (lf 14362124374)) (node (lf 10470228112) (lf 14564270279) (lf 66527433523256) (lf 10470228112)) (node (lf 58827026554891) (lf 1744981) (lf 3309929) (lf 58827026554891)) (node (lf 819754100241744018) (lf 6241820701) (lf 13825064995) (lf 819754100241744018))) (node (node (lf 1433739) (lf 103916399599773) (lf 132507057873069) (lf 16913309820)) (node (lf 1482921) (lf 128656552321162) (lf 68727329366077) (lf 1482921)) (node (lf 3288702989) (lf 9003002018649834406036) (lf 100065222246416) (lf 3288702989)) (node (lf 16443220149) (lf 128658163130530) (lf 100067235512366) (lf 16443220149))) (node (node (lf 12013707411) (lf 1876169) (lf 132507057856689) (lf 12013707411)) (node (lf 100617059377319) (lf 1695823) (lf 3162391) (lf 100617059377319)) (node (lf 11879702699) (lf 5973401625) (lf 100065759117336) (lf 11879702699)) (node (lf 3825655861) (lf 127558852821190) (lf 12214640694) (lf 3825655861)))) (node (node (node (lf 89070240874630) (lf 1116994424628740264) (lf 136905372803241) (lf 15704342595)) (node (lf 3959660571) (lf 963883583378350214) (lf 139104933028021) (lf 3959660571)) (node (lf 11342766217) (lf 132505178595473) (lf 3227973) (lf 11342766217)) (node (lf 797232803100295312) (lf 6174687258) (lf 15369207836) (lf 797232803100295312))) (node (node (lf 1400971) (lf 4094124077) (lf 1941613) (lf 131955757547606)) (node (lf 417827) (lf 14027399305) (lf 136904835801273) (lf 417827)) (node (lf 102816082665643) (lf 6241853525) (lf 3342701) (lf 102816082665643)) (node (lf 7852171315) (lf 139103053717661) (lf 1335397) (lf 7852171315))) (node (node (lf 1695919) (lf 4094107697) (lf 132507057627309) (lf 138553901154406)) (node (lf 1876149) (lf 7315497035) (lf 68726725247036) (lf 1876149)) (node (lf 12684992683) (lf 48384350765126) (lf 117657408552976) (lf 12684992683)) (node (lf 31339772796951) (lf 958565) (lf 117659421818926) (lf 31339772796951))) (node (node (lf 99516071190675) (lf 1630279) (lf 132506990543024) (lf 99516071190675)) (node (lf 127005875364007) (lf 5302206534) (lf 3227941) (lf 127005875364007)) (node (lf 1450033) (lf 5973286937) (lf 117657945423896) (lf 1450033)) (node (lf 66524279136297) (lf 1908841) (lf 131953610063926) (lf 66524279136297)))) (node (node (node (lf 4764917767) (lf 33539064487963) (lf 1925227) (lf 117661569302606)) (node (lf 414364153013288980) (lf 5436416071) (lf 2039929) (lf 414364153013288980)) (node (lf 15637881001) (lf 1728595) (lf 3162439) (lf 15637881001)) (node (lf 32439284424723) (lf 761941) (lf 136349911810076) (lf 32439284424723))) (node (node (lf 918828891648401546) (lf 68723570860061) (lf 68726792478765) (lf 15436914790)) (node (lf 1466531) (lf 5302231115) (lf 1121530463204868280) (lf 1466531)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 3342709) (lf 8633859947400709554314)) (node (lf 7852236853) (lf 6174736464) (lf 15704342563) (lf 7852236853))) (node (node (lf 1450129) (lf 458800) (lf 62129722695729) (lf 136355548954736)) (node (lf 56628003282983) (lf 7315628109) (lf 1139544861982818492) (lf 56628003282983)) (node (lf 15906349229) (lf 118761685926086) (lf 128652524994576) (lf 15906349229)) (node (lf 30790016876566) (lf 2007269) (lf 128654538260526) (lf 30790016876566))) (node (node (lf 954862087519273109) (lf 56630687948871) (lf 7852417075) (lf 954862087519273109)) (node (lf 8486285992611741450374) (lf 5436465229) (lf 3162407) (lf 8486285992611741450374)) (node (lf 7583703087) (lf 119311441764505) (lf 131951596797976) (lf 7583703087)) (node (lf 3825541145) (lf 66527500755017) (lf 113262180548666) (lf 3825541145))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614297269) (lf 108807751488355205353373736) (lf 128655343566906)) (node (lf 47832446984199) (lf 98531217821732469624815622) (lf 2007157) (lf 47832446984199)) (node (lf 3825541159) (lf 7583965261) (lf 3211569) (lf 3825541159)) (node (lf 7583703057) (lf 136903761928345) (lf 95667980976156) (lf 7583703057))) (node (node (lf 9740205152083657170950) (lf 32989308600346) (lf 59380809351210) (lf 131955220676686)) (node (lf 1286289) (lf 7047159881) (lf 66528238960728) (lf 1286289)) (node (lf 58827831877675) (lf 118211795902611) (lf 3162467) (lf 58827831877675)) (node (lf 100617462112403) (lf 8389369933) (lf 12215148598) (lf 100617462112403))) (node (node (lf 1433745) (lf 8389107741) (lf 110016824881924623227781164) (lf 16643981413)) (node (lf 1417379) (lf 7181262859) (lf 16913350842) (lf 1417379)) (node (lf 3020251149) (lf 14564368533) (lf 85771570872336) (lf 3020251149)) (node (lf 12416622741) (lf 7181492323) (lf 16644333688) (lf 12416622741))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 62129655382064) (lf 3422740499)) (node (lf 56628540137479) (lf 15906513101) (lf 3350935) (lf 56628540137479)) (node (lf 3221610534) (lf 5973401685) (lf 10200834072) (lf 3221610534)) (node (lf 12349530278) (lf 57181517430822) (lf 12214362166) (lf 12349530278)))) (node (node (node (lf 1204363) (lf 136901614280857) (lf 136904835915977) (lf 13825065027)) (node (lf 14563877013) (lf 127008023109831) (lf 8389566517) (lf 14563877013)) (node (lf 7046897705) (lf 7583965201) (lf 3350935) (lf 7046897705)) (node (lf 132503030849681) (lf 6241738779) (lf 113260167282716) (lf 132503030849681))) (node (node (lf 5033385995) (lf 103366643826858) (lf 130307900334251) (lf 15369683030)) (node (lf 1335331) (lf 15638012103) (lf 136905641238745) (lf 1335331)) (node (lf 58827831861259) (lf 5973385299) (lf 3342697) (lf 58827831861259)) (node (lf 837768498751226002) (lf 8389369933) (lf 13825761358) (lf 837768498751226002))) (node (node (lf 1695883) (lf 139100906021021) (lf 139104127639757) (lf 128658296356966)) (node (lf 1876137) (lf 1679437) (lf 68727262249052) (lf 1876137)) (node (lf 7315267629) (lf 1761367) (lf 102264245534736) (lf 7315267629)) (node (lf 9002857885867424759956) (lf 827491) (lf 102266258800686) (lf 9002857885867424759956))) (node (node (lf 14161191059) (lf 1745101) (lf 132506789224625) (lf 14161191059)) (node (lf 127005338443943) (lf 43985767317574) (lf 3293463) (lf 127005338443943)) (node (lf 11879702695) (lf 8120901717) (lf 102264782405656) (lf 11879702695)) (node (lf 3825655849) (lf 127558852821158) (lf 15369420854) (lf 3825655849)))) (node (node (node (lf 2617319431) (lf 1116994424494424216) (lf 8855486620552901755048) (lf 16107044931)) (node (lf 3959644179) (lf 1035941177416278150) (lf 136905641074869) (lf 3959644179)) (node (lf 15637749927) (lf 132505178579089) (lf 3260741) (lf 15637749927)) (node (lf 1466419) (lf 6174621722) (lf 126454307012636) (lf 1466419))) (node (node (lf 1663115) (lf 4094124061) (lf 68727060930667) (lf 136353804124246)) (node (lf 811043) (lf 15638143177) (lf 136905574121688) (lf 811043)) (node (lf 129204361732267) (lf 5973385237) (lf 3285391) (lf 129204361732267)) (node (lf 4094107701) (lf 139103053652125) (lf 1876131) (lf 4094107701))) (node (node (lf 927837190414745734) (lf 4026990640) (lf 139104127393965) (lf 131957099724906)) (node (lf 1026919682631073954) (lf 6241787981) (lf 16980549869) (lf 1026919682631073954)) (node (lf 15906218155) (lf 48384350765078) (lf 9664503824) (lf 15906218155)) (node (lf 31339772698647) (lf 1876195) (lf 11677769774) (lf 31339772698647))) (node (node (lf 99516339626131) (lf 56630151028807) (lf 132506722107568) (lf 99516339626131)) (node (lf 127005338427527) (lf 14027448519) (lf 3260709) (lf 127005338427527)) (node (lf 3288719405) (lf 8120901657) (lf 10201374744) (lf 3288719405)) (node (lf 66524279136281) (lf 66528037642343) (lf 136351656640566) (lf 66524279136281)))) (node (node (node (lf 4765048839) (lf 33539064422427) (lf 59930565173323) (lf 13825253454)) (node (lf 414364153013288972) (lf 5973286983) (lf 66528306077785) (lf 414364153013288972)) (node (lf 15637749897) (lf 5839167571) (lf 3211591) (lf 15637749897)) (node (lf 3959873587) (lf 761933) (lf 138548935098396) (lf 3959873587))) (node (node (lf 1187979) (lf 4094074909) (lf 68727060930637) (lf 15704342629)) (node (lf 1859747) (lf 7181279307) (lf 136904768684216) (lf 1859747)) (node (lf 8633913990596238000266) (lf 16443416787) (lf 3252619) (lf 8633913990596238000266)) (node (lf 12416622771) (lf 753752) (lf 15704809578) (lf 12416622771))) (node (node (lf 1712273) (lf 581699) (lf 62129722499121) (lf 138554572243056)) (node (lf 56628540153895) (lf 14832738507) (lf 3162371) (lf 56628540153895)) (node (lf 1433647) (lf 14497276114) (lf 131951059927056) (lf 1433647)) (node (lf 30239925518358) (lf 1892455) (lf 131953073193006) (lf 30239925518358))) (node (node (lf 30238247673875) (lf 56630151012359) (lf 7785431122) (lf 30238247673875)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 3211559) (lf 8486322021408760414342)) (node (lf 3288702993) (lf 136903762043081) (lf 136349643374616) (lf 3288702993)) (node (lf 8120639529) (lf 66527500754985) (lf 117660227125306) (lf 8120639529))))) (node (node (node (node (lf 1138823) (lf 101717107875993) (lf 136905372803303) (lf 131953878499386)) (node (lf 10256632912558071889926) (lf 118211393167559) (lf 8389599349) (lf 10256632912558071889926)) (node (lf 7046766631) (lf 5436448785) (lf 3326259) (lf 7046766631)) (node (lf 91882494582086001678942224) (lf 977398781112287384) (lf 100066027552796) (lf 91882494582086001678942224))) (node (node (lf 900812294115631238) (lf 32438948806682) (lf 59380809154602) (lf 136353267253326)) (node (lf 1253521) (lf 5973286921) (lf 66528238960696) (lf 1253521)) (node (lf 32438747488267) (lf 14363033811) (lf 3342691) (lf 32438747488267)) (node (lf 102816485367955) (lf 8389369885) (lf 12482723875) (lf 102816485367955))) (node (node (lf 1695889) (lf 95509714816837451367415836) (lf 139104396091627) (lf 16644874360)) (node (lf 1482915) (lf 99740291179273090748661770) (lf 2072701) (lf 1482915)) (node (lf 7315234859) (lf 16443482325) (lf 10939924496) (lf 7315234859)) (node (lf 16443187381) (lf 106993846205060452603936802) (lf 16912449571) (lf 16443187381))) (node (node (lf 5570224147) (lf 1679561) (lf 62129386946608) (lf 5570224147)) (node (lf 88858040197222780681601030) (lf 15906611405) (lf 3293449) (lf 88858040197222780681601030)) (node (lf 3154460710) (lf 5973401673) (lf 10939990040) (lf 3154460710)) (node (lf 12282380454) (lf 56631426072614) (lf 113261912113206) (lf 12282380454)))) (node (node (node (lf 1335435) (lf 136901614182553) (lf 136904835915945) (lf 14362001475)) (node (lf 14564139161) (lf 118211393151111) (lf 112434676557187076642734132) (lf 14564139161)) (node (lf 11879653543) (lf 132505178595533) (lf 3178821) (lf 11879653543)) (node (lf 132503030833297) (lf 5570650139) (lf 117658213859356) (lf 132503030833297))) (node (node (lf 5033517067) (lf 1548349) (lf 15906726059) (lf 126458199326806)) (node (lf 319523) (lf 14564335817) (lf 136905641238713) (lf 319523)) (node (lf 90067113590792198824411146) (lf 6241820755) (lf 3244397) (lf 90067113590792198824411146)) (node (lf 1482805) (lf 6241755165) (lf 14362001443) (lf 1482805))) (node (node (lf 1433735) (lf 139100905971869) (lf 139104396091597) (lf 131956831289446)) (node (lf 1482925) (lf 5436448843) (lf 68727262249020) (lf 1482925)) (node (lf 7315365933) (lf 48934106587159) (lf 9664225296) (lf 7315365933)) (node (lf 1499191) (lf 860261) (lf 11677491246) (lf 1499191))) (node (node (lf 14161436819) (lf 1876181) (lf 132506990739664) (lf 14161436819)) (node (lf 127005875314855) (lf 5369356362) (lf 3178789) (lf 127005875314855)) (node (lf 11745452199) (lf 5973385241) (lf 10201096216) (lf 11745452199)) (node (lf 3825655833) (lf 127558852591782) (lf 126456051843126) (lf 3825655833)))) (node (node (node (lf 4764803079) (lf 1531963) (lf 9150634525732254580904) (lf 16643981379)) (node (lf 3959644171) (lf 1035945575462789254) (lf 1117027413064843444) (lf 3959644171)) (node (lf 12416589993) (lf 132505178546321) (lf 3293509) (lf 12416589993)) (node (lf 3691421747) (lf 5503533082) (lf 128653330300956) (lf 3691421747))) (node (node (lf 112710479126669) (lf 8389107771) (lf 62129722712109) (lf 138552827412566)) (node (lf 1368227) (lf 15638012041) (lf 136905574121656) (lf 1368227)) (node (lf 102816082649227) (lf 7852499029) (lf 3277173) (lf 102816082649227)) (node (lf 3825639445) (lf 138553297895628) (lf 15435874339) (lf 3825639445))) (node (node (lf 43983686475788) (lf 491576) (lf 9298226494919463764140) (lf 136355146301546)) (node (lf 1368103) (lf 7315529805) (lf 16980484317) (lf 1368103)) (node (lf 12685025453) (lf 48384350666774) (lf 15369109520) (lf 12685025453)) (node (lf 30790016974886) (lf 1908965) (lf 15369355310) (lf 30790016974886))) (node (node (lf 117108525670547) (lf 43435608825863) (lf 1085497268139327664) (lf 117108525670547)) (node (lf 127005875298439) (lf 114363102478534) (lf 3309861) (lf 127005875298439)) (node (lf 3288719401) (lf 103972048106303450790821912) (lf 126454038577176) (lf 3288719401)) (node (lf 3825639449) (lf 62129454243913) (lf 138550679928886) (lf 3825639449)))) (node (node (node (lf 1368199) (lf 32439015923739) (lf 59930565173291) (lf 15369617486)) (node (lf 12684861589) (lf 7047028807) (lf 66528306077753) (lf 12684861589)) (node (lf 1400875) (lf 696403) (lf 3162443) (lf 1400875)) (node (lf 3691405331) (lf 1024093) (lf 11677319203) (lf 3691405331))) (node (node (lf 11745239179) (lf 8389107765) (lf 68727060930605) (lf 15705350250)) (node (lf 368681) (lf 7181295691) (lf 2072811) (lf 368681)) (node (lf 1417261) (lf 14295916693) (lf 3187075) (lf 1417261)) (node (lf 12685058227) (lf 753744) (lf 16107044899) (lf 12685058227))) (node (node (lf 14026940557) (lf 614467) (lf 62129454063665) (lf 138555109113976)) (node (lf 30239724199943) (lf 15906480331) (lf 3187075) (lf 30239724199943)) (node (lf 26941189349415) (lf 14497276102) (lf 136349106503696) (lf 26941189349415)) (node (lf 101717107957927) (lf 57731273482311) (lf 136351119769646) (lf 101717107957927))) (node (node (lf 30238247673863) (lf 56630687883271) (lf 7785431090) (lf 30238247673863)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 3162411) (lf 8486322024707295297670)) (node (lf 7583703085) (lf 119311441666201) (lf 138548666662936) (lf 7583703085)) (node (lf 8120639513) (lf 66528037642281) (lf 12483076154) (lf 8120639513))))) (node (node (node (node (lf 1204359) (lf 136901614297257) (lf 132506789404873) (lf 136351925076026)) (node (lf 10256777027746147745798) (lf 127007486189767) (lf 8121131093) (lf 10256777027746147745798)) (node (lf 3825606697) (lf 7583965257) (lf 3326265) (lf 3825606697)) (node (lf 132503030849709) (lf 1117012018828214424) (lf 102265050841116) (lf 132503030849709))) (node (node (lf 2885787659) (lf 12685107379) (lf 58830449360938) (lf 138552290541646)) (node (lf 10537345169) (lf 14027399367) (lf 66528238829624) (lf 10537345169)) (node (lf 58827831894059) (lf 14228807826) (lf 3211625) (lf 58827831894059)) (node (lf 102816619585683) (lf 8389369941) (lf 12483584058) (lf 102816619585683))) (node (node (lf 13892968593) (lf 103916399665309) (lf 132507057873101) (lf 16912449637)) (node (lf 1417385) (lf 129206509478091) (lf 68727329366109) (lf 1417385)) (node (lf 4094042157) (lf 16443416725) (lf 95667175669776) (lf 4094042157)) (node (lf 12685058197) (lf 126459139874978) (lf 16912769148) (lf 12685058197))) (node (node (lf 3422773267) (lf 1745097) (lf 132507057856721) (lf 3422773267)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 3326217) (lf 88859811084653856798556166)) (node (lf 97318524510375) (lf 8120901719) (lf 95667712540696) (lf 97318524510375)) (node (lf 1515577) (lf 128108608413863) (lf 117659958689846) (lf 1515577)))) (node (node (node (lf 1335443) (lf 833265998702641304) (lf 136905372803273) (lf 15435874371)) (node (lf 972878684850651272) (lf 127008023044231) (lf 139104933028053) (lf 972878684850651272)) (node (lf 12416524455) (lf 132505178595529) (lf 3195205) (lf 12416524455)) (node (lf 132503030800529) (lf 6174687306) (lf 10469810204) (lf 132503030800529))) (node (node (lf 1155211) (lf 4094124085) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 352291) (lf 15638077641) (lf 136905641107641) (lf 352291)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 3309933) (lf 90068884478223274941366282)) (node (lf 3825639475) (lf 8389369885) (lf 14362632278) (lf 3825639475))) (node (node (lf 1695879) (lf 139100905906333) (lf 139104396091565) (lf 136354877866086)) (node (lf 1876141) (lf 6241755211) (lf 68727262117948) (lf 1876141)) (node (lf 11879686315) (lf 47834326425623) (lf 113259361976336) (lf 11879686315)) (node (lf 31339772796967) (lf 893029) (lf 113261375242286) (lf 31339772796967))) (node (node (lf 115460667506835) (lf 125358554317000) (lf 132506990739632) (lf 115460667506835)) (node (lf 100617059360903) (lf 5369356358) (lf 3195173) (lf 100617059360903)) (node (lf 96768768688294) (lf 8120901705) (lf 113259898847256) (lf 96768768688294)) (node (lf 8120639543) (lf 127008761233574) (lf 128655075131446) (lf 8120639543)))) (node (node (node (lf 2617434119) (lf 33539064487979) (lf 9150666052578913616040) (lf 16912449603)) (node (lf 1286173) (lf 1646665) (lf 1135041811574325428) (lf 1286173)) (node (lf 15637815465) (lf 941365585509941392) (lf 3342661) (lf 15637815465)) (node (lf 3959857203) (lf 1810525) (lf 131951865233436) (lf 3959857203))) (node (node (lf 112711552966797) (lf 68723570860085) (lf 68726792478797) (lf 15435874405)) (node (lf 1400995) (lf 1663051) (lf 136905573990584) (lf 1400995)) (node (lf 129205167055019) (lf 14564368595) (lf 3309941) (lf 129205167055019)) (node (lf 7852204085) (lf 121510263619740) (lf 15436374118) (lf 7852204085))) (node (node (lf 43983686475784) (lf 491568) (lf 1974385) (lf 138554169589866)) (node (lf 30239724216359) (lf 5436448781) (lf 16980484285) (lf 30239724216359)) (node (lf 15906250925) (lf 47834259308566) (lf 126453501706256) (lf 15906250925)) (node (lf 30790016974870) (lf 1941733) (lf 126455514972206) (lf 30790016974870))) (node (node (lf 954862087250813074) (lf 56630687899719) (lf 7852548179) (lf 954862087250813074)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3326245) (lf 6715398561535624495238)) (node (lf 3288719377) (lf 136903762043093) (lf 128653061865496) (lf 3288719377)) (node (lf 8120639541) (lf 62129454243881) (lf 12482797626) (lf 8120639541)))) (node (node (node (lf 1630343) (lf 32989308665898) (lf 59930564976683) (lf 126457662455886)) (node (lf 990895282651824268) (lf 5973352521) (lf 66528305946681) (lf 990895282651824268)) (node (lf 32438747504683) (lf 712787) (lf 3211609) (lf 32438747504683)) (node (lf 3959840787) (lf 761885) (lf 11678277678) (lf 3959840787))) (node (node (lf 13892722827) (lf 4094009373) (lf 110016382146554406048989228) (lf 16107044965)) (node (lf 10773348927599370633250) (lf 5302214667) (lf 2072763) (lf 10773348927599370633250)) (node (lf 3288703019) (lf 14832836821) (lf 3219847) (lf 3288703019)) (node (lf 16443154611) (lf 720976) (lf 16107462768) (lf 16443154611))) (node (node (lf 1204243) (lf 680003) (lf 62129655578704) (lf 1204243)) (node (lf 56628540203047) (lf 13758980237) (lf 3293443) (lf 56628540203047)) (node (lf 26391433527334) (lf 14430126278) (lf 138548129792016) (lf 26391433527334)) (node (lf 101167352135846) (lf 57181517660230) (lf 138550143057966) (lf 101167352135846))) (node (node (lf 47832447000599) (lf 98530627489893313900199942) (lf 7785300018) (lf 47832447000599)) (node (lf 1384489) (lf 5436465169) (lf 3244331) (lf 1384489)) (node (lf 3288670225) (lf 136903762043033) (lf 10469269532) (lf 3288670225)) (node (lf 94300641405253634983526424) (lf 108807456308923179341512744) (lf 15369453626) (lf 94300641405253634983526424))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a32fc3cf0881 0xbaa330c18302f2 0x9841ef466385fa 0x2cc1f0466584b6) (w 0xab41374667815a 0x19ae1b985748cd3 0x19b632c83730af1 0x9ba335c66b0c9d)) (q (w 0xfcc251437d86fa 0x193418585568cdf 0x19ce08781e08ce3 0x105a33ac1e703c1) (w 0x14ec29646778226 0x110613184410a22 0x962296c0df02bd 0xe7c2cb467982f2))) (q (q (w 0x19f611985968cf7 0x58233fc30b077d 0xd9c1df4681824e 0xefc25084648d07) (w 0x7bc0ea468584b2 0xaac1f384148d0f 0x11cc171846e8d13 0xa9c156835c8d17)) (q (w 0xa4c186826e8d1b 0x1114236468f854e 0x1a4e202846e8d23 0x12ea34ac0f107d5) (w 0x14430c469786fe 0x1a6e2d780108d33 0x1a762e480510bc9 0x4234fc5c70021)))) (q (q (q (w 0x138c28b45a78b4e 0xbd2350c4f704c6 0xde41be46a38516 0x9bc2d9801086fb) (w 0x168e2d180108b67 0x1a962f381ef0c65 0x17ca353c0f103c9 0x12da354c5e706ce)) (q (w 0x16bc06946ab86fe 0x143413145af8c56 0x19242e380d28d5b 0x2fc27184f68b8f) (w 0x98c0da851709c7 0x2d405c81e4836b 0x19260cd822089ef 0x1abe31884050c59))) (q (q (w 0x1ac6075840907d9 0x1ace11a82330b35 0x164a35ac24304ad 0x195a35bc6010466) (w 0xf8a35cc5950486 0x167c00846bb87e6 0x13de27b80108b3f 0x11ca2d5c5ab0021)) (q (w 0x93c04f46bd8d1e 0xc8c1ad46bf8766 0x3e21bcc3790d83 0xabc20a40f9816a) (w 0x12d2361c47108de 0x782362c3d507b2 0xacc23946c7834e 0xd9c2ee46c9855a))))) (q (q (q (q (w 0x5dc12c46cb8ba2 0x1b3e24284ce8d9b 0x1152368c1150321 0x14f426d46d387ae) (w 0x2fc00184ed0dab 0x1b6609081290daf 0x195236dc12702c9 0x136c00146dd83de)) (q (w 0x121423f44db89ba 0x1b7e0cd81d689bb 0x1b860f681ef0af5 0x1b8e30381270bb9) (w 0xf1a372c30f04dd 0x9621e3c0bb07a6 0x66c24046e783de 0x1bae1a084948dd3))) (q (q (w 0x11b2376c3110151 0x5c423946ef8862 0x147629e851c8de3 0x167a379c4850c4d) (w 0x156a37ac04f00a2 0x5e437bc5db02ee 0x198437b46f982b6 0x1bee21984d08def)) (q (w 0xd6c37ec2a90525 0x10cc23146ff86be 0x19ce33980f88e03 0x1052381c33f04dd) (w 0x1c162368471022e 0x84a383c19303c9 0x71424b4709818e 0x104a385c4b30976)))) (q (q (q (w 0x1c3625984b70232 0x42339c67303c9 0x1b5428645658aca 0x42286c2630006) (w 0xf6438540c18182 0xcdc19346d58966 0x1c461af835d0e1f 0x1a8405f4713803e)) (q (w 0x1c56048858c8d43 0x1c5e2e481ed0acd 0x1c662598119096d 0x1c6e1af82a906b5) (w 0xe3a38ec485094d 0xafc286471f873a 0xa9c1f642b98572 0x90c12a42bf855e))) (q (q (w 0x1156172845487db 0x1c86213821d0901 0x11ca391c4330841 0xfc42394725880a) (w 0x96425481710e4f 0x55c22a472983fa 0x9ba22ac47308da 0x1cae364846f08a2)) (q (w 0xe4a396c28b06bd 0xbf422f472f873a 0x3b420483ea8e63 0x1cd617d83be8e67) (w 0xeea39bc10d01f1 0xe741dd4739875e 0x145e28b82628e77 0x176c39ec3f307bd)))))) (q (q (q (q (q (w 0x1d0623384b28e7f 0x8823a1c01f05e9 0x1d0c14a47458472 0x4540f1474785ea) (w 0xfac08784ba8e93 0x3b41f5474b881a 0x1444131474d881a 0xfac01082908a23)) (q (w 0x19dc1f7474f87d2 0x1014259467787d2 0x1d4e16387468ea3 0x133a3aac1130825) (w 0x145413147578906 0x1d660a584408a2b 0xf7c1f281050805 0x1d7633785da8eb7))) (q (q (w 0x27a39fc73f0bad 0x1d742eb475f8072 0x1d8613c82ea8ebb 0x128a3b1c2790cc5) (w 0xa2c1ac476587e2 0x1da6202846c8ecf 0xbba3b5c1fd04a9 0x7b412c476d84e2)) (q (w 0x6ae05c81aa8edf 0x3f207bc0b501ed 0xf6424a40fd816a 0x125e1ec8496892b) (w 0x6a21e4c0bb0791 0x2dc09d41a98172 0x4e605b81388277 0x1a2207dc0b501f5)))) (q (q (q (w 0xf54209468987aa 0x105e1ea84168827 0x1bd220ac3d50829 0xf6437546f58096) (w 0x4be057812e8dd7 0xa0a1ffc3cd07fd 0x974162428384b6 0x10061e68400858b)) (q (w 0x1232201c3cd0805 0x2c40d0448d87a2 0x39605680e48343 0x10fa221c3cf0885) (w 0x2bc096443f879e 0x39e05680e6825b 0x9fa140c25b0501 0x2cc1e2427f84b6))) (q (q (w 0xde01b86be878b 0xae235fc0af0db1 0x137c00142b984ba 0xe270800289bf) (w 0x2fa270c4ed017d 0x13c405f44ed89de 0x13c627980be89df 0x98a05fc4f5017d)) (q (w 0x144c13144f38a1e 0x13d629e852284c7 0x13a2287c53d0a31 0x14f427c44e98a7a) (w 0x13f629e84fc89f3 0x13ca276c53f09d9 0x14ec27744f38a7e 0x144629d851089df))))) (q (q (q (q (w 0x98a278c53309e1 0x148427242638a66 0x13ae29084ea89cb 0x145226fc52109bd) (w 0x142c27345138a42 0x1416285850489cf 0xa283c50b0a0d 0x2d400840038a16)) (q (w 0x3160628010816b 0x4205dc0bb0021 0x2dc00840ab8156 0x2e605c8010816f) (w 0x42061c0c30021 0x16dc008450b8b62 0x14662df80108a2b 0x42290c5810021))) (q (q (w 0x16ec00845238b86 0x462a280108a67 0x34a004c00901a5 0x3c069400d801a) (w 0xf2c13083c4801f 0xf161e983c881a7 0x1d821e4c1130d11 0x2443a2453b857a)) (q (w 0x133412884a48a7b 0x2405c453f88c2 0x8cc12a4545801a 0x16c614f86a08b03) (w 0x16de1fc83fb0d41 0x1c122ddc0070ce5 0xcc16445bf889a 0x1b4a2e1c2f50067)))) (q (q (q (w 0x1a26236847302ae 0x134236cc24109c5 0x138a3a2c239074a 0x5c412c47618212) (w 0x167a3b9c4710ee3 0x167e006800f0012 0x95a3bac1930ce9 0x1014239877782e2)) (q (w 0x1dee13d82ee8ef3 0x132a3bec27105d5 0x1dfe1c7847b0836 0xe423c0c0330e8d) (w 0x8e4267853d08f2 0x1fc1a944798122 0x1e0e241847a8a7b 0x14ba3c2c5130a51))) (q (q (w 0x10fe0a6843f0a26 0x1e1e276852707fd 0x1a823c4c025011d 0x117a21dc43d0876) (w 0x10143a7443d8866 0x1e3618c835a8f17 0x16ea3c7c23504ad 0xaf41c745bb80da)) (q (w 0x13cc28d82828f23 0x10840a284428507 0x17542cf4793884e 0xffe08583fe8b3f) (w 0x9ba3cac78d08f5 0x14c21d8c3b10766 0x6342cf479789c6 0x1c8639083948f33))))))) (q (q (q (q (q (q (w 0x1a123cdc4330995 0x160c2b380a70cc2 0xef41df839f06e6 0x1e7e18c83588f3b) (w 0x40405f47a184e2 0x177417e879c8f47 0xbfc05285468f3b 0x101c1f447a5877a)) (q (w 0x159a3d3c289080f 0xeec2ee83730f4a 0xe7c05085828f4b 0x17741b985670f53) (w 0x1ca42b347ab8f4a 0xbdc17f8547014e 0xe7c2c185dd077e 0x1eac3ce85db0f4a))) (q (q (w 0x1e9614483e88f3b 0x1eae15582a708d9 0x1eb623882af08dd 0x1ebe16982cf05d5) (w 0x149c25183ff094d 0xb643ac43ff89e6 0x149e1f9845f08ca 0x1d6616c82cf0841)) (q (w 0x1e6a3d8c4e30a55 0xaac1f547b3890a 0xa3c1ae47b587de 0xab415986908f6f) (w 0xe4410c84ce8d23 0x9e41a8421988fe 0x1eee18c847e8f73 0xef23dec1e704a9)))) (q (q (q (w 0x1de63bc87bf85ee 0x4be27784ff025d 0x3da277c7850801 0x1e161f583e90042) (w 0x7940f181bb0355 0xd723e1c0f50f83 0x12da144c28906f6 0x9541dd81e706c2)) (q (w 0x1f1e0f382588f8b 0xc5a3e4c76d06b9 0x11bc23681150f32 0x1f2e207826e8f33) (w 0x1f361bd837704dd 0x1e923e7c40b07d1 0xaa43a747a58816 0xe0413747d187d2))) (q (q (w 0xd1438543818706 0x19a21a2c4050ea2 0x1c2a1c1c33f05c2 0x952334c267081e) (w 0x42427747d3846a 0x117c23182a309df 0xd741f381e28fab 0x80c25a47d78976)) (q (w 0xcb428b47d98922 0x99c157870a865b 0x138427e812c855f 0x1f6e1e1847a89fb) (w 0x198a3eec2fd0779 0xc641c6835904e2 0x1f860d381e48fbf 0x167a3f1c1c9092d))))) (q (q (q (q (w 0xe741de47e58e96 0xbfc05185468fcf 0xe7423c85830fce 0x12f426085cb0bbe) (w 0x1fae10384ba8fd3 0x104423781150975 0x53c0c847ed888a 0x176c17e843c8fdf)) (q (w 0x10dc28647f18bb2 0x108413d82730052 0x175c1e183df084e 0xc8439787f1080a) (w 0x17342e98791063a 0x176415e879d0b3a 0x176a3f8c3f1073a 0x132c21884330f32))) (q (q (w 0x99c13584830926 0x175438584b30976 0xe742ec879d05d2 0x124e3f485df0fe2) (w 0x1e66126824f0b3d 0x176c3f8c2fd05d9 0xaf43ce84050fe7 0xa3fac7e90bb2)) (q (w 0x172c390812b0642 0xe6c1cc84bf0a2e 0x109c2ce85cd0ba6 0x1fdc3cf87908fef) (w 0x9e413d82730ba2 0x175c1e183df04e2 0x1fa42ec82bd0fea 0xe3a3fcc3f10926)))) (q (q (q (w 0x1f923efc3930fbe 0xa7427747e5889e 0xbf4331846308be 0x174c21887e50bb6) (w 0x13be1ed84990b9a 0x11b41f482f70ef9 0x124427787f30efb 0x1f961cc839b0966)) (q (w 0x79c23e821704a9 0x172c25984bb0906 0x175c1e18427097e 0x176415e83c50fca) (w 0x1fe43ce84930fd2 0x1df63be85da8fcb 0x9bc16584ef0fbe 0xc7c18e85d10f4a))) (q (q (w 0xaf41e285d50f22 0x123c3f287e90bb2 0x1e743fc84b30922 0x12fc2e544ef8926) (w 0x12cc241847d043a 0x175c1e18393084e 0x124c3fc87e509de 0x1fa42ec82bd0f3a)) (q (w 0x13be1b0873a8927 0x12f42ef47a58926 0x198c229877c8fbf 0xfa43a682710b3e) (w 0x1e742ea87cd0fb2 0x1fd43d285df0926 0x1df617e83be88a7 0x1fd424982e90fa1)))))) (q (q (q (q (q (w 0x11ca3cec7e9078a 0xbac2ed87e585ee 0x1e14138810d0cc6 0x1e7422983e907d6) (w 0x114e3fa87e9078a 0x114c15e84bd0bb1 0x1ee2229c7a50bbe 0xd841dd4663863e)) (q (w 0x1fda249c4930f3b 0xf0c15e827b04e6 0x1e942ef849305e2 0x175c3f485d9057a) (w 0x1d2c3c2445388a6 0x11440c684748927 0x1ee611a87788f4b 0xefa3f4c209096d))) (q (q (w 0x8242b387f386d2 0x132c17b86ee8feb 0x10ea377c39d0772 0x111c137443b87ee) (w 0x1fee14583e88ff3 0x1ff617a82a90e8d 0x9c42eb83c307bd 0x200617a86a30fff)) (q (w 0xc643b387ff06b1 0x200415b871f06b3 0x79438b87d28fff 0x1bd41ad806d0142) (w 0x9c42eb83e301aa 0x114c2e782f50d46 0xadc3c6871e8e2f 0x11e623c85830e2e)))) (q (q (q (w 0x176438bc4c10b96 0xfc422985cf0ffe 0x61427685028fff 0xa36146835c830b) (w 0x10ea281c7ff0bbd 0x172c38b82370546 0x17342e984c10e76 0x176c21985d90b3a)) (q (w 0x1d9c2eb832908da 0x1c2c19d84530b9e 0x132c21884cf0baa 0x177c28184b30906) (w 0xadc1ac838e846f 0x4f427143599002 0xfd410385170b3e 0x65c0cd85db0b92))) (q (q (w 0x12fc26985cb08da 0xfc42ce85cd0ba6 0x41418e82cb0922 0xf9423d847d04de) (w 0xd741e18271050a 0x1fec241848f0bae 0xd641f884b30976 0x175425e85d9078a)) (q (w 0x1efc11b84530b9e 0x147416241058f3a 0xb341de42378d5a 0x17342e98419046e) (w 0x101407c42c58056 0x12ec0f1843b8822 0x172418582090bb6 0x136c02280830a8e))))) (q (q (q (q (w 0x9c41de835700c2 0x16742e682f50e86 0x176a269c4530b9e 0x140e1f88405087a) (w 0x140c25d87f50925 0xfc413e83de8927 0x120c03384b309b6 0x19e1e1847b0902)) (q (w 0x11ec24081b10919 0xc3c247826e8363 0x1f542ed830d0ea2 0x124c2ef81b10836) (w 0x134c17b80670bae 0xaec35682630a6a 0x175416285d9078a 0x173c2ce85cd0ba6))) (q (q (w 0xd8c1b2849908a6 0xadc1dd83690ace 0xc7c1c783910056 0x19e3ce81050ba2) (w 0xd72082c3690a79 0x17441ef827d84e2 0xd4400c82808577 0x12143ef428186a6)) (q (w 0x106e145835c858b 0x106c249c6cb0775 0x114c2e780670f3a 0xd84162875c89a7) (w 0x172c23c85de858b 0x124c3df84c1097a 0x134c2eb83f3058a 0xb1603385dd0bb6)))) (q (q (q (w 0x177c24287650ddd 0x11e62ee8361097a 0x13042e5878d0431 0x11e425e85df090a) (w 0x19c16284930bba 0xb161b0835c8433 0xd6423cc49b0f29 0x114c2e783bb06c2)) (q (w 0xd662ee85d70786 0xee41b084790575 0xf0c1a5835905ee 0x176424985dd0bae) (w 0xd66279851a8577 0x19c10c84d30575 0x86613383b680cf 0xaee0be818109c5))) (q (q (w 0xede1fd80db07c1 0x11b21dcc01d01ed 0x101435183fb85ba 0xb1c17a4479861a) (w 0x134e18686e48927 0x11ca281c2650ea5 0xcc351451b822a 0xfee1fd86888067)) (q (w 0xb1228ec5130a6d 0xa841ef453d8516 0x128c15083fe8d13 0x4ac21343ff877e) (w 0x19c1ce85de8d97 0x19fc02285468bbf 0x151e2ed84530b9e 0x1b9620d870f0e59)))))))) (q (q (q (q (q (q (q (w 0xb7c04f806b06bd 0xa2c35180330dca 0xcec1a087668ddf 0xc34233826f09b2) (w 0x1e9c08987990dde 0x12f41e283ef07d2 0x177c1cb85d50a8e 0xa2c033839f0b06)) (q (w 0x119e2e884530b9e 0xa377c2f7077d 0xf7c29883210036 0x110c390812b07c2) (w 0x11b40a285cb07e2 0x11342108427097e 0x173417a85c3056e 0x115c1cd84c50b3a))) (q (q (w 0x1ba2e5c5d90786 0x120419180750326 0x108413783890dea 0xfc42368431089a) (w 0x172c138828507be 0x17641e183bf05ee 0x119c2eb8547097a 0xe7c2c185d10baa)) (q (w 0x114c2e780670bbe 0x12cc241879480eb 0x1cfc1ef85dd07e2 0xa162eb83c306c2) (w 0xf841f9879f0361 0x143c29b827f0036 0x9c414d86ad0a26 0x17342e985db050a)))) (q (q (q (w 0xe641cd85df098a 0xd8422985d100ce 0x1e4a142c5d70786 0x1d6c24d847b0712) (w 0xa8c28985290a5e 0x115c162827107be 0x14f42eb83c3050a 0x174403a84bd0bb2)) (q (w 0x114c2e785cd0ba6 0xe641cd85df098a 0xacc33b407580ce 0x143c140428587d2) (w 0xc1c1df42c58d5a 0x14f6138835088cf 0xb122a3c4bd0bbd 0x174c2ed83bf060e))) (q (q (w 0xfa2162c4530b9a 0xffa2e5c4050a7a 0x11343cc84d90906 0x174c1f485c30812) (w 0x115c1ed83c50b9a 0x160c1cb853d0bba 0xf6c16285cb073e 0xf14033839b0732)) (q (w 0x177c03a831f0a8e 0xb1637784530b9e 0x145c3fb82c30005 0x120400c827700c6) (w 0x175c1e1835306a2 0x174c2a385d9058a 0xe6c2ef859d0b9a 0x1d418f80670732))))) (q (q (q (q (w 0x103410684ba8007 0x159c3d4806684ef 0xe03a800306d2 0x3da033c2870f9d) (w 0x14740d84075821a 0x12a422e8258850f 0xc7c1a942c5877e 0xffe18f835086a7)) (q (w 0x170a229c19303bd 0x147613282a90d22 0x6860d085050a2d 0x11b2282c491096d) (w 0x11b2172c26f05ca 0xd0424b453d8956 0x159e0e484b48a8f 0x6d22c1c0910721))) (q (q (w 0x41c0a482d70666 0xe4204cc09b0132 0x7f42f9409b863e 0x6d624285f28293) (w 0xb5e0fb823d04a9 0x8f412a81b7099d 0x5cc0ba84e0836f 0x167616a84428667)) (q (w 0x9522e5c39f0775 0x2fa0fac22f03ea 0x95a2e9c17302ea 0x342d145d58466) (w 0x1d22ebc5eb001e 0x175a03ac01d02d6 0x3ac1f545d78012 0x175e2f585d68bb3)))) (q (q (q (w 0x5ba2edc11301f5 0x55423845df81d6 0x12e624184b88cef 0x1b0a348c1bf0351) (w 0x78a37ac0c7030e 0x44c07b470b81e2 0x752089c3e907de 0x49c0af47178336)) (q (w 0x1cfe14583ee8e43 0x7823a1c28b0225 0x3e4064810f0356 0x36436b47538f82) (w 0x66c23f46d781c2 0xf1e1e3842e8eb7 0x9fe12d835904fd 0x18e21acc1790edd))) (q (q (w 0x10be1e983d50ff6 0x1d7615982ab06b9 0xd7c1ad801f0df9 0x7400f83ee8dfb) (w 0x1d9e24284a48ecb 0x114a3c9c1770f1d 0x114e0af821f01aa 0x1c9a3cac40507d5)) (q (w 0xf0c211472785ee 0x1e7e36487f88f33 0xb22383c0d50e0d 0xaa414a47a785b6) (w 0x1f3e207846c8f53 0xbba3eac17902c1 0xc0423247df84f2 0x1fde11a821e8feb)))))) (q (q (q (q (q (w 0x140609684df0a01 0x17fc00680090b4d 0x1ffe23885f08ff3 0x2405b80b502dd) (w 0x3c3fc4801801a 0x6a60d4822a8ff3 0x200209ac135016d 0xb8c3694801801e)) (q (w 0xa42401c46f08e6 0x43c0b748058f6a 0x113c37a4115822a 0xa4c13383268deb) (w 0xc2c311480786ba 0xe7c2cd480985fe 0x3c4029480b873a 0x1c3c403480d8dfa))) (q (q (w 0x16641b98560900f 0x10563ae8414901f 0x1f0a408c06d0355 0x3bc3e047c3800e) (w 0x20561e283ea9027 0x11ba40bc39f0b0d 0xaf41754819888a 0x10c024801085d7)) (q (w 0x10427b481b809a 0x16dc328481d8076 0xf3424284890b8a 0x2086242855e903f) (w 0x1d3a411c3c30bd9 0x20961e9826907aa 0x1d5240ac4c11029 0x209e25a84b70566)))) (q (q (q (w 0x41c0d982d30b61 0x1334265845f028e 0x4c011445f88c2 0x139405f45b1854a) (w 0x15402b81430b62 0x139613583168287 0x4542d8c0310275 0xfcc2304115818e)) (q (w 0x8a415c1791053 0xefc17782a5002a 0xbb200ac2ff00ae 0xaf41c94023857a) (w 0xc5618a826e854b 0xc9c1ae80070525 0x20be0938422905b 0x170a418c40d07d5))) (q (q (w 0x20ce3a3829505b6 0x20d61d8824f09b1 0x78a41bc3c307c9 0xda42bd4839816a) (w 0xdcc2b8483b86ce 0x20460df8810907b 0x18ca41fc0e903c5 0x195a41dc83b107a)) (q (w 0xda430c483d857a 0x6fc0ef48418ade 0x21161b485769087 0xc9a423c03102dd) (w 0xd043cf48498676 0x1e7e25d8803096a 0x118a425c4111005 0xbf42f2484d8306))))) (q (q (q (q (w 0x9ac1c2484f8be2 0xf543aa485184ca 0x1e9618987a48eab 0x1f3a2a2c00f0a89) (w 0x33c37a4853861e 0x19a613486688deb 0x8da28ec2ad0a39 0x2bc280423784ba)) (q (w 0x209e36288268a03 0x212a41ac0cf1069 0x33c395484b818e 0x1b5e05686d68e57) (w 0x207a2dbc3cd0b6d 0x74406481f890e 0x215617f82ee901b 0x17fc3fc485784f2))) (q (q (w 0x21660a686a08ff3 0x176a42dc3c307c1 0x39242ec02107ce 0xbfc2af40e58036) (w 0xbfc2c5485f8c4e 0x54c09d48618a86 0x200a423c16f108e 0x6f40f0486387e2)) (q (w 0x6ac00380f890cb 0xf541eb846e90cf 0xfac3da841690d3 0x19441f9865c882f) (w 0x21ae07681e28f6b 0x12d2436c7b10801 0x3bc05a486f880a 0x6fc0f0487183c6)))) (q (q (q (w 0x3c2914873896a 0x21d63228009001a 0x105a402c80507dd 0x121431a4417878a) (w 0x21e615e842690ef 0x5ba43dc33b06b5 0xc7c23d487d8266 0x3400780ba90ff)) (q (w 0x2d2440c3d30012 0xcec24b4883801e 0x221e242865a910b 0x13f2444c3a50b31) (w 0xb6057802d0282 0x1cf227ec4f10a11 0xfcc25245098786 0x223615d85169117))) (q (q (w 0xd6c1af82a90e05 0x223e2a384ba8e07 0x1444024891896a 0x224e1e287c301e2) (w 0x3c00680090a65 0x2405b48958c7a 0x242d54897801e 0x226630e800f001a)) (q (w 0x17ba44dc4050f09 0x148244ec5e1024e 0x2428a489f873e 0x18e631c800d001e) (w 0x193a450c0df0e2d 0x95a451c5f301be 0x6640ed48a582f2 0x1d6a454c061114f))))))) (q (q (q (q (q (q (w 0xf54259475b863e 0x37c32548ab87b2 0x22b60b186810bde 0xef2384c0cd0e11) (w 0xe9c28948af872e 0x1b6611e86d89163 0x2162459c4850cdd 0x22d623284610606)) (q (w 0x22de1d583a70a2d 0x22c239ac36f0e69 0x5c07348b18756 0xdac24384a281cf) (w 0x3941f048b5916a 0x1102072c3f30e7a 0x1d94402444185b2 0x20c607588308e7b))) (q (q (w 0x16ba45cc4330845 0x1fd245dc189030e 0xbfc1de48bd8306 0x230617f8550917f) (w 0x107e268841f0725 0x1f9a461c83b077d 0x1c5411048c58616 0xad41588472918f)) (q (w 0x2326181888c8563 0x160a2edc01d0bb5 0xcbc2464583873e 0x13e627c84e0891b) (w 0x1eea465c44f0b5d 0x7b412a47bb8906 0x179c0508571119b 0x15c40f68770919f)))) (q (q (q (w 0xbfc01582ec91a3 0x14408e8619044a 0x138406a84db02de 0x1ec03e817f0e2e) (w 0x28c2a881d70ede 0x7b42d686290c1a 0x254112407b8336 0x15c4468807a80fb)) (q (w 0x8bc11885e70142 0x118a03dc5fb119e 0x66c46348cf8616 0x1ec2c682330bce) (w 0x28c2a8407b8bf6 0x46440c8114918f 0xef2465c8cb0233 0xd0439548d1873e))) (q (q (w 0x234e0bc878e8e57 0x15440f680a50ae1 0x235611a879304aa 0xf841f2829d0805) (w 0x664454822091af 0x17ec46a86348333 0x22a603d85d10bce 0x7c60f880d703a9)) (q (w 0x133a46ac39d0d9d 0x49c10f48d9873a 0x1c5638a85fa91b7 0x5e41f888190c61) (w 0x640b183e302e2 0x49408f80bf09be 0x236c10f81db0c5e 0x22840f581e90336))))) (q (q (q (q (w 0x16b4314860d0332 0x17442fd85e701be 0x17ea0ccc8a900f6 0x94a40cc5e70e2e) (w 0x66c10f825382ba 0x17442f385fb1032 0x134a40cc6a500f6 0x123424048dd891e)) (q (w 0x14e4069848d88fa 0x237e27084e309ea 0x752470c1eb03d2 0x87c08f88e104a6) (w 0x16b4314819b11b6 0x1ec2e885e70bf6 0x206424c88a9098a 0x49403e41998332))) (q (q (w 0x1f6240806509be 0x230c1ac859d0849 0x21c26f80890056 0x34c093822500c2) (w 0x13ac27a853100fa 0x37405f84e109c6 0x66c0eb871703e2 0x16b4314860d1142)) (q (w 0x131403d85d10bce 0x66411782311152 0x1f635286330bf6 0x37c38b825102c5) (w 0x94439088e083e3 0x94e0cd823103aa 0x13ae04a809309bd 0x12340698127044a)))) (q (q (q (w 0x138427184f50a72 0x94c06e80d7017e 0x18a430681f10336 0x8bc11884c50b5a) (w 0x17ec0cc807d0932 0x22a403d85d10bce 0x1f608f815e80f7 0x118c23082a10801)) (q (w 0x11c206bc147029a 0x8d446a4199888a 0x18cc2fd863503e3 0x80c10385ae84a7) (w 0x13cc28f837489eb 0x11cc22887ca86eb 0xc4c18a445188e2 0x1f1218ac4510627))) (q (q (w 0x13ce11a839d0eae 0x94e12985fb0c6a 0x1ca208cc1890231 0x18cc2b8883b0dde) (w 0x1c861e184808a3f 0x80444986f50b5d 0x1ec08c84bd0a3e 0xefc0b887e48233)) (q (w 0xfc424e849b04b2 0x18b41e183e108fa 0x78c385819301aa 0x1ec25e862f03c2) (w 0x18c412981190c66 0x20d42c0858c8233 0x232c23787ad095a 0x79c10184f51176)))))) (q (q (q (q (q (w 0x1362100c07b0bf6 0xeec12b8397045a 0x124423484b706c2 0x18c40b888bb0fb2) (w 0x1cac2d747ad80f6 0xfc43ec84bb096a 0x35407483c307c2 0x1eb438581e30c5a)) (q (w 0x46410084bd0c5e 0x466129807b0c62 0x105a100c1e70ee1 0x45603d811501e2) (w 0x5f411784f901c9 0x96412a83c30302 0x7342d686290c5a 0x105e2fd863300f6))) (q (q (w 0x79c25e862f022a 0x174408c845704a6 0x1a1418388b4822b 0xf0c072472b84ae) (w 0x18a40be84ed09f6 0x7ec03d81cd0b5a 0x7ec0fb872b03ee 0x1834316841707e6)) (q (w 0x39631985ad0c52 0x18bc072870b00f5 0x4641298115097a 0x6c26f40e58ba2) (w 0x116416183e107be 0x67c10b8423084e 0xaec05f8539091a 0x96412a81f50302)))) (q (q (q (w 0x18a4306862d0786 0x17ec24c84c50b5a 0x8242b881e70c5e 0x45603d84f5027a) (w 0x11c2a8830b115d 0x1d94256880509b2 0x211c0a883c50d2a 0x454078877102de)) (q (w 0x45603d81e709ea 0x124420982b3096d 0xc0c19644178fb2 0xd8427183bf0776) (w 0x11f423d84bb032e 0xfc41fa83f7027a 0x209c1f085af0906 0x18340f180d501d2))) (q (q (w 0x1ec22b85ad0c52 0x105a196c5fb0c5a 0x18b41e1832d0192 0x454385845700f6) (w 0x46407284bd0c5e 0x396129807b0ba2 0x94a08ac22d04a9 0x1e5c2214119897a)) (q (w 0x11660bc8680865b 0xb4422144ed8c62 0x13ee41784f5884e 0x20ba395c6810bf5) (w 0x11bc1f584310782 0x1c523cbc40901da 0x17ec0938223014e 0x8cc053858c8e2b))))) (q (q (q (q (w 0x5dc2a8851f0e2a 0x13b42fd862f0e56 0x3942fd81190c5e 0xb4406c832c8a3f) (w 0xf0c417842702be 0x18a412b8231045e 0x49c22b84c50b5a 0x14c422147158bf6)) (q (w 0x20bc21384e305a2 0x18a41e188db032e 0x49c22b84c50b5a 0x1c540b981750bf6) (w 0x14c41e184fa8887 0x5cc221822f09c6 0x18bc093871502ea 0x16b4314862d097a))) (q (q (w 0x110e22b84c50bf6 0x1a4c22787970b5d 0x1f642fd825702e2 0x13ee317807b080a) (w 0x1eac3a788dd1069 0xfa42d7844f0ed2 0x8cc2c683c50e9a 0x10143ec84bd09f6)) (q (w 0x1ec2fd862b0886 0x13ee0bc87c68887 0x57a276c4ed0c5d 0x464276471581aa) (w 0x17ec072851f0886 0xfcc23240e584a6 0x94e1e184268233 0x110e271852b11ad)))) (q (q (q (w 0x13b62c680a10ae1 0x58228fc79f08dd 0x7bc2c2472b82ee 0xd9c45f86248f2f) (w 0xc7c26e479f8776 0x1eb61ce865c89bb 0x8da3e2c1770dcd 0xd9c39d47cb8056)) (q (w 0x144c16a84d08fcb 0x17c240cc1e90ba6 0xd5a413c5d70822 0x145a423c25b04be) (w 0x224e1b28363060a 0x7ac454c17f04b1 0x91627e8244916b 0x1a4a27ec2430b15))) (q (q (w 0x95a0acc15902aa 0xd9c1dd48c382ee 0xeec1b3855c9197 0x2184341479f8f3e) (w 0x217c34148d58b32 0x1e7c46a83af0cba 0x235615a80248f3f 0x20242a782fd0ab5)) (q (w 0x238617f85569013 0xc44208818f08e5 0x1b840a4856891c7 0x239639d857c8293) (w 0x12da44bc00d112d 0x58a473c4910416 0x4343c248e981be 0x152418585f08f0b))))))))) (q (q (q (q (q (q (q (q (w 0x37c13c883691d7 0x23be40483be91db 0xef2478c8d10b2d 0x7bc2a448f39012) (w 0x9540bb88f58aba 0x1be412b48f784ae 0x157a47dc00311f3 0xb8418b48fd873a)) (q (w 0x165c121865a85c3 0xeb41d4851691ff 0xeb60fd86d88753 0x128a480c8d10b0d) (w 0x2fa481c3d1079a 0x144c0fb81fb0462 0x241618486cd04ae 0x78a483c10d08dd))) (q (q (w 0x96406a890983ce 0x101425d490b82c6 0x224e2718892921b 0x132c26782d5087d) (w 0xef41668392887f 0x19e447f43938736 0x1b6445b48ff84aa 0x2446248886e921f)) (q (w 0x1952489c39b0d41 0xb343e546e38dc6 0x24560bc86e68f97 0x1c0208fc11f02c1) (w 0x215c327491785fa 0x16641cf809a9233 0x9e41f2491b8c66 0x1e5e3cb8598923b)))) (q (q (q (w 0x247e2f281ef0c49 0x24862eb81ef10e9 0x171a491c0a50ded 0x1202492c20b041a) (w 0xf04493c19b063e 0x18fc30986a08783 0xe7432b49298b7a 0x24b606f885a9257)) (q (w 0x1952497c3c310f1 0x24c632586531116 0x1804302888b0c0d 0x181c09386549117) (w 0x181409386529267 0x24de1868470926b 0x189249cc2790c99 0x181a49dc56f06e6))) (q (q (w 0xdcc2a0493d86e6 0xef449d82ff0aba 0x80c282493f8776 0x15f41b9865c8a0b) (w 0x24f649e856a9283 0xefc1dd839d10bd 0x24fc1ce89409287 0x15f41b48634927f)) (q (w 0x24fe49f8942928b 0xef449d82fd0cd9 0xda42ba493b8776 0x157448c8632928f) (w 0x18cc43b84ce9233 0xa141ae49498c6a 0x252e1358386850b 0xa124a6c71d0cb5))))) (q (q (q (q (w 0x195a142c28b085e 0xa124a7c609024e 0x843a9428587b6 0x19ba4a8c5bb0f82) (w 0x1574338855b1042 0x3400488829043 0xd7c15483869107 0xfcc25442a986b6)) (q (w 0x1bac43d849492a7 0x2556204880290f7 0x78a0efc71503bd 0x1c0238ac1e110ce) (w 0xdfc3eb48678616 0xcf619e808e8faf 0x233e2ae88cf0cb1 0x255e42f83af10c1))) (q (q (w 0x25662bc83690c61 0x17ea422c8450c5d 0x78a4adc56b06d2 0x21ca07ac83901ea) (w 0x21a436148738406 0x9a613482ae8d87 0x21b2157c1c110c9 0xf3c2204865879a)) (q (w 0xcb61e7832c8883 0x35a35ec8690d79 0x33c22840bd817a 0xc56067831481af) (w 0x50a228c8690a3d 0xab41344143815e 0xc560c6831484d3 0xbb228fc9190c49)))) (q (q (q (w 0x99c272486d85fe 0x2086185882089cb 0x246612d83ff0c19 0x4e24aec39f0a85) (w 0x2442ca414f829e 0x12a438e87b492bf 0x211e423860c8f6b 0x2e24b0c0910b25)) (q (w 0x1ed44a64963834e 0x17ee1b385fa8f6b 0x18d2158c2b10049 0x6c13f494d86ce) (w 0xc2c47e427f87c2 0x259e1b0878c92cb 0x18c24b4c5b102dd 0x181a4b5c65906ce))) (q (q (w 0x35435d496d8bf6 0x1c1c1f2496f84e2 0xd7418c82710902 0x10cc467470786b6) (w 0x233e32c865d0caa 0x1c1a410c821077d 0x22cc30047078786 0x1d9a459c6090c0a)) (q (w 0x19ac4a0866d07e6 0xbf43ef49718f6a 0x25c40fe88e48fbf 0x25d60d3867292e7) (w 0x15cc2bb843308bd 0x250433686650cce 0x127c1b9836b0cd6 0x13044b889730942)))))) (q (q (q (q (q (w 0x24f40f8894088bf 0x20820f8c45f12e6 0x196a0f8c1f1014a 0x7c60f8845f8e76) (w 0x14fa038c071011d 0x18b431783f30866 0xaec45b87b28943 0x7840f382591262)) (q (w 0x2cc13083cb0326 0xd6c18c847b08fe 0xd8416b84850942 0x195a250c36f06ce) (w 0x1284328894d0e0e 0x1f6a250c3610982 0x13041ad86530632 0x1284326888712d6))) (q (q (w 0x13320f8c1f106c2 0x8d43c7848508b6 0x8c412b44a18ca2 0x145c05f82bb0a7f) (w 0x199c33783350a26 0x240c25083f30cca 0x7ec0fb8303060e 0x22cc3da83bf0776)) (q (w 0x52c12b44a183e2 0xe9c25184cd0b6e 0x1ed436781f70756 0x221c32686130b7a) (w 0x22cc250865b046a 0x1dd423f43a783e2 0x8d446c44a19116 0xc6424284a10947)))) (q (q (q (w 0xd9c072836106b6 0x79403687c08943 0x1aec25086508e0f 0x1c1c06a835d04e2) (w 0xd9c072836106b6 0x128a1d3c1f1074e 0xe9c32d8605110e 0x10c05441f183e2)) (q (w 0x128625f81f0874f 0x128e2bc80a511f1 0x216235dc6b71149 0x199c0fd81f7079e) (w 0x19e441583030cca 0xfcc0bc88a50d0a 0xdac243866e8f67 0x5e408c83070f66))) (q (q (w 0x19c434247b38006 0x1ecc35d81790146 0x39235dc0030942 0x1ece1b0836706b6) (w 0x28c2ad86f91209 0xeec169867b0732 0x18fc30985bd077e 0x2842ea85968f6b)) (q (w 0xc3da866d1246 0x128635d84a10c0a 0x53441446bb8092 0x145c15d84e304ae) (w 0x19bc0fd81f7066a 0xfcc332866712a6 0xeec18183071206 0x25bc3834665877e))))) (q (q (q (q (w 0xd9c07287b306ba 0x187a332c66506c2 0xefc3be8671008e 0x60c05385568ccf) (w 0x79c2c182590b26 0x1ecc18c806d03c2 0x145430086670cd6 0x12840f884bf0cca)) (q (w 0x1f244b541f18d76 0x188c40483bf06c2 0x7c425080510086 0x12a411885b683e3) (w 0x12860fe876b03ea 0x18922dbc22d0f79 0x233c32a8917007e 0x19640bc865d0982))) (q (q (w 0x77a01fc5dd097e 0x19e411581e7023a 0x148c0d388a5045a 0x19642ee8179007e) (w 0xfdc1fa8912807f 0x19fc23283bd0662 0x28c2ae41df8616 0x190c30a85c103be)) (q (w 0x1664452822f0462 0x19640bc86070baa 0x7c401f864f0bba 0xcac0d7888c807f) (w 0xeec1c98221060e 0x244468858304aa 0x6be119839f0baa 0x18920efc051007d)))) (q (q (q (w 0x193c31981df0fbe 0xe420efc1f10cb2 0x1f22195c3bb12ce 0xbf43be839186c2) (w 0xfc0ef80510c4a 0xeea01fc1f10cb2 0x29446041df9076 0xeec1b3883b0c32)) (q (w 0x162a0f8c04b077a 0x16341b386630096 0x7c60f8839f0b26 0x28c02584bf1285) (w 0x7c60f880a11076 0x12c1c9c8070df9 0x7c60f883f78016 0x2c605880b30901))) (q (q (w 0x11f419082d50341 0x21dc11e877f0996 0x18a43068949129a 0x227c465869a8ccb) (w 0x19be4ba84f68ccf 0x120414c84890341 0xc7c1a8805f08f6 0x18d4328869f0786)) (q (w 0x240c1cc839b1256 0xeec1df873b1232 0xf0c33283bc8343 0x2534316862f073a) (w 0x6841b3836b06de 0xc7c39041a1839a 0x85425f81a08ccb 0x19be0f8866e8343))))))) (q (q (q (q (q (q (w 0x6860f884c10341 0x207c12c814704a9 0x12a4253839b0c2e 0x1af2338c3bb0e76) (w 0xc8c34dc25902e2 0x19c41b0835b06ba 0x105425f86c703ce 0x68427b87e101d2)) (q (w 0x6860f8803f0cde 0x7c60d0800b0ea5 0xcb40a6838b0445 0x7ec1e1882f084e) (w 0x24ac2e2865103ee 0x1cec304894f0ce2 0x22a21c5c3bb0736 0x1240f8466f83f6))) (q (q (w 0x1aee0bb868083e3 0x2122dfc5bf04dd 0xa6435684e90e52 0x1af61a983ff0032) (w 0x17c48c82f71206 0xe6c1cc81cd0ea6 0xfc07283bf0776 0x16442df47218342)) (q (w 0x1d7a1bcc3790142 0x9ac382844f09ae 0xde415480a904da 0x1bfc034851d008a) (w 0x13dc2dd867306b6 0x115c1c581f10e42 0xeec1cf8397007e 0x68400183bf05ee)))) (q (q (q (w 0xd744a887b284db 0xd841b3837981ca 0x138a136c1a104da 0x145c28985d3023e) (w 0x19c414c81f703f6 0x18242e2861707fe 0x1cec1cc839b0c8e 0x47e1b383bb077e)) (q (w 0x12842be80a11015 0xe641cd86090b8a 0x1cec32886170776 0x12f408f83788717) (w 0x12f41c583610006 0x159208fc26d0342 0xbdc33387290142 0x1af2136c367077e))) (q (q (w 0x17c48182f7039a 0xe641cd891904da 0xd9c01f83bb077e 0x9b60d081f101ca) (w 0x79c20a86f104b1 0x1b438381e101d2 0xefc17b80510dfe 0x47c136803f09ee)) (q (w 0x16fa08fc1a103e2 0x1a6a1bcc26b061a 0x1c1c0f083c903ce 0x1ecc1ae832300da) (w 0x9b427b811f06c2 0x47e01f81f10342 0x3a60c480e902dd 0x1d4a0d0c06d03c1))))) (q (q (q (q (w 0x12c28f41f18b76 0xec08f852307ee 0x1b8a136c11f0a46 0x1e4c0b0865d097a) (w 0xe2e30385dd02ee 0xe7c048832b1235 0x1574051832b8b32 0x9b44ba86070716)) (q (w 0xa6c15c438b823e 0xe64436877b05de 0x190c2e083bd077e 0xbfc08f864f00be) (w 0x14402186250aba 0x47e08f826d0716 0x27a136c0070e25 0xf5c236407780ee))) (q (q (w 0xaac149438b87aa 0x1a8c16d80328793 0xb2600282c88067 0x12ca16dc2430d9d) (w 0x83c36243f78eae 0x1f4220ac0d10196 0x43442544a1880a 0x226c20283eb09af)) (q (w 0x15963a084d88a3f 0x1faa2dfc0df02c9 0x8240f045dd8822 0x19c6455870c8ccf) (w 0x96210cc2650431 0x13f4313469b8292 0x155c06f854889fb 0x1bc606389548d7b)))) (q (q (q (w 0x3ce14780f307dd 0x1c3632680df0be1 0x1892389c41108d9 0x113c44746f38de6) (w 0x1c86349886f080a 0x1e9a3a0c2bd05e1 0x164198747000a 0x5ba3abc01d01f5)) (q (w 0x71444245db8bb6 0x145a3afc751121a 0x83a3b5c36d06e2 0x135c40a420f838a) (w 0xa26bc4050982 0x9540f3877b8e16 0x68c0f0477f914a 0xef416c84628347))) (q (q (w 0xe6c1de47a78606 0x1d7420947b585f2 0x80c421886e8ebb 0x1fae081815e8fb7) (w 0x1d4233bc44f0ced 0x55c3924807891e 0x16ec37f41578ed2 0x1124349481f800e)) (q (w 0x49c3c7865e9043 0x20ae08588649053 0x12ec155875503c5 0xaae1bf820906ba) (w 0x8923aac11d0455 0x90c452482f824e 0x216626083c49087 0xfba432c20703c1)))))) (q (q (q (q (q (w 0x58c001488781e2 0x83410588969117 0x9bc3b48502841b 0xa281c85309a6) (w 0x1d5c0b7485382de 0x113420787808eaf 0x664238872508e6 0x136425e80048333)) (q (w 0x103c2028469095a 0x236c4af40058332 0xb243fe44ad8442 0xb262e187cd0f52) (w 0xd5a3c0c27105e1 0x20b41924357863e 0x1d2c3f683c48f53 0x20d424783148fdb))) (q (q (w 0x1b342e747fd889e 0xc54349854f030e 0x1fb44038899089e 0x24340f387510922) (w 0x113403385b2862b 0x2204007800d0012 0xc5426981570ed2 0x201c3f683d90922)) (q (w 0x80425d40678ea2 0xadc17a431588e6 0xf0c1ef842104e2 0x113c22288950c72) (w 0xc5420883f10862 0x209c3e3883885eb 0xfc42cf83e101be 0xf0c004800d001e)))) (q (q (q (w 0x12f4004853300a2 0xe2c208800d001e 0xc54208863908ae 0x2617a847102e2) (w 0x36004804b0185 0x78c2dd835b0009 0x11c2222c4710e6e 0x23a42f042018402)) (q (w 0x5c42cfc8ad0c02 0xc5400684450006 0x2433b84bd030e 0x3625f82f508e2) (w 0x5c400184bf0b3d 0x2423884bd030e 0x140f042f585ea 0x6aa222c28d0cee))) (q (q (w 0x1c17a8445097e 0x2618a8009001a 0xd24191804b0189 0x11a40e184d50332) (w 0xe2c207844d04de 0xc540048491096e 0x1440228190801b 0x14146800d08e2)) (q (w 0x12dc0e080cd0822 0x19c18a80090922 0xec42478564800b 0x2372004c30f09a6) (w 0x22bc2b2400d87b2 0xbdc00684b70b6e 0xbd600387c08387 0x1862002c1c30009))))) (q (q (q (q (w 0xc6418f81c386b6 0xc562c085f8861f 0x79c41a858b097e 0x113c25984b7081e) (w 0xd262ee85051132 0x18841e1830f08f5 0x187c1a48483097a 0x70a187c067000a)) (q (w 0xf0c24089270632 0x12f42fc86210336 0xc3c2f2861f097e 0x15ba002c00500ce) (w 0xa9c1f4406783fa 0xc7c14041c38e9e 0xa9e18f847e8503 0xefa187c31108e1))) (q (q (w 0x1024239434986c2 0x11160e08566881f 0x12ea2b2c0a70ae1 0x1ea107c4b3041e) (w 0x1dbc2764567897e 0x16340f6856489db 0x15962f386b504b2 0x1ea2cfc30b0779)) (q (w 0xa8445845b38982 0x9042318461017e 0x120c3cd84cd04a2 0x16cc3178433096e) (w 0x79c30685ad0c52 0x179c0f481eb0d4a 0x12fc31a84ef0c6a 0x231c2c645b780f6)))) (q (q (q (w 0x18d412c83ed0306 0x219a2dbc5b70ace 0x1c9c25445bb8306 0x4243c345cf877e) (w 0x200c0b3822a8c73 0x59e06684450376 0xfa445d82f30e49 0x59c222c633080a)) (q (w 0xfac25a87510fa2 0x1e2a0b3c633080a 0x12bc0e28669088a 0x1d422844458c66) (w 0x11144868547019a 0xfac2b3807b02ce 0x16dc3188633080a 0x129203ac07b0982))) (q (q (w 0x12641f881678d4a 0x12be0b886e6888b 0x70a0b3c49902cd 0xfc423983e905e6) (w 0x12bc2db863102ce 0x111440146778bce 0x1d443b8676888b 0x4c422240758ace)) (q (w 0x16dc318807b026e 0x31c2608802888b 0x1ec22287570bb6 0x179c25785b70c62) (w 0x235a222c0750ace 0x11f429581cf839e 0x96412b81eb0db2 0x16b4314862f0786)))))))) (q (q (q (q (q (q (q (w 0x12be0b884c10c5a 0x1ec3ab84c11095 0x1a6233bc5b70c62 0x67405f84df0582) (w 0x11f400d80db0872 0xf7c0d683e10846 0xf0c12983f10b5e 0x4c431788031096)) (q (w 0x12bc33b811d026e 0x179c30685ad0c52 0x18d42db863100f6 0x18cc03a862d0ace) (w 0x1efc238401b888a 0xf0c2118431098e 0x19dc08e81370c5e 0x18b42db863100f6))) (q (q (w 0x4de31a84850c66 0x1324210802d0845 0xf0c12c825703d6 0x4dc0b884c10c5e) (w 0x1d4316801b0916 0x179c31485670c6a 0x6e0ad807b042a 0x6a016c3a5099d)) (q (w 0x129a00dc07b10b2 0x7bc12a407583e6 0x6763668550826f 0x9520d6c7c50c65) (w 0x15c40f6876b0db2 0xeac1d7858d014e 0x179c30685ad0c52 0x94e25f863483e7)))) (q (q (q (w 0x174403d817503e6 0x7cc2b2825283e7 0xbdc1df83bd00f6 0x1dbc00a41f38036) (w 0x145c2738177116a 0xefc19882cf0536 0x154417682ef077a 0x1834314861903e6)) (q (w 0xbdc00d85d10bce 0x92c00481ac802b 0xe741cf86350b1a 0xd8418885510c56) (w 0x179c03d83bd077e 0x5417b801b0ba2 0x59a004c5b70c62 0x1ad4276401590ee))) (q (q (w 0x18ca03dc47302e2 0xfc400a892d0d5e 0x6c2e885b70bce 0x18bc2b3863500f6) (w 0x16dc31885e70b66 0xaf421240098012 0x17d43548738802b 0x91c400401b8b0a)) (q (w 0xd9428b407b8492 0xebc1de416786c6 0x2441198222835b 0x92e11a84d083e7) (w 0x94e32b83a50b29 0x1b0a167c1ef0c0d 0x892176c0c7089e 0x5e40af43118336))))) (q (q (q (q (w 0x9842108610875f 0xacc209442584ba 0x111622385028827 0x1512245c7f10c4d) (w 0x199430c44af830e 0x1502264c6210c3e 0x5e438044e786d2 0xd5e13c835689db)) (q (w 0x12da281c1790cb5 0x9622b2c70f1092 0xbf442045678df2 0xc04177457192b2) (w 0xc06150882a85df 0xe122c6c13d0ff1 0x21bc48683410d92 0xda403f83548683))) (q (q (w 0x16b6208847286ab 0x25d22d9c1791269 0x12fc26b45b7800e 0x11561c5845489af) (w 0x4ba1c5c38b0e09 0x1b41ad412f815e 0x179e1e686388ba3 0x2062315c1451051)) (q (w 0x334390463984a2 0x105e10184168ccb 0x1d0a33bc1730bcd 0x104c25a46998eca) (w 0xefc4ab83ba8827 0x1aa617b83488d4b 0xefc1de839d1289 0x7f4303434b8696)))) (q (q (q (w 0x43437846af8ad6 0x241c1f546c381ee 0x45c2ef46f18812 0x4cc3ab41178bb2) (w 0x1c0608687488bbf 0x189c32d883d0915 0xb3e16785e08917 0x1c162f881ef0cb1)) (q (w 0x1f4a387c77d0cb1 0xe74313472183de 0x161c12186088e4f 0x62425746b38d66) (w 0x8de1668236895f 0xb923a4c9390c45 0x152a172c33f0706 0xbf4302433f8146))) (q (q (w 0x16b60c485ac8e9f 0x23a389c4470e25 0xbec45b42b5856a 0x4ba3c3c3bb077e) (w 0x88410f8029027e 0x26614f8098825f 0x4fe23684d508a9 0x115620282e50689)) (q (w 0x13562f786e70ca9 0xf7a3f8c17908c5 0x1c3c312427f84fe 0xefc1cf88608e1f) (w 0x1f427048018776 0x1f60f481eb0666 0x1082199c081114d 0xf82166c2cd05aa)))))) (q (q (q (q (q (w 0x1c92085c10b0206 0x1112171c69305c6 0xa8c23243e184d6 0x20663708254888b) (w 0x209e30183c30c01 0x14b2411c8230bdd 0x9ec2864829824e 0xc8418e88790052)) (q (w 0xa9417882cd0532 0xaf401187910786 0x1a4c086889a854b 0x46c46a410d8f2a) (w 0x143617f83be8237 0x20b632882430b25 0xf441e5887f0c51 0x157426e855e8c53))) (q (q (w 0x20e610481e289bb 0x92a409c0071025 0x92e3c783bd08b6 0x1a5222dc1790d09) (w 0x60c2ac4849878a 0x220c440879490cf 0xee61dc873e90ef 0x12ea43fc37f06b5)) (q (w 0x146228dc4110a36 0x2012446c69f11a6 0x221e0788887003e 0x5460a881590bb5) (w 0x2bc05988790b71 0x20dc13c80e4911f 0x95433a806d101a 0x3bc024864f0a46)))) (q (q (q (w 0x10c0b780d501e2 0x1894303821b0caa 0x1b8c08e817100a2 0x137c00c885481df) (w 0x18542e081e9017e 0x41c03085f30c86 0x5bc06a81d503b6 0x17cc0b880510c4a)) (q (w 0x19d6048859889bf 0x203637180430ab9 0x203412b80ef09bd 0x48c371812b023a) (w 0x181c10d821d0caa 0x4ae1b3873881df 0xefc1cc82fb0a2d 0x86e3da876b0776))) (q (q (w 0x7e60ba81f904b1 0x72a10ec1fd0d99 0x10140e144df8416 0x6ec35346e382ae) (w 0x1dae36c81368377 0xa7c1b581b90d41 0x95425484a5028e 0x101417983e88d43)) (q (w 0x127412a480d8e4a 0x227e37c868090ab 0x229e1cc839b0d59 0x22a633f895d0775) (w 0xd6a1a7c34f0011 0x1e141f548119022 0x22b617b88d08f0b 0x11ea459c0230ca9))))) (q (q (q (q (w 0xaf42108791098e 0x144434482ea916f 0x4b428084ff04f6 0x1cba13dc2bd084e) (w 0xc8418e827b0052 0x108421b8439116e 0xf0c32e82bd084e 0x193c2608655097e)) (q (w 0x56c10a86430c2a 0xa0a13dc0510c4a 0x445982f10532 0xaf420c86430c2a) (w 0x144413a82f08003 0x4096850109fe 0x56c3218615086e 0x21e415e8421028a))) (q (q (w 0x92412388748003 0x9d611684cf1112 0x12bc23882f71165 0x1e6c26586590862) (w 0xa0e20c8645073a 0xaf401e886d0ab9 0x8ac14181a50a46 0x1974000847704ea)) (q (w 0xf1408b80f3097e 0x14431282150832 0xc7c319831d0642 0xbc2000c27b07b6) (w 0x13fc28888b30532 0x131c00a8029025a 0x924115819308fe 0xe8444483a3072a)))) (q (q (q (w 0x195400082bd0f22 0x85432186150982 0x4f4028862502b6 0xbfc459400190ea) (w 0x157426080510c4a 0xf1439e403d8086 0x66c0f4812e81e7 0x61c43e412d820e)) (q (w 0x9d61b0877c825f 0x14b213dc6611115 0x14a405f8401028a 0x119416c82a30a26) (w 0x190c30a85c10fe2 0x19f4302414582f2 0x44405280248507 0x7740348007011e))) (q (q (w 0x8243eb82aa804b 0x199c1bf88108223 0xad2155c2090d56 0x12ec0d5802500d2) (w 0x206a012c2090a0a 0x13402885ab10da 0x13402885ab057a 0x6ac26085328357)) (q (w 0x71c03c41ab809a 0x1bc0458343013a 0x4dc000407986b6 0x2045c0a906fe) (w 0xd7442e83f70d9e 0x22540aa816f0116 0x8b432b8043039a 0x130425f82530452))))))) (q (q (q (q (q (q (w 0x195435580a88003 0x165400081c105b6 0x1f8c32b804304a6 0x12fc11380790646) (w 0x8a426083c5022e 0x91c12488948003 0x13041e281170002 0x212c32940018452)) (q (w 0x5c443386550eae 0x412a825703de 0x10c0e6822d0452 0x626084bf0356) (w 0x212c38c82750ca5 0x24c443184a480f3 0x195c01e81ef090a 0x32444280788117))) (q (q (w 0x1fd41ee82ee80f3 0xd7204ec55910ce 0x194c40183c90956 0x1884241847b013a) (w 0x1b6410d409d8c96 0x137c0f3857704aa 0x1e444b809d0396 0x22d409881690116)) (q (w 0xc64035806d0456 0x10c2ac804d0dfa 0x16e4308863b0c7a 0x1e632b80510c42) (w 0x1e5401e81ef0ecd 0x20541f888bd0ca6 0x195c1e280430ab2 0x1952045c4c1097e)))) (q (q (q (w 0x21743438547096a 0x7541af835b03ce 0x8ac0c981a500da 0x73404580d502da) (w 0x12fc03c80510c42 0x60d580010982 0x122c21e80230c45 0x1b625f84191012)) (q (w 0x189c41e886d0abd 0xd741b0873b00f3 0x106403684050792 0x1292036c3f1097e) (w 0xd72045c91f0de6 0x12141b0883d0f02 0x22c20c84a50952 0xfc4036803d03de))) (q (q (w 0x12fc0218051009a 0xf0c2f3406d839a 0x11ec0bd8183047a 0xd6c18c86e704aa) (w 0x22c25383610546 0x16a42a786270de6 0x73425f804300a2 0x9c43a0408b8932)) (q (w 0x1c7403c409d86ba 0x144045809d06c2 0x22e25f84190086 0x10543e6868b11dd) (w 0x2760e6836106fe 0x45e1ad83230da9 0x45c12c81710139 0x10c028808b007a))))) (q (q (q (q (w 0x2392045c06d097e 0xf408b869706c2 0x22c0f381ef03da 0x6ac00084bf00da) (w 0x1b627b85a28003 0x22fc1ce84bf0be9 0x56c34e80430a92 0x5b408a822a8117)) (q (w 0x1b1c0d387e103ce 0x134000806d0116 0x107c11140018092 0x22e04883a50472) (w 0x27630f87990c41 0x27408e84310029 0x56218811d085a 0xd8408ac7a906b5))) (q (q (w 0x5425f86570e76 0x12fc369826b04ca 0x12da08bc42d02a6 0x132c32a8483041a) (w 0xd84422892b06ce 0x195c08b862f0cc6 0x2740a983d7097e 0x543258431023a)) (q (w 0x54c2d84015885a 0x27a00ac015085a 0x5b4402407380e6 0xf1409c87650002) (w 0x10b4018813b002a 0x14409c401582a6 0x540a9842d0062 0x2762c18598802b)))) (q (q (q (w 0x45e2ca88370b25 0x4ee30188370c01 0x11fa088c111007d 0x54e0cb88db0372) (w 0x5be231830108c1 0x13620d5c0c9082d 0x24b42f041b98706 0x23220e5c6030c02)) (q (w 0x205c1dd4223860e 0x18143be85f88453 0x94e0cd882e8473 0x172a13ac50d0a91) (w 0x252a15ac58506c2 0x1df42f842d984ca 0x8c43b0825885b7 0x122442a849d0a2e))) (q (q (w 0x14f426c42ef890e 0xbdc3be87fe8603 0x87a18ec361077e 0x113c3e740ef81de) (w 0xab409f84d88643 0x113c41a824f0566 0xc02156c0cd0dd6 0xace22783610dde)) (q (w 0x18021a1c68d0229 0xa9c0cd86030a76 0xba40e683430012 0x61c44d434385ee) (w 0x72a1cac0c70d26 0xfc400480030eb6 0x11c42368115030e 0xba41ca83430f9e)))))) (q (q (q (q (q (w 0x123c1e282b3000a 0x12fc26c84bd0906 0xace127844f039a 0xacc06783210761) (w 0xc8417b88ae8643 0x12f415642b38566 0x1eac20342ad8566 0xc8406783b08643)) (q (w 0xc8622784bd078a 0x120c0f78367094d 0x113c127832109b2 0xd0c1ad80088687) (w 0x125419d82ad039a 0xc8426c82b3019a 0x221a1c44f049e 0x181c0cd835b054e))) (q (q (w 0x120c24a833b0686 0x3340e6832109b2 0xacc127844f097e 0x20a4327424f855a) (w 0x5c426a86e70c0e 0x93c37a82ed0006 0xacc0e684bf097a 0x46c19e835a849f)) (q (w 0x46c04742ad8f6e 0x1edc156832700d6 0x11bc17b834906b6 0x84422782ed08e2) (w 0xab606680c7039a 0xe0c1c580331001 0x1e22019c21906c2 0xce4193806b003e)))) (q (q (q (w 0x864019835b06ba 0x21ec156815509b2 0x93c22780cf014a 0x7340668211097a) (w 0x17ec1144033818e 0xbdc3b9406b8c0e 0xd3404e4219877e 0x1ac36f821906ce)) (q (w 0x93c22781cd0012 0x23d2035c033097e 0x8660e680a50d76 0xef4341839f0b31) (w 0xc0c3847105ee 0x1b7401980090432 0x113c0e6806b059e 0xce25e84bf049e))) (q (q (w 0x1a6a035c3150b15 0xfba10cc1cd02e2 0x2402156c0d50eda 0x5241e282ad0e2e) (w 0x1aa156c2f7039a 0xbb423882ad0dda 0x12fc127844f0432 0x7340198149097a)) (q (w 0x24411986488067 0x12fc12785950c06 0x24bc4b04219897a 0x12ac0dc42ad8622) (w 0x54408e82ad000a 0x93c06780c70eae 0x12f41e28033072a 0x11bc2388219039a))))) (q (q (q (q (w 0x24b44b04151889e 0xfc40a8800304a6 0xcc1ca824f08de 0x73422784bd078a) (w 0x14b44b041518432 0x61c0018253024e 0xe54127815102e2 0x113c25e83c50066)) (q (w 0x12320a8c219039a 0x138c29a852b039e 0x6e60f481eb09e2 0x6e43b888ad08e1) (w 0x17f42d28601104e 0x12641ca81510b0e 0x12fc25e83c50066 0x4f40e684c508ae))) (q (q (w 0x110a019c24f089e 0x4c43ab415182ea 0x5c434941cf818e 0x75c07381d48433) (w 0x93e226893681cf 0x1284156c6630bd9 0xbf42f884bd078a 0x1f34004836105d2)) (q (w 0x2442159c5f50bd6 0x176412c85d703ce 0x10141e281710f0a 0x1aa425e872502ae) (w 0x1522176c4ef0bea 0xbb42f8830b008a 0xefc27782b30bca 0x17ac16442ed86c2)))) (w 0xc6c19a847a862b 0xbb425e83148637 0x13bc2fa82b30bca 0xace1b083bf0d52)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429937839),(1,1425454),(2,1139547611097399374),(4,14362787926),(6,9335174032310597722319),(7,1026919682631073939),(8,657604719695413264),(10,1941675),(13,9298276023517161160758),(17,7181303887),(18,626472923480504639755627323545),(22,68727261855773),(25,139104395567159),(27,1139523417277702292),(30,136351992635512),(31,1117024664419754118),(51,927825094242844729),(53,927843788289327160),(54,80273610948662),(56,7969822201690033643656),(57,8117414168678487974028),(58,544999332492271641),(59,544757697290793402271456706700),(60,1135035762783420540),(61,68915745429563624255717533),(62,960671695807917995167299452962),(69,68726657867805),(76,136128234695661932878741025752085136908314),(77,6174728218),(78,1116978477548585019),(85,80273610948643),(88,671779),(90,91819019944070),(91,94018043199622),(92,98416089710726),(93,124804368777350),(94,13282196227155414196269),(95,14905419600110310195234),(96,92918531571846),(97,95117554827398),(98,99515601338502),(105,194620672491619),(107,9187564032779745624237),(114,14362820694),(115,88859811129698100147765288),(116,1085468127255675049),(119,614088988508725332521232252955),(121,1053969320760688806),(122,1040432681274458250),(123,819750800968704134),(124,1035923583082487942),(125,1035927981128999046),(126,1035927981531652230),(130,47834259185689),(133,56631425966121),(134,75264524664630714949877934),(136,8855473101504662151302),(137,8523413684433464967302),(138,8486475169637634523336),(139,8634112140176970268700),(140,544997684231667760),(141,128102769434758),(143,136354878382214),(149,68727597621277),(150,262473513687866016570915823662),(151,1085496714558021798),(154,842269349062525062),(155,8120664119),(156,1053937981860438154),(157,8634112156669644849190),(159,1085496168627806416),(161,16617155279852297502362261574943703057),(162,337580048697650298455405906063481494691880),(164,136351656902713),(167,1053939631262097546),(168,163354147403327258089220857231943164805154),(169,481930244065239087),(171,1121528813870252205),(172,1121528813870096557),(179,15052993573043837698114),(183,2434168959531839468935591106019362),(194,2271877479334687806636249575604240),(204,76473745654659174557671600),(206,963849490866307119),(208,116010826260627),(209,101167352160403),(212,6936818044912748806290),(213,9335174029561080242357),(214,8389263389),(215,4169414556908939132957),(216,13724936103170975367250),(218,1116992771535577142),(219,8389361717),(220,20605468101148336560030340228317544482),(221,1040433231030558895),(225,8560329705974331482318),(229,70730646787499306342891567),(231,8486344547104082747565),(239,136353804386396),(248,8486452635694632648838),(249,3959767069),(250,3959857177),(252,3154452505),(256,132506990543033),(262,9187505471138766872729),(263,9187523502580377649304),(268,1121528814205984817),(269,1837523628850692121),(270,66523607801873),(273,279804675123404140096965189666),(276,102265051086906),(283,262473514573408822846990909450),(284,1080977172749549626),(290,2515266397298923014271456770277404),(293,68727060791355),(295,1139543210769096880),(297,481917599413035034),(305,14794739153262386675778),(308,138555176919241),(310,1761415),(314,819734302924857398),(315,1121523315305160857),(317,95667176218662),(318,14497275975),(319,2109625644654627951987072470450248),(320,12027736551604970176584),(321,1080966175620202557),(322,9150666051479267893455),(323,2515315926688997054387065165774914),(324,136904701567177),(326,118761685901447),(338,32342566154381060165091362),(339,7785340978),(340,1117010919316668568),(341,1121514517198987417),(342,8486321977422925914166),(343,12685074613),(344,8892123369431062618246),(345,1121515617918566454),(346,119309226704950),(348,247613398214211335395356065798),(349,15089945614031377539106),(351,127007620407462),(354,66528037503032),(356,616564870211096046638890344652),(358,58830449418317),(359,1116994974383554617),(363,8389599285),(364,136354006147224),(365,1080963972033273910),(368,995410430440046736),(369,1121528813870227632),(370,8892375604000712237256),(373,58829241442374),(375,2454461271749037356293860075462690),(378,102266863665287),(384,626472924403067043765989015740),(391,1085497266461343889),(392,32439284351002),(393,1085492868750647441),(397,53882311598165),(398,8707840583977417695286),(405,136349911810107),(406,307042983687456028022492430370),(409,391845606865551379),(415,102265117949968),(416,75264524642103368145567896),(418,76171514199764864455123160),(421,138548666359888),(423,963870381386031127),(425,5906292758),(426,47833453879321),(427,56630687948822),(428,62126098341913),(442,2434136767347830231678982132613144),(444,626472622171585122908306514120),(446,1026940026482163865),(448,1121521666105114777),(456,118203473330255),(457,1035946125620822150),(458,75264524664630714949877933),(467,11745329304),(468,15052993575241854238749),(470,123617277286604795088936994),(471,62125561430054),(475,544992186337779753),(476,69823804979453883109982376),(480,124800408707127),(482,1917155),(483,1062978720112394410),(496,75264524660125465249964237),(502,8389066781),(509,9298244509318241714379),(511,5906292806),(513,13282196226605859799080),(519,1085494517749383337),(521,75264635363109005356892328),(525,127008090284239),(530,15704358979),(535,125908511481958),(541,9187564044322335940742),(542,563012083009781840),(543,20771540470983943131799324541116284994),(544,307042076882487431396084695084),(546,508955691529609264),(552,76171514199765411257778348),(553,55617339480852336189235242),(554,76171514199764864455123144),(556,62129588101167),(557,66528037437487),(559,138554572144728),(563,7584022601),(572,9187564043225576104141),(581,1135039063197859964),(582,13724936103170975105074),(585,1058460275534569670),(587,138554908508340),(592,75264524642109967430238414),(593,1080925487246991384),(598,8633778821027248619567),(599,8892357563211104788655),(604,1121523865061097589),(612,8634112172071934607410),(617,1085492868750647503),(618,1117021362663014448),(619,1121528813870080169),(621,14351864145614343323654),(622,9298275985027877978128),(624,14315123789751604543522),(625,15089887040847405711394),(626,117112015798416),(627,684626314170916880),(628,3186967),(629,14942159969718018203654),(630,563012083009585199),(631,1777789),(633,16711131195),(634,901257829432726517331750387754),(635,100615112966278),(636,10884029392041627942946),(637,12416065583),(638,1135020366264647741),(641,1135039055814598703),(643,3350841),(644,544997684500291654),(645,80273610948709),(646,5906227217),(647,3187015),(649,14942313105852063088706),(650,1035908187906162790),(651,15052993570294320398402),(652,1080944184179867760),(653,1121528812863619241),(654,1139543211440201929),(655,623997044324487282064853745838),(656,702641815480746012),(659,168800160858396484364908356664655144878146),(662,463901001410535466),(665,1053922586415644778),(669,481941790816600143),(671,3959816237),(674,1026919683100868776),(690,136903359135890),(691,131951059468335),(696,8855401038960740999249),(704,3959881757),(705,5503410205),(710,837768498012176429),(718,13429788193594314203180),(719,7584055313),(721,819735405792378934),(723,837749804301860922),(725,927821796849270862),(726,1121528812326477993),(727,963869287847886934),(729,8855491099951259574315),(731,1035930730914758803),(733,68727060914193),(735,56628540203050),(737,1053956675907190982),(739,1135006073687965820),(743,1085464275340427320),(744,118761685672083),(745,14905419600110645796898),(746,3959816221),(747,819754099772031030),(749,8597218666330316988586),(750,1121528812863414441),(751,71032878224385271357874344),(755,277330306866150144393750085666),(788,1753189),(789,110016271317445334075301931),(796,1393932703142758196232656484804509070822596642),(804,32989308706842),(815,13429788191944845393964),(817,56630755123279),(818,9187564043223495475373),(819,136901480038553),(820,1135044011470029001),(821,1117019161626460249),(822,1117024659184681049),(823,8120508433),(824,9187577558973267247304),(825,1035928531555958918),(826,1116978477548396571),(827,277330306866150144393750110242),(828,7583760431),(829,131951865233501),(831,7584022545),(832,58827831902255),(833,8120885328),(834,66528037437488),(835,66524144877606),(837,132506722082992),(838,14430118089),(839,72846267160992591470190726),(840,134702389682322),(841,1121528814205984944),(842,1044962122311065775),(843,1121523864993988761),(844,8523413693780991590574),(845,136351656902704),(847,1134987379708313724),(848,20106683054458123760519791090359140386),(849,1040449725382910154),(850,1135020366265188440),(851,127005875388591),(854,14315123807345938333762),(855,1116994972370288697),(856,1085494517078286505),(857,138550948626493),(858,8389001245),(859,1035930179346415677),(860,1135035759427665981),(861,58827831894033),(862,8486322008206566809616),(863,2170465435547780508135207559380998),(864,118761685950611),(865,623994626214580098034163835014),(866,16711983288),(867,102816686727315),(868,132505715417264),(869,481939041164943371),(870,3758481425),(871,68727597662268),(872,833263249520951440),(874,1135044010866049236),(875,2089335797133173826439968242941962),(877,58827831894054),(879,32439351566358),(880,136349642858551),(881,75264524642109967228846253),(882,127008023109778),(883,8120623152),(884,53881573171255),(888,1085497268072366249),(891,131953073455153),(892,131951059410991),(893,563012083009683516),(894,126458267320526),(895,1035946125889749126),(896,12282372265),(897,1026942225505468620),(898,1117024661197946937),(899,116010960478374),(900,136351858401432),(901,127005942538415),(902,8855473083357954695207),(903,1117024662808625240),(904,14430027922),(905,9187564045424129581225),(906,69520097645399546329940136),(907,32439351566374),(909,14430126281),(910,68727597629496),(911,8389279818),(912,68727597391927),(913,563012083009732682),(914,1121528813870252208),(915,138552290287694),(916,1085481867526471705),(917,3154460689),(918,127008023134415),(920,62129655578703),(921,1085494518957400233),(922,8120819785),(923,1035925232752582790),(924,8389328925),(925,1024088),(927,1040455773166624934),(929,69823804979453883109982342),(930,68726724976669),(931,8486466158589753508040),(932,8855473096552094556231),(933,1121523315976634537),(934,1121523315976364201),(935,1080966170586767418),(936,1121530463808970968),(937,8486340044054076735622),(938,103366643826731),(940,58830449516621),(941,63777513365559),(942,1080992019110355112),(943,9298280541963484332243),(945,508963388580814922),(946,15503999111),(948,1121528814205984976),(949,123617277286604794686144546),(951,3691380761),(954,12281389107),(955,1450044),(956,1121528813869301820),(957,127005942538286),(958,7584022607),(959,127005874855996),(961,16442474578),(962,8560329705972183736494),(963,15053106169081903046722),(965,75264524642109967228846280),(966,14497275987),(967,8389091376),(968,58830046773327),(969,68723436544017),(970,1121528813870399654),(971,1116992773615460380),(972,59380809392170),(974,1777756),(975,9298276019117369720919),(976,118761684885575),(977,122105197364106410166902818),(978,1085495067303846033),(979,7583932464),(980,8486475167988299972808),(982,138555109081181),(983,51132592922694),(984,13318999609771288756258),(985,115461204156505),(986,647245),(988,9187564043219535364155),(989,16443400242),(990,1515580),(991,1712220),(992,102266863665298),(993,127006076756103),(994,66524144853009),(995,1515568),(996,118761684861007),(997,262473514573408822846990909467),(998,1121521666105204940),(1000,8560329705974532849870),(1001,8389091384),(1002,7583686698),(1004,1139547610493149365),(1005,9187564043223428407462),(1006,7584055375),(1007,62129319895119),(1008,102816619479187),(1010,8389599319),(1011,1024080),(1012,1121530462130856089),(1013,256731570193645609),(1014,9335174030110903435433),(1015,797232803033186448),(1017,5839126553),(1019,68723436568618),(1020,837768498281513018),(1021,1044962122311327951),(1022,76473745654651475627057297),(1024,113260167823448),(1025,9298244509318241452204),(1026,8523413693231168536710),(1027,9335174030110903435477),(1028,131955220938833),(1029,16912711773),(1030,9187564043226314301616),(1031,1116978479696125980),(1033,102266863739015),(1035,102265051127866),(1036,136349642883127),(1038,12282118289),(1039,8486470661088258408595),(1040,9187564045425672847533),(1041,1053968768856514614),(1042,127008962691278),(1043,1053968769124950074),(1044,3948067134974747607087),(1045,297137347494716231541116469282),(1046,1135033560404377661),(1047,481917599077490714),(1048,1121523315976298665),(1049,579425459774610575093317304454),(1051,58830784872486),(1052,136901479940249),(1053,136353804386393),(1055,101167352111273),(1056,963883580156223566),(1057,68727060422685),(1058,1053959970750283865),(1059,14361845782),(1060,1053969871657164975),(1062,62129655382033),(1063,1080977172481056822),(1064,119311374590104),(1065,96768433111086),(1067,56630687948817),(1068,1859771),(1069,58830852251686),(1071,1135020365459718225),(1072,927827294809628700),(1074,136901480038569),(1076,16175112368),(1077,127005942538409),(1079,1121530463808970936),(1080,828762948495360138),(1081,136904768413877),(1083,75264524642111064458494120),(1087,136903627784345),(1088,124806650757288),(1089,1026919682631073959),(1090,138554908500148),(1091,8523413693231168676015),(1094,76171181730478439482744879),(1095,15704121379),(1096,1135044010865787060),(1097,16617155297192223428673112734328700945),(1098,1053941280395296874),(1099,1026919682631098536),(1100,927840490828922958),(1101,75264524642109965081100456),(1102,8633913996085943459883),(1103,1080943082587250735),(1104,463903200970727471),(1105,9150620988537844391975),(1106,7583793199),(1107,1747451637242855490),(1108,85771571568728),(1109,16711983320),(1112,14942425704639981224002),(1114,3691323409),(1116,563012083009732650),(1121,4026916881),(1122,8389533713),(1125,8120926295),(1126,4026982425),(1128,655389),(1129,68727060521007),(1133,481918149437308975),(1135,20605468086292753856943703840346406946),(1136,1035907085978181711),(1137,1121528812259319953),(1139,1139547609419391129),(1140,56628540211247),(1141,1080963975791386678),(1142,3948067150369521066031),(1144,131951865233488),(1145,131955220938844),(1147,1116992772810178607),(1148,131951059501103),(1149,131953073455164),(1150,138548129538064),(1151,1135039057962139695),(1153,8121000024),(1156,12282282041),(1157,12281315375),(1158,1121528813870317752),(1159,309515236398254127625273671714),(1162,66528037232687),(1166,463924643528040486),(1167,1117005969499996217),(1168,9150404814659709632569),(1170,9298280511173198815356),(1172,594245071879327059109264850984),(1174,481942341645951023),(1175,58830784946218),(1177,9150639005135377129515),(1178,8855491099955487432747),(1181,1117024662808887388),(1182,1116994972370542650),(1183,1135043459364880528),(1184,1135043455740772441),(1186,1135024764043100249),(1187,1035911484024758359),(1193,544997684231733304),(1196,1080981568514555993),(1197,963872585039945786),(1200,1035913683047768091),(1201,842273747645841542),(1202,1134986278518628433),(1204,8633913992795529773222),(1205,1117024663345430617),(1206,1117010367815032890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510390,get4 s2510390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac023847111d5 0x1a8c39f82dd0d32 0xf6c2f282810012 0x22740b042ed85ee) (w 0x5c40c585c9097e 0x17c42a4844d08e2 0x143c17682fd05fe 0x17a41ce88a70bea)) (q (w 0xefc17b83c50bc6 0x892176c3610776 0x214091819f0126 0x229c28984e9017e) (w 0x12f400c82990bde 0xdf4004835307fe 0x5240fe81fb03ee 0x17ac2f185a10bd2))) (q (q (w 0x17cc1cd8399077e 0x1cec2fa84bf0bc2 0x2161b083bb0566 0x12a425382a105dd) (w 0x178c2d085e9010a 0x17842f9839b077e 0xacc39d85f5097e 0xad2042c3610776)) (q (w 0x9ac13283850142 0x29c15a4093810a 0xbb2053c08505b2 0x17c42f28379097a) (w 0x152418582ff0612 0x17ac1b083bf014e 0xa1a053c08504ca 0x109c18483990712)))) (q (q (q (w 0x17a441183bf0776 0x1792143c5ef0bc6 0x227414386990a1a 0x230a143c5c9078a) (w 0x12f414342a1845a 0xa1e24c85f50596 0x9342eb818f0639 0x17c43fe844d0602)) (q (w 0xad41d9826505fa 0x175a159c2f7010a 0x113418088e3049a 0x9361d982650ffa) (w 0x22741768823084d 0x21415b82c70bde 0x22743cc42b78b92 0x17b4218844b0bde))) (q (q (w 0xc1c15b86a305ce 0xacc2f2824d0be2 0xa1c2a4803505ee 0xecc04980a706c2) (w 0x2142e485f5056a 0x17d425f8361077e 0x1cec2fa403589de 0x24e0c582e2810b)) (q (w 0x1442f280a304e9 0xd615a803506c2 0xc9204ac0950621 0x202c47940a7866e) (w 0x9d616d85e4849b 0x11fa143c07f06a5 0xd4c242871d03a2 0x15a42be857b063e))))) (q (q (q (q (w 0x744143808483a3 0x1fe2042c0091076 0x79c3e941d18416 0xad6050858a8567) (w 0x237a15bc77d08bd 0x160c2cb42d98462 0x71443b42db8c0a 0x6240c3890d0ea2)) (q (w 0x41618f81048313 0x13402888591009 0x8ac0d280b485cf 0xbb60b68049009a) (w 0x12dc053806f0169 0x7040e481bd038e 0x29e40586ce80df 0xf405381370be9))) (q (q (w 0xbb4116807b00de 0x3c40b588251106 0x13402482e701d6 0x1e7a037c4bf00a2) (w 0x19a203dc0a1014a 0xa053c78b0942 0x130431e406f80de 0x11b417b87e681d7)) (q (w 0x32c2e383d707aa 0x21a20dec0d1019e 0x1efc09f41c18eee 0x8b426c84bd072e) (w 0xf5c1ea83d90382 0xd9c162413f837a 0x204c01f41bd83de 0xf541e986950383)))) (q (q (q (w 0x88c1de41c7827e 0x191413885088393 0x1874455835d085e 0x19041dd87dd06c2) (w 0x14430e42e7827e 0xb9c2d7831f0f22 0x33c06880cb072e 0x1b140e3892085cf)) (q (w 0x1364116825503ce 0x32c1eb83d905ce 0x12f431e80cf01a2 0x71c22c8002838f) (w 0x4fc32084bd0c7a 0xe7412541c78bfe 0x33c2ff81c70b8e 0x4fc32080d10196))) (q (q (w 0xb9e1048696838f 0x2132176c4bf038d 0xe742e342ef8616 0x32c06880cf05da) (w 0x90c37d80ea8603 0x32c2c882ed0b8e 0x4fc32080cf01a2 0x1552065c301038e)) (q (w 0xc0406580a30b3e 0x1812065c13f0c82 0xe7c2cf40cf8cf2 0x3462f885490b0a) (w 0x145429980df106d 0x32c13740eb8b46 0x71e065868e827f 0x3a137c0cb06f9)))))) (q (q (q (q (q (w 0x32c1a2400f8196 0xc0606587cc85db 0x151218ac0cb0701 0x32c269431d8196) (w 0xc9606587028643 0x832193c0cb112d 0x32c189420d8196 0xb2606582c88627)) (q (w 0xb9219ac0cb1105 0x32c25742e58196 0xcf606583e08677 0x21da1a1c0cb08a9) (w 0x32c0c443458196 0x6260e982588197 0x1a8c23882dd04dd 0x96c178426f8836))) (q (q (w 0xd2630582f184ba 0xd3623c83010835 0xee21bcc0510691 0xd9c30a437d8de2) (w 0x18341a883610ea2 0x120c212843106fa 0x96c1e2837908f6 0x10640e6825f04c2)) (q (w 0x98437443498692 0xde62fb835184be 0x8d43e9812d0f1d 0xd4426085f686fb) (w 0xd261a4861106a3 0x74c1f88697108d 0x18542b683e507be 0x98412d81ef03da)))) (q (q (q (w 0x9640f383490c1e 0xf7c1f8846f02e2 0x984210843104b6 0xd2430783510c22) (w 0x12fc30b41d384ba 0x184c130825d0e46 0x130430841d383a6 0x242a0e9c37903a6)) (q (w 0x1442e6825b82ee 0x28c2a682f10c16 0x120212ec1d30bc6 0x97e0c9825f04c2) (w 0x8cc30b84bf0bed 0x7840f382550486 0x178c12e858904be 0x12242f341d383a6))) (q (q (w 0xef212ec4a9094e 0xce4192425f85f2 0x31c2ef4261876a 0xeec4b2865a818f) (w 0x139a178c3bf0e76 0xbc41a589590616 0x7260e981c885e3 0x52c0bc81750659)) (q (w 0x1c0518052864b 0x1c1412a432d8016 0x247c33c4339914a 0xbf408c43498c46) (w 0x4660bc85f30bda 0xbf43ee83310289 0x46448a81eb0e1e 0xd2419c86790366))))) (q (q (q (q (w 0x1814116822a8233 0x64c0b2811d042e 0x17c4386870503aa 0x138a08cc3390232) (w 0x5160e9821b03f2 0x1e7a1a8c207107d 0x24742da43798142 0x18b21c0c0ad0166)) (q (w 0x1a0c3124383928e 0x1c9427286d48713 0x106c1bf82848717 0xe864ac850c872f) (w 0x1dba1d1c3c30ca5 0x8fc44943a58df2 0x22d41dd83bd03d2 0x18fc2de86cd11f6))) (q (q (w 0x19ec0e9855b0006 0x17c405280a10b2e 0x29402943b18c62 0x23c21d9c00b000e) (w 0x14405280a11012 0xeca1d8c3b1076b 0x23a432643b3876a 0xee62f880030836)) (q (w 0xee41bf87050d99 0xecc052855b0dee 0xec61d883b50006 0x4421d9c67b0f39) (w 0x44600383b30836 0xece33d896b0775 0x199c4b1831f05b5 0x1c08886310766)))) (q (q (q (w 0x23cc1d880a10016 0x44605080a50cf6 0x88216dc67b0775 0xec604885810eea) (w 0x85610a85970506 0x14437b890b0005 0x1602141c2150146 0x17c42cb83b383da)) (q (w 0xed608885790506 0x14400180a30749 0x15e414185f1076a 0x7d40a242838222) (w 0x28c1d0855a876b 0xe8614186230222 0x28c4048391077d 0xa0e14186230742))) (q (q (w 0xecc2bc4215842a 0x17c414185970222 0x8fc4944215842a 0xdb41b882f90476) (w 0xeec1de81f9119a 0x14c05185970cf6 0x15e400580070c46 0x181400080030222)) (q (w 0x1141d24283842a 0xc08885790506 0xa0e10a86050002 0x954116875502c9) (w 0x1f840f380d506db 0xa0c2f881a70d8e 0x85430280010006 0x1cec25f865a8507))))))) (q (q (q (q (q (q (w 0xa0c4ac82150c0a 0x74c35f41118222 0xa0e0e98526842b 0x144a131c1d304c5) (w 0x74c356437183a6 0xe860e985168723 0x1b5a1d2c1d309b5 0x74c45843b383a6)) (q (w 0xf260e984408773 0x18e21d4c1d30751 0x74c21f43d383a6 0xf5e0e984ea87ab) (w 0xdd20d7c1d3035d 0x74c0b3437583a6 0x88e0e9822282cf 0x1e1a04cc1d30131))) (q (q (w 0x74c15243d983a6 0x86e0e9821a854b 0x243a1eec1d30d41 0x74c45343df83a6) (w 0xf8600e896883a7 0x20ba07ec6c301f9 0x1c8432a419f833e 0xf9632b85ef0c06)) (q (w 0x156435e88370aad 0xe461d2839087df 0x18d21fbc0f10fb5 0x217c1df440190ae) (w 0x1014065838a880f 0xb0616086ca8717 0xa610f80290441 0x9641e182310371)))) (q (q (q (w 0x194c373878f04ae 0x1382110c5bd0c7e 0x1442a74415874a 0xd8c15c44178086) (w 0x6cc151882a8573 0xa8e12b82590efa 0x107e17183010ea1 0x1086202866508a1)) (q (w 0x109617183011219 0x71621281c5083d 0x15aa0ddc1bb0e15 0x1d6303893d00ea) (w 0xa8a0c7c18f081d 0x103e2328463029a 0x8bc11881010309 0x109609b86e70d0e))) (q (q (w 0x4fa216c3b9017d 0x11c437c442f8e36 0x10c001443782e2 0x10e608885188087) (w 0x1c42023c0470005 0xd8413e443f84e2 0x11063e5871e84fb 0xe6c38b83710f45)) (q (w 0x121432b84bf0c06 0xdbc31d85b90912 0xe6c1b8444386d6 0x1e3423f444b817e) (w 0x1294084844b032a 0xd8431d85b90886 0xd9c317836b06de 0x11cc3294443828e))))) (q (q (q (q (w 0x5c425283f108ba 0x12fc301444b85ee 0x114624286570e2e 0x188406f841b0c95) (w 0xf7418282f9030a 0x12240e484510202 0x110c1de844b0936 0x13543178255028e)) (q (w 0x18ec2dc836706d6 0x6161b08499039a 0xa0e4c1070fd5 0x4c400143dd830e) (w 0x110e11a88cc8263 0x1dfa156c2ad0bc9 0x143c0e9444b846a 0xefc1ff82990502))) (q (q (w 0x28c40541d38776 0xa1c156428191fa 0xab62d680028533 0x95a096c2510259) (w 0x1cec30443ff85b2 0x61c0e7445192da 0x187c3be864c830f 0x195415e8762839f)) (q (w 0x1176052880888ab 0x234c1be445f877e 0x2bc056816488db 0x196422a864e88df) (w 0x82438544558c4a 0x1f74465862488e7 0x39e27c80e688ef 0x58a23cc19303a9)))) (q (q (q (w 0x190a0b2c1650b66 0x7f42c044879206 0x10960cd842483fb 0x17cc32e82350c91) (w 0x189438387b2892b 0x129e05a873e8937 0x12a60c1830b0d09 0x12ae1b0841b12d9)) (q (w 0xd841b3841b01c9 0xbf41518464895f 0x12d63d082ea8547 0x131e1e683cf08c1) (w 0xef2265c4e302cd 0xdf217cc2f90756 0xeae32e86430832 0x3c424d89090589))) (q (q (w 0x39a162c6250c46 0x126e118822f0302 0x1962151c53f0545 0x1092269c8cb08ee) (w 0x10962fa85c50c8e 0x136e1e683cf0e61 0xf6224dc49b026d 0xbe439a83a106d6)) (q (w 0x87e091821e87b3 0x137e05683af0b79 0x97a275c8130005 0x2fc27183710752) (w 0xdac141425f8476 0xbf43be87dd0e6a 0x245424d428389b6 0x17b40cd86e703de)))))) (q (q (q (q (q (w 0x126e32686370b6a 0xf5226dc4010abd 0x1f9c39d836b06de 0x13d421143d5873a) (w 0x14c429c848d042e 0x13c6117823109c6 0x48e091814b0845 0x13c4084810110b5)) (q (w 0x52e1e1825504b2 0x14ba211c29b0741 0x16741b584f586e2 0xef41dd82cd053e) (w 0xf441e784cc859b 0x243406586d0899b 0x70c37184a10e4a 0x1f6444d44a1880a))) (q (q (w 0x1c940c783450316 0x201a0c5c40502ae 0x62c18981c306ee 0x123c09f418b880a) (w 0x70e25e8848831f 0x18220c0c18104b1 0x1d3c2fc43138fce 0x6060f58180891f)) (q (w 0xbb20d1c2030345 0xd6a176c34306f6 0xb8c20f8301110a 0xf140c584a085c7) (w 0x79c2104343897a 0x107e3c787d302e2 0x62a1bdc37b0cd1 0x175a0c5c4bd078a)))) (q (q (q (w 0x83c1058693089e 0xd43f6890d0196 0xacc486420f880a 0x6e2159c0350bea) (w 0x10861e1814b0246 0x13e631d837d0cad 0x95a27fc7f70ca1 0xc643c1440f881e)) (q (w 0x882280c35b0ce2 0x22e42e244218842 0x2ce05780b30b72 0x129a16fc2df013d) (w 0x9bc1c344a78176 0x1b2439683370642 0xdbc233426f8836 0x18041ab85f8870f))) (q (q (w 0xf5624283d488cf 0x1942282c31f0e3d 0x37c35e870d118a 0x182446286048a13) (w 0xe34112450f8a96 0x67a0a9c19702a6 0x54c05f83b307ae 0x1e6421384350586)) (q (w 0x3642d085e91046 0xef206cc5ed01c2 0xc4a070c93b08ba 0x20415c419f891e) (w 0xbec39d871f0106 0x17e4189860908ce 0xada040c31f0162 0x134c39387ad06ce))))) (q (q (q (q (w 0xe641c3827e844b 0x18941e183f30736 0x9fe30f861b0c46 0xc641f8843d0361) (w 0xade24c835b0966 0xadc24184b508f5 0x140414b82630a6a 0x1f741b083310eb2)) (q (w 0x18144138239091e 0x1f7c30242638bfa 0x1c9c46542b78c02 0x22c2cb42c38c4a) (w 0xef43ee848f0cb6 0x24f4114408b9016 0xe363f385f4870f 0xe6e1b0841b0cd5))) (q (q (w 0x181440b859f0a95 0x161c18581ac87e7 0x6b630286090a96 0x15f2133c2670da9) (w 0x24f42864105820a 0x20ea21ac54b0bf2 0x56c07b439b8736 0x4ce099800281ef)) (q (w 0x14a026c04d0005 0x56c09c405382b6 0x6460ad81908273 0xa078c0f10005) (w 0x5b400140498092 0x5ae0b5800282db 0xa028c0510005 0x56c07c416982d2)))) (q (q (q (w 0x10f6358800281f3 0x19ca22ec15b0ea5 0x56c089446782b6 0x12d60ad87428227) (w 0x10ea269c8710005 0x1a54001443b82b6 0xf861f080028a03 0x1c52286c15b1135)) (q (w 0x56c2db451182b6 0x7c60ad81f08a27 0x1cda074c0e90005 0x56c28f451782b6) (w 0xe9e1d380028a3f 0x1fba291c8310005 0x176c001452782b6 0x14ce0ad881e8a57))) (q (q (w 0x53a29ac6a70005 0x56c34c414f82b6 0x3f60ad80fc8a73 0x43219dc33b0005) (w 0x221c001410d82b6 0x14fe0ad87848a7b 0xa01ec03d0005 0x56c13d412f825e)) (q (w 0x4d609a800284f7 0xa065c0cb0005 0x24c0014187830e 0x600080028127) (w 0xa2a2c9690005 0x56c19640c7818e 0xcb61c5800282b7 0xa1c5c3f70005)))))))) (q (q (q (q (q (q (q (w 0x6ec00143f788e6 0x105e20b80028377 0xa0e0c1c10005 0xd4400141c38386) (w 0xb16162800286a3 0x12da001c20f0005 0x1420c7c40b031e 0x73424d868701be)) (q (w 0xfd41e4420f8336 0x95c23284630462 0x2942a5440b825a 0x254c254893d08c7) (w 0xb3c30386050c02 0x5341e44473839a 0x83e1078472829b 0x196c31382830ca1))) (q (q (w 0x7bc2398255046a 0x83e25e8419041e 0x1964321841908d9 0x12f410786070cba) (w 0x18244508650841f 0x28c35943c983de 0x1c84366854b04aa 0x7bc25e80510792)) (q (w 0x1dac0bf833e8793 0x1b9c12a86b307b2 0x16942fe86090bf2 0x2844a0417f83de) (w 0x73421282ff077e 0x115c31382550d66 0xf240bf81ef041e 0xf240bf8721097a)))) (q (q (q (w 0x28c2af420f897a 0x9543598235084b 0x12f40bf820f0d9a 0x181a0bfc3c903de) (w 0x83e0bf84bd0756 0xeec0bd83090859 0x23da1d5c78f077e 0x206411a81cd014a)) (q (w 0x181c32e8235041e 0xd6a0bfc4bd02fe 0x1802107c4b70f76 0x16d446f43c991d2) (w 0xf240cd823111d2 0x22940c086790366 0xf2c23e442d82f2 0xdfc10743d187a2))) (q (q (w 0x151e021854a841f 0xf222a6c2590306 0x12e21e4c60502f2 0xc641f1847f07e2) (w 0x12e61ae835b04e2 0xcfa194c32906e9 0xfb412c85870306 0x28405281ac8aab)) (q (w 0x18142aa81ed0ad6 0x157a0d6c4bd0c12 0x102c12c81830086 0xbf43be87dd0662) (w 0xdf4328865b0c4e 0x12f420c83d100a2 0x12e20d6c1ad0336 0x234c216440b86fe))))) (q (q (q (q (w 0x12e60cd83d10932 0x196c11a84430945 0x10641e484bd0972 0x2fa0d6c1ad02fe) (w 0x1b52221c0dd07ae 0x9c419183e307e2 0xa341ae835b0b4e 0x26c1b18440851b)) (q (w 0x12c1468009063e 0xe7439d829f06c2 0x182402880df0626 0x10640e685fd0c02) (w 0xa360bf84bd05d2 0x20c1d281250129 0x15f420580090666 0x76c03e81e703da))) (q (q (w 0x171432880df0e2e 0x13cc0cd83d1039a 0x12f41468051012b 0xf74063412582fe) (w 0x15ac4ad8286818f 0x1822143c1cd0012 0xdf4313428d8a0a 0x1b7a14fc19b07a2)) (q (w 0x151a03fc1ed00fe 0x12f42fc831305fe 0x249410743e3824a 0x8c406d84e2841f) (w 0x7b446681f50e2e 0x36e0cd83d10436 0x15f4052820f09b5 0xdf42e2865101b6)))) (q (q (q (w 0xf8c0cd829f07a2 0x4940bf8419097a 0x31e0e681ad018e 0x83e3c7876f0af9) (w 0x1acc3d488cd0651 0x152c1bd80a306b6 0xbfc17d800906c2 0xc4c17c80810e76)) (q (w 0x7342fe85f90c12 0x5fc09280950932 0x20606381ad097a 0x39a04ac36703a5) (w 0x8c41178101015a 0xf4412a82590e2e 0x17041ff40c78336 0x7bc0f581e9025a))) (q (q (w 0x66c1e8837d018e 0x1d6050807481cf 0x1d4359802d0b0d 0x181c25e8609090a) (w 0xf6c20c80e7005b 0x7a416c40758102 0x1aca073c8a503d6 0x4dc39087c5084a)) (q (w 0x4060168075097a 0x1e4c2ae80a30ce9 0x40425e865d092a 0xb603a81cd005a) (w 0x1d612b83d30779 0x40618a818f0975 0x49620687d10e95 0x103a0bfc17908c1)))))) (q (q (q (q (q (w 0x18142fc848f02f2 0xa8c32d418f8b4a 0xf441be812d0b8a 0x67c0cd829f018e) (w 0x126404083db0832 0x67e02884bd005a 0x1f9c359830b067d 0x12f43028609114a)) (q (w 0x39e0738678835b 0x66c1e885c50cb6 0x12641ed841909e6 0x1f4c1b280748437) (w 0xe7411a83bb06c6 0x20410d81ac80eb 0x67c0d6c4bd005a 0x243413b81d0833f))) (q (q (w 0xd3419e8287062a 0x86e040802d033e 0x1c941a3805d013d 0x4fc0658751065a) (w 0x1761bd82ed0602 0x17413584ef0da9 0x1de4359822d080a 0xcb202ec609073a)) (q (w 0xa1c39d80a506c2 0x67c25e860900ba 0x1760288081005a 0xd6a04fc39d0f71) (w 0x24c20340cb8ebe 0x24e06583610602 0x9ae00483c1014d 0x14402e81cd0126)))) (q (q (q (w 0x20401684bd033e 0x67c040805d013e 0x82c1a2405d805a 0x24e18a890d04ee) (w 0x1fc2b9856300e9 0x86c0048093020a 0x12f40e6834d067a 0x174040802d033e)) (q (w 0x1fe1bf80ca80eb 0x15f410781730769 0x9aa049c6470b8a 0x1824313809300fe) (w 0x12f40168081039a 0x1fe03a805d033e 0x146c48681d10ad5 0x90417b8361028a))) (q (q (w 0x1de41de83bb047a 0x16942fe85f9073a 0x20403a807f083e 0x1740cf84bd005a) (w 0x1d60d6805080bb 0x55c17b84bd0625 0x174040802d00ea 0xd341ca80090782)) (q (w 0xb40e680750892 0x21ba03ac05d0102 0x63427284970f8e 0x67c0ab882102e2) (w 0x12f4040802d00ea 0x22016c05d019a 0x7342fc82b704c6 0x11cc028802d0c06))))) (q (q (q (q (w 0x1884141864a80bb 0x193a03ac6530caa 0x8bc20a407f8936 0x2b4071806502fa) (w 0x1c5c36f825904aa 0x1960c0819b07a2 0x7b41ba827305d5 0xbf41608065093e)) (q (w 0xcbc1e8827f0efa 0x1d640cd847d0902 0x2060e6807f0786 0x20604081bd08a9) (w 0x122439a81231251 0x19641108623076e 0xcbc07087590102 0x1fc1e1847d0902))) (q (q (w 0x1d603a819b039a 0x15dc03fc0a10b29 0x188432580db035e 0x66c1e885b90ca6) (w 0x24e05188088103 0x6bc1b0858b077e 0xf4426485a906b6 0xd941b88536813f)) (q (w 0xd6c0f48009091a 0xb041b0875900ca 0xcbc04f877d0fba 0xf0c240847d0632) (w 0x12640cd83d1039a 0xbac1cc842280cb 0xbf43ee82bb0f6a 0x73c30f82a303d2)))) (q (q (q (w 0xf4403285b5018e 0x19604084990336 0xf442de84210c99 0x126404080650336) (w 0xb4262805100ea 0x2842be406580ba 0x1944313808b01b6 0x92a03ac02d09f2)) (q (w 0x2cc03a85bb0502 0xb4032805109f2 0x24c3f3407580ba 0x1d432d86230116) (w 0xb4032805109f2 0xe8c326405d80ba 0x4dc077864880cb 0x17203ac19b005a))) (q (q (w 0x10b432940818792 0x174040819b07a2 0xb402e8653122a 0x20a412887168117) (w 0x24e0cd88db01be 0x27e0c08443075d 0x8bc11880930c9a 0x49c12988db09be)) (q (w 0x2040cd83d10116 0xf92045c4c500ba 0xb40e686530972 0x2ce040808b00ba) (w 0x66c093809309fd 0x17404580810166 0x20613882ea80bb 0x18140e682cf0a99))))))) (q (q (q (q (q (q (w 0x123c13e82ea8117 0x180c02882390bf2 0x11c1f940b3805a 0xaec20740cb8142) (w 0x8e42fc848f02ce 0x15ac08082cb0196 0x15340f381e903da 0xf6c0e680b30012)) (q (w 0x18142fe85a500ba 0x1662045c08b0932 0x1d437082330142 0x2ce1ed80c703de) (w 0x15e4023867f0a81 0x11e20d839706c2 0x120c25b836103a5 0xba402380090eb6))) (q (q (w 0x66c1e883c5039a 0xf6c06381ed03ce 0x15bc0d782b4808f 0x2041ae40cb8b52) (w 0x1df41518361025a 0x32c44781ef05fa 0x31c0f6819b07a2 0x15e42b2887e8103)) (q (w 0x7b40f380810222 0x20602383db018e 0x74c3be845f0af1 0x1d6c24184b706c2) (w 0x73402380810012 0x79c016819b07a2 0x2cc1ed80c703da 0x130a023c05d0116)))) (q (q (q (w 0x137a023c047005a 0x16342714081815e 0xd840b388e704ee 0xba429c800903a6) (w 0x17f42d283db031e 0xb3c0f381010596 0x5ba045c6050cf2 0x1824063c4330482)) (q (w 0xd640f4856b0116 0x60433c88a5122a 0x1694301860502f2 0x1741ed83c5039a) (w 0x1e5a045c02d008e 0x5e433c869b0142 0x32e0e683390466 0x196437380a30df1))) (q (q (w 0xce411980cb0b2e 0x39c32940cb839a 0x36e040819b07a2 0x49c04083d1013d) (w 0x236c118822f04a6 0x28c2ad40e18336 0x8cc07085970e56 0x126406d812711b6)) (q (w 0x13140cd83db0196 0x22c016804700ba 0x194c236865680bb 0x196a065c19b07a2) (w 0x1fdc1178231013e 0x32c093825311b6 0x66c1e8805d0102 0x11e01680470116))))) (q (q (q (q (w 0x17632988d30cad 0xea41d083050779 0x152c2c3866f09c6 0x1a1c05280a1032a) (w 0x35449e836b06de 0x5c40a385450b9e 0x11c01986e704aa 0x181c2fe85a5005a)) (q (w 0x21a045c1cd059e 0x13842e784e906ce 0x1d4373823102e2 0x66c0eb8687002e) (w 0x5c42a24017808e 0x1a1c373808781aa 0x6e40a5409f805a 0x19542e0864f0786))) (q (q (w 0x115c03a8231013e 0x66c1e88033098a 0x2cc023802d0116 0xf5c188408b8116) (w 0x3740ae80bf013f 0x66c38b83d1015a 0x5cc366833f045e 0x95404586e702ea)) (q (w 0xb343cc40b383de 0xfe400c83a9042a 0x4ec031819509c6 0x180c41385870396) (w 0x76434385a50bfa 0x73435b80df0e2e 0x9540238457005a 0x1b9c0ba817303de)))) (q (q (q (w 0x17f412f85868033 0x18400b40638b4a 0x1b7c129858f0afe 0x1ac0318233045e) (w 0xdcc1b5836f095e 0x2cc00c85cf030a 0x7bc12a84c5005a 0x5d40b98171008e)) (q (w 0x157200bc08b0dce 0x195430380a30d76 0xb400b808b0033 0x1664119807480c3) (w 0x5e00b860700c2 0x3fc030c1950489 0xf8406a80fb03aa 0x9640b881470a8a))) (q (q (w 0x131401681cd04aa 0x11c2fe85a50066 0x25c050856b03da 0x7141aa800880c7) (w 0xfa40b887f904e2 0x15ac1e2876f0a46 0x73403184050142 0x11c00b8033005a)) (q (w 0x1ae3d8840280c7 0x4ec42d80ff053a 0x15141f080d501f6 0x96411f823b02e2) (w 0x1264019845704aa 0x180430185fd0b4a 0x7340238017005a 0x95c0bd854a80eb)))))) (q (q (q (q (q (w 0x6e42b5823f014a 0x1804413807503da 0x12642628457005a 0x11c2fe85a5002e) (w 0x1d4203ac0630b0e 0x148c1b087f90922 0x18c03a83c50452 0x5c0238033005a)) (q (w 0x51c0ba806080c7 0x18612a825903aa 0x1d609081730a59 0x964030823b02a1) (w 0x115c41381b904aa 0x169424c84c5008e 0x5c03a80df0bfa 0x18601686030c02))) (q (q (w 0x43c08083010681 0x143429f844d0fda 0x1d620283eb021a 0x18c030808b878a) (w 0x5c023802d039a 0x18e10f81b880c3 0xb438b808704b1 0x1fa043c0470066)) (q (w 0xb409685770baa 0x1fe0f6819b07a2 0xf441e184f100c5 0x1922031c1eb0336) (w 0x15d405086b712c2 0x1264262845700c6 0x21c0f68047002e 0x76c205834e80c7)))) (q (q (q (w 0x2c42da8563106e 0x7b403f8063015a 0x7340cd808703ce 0x21ba031c01700c2) (w 0x354248871703ce 0xf1429183eb068a 0xb403184050066 0xce00b804700c2)) (q (w 0x8bc0ae809f0ba5 0x95412c80ad01ba 0xcc0cd83d10e2e 0x944014406380c2) (w 0x20c19988e9074a 0x15dc03e840b0012 0x37c04981db0b72 0x79c0cd83d1039a))) (q (q (w 0x944340402983da 0x18c014864b11b6 0x5c030802d0336 0x734019808b0066) (w 0x5e00b8047005a 0x130a014c3dd01ad 0x1e5200bc02d002e 0x4fa016c0bb016a)) (q (w 0xce1bd83010d82 0x17842f884590bdd 0x11444f4047802e 0x15240a486cc80c3) (w 0x18e00b80a30142 0x24446880990775 0x8cc2ea8581073e 0x1fe052856880fb))))) (q (q (q (q (w 0x161411981fd11ee 0x5c2f985e100c6 0x47c043c05100c7 0x24cc395855c8117) (w 0x22e027808a8123 0x18aa049c21d0af9 0x12740bf846505aa 0x149429880d308fa)) (q (w 0x7ec0b084e3042e 0x229433c822f0462 0x16842f0809782f2 0x10641ed80170bd2) (w 0x5c2f885f300a2 0xc2c23140998116 0x12ac33c83bf0d5e 0x27e04580510c0a))) (q (q (w 0x20402580970871 0x1442578419090e 0x22c3e1808b07b6 0x15ea04bc099013e) (w 0x85c46f80a103f2 0x1f5411782310b32 0x5e446988a50baa 0x25c32186590b82)) (q (w 0x10641ed8051013e 0x12f42fa40978116 0x17cc04584af0e76 0xabc0394099802e) (w 0x2a438482130072 0x3b4249808d04c2 0x1b9438381a10642 0x1cb419b804b008a)))) (q (q (q (w 0x22c25e828b0836 0x28404988fc8073 0x1441dd880b0146 0x1f9404584af097a) (w 0x25c04c803901ca 0xe6c050809c80e7 0x1cc3d6831f0776 0xf6c01c80e508a2)) (q (w 0x22c04c8097097a 0x39424381d28073 0xf141ed82e9050a 0x1ce04584af0072) (w 0x11a40d0846b0401 0x1fec1af86e504de 0x74c07240938516 0xf141ed82e90126))) (q (q (w 0x21c243803900e6 0x1662039c08b095e 0x190c2e0807d0032 0xe402880730c0e) (w 0xe646985f48033 0x1362039c1b3018d 0x113c0ab8159001a 0x28c287400d866a)) (q (w 0x592043c4bd0d66 0x144045c1e301aa 0x5e40f38257010e 0x5c2f08605019e) (w 0xfd427a408780a2 0x167c232865f0732 0x28c2af830b05de 0x22943d382310d66))))))))) (q (q (q (q (q (q (q (q (w 0x191c32d85030ca2 0x11437c409380a2 0x106404380930f1e 0x57a049c4bd00a2) (w 0x22742f7817901b2 0x25e02880170be2 0x25c33c81e70115 0xc94229408b80a2)) (q (w 0xb440a981e709e2 0x1e64213814b0216 0x193449a865300ca 0x1264040808b0c7e) (w 0x21c049809700a2 0x172032c4c50032 0x21c049805100c2 0xe42f8405d80ca))) (q (q (w 0x14425e80170bc2 0x3d427d85188073 0xe4028804f0096 0x5e4485406580ba) (w 0x1440328111010f 0x14402380398072 0x72420e865e808f 0x7fc0bf847b017a)) (q (w 0xfc424185290a5e 0x12ec25b83710a0e 0xd941b1836902ce 0x39418f81d306c2) (w 0x79c0d985650e5a 0x19e445287a7098e 0x144174801702f2 0x19600c83db0932)))) (q (q (q (w 0x19430280610ca5 0x14401c805d098a 0x12c44685a68073 0xe601c8051009e) (w 0x444023808700a1 0xd400240398072 0x11e00b801905d2 0x10c405187450b09)) (q (w 0x5c40bb8549061e 0x14402385f50f1e 0x11e01c80170bc2 0x1761b28363046d) (w 0x1c4c2388527078d 0xcc1638447061a 0x1441a6845d008a 0x18600c84bd009e))) (q (q (w 0x1cec3f3802b00b9 0x1824146839d0136 0x12f420c82e90bfa 0xe4023806101ca) (w 0x28c12d855e8057 0x1714323807d0b36 0x6402384bd09e6 0x642015c02b00a2)) (q (w 0x93c05480370e02 0x7c4217804500d2 0xaac1bb845d08ce 0xba4002804f00a2) (w 0x20e442840378032 0xbdc0cc82c90a2e 0x13c0288037077e 0xba400283610056))))) (q (q (q (q (w 0xde01c8019008e 0x1d343ec82e50019 0xf1401b84050f2a 0xe417480050a3a) (w 0x160158019008e 0x16002802b0985 0x12a41b9807f0a91 0x5c2f885f304ea)) (q (w 0x1df4162400d800a 0x1f041ad811106c2 0x140e080f10e0e 0x254c05280668033) (w 0xe241b3861f1012 0x3940028625058a 0x95a015c00d0032 0x60c177878f029a))) (q (q (w 0xd8c1b280a50aba 0x1df4341883b12da 0x1423b802b05fa 0x1064006801901ca) (w 0x14f4026803e8057 0x146201bc005078a 0xac0888049009a 0x360068019006e)) (q (w 0x6600b84bd0719 0x642f780230bc9 0x6600b8005109e 0xd841ae82670525) (w 0xd443ae8005077e 0x64275800d097a 0x17e43c786268047 0xd84429877d02e2)))) (q (q (q (w 0x1c1c18e835b0266 0x8c07885350376 0x3425e8351000a 0x10c40440238032) (w 0x157a011c0050046 0x19442be8401014a 0x1fcc39387e70057 0x1c9c1254037877a)) (q (w 0x1417e848f0c4e 0x2514225895a8073 0xe41df803707ee 0x12f401180e5000a) (w 0x153a011c019001a 0x45c1d080a30f5e 0x65c11981830576 0x96409d82970796))) (q (q (w 0xa4c23d847f04aa 0xd7424181e704e2 0xcc405884b30976 0xc641df83bd06c2) (w 0x10c40480050dfe 0x1bfc3ae870701aa 0x14011800d06a2 0xd6a01fc01909d6)) (q (w 0x1dec28087070962 0x3400c803f01e2 0x78a01fc023078a 0x11e1048667004a) (w 0xef41b088410e4e 0x2fa02ec005077e 0x88c1b882590216 0x15bc1dd81f50636)))))) (q (q (q (q (q (w 0x226409e80a51082 0xc1c18180390356 0x187c1e1805d1012 0x17e431085a90c36) (w 0xf1400c853d06a2 0x14011803f01ca 0x14ec1c14039801a 0xf1429e8047108a)) (q (w 0xd8417e800501ca 0xe417e877d006e 0xf1401f80e50a7a 0x6400680050046) (w 0x1f040788392801b 0x134a011c00509d6 0x196c3e981e70092 0x1f0201bc111097a))) (q (q (w 0xdc329883701aa 0x14302864d0e92 0x34088802301ca 0x12428c40378032) (w 0x3408880370f86 0x242c00c400d8032 0x103a01bc00d02f2 0xbf40bc845b0b82)) (q (w 0x207437c890a8073 0xdc0888019007f 0x8cc1d8400d801a 0x843e040198a86) (w 0x1429987110726 0xde1dc85d28043 0x1e3c16b82350d9e 0x1760978880808f)))) (q (q (q (w 0x101400b81c30005 0x1741e24003801a 0x14041c580f106a2 0x5c15985e080bb) (w 0x101402e8003001a 0x1f240724003801a 0x152417f868300bb 0x5c2f285f3006a)) (q (w 0x13ac08f4061800a 0x1449f406580c2 0x196021806480cf 0x18842ac82ff0d05) (w 0x13408f407f8caa 0x17bc44e892e8117 0x1cd402385f5097a 0x17a42f285ed0be6))) (q (q (w 0x1400b85e10b42 0xefc0fb8142808f 0x1b34337872b02c6 0x17e42a5817705fe) (w 0x47a049c0050bfa 0x19a04bc0470082 0x8407284bd06f2 0x26604b8005008e)) (q (w 0x26e2b7821d0a9d 0x26a04ec66311c1 0x1a0c400809d0142 0x25c04c809106ce) (w 0x194023802101ca 0x2341094047800a 0xafc154829080cb 0x1ccc215847509ca))))) (q (q (q (q (w 0x3a421e8409040a 0x14d4383800f0676 0x1243bd84f70376 0x1f0c0068005025e) (w 0x6ec032408d81e2 0x14f43bd870706b6 0x3c404683c50e66 0x11c002804300c2)) (q (w 0x5dc2ac4047801a 0x1f0406a890b0db6 0x18e031804680c3 0x1f2032c0a5070d) (w 0xdcc40785630ae6 0x158c03e8560811b 0xefc48182f70e52 0x19400680a5011a))) (q (q (w 0x28c032832b0146 0x10d425e806080cb 0x140ad80a100ce 0x1860328063008e) (w 0x19e30383730125 0x2004033825b0031 0x18c0238061000a 0x1fcc02e401980ca)) (q (w 0x152417f80a10ad2 0xd400285e50146 0x215c2ba4047802e 0xeaa02ec56f0a82) (w 0x7d43c787d3020e 0x17e42d4861b082e 0x12c43454061800a 0x71c346831706ba)))) (q (q (q (w 0x1c1c007816b0052 0x1bfc0d181a10646 0xd4400180050046 0x64006804709d6) (w 0xf0c0d8400f8146 0x12f41b886210a6e 0x1c9c184831f0732 0xb4c30f841700c2)) (q (w 0xda43f983bb013a 0x28c24c800500ba 0xc31480e50142 0x15d2007c00f0032) (w 0x1da011c56f06ae 0x55c0ac84e505c2 0x3b4439802f068a 0x11743e084050512))) (q (q (w 0x56c00680a309ee 0x56c22e4029800a 0xe1436a402f800a 0x12f43b4826909ca) (w 0x28c25083c50852 0x284014802f080a 0x140238019001a 0x5dc0b14029801e)) (q (w 0x198a017c0050a9e 0x96c030c55709ce 0x84072802f00c7 0x28c17a80d50142) (w 0x3c02380290f86 0x14ac08e81f2801f 0x9540b881e70976 0x1614001823304ae))))))) (q (q (q (q (q (q (w 0xe00b85e1006a 0x186c2d4807d0bf1 0xa6002858b000a 0x202c35984cf0055) (w 0xd843f480250906 0x29404480051002 0xaac333802903c6 0x3c001820907ee)) (q (w 0x3c1d340038032 0x52c2ca40038006 0x17a42d0807c804b 0x5c2f0800f0b0a) (w 0x16a403e858a8053 0x1442015c0050bf2 0x177425b81e1037e 0x79c3ce802f801a))) (q (q (w 0x12f440586b304aa 0x163c0128592808f 0x1ce431340258b02 0x9e408b40658b16) (w 0x256c11440678b26 0x115c0f38209004a 0xac1c08499001a 0x12b2012c0e50c52)) (q (w 0x19c11981e10326 0x78c1b080d50452 0x1314359402f805e 0xbc0f3802504aa) (w 0x8431480e50056 0x64001800f008e 0x1ef448640038052 0x178401a85850466)))) (q (q (q (w 0xb8a00bc00d002e 0x2a40c586b30eee 0x101400282ab10e6 0x3c0018017001a) (w 0x10a410c40178032 0x1acc26180a704ae 0x5c00680050686 0xe00c800f0006)) (q (w 0xa002c4db0ca1 0x91c001400d834a 0x5e2608002801f 0xa00cc4bf0005) (w 0x4c400140218456 0xa60d38002804b 0xa015c2270005 0x6a4001402f8492))) (q (q (w 0x19e2898002808f 0xa03bc6c70005 0x135c001407d8fc2 0xf601e80028113) (w 0xa046c1350005 0x40014091830e 0x1be03780028003 0xa049c9630005)) (q (w 0xdb4001409790b2 0x17d409585848007 0x1df403240998be6 0x17d40da847a80cb) (w 0x14313409b9046 0x276427838c800b 0x27e048852b1005 0x78a03fc07f0c5d))))) (q (q (q (q (w 0x940b683270406 0xf5432b40ad86a2 0x28408240b18caa 0xaf43c8871f1016) (w 0x115c18f809b0162 0x2400c82c3044a 0x14400080170c52 0xda414c408b8116)) (q (w 0xc9c15880708137 0x1c60468169041a 0x1c404f81710d69 0x20244308091055a) (w 0x202c1b083bd05ee 0x1e402e80a10d4a 0x5c04d808b0086 0x64000800900a2))) (q (q (w 0x8e04d802280bb 0x134a02ec04d00b9 0x8411687bd00ee 0x12402680ad0126) (w 0x15ba024c08b00ba 0xcd2026c4fd119a 0x1e2a007c02f001e 0xf74134880d05c6)) (q (w 0xf14044834502ae 0x17602480170032 0x28c40480a10695 0x6412680010012) (w 0x6a038c04300a2 0x6e116802f026e 0x6c0108193054d 0x2400c8079090a)))) (q (q (q (w 0xf40288043002e 0x174000806f004a 0x4024806f019a 0x144079401b80e2) (w 0x6c0788001002e 0x48403540018092 0x6e47485bf0212 0x232a012c18902c5)) (q (w 0xc1c03983fd07be 0x13b433c88a502fe 0x21aa017c43302f2 0xf9c1ae403d840e) (w 0xda021c37f05ce 0x129412886cf099a 0x121416b87350cee 0x95c1d68258806f))) (q (q (w 0x18fa01bc3d9006e 0x1261e683cf02fe 0x2242028c1dd0041 0x78c21d80f90192) (w 0x1ae029800080bb 0x1a7c28c88430a41 0x1c63ee84fc80df 0x1340f682fd0af1)) (q (w 0x202c47f809d077a 0x28c00c8001014a 0x201409280f6809b 0xd8439d848a80e7) (w 0x9640f3856506b6 0x64035800b0df2 0x13600b804d0002 0x134003828f0e21)))))) (q (q (q (q (q (w 0x1341e28072809b 0xf143b28001002e 0x1c4452404d802e 0x19416d40718222) (w 0x1c42b2835b06c2 0x28c40588ff03ce 0xd2c2b8873a80cb 0x294004809d020a)) (q (w 0x196000801900ca 0x1a440648413096d 0x1ac0058047808e 0x47411681e70042) (w 0x1340b088f90ace 0x1ae00080650df2 0x8b40f380470041 0x58447c8567023a))) (q (q (w 0x19437c806b000e 0x442023c001009a 0xfe485803f02f2 0x20e2023c001008e) (w 0x12c25340438086 0x5c0178894809b 0x31406080c30156 0x428585190d3e)) (q (w 0xf6c02680090096 0x12d2017c0470032 0x22026c001012e 0x40c265406585e2) (w 0x5840b188a90282 0x4443d380650142 0x1960d980810012 0x95c12c8049008a)))) (q (q (q (w 0xbc088804d02f2 0x13c02380190002 0x2e4010402f808e 0xec037404d816e) (w 0x12c026406b8146 0x6403588f9045a 0xe42035c0470002 0x11141988013004e)) (q (w 0x167c33f805700aa 0x131c35e87a70616 0x1be40b080af04f6 0x4088805f008a) (w 0x13c035802f008e 0x21c0004013808e 0x4440258518804f 0x4c023804f004e))) (q (q (w 0xf6c01c83488027 0x29433640278232 0x96437c817304ba 0x9c38286590e6a) (w 0x20408c834907b6 0x14a013c0010026 0x1422017c00b014a 0x25c0b180d1050a)) (q (w 0x1a6c02280a10032 0x12c026811102f2 0x4c0008339045a 0x2940324039804e) (w 0x5e433c869b0032 0x124025804d0222 0x401c8339045a 0x9c02780270026))))) (q (q (q (q (w 0x4c01f80008027 0x403a851e8027 0x5c1e28393004f 0x23b444a40398026) (w 0x16ac2d18515002e 0xb406280c10186 0x10c421b402d8002 0x218412186b509a2)) (q (w 0xfe40583bd05ee 0x15bc2a082ff0695 0x26c023c03f0142 0x12840048019000a) (w 0xb401d8017078a 0x4c00080390012 0x202c3ce8114805b 0x1bf4191801906f6))) (q (q (w 0x164051805b0e4a 0xe3a01cc00b00a6 0x198c18f839d0572 0x15d42be808305f6) (w 0xd2c2b185690ade 0x9c00c809b0046 0x243148017078a 0xb402f802f0072)) (q (w 0x203a011c0130002 0x202c1dd894107da 0xb60a4893f0146 0x284052803f00f1) (w 0x8c0008019005a 0x1ec0424023802e 0x11c002402d8012 0x4c013809b0082)))) (q (q (q (w 0x9b40048019078a 0xb40118001002e 0x16011801904da 0x28c052880b03bd) (w 0xb61bc893e8047 0x21cc00780511121 0x1e5420280310152 0x1b440e803d0086)) (q (w 0xd12007c1cd0726 0x14c43284050f4a 0xa403381a30066 0x4c000800f0016) (w 0x157401b854e801f 0x1e423781770aa6 0xe4c40e83db1216 0xcd415780208063))) (q (q (w 0x1dc38487330272 0xa4017806700fa 0x400780310016 0x5c00c83c508ae) (w 0x672005c013000a 0x24c01d84c900c6 0x79c23382090326 0xf1400080a700ba)) (q (w 0x4c00280170032 0x28401f400f8016 0x3c0118079127e 0x5c00c80010016) (w 0x153c03085508017 0x20e40f3825902ee 0x3e1e280a703c6 0x1864316880b0549)))))))) (q (q (q (q (w 0x24fc016807f0142 0x3c3b2862908de 0x10400f801d0e22 0xf1400c800b000e) (w 0x4c0008005002e 0x1e21f80ea800b 0xd439d88e90ca1 0x47401085d106c2)) (q (w 0x2e12b8161045a 0x1cec496829b0035 0x155c47e83ef036e 0x154c2ac855f0a92) (w 0x1c237800b02ee 0x12c1e284b50932 0x1af423c8002801f 0x6e0bb82510a92))) (q (q (w 0x3c00388f70016 0x12d400c80450096 0x4c00284570002 0x82003c017078a) (w 0x11c40a7819102aa 0x1d1c1fd82dd0822 0x19a2005c2950b86 0x2c007c2650592)) (q (w 0x44150804c803b 0x1a416f40118002 0x20cc00585c30056 0xbdc00782950e8e) (w 0x2400080a90696 0x2e00983c5004e 0x1ae441681290765 0x5840b1813d0366)))) (q (q (q (w 0x10dc18e825904ae 0x170c1fd82dd0822 0x7414a8747001a 0x28440587bf001e) (w 0x4c00080270016 0x17c3148019078a 0x1c02580450022 0x11c2005c005002e)) (q (w 0xd4a007c015029e 0x23c04c8361004a 0x8440bb869b0142 0x64c006806909ba) (w 0x102408d800f0042 0x3f408983eb05e6 0x12c1e288f7045a 0xecc04a400d808a))) (q (q (w 0x6cc0a081291146 0x135412c816102c6 0x2c00688f70036 0x114314801100be) (w 0x1c00480190096 0x1417480130002 0x1e002804f002e 0x78406a81e70005)) (w 0x4025809303ca 0x140278005000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h32 h45 h48 h55 h57 h59 h61 h71 h79 h80 h95 h96 h97 h109 h112 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u71 Z752 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z755 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z759 71) 79) 80)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2510390 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1423,Z2671,Z4059⟩,⟨Z528,Z1769,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),Z528⟩,⟨(R u18 Z971 18),Z2021,Z3524,(R u18 Z971 18)⟩,⟨(R u32 Z1200 32),Z2265,Z3942,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4109⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1811 34),Z3091,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1027,(R u57 (R u45 Z2083 45) 57),Z3756,Z1027⟩,⟨Z1256,(R u45 Z2335 45),Z3983,Z1256⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u32 Z1515 32),Z2778,Z4146⟩,⟨(R u82 Z901 82),Z1868,(R u127 (R u125 Z3165 125) 127),(R u82 Z901 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3895,(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),Z2488,Z4013,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u1 Z417 1)⟩,⟨Z936,(R u98 Z1942 98),Z3327,Z936⟩,⟨(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),Z2223,Z3918,(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4034,(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1430,Z2680,Z4064⟩,⟨Z565,Z1780,(R u57 Z2969 57),Z565⟩,⟨(R u18 Z983 18),(R u48 Z2029 48),Z3602,(R u18 Z983 18)⟩,⟨Z1215,(R u45 Z2281 45),Z3947,Z1215⟩⟩,⟨⟨(R u1 Z211 1),(R u125 Z1482 125),(R u125 Z2731 125),Z4116⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 Z1827 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R (R u80 Z829 80) u96 96) u112 112)⟩,⟨Z1039,Z2117,Z3799,Z1039⟩,⟨(R Z1285 u121 121),(R u48 Z2342 48),Z3993,(R Z1285 u121 121)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1534,Z2783,Z4152⟩,⟨(R u82 Z907 82),(R (R Z1903 u97 97) u109 109),Z3195,(R u82 Z907 82)⟩,⟨(R u18 Z1088 18),Z2166,Z3901,(R u18 Z1088 18)⟩,⟨(R u82 Z1332 82),(R (R Z2539 u97 97) u121 121),Z4017,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1737 98),Z2898,(R u65 Z440 65)⟩,⟨Z948,Z1958,Z3422,Z948⟩,⟨(R u71 Z1158 71),(R u48 Z2230 48),Z3923,(R u71 Z1158 71)⟩,⟨(R u32 Z1395 32),(R (R Z2641 u119 119) u123 123),Z4042,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1442 u96 96),Z2691,Z4093⟩,⟨(R u45 Z628 45),(R Z1794 u97 97),Z3004,(R u45 Z628 45)⟩,⟨(R u82 Z999 82),Z2047,Z3635,(R u82 Z999 82)⟩,⟨(R Z1229 u96 96),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3954,(R Z1229 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u32 Z1502 32),Z2753,Z4120⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z3117,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1051,(R u34 Z2128 34),Z3817,Z1051⟩,⟨(R u18 Z1297 18),Z2374,Z4003,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u32 Z1617 32),Z2795,Z4157⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z914 82)⟩,⟨(R u82 Z1107 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3907,(R u82 Z1107 82)⟩,⟨Z1344,(R u34 (R u18 Z2561 18) 34),Z4023,Z1344⟩⟩,⟨⟨Z488,Z1746,(R (R Z2909 u119 119) u128 128),Z488⟩,⟨Z961,(R (R (R (R Z1984 u7 7) u47 47) u55 55) u167 167),Z3491,Z961⟩,⟨Z1182,(R u48 Z2241 48),Z3929,Z1182⟩,⟨Z1403,Z2647,Z4046,Z1403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1453,Z2700,Z4103⟩,⟨(R (R Z694 u16 16) u142 142),(R u34 Z1800 34),Z3071,(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z1011 82),Z2064,Z3642,(R u82 Z1011 82)⟩,⟨Z1247,(R u48 (R u45 Z2330 45) 48),Z3959,Z1247⟩⟩,⟨⟨(R Z296 u66 66),Z1510,Z2762,Z4142⟩,⟨(R u82 (R u65 Z864 65) 82),(R u45 Z1854 45),(R Z3121 u123 123),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1072,(R u98 Z2148 98),Z3849,Z1072⟩,⟨(R u18 Z1306 18),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z4007,(R u18 Z1306 18)⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2872,Z4163⟩,⟨Z924,(R u34 Z1922 34),(R Z3229 u128 128),Z924⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3913,(R u82 Z1120 82)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R u98 (R u82 Z2587 82) 98),Z4029,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z511 u66 66),Z1763,(R u57 Z2922 57),(R Z511 u66 66)⟩,⟨Z966,(R u48 Z2013 48),Z3498,Z966⟩,⟨(R u32 Z1191 32),Z2253,Z3936,(R u32 Z1191 32)⟩,⟨(R u32 Z1411 32),Z2655,Z4053,(R u32 Z1411 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1424,Z2673,Z4060⟩,⟨Z532,Z1770,Z2965,Z532⟩,⟨(R u18 Z972 18),(R u48 Z2025 48),Z3546,(R u18 Z972 18)⟩,⟨(R u32 Z1202 32),Z2269,Z3943,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4110⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 Z1813 34),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1032,Z2094,Z3765,Z1032⟩,⟨Z1264,(R u45 Z2337 45),Z3984,Z1264⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u32 Z1516 32),Z2779,Z4149⟩,⟨(R u82 Z902 82),(R u45 Z1872 45),(R u125 (R (R Z3175 u109 109) u121 121) 125),(R u82 Z902 82)⟩,⟨(R u18 Z1082 18),(R u98 Z2158 98),Z3896,(R u18 Z1082 18)⟩,⟨(R u82 Z1328 82),(R u57 Z2499 57),Z4014,(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u1 Z420 1)⟩,⟨Z937,(R u98 Z1943 98),Z3328,Z937⟩,⟨(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R u48 Z2224 48),Z3920,(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4036,(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1436,Z2681,Z4079⟩,⟨(R u80 Z604 80),Z1789,(R u57 Z2972 57),(R u80 Z604 80)⟩,⟨(R u18 Z985 18),(R u48 Z2031 48),Z3613,(R u18 Z985 18)⟩,⟨Z1218,(R u45 Z2285 45),Z3949,Z1218⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1494 u77 77) u95 95),Z2733,Z4117⟩,⟨Z830,(R u98 Z1828 98),Z3111,Z830⟩,⟨Z1043,(R u34 Z2119 34),Z3800,Z1043⟩,⟨(R Z1286 u121 121),(R u48 Z2343 48),Z3994,(R Z1286 u121 121)⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1536,Z2787,Z4153⟩,⟨(R u82 Z909 82),Z1905,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z909 82)⟩,⟨(R u18 Z1089 18),Z2170,Z3902,(R u18 Z1089 18)⟩,⟨Z1337,(R u34 (R u18 Z2551 18) 34),Z4018,Z1337⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1739 98),Z2904,(R u65 Z441 65)⟩,⟨Z950,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3428,Z950⟩,⟨(R u71 Z1161 71),(R u48 Z2235 48),Z3924,(R u71 Z1161 71)⟩,⟨(R u32 Z1399 32),(R (R Z2642 u119 119) u123 123),Z4043,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1446 u96 96),Z2696,Z4095⟩,⟨(R u45 Z637 45),(R Z1795 u97 97),Z3007,(R u45 Z637 45)⟩,⟨(R u82 Z1000 82),Z2053,Z3637,(R u82 Z1000 82)⟩,⟨Z1235,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3955,Z1235⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u32 Z1503 32),Z2755,Z4122⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1053,(R u34 Z2132 34),Z3823,Z1053⟩,⟨(R u18 Z1299 18),Z2375,Z4004,(R u18 Z1299 18)⟩⟩,⟨⟨(R u71 Z349 71),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2799,Z4158⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u125 Z3208 125),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1109 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3910,(R u82 Z1109 82)⟩,⟨Z1349,(R u98 (R u82 Z2577 82) 98),Z4026,Z1349⟩⟩,⟨⟨Z491,Z1752,(R (R Z2910 u119 119) u128 128),Z491⟩,⟨Z962,(R u71 Z1991 71),Z3493,Z962⟩,⟨(R u32 Z1184 32),(R u48 Z2242 48),Z3932,(R u32 Z1184 32)⟩,⟨Z1404,Z2652,Z4048,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1455,Z2706,Z4106⟩,⟨(R (R Z695 u16 16) u142 142),(R u34 Z1801 34),Z3085,(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1012 82),(R u57 Z2067 57),Z3644,(R u82 Z1012 82)⟩,⟨(R u57 Z1248 57),(R u48 (R u45 Z2331 45) 48),Z3960,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u32 Z1512 32),Z2767,Z4143⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z1860 45),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1074,(R u98 Z2151 98),Z3854,Z1074⟩,⟨(R u82 Z1316 82),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),Z4008,(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 (R u71 Z388 71) 80),(R u34 (R u1 Z1663 1) 34),Z2875,Z4164⟩,⟨Z926,(R u98 Z1936 98),Z3317,Z926⟩,⟨Z1129,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3914,Z1129⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2594,Z4030,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z515,Z1765,(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),Z515⟩,⟨Z967,(R u48 Z2016 48),Z3500,Z967⟩,⟨(R u32 Z1196 32),Z2257,Z3938,(R u32 Z1196 32)⟩,⟨(R u32 Z1412 32),Z2656,Z4054,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1428,Z2678,Z4061⟩,⟨(R Z533 u15 15),Z1777,(R u57 Z2966 57),(R Z533 u15 15)⟩,⟨(R u18 Z974 18),(R u48 Z2026 48),Z3561,(R u18 Z974 18)⟩,⟨Z1205,(R Z2271 u112 112),Z3944,Z1205⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4112⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1814 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1037,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3774,Z1037⟩,⟨Z1267,(R u45 Z2339 45),Z3985,Z1267⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),Z1525,Z2781,Z4150⟩,⟨(R u82 Z903 82),Z1875,Z3177,(R u82 Z903 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3899,(R u18 Z1083 18)⟩,⟨(R u82 Z1329 82),Z2511,Z4015,(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u1 Z421 1)⟩,⟨Z938,(R u98 Z1948 98),Z3357,Z938⟩,⟨(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),(R u48 Z2228 48),Z3921,(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4038,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1440,Z2682,Z4081⟩,⟨(R u80 Z610 80),Z1790,Z2991,(R u80 Z610 80)⟩,⟨(R u82 Z997 82),Z2040,Z3632,(R u82 Z997 82)⟩,⟨Z1224,(R u45 Z2294 45),Z3950,Z1224⟩⟩,⟨⟨(R u1 Z213 1),Z1500,(R u125 Z2735 125),Z4118⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z3112,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1044,(R u34 Z2122 34),Z3813,Z1044⟩,⟨Z1288,(R u48 Z2344 48),Z3995,Z1288⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1545,Z2793,Z4154⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),Z2174,Z3904,(R u18 Z1094 18)⟩,⟨Z1341,(R u34 (R u18 Z2557 18) 34),Z4020,Z1341⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),(R u65 Z452 65)⟩,⟨Z952,(R (R (R (R Z1982 u7 7) u47 47) u55 55) u167 167),Z3488,Z952⟩,⟨(R u71 Z1167 71),(R u48 Z2236 48),Z3926,(R u71 Z1167 71)⟩,⟨(R u32 Z1400 32),(R (R Z2645 u119 119) u123 123),Z4044,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1447,Z2697,Z4099⟩,⟨(R u45 Z638 45),(R Z1796 u97 97),(R Z3015 u121 121),(R u45 Z638 45)⟩,⟨(R u82 Z1007 82),Z2056,Z3639,(R u82 Z1007 82)⟩,⟨(R u57 Z1239 57),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3956,(R u57 Z1239 57)⟩⟩,⟨⟨Z288,(R u32 Z1504 32),Z2757,Z4123⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1063,(R u34 Z2134 34),Z3847,Z1063⟩,⟨(R u18 Z1302 18),(R (R Z2376 u109 109) u112 112),Z4005,(R u18 Z1302 18)⟩⟩,⟨⟨(R (R (R Z377 u7 7) u16 16) u136 136),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2804,Z4160⟩,⟨Z917,(R u34 Z1917 34),(R u125 Z3211 125),Z917⟩,⟨(R u82 Z1113 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3911,(R u82 Z1113 82)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z4027,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z492,Z1753,(R Z2911 u128 128),Z492⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),Z3495,Z963⟩,⟨(R u32 Z1187 32),Z2247,Z3934,(R u32 Z1187 32)⟩,⟨(R u32 Z1406 32),Z2653,Z4049,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1464,Z2707,Z4107⟩,⟨(R u80 Z709 80),(R u34 Z1802 34),Z3086,(R u80 Z709 80)⟩,⟨Z1023,(R u57 (R u45 Z2070 45) 57),Z3661,Z1023⟩,⟨(R u57 Z1251 57),(R u48 (R u45 Z2332 45) 48),Z3981,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z329 71),(R u32 Z1513 32),Z2768,Z4144⟩,⟨(R u18 Z890 18),(R u45 Z1866 45),(R u127 (R u125 Z3152 125) 127),(R u18 Z890 18)⟩,⟨Z1076,(R u98 Z2152 98),Z3866,Z1076⟩,⟨(R u82 Z1319 82),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),Z4009,(R u82 Z1319 82)⟩⟩,⟨⟨(R u80 Z394 80),(R u34 (R u1 Z1666 1) 34),Z2878,Z4167⟩,⟨Z934,(R u98 Z1937 98),Z3318,Z934⟩,⟨Z1130,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3916,Z1130⟩,⟨Z1369,Z2597,Z4032,Z1369⟩⟩,⟨⟨Z520,Z1766,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z520⟩,⟨Z969,(R u48 Z2019 48),Z3517,Z969⟩,⟨(R u32 Z1197 32),Z2258,Z3939,(R u32 Z1197 32)⟩,⟨(R u32 Z1413 32),Z2665,Z4057,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1429,Z2679,Z4063⟩,⟨(R Z534 u15 15),Z1778,(R u57 Z2968 57),(R Z534 u15 15)⟩,⟨(R u18 Z981 18),(R u48 Z2028 48),Z3587,(R u18 Z981 18)⟩,⟨Z1212,(R Z2275 u112 112),Z3945,Z1212⟩⟩,⟨⟨(R u1 Z200 1),(R u125 Z1480 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4113⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u80 Z814 80)⟩,⟨Z1038,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3794,Z1038⟩,⟨Z1273,(R u48 Z2341 48),Z3986,Z1273⟩⟩,⟨⟨(R u71 Z336 71),Z1532,Z2782,Z4151⟩,⟨(R u82 Z906 82),Z1881,Z3194,(R u82 Z906 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3900,(R u18 Z1087 18)⟩,⟨(R u82 Z1331 82),(R (R Z2538 u97 97) u121 121),Z4016,(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1736 98),Z2897,(R u1 Z423 1)⟩,⟨Z940,Z1955,Z3359,Z940⟩,⟨Z1156,(R u48 Z2229 48),Z3922,Z1156⟩,⟨Z1394,Z2630,Z4039,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1441 u96 96),Z2690,Z4091⟩,⟨(R Z615 u75 75),Z1792,Z3003,(R Z615 u75 75)⟩,⟨(R u82 Z998 82),Z2043,Z3633,(R u82 Z998 82)⟩,⟨Z1227,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3953,Z1227⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u32 Z1501 32),(R Z2749 u119 119),Z4119⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z3113,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1046,(R u34 Z2125 34),Z3816,Z1046⟩,⟨(R u18 Z1290 18),(R u48 Z2345 48),Z3996,(R u18 Z1290 18)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1546,Z2794,Z4156⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z912 82)⟩,⟨(R u82 Z1103 82),Z2185,Z3906,(R u82 Z1103 82)⟩,⟨Z1343,(R u34 (R u18 Z2560 18) 34),Z4022,Z1343⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),(R (R Z455 u75 75) u77 77)⟩,⟨Z960,(R (R (R (R Z1983 u7 7) u47 47) u55 55) u167 167),Z3489,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2240 48),Z3928,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1401 32),(R (R Z2646 u119 119) u123 123),Z4045,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1452,Z2699,Z4101⟩,⟨Z671,Z1799,(R Z3016 u121 121),Z671⟩,⟨(R u82 Z1009 82),(R Z2059 u112 112),Z3641,(R u82 Z1009 82)⟩,⟨(R u57 Z1242 57),Z2329,Z3957,(R u57 Z1242 57)⟩⟩,⟨⟨Z293,Z1507,Z2761,Z4141⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1064,(R u98 Z2145 98),Z3848,Z1064⟩,⟨(R u18 Z1303 18),(R (R Z2377 u109 109) u112 112),Z4006,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R (R Z378 u7 7) u16 16) u136 136),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2859,Z4161⟩,⟨Z922,(R u34 Z1918 34),(R u125 Z3212 125),Z922⟩,⟨(R u82 Z1115 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3912,(R u82 Z1115 82)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),Z4028,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z509 u66 66),Z1754,(R u57 Z2920 57),(R Z509 u66 66)⟩,⟨Z964,Z2011,Z3496,Z964⟩,⟨(R u32 Z1190 32),Z2252,Z3935,(R u32 Z1190 32)⟩,⟨(R u32 Z1407 32),Z2654,Z4051,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2710,Z4108⟩,⟨(R Z722 u77 77),(R u34 Z1810 34),Z3087,(R Z722 u77 77)⟩,⟨Z1025,(R u57 (R u45 Z2076 45) 57),Z3726,Z1025⟩,⟨(R u57 Z1254 57),(R u48 (R u45 Z2333 45) 48),Z3982,(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z330 71),(R u32 Z1514 32),Z2776,Z4145⟩,⟨(R u18 (R Z900 u2 2) 18),(R u45 Z1867 45),(R u127 (R u125 Z3154 125) 127),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3868,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),Z4010,(R u82 Z1323 82)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z406⟩,⟨Z935,(R u98 Z1938 98),Z3325,Z935⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3917,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4033,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z522,Z1768,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),Z522⟩,⟨Z970,(R u48 Z2020 48),Z3521,Z970⟩,⟨(R u32 Z1199 32),Z2259,Z3941,(R u32 Z1199 32)⟩,⟨Z1418,Z2670,Z4058,Z1418⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
