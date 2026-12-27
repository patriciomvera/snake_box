import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s1779119 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68727597867123) (lf 141838208024582) (lf 141838208024582)) (node (lf 56628540203047) (lf 3424599) (lf 56628540203047) (lf 56628540203047)) (node (lf 1515681) (lf 136351925076026) (lf 1515681) (lf 1515681)) (lf 14832853149)) (node (node (lf 24740957921293) (lf 2072796) (lf 24740957921293) (lf 24740957921293)) (node (lf 1360112928808026126) (lf 3424627) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 129207314768011) (lf 1884262) (lf 129207314768011) (lf 129207314768011)) (lf 1612345848116297798)) (node (node (lf 14161240211) (lf 3375377) (lf 14161240211) (lf 14161240211)) (node (lf 102816619585683) (lf 117657408552976) (lf 102816619585683) (lf 102816619585683)) (node (lf 63227757748243) (lf 138555109113976) (lf 63227757748243) (lf 63227757748243)) (lf 15973834922)) (node (node (lf 6107144219) (lf 3309875) (lf 6107144219) (lf 6107144219)) (node (lf 8120639543) (lf 136349911810076) (lf 8120639543) (lf 8120639543)) (lf 8120901705) (lf 13577380161132188794928))) (node (node (node (lf 9799024774) (lf 66528306077753) (lf 9799024774) (lf 9799024774)) (node (lf 126455515504774) (lf 3490139) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 126458199326806) (lf 1630279) (lf 1630279)) (lf 1827031)) (node (node (lf 139279) (lf 8658067577) (lf 139279) (lf 139279)) (node (lf 62125695688749) (lf 3375485) (lf 62125695688749) (lf 62125695688749)) (node (lf 183623811153934) (lf 2031736) (lf 183623811153934) (lf 183623811153934)) (lf 15973802182)) (node (node (lf 188423) (lf 3440927) (lf 188423) (lf 188423)) (node (lf 133053390676114) (lf 128652524994576) (lf 133053390676114) (lf 133053390676114)) (lf 133055269986450) (lf 68727060930605)) (node (node (lf 6107389979) (lf 3506487) (lf 6107389979) (lf 6107389979)) (node (lf 16644513974) (lf 136351119769646) (lf 16644513974) (lf 16644513974)) (lf 1558296054712647706) (lf 132507124760752))) (node (node (node (lf 11208351879) (lf 13872528070709319761976) (lf 11208351879) (lf 11208351879)) (node (lf 58827026554891) (lf 3424615) (lf 58827026554891) (lf 58827026554891)) (node (lf 6912794631) (lf 136353804124246) (lf 6912794631) (lf 6912794631)) (lf 14832836817)) (node (node (lf 385039) (lf 3293443) (lf 385039) (lf 385039)) (node (lf 16174686383) (lf 3383707) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 138553901154406) (lf 7583965201) (lf 7583965201)) (lf 66527500754985)) (node (node (lf 5838921751) (lf 3178789) (lf 5838921751) (lf 5838921751)) (node (lf 1396146674501828646) (lf 138548129792016) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 1540278906820018198) (lf 16040943847)) (node (node (lf 19193348118) (lf 3506491) (lf 19193348118) (lf 19193348118)) (node (lf 172627285327898) (lf 136351656640566) (lf 172627285327898) (lf 172627285327898)) (lf 999920078253867162) (lf 1666395641519816786))) (node (node (node (lf 2885902347) (lf 14020102025498824900700) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 3375473) (lf 1433647) (lf 1433647)) (node (lf 6107537483) (lf 128657491050586) (lf 6107537483) (lf 6107537483)) (lf 122060556337312)) (node (node (lf 6493974569610265067656) (lf 3482023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 63225878470707) (lf 3506559) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728595) (lf 133057014022256) (lf 1728595) (lf 1728595)) (lf 58830516477995)) (node (node (lf 1269787) (lf 3408175) (lf 1269787) (lf 1269787)) (node (lf 101167352135830) (lf 1277980) (lf 101167352135830) (lf 101167352135830)) (lf 999917328870719638) (lf 62129722499121)) (node (node (lf 1319069) (lf 3178821) (lf 1319069) (lf 1319069)) (node (lf 2072763) (lf 1523770) (lf 2072763) (lf 2072763)) (lf 68725718605901) (lf 1990866)))) (node (node (node (node (lf 1138823) (lf 68727597867093) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764806) (lf 3490135) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1450145) (lf 138550948364346) (lf 1450145) (lf 1450145)) (lf 16980353181)) (node (node (lf 10470137994) (lf 3129472) (lf 10470137994) (lf 10470137994)) (node (lf 1071953480082833550) (lf 3375481) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14631395466) (lf 1917034) (lf 14631395466) (lf 14631395466)) (lf 1612345848116297766)) (node (node (lf 14161436819) (lf 3490065) (lf 14161436819) (lf 14161436819)) (node (lf 133603213631667) (lf 119856431841296) (lf 133603213631667) (lf 133603213631667)) (lf 133605361377491) (lf 15772237994)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 138548935098396) (lf 8120639541) (lf 8120639541)) (lf 16711885015) (lf 13577380161131920359472))) (node (node (node (lf 1105927) (lf 13872528070710125199448) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 3539291) (lf 1400875) (lf 1400875)) (node (lf 5839069255) (lf 128657222615126) (lf 5839069255) (lf 5839069255)) (lf 14967070935)) (node (node (lf 3154255887) (lf 8658067569) (lf 3154255887) (lf 3154255887)) (node (lf 62125695688745) (lf 3391869) (lf 62125695688745) (lf 62125695688745)) (node (lf 183623811121166) (lf 2064508) (lf 183623811121166) (lf 183623811121166)) (lf 15973802150)) (node (node (lf 450583) (lf 3473695) (lf 450583) (lf 450583)) (node (lf 3825639475) (lf 131951059927056) (lf 3825639475) (lf 3825639475)) (lf 133055538421906) (lf 16175194347)) (node (node (lf 837755303000948874) (lf 3522871) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (lf 1558296054712582170) (lf 16174940336))) (node (node (node (lf 11208417415) (lf 2040024) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383498) (lf 3457383) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14362927238) (lf 138552827412566) (lf 14362927238) (lf 14362927238)) (lf 14832836769)) (node (node (lf 44533509398543) (lf 3326211) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174686353) (lf 3408255) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 131957099724906) (lf 62127843418129) (lf 62127843418129)) (lf 66528037642313)) (node (node (lf 118209782145171) (lf 3326245) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396146674501828630) (lf 102265050841116) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 999917878962176198) (lf 16040943791)) (node (node (lf 19193348110) (lf 3522875) (lf 19193348110) (lf 19193348110)) (node (lf 1414162721943142426) (lf 138550679928886) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 999920078253801626) (lf 1666395641519816754))) (node (node (node (lf 13624369291) (lf 1711438235534524524) (lf 13624369291) (lf 13624369291)) (node (lf 1360113478899417126) (lf 3457393) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 7181393995) (lf 131956025983066) (lf 7181393995) (lf 7181393995)) (lf 122060287901856)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 63225610002451) (lf 3539327) (lf 63225610002451) (lf 63225610002451)) (node (lf 50033618231379) (lf 136355548954736) (lf 50033618231379) (lf 50033618231379)) (lf 1630362445917274154)) (node (node (lf 1946378259) (lf 3457327) (lf 1946378259) (lf 1946378259)) (node (lf 101167352037526) (lf 126454307012636) (lf 101167352037526) (lf 101167352037526)) (lf 1777753) (lf 62129454063665)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 2072733) (lf 126456320278586) (lf 2072733) (lf 2072733)) (lf 68725718605853) (lf 1990834)))) (node (node (node (node (lf 1204359) (lf 68727597867061) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 3539287) (lf 127005875364007) (lf 127005875364007)) (node (lf 12349472928) (lf 119861129461846) (lf 12349472928) (lf 12349472928)) (lf 138553297944732)) (node (node (lf 1171471) (lf 1958111) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (node (lf 15705137290) (lf 1966192) (lf 15705137290) (lf 15705137290)) (lf 1612345848116068390)) (node (node (lf 1237015) (lf 3522833) (lf 1237015) (lf 1237015)) (node (lf 133602945163411) (lf 1179664) (lf 133602945163411) (lf 133602945163411)) (lf 133605092909203) (lf 68727060930667)) (node (node (lf 6107127827) (lf 3424567) (lf 6107127827) (lf 6107127827)) (node (lf 8120639529) (lf 1425454) (lf 8120639529) (lf 8120639529)) (lf 16644776150) (lf 16175186096))) (node (node (node (lf 2617368583) (lf 13872528070710125199416) (lf 2617368583) (lf 2617368583)) (node (lf 58827026571307) (lf 3318163) (lf 58827026571307) (lf 58827026571307)) (node (lf 6912925767) (lf 131955757547606) (lf 6912925767) (lf 6912925767)) (lf 14967087321)) (node (node (lf 3154239499) (lf 8658034801) (lf 3154239499) (lf 3154239499)) (node (lf 62125695688721) (lf 3416479) (lf 62125695688721) (lf 62125695688721)) (node (lf 183623408467982) (lf 128658296356966) (lf 183623408467982) (lf 183623408467982)) (lf 15503769766)) (node (node (lf 712727) (lf 3490079) (lf 712727) (lf 712727)) (node (lf 7852171315) (lf 133050571571216) (lf 7852171315) (lf 7852171315)) (lf 1540279456911474710) (lf 16175194343)) (node (node (lf 1812127759) (lf 3391803) (lf 1812127759) (lf 1812127759)) (node (lf 172627285393450) (lf 117659958689846) (lf 172627285393450) (lf 172627285393450)) (lf 1558295504352788506) (lf 1990771))) (node (node (node (lf 13355901063) (lf 2039992) (lf 13355901063) (lf 13355901063)) (node (lf 102266259726474) (lf 3391851) (lf 102266259726474) (lf 102266259726474)) (node (lf 15436669062) (lf 1785946) (lf 15436669062) (lf 15436669062)) (lf 122060556402896)) (node (node (lf 10035244958226898321416) (lf 3350935) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 3441023) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 136355146301546) (lf 62127843385361) (lf 62127843385361)) (lf 66528037642281)) (node (node (lf 3825393673) (lf 3326247) (lf 3825393673) (lf 3825393673)) (node (lf 1396146674501730326) (lf 117658213859356) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 999917878962176150) (lf 16040911023)) (node (node (lf 19193315342) (lf 3350935) (lf 19193315342) (lf 19193315342)) (node (lf 12550824107) (lf 117660227125306) (lf 12550824107) (lf 12550824107)) (lf 1810525) (lf 1666395641519685682))) (node (node (node (lf 13624500363) (lf 1711438235534524508) (lf 13624500363) (lf 13624500363)) (node (lf 1360113478899417102) (lf 3482023) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 6107521035) (lf 136354072559706) (lf 6107521035) (lf 6107521035)) (lf 63229100089443)) (node (node (lf 3422773267) (lf 3547567) (lf 3422773267) (lf 3422773267)) (node (lf 11289668611578937106450) (lf 85771570872336) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 63228026216531) (lf 138554572243056) (lf 63228026216531) (lf 63228026216531)) (lf 1630361895557480490)) (node (node (lf 1946378251) (lf 3522863) (lf 1946378251) (lf 1946378251)) (node (lf 100617260679318) (lf 128653330300956) (lf 100617260679318) (lf 100617260679318)) (lf 8120901719) (lf 13577380161132188991568)) (node (node (lf 160532187676712) (lf 3408207) (lf 160532187676712) (lf 160532187676712)) (node (lf 16912957596) (lf 128655343566906) (lf 16912957596) (lf 16912957596)) (lf 68725718491165) (lf 16309174450)))) (node (node (node (node (lf 1204363) (lf 2039929) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 3391835) (lf 100067236438150) (lf 100067236438150)) (node (lf 178126521466952) (lf 1753174) (lf 178126521466952) (lf 178126521466952)) (lf 1827035)) (node (node (lf 3154255887) (lf 1949918) (lf 3154255887) (lf 3154255887)) (node (lf 26941189365777) (lf 3187075) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448843) (lf 1982578) (lf 5436448843) (lf 5436448843)) (lf 1612345298024710182)) (node (node (lf 188435) (lf 3408159) (lf 188435) (lf 188435)) (node (lf 102266796662930) (lf 126453501706256) (lf 102266796662930) (lf 102266796662930)) (lf 119861130453138) (lf 68727060930637)) (node (node (lf 6107127819) (lf 3473719) (lf 6107127819) (lf 6107127819)) (node (lf 16711622839) (lf 131953073193006) (lf 16711622839) (lf 16711622839)) (lf 1558296054712647754) (lf 132507124760752))) (node (node (node (lf 11208302727) (lf 13872528070710125068344) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 3514795) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839052807) (lf 133055269191766) (lf 5839052807) (lf 5839052807)) (lf 14967087265)) (node (node (lf 3154239495) (lf 3162371) (lf 3154239495) (lf 3154239495)) (node (lf 11879702673) (lf 3359103) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 133056342933606) (lf 1712209) (lf 1712209)) (lf 66528037642343)) (node (node (lf 5838921751) (lf 3522847) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 136349106503696) (lf 1499191) (lf 1499191)) (lf 1540279456911376406) (lf 16175194287)) (node (node (lf 157231907782670) (lf 3473723) (lf 157231907782670) (lf 157231907782670)) (node (lf 172627285393434) (lf 1490998) (lf 172627285393434) (lf 172627285393434)) (lf 999920078253867210) (lf 63228563054643))) (node (node (node (lf 13356032135) (lf 16711876792) (lf 13356032135) (lf 13356032135)) (node (lf 3288703019) (lf 3457387) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 126458467762266) (lf 1663051) (lf 1663051)) (lf 122060556402848)) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 63225610018867) (lf 3473791) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174948497) (lf 138554169589866) (lf 16174948497) (lf 16174948497)) (lf 1925227)) (node (node (lf 5972877321) (lf 3309867) (lf 5972877321) (lf 5972877321)) (node (lf 101167352135846) (lf 119857237147676) (lf 101167352135846) (lf 101167352135846)) (lf 999917878962077846) (lf 1080995317913796782)) (node (node (lf 157231907782670) (lf 3547567) (lf 157231907782670) (lf 157231907782670)) (node (lf 1532061) (lf 119859250413626) (lf 1532061) (lf 1532061)) (lf 68725718605909) (lf 1666395090623021106))) (node (node (node (lf 15944059559947) (lf 1711438235534458972) (lf 15944059559947) (lf 15944059559947)) (node (lf 1360113478899384334) (lf 3391859) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 58829979607051) (lf 138553095848026) (lf 58829979607051) (lf 58829979607051)) (lf 57731273482311)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 11289920813158069854226) (lf 102264245534736) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 50033618214931) (lf 136355683172466) (lf 50033618214931) (lf 50033618214931)) (lf 15973834954)) (node (node (lf 3959660571) (lf 3162419) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 131951865233436) (lf 1515577) (lf 1515577)) (lf 8120901717) (lf 13577380161132188991536)) (node (node (lf 1368103) (lf 3457359) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 131953878499386) (lf 1515697) (lf 1515697)) (lf 16980353243) (lf 16309174450)))))
set_option maxRecDepth 65536 in
private def p1779119 : Prog := (q (q (q (q (q (q (q (q (w 0x82a1a1c06900e1 0xabc1114345835e 0xac4157423f847e 0xa4e11c8292855f) (w 0x88c157c2af0545 0x93a1a2c3450563 0xa3c121424f847a 0xd1e15c82228487)) (q (w 0x92a1a4c24d0476 0x3621a5c25b053a 0x1fc06e434d808a 0xd460348072869f) (w 0x2fc12882a704bd 0x81410d40bf80fa 0xd2c039425f8452 0xd5614e827e86a7))) (q (q (w 0x9c211bc23704c9 0xab413642658476 0xa221acc24706af 0x8d413d426584ca) (w 0x94e1298107046b 0x96a15ac2b50445 0x8ec134435b8472 0xa06152828084d3)) (q (w 0xd7e0a7835d8492 0x88c12d829d056d 0x9721b0c09f04b7 0xa1404f825d847a) (w 0x8ee11d824c850b 0xa1a131c35704c5 0xd541254363855a 0xd7c03a43658256)))) (q (q (q (w 0xda60d781a486cf 0xdae17d805f05b5 0x93415cc28f0571 0xdb61a48074849b) (w 0x3c211cc2390535 0xa94150436f811e 0xdc615182108543 0x944117c2a7045d)) (q (w 0x244128c07d0002 0xab414f408d811a 0xa7e04780a08123 0xa9e180808f05d1) (w 0x69a11ec23d04e5 0x6bc1b842738102 0x34613180d085d3 0x9bc131c29d052d))) (q (q (w 0xdc605c80ee852f 0x3c21b9c08f0375 0xa5e04781bb052e 0x3b214ac2ad0529) (w 0x71410f4375847a 0xde608a815886ef 0x5521bdc1c503c1 0xa9414841938326)) (q (w 0x64e0c981708523 0x83a06ec0b501b9 0x8bc13c42a582ba 0x1f2117c1070002) (w 0x134038407d84a6 0x9e606181fe84a7 0x1ca1bec2ad048d 0xabc107437f86b2))))) (q (q (q (q (w 0xabe100820f8446 0x88c0b383630565 0x94c1ac80f082cf 0x6c092435980be) (w 0xa1a1c0c17102de 0x4ec117428786fa 0xadc111413b827e 0x5aa15bc29d027f)) (q (w 0x1c21bec11b00c2 0x934039438380be 0xe16018824d8446 0xa0a1c3c0c303f5) (w 0x1d2134c0d304d2 0x1c21c4c14d06ba 0xd7c038438b8692 0xe36159822286bf))) (q (q (w 0xe46155838f855a 0x53c11182b90505 0xaac15682b28573 0xab61c882188557) (w 0x65213dc27b020d 0xa3c1414195825e 0xace02882b88507 0x87e11182ab043d)) (q (w 0x552135c27704d5 0xa6a00ac153002a 0xaae0ee829b856e 0x5600a811502a5) (w 0x35c06c80130111 0x4560e582268027 0x842038c05100e1 0x6bc0d042b18562)))) (q (q (q (w 0xae60e882268343 0x6a40d580170225 0x9b61c7826c8227 0x1a4079438f81e2) (w 0xe4e034816a81e7 0x41e083823504a9 0x9fc14e824b00e5 0x9560c38226846b)) (q (w 0x34a144c28f0511 0x7409140d380a2 0x3ba091c1c1037e 0xadc13f426d84da) (w 0xa3e014836c84ff 0x85a14ec02900e5 0x62c0c9421781ce 0x64e11880008317))) (q (q (w 0x88a000c2330001 0x9dc12242238576 0x64e14681928463 0x4b2000c2750001) (w 0xd540b6815100da 0xad409f83630502 0xd8c13e406d871a 0x51c02181fa8467)) (q (w 0x5d40cc414783f2 0x9d61b1838c848b 0x8720b3c11b02cd 0xa6c0f042778722) (w 0xd1c11d825283c3 0xa36014807484fb 0x184038429b809a 0xade0e6822680e3)))))) (q (q (q (q (q (w 0xa3a15dc17b06f9 0xdfc078428f809a 0x7f609c81fc86fb 0xa409882350251) (w 0x87e0e2821e846b 0x9f20f0c1c503c1 0x80413b427d80c2 0x1be1ae806e84ef)) (q (w 0xe221a6c0b50699 0x9321aec15d009a 0x71c03e424d8052 0x2940f1407d8392) (w 0x84406f8209020a 0xa8c10582990546 0x726026836c838f 0x826030817b02d1))) (q (q (w 0x86210dc1c50435 0x2cc0824219838a 0x866100821886ff 0x82612383630411) (w 0x1c020812502e5 0x21a003c3810292 0x1060d581a9002e 0xde01b805700e9)) (q (w 0x15e15a82a103e1 0x21a092c1d7044d 0x4f40a640118022 0x5ce11f82e88293) (w 0x35a0d4c26501e1 0x18411a41d7816a 0x814101807c83e3 0x9960318168846b)))) (q (q (q (w 0x64a01ec03d017d 0xd9a05fc06500ce 0x18403942e9809a 0x97403f809e86cf) (w 0xe260e782268703 0xafa068c0d101dd 0x8541944391815a 0xe5e12e809a872b)) (q (w 0x26c076807f03ad 0x3720ebc25d047a 0x8412840dd80fe 0x6740f9401f803e) (w 0x10c07c80c68043 0x51a1ccc1fb03f2 0x434095439b830e 0x96e12d80a0873b))) (q (q (w 0xd821cfc03106d9 0x17c16f43618102 0xdd411143a185fe 0x8ce119812886eb) (w 0xb321d1c1d5044d 0xe21d2c2d10402 0x46409d40238046 0x6bc0ef4039823a)) (q (w 0x6e00d806a8233 0xaaa035c11b02d5 0x99208ec22b038a 0x74c113413b827a) (w 0xaae0bf822083a7 0x36c06b803f0191 0x35e02682ec807f 0xdda176c22b06f5))))) (q (q (q (q (w 0x8b41a243778456 0xabe11482ae868b 0x8620e3c22d038d 0x7440914219845a) (w 0x68e0ce81a286f7 0x2221d3c10d0349 0xd02002c0c9000a 0x252044c331035e)) (q (w 0x760e081bf003a 0x25618782010625 0x70a064c11b0379 0x4d403e41218242) (w 0xc9c100832a80fb 0x80419c41358652 0x50c0fc41bf867a 0x17402d80008663))) (q (q (w 0x16e0ae81488003 0x9da1a0c15d0689 0x7f40b442778452 0xea61a3828903fb) (w 0xd441d5c05f05ad 0x81c1ca435180e6 0x23c02f82dc840f 0x91c1ab80ed01de)) (q (w 0x1a41d540ed86a2 0x84c0c882208757 0x81e10380ff03d6 0x7921d6c1cd0081) (w 0x13417a41e5839e 0x35e02580d6875f 0x4fa1cbc3970445 0xc409643b18456)))) (q (q (q (w 0x1d21dac10d0767 0xb40c943b78062 0x8ac09881e08773 0x5ae0d4816a83c3) (w 0x20a0d4c02700e5 0x3604d809d001a 0x772041c1170725 0x17c16a4393846a)) (q (w 0x7f61b181fc8777 0x9321dec2390761 0x46c14b43bf80be 0xdd60478374852f) (w 0xee211ac0ab0469 0x72c0f3402f805e 0x1de1a4807683cf 0xdca1a6c34d01dd))) (q (q (w 0xd2c05043738236 0x434139434b80ea 0xede02683b684e7 0xc6a1dcc00104f5) (w 0x36a18dc2df00c2 0xdb411180450702 0xf0605a826c8703 0xcd2032c065045d)) (q (w 0x1fc1cb422f854e 0xe5e04083a6854f 0x3ca1d3c10d05b5 0x47c0b640f3811e) (w 0x46c0f8411f80ce 0xe461c882fe83e3 0xbd21e1c2250245 0x9c1b643bb8776))))))) (q (q (q (q (q (q (w 0xe021e3c2c1078b 0xc41c043c9804e 0x93c11880368797 0x8c60138074806f) (w 0x8c21e6c0b30649 0x6a41604231809a 0xede1db8312879f 0x8721e8c2af064d)) (q (w 0x2561898311012a 0xde200ec1cb0039 0x5e06d8159002e 0x56619583d10651) (w 0xcda10ec0e70429 0x1ca1bcc303011e 0x8ec12e80a10032 0x6601683470446))) (q (q (w 0xf3a016c08f054d 0x1401f42a78776 0x17c1c240058026 0xe0c1a182d6870b) (w 0xf4e0e282ac87a3 0xc8204ec3530139 0xdcc16e40218042 0x8b408c42d785ae)) (q (w 0xc9c09a80208233 0x1f2010c0b50646 0x78c102820301ca 0x1f6105821103be) (w 0x114130802f00e9 0x2d406580d9017a 0x33c02b81f30282 0xad41508223049e)))) (q (q (q (w 0x9c0e4402f81be 0xb2a065c3a5017b 0x2f415e41418462 0x77e05e82c88393) (w 0x5040ef821b076d 0x88c154824f0196 0x2f41634205847e 0x5041a282b90417)) (q (w 0x81411180cb049e 0x81605e82cc8283 0x38c072801f0069 0x90402a8049008e) (w 0x2b411f83c7055e 0xc3c160830d004e 0x5060a0831305aa 0x2f616780bd0621))) (q (q (w 0xee41e741418282 0xdc12780490266 0x9c0568223078e 0xb04186815f02c2) (w 0x2f40a0815d05aa 0x67415b820a806f 0x17c017811503be 0x93c10781c904a6)) (q (w 0x81401b82230196 0x174128402f82ba 0x7c01a83cf014e 0x11c02a82430476) (w 0xd1c07180e50092 0xb0401382af06da 0x9ec0be8094803f 0x57c0b083cf0002))))) (q (q (q (q (w 0x7c024823b0552 0x9c1b68347047e 0xc4c16a830f0582 0x1e403d80bd005e) (w 0x4e413c82be8003 0x8ec03a814d004e 0x36200fc3470506 0xebc061802f8202)) (q (w 0x5741674035808a 0xd403a801f004e 0x72411d825300be 0x403c807b068e) (w 0x8ec1c382a6803f 0x1e4000801f068e 0x5fc0a3400180f6 0x607c8000803f))) (q (q (w 0x17c1d783c5057d 0x8ec15382530392 0x1e403d8001068e 0x5bc062801a8003) (w 0xe0a00dc1ff02e2 0x5d40ca4035809a 0x610e8000806f 0x65a023c1650335)) (q (w 0xcac13b817502ca 0xc0c01a82e28093 0x402440558626 0x12610e83270652) (w 0x88202ec10d062d 0xc5409e826502ea 0xb641c683630556 0x3ec18382f9064e)))) (q (q (q (w 0x41a024c04901f2 0xbb40dd800d024e 0xc82006c1c5011e 0x80c00683230572) (w 0x98c0da81af0366 0xac4107823906b6 0xc9417c815d0762 0x33c1958329060e)) (q (w 0x71408c400d81be 0x29e098839c812b 0xf2a05ec0270589 0xe7a061c0a501fe) (w 0x3160248387075e 0x30c08283870019 0xf2006c0490002 0xdd404780f104be))) (q (q (w 0x8fc1548323038a 0xf2065c38d06ae 0xa941ba80f1019a 0x32c189833706f2) (w 0x33c05580a90652 0x8fc15180df03da 0x4141c3838d06ae 0x3419280490002)) (q (w 0xc8201ec0c3018a 0x41406f815d02e6 0x4bc0b083928153 0x6bc0238211041a) (w 0x8e415180a90612 0x41406f83b1047e 0x2240ae82b0808f 0x41406f80470626)))))) (q (q (q (q (q (w 0x226018812a808f 0x3405580470651 0xf415c80010186 0x2d40fd4001864a) (w 0x4541918375001b 0x606280010092 0x88201ec15d0615 0x4024801f803e)) (q (w 0x11e030806e8003 0x12604281d50355 0x94a037c0950641 0xb1a054c30d0742) (w 0xb92055c36b049a 0xd02061c0010712 0xc841928329026a 0x41728049060e))) (q (q (w 0xb9405881e4818b 0x31600080c50163 0x56c08e803706ed 0xbec01a82da806f) (w 0xd417040cb8612 0x472066c3110602 0xcc03a40cf8066 0xafc1d7811d00fa)) (q (w 0x33c03e40e385fa 0xd41b682bd05ba 0x8fc1518299009a 0x1ca067c3470476) (w 0xeec08e807d0066 0xa64067830b0582 0xd1c11d823f0546 0x8fc151829901c6)))) (q (q (q (w 0xce0d783470476 0x6bc01980370079 0x32c0548055019a 0xaa411d807900f6) (w 0xb940e9823f068e 0xe8c0628001070e 0xc8a019c00105ca 0x15608280a500de)) (q (w 0xf40cd812f0239 0xc840d7817302b6 0x8fc14c805501be 0xb940e983290656) (w 0x12419280330002 0xce061800105ca 0x2941e683c90595 0xc941e9832280ab))) (q (q (w 0x65c0ba81350656 0x24005819280df 0x25c049812104ae 0x30405080190296) (w 0x5c01d807f01ea 0x11403980db01b2 0xd1c1b6835b0476 0xc40db80eb027e)) (q (w 0x2601981250796 0x4d410681af0641 0x8fc15183250652 0x9dc0ba81968017) (w 0x37c005401782b6 0x261c382e50012 0xc8419180950649 0x4d410d400b814a))))) (q (q (q (q (w 0x8fc1548323064a 0x240e983870656 0xc941de800a8013 0x1e407e400b8656) (w 0x71408c80a5020a 0xe0c02f834c8033 0xee111823d049e 0x41401d807905c5)) (q (w 0xb72039c3030016 0x2c082803b00f2 0xa64039801905fa 0x661908009047e) (w 0xb7c1d0834d0705 0xbfc111823d049e 0x64005810500f2 0xaa401b400b8012))) (q (q (w 0x2c06f823f02e6 0xc841958323035e 0x3f2005c329064a 0x8d40ee40198012) (w 0x4bc0d7820d03c6 0x58414c82a30336 0xc840b9823f02b6 0xc5404181c2806f)) (q (w 0x4bc0cc81750302 0x75c1b181e30116 0xec4111838d0472 0xc8408280a5035e) (w 0x41402a82e505f2 0xb9201dc2e500f2 0x1e40e980df006e 0x74c00c803b064a)))) (q (q (q (w 0xca419580090016 0xb1405683808013 0x404172807b0062 0x7d405a802e8017) (w 0x16418d818b0272 0x93c0488045053a 0xb2c111838d073e 0xce40df82e700f6)) (q (w 0x2402480330016 0xc640bd81fc8017 0x17c076836f016a 0x661a8824706ae) (w 0x6416e81c505ad 0x661a88247052a 0x9c4165823b0351 0xccc1d0836f00f6))) (q (q (w 0x9c04e402f85fe 0x17c03d82d1015a 0xcf418182e306f2 0xae40f082fc806f) (w 0xee17282bf0722 0xae401883310031 0xe1c172807b0076 0xbc01980090016)) (q (w 0x2c1c382e50572 0xae417280370012 0xe8c004800b070e 0xf2c172400b8012) (w 0x660058105014a 0x37c0ac8017064d 0x2e00580190656 0xe8c005838701f9)))))))) (q (q (q (q (q (q (q (w 0x56c037400b8012 0x3dc005401782b2 0x2e03c800a8033 0x29417c802d0645) (w 0x5a016c105007e 0xb94005802d01be 0x2e00482b90032 0xc540e28069052d)) (q (w 0xbe4192832b0646 0xb9400582b90662 0xe8c00480330032 0x4a004c3290012) (w 0x4e400a400b8042 0xc840ad819d00ae 0x5641918327026a 0xe34048800b01be))) (q (q (w 0xadc0048033022a 0x34079400b8012 0xc52009c223047a 0xbe419180130662) (w 0x2c08a838705ca 0xdba005c0090066 0x4e034824706ae 0x2600483890015)) (q (w 0xe1416c400b81f2 0xb9400480fb05f2 0x5fc00d40178016 0xd417c40198286) (w 0x8ec03c830705b2 0x16a00dc00b068e 0x4ec18a4021808e 0x66416c817502fe)))) (q (q (q (w 0xa240e3812f01f6 0xbe41938347047e 0x574183801f035e 0xc9418383290642) (w 0x6e00580090036 0x4240fb80dd034d 0xb60aa81570272 0xc8c193807f0345)) (q (w 0xa4406f802f807e 0x74c0d782b502e6 0x5c03d80790156 0xefc16740338016) (w 0x2c019830105c2 0xbda019c07b00f2 0xbf416982bf03e2 0x2d41d5826c806b))) (q (q (w 0xee01a81fb006f 0xb6c16381f1062d 0x7c418e403f865a 0x11e19a82e1059e) (w 0x2c01980190075 0x2400b801b03a6 0xbda019c07b00f2 0xb4c15f81f10556)) (q (w 0x74c03d807905fa 0xee0058009002e 0x52c1b48043069d 0x1140aa81570212) (w 0x8ec14882ab07a2 0x1e401d8347056a 0x2400d803302b6 0xa44022802c8077))))) (q (q (q (q (w 0xe3415a838b0122 0xc04170819d00be 0x2ac01d833f066a 0x5c00d81d30016) (w 0xcc0ad807b00f2 0x1fc08080da805b 0x1140ab810906d2 0xad411d829107a2)) (q (w 0x74c0ad8035068e 0xb400c803f008e 0x2c03c807b0066 0x2400b801b03a6) (w 0x14c0bf814a805b 0x56c0ab8153032e 0x37c0d082b10212 0xc8c193802f033a))) (q (q (w 0xbe15a8291035e 0x7ec19880fb006d 0xc8417c8329005e 0x6c0e9800b005a) (w 0x6e1928009002e 0x6f4155811b0629 0x23c1908327033a 0xeaa016c1150646)) (q (w 0xb407d80f10032 0x88c1c6823d052a 0x45419182f9011e 0x2c00482e50002) (w 0x600d83890036 0xc54018801306a1 0x41d180168013 0x53c086832e8003)))) (q (q (q (w 0x58c109400b8292 0x5e01882e48027 0x66114822b0675 0xa1c00dc06902d1) (w 0x8cc035402d8686 0xb14034811b0052 0x4bc09b83150646 0xbc03c819a805f)) (q (w 0x9d400d402f82ea 0x46c034816a8037 0xd6031816a8067 0xea201bc22b043d) (w 0x23c019403b8782 0xb84114838c8067 0x1ac0478363006a 0xea01fc0690236))) (q (q (w 0x1a401f83350452 0xe2417281750426 0x2418c403b8312 0x6241c482e50076) (w 0xe2401982e48013 0x5d40048337063e 0x260c481150312 0x62408a8189005d)) (q (w 0x20412d40098012 0x5409c801a805f 0xc9401b8322802b 0x5200dc00902ea) (w 0x2400c817506f6 0x31a004c1890036 0xc5200ac1fb028a 0x540fc40098012)))))) (q (q (q (q (q (w 0x84c0044015842e 0x406340098656 0x7ec0a282290033 0x3ac0b181f90652) (w 0xcac004818d0012 0x46c047816a8013 0xc5416c832300c6 0x6e0ba838905ca)) (q (w 0x8b40fd81450031 0x3ac19281f90652 0x240c1801b0033 0x6e025834a8013) (w 0x2600481150031 0x661168131059d 0x54004c1890011 0x72c091401581d6))) (q (q (w 0x540b180088067 0x61407b800985f2 0x5407c8008802b 0x56026835e8013) (w 0x53a01bc2690299 0xee0278081050a 0x2d4177804f006d 0x7ec06f80e70272)) (q (w 0x58c10a81f9060e 0xde193821302b6 0x29405980bd0075 0x8740f5810d05de) (w 0x58c0c88321060e 0x73c17281cd02b6 0x58c003403f8426 0x7b40e5803f0426)))) (q (q (q (w 0x1e12a8187006e 0xea01fc08f06b1 0x82201dc10d0056 0xcac16c8071027a) (w 0x1e41778307062a 0x4c10e8007040e 0x8ac1954043806e 0x7340f44045864a)) (q (w 0x12609e816c808f 0x14e01483650519 0xd540a680390251 0x92c087810b0502) (w 0xa403a80530492 0x14e09781288073 0x19202ac0b501a5 0x5e40bb816d023e))) (q (q (w 0x59c087810b06c6 0x15e08d806d071a 0x51c02b813d064d 0xc1c11581230646) (w 0x15a02cc325062a 0xa6c15e4057827a 0x4240d6405b80f6 0x1b610082ac80cb)) (q (w 0x662024c2890091 0x4aa029c35500a6 0x2bc082406f8262 0x8b4194407180f6) (w 0x4f40164073864a 0x1f6114832a805b 0x24600080838652 0x8204ac0f90105))))) (q (q (q (q (w 0x8b40b94021809a 0x1b6114806c813b 0xdf2050c06906dd 0x1f202fc03100be) (w 0xca40c3800102fe 0x2460c3809080fb 0xb2a00cc0190649 0x242054c2cf045a)) (q (w 0xb5203ec07d0442 0x16e0c4807900b6 0x246160827d0579 0x2ae182828f0585) (w 0x16e1a4836700b5 0x1f405580910052 0x40c4807b00f2 0x28417d40918106))) (q (q (w 0x2861238357065a 0x43408d803d0029 0x3cc1854015876a 0x2d4050801505ea) (w 0x7340ff827905ca 0xd5c0308227039e 0xd9c1258355048e 0x13415b800a802b)) (q (w 0x4e400a830f02ba 0x2e1b382490502 0x5b408d835d0615 0xd9c12383630016) (w 0x7341d3400b80c2 0xb540ae822705d2 0xba40e6805c802b 0x2c182815d044e)))) (q (q (q (w 0x63c110400b802a 0x1f403c80910016 0xe2005c22d064a 0xcc054815d009a) (w 0x79a00ac07b00fa 0x1ec09780190206 0x2c1838315002a 0x24110400b80fa)) (q (w 0x24403e800b064e 0xc5401082d88013 0x1f40c4800b860e 0x1200ac00900f2) (w 0x2441c480f90202 0x5400481ed056e 0x16194822d064a 0x2ac002805b0001))) (q (q (w 0x40c4807b00fa 0x2c1934005800a 0x2e01482c48013 0x1ca002c07b000a) (w 0x27200ac0310162 0xc1c042832102ba 0x37c19480b1064a 0x26405780710146)) (q (w 0x40c48225004a 0x5600b800b002a 0x5e18082290605 0x3f419483870011) (w 0x40c4801500fa 0xfc19140098106 0x6604c82f9003a 0xd4137817500a5))))))) (q (q (q (q (q (q (w 0x46c047818901e2 0x640318323060e 0xb6407c82f9003a 0x5403e8009062a) (w 0x1600280b10132 0x23c07d8083071d 0x72004c0050162 0x2200ac0b10132)) (q (w 0xbe400a832300d2 0x1407b807d062a 0x8940c48058800b 0x1cc19580010013) (w 0x56002807d01f2 0x2603e80050011 0xc9a00cc189003d 0x641a3811b0092))) (q (q (w 0xc54195832300d2 0x1cc18383c305f2 0x1403e81890012 0x1cc0004009802a) (w 0x610e80050012 0xb62002c07b06fd 0xb417c40098306 0xc5400c80f9064e)) (q (w 0x624000830701ae 0x561108175030e 0xad40dc829104e5 0x43413f812d005e) (w 0x1a412b80928033 0x1dc04b8067017e 0x66a00fc02f06c2 0x540e9402182c6)))) (q (q (q (w 0x20415b82fa804b 0x23c17c402981aa 0x20a016c0f90646 0x9ca019c02d02c6) (w 0x67406a82670526 0xd602783210102 0x401b82ef075a 0x37c04180450132)) (q (w 0xb401983070646 0xeb401d83208073 0x11400282ef058a 0xcc183815b0132) (w 0x414052802d0002 0xd417740058072 0x20a019c00101be 0x16002802d0426))) (q (q (w 0xb605d80b70119 0x23c17c80f90089 0x8dc01440358646 0x38400a80750492) (w 0xafc1178017004e 0x23c04c807b0086 0x5e01a80050646 0x5c01a80430129)) (q (w 0x3e41794017800a 0x402182f10452 0x5a014c00105d6 0x1401a80290096) (w 0xc9a002c323011e 0x9c00d401783f6 0x417782c50102 0xeb4190401b800a))))) (q (q (q (q (w 0x26400d80278002 0xc1c0c480208037 0xdc02381050066 0x4dc03d80830646) (w 0x264013401b8036 0x8404082ee8043 0x32418a40278002 0xa5401b819d000e)) (q (w 0xc8c010809b04b2 0x1400d80a5004e 0x17c17c401b8106 0x1407c80fb05b2) (w 0x85200dc01b000b 0x14022402181be 0x41cc40058036 0x18c01080d08037))) (q (q (w 0x3e417c80810172 0x88418a83210012 0xae400d832705de 0x140008045002a) (w 0x2415580448013 0x72c00381228013 0x1cc003c0050012 0x26407c801c8013)) (q (w 0x1c0418009000a 0x1401282e4800b 0x3bc0068326800f 0x1ac145823d06e2) (w 0x5d40bf831500c6 0x1c19180fb05b2 0xbe400082ef0442 0x14058400781f2)))) (q (q (q (w 0x88c002c007008a 0x26002836c800f 0xcac18a80570645 0x1400a81870786) (w 0x560c4839a801b 0x8fa00dc0050565 0x1415a401d800a 0x96002838c8043)) (q (w 0xc9a013c005027d 0x7b409a40298662 0xd600283608067 0x7a017c005005d) (w 0x1400c401f800a 0x5600a8326800b 0x5a00cc02b0069 0xbbc010823700aa))) (q (q (w 0xae0e88040802f 0xc1a01bc1a10651 0x2b400c40398052 0x4c02783068033) (w 0xbbc06f80e901aa 0x68c01c403b8002 0x41778081072e 0x1fc032814e807b)) (q (w 0xec183815b009e 0xca41ca80130426 0x1b201dc00105de 0xa403d8329048a) (w 0x4bc0ec82c50026 0xed40948019060e 0x70c0e58117064a 0x9c1aa81870382)))))) (q (q (q (q (w 0xc84017808b006a 0xbbc17280310056 0x12c00f40198002 0xb9401882ef0222) (w 0x40158321036e 0x76c0f58324803f 0xa440d28089025e 0x20401383550042)) (q (w 0xc41778035014a 0xcaa01ac00105ca 0x7c18a82ab0032 0x40158321006a) (w 0xcc01681f28033 0xf401481b1033e 0x84150829105de 0x4c19481110002))) (q (q (w 0xaec07b82d8803f 0x3e4195801f062a 0xd414f830705f2 0xbbc0408005005e) (w 0xd8c003825d0062 0xc8c00082e5004a 0x3dc01140058032 0x2b417c82c500f6)) (q (w 0x27c14f8003014a 0x1fc0438011001e 0xb94003825d0062 0xeb419280190646) (w 0xe00080050642 0x56c10c801b0071 0x6640cd832b02ea 0xb1418a807b0556)))) (q (q (q (w 0xecc037812f0236 0xc0d681090112 0x10401d8325044a 0xc8c0028321075a) (w 0x9ac14083550032 0x1c01080270552 0xb9401882ef003a 0x161c480038002)) (q (w 0x4177804b0011 0x3a4038800a8013 0x2400980030002 0xc0ea81128013) (w 0x56c00d400f8012 0x29c162807b0336 0x4341778005064a 0x3c190839d025e))) (q (q (w 0x40138355060e 0x3400a40118012 0x5a006c009060e 0xc000807101be) (w 0x440058009060e 0x2c0084013801a 0x84c01b400b801a 0x34c0a8815b03de)) (q (w 0x1c406f80510036 0x1419280130016 0x3c190810d001a 0x8413582810522) (w 0xc0048307000e 0x105de 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779119 : (runProg 5 (evenMask 217) (s1779119,get4 s1779119 0) p1779119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h96 h97 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u103 := (R u39 Z1958 39)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R u114 (R Z3933 u76 76) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u33 := (R u114 Z4088 114)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s1779119 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2966,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z935,Z3719,Z935,Z935⟩,⟨(R u96 (R u94 Z1644 94) 96),Z4063,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u112 Z2359 112)⟩,⟨⟨Z261,(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),Z261,Z261⟩,⟨(R (R Z1155 u31 31) u55 55),Z3837,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1898,(R u114 Z4142 114),Z1898,Z1898⟩,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u65 Z450 65),Z3392,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1273,Z3907,Z1273,Z1273⟩,⟨Z2080,Z4167,Z2080,Z2080⟩,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u15 Z622 15),Z3560,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u12 Z1404 12),Z3959,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u12 Z2243 12),(R Z2883 u55 55)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3086,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z966 u81 81) u84 84),Z3739,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1746,Z4118,Z1746,Z1746⟩,(R u127 (R u112 Z2414 112) 127)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u63 Z3265 63),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1186,Z3873,Z1186,Z1186⟩,⟨(R (R (R u39 Z1982 39) u47 47) u55 55),(R u114 Z4150 114),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R (R u39 Z1982 39) u47 47) u55 55)⟩,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3463,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z3913,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2114 u97 97) u106 106),Z2768⟩,⟨⟨(R u15 Z634 15),Z3578,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4032,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R Z2299 u47 47) u61 61),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3096 u59 59),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z3787,Z1039,Z1039⟩,⟨(R u39 Z1765 39),Z4122,(R u39 Z1765 39),(R u39 Z1765 39)⟩,(R u112 Z2472 112)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3325,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u96 Z1217 96),Z3881,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u39 Z2021 39),Z4157,(R u39 Z2021 39),(R u39 Z2021 39)⟩,Z2656⟩,⟨⟨(R u15 Z531 15),Z3488,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3917,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,(R (R Z2196 u47 47) u59 59),(R u127 Z2843 127)⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3595,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z4048,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R Z2325 u125 125),(R (R Z2933 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3198 u61 61),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,Z3826,Z1129,Z1129⟩,⟨(R u39 Z1854 39),Z4128,(R u39 Z1854 39),(R u39 Z1854 39)⟩,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z400,Z3335,Z400,Z400⟩,⟨Z1248,Z3885,Z1248,Z1248⟩,⟨Z2064,Z4162,Z2064,Z2064⟩,Z2719⟩,⟨⟨Z618,Z3538,Z618,Z618⟩,⟨(R (R Z1390 u95 95) u123 123),(R u114 Z3954 114),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R Z2222 u123 123),Z2875⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3632,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R u114 Z4058 114),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2337,(R (R (R (R Z2959 u113 113) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2977,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u17 17),Z3722,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z4064,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u112 Z2371 112)⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R Z1180 u95 95),Z3858,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R (R Z1900 u97 97) u102 102) u103 103),(R u114 Z4144 114),(R (R (R Z1900 u97 97) u102 102) u103 103),(R (R (R Z1900 u97 97) u102 102) u103 103)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u65 Z452 65),Z3397,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1274,Z3908,Z1274,Z1274⟩,Z2102,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z628,Z3574,Z628,Z628⟩,⟨(R u12 Z1410 12),Z3960,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u112 Z2255 112),(R Z2884 u55 55)⟩⟩,⟨⟨⟨Z88,(R Z3092 u59 59),Z88,Z88⟩,⟨Z1023,Z3741,Z1023,Z1023⟩,⟨(R u39 Z1751 39),Z4119,(R u39 Z1751 39),(R u39 Z1751 39)⟩,(R u127 Z2420 127)⟩,⟨⟨(R u39 Z310 39),(R u63 Z3266 63),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1189,Z3874,Z1189,Z1189⟩,⟨(R (R (R u39 Z1983 39) u47 47) u55 55),(R u114 Z4152 114),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R (R u39 Z1983 39) u47 47) u55 55)⟩,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3464,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u18 Z1290 18),Z3914,(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R (R Z2115 u97 97) u106 106),(R u127 Z2834 127)⟩,⟨⟨(R Z665 u79 79),Z3579,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1447,Z4034,Z1447,Z1447⟩,(R (R Z2300 u47 47) u61 61),(R (R (R Z2911 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1048 u17 17),Z3789,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R (R Z1794 u97 97) u100 100) u103 103),Z4123,(R (R (R Z1794 u97 97) u100 100) u103 103),(R (R (R Z1794 u97 97) u100 100) u103 103)⟩,(R u112 Z2474 112)⟩,⟨⟨Z363,Z3327,Z363,Z363⟩,⟨(R u96 Z1228 96),Z3882,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2027,Z4158,Z2027,Z2027⟩,Z2664⟩,⟨⟨Z554,Z3496,Z554,Z554⟩,⟨(R (R Z1364 u31 31) u59 59),Z3945,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R Z2217 u123 123),(R u127 Z2847 127)⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3596,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1473 u31 31) u61 61),Z4049,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,(R Z2326 u125 125),(R (R Z2934 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3199 u30 30) u61 61),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3829,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u39 Z1866 39),Z4129,(R u39 Z1866 39),(R u39 Z1866 39)⟩,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3337,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1251,Z3886,Z1251,Z1251⟩,⟨Z2065,Z4163,Z2065,Z2065⟩,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u15 Z619 15),Z3540,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3955,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z2223,Z2878⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3641,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z4059,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,Z2339,(R (R (R (R Z2960 u113 113) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2978,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z3724,Z961,Z961⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z4114,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R (R Z2380 u102 102) u106 106)⟩,⟨⟨Z300,(R u127 Z3260 127),Z300,Z300⟩,⟨Z1182,Z3861,Z1182,Z1182⟩,⟨(R (R (R Z1901 u97 97) u102 102) u103 103),(R u114 Z4146 114),(R (R (R Z1901 u97 97) u102 102) u103 103),(R (R (R Z1901 u97 97) u102 102) u103 103)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z512,Z3399,Z512,Z512⟩,⟨Z1277,(R u114 Z3911 114),Z1277,Z1277⟩,Z2106,Z2755⟩,⟨⟨(R u15 Z631 15),Z3575,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u12 Z1414 12),(R u114 Z4027 114),(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z2907 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3093 u59 59),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,Z3756,Z1027,Z1027⟩,⟨(R u39 Z1763 39),Z4120,(R u39 Z1763 39),(R u39 Z1763 39)⟩,(R u112 Z2462 112)⟩,⟨⟨(R u15 Z314 15),(R u63 Z3269 63),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1192,Z3875,Z1192,Z1192⟩,⟨(R (R (R u39 Z1984 39) u47 47) u55 55),Z4153,(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R (R u39 Z1984 39) u47 47) u55 55)⟩,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3465,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u18 Z1297 18),Z3915,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R (R Z2193 u47 47) u59 59),(R u127 Z2837 127)⟩,⟨⟨(R u15 Z735 15),Z3591,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z4039,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R (R Z2302 u47 47) u61 61),Z2912⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z3803,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R (R Z1795 u97 97) u100 100) u103 103),(R u114 Z4126 114),(R (R (R Z1795 u97 97) u100 100) u103 103),(R (R (R Z1795 u97 97) u100 100) u103 103)⟩,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z374 u16 16),Z3328,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1235,Z3883,Z1235,Z1235⟩,⟨Z2030,Z4160,Z2030,Z2030⟩,Z2665⟩,⟨⟨(R u12 Z573 12),Z3506,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3950,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,(R Z2219 u123 123),(R u127 Z2850 127)⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3613,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u94 Z1478 94),Z4054,(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2329,(R (R Z2935 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3200 u30 30) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3830,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u39 Z1867 39),Z4131,(R u39 Z1867 39),(R u39 Z1867 39)⟩,Z2499⟩,⟨⟨(R u1 Z423 1),Z3339,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1256 u17 17),Z3896,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2076,Z4164,Z2076,Z2076⟩,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u15 Z620 15),Z3543,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3956,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u12 Z2233 12),(R Z2880 u55 55)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3682,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z4060,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,Z2349,(R (R (R Z2961 u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3071,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z3735,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u114 Z4117 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u127 (R u112 Z2411 112) 127)⟩,⟨⟨(R u15 Z308 15),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1185,Z3866,Z1185,Z1185⟩,⟨(R u34 Z1906 34),(R u114 Z4148 114),(R u34 Z1906 34),(R u34 Z1906 34)⟩,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3462,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3912,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R (R Z2112 u97 97) u106 106),Z2767⟩,⟨⟨(R u15 Z633 15),Z3577,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1427 96),Z4030,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R (R Z2297 u47 47) u61 61),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3094 u59 59),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z3763,Z1038,Z1038⟩,⟨(R u39 Z1764 39),Z4121,(R u39 Z1764 39),(R u39 Z1764 39)⟩,(R u112 Z2465 112)⟩,⟨⟨(R u15 Z317 15),Z3317,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u96 Z1216 96),Z3880,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2011,Z4155,Z2011,Z2011⟩,Z2652⟩,⟨⟨(R u12 Z522 12),Z3467,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1341,Z3916,Z1341,Z1341⟩,(R (R Z2195 u47 47) u59 59),(R u127 Z2841 127)⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z3594,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R u114 Z4043 114),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2323 u125 125),Z2932⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z3120 u122 122) u123 123) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1077 18),Z3806,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1852,Z4127,Z1852,Z1852⟩,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z378 u16 16),Z3333,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1239,Z3884,Z1239,Z1239⟩,⟨(R u112 Z2057 112),Z4161,(R u112 Z2057 112),(R u112 Z2057 112)⟩,Z2700⟩,⟨⟨(R u12 Z574 12),Z3524,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3951,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R Z2221 u123 123),(R Z2855 u103 103)⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z3620,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z4055,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,Z2335,(R (R Z2938 u59 59) u61 61)⟩⟩,⟨⟨⟨Z249,(R (R Z3201 u30 30) u61 61),Z249,Z249⟩,⟨(R (R Z1154 u31 31) u55 55),Z3835,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1872,Z4132,Z1872,Z1872⟩,Z2597⟩,⟨⟨(R u65 Z446 65),Z3341,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1259 u17 17),Z3902,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2077,Z4165,Z2077,Z2077⟩,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u15 Z621 15),Z3553,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,Z3957,Z1394,Z1394⟩,(R u12 Z2239 12),(R Z2881 u55 55)⟩,⟨⟨Z917,Z3684,Z917,Z917⟩,⟨(R u96 (R u94 Z1643 94) 96),Z4061,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u112 Z2358 112),(R (R (R Z2964 u113 113) u123 123) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779119 ok1779119)
