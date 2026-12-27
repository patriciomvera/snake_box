import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2577925 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10604027934) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 1679437) (lf 16309182643)) (node (node (lf 43433863553039) (lf 12483076154) (lf 43433863553039) (lf 43433863553039)) (lf 97318524510375) (lf 132506252353681) (lf 3522845)) (node (node (lf 117110136348821) (lf 16107044970) (lf 117110136348821) (lf 117110136348821)) (lf 12685090997) (lf 53332555817037) (lf 3490139)) (node (lf 10478164998020038606860) (lf 851282596235411612) (lf 127558852821190) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 13825761358) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 14832738445) (lf 13872528070710125199448)) (node (node (lf 96217938911371) (lf 15435874371) (lf 96217938911371) (lf 96217938911371)) (lf 62125695639569) (lf 7852433491) (lf 3309867)) (node (lf 100615985488019) (lf 101717107957911) (lf 123160135106764) (lf 3424615)) (node (lf 1302685) (lf 1745091) (lf 1049465172316979368) (lf 9664659472))) (node (node (node (lf 1138699) (lf 100067235512366) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 114363102445710) (lf 1056881)) (node (node (lf 44533509398537) (lf 131955220676686) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 14564352199) (lf 3408183)) (node (lf 14564139161) (lf 12416639129) (lf 12987084341976450662480) (lf 3457393)) (node (lf 1843345) (lf 13490512007) (lf 110016382146554406048989228) (lf 10201415704))) (node (node (node (lf 13624369291) (lf 13087719478) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 53331750363153) (lf 3514795)) (node (node (lf 5570453523) (lf 133055940280416) (lf 5570453523) (lf 5570453523)) (lf 133602945163411) (lf 66526426767385) (lf 3260741)) (node (lf 87421711769739) (lf 12550758555) (lf 893029) (lf 3219847)) (node (lf 1417385) (lf 14564270279) (lf 132506990739632) (lf 15369207836)))) (node (node (node (node (lf 1204359) (lf 131951999451166) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 6241787981) (lf 66528306159701)) (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 792729753094504590) (lf 1728595) (lf 3473695)) (node (node (lf 954862087519248530) (lf 16107110512) (lf 954862087519248530) (lf 954862087519248530)) (lf 16443154581) (lf 6241869901) (lf 3375457)) (node (lf 1302559) (lf 12617973936) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 15637749927) (lf 44535523106831) (lf 1990843)) (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849709) (lf 7852499029) (lf 3440943)) (node (lf 10671546503) (lf 101167352135830) (lf 6510338139) (lf 3309929)) (node (lf 1302673) (lf 1745101) (lf 59930564976683) (lf 10939990040))) (node (node (node (lf 2885804043) (lf 113261375242286) (lf 2885804043) (lf 2885804043)) (lf 837764100167843978) (lf 62127843434573) (lf 8657969249)) (node (node (lf 14026940559) (lf 827482) (lf 14026940559) (lf 14026940559)) (lf 32439284424723) (lf 14497235142) (lf 3522871)) (node (lf 17044376608779) (lf 1531963) (lf 15101305041) (lf 3359091)) (node (lf 352291) (lf 15503777927) (lf 130307430383788) (lf 86871887822876))) (node (node (node (lf 95118293049483) (lf 12214640694) (lf 95118293049483) (lf 95118293049483)) (lf 15906250925) (lf 132505178595533) (lf 3244303)) (node (node (lf 12013723795) (lf 868453) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 15101272217) (lf 3342663)) (node (lf 102815008776339) (lf 4094124077) (lf 1941733) (lf 3441021)) (node (lf 1876141) (lf 15638077641) (lf 1990771) (lf 133051376877596)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 7315496973) (lf 8121131061)) (node (node (lf 81605370723237347941498886) (lf 13826023502) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96218677297294) (lf 12470512450370236071954) (lf 3195173)) (node (lf 17044108140551) (lf 31339772796951) (lf 6510321741) (lf 3490145)) (node (lf 1288081172555055118) (lf 811075) (lf 66527500755017) (lf 9664413712))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 12322848423588720590862) (lf 7315628093)) (node (node (lf 7600770206283894702214) (lf 983107) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16174686383) (lf 14832804051) (lf 3178801)) (node (lf 1253401) (lf 31339772813337) (lf 6376087583) (lf 3441003)) (node (lf 1286297) (lf 1630279) (lf 1630361895557480490) (lf 10201096216))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 44535523123217) (lf 3227907)) (node (node (lf 1543675923) (lf 16107044954) (lf 1543675923) (lf 1543675923)) (lf 92487031301390908245950482) (lf 14094483606) (lf 3506491)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 63229100089443) (lf 3252619)) (node (lf 1400995) (lf 5973286983) (lf 13577380161132188991568) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 114912858284177) (lf 3277077)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 4094107701) (lf 52232909840411) (lf 3457359)) (node (lf 837756402579759242) (lf 11658617006051033448476) (lf 1612345848116297798) (lf 3383707)) (node (lf 30239724216359) (lf 50033081294923) (lf 1666395641519816786) (lf 95668115193886)))) (node (node (node (node (lf 873787397950750854) (lf 12483584058) (lf 873787397950750854) (lf 873787397950750854)) (lf 1384489) (lf 14832771277) (lf 134705476960436)) (node (node (lf 113809185431687) (lf 15033983072) (lf 113809185431687) (lf 113809185431687)) (lf 26941189333009) (lf 1089987672217763986) (lf 3211559)) (node (lf 10268893331) (lf 1396146674501828630) (lf 6241755165) (lf 3309923)) (node (lf 10671579279) (lf 1859779) (lf 108807456308923179341512744) (lf 126453501706256))) (node (node (node (lf 13745036271623) (lf 16107462768) (lf 13745036271623) (lf 13745036271623)) (lf 58827026554891) (lf 113813078204559) (lf 1711438234393477180)) (node (node (lf 1187857) (lf 13825253454) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 14564368533) (lf 3277107)) (node (lf 10330573028832560988168) (lf 66524279136281) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 1843357) (lf 12027736542807803314182) (lf 7315742797) (lf 123155503644696))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 62128917192781) (lf 3350935)) (node (node (lf 3422740499) (lf 15369764960) (lf 3422740499) (lf 3422740499)) (lf 133602945179827) (lf 66526426865689) (lf 3547567)) (node (lf 50029859659787) (lf 12685107371) (lf 1089996469384528034) (lf 3449251)) (node (lf 10773348927599370633250) (lf 5436416009) (lf 132507057856721) (lf 113260167282716))) (node (node (node (lf 25839664226311) (lf 13087752250) (lf 25839664226311) (lf 25839664226311)) (lf 1360113478899417126) (lf 132506252353741) (lf 3522841)) (node (node (lf 29139004497941) (lf 15435907174) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025198314593337364) (lf 12765570287955624935450) (lf 3359067)) (node (lf 33537051025421) (lf 103916399665309) (lf 128108608643271) (lf 3506559)) (node (lf 56628540203047) (lf 99739700883462732043010058) (lf 16443662563) (lf 13087522846))))) (node (node (node (node (node (lf 155655) (lf 15369224222) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 5436448843) (lf 1099011914909499570)) (node (node (lf 25840603750411) (lf 15369453626) (lf 25840603750411) (lf 25840603750411)) (lf 97318524510351) (lf 8265082710607389065360) (lf 3359007)) (node (node (lf 810733705035423890) (lf 16241279082) (lf 810733705035423890) (lf 810733705035423890)) (lf 12416622741) (lf 6510321755) (lf 3539291)) (node (lf 12684861595) (lf 1548473) (lf 127558852821158) (lf 9663963152))) (node (node (node (lf 4764852231) (lf 737315) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 8707854109071898132620) (lf 13872528070710125199416)) (node (node (lf 113810124955787) (lf 15436636262) (lf 113810124955787) (lf 113810124955787)) (lf 11215841098488869093392) (lf 6241853525) (lf 3375405)) (node (lf 10671546515) (lf 101717107859607) (lf 123160135106716) (lf 3457383)) (node (lf 15100797085) (lf 1679561) (lf 1080992018976014504) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 102266258800686) (lf 1006739467) (lf 1006739467)) (lf 102816082649227) (lf 113813011087502) (lf 1056865)) (node (node (lf 10035389090457605750796) (lf 133054732320846) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 32439284441139) (lf 14564352151) (lf 3424567)) (node (lf 7969822186296669536392) (lf 12416622745) (lf 12987084341976316444752) (lf 3482023)) (node (lf 1008893188419813520) (lf 15503843527) (lf 132507057627309) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 62127843385361) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 15033368672) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6863008549520194945170) (lf 15101272277) (lf 3293509)) (node (lf 102815008792731) (lf 846779546229620890) (lf 958565) (lf 3375485)) (node (lf 1482921) (lf 15638012103) (lf 132506990543024) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 133051511095326) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 7315529805) (lf 66528306159669)) (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 96768768688294) (lf 63228026200147) (lf 3490079)) (node (node (lf 954862087519273109) (lf 16241328242) (lf 954862087519273109) (lf 954862087519273109)) (lf 9002857885867424759956) (lf 6241869853) (lf 3408225)) (node (lf 17044242358287) (lf 581699) (lf 66528037642343) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 1876003) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 43435743043599) (lf 1982650)) (node (node (lf 113811198697607) (lf 16107724912) (lf 113811198697607) (lf 113811198697607)) (lf 11879702697) (lf 6241820693) (lf 3457327)) (node (lf 12282224791) (lf 101167352037526) (lf 6510338127) (lf 3342697)) (node (lf 15100797073) (lf 1876173) (lf 1630362445917470794) (lf 95667712540696))) (node (node (node (lf 5033287691) (lf 11677679662) (lf 5033287691) (lf 5033287691)) (lf 837765199679471754) (lf 44535523155985) (lf 3162371)) (node (node (lf 14027202705) (lf 1876058) (lf 14027202705) (lf 14027202705)) (lf 63225878470707) (lf 118761350283414) (lf 3359035)) (node (lf 32437673631771) (lf 33539064422427) (lf 15101272273) (lf 3391859)) (node (lf 417827) (lf 8486430125394151096454) (lf 1974385) (lf 10469269532))) (node (node (node (lf 112710479093899) (lf 15369420854) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 114912858316945) (lf 3522833)) (node (node (lf 14161207443) (lf 1876074) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 14564270233) (lf 3195211)) (node (lf 102815008776331) (lf 4094124061) (lf 2007269) (lf 3473789)) (node (lf 1876149) (lf 15638143177) (lf 64329148555347) (lf 10469965852)))) (node (node (node (node (lf 1597579) (lf 12214255651) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 14027432139) (lf 112434528969722038816768052)) (node (node (lf 96216999387275) (lf 737347) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 16309199059) (lf 3227941)) (node (lf 30238650343447) (lf 31339772698647) (lf 53332555702301) (lf 3514795)) (node (lf 1288081172555022350) (lf 1630403) (lf 66527500754985) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 868387) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 12322848423038629232654) (lf 1711438234930479196)) (node (node (lf 7600842263877932630150) (lf 1597560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 132503030849681) (lf 16443416787) (lf 3211569)) (node (lf 48929945346069) (lf 66524279136309) (lf 6375989279) (lf 3457387)) (node (lf 15100780697) (lf 43435608825863) (lf 1941613) (lf 13087473688))) (node (node (node (lf 9597722763) (lf 126455514972206) (lf 9597722763) (lf 9597722763)) (lf 3020251149) (lf 62128917192783) (lf 3260675)) (node (node (lf 1812111379) (lf 16241279066) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 1777753) (lf 3522875)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 1466531) (lf 7047028807) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (node (lf 17043571204107) (lf 133053121708086) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349415) (lf 132506252353743) (lf 3375385)) (node (node (lf 7748434236364146507923) (lf 16242221170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852204085) (lf 50033349713947) (lf 3490127)) (node (lf 837755303000948874) (lf 12685107381) (lf 1612345848116297766) (lf 3408255)) (node (lf 56628003282983) (lf 58829979623499) (lf 1666395641519816754) (lf 100066161770526)))) (node (node (node (node (lf 1006706695) (lf 1597475) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 15906513101) (lf 66528306077785)) (node (node (lf 96217938927759) (lf 1876035) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688745) (lf 1744981) (lf 3309863)) (node (lf 10671562903) (lf 1396146674501730326) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 10671546511) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 9664544784))) (node (node (node (lf 40133852274697) (lf 16241680498) (lf 40133852274697) (lf 40133852274697)) (lf 90067113590792198824411146) (lf 114363102478534) (lf 1056863)) (node (node (lf 44531361898509) (lf 15369617486) (lf 44531361898509) (lf 44531361898509)) (lf 16174686377) (lf 16443482325) (lf 3309875)) (node (lf 10268893333) (lf 66524279119897) (lf 12986944728738600517712) (lf 3375473)) (node (lf 1253521) (lf 13893181639) (lf 7315742765) (lf 10201374744))) (node (node (node (lf 11476787339) (lf 11677925422) (lf 11476787339) (lf 11476787339)) (lf 7315234829) (lf 53331750395921) (lf 3416479)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 66526963769417) (lf 3178821)) (node (lf 50031738740763) (lf 102816351084699) (lf 1876069) (lf 3506553)) (node (lf 1384611) (lf 7047159881) (lf 132507057856689) (lf 10469720092))) (node (node (node (lf 43431850270727) (lf 113262180548666) (lf 43431850270727) (lf 43431850270727)) (lf 1360113478899417102) (lf 123709085556881) (lf 3244315)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 12416622771) (lf 12765570287405265141786) (lf 3391835)) (node (lf 51129237069837) (lf 103916399599773) (lf 128108608643239) (lf 3539327)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 16443662547) (lf 113260301500446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454441230366) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 6241755211) (lf 2007157)) (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 97318524477583) (lf 8855378520966094717072) (lf 3408159)) (node (node (lf 954848893111279762) (lf 983146) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443187381) (lf 53332555816989) (lf 3244381)) (node (lf 12684861581) (lf 1548465) (lf 127558852591782) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 1335386) (lf 2617434119) (lf 2617434119)) (lf 11879653543) (lf 1695823) (lf 13872528070710125068344)) (node (node (lf 113811198697611) (lf 868419) (lf 113811198697611) (lf 113811198697611)) (lf 11216124826914660876304) (lf 7852466261) (lf 3359023)) (node (lf 12282159251) (lf 100617327796375) (lf 123160135041180) (lf 3539303)) (node (lf 10671562897) (lf 1745097) (lf 59930565173323) (lf 86871619387416))) (node (node (node (lf 2885787659) (lf 11677491246) (lf 2885787659) (lf 2885787659)) (lf 837765199746654370) (lf 1712209) (lf 8658034801)) (node (node (lf 10035389090457605750792) (lf 13825409102) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225610018867) (lf 14564253847) (lf 3473719)) (node (lf 1269787) (lf 12416524441) (lf 123709890961617) (lf 3506545)) (node (lf 1335331) (lf 13893165191) (lf 131957302001868) (lf 133051108442136))) (node (node (node (lf 7453250302387237781643) (lf 12214550582) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 62128917192721) (lf 3383707)) (node (node (lf 12013707411) (lf 15435874405) (lf 12013707411) (lf 12013707411)) (lf 8929043885775664726162) (lf 14564368537) (lf 3342661)) (node (lf 102814874558611) (lf 1548349) (lf 1876195) (lf 3391869)) (node (lf 1876137) (lf 13490512009) (lf 132506722107568) (lf 10469851164)))) (node (node (node (node (lf 1597575) (lf 10604183582) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 5436448781) (lf 7852679221)) (node (node (lf 43433863536647) (lf 12483231802) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688270) (lf 63228026183699) (lf 3522847)) (node (lf 1237015) (lf 1499191) (lf 6510321749) (lf 3440993)) (node (lf 10551960965571011592206) (lf 614467) (lf 62129454243913) (lf 13087408144))) (node (node (node (lf 10134610055) (lf 1335397) (lf 10134610055) (lf 10134610055)) (lf 15637815465) (lf 12322848423588720623686) (lf 7852630109)) (node (node (lf 113811198828687) (lf 16241279043) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 7852433429) (lf 3506479)) (node (lf 12282159239) (lf 100617260679318) (lf 6510338079) (lf 3359083)) (node (lf 1843359) (lf 1876181) (lf 1630362445917470762) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 123156980039726) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 53331750412361) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 15435874394) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225610002451) (lf 14497235094) (lf 3391803)) (node (lf 50029859676187) (lf 32439015923739) (lf 123709823844560) (lf 3424627)) (node (lf 811043) (lf 1646665) (lf 62129722695761) (lf 10940022812))) (node (node (node (lf 918820095555379338) (lf 126456051843126) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906218125) (lf 123709085573321) (lf 3424531)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 4094074931) (lf 1008925627771322520) (lf 3342667)) (node (lf 711654513434574986) (lf 4094074909) (lf 1892455) (lf 3539325)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 64329148424243) (lf 10603487262)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 14832738507) (lf 134706483601589)) (node (node (lf 113809185431691) (lf 1597530) (lf 113809185431691) (lf 113809185431691)) (lf 26941189365777) (lf 14295916691) (lf 3309861)) (node (lf 30238650327059) (lf 30239992635415) (lf 6510321693) (lf 3539297)) (node (lf 10551960965571011592206) (lf 1663171) (lf 66528037642313) (lf 9664503824))) (node (node (node (lf 13355901063) (lf 1335402) (lf 13355901063) (lf 13355901063)) (lf 58827026571307) (lf 114912858300615) (lf 1711438234930479164)) (node (node (lf 7600842271574581174410) (lf 13825163342) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879686289) (lf 14832836821) (lf 3244337)) (node (lf 48929945346057) (lf 31339772715033) (lf 1843297) (lf 3539307)) (node (lf 1286289) (lf 56630151012359) (lf 7584194667) (lf 113259898847256))) (node (node (node (lf 10403029131) (lf 11677810734) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 53331750412305) (lf 3293443)) (node (node (lf 3422724115) (lf 983130) (lf 3422724115) (lf 3422724115)) (lf 102816619602099) (lf 66526963769429) (lf 3326269)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3408249)) (node (lf 1859747) (lf 5973352521) (lf 13577380161132188794928) (lf 10469531676))) (node (node (node (lf 25839664226315) (lf 12214796342) (lf 25839664226315) (lf 25839664226315)) (lf 26941189349391) (lf 123709085573265) (lf 3424537)) (node (node (lf 1220629) (lf 983141) (lf 1220629) (lf 1220629)) (lf 7852236853) (lf 12765570287955625001034) (lf 3162451)) (node (lf 837756402512576650) (lf 12685107373) (lf 1612345848116068390) (lf 3441023)) (node (lf 56628540153895) (lf 58829979639883) (lf 1666395641519685682) (lf 102265185058846)))) (node (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 14027432077) (lf 66528306077753)) (node (node (lf 113810124972175) (lf 1597541) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 5973385299) (lf 3162411)) (node (lf 10268893319) (lf 1396146124410372118) (lf 123709890928797) (lf 3359079)) (node (lf 87421510402190) (lf 1646787) (lf 132506789404873) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 983075) (lf 900812294115631238) (lf 900812294115631238)) (lf 90068884532266470469812234) (lf 936862535504150670) (lf 25636634718)) (node (node (lf 26939175854089) (lf 126457662455886) (lf 26939175854089) (lf 26939175854089)) (lf 16174686353) (lf 16443416725) (lf 3522869)) (node (lf 12416393367) (lf 12416639157) (lf 12987084341976450695256) (lf 3408241)) (node (lf 15100747921) (lf 127007486189767) (lf 7584194637) (lf 15369175064))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 90673421238059478307651596) (lf 62127843418129) (lf 3449251)) (node (node (lf 3422773267) (lf 15033253984) (lf 3422773267) (lf 3422773267)) (lf 102816619585683) (lf 53332287234073) (lf 3195205)) (node (lf 85232590957988797898440714) (lf 12550824107) (lf 827491) (lf 3539321)) (node (lf 1417379) (lf 7047028745) (lf 132506789224625) (lf 123155772080156))) (node (node (node (lf 25840603766799) (lf 12482986042) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899384334) (lf 132506252353737) (lf 3391773)) (node (node (lf 10182981059645553156114) (lf 133056342933606) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058227) (lf 1810525) (lf 3440987)) (node (lf 51131384569883) (lf 12685058205) (lf 128108608413863) (lf 83572547584016)) (node (lf 56628540137479) (lf 113813212455051) (lf 16309313747) (lf 10603937822))))) (node (node (node (node (node (lf 1138823) (lf 10604068894) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 7315497035) (lf 8121131123)) (node (node (lf 43433863536651) (lf 12483117114) (lf 43433863536651) (lf 43433863536651)) (lf 96218744414351) (lf 8855446076609772716176) (lf 3440927)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443220149) (lf 6241869909) (lf 3318163)) (node (lf 8117414155484147122316) (lf 1515697) (lf 127008761233574) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 44535523139599) (lf 13872528070709319761976)) (node (node (lf 96217938911367) (lf 1597546) (lf 96217938911367) (lf 96217938911367)) (lf 11879702701) (lf 5973385237) (lf 3408175)) (node (lf 100615985488007) (lf 101167352135846) (lf 121510263619740) (lf 3178857)) (node (lf 1302681) (lf 1876169) (lf 59930565173291) (lf 10200834072))) (node (node (node (lf 1812062219) (lf 13087653934) (lf 1812062219) (lf 1812062219)) (lf 783720904639398026) (lf 53331750412365) (lf 8658034785)) (node (node (lf 11879456911) (lf 15033172058) (lf 11879456911) (lf 11879456911)) (lf 63225878454323) (lf 14161600663) (lf 3506487)) (node (lf 17044376608787) (lf 833265998702641304) (lf 15101305049) (lf 3539313)) (node (lf 319523) (lf 127007486173319) (lf 131957302001836) (lf 10201530392))) (node (node (node (lf 9887797121270329483274) (lf 123157516910646) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12685025453) (lf 123709085573325) (lf 3244301)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 15101272265) (lf 3211591)) (node (lf 102814874558603) (lf 4094124085) (lf 1908965) (lf 3416479)) (node (lf 1482925) (lf 14564335817) (lf 1085497268139327664) (lf 131951865233436)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 7315628109) (lf 8121131093)) (node (node (lf 43433863667727) (lf 13825065027) (lf 43433863667727) (lf 43433863667727)) (lf 96768768655502) (lf 12470404363979179180050) (lf 3178789)) (node (lf 17044108140563) (lf 31339772796967) (lf 53332555767837) (lf 3473761)) (node (lf 1288081172555055126) (lf 680003) (lf 62129454243881) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 12322848423588720623630) (lf 7852499005)) (node (node (lf 6420178585566483398790) (lf 16241942642) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702673) (lf 14564368595) (lf 3522863)) (node (lf 6715326495144419672198) (lf 1515577) (lf 6376087631) (lf 3391851)) (node (lf 10537345169) (lf 1026937276964864194) (lf 1630362445917274154) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 62127843434569) (lf 3195139)) (node (node (lf 1204243) (lf 868442) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 14497136790) (lf 3473723)) (node (lf 50029725442067) (lf 1414163272303001642) (lf 1859683) (lf 3309941)) (node (lf 1368227) (lf 5436416071) (lf 62129454063665) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 12214681654) (lf 918828891648401546) (lf 918828891648401546)) (lf 8707709976289488486540) (lf 132505178595529) (lf 3178773)) (node (node (lf 14161240211) (lf 16108003440) (lf 14161240211) (lf 14161240211)) (lf 7852171315) (lf 51133398212635) (lf 3359055)) (node (lf 837756402579759250) (lf 4094009373) (lf 57731273482279) (lf 3359103)) (node (lf 1368103) (lf 1663051) (lf 63228563054643) (lf 10940039198)))) (node (node (node (node (lf 1597587) (lf 12482723875) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 15906480331) (lf 134706416615604)) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688749) (lf 16309182611) (lf 3326245)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 6241820701) (lf 3162467)) (node (lf 10671579287) (lf 1728707) (lf 66528037642281) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 114912858267791) (lf 1711438234930348092)) (node (node (lf 7600842271574581174406) (lf 123159127523406) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 16174686381) (lf 16443449557) (lf 3162419)) (node (lf 10330573028832560988180) (lf 66524279136297) (lf 53332555800657) (lf 3260781)) (node (lf 15100780689) (lf 12027628456416746422278) (lf 62129722712141) (lf 10201284632))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 62127843434513) (lf 3326211)) (node (node (lf 1812127763) (lf 15033213024) (lf 1812127763) (lf 1812127763)) (lf 100617462112403) (lf 53332287332377) (lf 3350935)) (node (lf 32437673615371) (lf 12685107379) (lf 1035953273856082082) (lf 3424633)) (node (lf 434221) (lf 7047094345) (lf 13577380161131920359472) (lf 13087506460))) (node (node (node (lf 17043571204103) (lf 12482797626) (lf 17043571204103) (lf 17043571204103)) (lf 25841409253391) (lf 132505178595473) (lf 3490073)) (node (node (lf 15944596496403) (lf 1876088) (lf 15944596496403) (lf 15944596496403)) (lf 7852171285) (lf 12765570287955625000986) (lf 3277139)) (node (lf 1286173) (lf 12685107357) (lf 1612345298024710182) (lf 3473791)) (node (lf 30239724199943) (lf 50033081278475) (lf 1666395090623021106) (lf 10603749406)))) (node (node (node (node (lf 1543626759) (lf 13825064995) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 15906611405) (lf 66527500640313)) (node (node (lf 113811198713999) (lf 1876163) (lf 113811198713999) (lf 113811198713999)) (lf 62125695672337) (lf 6241820755) (lf 3244331)) (node (lf 12282175639) (lf 101717107957927) (lf 123709890863261) (lf 3408231)) (node (lf 10671595665) (lf 1679555) (lf 132506789404841) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 1335416) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082665643) (lf 114363102478478) (lf 1056889)) (node (node (lf 44533509398543) (lf 13825294414) (lf 44533509398543) (lf 44533509398543)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3359031)) (node (lf 12416393353) (lf 12416639145) (lf 12987084341976450695248) (lf 3441009)) (node (lf 1843353) (lf 15503794375) (lf 7584194605) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 62128917192777) (lf 3482023)) (node (node (lf 5570256915) (lf 131956428636256) (lf 5570256915) (lf 5570256915)) (lf 133603213631667) (lf 66526963769369) (lf 3227973)) (node (lf 87421711769747) (lf 12550824091) (lf 860261) (lf 3187075)) (node (lf 1482915) (lf 14027399367) (lf 132506990739664) (lf 10469810204))) (node (node (node (lf 43432789811215) (lf 123157785346106) (lf 43432789811215) (lf 43432789811215)) (lf 1360112928808026126) (lf 123709085524113) (lf 3490077)) (node (node (lf 86321931657363) (lf 15436021862) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 53332555817045) (lf 3473755)) (node (lf 10478164998020038606868) (lf 12684992669) (lf 127008828350631) (lf 85771570872336)) (node (lf 88859811084653856798556166) (lf 112163810721930) (lf 16309313715) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24363c9829d1099 0x243e1c583910ae1 0x24460e381cd0ae5 0x10fa489c3e7075d) (w 0x9ea48ac44307be 0x1dc438e491780fa 0x1a0e3b886829233 0x246e39087590d51)) (q (w 0x247646d858b11c5 0x162c48fc4df0f7d 0x237c26f87c29243 0x16c05749239212) (w 0x23fc48f88da924b 0x249e3ac8756923f 0x24a63ab87590e7d 0x13b2495c15b10fd))) (q (q (w 0x13ac1d7492d87ce 0x1a963b886a489d7 0x1d5e3ab87590e19 0x162c310492f8a82) (w 0x23340ad88849263 0x24d634187089267 0x1dbc31e49378326 0x1dc43a949398cca)) (q (w 0x24f63b8876e9277 0x150449fc63d0e12 0x250e48c87529283 0x25162c589310ae2) (w 0x1c244a3c7710d95 0x23ec23287989293 0x1b8c38386949297 0x1c8a4a6c39b03b2)))) (q (q (q (w 0x25462bb894f8cbe 0x1d4a4a9c2270651 0x255631e893d927a 0x1afa4abc7530c45) (w 0xcbc194493b9276 0x256e11485a292b3 0x244a4aec02d0881 0x2586220895f8826)) (q (w 0x1dbc4b1c7710e75 0x11ac23883ae92cb 0x11c61fe83ae88d7 0x9e2346c6630d19) (w 0x1a9439d496783f2 0x234428287e68d4b 0x25ae3bc863c92d3 0x1a224b6c68b0cc2))) (q (q (w 0xca24b7c6ab0e86 0x11942a04971821a 0x25d608e84ce92e7 0x110a4bbc15b0321) (w 0x14b43fe496192c2 0x14c43ff49798a52 0x9ea4bcc979118e 0xf0c466497b846e)) (q (w 0x1ade3af86b692fb 0x25fe0ec82d10d1e 0x16824c0c12b0339 0x10ea4c1c3e30afa) (w 0x261e234898587fa 0x18d2182c3050c31 0x262631f861106ce 0x262e2f2841b0bc1))))) (q (q (q (q (w 0x263614d85970ba5 0x263e1ef83e7099d 0x174a38ec9630e39 0x16d42c586271252) (w 0xeba4b1c63f1253 0xf7c1e5899188d2 0x26564b781909327 0x177a4cbc1130325)) (q (w 0x1d4436f499988e6 0x146e28d839b0e0a 0x1c2a382c20b0b05 0x14fc4cdc7650ece) (w 0x267e3898710933b 0x1ddc4d0c7430de1 0x1bce38986f29347 0x14fa4d2c65d0d85))) (q (q (w 0x1dc437c49a7926a 0x1b424d4c7090df3 0x1d9c36649ab8cc2 0x1c024d7c685135b) (w 0x209400c49ab9356 0x1be43b14825912a 0x20a444c80189363 0x21e440c80189053)) (q (w 0x26ce1e1843a9033 0x13aa3bac7750c79 0x82c14544eb89ca 0x28c45a49b58562) (w 0x197c35549b7904a 0x20a405188b69373 0x5c4007816e9377 0x5c623383ae82df)))) (q (q (q (w 0x26f646c85291195 0xc6a4dfc7710d7d 0x198436349c19276 0x1a1a4e1c68b0636) (w 0x205400c49c5934a 0x1d0c3bb481590c2 0x1aae31e86ab138f 0x198c35749c984fa)) (q (w 0x272e120828c8d5f 0x1a2a4e6c7670ec9 0xa9c0f646618cc2 0x2746056828c939f) (w 0x1a5a4e9c6db0735 0x273a32cc1d90cb2 0x14a441246978556 0x90c41449cf9052))) (q (q (w 0x74c19649d5909a 0x5a441249d7839e 0xe5c26849d982d6 0x2b40ce49db8726) (w 0x277e158838893bb 0x1c24377c7710ddd 0x278e3b386fa93c3 0x216a4f2c3c30881)) (q (w 0x190431f89090562 0x27a64d0868893cf 0x27ae321863f11c5 0x110421d805d015d) (w 0x10540b7806493db 0x212429987f082df 0xe4c1cc858693df 0x178c132828a93e3)))))) (q (q (q (q (q (w 0x23524f9c4730552 0x15d24fac80d0a62 0x211c00c49f78b16 0x275c00c48119022) (w 0x208400c49d793b6 0x154440348219122 0x23724fdc80b13f3 0xbfc08449fd8aa2)) (q (w 0x1f740a688c68213 0x2806121828c93ff 0x25bc0c94a03814a 0x264c2f24a0584fa) (w 0x264c2e185de940f 0x73c1094a09875e 0x17841f485a08427 0xaac1474a0b8bc6))) (q (q (w 0x1c4c3bc4a0d8406 0x25b40c9468b8d16 0x283e16e83288ef3 0x28461f383eb0bc9) (w 0x110c1f38413090d 0x197c3a043e78882 0x1f7428588c68e83 0x11bc2ce83ec9427)) (q (w 0xe941d4848687db 0x1cb63b8872c942b 0x8dc1a94a178ea6 0x79c1a34a1986d6) (w 0x1d643a64a1b83c2 0x1d263b887488e9b 0x172250ec5b30bc1 0x8bc2f285e10836)))) (q (q (q (w 0x7e44664a1f83ca 0x1d2439d4a2190ca 0x28963a986269447 0x1722513c4450881) (w 0x27343aa4a298ad2 0x231a515c6230c66 0x192a516c8b70a5e 0x143478a2f8ebe)) (q (w 0x8d411c8a3183b2 0x28d630486249467 0x203251bc4df0c49 0x1d9c3a54a398c0e) (w 0x28f614985e29477 0x28fe0d383390f71 0x1d2e3a587670e3d 0x1251fca3f11c5))) (q (q (w 0x1c7a325c64d0c96 0x273439e464d935a 0x290630385f48e7b 0x24ee18d893b0c4d) (w 0x1a9a521c25f0491 0x291e3668a458ece 0xaec524c3810711 0x29360f081e31497)) (q (w 0x293e446823710b5 0x28b4294852b1169 0x294623783ae945b 0x9fa529c2cb06a9) (w 0x198c3694a5583f2 0x1b4e1b587da8cc7 0x18ec28a836b0c6d 0x28de19c8a3694af))))) (q (q (q (q (w 0x15da52cc10d0339 0x251c3b14a5b83f2 0x297e28a863294bb 0x189a530c65f0d89) (w 0x298e2a187578eae 0x2996232829d0bad 0x175a533c58b0c4d 0x4642654a6988ca)) (q (w 0x1cca265c01709d6 0x99c1464a6b8e86 0x894146426784c2 0xc5c530872294db) (w 0x19345294a618aee 0x8dc2d7464d8aee 0x29be3b3872e94a7 0xd4a538c33f0711))) (q (q (w 0x29ce32d83650d9a 0x9ea53ac663069d 0x291439746a58d4a 0x26ec29489b68e5f) (w 0x26de51684250152 0x291643e852910fd 0x16cc2ef4a7782d2 0x236c29488cc94f3)) (q (w 0x29f629488ce94f7 0x1d7c37a4a7f91ba 0x298a540c6db0deb 0x1532531c4650b16) (w 0x2b44084a8388e6 0x18ec5334a858152 0x2a1e2da863894cf 0xeba544c2c10651)))) (q (q (q (w 0x134426683bb09c6 0x139c1dd84ce9517 0x2a3e2da85d4951b 0x15da390c7590e41) (w 0x254c109491b9236 0x2a461e1844292a7 0x13424e0c9c10c45 0x10fa549c033006e)) (q (w 0xeec21d4a95815a 0x2a6601b84ce952f 0x169c2e94a9b8066 0x16822d3c2790ae6) (w 0x2a762ef85e3045a 0xeba54fc0ef09a1 0x1342550c4e309ce 0xf7c1d74aa3878a))) (q (q (w 0x2a962a684cf0826 0x28f2553c4730bc5 0x12c41d74a3d8b66 0x9e42b785ac9553) (w 0x1cec35387330ba6 0x1b3c332865b0cbe 0x16d41a986cb0d9a 0x15be11b863b06d6)) (q (w 0x1cec35487230b4d 0x1b14332865d0cbe 0x162c18d86bf0d86 0x169e0fc863b0672) (w 0x18ec2eb871d0ae9 0x197653585ae8cb7 0x110a0b8c46d02e1 0x11cc21d465f815a))))))) (q (q (q (q (q (q (w 0x1afe4a9832c8ccb 0x1b0e3d987a90031 0x1b2e45d852f1195 0xe6c0028a2f0db5) (w 0x3dc01d80390d9b 0xe609b813901f6 0xee16182c91461 0x6207dc3070c31)) (q (w 0x11f41d741db83b6 0x16d4285863888fb 0x15942ab46db8c76 0x2124295884c8aaf) (w 0x148c1d485248e67 0x149638987448a47 0x21043a2c07d0f11 0x254e49a853c8f53))) (q (q (w 0x1a5a517c36b06a5 0xb5c1944aab867a 0x1a1216bc6971556 0x24f431246978ece) (w 0x2aae303893d8c7a 0x1dca556c93f0a79 0x18f427a8aaf93c6 0x14a432185031563)) (q (w 0xfc41fb86cc9567 0xfa41ef858487e3 0xc644e2819287ef 0x172620f85c8956b) (w 0x2ade26384c5097d 0x114c21789e10a71 0x2aee2da85aa9573 0xae01583e5007d)))) (q (q (q (w 0x1bea01fc15b031d 0x13e401f83e58d2e 0x16242f2469782b6 0x11f623c847c8df7) (w 0x2af61fa814d09f1 0x17942ef82690b91 0x2b0649a8540957f 0x189a561c14b031d)) (q (w 0x24be2c584df125e 0x13e2562c3c309a1 0x29b41484ac78a06 0x110401789ec94db) (w 0x18402c843e9593 0x13dc4d4853c9597 0x18f43458190959b 0x149629287108d17))) (q (q (w 0x117e2c6845f0ba1 0x63a388c96d031d 0x114c2e84ac19582 0x2b462268540959f) (w 0x84a569c4df0a79 0x1dcc31e4ad5844a 0x2b6628a8aac95af 0x1dca56dc5031559)) (q (w 0x1d9631e87650ece 0x1b941cd47738c66 0x2b763b186348dcb 0x1c8e31e89c70e45) (w 0x14fa4e3c4450a99 0x1c742b84adf888a 0x198c3bd471d8ba2 0x2b8e31e835515c3))))) (q (q (q (q (w 0x1b22572ca5d0c71 0xd426646c98db2 0xc421d4ae78992 0xdac1a84ae9887e) (w 0x2ba62398ae895d7 0x2bb657383cb0991 0x642577c4d30991 0x134c2a64935926a)) (q (w 0x2bce4aa893095e3 0xc9c19480330425 0x107c20d854c95eb 0x2be60d687f095ef) (w 0x15c24b2c9650c79 0xcfc1934afb8b16 0x2bfe103858295fb 0x161a36fc6df0735))) (q (q (w 0x1eaa4adc58112b6 0x2c064208339037e 0xd52581c7090a7d 0x1dc45814b0582b6) (w 0x1dc631e876f8ede 0x13b2583c15b09f1 0x2c2626484d1023e 0x18f2371c6e30735)) (q (w 0x2a041cd4b0b8a62 0x1c0638987009503 0x215a570cae10c79 0x2a72586c85315e6) (w 0x138c5764b0f88e6 0xd42399c8470e66 0x1dbc5854ae195c2 0x2abc27b476f8a06)))) (q (q (q (w 0x8bc1c44aaf8c7a 0x2c4622285409617 0x18da589c3c30991 0x1fc3bc4b1594ba) (w 0x268e4d1863c962f 0x1fc0c84b19885a 0x1bc41d884309637 0x1ddc0868743099e)) (q (w 0x1bc603f863d0ef2 0x155a084c0e50211 0x74c173455783aa 0x8460e7821085cf) (w 0x156210bc1cf042d 0x74c172455983aa 0x12661cb849885cb 0x922122c1d10489))) (q (q (w 0x744123424983a2 0x8560e78214848f 0xf2a3a1c5671305 0x15ac30b43cb8726) (w 0xb8e0e982e28c2f 0x1862182c56b0609 0x74412546198ad6 0xffe1ca83fe8497)) (q (w 0x168a4afc39512bd 0x15a42e245a38ace 0x171e2b485c68b8b 0x25e22d0c5670b41) (w 0x28c5424983936e 0x290e0e88a42936f 0x24c207dc4bb01f5 0x157c2cc49318c8a)))))) (q (q (q (q (q (w 0xee61c583b88b33 0xfe21fdc38d07f5 0x72411e43f9871a 0x166e2af859a847b) (w 0xb4a309c5630c25 0x72c16842d38396 0xb3e0e582ce85a3 0x123a2e0c5610b81)) (q (w 0xe3c248448f871e 0x8ee0e4823a8923 0x7fa100c1c70401 0xe2c1db41ff838e) (w 0x15560e68554876f 0x265a2a9c1cd0aa5 0xef41f649978a5a 0x28de3238a3687db))) (q (q (w 0x2b1a01fc531007d 0x19244b94a858a52 0x2636322898c92e7 0x25124c9c3931325) (w 0x72c4bf49458c8a 0xb5e00a82d692ff 0x5ba55cc6491571 0x276c545416f8a3e)) (q (w 0x28ce0e48a329517 0x2b6a1f8c38d07e1 0x14b45604ac78a52 0x2b362948acc9583) (w 0x1dba503c393140d 0x191c497476f8a5a 0x28260f48a08925f 0x12531c64914c5)))) (q (q (q (w 0x195c00246558caa 0x193e32780048caf 0x12328c6510009 0x19b407140058ca6) (w 0x194e34781d881c7 0x762336c69103b1 0x1a540ec468f8d26 0x976351825c83b3)) (q (w 0xe6a17cc6bd05f1 0x1b841cd46918dba 0x1a4e3bd863c8737 0x19f231ec7770c79) (w 0x1d6433a467d8ece 0x38e3ac80e28ceb 0x19fa33bc7130ced 0x1b64335467f8e26))) (q (q (w 0x19e636c86788cd7 0xbe2340c6d90d01 0x1d7c38b42f98db2 0x1a763af869c8d2b) (w 0x193a351c7610dd5 0x1d84336464f8ec2 0x1a463b086908cdb 0x1a3a328c7510ca1)) (q (w 0x1d4436f468f8ea2 0x1b6639c87368d7b 0xe6a002c7390009 0x1c1c32a439b8e72) (w 0x1b7638386e28cab 0x195a36ac6d70da9 0x73c00c46578dae 0x77e0ef8018839f))))) (q (q (q (q (w 0x620eac1d50031 0x74400c41c5838a 0x74e0e9801883a3 0x620eec1dd0031) (w 0x1fbc00c46d7905a 0x1b8641880188dbf 0x62371c83b0031 0x1f3400c46eb9072)) (q (w 0x1c4e41f80188e0f 0x6238bc8350031 0x2c0f640198f0a 0x4600881ec8017) (w 0x7b200ac01503d9 0xe442aa41ed903a 0x154e1c885528aab 0x154a2aac55d0aa9))) (q (q (w 0xe642ab45538aba 0x15662b285588e6f 0x3ea39cc2290e85 0xe640ea40fb8ad6) (w 0x71640d81c483ab 0x7b236bc89d0dad 0x1fe436f41ed913e 0x1b8645186e08dbf)) (q (w 0x1baa371c8af0dc5 0x1f5c38346eb9156 0x1c4e45987128e0f 0x6238bc8a70e2d) (w 0x14ac55c40198f1a 0x1a5e29886968e87 0x2b1a0b7c42102dd 0x190c3b744218c86)))) (q (q (q (w 0x1d661c98a088ea3 0x10ea3afc4150a99 0x16d42e847618762 0x1dbe42a858b0ecf) (w 0x9a40f085a10bc9 0x1dee54e87779452 0x2c3a3c2c15115d5 0x1b6c31c88570b66)) (q (w 0x26b44a38ad70ec6 0x1f3c0a8836b06a2 0x1f3642884fd0a3a 0x1fc43a3868d007d) (w 0x40c42b81a30ede 0x2a0c222813b05fe 0x216c3e6854d097e 0x434160885310aa))) (q (q (w 0x138c2668aed01d2 0x180c4258851075e 0x211c2ab86291086 0x4ee07484cc8207) (w 0x40c3e6c63f10b5 0x1fc40958b008207 0x249c29886230fdf 0x174439d873f1272)) (q (w 0x2a0c42b858b0b6a 0x18fc22284cd15da 0x12dc25d885b0a9a 0xebc42981030c0a) (w 0x2154425884710a2 0x20760dc87ce8207 0x21441d784930205 0x2c0e94103908e)))))))) (q (q (q (q (q (q (q (w 0x1dbc42b482d8022 0x20723b7c44508f2 0x207656b89ad0f0a 0x2074418c53115f1) (w 0x180c31482c11086 0x207642588470aae 0xfbc1fa843d1091 0x56c0c884fb00e2)) (q (w 0x5443e7483595f2 0x20e627e851f09ee 0x20e42a684c11069 0x1d0433087010ede) (w 0x216c42a863d12d6 0x1054552476f8912 0x110421f84c1098e 0x125c3f88467136e))) (q (q (w 0x1dbc29785311092 0x211c40e86291086 0x40c1d4885310a2 0x278c56b476f9096) (w 0x20d61fa8ab0903b 0x25323b7c7cd0edd 0x129c129821f07aa 0x17442e986230c42)) (q (w 0x249c0bf818106a6 0x1da434086630e82 0x16d431b876d0ed6 0x215c1b581510b16) (w 0x147c20c8abf0f9e 0x2114427885109fa 0x94e42a8401101e 0x94c2a6846715d9)))) (q (q (q (w 0x210c0f182e90b42 0x214c42386290c32 0x216c30281030752 0x2c34297884884a7) (w 0x2c32253c47908ce 0x1db6269884b1062 0x20e62c885931299 0x18cc31083690a0e)) (q (w 0x24e44e687530c6a 0x2a742d9883115ae 0x210c17484a70eda 0x94c26986290c32) (w 0x2114427885110b6 0x10041d48853101e 0x1dbc302884b0206 0x2407586be8207))) (q (q (w 0x1dbc2fd810284a7 0x129e1d8843c8207 0x16ba2fdc9650ba9 0x195435d476d8696) (w 0x40e3e681028edf 0xffa41dc9e90321 0x110421d883f80ba 0x22be5898848913f)) (q (w 0x177c2f282691451 0x2aec535863c84d3 0x2c62504c85510ae 0x2c4a552c4c90762) (w 0x1e1a55cc49309c6 0x6043f881ab0176 0x43421684330d2e 0x268426484cd0762))))) (q (q (q (q (w 0x13e438186ff0d02 0x12c43e7836b02a2 0x210c27e84b50a3a 0x26c427c4ac787ea) (w 0xdac28581510c72 0x10b41d8895a95b7 0x25ac50486f30a9e 0x124c5524a0990a2)) (q (w 0x2b1c271854d088a 0xebc42a884907ea 0x212c314884710a2 0x21441d781031572) (w 0x138c4574aa5908e 0x212c55284930a5e 0x211c42883af0206 0x2ae62858abc954b))) (q (q (w 0x21224d1c9a3085d 0x2b1e1f783f51366 0x2bae2c481ef0b09 0x1fc22b883b085d) (w 0x40c56388549077 0x2c06552841915f3 0x13f4580881d09f1 0x210c28f87cf02a2)) (q (w 0x2822580caa50c52 0x11e4233884907ea 0x21545528103088a 0x2a2257ccaf91413) (w 0x21042f18351070e 0x43408988570cc6 0x1a5c2d985b50e06 0x142c1b58adb09f2)))) (q (q (q (w 0x6e43f887cf02b6 0x2be427487ab035a 0x21545808a090a9a 0xca2504c6291086) (w 0x17ea57cc2e10242 0x4b440845fb8b6a 0x28244254b01824a 0x2c3e08f84cc9413)) (q (w 0x48c58cc49709a1 0x119c1e18441136e 0x14bc29888490fe2 0xf2426849b79096) (w 0x2a944db8a08963b 0xfc2081c7cd0206 0x14bc27b84f9091a 0x26c64d884f687e3))) (q (q (w 0x22be425852f115d 0x21524dbc5b30bc5 0x1d94504c6330b6a 0x2a9642d860710ae) (w 0x2c7e27e810310b2 0x1eac42083390c45 0x214c08d812b0b16 0x22bc3998a8b0fe2)) (q (w 0x1da44938b1f0a62 0x12d427e88571412 0x216c303884b0962 0x21441d7810310b2) (w 0x7842d04841908e 0x11cc54e82690b92 0x12c425a8aed163f 0x21044238851075e)))))) (q (q (q (q (q (w 0x17c42d286329643 0x10ca2d2c9cd09ea 0x2ae43f74b239342 0x2b5c3a989e30c46) (w 0x152413485891272 0x2c4c266884910aa 0x1f3c25884b51642 0x216c303884b0a3a)) (q (w 0x21441d7810310b2 0x1cca3f7c841108e 0x21043f788af163e 0x21441d784b1096a) (w 0x4343884733908e 0x63c3f847ef899a 0x22be19783889083 0x73a58fc10d099d))) (q (q (w 0xb044b84b21805e 0x1fc0a6868a92e3 0x6e40d687f10f9e 0x2c9e02e8810964b) (w 0x15444988a171575 0x20c44254a178c0e 0x1fc40a687ee9063 0x1fbe0dc81ad0f9e)) (q (w 0x6b43c386f10fe1 0x1ccc2a684450382 0x26c450446f19092 0x1fc40a686070a16) (w 0x215c0dc81ad0f9e 0x1fbc24486f11506 0x1ccc081885910b6 0x16f44a646f19096)))) (q (q (q (w 0x138c37847338b7e 0x20c44238851075e 0x1fbe4b285d08de3 0x20c638186630f09) (w 0x13da4d8c4890999 0x94a504c14d0a16 0x19e401c425381e2 0xc426840398eba)) (q (w 0x1a4437383b89653 0xec424484c89657 0xfbc5584b2d89ea 0x2a0654084909563) (w 0x188a597c11b0999 0x2cc62cb85d7043e 0x1eaa599c5b50c65 0x141426f87cf0362))) (q (q (w 0x25ac4cf853f0a82 0x126259ac85b08a6 0x2cde26784c901d6 0x7c1f84b39877e) (w 0x1fc40a687110322 0x1e1c0d781a50f9e 0x203c427853f08aa 0xefc2ce858087e3)) (q (w 0x137c1f887aa901f 0x1c0433084db09aa 0xfc642d896b133e 0x1884319858914f1) (w 0x27343ba89270c0e 0x267c29c844515ae 0x215c42d83f112d6 0x47c10843f1966a))))) (q (q (q (q (w 0xfc628183f094f3 0x1fc40aa86f70921 0x111c59784f90736 0x2b5c3b8848913c6) (w 0x211442783f5106a 0x135426f87ab10aa 0x216c1f884d309b6 0x178c1f485e087e3)) (q (w 0x25d61e48974909f 0x2ab2597c2bd0bc9 0x123a1f8c50307e2 0x2cd62f985f101c2) (w 0x10c4216804b07f5 0x2c760968b1c87f7 0x2106086811b1081 0x16aa1f8c3f11095))) (q (q (w 0x1caa59dc40f080a 0x181c5994b3d8cb2 0x4260848142967f 0x2d062c383e30b05) (w 0x133a5a1c10d09a1 0xbf41724b458792 0x2d261e083ae968f 0x20424d3c9a7031d)) (q (w 0x13e208ec11d0232 0xf7c59b476d8eda 0xe9459c4b4b874a 0x2d3608689b09673) (w 0x212a5a7c4890be9 0x21340e08787164a 0xb045a743f187e2 0x2d3e28a853e964b)))) (q (q (q (w 0xdac29f899b0c71 0xdc108499b8a2a 0xb9a5a8c5830b02 0x2d4e196832b05f6) (w 0x257a54cca990659 0x4b45a2495f895e 0x12d420c891296ab 0x2d5e22989409227)) (q (w 0x8ea5acc6570dd9 0x17c234ec6530d3a 0x14fa5adc7750e9a 0xb741964b5d88a6) (w 0x16242ba4b5f824a 0x2d8e0a2871096c3 0x1bc61d283a90de1 0x17925b2c4d30841))) (q (q (w 0x14f44264b67888a 0x134c5b4c9390e12 0x2db622285e296d7 0x1d9a5b7c113031d) (w 0xdd41c4476788a6 0x2dce0c584f696e3 0x1d825bac1a10fe1 0xf0c2c04b7787de)) (q (w 0x214c2a8857096f3 0x10ec4d98b7b8762 0x2c4c5bd84c896fb 0x25dc5ba4b7b8912) (w 0xfc4424843f00e2 0xf144ae84ce96eb 0xfbc5bd84f492bb 0x2c9c2204b7b96fa))))))) (q (q (q (q (q (q (w 0x2c9e1e189b312ba 0x17ca5bfc5250ba9 0x133a306c60d058a 0x2c4c1e18b2701d6) (w 0x2e063038b0c964f 0x2e0e1d283bb166d 0x137c267811d0f55 0x2564313411d89a6)) (q (w 0x3c427a86fd124e 0xea45808b090912 0xbc1ff88110422 0x2b1c26983eb00ba) (w 0x216c59389b30882 0x161c114858910aa 0x211c2ac8b790786 0x1bf642583f11092))) (q (q (w 0x1c3449386070c41 0x216442d884d0a72 0x2de437e84450b12 0x211c1f888490ab2) (w 0x1eac0038a788dfb 0x134c26f811d099e 0x1c360928ac4823b 0x161c114811d0df9)) (q (w 0x216c42683c316f2 0xfc442488470ab2 0x1bf63038636823b 0x212442b858b16f5) (w 0x1c844b5870107e2 0x212c42c88530eea 0x2104266481189a6 0x17c42d5848909e6)))) (q (q (q (w 0x2dec54e861b0b66 0x137c5c187ab1022 0x21444258aad09a6 0x19842a883f11092) (w 0x1d34390896b0e02 0x214c56b8a6f0eea 0x1c2456f885910b6 0x1b9a408c8551272)) (q (w 0x47440848418d22 0x7d42b9411d909a 0xc3c31145938b26 0x25661f7843e9023) (w 0x84253cc3b10ae1 0x1d3c3094ac7805e 0x2bac31346138dba 0xbd425286128e9f))) (q (q (w 0x125c09284cc85eb 0x18e417a8632894b 0x1cec30d85d085eb 0x16d44ce89390c66) (w 0x2c9c222885710aa 0x184e26983f11092 0x174423281bb0f0d 0x21542da89390e76)) (q (w 0x214c2c584df0f56 0x215c4268b690c26 0x105c2ef461390b6 0x214e2348a508f0f) (w 0x2a5a4cec3210c05 0x20fc2204a9788de 0xc6a41fc3c31366 0x124c429474f8e9e))))) (q (q (q (q (w 0x21444238b13164e 0x1f3c1f78b7495bf 0x16cc31c836b0eda 0x214429f8445153a) (w 0x1a3456b8a6f13c6 0xeec44f476d8d26 0x1db422283a315d7 0x24e438487630a7e)) (q (w 0x18a4421884b10aa 0x1db61f8884915be 0x9a23bbc4170eed 0x1ddc54e47878f0e) (w 0x227c1f182688eef 0x1db2421c46f0746 0x184c08e884d16d6 0x184e20a8aa8823b))) (q (q (w 0x15c2167c6b9059d 0xf1c221476d87ae 0x474281884a878f 0x12bc24c411d909a) (w 0x133c0758b129553 0x39c5624adf8786 0xfac4ad4b0181de 0x1d4c3104b278b02)) (q (w 0x2dae112821096d3 0x13225bac4170875 0x4725bdc3bb092e 0x15644ad4b858372) (w 0x2a745c04b878746 0x1bc40b883c310b6 0x21441f88849023a 0x2e1a5c0c4d3108e)))) (q (q (q (w 0xfc44248b0d0786 0x2c3642d884710a2 0x31c564819b1589 0x2ac42f185870912) (w 0x10ec20b87770ab2 0x16cc3b94ab18882 0x2c345588b81170f 0x139c550885b0c0e)) (q (w 0x212408e86f102e2 0x17a4423885107e2 0x2e143e7884b0a16 0x142c5524ab189a6) (w 0x1f3e5c287cf1096 0x162442a872316f9 0x105457b87cf0bbe 0x2ac42a68b850a4e))) (q (q (w 0x211c42886f102e2 0x1c8e08e83f11092 0x15323e7c9ab06a5 0x5c4293885589ce) (w 0x21441f888490de2 0x40c1d18b85108e 0x47608e872310b2 0xc9a1f8c0710879)) (q (w 0x1adc16946f18582 0x211e08986968e47 0x2ad208ec7cd0239 0x198c1a947cd8226) (w 0x214656485869093 0x25ca4d5c2930711 0x13da552c46516fe 0xd5c1934ab182a2)))))) (q (q (q (q (q (w 0xcc07581ce956b 0x21d426f87ac961b 0x2dfe26f842096fb 0x25825c0c36b0c71) (w 0x2a8c1e284cf095e 0x16542cb8732970b 0x2e26052843e8e67 0x2e2e0a981570cad)) (q (w 0x2e360aa81590ca9 0x147628f851d075d 0x181c2f8451f8a9a 0xbc1428b6a971f) (w 0x2e4620b8aa096d7 0xa325c9c2b30519 0x2942214b958552 0x29b410a8290972f))) (q (q (w 0xa3c52182909733 0x2e6e124828a9487 0x2db25cec2050b05 0x104c1ff4b6d8b66) (w 0x2e864f0842e973f 0x250e31389430ae9 0xa2a5d1c2290429 0x54450c4205840a)) (q (w 0x5342988190974b 0x286452e8a86974f 0x1d8c52b4a5d86d6 0x7bc13e4a57928e) (w 0x2eae39085729753 0x2ea2511ca230ba1 0x2c342674bad8d5e 0x7bc49d4b0d8992)))) (q (q (q (w 0x24ee2c085870b12 0x2ebe0f082a91415 0xb5e5cc82d70519 0x26423a5c74b0be5) (w 0x1a924c8c43b152e 0x28b2352ca8f046e 0x1f725d8c979015a 0x2aa42674bb38342)) (q (w 0x2ede1e28aa3176b 0x18a459c83fd090d 0xf0c1f3865f0882 0x27545018b990562) (w 0x4ac09481231052 0x6a443f8a2d04e2 0x2eda4eac9791762 0x29dc0b588290c52))) (q (q (w 0x2ec44bc89d5033a 0x74a4eac87f145a 0xac450a4bb981d2 0x2ef609489789777) (w 0x2e6410a81e10491 0x2e6402f8bbf9486 0x2e7e5cf84409783 0xea42764bc38cbe)) (q (w 0x99400a4bc58282 0xcf41468bc78bc2 0x1d4c53388df0562 0x23842a885771232) (w 0x12dc47187390c06 0x226446c8bc5075e 0xeec1d881ef1762 0x80c51683c314f6))))) (q (q (q (q (w 0xca426684d3065e 0x155c5e080ed01de 0x2f0c1e283c3039e 0x27541a48a2d1132) (w 0x23745d88979033a 0x237c48e865a9793 0xf0c53d82b10526 0x111432f828d0762)) (q (w 0x2f24565806100be 0x25e40ce8a2d03de 0x17c5214bc99762 0x27541a48bc90522) (w 0x2f265d88979033a 0x133a5e5c3870651 0x2f36220895f92be 0x2f3e1e28aa30cbe))) (q (q (w 0x175c3a38663145d 0x54415888df123a 0xa4c463863b0fba 0x111432f83c30462) (w 0xa441478063152a 0x2f245de81231052 0x2ec44bc8a2d13aa 0x25e2517c9790342)) (q (w 0x1b6c46e4bbd8342 0x8c414682b111be 0x2ec44d689cd06a6 0x231c5de87dd02a2) (w 0x28fc18d46db93aa 0x28bc0f786db0d82 0x2f24086812b10ce 0x2ef43ee836b12f2)))) (q (q (q (w 0xf841e546db93aa 0x298a4eac4d1099a 0x82c1954a2f89be 0x7440e7829094c7) (w 0xe4c1ca865e9763 0x2b40948bce977b 0xffc5e283289793 0x134426683bb177e)) (q (w 0x209458080ed01de 0x2b40ce89d900c2 0x1b6c29488cb1792 0x121a5dfc979145a) (w 0x16840d4833d178e 0xca41018281178a 0x133416b83bb065a 0x20940ce80ed01de))) (q (q (w 0x2efc54a865f0786 0x1b6c29488cb1792 0x2f044bc8a2d015a 0x2efc32f83c313b2) (w 0x2b40ce88cb1792 0x1b6c2948979145a 0xac450a84ec85af 0x162c32d4bc18196)) (q (w 0x13ac23488d511a2 0x25f41d88bbd1782 0x232c32f84450776 0xa440f786db0a52) (w 0xb5c02f828d0526 0x2b45df8a95033a 0x1262275c979145a 0x32c00786011776))))))))) (q (q (q (q (q (q (q (q (w 0x17c5df8a95051a 0x28b4056819d05ae 0x2f2c27584cd12f2 0xb5c02f8b99051a) (w 0x6745df865f0786 0x14a44658bc9015a 0xb5e4bc8a2d0db6 0x18c10a83c30cbd)) (q (w 0x2b4147828d044e 0xf0c0318b9889d7 0x299a32dc441087e 0x235419c84df0072) (w 0x1f6c24388d10802 0x197c1dd81a10562 0x232453d8b9900c6 0x1edc08688931046))) (q (q (w 0x1e4402088650236 0x48c412865b0196 0x232c5e482d70256 0x14a44bc8a2d015a) (w 0x17f45bc40398db6 0xf9c5a583e90992 0x196c06582b1090e 0x197c1fe80ad0256)) (q (w 0x48c41280390786 0x14a44658bc905ae 0xe651689790db6 0x8540f181a11491) (w 0x904031865f0786 0x280c147828d09d6 0x209409580ad0072 0x232c5e482d70246)))) (q (q (q (w 0x25e451686db0a52 0x161c11482108073 0x291c1a940cb8b02 0x121e48e88de85af) (w 0xf1455184af099d 0x197e2a785b089d7 0x161236dc72f0b5d 0xf0c2c3472f87d6)) (q (w 0x2d2e1e180ca948f 0x7e411b85510c99 0x89c17383288c9b 0x2eee5a9821303c6) (w 0x2e025dfcbb509a1 0x23442f085b30a2a 0x16240d48791053a 0x1d8c13c85750526))) (q (q (w 0x1b3c4a389b9129e 0xe442589790c76 0x2864294897d0762 0x212c0a288cf046e) (w 0x7e45e0c0390a52 0x212c030844312fa 0x14a443e81610fb6 0x2f164bc816b0072)) (q (w 0x235426f85150a85 0x1b444cf81a70f6e 0x7bc19682c106aa 0x11144678bc1046e) (w 0x51431d8acb0886 0x5843ed884b00c2 0x2f14432816b10fa 0x14a44bc8039032e))))) (q (q (q (q (w 0x6a44864bc1939e 0x15ba5e2c03912f2 0x5843ee884d028a 0xe44e7816b10fe) (w 0x2f0446f8bc512f2 0x2b925e3cbc111ba 0x18ec5d2850b06d6 0x2eec326886695cb)) (q (w 0x25e40cb814511c2 0x2f2643f8039109a 0x7ce0fd81f31461 0x3e407b88390aea) (w 0x1ee44a7867f02fe 0x1b442dd85b911c6 0xdac57284e50d9e 0x124c50984cd174a))) (q (q (w 0xec424d88dd1792 0x2f1c56584431326 0x1f7443f8a9114f6 0x235c413884d118e) (w 0x1840b58bc1112e 0x5144e7804102c2 0x25e401c8197137a 0x2e941b58b1482c3)) (q (w 0x23843018a130c0a 0x29ec31d864d0aae 0x1f744638039109a 0x276c0a2886711ba) (w 0x13441d880390d7e 0x286224dc979032e 0x234c301860514ae 0x219453e864d0aae)))) (q (q (q (w 0x126c294884b0fb6 0x29ec35f84d10762 0x29dc0af80ed01de 0x51401c81611602) (w 0x3b64bc819713b6 0x57e54785250a85 0x3b44ed89bd1709 0x17c2076c979032e)) (q (w 0xa743c541618aa2 0x238c2d388dc832f 0x1ee401c884d178a 0x25e409588670236) (w 0x3b44bc819d021a 0x3b40ce89788937 0x235419c8a2e8aaf 0x6a43ed87910a2a))) (q (q (w 0x126c29487b70342 0x25e4076819d0236 0xe2c42083b68b4f 0x1b3e29488648c9b) (w 0x3b44c085a70936 0x1b3c433449b92f2 0x1b3e51d85f48b4f 0x1e42420c6af04f1)) (q (w 0x1eda517c7930a52 0x212a52bc7b90a52 0xc5a426c84d0a52 0x2de44734a778596) (w 0x2c4a53ec5650ace 0x6a41f38ae58bfa 0x4a406585590b96 0xf0c4bc80ed1302)))))) (q (q (q (q (q (w 0x29ec54883950072 0xe442643e78936 0xf9c4af8ac4909b 0x29ec1e18a910882) (w 0x2b121f3c49b14fa 0x126e1e18a91179a 0x130625784c112c1 0x257e46f852911a1)) (q (w 0x2c56470852911a5 0x2f0651f852911a9 0x4c220898714a1 0xebc1fe843e930f) (w 0x261c1e183bb1326 0x28f42d749878026 0xfbc53f823704f2 0x28c251ec84d087e))) (q (q (w 0xfe2518c3910aba 0xe34278840716b2 0x1e451885b10b5a 0x13c611b8a5506a6) (w 0x8dc278829504f1 0x17741c4836514fe 0xb240d48a2f147a 0xcbc19a83310396)) (q (w 0x198c537831b063a 0x1c9438f86af0d92 0xf0c53d81f90aea 0x26042d384250762) (w 0xf9c4af884d01da 0x10408d8a57021a 0x155c0948123139e 0x18aa278c58912f2)))) (q (q (q (w 0xd2427884c90926 0x4a409189cf130e 0xf9c4af89790aae 0x2f044bc44f1937a) (w 0x294615b8b70947b 0xc6c51ec3391479 0x15442b9894f0d8a 0x2c545a58a7b03f2)) (q (w 0x29143148a7f0ab2 0x169c01c858909e2 0x43442680ed1302 0x273c009811b14ae) (w 0x25e42ab81290246 0x235429488e289e3 0x29145d28bb296b3 0x29fc2a88b150c52))) (q (q (w 0x2ece463884d12f2 0x23525e0c55114fd 0x15dc5d98529146e 0x26fc4a789ad0ea6) (w 0x7e418d86c50d82 0x2c4c2648a7b0762 0x43442686050966 0x257c09189cf130e)) (q (w 0x295c51e89bd07ce 0x169c2ab81290236 0x12ce07689791302 0x150a5e2c6071629) (w 0x12fc13484fd088a 0x28dc07a8bc50926 0x19dc4cf8753026e 0x18ec18d86c7137e))))) (q (q (q (q (w 0x273c4c383a9021a 0x26f41f3895f0246 0x26042d38129147a 0x12cc5ac84df01da) (w 0x155c08d8a5709e2 0x25f42c244b392f2 0x12cc0f781f914f6 0x3b44c085a7118e)) (q (w 0x12ce278884d12f2 0x29ec2a1c3c30b09 0x25f642681ef03f2 0x2c4c5a584930ab1) (w 0x2f142f84bc78026 0x13242448493162a 0x2d645d985770762 0x1b144a784b30a52))) (q (q (w 0xc6c3608a3b135a 0x13c451e810d12fa 0x29ec2d3811b14ae 0x273c4de8987178e) (w 0x257c2ab81290246 0x25e4076898107ce 0x2f413c44b38072 0x18a4522823714aa)) (q (w 0x1d4c09c8625178a 0x1b1c4df89b90cee 0x18ec0fc831b0d8a 0xce4269810d109a) (w 0x169c08d8a5716b2 0x25e453f80ed1302 0x13142208477145e 0xf9c4af85570966)))) (q (q (q (w 0x189c2c4897c817b 0x1cc436489270636 0x291411b85b10e6a 0x2d2c2a785590c52) (w 0xfbc53f80bd14f6 0x13145ac84430672 0xe431d84b309a6 0x213407689810b4e)) (q (w 0x4c08d8a57021a 0x155c0948123139e 0xf8c26740bd92f2 0x199c03340ed87d6) (w 0x9b403240678ca2 0x2f451643e784ca 0xbc0188586817b 0x249c30386228967))) (q (q (w 0x155e0d480b289e3 0x241a333c9830179 0x68429146c188ca 0x25f627684cc8d8b) (w 0x246e0fc891b14a9 0x260e1d1898f15d5 0x246c2d382e10d7d 0xe424b84d10762)) (q (w 0x28b4054819b00e2 0x29ec4268979017a 0x8dc1a486670c56 0x42a4c3ca7f109a) (w 0x180c07984b70612 0x269451e83168217 0x21340fc8a550d52 0xc2417085a68613))))))) (q (q (q (q (q (q (w 0x69c52b810b0582 0x2c5424b84cd0342 0x1c411b89870aa2 0x1cdc333819b0332) (w 0x29ec4bc80bd109a 0x26ac13e410b94fe 0x1c9419783098d5e 0x7e41d8857714c2)) (q (w 0xb7407885a709a2 0x66c03882c106ae 0x261e4bc80bd109a 0x18d44d5c60716b1) (w 0xa744af85e30b66 0x27341b2827d0526 0x1c9438f83630d5e 0x10dc48d85770462))) (q (q (w 0x664038863b0762 0x2f4516809d145e 0x261c3148b1512f2 0x178a38fc84d03f2) (w 0xa744af846916ea 0x17c248dc84d0526 0x9f43538a3b1356 0x122425783af1236)) (q (w 0x7e438f84d1099e 0x15444c386bf0b4e 0x42c5228629162a 0x28bc53d8a7f1306) (w 0x1c401c89bd109a 0x2a404e819b13b6 0x199c4bc80bd145a 0x161c2fe85588217)))) (q (q (q (w 0x276c08583c3158a 0x25e405e8a2d0336 0xc342ac80ca8217 0x2b1424b83c30072) (w 0x28b405480a3039e 0x42c4bc819b13b6 0x260c2764667817a 0x199c2d383290282)) (q (w 0x2b1456f84af01e2 0x2a4051810b039e 0x2f4516819b13b6 0x2f042bb45a792f2) (w 0xb8458a8a7b03de 0x1afc07884d10762 0x73c01c85a7042e 0x276c05480a30216))) (q (q (w 0x2f451689790336 0xa742f2895e8ccf 0x199c39286af04fa 0x89407884d1086e) (w 0x85c10986bf0452 0xe44268a2f0b4e 0x73c0f7809d00e2 0x28b405480a30216)) (q (w 0x25e405e819b13b6 0xd3c0f786f08073 0x2f6357866304f2 0xcac19381271771) (w 0x85e0fc88da8217 0x11bc13483e30881 0x7841128a4884f3 0xc9c093821303c6))))) (q (q (q (q (w 0x111437d446f8652 0xb0c1b3834e8b4f 0xef61de872e86cf 0x18d2333c26f0021) (w 0x1a6410046f18b6a 0x3dc0bf46fb8c9e 0x15442f9471f829e 0x20404787808e4b)) (q (w 0x1fec03e878e8e5f 0x27bc08e484d8e5e 0x257e08987789237 0x1de2355c6ab04fd) (w 0x7e44e44979811e 0x85e10b8866930f 0x21ec3fd814b0fb1 0x20240a587e69357))) (q (q (w 0x145429e49bd9112 0x273e32085d0937f 0x2b3a4f7c453085d 0x29d43494a2d8c92) (w 0x8ec32a86a0945f 0x2916157879e947b 0x23cc008800b0dc5 0xaac153800a8dc7)) (q (w 0x4400588189493 0x73c1454a579106 0x7b4008800b03a2 0xa2c02c8b2094c3) (w 0x5452b4a75851a 0xd8c31482e494af 0x298600a8a6094f7 0x200c00580110dbd)))) (q (q (q (w 0x28a253fc803002a 0x2b3e2f085e50836 0x74258ac3590515 0xa2c1478241014e) (w 0x89c14542418552 0x11944604b218456 0x5a44144b5988aa 0x2b6a5bac87f02d6)) (q (w 0x137c3d14bb387ea 0x137c3db4bc18fd6 0x3b42d04bc591aa 0x2f1e232892e81db) (w 0x1c6e32c871b0aa9 0x625e4c3f50859 0x2f2e053809b0142 0x2f3654980371769))) (q (q (w 0x13d41d88b230dfd 0x2c8e09589d68dff 0x2f3e09480310339 0xe8c1d4849912f9) (w 0x140c28a87da92fb 0x2f4e30388c297a3 0x1e7a5eac6071205 0x18a45df4bd78c0e)) (q (w 0xd8c0748a7a977f 0x2f6e2a8886c97b3 0xd8a5eec3610521 0xaac00a837305b6) (w 0x149a5efc283054e 0x284a5f0c3a3074a 0x16d44034a1397a2 0x2f9626f8aa497c7)))))) (q (q (q (q (q (w 0x2f9e2668ae7025d 0x12cc5f4c20d051d 0x11ec23f83ae97d7 0xb4019828e88f7) (w 0x2fb6140832688ff 0x25604a80990dbd 0x2c84147805b0491 0x89e115822703c2)) (q (w 0x268a5f7c58b0ba5 0xa324d1c52f07ea 0x11f42a64bf180e2 0x2fce1fa87fc88fb) (w 0x1f225fac3f509f1 0x16d438e4bf78372 0x19042da87ee8e3b 0x8bc1f585a28fdf))) (q (q (w 0x2fee11b85ac97f3 0x5d25fec5030ff9 0x254431e4bff80c2 0xfa42d149518aa2) (w 0x300e1358a0a9803 0x137c3d24c0583d2 0xe941d48484980f 0x302e02d828a9813)) (q (w 0xcac19380e905cd 0x1f242328b4e81d3 0x2d3e0dd81b10f02 0x3036112811f0655) (w 0xa3a32dc0a50cb5 0x12044264c0b9816 0x2ad40744c0f88e6 0x8b4114828e956b)))) (q (q (q (w 0x304e0918bb09823 0x26040b5816913ad 0xe8c13c4c158256 0xe8c1ff891484f3) (w 0x283e0908a0e922b 0x218a500c0a11401 0x218a60bc87108a6 0x18141854c19811e)) (q (w 0x18dc07a8c1b8582 0x26b44e6817f06a2 0x195a60ec36b0cfa 0x156260fc6e50106) (w 0x6b401c45598732 0x17262b485c89843 0x252309c3970c25 0x14c45834095813a))) (q (q (w 0x2a3e3208a8e813b 0x1bf2416c0151059 0x190454346fd8c7e 0x2af62978abc950f) (w 0x2c6a504c5311411 0x14bc55c4b078a66 0x25de29889769573 0x28c258dc0390239)) (q (w 0x19245ae4a31839a 0x2a061c78a8096bb 0x196a3b3c6490ecd 0x190452e465b800e) (w 0x28f60e48a3c94bb 0x2bca260c3970981 0x18fc5554af38c8a 0x20ee299883a9557))))) (q (q (q (q (w 0x2a92598c6451661 0x157c3994aa58c92 0x2e160068b848e67 0x20e20f9c1c703e5) (w 0x19040af48398abe 0x2f963238be482bf 0x2da5a7c649169d 0x20b205ac0b5000e)) (q (w 0x192422f40b783da 0x20b629589ee88bf 0x2cfa4f7c52b16b9 0x7a45d74b3f8c8a) (w 0x20d6297883496bb 0x2f0a4cdc6431335 0x69c5a74baf815a 0x1a9632086a4969f))) (q (q (w 0x2f0e32886690121 0x2ca252bc88314ad 0x15442b94b29805a 0x16de2db894c9847) (w 0x2e8a612ca1b0711 0x14f2613c0370afa 0x30a63ad8515133e 0x30ae3bf84550fb1)) (q (w 0xa2c60582650491 0x30be19e8388985b 0xa3a618c3a31451 0x84a619c07103de) (w 0x178261ac2e70012 0x12ca61bc5670ad2 0x80c5054c398bfe 0xb41954c3b8416)))) (q (q (q (w 0x30c661885a0987b 0x73a61fc2e10659 0x168a620c01103da 0x1e022d1c5831682) (w 0x115c621c7ff0382 0x12142a64c4588a6 0x12161d283a90962 0x42e0858209039d)) (q (w 0x311e3c98457116d 0x312605580a50dbd 0x23f647e858b1215 0x292400880151761) (w 0x312e15382ab03da 0x292400880150dc1 0x1c4a524c2ab054e 0x23dc0058011002a))) (q (q (w 0x8ac153833d189b 0x2a962da8aa48457 0x16c2627c12b13b5 0x18543014c5187ea) (w 0x314e30286028c2b 0x277a62ac0a11301 0xd944ef4b15962a 0x11dc23981c298af)) (q (w 0xa3c39c844098b3 0x31761148ace98b7 0x317e1ba837314c1 0xca2538c2bb14e1) (w 0x3e417c4c61823e 0xdbc0ec40f98676 0x23dc30388f285f3 0x1c4c30386e28677)))))))) (q (q (q (q (q (q (q (w 0xcec0058011002a 0x1714036826e8677 0x4400a81d480db 0x168a631c5650016) (w 0xb5405b4c658416 0x31a600a81ce98cf 0x241a635c2a716e1 0x142c46a4c6d8c0e)) (q (w 0x94434e4c6f8fd6 0x31ce303887498e3 0x188a63ac5eb1575 0x2ac1e34c778b16) (w 0x18a42ac8b78878f 0x31ee6138b0c98f3 0x31f60a481470cad 0x2c3a63fc1110cad))) (q (q (w 0x1cf45474b0f8912 0x6c43d2473d950e 0xde416a83629903 0xad415c8c669907) (w 0xddc0b28362856b 0x321e0928328990b 0x30f202ac05504dd 0x170c2f14c3d805e)) (q (w 0x320e0b38c829913 0x17ca3a5c74b0ae5 0x2d3c3ff4c8b9476 0x323614e8780969f) (w 0xc9a618cc31159d 0x18c21f4c8f8416 0x81c6334c9180b6 0x1bf2649c3290656)))) (q (q (q (w 0x15ca64ac63f0eca 0x2a9a64bc9fb0b16 0xaac1024aa78576 0x326e30881d89933) (w 0x10ca64ec2cb0631 0x9ea64fc96b0de6 0x2b462d42d785ae 0x4400a86c298b7)) (q (w 0x32863de800b0f7a 0x54008800b0e2d 0x2c0e84ca391d6 0x2c4104ca5802a) (w 0x329e45d80150022 0x2041fa8ba10a75 0x2e860a587da8a77 0x25ea654c19112ee))) (q (q (w 0x25ea36dc2370db6 0x141429d4cab8d5e 0x21fc43e878b10f6 0x14ee01c88870fa6) (w 0x231a656c5511199 0x2e82657c8b707ea 0xe4c2644ba182b6 0xfd434b4cb1872e)) (q (w 0x217411b886e9967 0x32de3238770996b 0x32e632384df1559 0x32ee01c887f0f5e) (w 0xe44708cb90f89 0x20a428288249973 0x2c4144cbd8e0e 0x250265fc011002a))))) (q (q (q (q (w 0x56c3e44cc18c8e 0x14c43fd4cc382a2 0x5343e94cc58a5e 0x231c65b88d4998f) (w 0x25bc4bb4cb78072 0x4400c4cc984f6 0x32fe46c8cbe9997 0x4400a800b0dc1)) (q (w 0x6fc3d74ccd91ce 0x1b8e00a86e2999f 0x1a4a664c07d1991 0x7e447f48419082) (w 0x115429d4cd190ea 0x14ee3c5853510f6 0x3322669c07d12ed 0x11dc2f24cc9846e))) (q (q (w 0x27bc047893699ab 0x3366320863c99af 0x199e02d80530ccd 0x25ec43781f911f1) (w 0x16d45fd4cdb84fa 0x2804507810a99bb 0x190422b85fa8217 0x1f3e3e784f8941f)) (q (w 0x56c66fc07d0321 0x25564aa862299c3 0x922671c50d0db9 0x1434372426384c6) (w 0x136c5684ce58a22 0x338e2888ce295a3 0x7fa673c7190aa9 0x30442d14025804a)))) (q (q (q (w 0xccc32c4ce98b06 0x1c44ac4ceb866e 0x33b653585ac92b3 0xa32677c5030a7d) (w 0x12742484cf1814a 0x33ce0ab864a8923 0x336267ac10d0ef1 0x1a4a67bc5b519da)) (q (w 0x162450e48499092 0x18e42d484f8943b 0xd4c4d781948b53 0x33e63a08cd8832b) (w 0x33be320846519dd 0x1b3267dc1170c95 0x12b4068801f07aa 0x14fc31b840d0086))) (q (q (w 0x5fc0c8818f0a7a 0x19844cf87630302 0xd4436889470cfe 0x14b41b5814b0a2a) (w 0x140c4d340438c86 0x346321852d02b6 0x103617e82fb13bd 0x2c1c296c3e51579)) (q (w 0x269e0178ba28cff 0x2ac267ec1710a99 0x191463b4cff8a0a 0x340e4b68b069a03) (w 0x166a682c68d160d 0x341e2b9857707a6 0x178c508841f075d 0x342e15e8cd49a13)))))) (q (q (q (q (q (w 0x343613f818b0639 0x7c4329815319e5 0xd9c686836903ee 0x1b243578ae3069e) (w 0x33ea1b3c6930cc6 0x136c29c4cf3822a 0x343e281863699f7 0x17ca517c237145d)) (q (w 0x1c640ec85530c16 0x344e149827c9a23 0x345604480830ca9 0x1792684c4b51a11) (w 0x25bc13d4d1788e6 0x346e11b834e9a33 0xc9c605847f1771 0x2e6a531c20b14c6))) (q (q (w 0x8bc57f4b9b9816 0x34763958d0695ff 0x25ea68fc08f12ed 0xfd45294d2180fa) (w 0x25664ac85ae94a7 0x64c0f7810d0655 0x8dc16b4d2384fe 0x140c4a98ce085af)) (q (w 0x96c0334d258c86 0x43c0888411008a 0x2b0c0c083530c72 0x1a343408663139a) (w 0x52c1b587150e16 0x19e30387e8808b 0x235212dc76f05a5 0x24dc2a0476f8a06)))) (q (q (q (w 0x26de4db89089a4f 0x576328867b02b9 0x19ee0c9896f04fd 0x96e0e580dd04b5) (w 0x29b24b7c0ab17d1 0x15c0c34be9814a 0x34ae05582909a53 0x2d643c784530f39)) (q (w 0x34b6232877096b3 0x237a697c0891719 0x115445a4d318c82 0x14f42a085031a67) (w 0x306660c87f29a6b 0x329269bc08f0325 0x307a652c1ed0022 0x123424e84030112))) (q (q (w 0x1a3427b84f9174e 0x1a4c55689e307aa 0x5342828ad70ee2 0x20f43f5890b183f) (w 0x1b8a69cc8b111ea 0x140c41a46e391e6 0x34ee281879091e7 0x234269ec4190905)) (q (w 0x178a69fc7e7029a 0x2e9a5c3c445170e 0x1b92296c5050a5a 0xcaa287c5130a1e) (w 0x1a345d34513975a 0x35060ad8710975b 0x1de4349810d0a25 0x22d40a887d88a27))))) (q (q (q (q (w 0x351610380e89a87 0x18826a3c2371091 0x31826a4c5630abe 0x19845d34d4b8582) (w 0x278c20184f89a9b 0x353e2808ad70ee2 0x5b6003800902d9 0x332e00580151995)) (q (w 0x5d26a8c5150fd1 0x21720bac0070012 0x293c4824d5382b6 0x341c980ca949f) (w 0xfd43f24d558732 0x113467d4d578fb2 0x22fc2da88c099f7 0x2c00a87069ab3))) (q (q (w 0x543754d5b8022 0x25326aec0110016 0x253641b88ed1152 0x357e2f0826b159d) (w 0xfc26b0c503119d 0x8dc58243f1888a 0x358e2828abc960b 0x308a6b2c26b0bc1)) (q (w 0x2eb43814d6783f2 0x35a63318354975b 0x20ee1fa814d1075 0x221c4038ce10f35) (w 0x1fec670878e9ad7 0x1ff40478ca89adb 0x20226b7c87d116a 0x9f40c88c8d991a)))) (q (q (q (w 0x23526b8c6af0d1a 0x223448287eb174a 0x35d60a58a189ae7 0x35de44687eb101a) (w 0x1a926bccba71add 0x22dc3c98c470102 0x2eb65d68ab89af7 0x42608f810918c1)) (q (w 0xafe0f181e7057d 0x35f643d808f0fe9 0x35fe3fa86a51011 0x1e3a0cbc1971111) (w 0x2c1a6c0c8c1053a 0x25b46544d838296 0x361e6bc87d29b0b 0x52c3bf4d899952))) (q (q (w 0x362e4de829d0f16 0x30ac6bc87850fe9 0x267c6b786430a7e 0x1a9c35689ad0cc2) (w 0x1ab6426827d109a 0x233a3c2cc0d0711 0x4345614c0d9ad6 0x1ebc68f87a49ad7)) (q (w 0x20926bcc7b50f6e 0x363600a80110016 0x363e1c482bd0385 0x23126aec8ef1ab9) (w 0x1e426c8c7b509be 0x1bea6c9c78b1a3e 0x175c13e8597038e 0x347c46846fb853a))))))) (q (q (q (q (q (q (w 0x24bc37d4d959112 0x23540ad888c8df7 0x36364658d8c925f 0x347c6cbc4df1119) (w 0x35e65e28d911af2 0x11543d084df0ef9 0x366629e853f1b22 0x1e2a665c7971995)) (q (w 0x24fc6cc4d9b80fa 0x1fd46be8d869b3b 0x367e5098aac9b0f 0x365c3d74da18a6a) (w 0x368e28a87ea9b2f 0x1126d2c5150fb1 0x1a3468f87d9103e 0x140c6cc40458e2a))) (q (q (w 0x2dfe5bf880c9b4f 0x178a099c13302fd 0x2e3464d4da998b2 0x44440b8877111a) (w 0x158c0c9819112ee 0x364422989229937 0x36ae29a853d0a7e 0x57c4824dad927e)) (q (w 0x2aac371415f9212 0x23045e388bc9b5f 0x36c63da88c50f1e 0x36ce0c883e517e9) (w 0x254e2818953007d 0x36d61bf837d1b19 0x254e43d89531169 0x349e4268b591a4d)))) (q (q (q (w 0x3584468829d1549 0x1332552c5031a76 0xdc4ea4db7896e 0x26aa6dcc32b09a2) (w 0x36ee0c9818f011e 0x1f4232829d0d49 0xe2415c81c29b7b 0x36fe0f081e30702)) (q (w 0x36ac38a868d1b75 0x35ba6ddc5351426 0x1a3437c8d8916e6 0x36ec6d587150e12) (w 0x2f125b9c5351426 0x1a0c38485411b4e 0x6d44268b590322 0x2f126ddc187028a))) (q (q (w 0x1a5a6e0cd9701a2 0x23cc6514dc387de 0x34d2479cd8d194e 0x36646d38d3b178a) (w 0x34d62908186994f 0x26b43848ad31ae5 0x14d450986850d06 0x35bc0ad8acc95a7)) (q (w 0x284c5698d791b0e 0x2b326b9c1310a6a 0x3134281815b09be 0x36026e2cd8d14ae) (w 0x24dc6534d818862 0x36444a94937909a 0x371e0da893692a7 0x9f26e4c329021a))))) (q (q (q (q (w 0x36064268b591b02 0xe2c02786fb02bd 0x10c42178aa5053a 0x35e40c88d951b26) (w 0x1abc34686ef0e82 0x1c24387810f0222 0x329c49b8db10e2a 0x57e098884d16b2)) (q (w 0x362237dc57d09a1 0x4345698953011e 0x35e609883291b92 0x6d40478ad30325) (w 0x4346c9c93712a6 0x35941c44d958262 0x1a46dd4d65856e 0x1f40224db186fe))) (q (q (w 0xe3c6c48d871ade 0x2dcc5698dab1b13 0x2dc6b28db11426 0x13b41d684b9096a) (w 0x13344eb83bf0afa 0x2c746ca832b09a2 0x35e416c82e10c02 0x161a6bcc1310a6a)) (q (w 0x262a6cac323098e 0x13b41d784cf0afa 0x203e0f4880f056e 0x1bbc1d881b51b01) (w 0x1c54384895b0d5e 0x13f42908dab0746 0x83c0e7880f1b62 0x7a46ca832d03de)))) (q (q (q (w 0x17f46b98dc5020e 0xe5c24484970926 0x35e419e81310a6a 0x36060988d929317) (w 0x13b46c9c4b70c05 0x134426683bf0afe 0x4c429a898b065a 0x329a4c5cd81021a)) (q (w 0x6d40a2884d126a 0x24d61bf8069030e 0x2b4c6b98d890a79 0x12d405b89351426) (w 0x159c4eb84d30972 0x160c58e84cd09da 0x17fc300831f1682 0x3604086898b05c2))) (q (q (w 0x4c429a8d79067a 0x36040868db8926b 0x24d41388af50c02 0x28440da815e9317) (w 0x124c6b984ed070e 0x1afc54d8a930912 0x14d4138830d065a 0x43419789350262)) (q (w 0x1125a0c98b1b02 0x1166c38d6f071e 0x61c3468a131ae6 0x2e4136826b0e2a) (w 0x11142418a0b0a82 0x9b629a877b056e 0x2dcc56980451b55 0x57c05c81b51426)))))) (q (q (q (q (q (w 0x12e425a80b704da 0x5d427683ad0752 0x13344ea83c109a6 0x4345a0860109a2) (w 0x262c197833d1b02 0x4c429a830d126a 0x4346e38dbe808b 0xcfc29a82070656)) (q (w 0x5d60da8dbe82bf 0x43419486011b71 0xcfc0af8175126e 0x1160988535008a) (w 0x38426b84dd1501 0x1c2458284f70a7a 0x1a0c20189ad13c6 0xfc34b80d10d0a))) (q (q (w 0x14f20afc15b0a06 0x2c143cd426d954a 0xf0603e87910f16 0x1c5434686630326) (w 0x36f43d0469784da 0x365c26f8923120a 0x1a5e09885350d2e 0x328c52b855b02bd)) (q (w 0x2f0249ac0b71b1a 0x2b4c5568d971586 0x262e0da89379426 0x17e442981010615) (w 0xe242ee8b790732 0x318c5bc430b86fa 0x295a2fcc2b70bba 0xdfc6da8aa581a2)))) (q (q (q (w 0x111418585f90712 0x1e446e1878a8617 0x64c038807d0886 0x17e629a8a1315a6) (w 0x28545bc892d15c9 0x29f42fc830b1802 0xc9c2b683c31592 0x4c429a827115ea)) (q (w 0x16846b2430b808a 0x24d452386971086 0xb0416c83250bfe 0x43402285e90616) (w 0x26cc20b85e28617 0x11dc15e8697907e 0x2b4e1be8c40926b 0x4c429a898b0615))) (q (q (w 0x1f469d430b821a 0x248c67787a09317 0x4c429a84df178a 0x2d063008ac495cb) (w 0x2d0410986011545 0x133a5b9c3290656 0xc2c5b94c41964e 0x61a185c04504e2)) (q (w 0xdfc0348ac1028a 0x17e425c84b5088a 0xef449a84ed13da 0x318c58984d317f2) (w 0x291c2c285fd03aa 0x4c429a82710786 0x4b41858323067a 0xef6022810d024a))))) (q (q (q (q (w 0x124c6e281e910a5 0x2c2225ac3970912 0x12d430184c9096e 0x363225bc53513da) (w 0x370456044b9954a 0xadc50583e7028a 0x10dc21a84b903ba 0xc141d48269088a)) (q (w 0xe4c26386030ad6 0x210c2d08d0b096e 0x4b4086833d0262 0x12de1908737024a) (w 0x2a965ff84131a69 0x1640c384190a41 0x7740348aa50886 0x41c1bf8603072e))) (q (q (w 0x111450a84b9060a 0x14d413889ed0bf2 0x1b5c0af41078262 0x446c68ca314ae) (w 0x4c429a89368833 0xdfc03481868973 0x285420c81dd1596 0x15ac18284bd0976)) (q (w 0x41c1c984c70c06 0x6d42f4810d0a6a 0xef439b84b70972 0x434190812d024a) (w 0x114185833d04e2 0x12d4564832c80d3 0x2b145a083c3126a 0xf1425a8ac8820f)))) (q (q (q (w 0x77619686bf1546 0x1a3433183c10321 0x15041f38715028a 0x111421b84351416) (w 0xea405b8269056e 0x134c4eb84ed075a 0x180426884cd1546 0x342c0ee82c105c2)) (q (w 0x9c4421810701da 0x1a402281310a6a 0x256a083c30b067a 0x29f44c181dd8bfa) (w 0xc2e2b68ac50786 0x24fc190cae504d9 0x2a6c48a84ec877b 0x1afc00384eb0132))) (q (q (w 0x6d46cf4099865a 0x180426684d30783 0xc2c1de80990a6a 0x14d41388069020e) (w 0x2092034c0450262 0x1b5c38b881902be 0x1e44068878a8133 0x1c54346819300fa)) (q (w 0x10d426484d30a82 0x2c42068c777088a 0x41e26489ed09a6 0x358468d850310f9) (w 0x10dc2f185b30c72 0x26b44e68709020e 0x1c40c986850d06 0xb0430080d100ca)))))))))) (q (q (q (w 0x60c114859f15fa 0xe245678365030a 0x36fc0f282bb1086 0x91429a833f02ea) (w 0x1e2a032c27103c2 0x63c03e879102b6 0x1c5434680d18326 0x49404c80650642)) (q (w 0x1142f4810d025a 0x4c4034833f02ea 0x2b3c1de40458a6a 0x1141958229044a) (w 0x784098853502ea 0x752022c069067e 0x112032c125025a 0x52c52e40458c52))) (q (w 0x11431540698a2a 0x1d642818d8c8133 0x27b41dd8ab70b42 0x14f407a844509fa) (w 0x19d438481370a82 0x3d608686870d06 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(18,10847144907794660253719),(21,109412682498185),(28,1835103),(29,16616688732438838669006218255830958086),(31,1288079525166702614),(33,247617326743437667335059791901),(34,4929078667499027040361361243889689),(42,71333560125763489681858699),(50,124806851911818),(51,1089956879851757596),(52,34156102444226650631823389),(54,4868283441238436891917220618305674),(74,932325396946477086),(76,3772981320090881826196367920586777),(78,12765561280205473407007),(90,927837191354318991),(91,1026919683100868776),(94,1072111691360620170398830813226),(101,8523413684433464967302),(104,86445058939811432486920214),(113,127242468005662085500534803),(116,8929061902373466046630),(118,128108541051030),(122,967288474565687992837601114483972754787021533241136453035847106101273),(124,1072092648307097530813848461337),(125,16443482301),(129,1094498417932353582),(132,65289816507440175504367752),(133,58639802162356030908260511),(142,11677712430),(153,703177750891737809656326856727),(157,118761350127763),(174,1825580289944514897476308764278790),(176,13651113095330943262802),(182,86871888846983),(183,557139818393957665187208216715),(184,8412728724089973891266),(202,232750863449850680044907839502),(203,8855274904080005603375),(226,80273610948643),(231,873790146729820294),(232,873792345753075846),(233,873796743799586950),(234,124804368777350),(236,14905419600110310195234),(237,873791246241448070),(238,73451099019200975357935814),(239,873797843311214726),(246,107214464712872),(249,2089335797133173826439968242941962),(255,10847144907794660253702),(256,10847144912192706764806),(258,1040428282691272873),(264,819750800968704134),(265,1035923583082487942),(266,1035927981128999046),(267,8486511180284925698087),(275,102266997956777),(277,833266548257185912),(285,10994520702001000833034),(286,10994736881380184383498),(288,72844938756707060769087634),(290,102266259734699),(291,95669055742090),(292,102266125508746),(293,102266259726474),(297,1035943925054292115),(301,282270278373146871828672757766),(302,124523344187269095199424524),(305,102266058154122),(307,103915594293390),(308,132506722107596),(310,871582328519323398592743014447),(316,132505044328590),(346,8412557571359201697937),(351,1080963428250927248),(359,14757656497436332810258),(360,11289920813158069854226),(361,11289920815357093109778),(363,32340979549718945017839630),(369,837769598330101906),(370,1089971177462849682),(371,1089973376486105234),(378,517250467801930458530140274575428035346498),(380,122105197404640455812202525),(386,16443408569),(388,15975727145720641536014),(389,1094506666350207126),(413,1089970077414260853),(435,174241189120177733403786993010358222077983),(461,14794739153262386675778),(475,1468216364308684806),(476,1468229558448218118),(480,8264794437343102353496),(483,1040445326933483655),(485,1035941177416278150),(498,2842911),(502,8892371093803075444872),(504,932356186828316687),(507,127007620407462),(508,12175256455500821782538),(509,6775141880085588885621298107613254),(511,13691871370),(518,132503299317935),(528,6510305368),(559,13577312604388663763017),(565,8412670175645416308881),(567,569508639911113082435357892764),(568,68916594069877852527411339),(573,8412728724089973784721),(574,72846193360509896266252482),(575,96768768532615),(578,72543851184605551442641040),(579,1080990369439359072),(583,1522266157712302098),(584,1522279352187379730),(588,133055135768722),(589,1040456872140914830),(594,133605159788691),(595,936862535503691847),(601,127008760782983),(608,1026940026213752974),(613,8412661165696778182803),(629,117111881121927),(632,15532735037343917735992),(647,123314123386407213708361757),(649,455617247536057158073671999502),(653,2028478672963555933725056765018140),(654,8412728729037172129949),(655,68917073725758914401157277),(657,15034196124),(658,3023201),(662,32342344752912628957028366),(669,510087516992221476191004475439),(673,127558852665510),(681,194620672491619),(682,194621209362531),(683,7600842272124269838470),(684,1982691),(695,2292177235514390831474343319674906),(713,13208413748962376736809),(716,13282160193960348811304),(717,13282196226605859799080),(720,128108541313192),(721,1080990919329906854),(722,567652471836961079992657672206893076668498),(723,132502963167313),(724,63145347830451359732031829871780257818),(731,153825742750172195952898288667683769876514),(736,13429734148749316948012),(738,16108069068),(739,16108069036),(740,15906611372),(765,4722875448457719054384),(774,1666395090622799925),(777,1026942225236975816),(778,8966135550450710519986),(779,16443654324),(780,16443408564),(798,28455207006),(805,14351864145614343323654),(806,30226244894692669781499910),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(813,936862534161784971),(814,1914089222441615402),(815,1630427866859126826),(816,3514655),(817,3547451),(818,1085491219147604166),(819,584376614251204040031361687691),(821,3547409),(822,14499591230488700059682),(826,3449113),(827,3514649),(828,3547417),(829,28411490944058791454490638),(830,3416349),(831,264946977058585738129508089873),(832,3547421),(833,3383583),(837,576512431430516750),(838,3547423),(839,14647165183078376472610),(840,14499591248083033849922),(841,28992077918),(842,3187043),(843,1085494517749637296),(846,2028384577127457100133599765872650),(849,3219787),(850,34156102367665457033764878),(853,4722789847075960176654),(854,2297229951785060691001305116944454124963225638),(855,3547439),(859,3186995),(862,14647165200672710262850),(863,8486326530506415587462),(864,8929305058264664907793),(865,684627416971264024),(866,15034196127),(868,3547447),(869,15369617503),(870,2028448957264014187361744988487686),(871,1878064824006098994),(873,85767947264059),(874,3350845),(875,80273610948709),(876,3285357),(877,32644945066125572801159182),(878,14942313105852063088706),(879,711649014735487006),(880,1035908187906162790),(881,1089970077414260850),(882,15052993570294320398402),(885,1080944184179867760),(887,3383631),(888,14020102020550821240892),(889,3514703),(890,3187027),(892,3383643),(893,1049465720864563350),(894,1711434386572542012),(895,492728548786953075409384194062),(896,3514715),(898,1044962122311065775),(899,702641815480746012),(902,1040446976536535187),(904,576512431430516758),(905,80273610948728),(907,80273610948714),(909,282281160255261575416230772770),(910,316946806159533126414877982790),(911,85837127803408787347546131),(912,3449191),(913,14352080331592878678034),(914,13651113095330943262770),(918,3383659),(919,711647911263723535),(921,299615645683329272013247643682),(923,1884387),(924,15637995687),(926,4169446096401391386672),(928,3481969),(929,34155733486843123370377230),(930,6715263390866586460175),(932,3383667),(933,35063091988392191935791142),(934,3449203),(935,62480003920856322745138433435445420054),(936,53332421509151),(939,13023977843318680387640),(943,1013428677374484683),(944,114363102478407),(946,25569525854),(947,13577312603838975057999),(950,13208332681419164295238),(951,8053858397),(952,576514084926357584),(953,576524531226361948),(954,28186771550),(955,8892366596800584966344),(956,576512431430483982),(957,8892366596800584974536),(962,846777897297715353),(963,132506722107595),(980,6715398548333900587023),(998,28411823044005510452027406),(999,232760536037143348928926007322),(1015,508965588745044048),(1031,40047679169255639632278703693704134806),(1032,930969599633468175430514532391),(1034,819735405792378934),(1036,837749804301860922),(1038,23287824478),(1040,927821796849270862),(1042,80273610948698),(1044,1008886590141939808),(1046,12322934001327489499150),(1048,1562799102436458525),(1050,4722848418613416312911),(1052,2454431560583041301546289728946210),(1053,34156102417216046910119953),(1055,127007553347788),(1056,4722789847626051567654),(1059,27808651491856697866313753),(1060,4722789854223926640666),(1062,927828394320977935),(1063,132506990485680),(1064,571996610133431802201134842000),(1065,8892357580805304344770),(1066,123709823779017),(1103,114363102494918),(1111,12617908281),(1145,62266321312731441411137618),(1150,1089997561312190569),(1158,8264925050529462878257),(1159,196819561537603),(1160,196819561537571),(1161,1026942225639678146),(1163,11142049619144025038865),(1164,3383655),(1165,113261375897646),(1166,1035951067181686880),(1167,1035951069798907993),(1168,69518842983037269615321177),(1169,1080987066072694873),(1170,6420237140058287759494),(1171,3449209),(1172,316949224232546795355952840752),(1173,8264979067335235330075),(1174,1008925627771396248),(1175,102262634700827),(1176,13872496542763753201752),(1177,1035930175721955355),(1178,132506654990481),(1180,27717009502),(1181,4685796227187843842207020426387478),(1182,4722911482202540408888),(1183,23690477662),(1184,576514084926324816),(1185,316949223900487379383126261798),(1186,36574286196931022469922886),(1187,3383611),(1188,2892091),(1189,8855473062466563088465),(1190,594245071879327059109264850984),(1191,3481959),(1192,38689869460746878073749542),(1193,4178636937990762217535020659367958),(1194,4722911482203211546680),(1195,15200693644017212915768),(1196,109415461452963107158966287),(1197,8855477612254001168582),(1198,118761216139399),(1199,4722789851473268383758),(1200,68916778559838786648817806),(1201,36574175489444981777039408),(1202,24764219486),(1203,11142297321521979711530),(1204,1080949679992873053),(1205,28723642462),(1206,19261292638),(1207,1040445325188653191),(1208,101167351095319),(1209,12987016787982040104977),(1210,127008089776263),(1211,1288079525166702606),(1212,4722789864668481708054),(1213,11142315338119512449038),(1214,8929233050702097596562),(1215,282280554095039643588122443794),(1216,100615985512590),(1217,13893181590),(1218,936862535705477259),(1219,38689426680315922522431502),(1220,1711434386102509621),(1221,5313099193522650865679),(1222,13577348635934796931113),(1223,14027399318),(1224,72846193301955953345216706),(1225,72846267160992591470190726),(1226,1364642366220353550),(1227,10551974489564368805902),(1228,1085497268139466959),(1229,3984933620767533785117),(1230,73753441132041179422449815),(1231,3514721),(1232,3481935),(1233,4722848418062922276878),(1234,3449143),(1235,1049465169229701263),(1236,2892123),(1237,7600896314770914394139),(1238,3416379),(1239,2580767),(1240,14496743507),(1241,127007553347786),(1242,1085494516071653546),(1243,936845487570288749),(1244,3481903),(1245,67705712620638843091812430),(1246,8855274911783164182555),(1247,12987084341976450662429),(1248,316949224343213723158590046230),(1249,1292563883072208918),(1250,2547999),(1251,123709823844433),(1252,4722789847626051534862),(1253,792729753295634571),(1254,3416445),(1255,1657386792527921232),(1256,932341891634380959),(1257,14315123807345938333762),(1258,1035943376841785478),(1259,824241204979908742),(1260,842260551895662682),(1261,1597590),(1262,932341340804694166),(1263,132503769120943),(1264,2892111),(1265,3416411),(1266,127007553347726),(1267,11879325742),(1268,2744607),(1269,1835137),(1270,62871780463815627174445190),(1271,1585329197751697487),(1272,15503745190),(1273,8892344067255361183910),(1274,10604183647),(1275,13208413754460270542886),(1276,711631969956159518),(1277,1089957978155278366),(1278,1008869545362612320),(1279,1008892084880662555),(1280,842269899086880907),(1281,932347939015483531),(1282,28411527860064937010446350),(1283,596757225119620152176533700742),(1284,1558295504352436253),(1285,8892393619499202773160),(1286,100617059377294),(1287,4169446097500835807249),(1288,132505715417264),(1289,15033663581),(1291,36574249303445074409619530),(1292,11585037195888474431514),(1293,101717040799896),(1294,132502963200105),(1295,1085469226834428073),(1296,1035927975893524519),(1297,13688060625574446301264),(1298,15200693644016407478328),(1299,113812742193233),(1300,15906472108),(1301,38690090862210908685041720),(1302,13577312604388730871887),(1303,38689574254271261716135983),(1304,29922832695026112912244742),(1305,2170465435547780508135207559380998),(1306,113643749955256794804297784),(1307,13872496542762679066649),(1308,86869271273502),(1309,3416435),(1310,163425616307353245215308726278),(1311,1008893734148317239),(1312,1666398390298755122),(1313,837765749099577482),(1314,1089968428347703312),(1315,127008761307302),(1316,8486529193589360418918),(1317,72844643649338126756028572),(1318,1085469777127088284),(1319,102266259308587),(1320,132503702012077),(1321,109411771653779054783848495),(1322,11142297321521912561678),(1323,837768498281513018),(1324,87421510336535),(1325,13208332681418425950255),(1326,34156102421708652494954522),(1327,14020102020550485614621),(1328,8412526042313250930856),(1329,8523269561548874842287),(1330,111225898279992692725637137),(1331,113643491664804369251631160),(1332,111225898279992692725645329),(1333,3481963),(1334,96218677321870),(1335,3416427),(1336,132503769112745),(1337,1878104952422088730),(1338,7158129430352400441490),(1339,11437499272096421175334),(1340,1612398074985767010),(1341,56826413423925238221193362),(1342,15369625702),(1343,810742502202261534),(1344,34458075586179676921987090),(1345,1085491220020134095),(1346,1558298803491651610),(1347,1711429987989159996),(1348,101167351906355),(1349,8412728722990328021142),(1350,123708951306390),(1351,1657386792460615728),(1352,127007486197902),(1353,14094229639),(1354,936862535503962271),(1355,132505044336841),(1356,972878136772575367),(1357,14496882823),(1358,8892393619499203035336),(1359,108862054252691),(1360,1026944424662892738),(1361,115462613680263),(1363,1085497267669557417),(1364,133055471313042),(1365,544998783139381304),(1366,576514084926357592),(1367,4722789871818260496410),(1368,104575551798932480008347677),(1369,53332421525578),(1370,8929075413172348158118),(1372,12765628834200219279389),(1373,1630365194696540234),(1374,104576031414278396255133725),(1375,1085495068847743184),(1377,10551960980964509982742),(1378,127007687565462),(1379,819750800968704143),(1380,62871780463815627778539664),(1382,38689205310399632647012378),(1383,132506721845420),(1384,106390195037559124554014793),(1385,564557786005546854495747719302),(1386,1035925232752582790),(1387,27918336094),(1388,576514084926324765),(1389,38689611147776452572176413),(1390,1855553423006335036),(1391,127008090218643),(1392,4722789854223926706202),(1393,4722789853673566847002),(1395,14497235079),(1396,1085491219147604103),(1397,114363102494921),(1398,8486475166888452751554),(1399,14094483545),(1400,123709823778905),(1401,4464634545523806421080),(1402,8486331036855090659496),(1403,130307229155533),(1404,1094475876803010707),(1405,13208413754460270772294),(1407,1040455771153162409),(1408,127007485812883),(1409,15200693630821596889168),(1410,94904624852840169098043423),(1411,1288072926217846801),(1412,8265096223605025980599),(1413,128105722544297),(1414,972886384183664778),(1415,118759537975379),(1417,127008090243279),(1418,8892172917825204510886),(1419,4722789864667407892497),(1420,133603951558803),(1421,15033810990),(1422,127007687368839),(1423,14497136663),(1424,101716571013289),(1425,824246152782233734),(1426,1666447872617250931),(1427,8855477612254001307846),(1428,14094033031),(1429,252569994259103259350857695238),(1430,104580052813494214753599559),(1431,132506722107537),(1432,113652604392412726822567977),(1433,14020102020550821240924),(1434,111838108835827811588194388),(1435,133055404212422),(1436,133056410878153),(1437,1630361895557636173),(1438,13318999609771288756258),(1439,14020070494803673833564),(1440,1094501716937040022),(1441,14094483479),(1442,127008089751687),(1443,1089975025887764626),(1444,8412670172896100368519),(1445,8523413689381267292294),(1446,14496194583),(1447,106393736979085250601402398),(1448,8560329705972183711912),(1449,8929061901822569136274),(1450,127008090022023),(1451,4722875442960160981071),(1452,1080977169931051089),(1453,4722888963654916227154),(1454,1085497268004839597),(1455,102816619479187),(1456,1612416766616059942),(1457,698128317295091734),(1458,14563418203),(1459,132506721845329),(1460,15200693644017212915800),(1461,100067437764751),(1462,132502963200081),(1463,10551960978765486702617),(1464,102816686669997),(1466,8264857502583775559738),(1467,114363101438023),(1468,127558852821199),(1469,1094493470600011923),(1470,819738701575430198),(1471,711622073545637913),(1472,14020102016151365050397),(1473,133055404171465),(1474,1026934524561440903),(1475,72844274462219883825037393),(1476,936862535503962251),(1477,123615100291544634567647238),(1478,122407096840658888262115334),(1479,1666398390298886226),(1480,8744783635362990350530),(1481,1085463728873414798),(1482,1085463729074946190),(1483,932356186829086859),(1484,8486322025257252274310),(1485,837766299459616934),(1486,1044962122311000233),(1487,932356736584630410),(1488,85765866643483),(1489,1049465169229701254),(1490,11585037213481465929757),(1491,1288079523287638030),(1492,1360178899908419598),(1493,1896072624640639014),(1494,3948013102772724670478),(1495,932353986262196362),(1496,7158124910807975280774),(1497,316945295002213565533790887965),(1498,1089987121589174418),(1499,1089984919344660615),(1500,873796744135131270),(1501,599232499111764944048062873734),(1502,113812541137055),(1503,108864201736338),(1504,702645111263797276),(1505,1582191371073917348503010435743750),(1506,83569394008153),(1507,299615645461932319828600889361),(1508,100949253964441708053258310),(1509,788217355763310608),(1510,1089962929112105095),(1511,109412078534791),(1512,10469777501),(1513,1089984367642452046),(1514,133049028092010),(1515,1089950282781990928),(1516,56826413423925238221193367),(1517,8486321992267675230262),(1518,842269348727054478),(1519,68915671597550781978534031),(1520,14832705692),(1521,86869002788894),(1522,299615645646399760565159534609),(1523,7969939295830436675730),(1524,932341341543014539),(1525,1040455770549117063),(1526,6789226075725338370219),(1527,111225898316026438285582384),(1528,96768768688143),(1529,711627570298839070),(1530,104576031423286146071388186),(1531,123705661571100),(1533,13355929156955920621615),(1534,86867928915998),(1536,131957033410728),(1537,72846267160979944871665832),(1538,8892366575357960495272),(1539,5829855740962542395422),(1540,1080981022584717456),(1541,96768768655499),(1542,86445059002889319020740655),(1543,8892344068353730928655),(1544,128104850071694),(1545,58639359327890676726710406),(1546,842273746303697030),(1547,8855364996965891448886),(1548,7600878300365559554063),(1549,6936804533561962962995),(1550,8458230325794783869908324549107738),(1551,174243681544441050604823563028229368569885),(1552,1302623),(1553,13208386729564038815782),(1554,846776797316358296),(1555,128106460790951),(1556,13909421545661928243229),(1557,7600761199081552486428),(1558,1067455378080784550),(1559,103366375415984),(1560,8892398123095340449960),(1561,96768767614991),(1562,599232499111751435999570624679),(1563,16175112368),(1564,1094501715057696903),(1565,72846488521905530851418279),(1566,101167351849095),(1567,1094475325906272403),(1568,8855477612254001152150),(1569,86867861291024),(1570,711630868967972894),(1571,8265069165717538734161),(1572,7637740263321761865758),(1573,1026919682966675598),(1574,98967590600824),(1575,13087727775),(1576,13355924648408021327914),(1577,1094498968359288949),(1578,824254949747802251),(1579,132503500611645),(1580,8892272009660182266008),(1581,8597119600882410184863),(1582,1085464278763643047),(1583,8412566580757278351528),(1584,101167352135833),(1586,8855477611151603654824),(1587,8412557571359201657000),(1588,564559297457987292910505246854),(1589,102816686661805),(1590,1090003059340124272),(1591,10469965917),(1592,2028392006581302911773276692037642),(1593,100063410806838),(1594,109412103731213275081891914),(1595,113643749955257346237980728),(1596,127558852665531),(1597,8597155622533006155914),(1598,123615100178952994481725446),(1599,1012654900665982928595003260938),(1600,86871954931736),(1601,6899906541816393212043),(1602,842270998262947987),(1603,101167352135827),(1604,1085481873164337325),(1605,1878064824006230066),(1606,8855148803289835233310),(1607,1040432681274720431),(1608,114363102224523),(1609,69823878640316744065187990),(1610,544998783139414076),(1611,886438213970135086869292302366),(1612,127005338452137),(1613,47523673667203403974055486496818012174),(1614,11437499272096421175318),(1615,4722789864670293966862),(1616,810742502202212376),(1617,98967590600810),(1618,1026919682631098536),(1619,106393072869272052497653854),(1620,10552240223384739504142),(1621,15975362285431414972430),(1622,1035891143395270746),(1623,1008919573410086987),(1624,1769667),(1625,32342160285471893740576790),(1626,837769589873303595),(1627,123151477063760),(1628,8929233021562958790748),(1629,8264979098123574673466),(1630,8264843986837359870045),(1631,1008905284121591904),(1632,544988887534731344),(1633,711654509138894875),(1634,113260301639771),(1635,6862891406993494630427),(1636,32342123247851515010080785),(1637,810742502202146832),(1638,1035926881885814886),(1639,123707540848664),(1640,1035927977906790439),(1641,10551947470166701629457),(1642,1085495067438088337),(1643,279803768798023857341666156566),(1644,28455084126),(1645,91282385702865980080119822),(1646,13355951674954057474095),(1647,10551960974367440191505),(1648,86441664500191848225300497),(1649,14942313113000029519938),(1650,15052993577442286829634),(1651,222109000056931),(1652,8855477611151066710158),(1653,123617129618052973334986786),(1654,1914089222441812010),(1655,12987016787982040129553),(1656,932341891634380939),(1657,117570471175457090184601610),(1658,680113918785609742),(1659,508965588342390826),(1660,24764096606),(1661,871548477747684348347361648713),(1662,68917073743777711762563266),(1663,104575662488404121520398365),(1664,13872496542763753201720),(1665,4722789864667407925265),(1666,1950102071441309713),(1667,891425031574052344718489354278),(1668,72846193342493847952310448),(1669,132506722099345),(1670,6288294709540321106910483858055195),(1671,14020102020549747367996),(1672,549957784193497929607120731413282958934050),(1673,1360184397399375886),(1674,122406174417886809864421391),(1675,1085495068646301872),(1676,1292559484488859662),(1677,11585037196439035723823),(1678,1010267275345448851108805279782),(1679,10551947481162623344671),(1680,91277847249875045982658577),(1681,6125995857622615339517438234714126),(1682,240188780735828487737130082321),(1683,326705303069969669306050332074316235268118),(1684,66497856824778177679360139),(1685,932341341542989959),(1686,4722875442960161013777),(1687,1002758937318736161087940681743),(1688,131956428775520),(1689,927794855592730641),(1691,10551960991960700018710),(1692,4908729400066015164387674229694495),(1693,79171347521552),(1694,8265136755452319170704),(1695,1080949679992332315),(1696,4722789871266356781078),(1697,927827290380263451),(1698,73148535320217816925634729),(1699,38689574254271261716111386),(1700,1693423836756484184),(1701,101167351930931),(1702,1932094270001618958),(1703,4722803383716654194714),(1704,1089956879381831773),(1705,6863008500583537827867),(1706,127006680727726),(1707,927827291252809756),(1708,131955220652110),(1709,8412526040113757782044),(1710,1080962878159519856),(1711,132506721951920),(1712,7114334301),(1713,104576031436796394391986205),(1714,132506721910957),(1715,108203104088588605979025455),(1716,1950091077600231450),(1717,10552217705386602651677),(1718,5801279225698446278381651045605423),(1720,8782877617357913236536398184661006),(1722,11585037195888474447901),(1723,94907539740198321253081135),(1725,4543769826039658703862692021927983),(1726,7600896314764337471503),(1727,4868238866327532901533590650863630),(1729,10551893426970099425297),(1730,5755960663430689710094),(1731,708163969013848120574089838639),(1733,4868238866329340970683740094455835),(1734,98967590600794),(1735,72846045619904325275058328),(1736,927825092632322126),(1737,8966135552649935339698),(1739,837753100084912186),(1740,871572052945076654060780372060),(1741,6862837345655286128655),(1742,62265288168940531796918364),(1744,702631917124304984),(1745,85769960824925),(1746,927827291655610446),(1747,871572052945076654060780372059),(1748,72846488427326089177825432),(1749,871582330806827767166415913052),(1750,72543149920053637432459356),(1751,599217387022443343984284336184),(1753,264947581558443103175456276494),(1755,134704470311062),(1756,8486448143090188738710),(1758,34156102444226650631823377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577925,get4 s2577925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02083cdaf1899 0x35dc482415f8a6a 0x36a41bf8ad282eb 0x27b42ee85d90712) (w 0x4941e18b7914fa 0x1142ac813104e2 0x22ea0c1c56d0066 0x1564523418592f2)) (q (w 0x230c22a879e8643 0x133c2578852877b 0x2b141e18a7d1592 0x41a1f3c9db0ada) (w 0x1faa083cc4d09be 0x22c441e88f50086 0x2aac4834419911a 0x15042298da4886b))) (q (q (w 0x10d46d144b58a7a 0x310225ac53d096a 0x19a25bc3c314fa 0x14f46d1893d0a2a) (w 0x2c9c59c895a8973 0x12f62b683c314fa 0x2eea25bc56d096d 0x133c1298b53006e)) (q (w 0x78c6a2456b899a 0x17e649f8ca68bb3 0x17e23acc08f0a59 0xf0629a81310782) (w 0x11419083230305 0x60c1f38a468307 0x156413883c1126a 0x25e446243c1808a)))) (q (q (q (w 0x29440c28c669087 0x24f20c2c27115ea 0x614197897917a6 0x2c320c2c10d1086) (w 0xeb4003803709da 0x319c0f68213074e 0x2bd4528832b05aa 0x368c0da87a0874f)) (q (w 0x23144a08aad08aa 0x230c5b38cc09187 0xcf408380ed056e 0x14d40c283a7065e) (w 0x9c404c83c10262 0x10846c64185808a 0x230e57a8a5105aa 0x3d429e898b0325))) (q (q (w 0x4340af812d127e 0x3d6022861704e2 0x3d407682b70bc9 0x1114197833d020e) (w 0xf040c289411186 0x3d604c804504e2 0x23c3ec814d1169 0x1c543468193031e)) (q (w 0x349c0da8a130a7a 0x2dc20afc535021a 0x57a0c2cc67056a 0xddc184415f81ea) (w 0x2d642a081c30e2a 0x23ba15ac535109a 0xad40c288bb16ae 0xad6194832b03de))))) (q (q (q (q (w 0x17e40da893f0969 0x2640af82b5065e 0x57e07a8131008a 0x242215ac5670b01) (w 0x156425e4309886a 0x10d62ac84b68783 0x3d402283c102bd 0xcec49888e682bf)) (q (w 0xb546ae8c4d18ce 0x1e745eb8930896b 0x61225bc7a11296 0x61657a84b503d2) (w 0x61419781b50971 0x24e43a9896b133e 0x9c44b5899f04da 0x26402280f502be))) (q (q (w 0x78c1038ab481eb 0x57e19f82bb0712 0xaec1c483771b41 0x8a455a4185867e) (w 0x25e46d28aac84db 0x349c15c838906ee 0x324c0868559148e 0xcfc0f281e1040e)) (q (w 0xe241bb8a12896b 0x1de403e84b70572 0x250419f8535021a 0xae649c8753155a) (w 0xca411283570711 0xcfc25a82b90656 0x11404c80f5030a 0x2f040da85f881eb)))) (q (q (q (w 0x2f146c8808f0a5a 0x61626f89050262 0xf0c49a8183099d 0x60e07a84d3030a) (w 0x10c4201804f0d99 0x64426783b10866 0x23c086810f0222 0x135c2698d911086)) (q (w 0x20f4458813109ba 0x31320c2c4df11ea 0xadc05789251906 0x1ddc2f2843f12ba) (w 0x1d442d084451a16 0x6145e28b831a72 0x23dc4b586610de6 0x11409882710306))) (q (q (w 0x3d426f84d30132 0xae62818bc48307 0xae46d544b599ae 0xec421886ef0e12) (w 0x114c25a810d099e 0x4c44848d91011e 0x60c07a84df09a6 0x12de1e184ce8573)) (q (w 0x60c02283c10571 0x175422c864c8573 0x16b413b82750aee 0x22448285510b6a) (w 0x242447a810d0ef2 0x2b5c53789390e76 0x12e621287750e42 0x17dc2fcc5511209)))))) (q (q (q (q (q (w 0x12241e286bf0582 0x61425c84cd099e 0x2b5c33086f31476 0xae448f890b12d6) (w 0x4c429a82710306 0x137426b84d3008a 0x36a20c1c0f509be 0x368c0c286390b66)) (q (w 0xddc33086f30ec6 0xe244b5893906ca 0x137c04c81310576 0xae60c1833f01ea) (w 0x43425a83211189 0x7841038c931212 0x241225ac33f03ca 0xcac1d881ef12a2))) (q (q (w 0x1bcc0c284b9099e 0x247c485896b0cc2 0x60c19f82b9096a 0x134c26b84dd09be) (w 0x14d4022809901ea 0x2c35f40458262 0x2c6344099816e 0x2892005c01103da)) (q (w 0x24d41f340f59272 0x56c45a4131948e 0x64c0c7808f1afa 0x13441f084ec8307) (w 0x162c07a4185899a 0x22245e3878a83db 0xe2215cc88d110a 0xf861938af5044a)))) (q (q (q (w 0x2a441f3c39512c1 0x10843fe44b58786 0x13b62cf8ace8973 0x12e2421c1e10576) (w 0x116022880d09be 0x1df403481b50f45 0x1f04034c7c31b7a 0x1a346b548c38f5e)) (q (w 0x14f416087150652 0x6c43f285150086 0x221c452883311d2 0x1f414e82d6922b) (w 0x1df469287b685af 0x1f041c48069057a 0x14f44a4835280d3 0xd943db850302b6))) (q (q (w 0x1ebc3e0823700d2 0x7bc3564069808a 0x318419582c11682 0x1c5434680d1021a) (w 0x6c429a8a130a7a 0x1ab61c482930376 0xb045a08d1b1b0d 0x1a34331811f18c2)) (q (w 0x6c4509853d0e2a 0x1ab448a83650a6a 0x10c3f3406980d2 0x2224454883711da) (w 0x2456021877e8d5b 0x18aa1f3c3e70885 0x53443e406980d2 0x32a4498c7d3124b))))) (q (q (q (q (w 0x34843e949378322 0x1abc28a877f0fca 0x1a2a49fc693155a 0xa4c49f468b80fa) (w 0x1a145398388927f 0x8dc6648ce10526 0x1d646c8494982b6 0x1df40da89351782)) (q (w 0x1ebc3e087b71292 0x252630084cc8eb3 0x1d644b0c11f18c2 0x1d6603484d3008a) (w 0x28624c5c07d1a45 0x18aa50ac685135a 0x6d43be47598eb2 0xf417f8142944b))) (q (q (w 0x36f43be414385ce 0xb9e3d787c30f82 0xefc0d8803d0211 0xcac2678493040e) (w 0xb9c08f8b55099a 0x1d64461403d89a6 0x11401e81bb008a 0x50a01ec75900d2)) (q (w 0x133c26683bf01e2 0xb9c08f8c6116aa 0x230a084c5d909a6 0x1d6401e81090376) (w 0x338201ec04500d2 0x1ebc3be87b712da 0x162c5324069808a 0xdc0788bba8213)))) (q (q (q (w 0x318426784cd0656 0x2b0a0a1c4d3023e 0x1eec3d1804312e2 0x3a2173c7b10f4e) (w 0x2852074caf5186a 0xb9e3d182e70296 0x1984357898b1449 0x8dc173896b0d26)) (q (w 0xb9e02287af0f82 0x1e6c3ce85b517dd 0x230e0d882e68eb3 0x228447280430fc5) (w 0x1f824b6c885105e 0x156c415889b0086 0x156e16080b714ae 0x7a415b8c030711))) (q (q (w 0x9c457a82d90ab6 0x1e2a2adc03d1186 0x24444878795122a 0x156c356858b0212) (w 0x24e43ba873b0e42 0x2bd4160896d0832 0x106601e88c304e2 0x78c0f083810f09)) (q (w 0x230c17384190ab7 0x1c9220cc2e70376 0x1ab6483890118da 0x1bc23c2c5b517a9) (w 0x50c49f47958c0e 0x2bd407482fd185e 0xb9c01e82710ab6 0xb9c0dd88c30832))))))) (q (q (q (q (q (q (w 0xf40228c80807b 0x201c6a58a2e8287 0xdac3fa80450f4a 0xf43fa81430f92) (w 0x1e940da8068807b 0x1a601e80450682 0x52c3e0836b1a8d 0x1e943d780690f46)) (q (w 0xf6022803d0682 0x1a63e28c1f0f6d 0x50e561803f0fb5 0x62c0868a8906a9) (w 0xb9e6548143046e 0x1dca1aac0450f8d 0x18a401e44198b6a 0x1fac60f88d48ab7))) (q (q (w 0x22c441e88f51216 0xd561aa81b10ab6 0x1df4415c07d0a25 0xddc1c481b50526) (w 0xd946c787c29137 0x1f143038c950832 0x226c3d185150c52 0xd5401e85350f82)) (q (w 0x1154218489b808a 0x133c1d883c30f6a 0x1de426986f3021a 0x18a43e28aab12d6) (w 0xcbc1aa877d00fa 0x230e022803d1136 0x6d43d1855b00d1 0x1ec43d387bb1186)))) (q (q (q (w 0x15443e04069808a 0x43426684890be2 0x156e56b8a3b0ef2 0x1ed43be82b719a9) (w 0x2484047807d0f86 0x1d4c311855b0b12 0x181c555893909a6 0x1a43df86290f8a)) (q (w 0x32841978355007a 0x11444d833d067e 0xe244268d1280d3 0xd5c0dd83c303de) (w 0x47c63084cf0656 0x1a4c55686af09a6 0xd040d885351426 0x160a1aac03d00d2))) (q (q (w 0x324a103c207045a 0x2b541c4455b823e 0x133c1958357006e 0x2ab4269811f18c2) (w 0x6c429a82711426 0xd5401e80690682 0xd564ca827a80d3 0x156a44dc7e11ab5)) (q (w 0x156e1a08a511006 0x12e45ad84d3161d 0x156c40289fb1472 0x1143d286291016) (w 0x202201ec069007a 0x1f2428a803d1a5a 0x1e0402287a50362 0x1a43d281bb00d2))))) (q (q (q (q (w 0xeb40c2403d808a 0xca416c8601016e 0x180437d40458256 0x114194832b1aca) (w 0xf429a88430256 0x30f40b98980808b 0x4ac1958213000e 0x1140d0827115f2)) (q (w 0x7845254069807a 0x11bc16c80690973 0xf413880450342 0x145461540458c56) (w 0x2f02034caad1282 0x1c240348d990a2a 0x68401e455b9272 0x230e2da8be48df7))) (q (q (w 0x24563bf84650fcd 0xc2a490ca8711a1 0xca249fc03d0256 0x1a4269812b1292) (w 0x1bec022803d127e 0x250456c891480d3 0x223414e88c29293 0x1ebc3c588871112)) (q (w 0x2f144188cfe9187 0x134c5e084cd0912 0x11409588c31292 0x9c437d846f0582) (w 0x116315803d00d2 0x69c02281a90079 0xae43d74045807a 0xae6095803c80d3)))) (q (q (q (w 0x11be443899b0fc9 0x13440c2857f1b25 0xb8424b84a5065a 0x1141a0853513ae) (w 0xb844eb48318572 0x9c44188213065a 0x20c615c8045067e 0x1f6c3f28a530fb1)) (q (w 0x2734384872d1702 0xea4407470b8e16 0x213c2f084830af6 0x284c38585b30bc6) (w 0x25b6051849a901f 0x180424183a90309 0x16cc19685e3109e 0xe1c1a0870b101e))) (q (q (w 0x14f429d880f9426 0x1bec29a8a130026 0x25b419e833f0022 0x20c40228387186e) (w 0x365a29dc03d0572 0x25b429d8ca7101e 0xf429a8c370022 0xd0437d833f067a)) (q (w 0x4c15c8045070e 0x24b4267453b9062 0x23cc2f381e91326 0x1c2c24484930b66) (w 0x284c07689d5194e 0x8dc6b4480f8a6a 0x16cc29f846f0e2a 0x30dc5058445028a)))))) (q (q (q (q (q (w 0x203c05185e51302 0xf41c38341067a 0x1afc160833f01da 0x14ec50982b904e2) (w 0x1bec29a80451062 0x11bc65d888c88df 0xd0437d85351426 0x2e943f0446f808a)) (q (w 0x14ee0088d8d1946 0x199c4c0805f00a9 0x198c2d9853b03d2 0x284c65387150e16) (w 0xf429a88c3127e 0xd0437d833f067a 0x20c402283870706 0x18044ea405588de))) (q (q (w 0x2f041b58ae08e17 0x28c4c081451292 0xcb416080690e16 0x20c423780550426) (w 0xcbc01e82710572 0x1141a086fb067e 0xbc300832c808b 0x5cc5e7819d09a2)) (q (w 0x1140038009024e 0x1baa022c6fb007a 0x156370871303da 0x18ac01e81a90089) (w 0xeb424c8184808b 0x29441948c9305ba 0x133c1e1855a82e7 0x284c0958aad09a6)))) (q (q (q (w 0x14d401e81a70342 0xae60568c48830b 0x2f221d6c8e71491 0x14a467f446f8a5e) (w 0x1bee2958ad08ab7 0x2fba385c64314bd 0x14a4677480f8c8a 0x20c63238cfa8a53)) (q (w 0x282a084c6450211 0x12bc242484f986e 0x12be0e4869c890b 0x323234ec1c918e1) (w 0x30dc50348c39b16 0xee0e5803a91e7 0x327a496c53312f1 0x14cc681493f8a5e))) (q (q (w 0x1bee32386fa9293 0x343a295c52b1061 0x14bc5fa48318c86 0x17ee32085fa8a5f) (w 0x6124b6cc371a11 0x10ba0c2c03d0352 0xaec109497188aa 0xd5c0ce8389187a)) (q (w 0xd7e195832906be 0xe1c0768b670ee1 0x4ac1af8a13067e 0xf402281850342) (w 0x1c2a0c2c2710a6a 0x357419d889b0b6a 0x4840e8489b9946 0x1ab447d4121824e))))) (q (q (q (q (w 0x28c0e941279212 0xec42188d588d5b 0x175c2ea85890b02 0x89421882131182) (w 0x2efc1c483b10526 0x1c3c377874106ae 0x2d6403885590e12 0xb7461e81cf0146)) (q (w 0x313c095832b0652 0x28c65381a91302 0x313c4c08c3d039e 0xb7419581a70352) (w 0x3052109c12b0652 0x1c3e0958199179a 0xcac19482dd0426 0x41c3de42138256))) (q (q (w 0x14c02d866704de 0x2efc2e28bcf13ae 0x2604095853512fa 0x2cc21a86be80a7) (w 0x9c4004800f05ba 0xcbc095898100a6 0x3282029c33d067e 0xcb41ad806d020e)) (q (w 0x5ac0b4870f12fa 0x684095853500a6 0xcfc19781a70352 0x84c1c18387067a) (w 0x614022803d04e2 0x2ca40188bb4807b 0x114314803c80a7 0x1e44282877e807b)))) (q (q (q (w 0x2ce1328ca4808b 0x1e4446a810911a1 0x16d446e4107919a 0x198c5d288c68213) (w 0x28ec2d241858d26 0x342c3c9421393c6 0x9be047807d116e 0x16d459f817d0c69)) (q (w 0x1fd45d287fc86b7 0x13f44e344358c52 0x16d44b2880e8b4b 0x33644dc897a8b8b) (w 0x199e44589071206 0x1f4a387c50b1929 0x32124b2c87d0a16 0x284c64a497985ba))) (q (q (w 0x2e9a4bec8e311c2 0x234c3f4898180fa 0x31324c5c80b0f3e 0x203a4c9c37506e6) (w 0x157438d49958b6a 0x16d466e898d1312 0x266e22b86a48e37 0x262406e855d12fd)) (q (w 0x28bc11b835319ba 0x54452e49898b6a 0xe7c16e81d2938f 0x664053806d06c6) (w 0x1b611f828d0142 0x23f2050c005059d 0x298a167c0f51556 0xd8a4eac20b13e2)))))))) (q (q (q (q (q (q (q (w 0xa2c146831f0332 0x213c61b8a6104ca 0x29c44ef82b1067a 0xd044ef811c8333) (w 0x282e618884e940f 0x316433287390bc9 0xd8c02c80b107fe 0x30ec104831f0b86)) (q (w 0x298411f828b051a 0x6e453889df185e 0x30dc0e081ad037e 0xb3c1844a158562) (w 0xc2601f8808859f 0x6d43138c290fa5 0x21fc44280690b16 0x1f8a034c88d1112))) (q (q (w 0x250456c894b036a 0x1fbc2d28a869297 0x289623186dc8b4b 0x2d3a4a5c94b11b5) (w 0x282a524c1bf034e 0xac44ef8a4d180a 0x294e1148b9a9497 0x90252fcacf1416)) (q (w 0xcb2090c121187e 0x82c147847f1872 0xdfc52f42418562 0x47415889df1496) (w 0x171446e447f8c52 0x292e46f88db11c6 0x2996289807d0f35 0x29ce3d0882b1019)))) (q (q (q (w 0x2a96404882b0f39 0x2ade3cc882b1009 0x1d6441585c5100d 0x1cec5398aa5156e) (w 0x292c0d681c11272 0xe1c08e85c5807a 0x243446f4a4b8526 0x2a960d481ad14e7)) (q (w 0x238446f879511b9 0x2f5c378879a8f2b 0x33d41944ac1853a 0x49c3ce82c100fa) (w 0x1e540e08c8d1582 0x24e43b185c5007a 0x1e82560cad71476 0x238c48481c1053a))) (q (q (w 0xe241b28aa51582 0x25522e2c03d0b8a 0x237c48ec607123a 0xd6c0c8495591c2) (w 0x1e643f1880500fa 0x23f42c5861b11f2 0x174c3c286228c37 0x1d8c3a9873b0c36)) (q (w 0x186e4b586611272 0x1e162b980290c99 0x1f45ad8b4d0ef1 0x23ec404879d0aa2) (w 0x23f64838c6d1202 0xa743cc8bd718ed 0x1d4c26988fd0c36 0x6b40e08939059e))))) (q (q (q (q (w 0xcbc01e89550372 0x31f437683f88c37 0x2aec22e823903f6 0x9ec13e8191174e) (w 0x29bc4dc86610bf6 0x25ac14e8a0f00fa 0x20343d08ad70c7a 0x6b40e085510fd6)) (q (w 0x242447f89050372 0x242c471883d1162 0xf452585c50c36 0x2474471427b823a) (w 0x1e622e2c8e111be 0x9ea30dc8fb053a 0x226c65f427b8c52 0xca419582d50406))) (q (q (w 0x1b444d48fd98d6 0xcfc1c383830b8a 0x6b447e832f067a 0x1d8c09581a10352) (w 0x2ad2036c27b1272 0x275a2e2c9930406 0x280c055828b0646 0x328c4ca8d5c9137)) (q (w 0x23f61558293075a 0x24764048c971009 0x24741b98b6306c5 0xc9c08681ef0502) (w 0x1cec47e82d50652 0x31ac3ba87211272 0x357419d86f0923b 0xdcc55a82031946)))) (q (q (q (w 0x1d8c48e838906ca 0x2d8a378cc6b1272 0x264c1948363021a 0x247647b82ab18ce) (w 0x24741c483730b89 0x15442da85ad0462 0x242447f8905101a 0x9ec63586f11216)) (q (w 0x171656b8a6f00da 0x3332378c2a711f9 0x357419d86230b16 0xd8c0778a7491fb) (w 0xc8c18f89db099a 0x134c39d86f10516 0x23f411f8375059e 0x1714197833d067e))) (q (q (w 0x3be13d89390ea6 0x194247ec3b1163d 0x6440c980d70222 0x14411d80710d3e) (w 0x8fc55d85ad051a 0x31342a885b5049a 0x1f1c482822b101a 0x20f4458890911fe)) (q (w 0xcf419f80ef1216 0x2b5c3468a6f0b8a 0x9c41a4806d0d26 0x1d2a036c62904f6) (w 0x319c473858b0aa2 0x328c3718d5d0676 0x9ec6358203189a 0xcac0f782d50582)))))) (q (q (q (q (q (w 0xd0463082df023e 0x33e4378406d80da 0x3be15382ab1aba 0x18aa115c91f1295) (w 0x259431c427b80da 0xb7c0da819685bf 0xa5c1c483651312 0x16d4407898d0526)) (q (w 0x70460645c58bd2 0x171401e88dd035a 0x1a4c331868d061a 0x29bc49c87630e76) (w 0x118c15145c595ae 0x1a3c0ec86b50dba 0x169426981ed043e 0x10241c08a13049a))) (q (q (w 0x2a1c254858b0fde 0xd9431a86110ac6 0x119469d43818b6a 0x2fc14f8c9a88c7) (w 0x1e4c3ff88c70432 0x6e42318cbf0f72 0x6c41bf81b50342 0x2a1c2c587ef0702)) (q (w 0x8662da83650c6a 0x180c50984c30b49 0x86416c837d0652 0xd9454386350c0a) (w 0x16d440782930712 0x2a241a842198b16 0x2b0c0a5829f821a 0x4ac01f88068703)))) (q (q (q (w 0xb6419488cf021a 0x2b62231c88701de 0xe04403468f89be 0x1a3434788dd035a) (w 0x23721c0c6930cc6 0x6fc52482c10086 0x1c241c087c118c2 0x25ca021c8e91272)) (q (w 0x1f043cd88dd09be 0x1f940d881b50372 0x118c1c483650086 0x171408e8219110e) (w 0x1d8c390890f1222 0x1dd434687090e76 0x1cdc2c586931272 0x2f2021c27b00da))) (q (q (w 0x86611b871b06d2 0x434095803f1009 0xeb416c8329119a 0x17a41498219023a) (w 0x1f8a10cc68d105e 0x140c28588db0372 0xe241b28a87119a 0x1d0453587630432)) (q (w 0x23e466c86931272 0x9ec0368043110a 0x2e0428588cc8087 0x2f611b80bc8433) (w 0xc2214fc29f1585 0xca4468810d0256 0x3be44480ef05b2 0x237c1b581b90fcd))))) (q (q (q (q (w 0x3bc08e803d017a 0x1a4c34689010526 0x258449140bd9112 0x3be46f8ad909a6) (w 0x6b440489bd053d 0x198c34687e701de 0x2342077c8890d26 0x6e449188df0842)) (q (w 0xd9407781b1053f 0x1b402180bd0712 0x365c034404384f6 0x2674266406990fe) (w 0x181443e8a090912 0x1cfc37c89270c46 0x258c40784d30e76 0x2f62da858b065e))) (q (q (w 0x3be30785170c65 0x13e2184c45d1449 0x1b9443e814d07e6 0x188c313862f09c2) (w 0x1cec39f86f9124e 0x76432c83090ba2 0x21dc44085b506da 0x1fd405e82a1102e)) (q (w 0x1f4c07782df035a 0x1a40e081b90f16 0x1ebc2da858b065e 0xcf452b824d0682) (w 0x10c13d8737067e 0xc240ec406980da 0x21fc0e0878b0542 0x189c307861109be)))) (q (q (q (w 0x249c2e985d10c46 0x1a43b587690e82 0x205c52b87af049a 0xcbc036888110ee) (w 0x10c19f8341067a 0x1f72034c5b50b16 0x11943be40bd9782 0x2fc4bb40ef89be)) (q (w 0x231c3c987ff04f7 0x3be0da81a101de 0x3bc5098b810179 0x1dfc13d87c8817b) (w 0x7040dc836b0fb6 0x16d405e81ad0b4a 0x1d8c2e984d30fde 0x24e40f687410d1a))) (q (q (w 0x16d40348cd90d26 0x162c0218341065e 0xdac285813280d3 0x201c3f28cc30286) (w 0x237446781ad0372 0x7b4346868109be 0x1a444387c10d26 0x10c1a0832f00da)) (q (w 0x1f8c0dc822a80d3 0x16d449c87630432 0x1b4034888511f2 0x2122034c0430682) (w 0x234428581510b52 0x24e43b1890106d6 0x1f9a05ecad713c6 0x1a444480bd053e))))))) (q (q (q (q (q (q (w 0x10e03680430682 0x1a63f58c6f1701 0x238c3d0852911a9 0x1c2448481b9036a) (w 0x24e43b180691272 0x242448285b5111a 0x1f40d6880c80d3 0x1b40218068817b)) (q (w 0xdfc15383888087 0x181c509841880d3 0x1b601e88dd11c2 0x32343c08a0f0ff5) (w 0x21343bc80ef900e 0xe2414989c88267 0xca419581ef06ae 0x7044268133021a))) (q (q (w 0x156425e806d035a 0x1962036c11d0086 0x1b944c6879506da 0x136428c873b0ec6) (w 0x93420c893909c2 0x32fc2da86071556 0x235c44b88270f72 0x86646e87dd11c2)) (q (w 0x1e6c5eb835b0efd 0x7bc2d1422b8f3e 0x644115829d04fa 0x1abc346876301de) (w 0x21342ac86931272 0xf410c81ad0382 0xcf41978559097a 0x1b408e833f0682)))) (q (q (q (w 0x34fc583406d8086 0x20243ce86930d1a 0xf446f81ad0382 0x12f403688c110ae) (w 0x298a036c0430ab2 0x31944f8833f040e 0x10c2ac806d0416 0xdac3b2879480db)) (q (w 0x144a103c7dd10fe 0x1a4c0778d711186 0x43419581ef109a 0x81c0d681c10266) (w 0x81e01e8559097a 0x1f7443f836b12f9 0x47410380428433 0x4d43e0420780da))) (q (q (w 0x115c5078aab018a 0x230c4d5822b0cce 0x1a3433587630322 0x2134349893901de) (w 0x3be14e899a818b 0x156425e80c50265 0xd0410c81ad0382 0x47401e8207065e)) (q (w 0x1762062c06d0086 0x15646324133867e 0x1b409980c5026b 0x1a2c3ce40c58086) (w 0x6b40e089bd1012 0x4d408e803d11be 0x10c0368133018a 0x3160c288dc80db))))) (q (q (q (q (w 0x23740a58a1314b9 0x4ce3ee887f0ffe 0x1e043fd84571afd 0x6164268807191a) (w 0x81e1b5814b06a1 0x1f243fe850b138d 0x2c4a115c7f5100e 0x27b42a5846d03ba)) (q (w 0xf0c53e830b025a 0x198466f41dd8ada 0x28640e086d10f3a 0x24044de880911be) (w 0x35ea13dc8890fce 0x237c43f88dd0616 0x4ac0d681a9154a 0x774507887a853f))) (q (q (w 0x47444381970f16 0x7744268d84832f 0x4cc0e0822b032e 0x18a408e803d053e) (w 0xa7c13d804300da 0x1b4314811d007a 0xaac2d141338086 0x27c41938a630bfe)) (q (w 0x19419641978416 0xe1c6328c0b0bfe 0x4cc1058197067e 0x1ff2036c04300da) (w 0x4ce40587c90e1e 0x7763fa87c906d6 0x237c3c9890d141d 0x2c6c01e88dd116e)))) (q (q (q (w 0x156425e81b9036a 0x9ee03680430c52 0x243446e8cc9118d 0x21fc3ff88df0f26) (w 0x1b40dc81b50342 0x1b613d811d007a 0x298a0c2c1851011 0x4d413dc33f0556)) (q (w 0x10c10589f1026b 0x302c032429f80da 0x17fc0cb832d070e 0x9ec632829f032f) (w 0x10c036820b13e2 0x5ec0bc873c80db 0x1a343358b070186 0xa7422b8a8f0e8e))) (q (q (w 0x1fac406884d0f42 0x23140dc81ad0382 0x24242ac8905097a 0x216c01e88e310b6) (w 0x2312061c06d0086 0x3bc22283ef1366 0xa7405e86a50db6 0x7043d041798b6a)) (q (w 0x18a4482888d02f2 0x216c01e88e30186 0x30e03689090086 0x30c03688b30269) (w 0x9ec2d181970086 0x1b445980c30416 0x4ac1af40438086 0x30e26989b080db)))))) (q (q (q (q (q (w 0x1b4197893d16b6 0x238446e86070aa2 0x4ac021803d11b6 0xf43ff406d823a) (w 0x15446454135823a 0x237456b82c10c0e 0xd0463088db11c2 0x1b408e81c3007a)) (q (w 0xc9c15d8c5c80db 0x4ca0bcca5115ea 0x254402081f305da 0x2b9c09283b10dbe) (w 0x134c12684cd0992 0xcf419f893d14fe 0x3842448179065e 0x27ec2f985f10582))) (q (q (w 0x200440587f71472 0x2b5c51d8805100e 0x36e2020c043023a 0x1de40868329164a) (w 0x5e656b8a3b109a 0xaec538826d0bc9 0x20ac3cb417b83c6 0x282c57a829318ce)) (q (w 0x294408e8c5902f6 0x181c0bc41978086 0x3e630880f882f3 0x44407c82991465) (w 0x1f143f489030f3e 0x9fc0bc88ad11e2 0xcac1b282c103de 0x43406b83890652)))) (q (q (q (w 0x144c3bc81910526 0x19840df8197109a 0x47434986af12d6 0x3e603681ad0082) (w 0x282c2e18aeb0b41 0x5e662c8da90bca 0x17d41608a990d7d 0x2aac26984cd0912)) (q (w 0x4344c581978c0e 0xe1c0bc884d0ef2 0x10407c832f067e 0x28ec4b58661037e) (w 0x1b40d6811d15ae 0xcbc0cb40418086 0x28ec3bc810d074e 0x1e4c4708ad700fa))) (q (q (w 0x29c408e8135007a 0x6e41bb81a10362 0x64a020c0430082 0xc9c086822904de) (w 0x24b2036c32915ea 0x134c45b84cd021a 0xcbc19f8aab02f2 0x17cc24482c100da)) (q (w 0x15443308a3b0be2 0x23744b58ad70c0e 0x4d401e88db11c2 0x6d40d481bb023a) (w 0x10c02081c1057a 0x6b40d082188083 0x20e207cc11d007a 0x2aac31187b909b2))))) (q (q (q (q (w 0xb1c036832f0682 0x17cc2d884070582 0x154411b8bfb0b76 0x209c47088dd0c0e) (w 0x21fc46d87ff112e 0x198449c8753007a 0x2b5c51d8a6f12d6 0x1544532406d823a)) (q (w 0x28ec30385f313f6 0x81c405413595ae 0x2adc09a87e91116 0xb0417e83890526) (w 0x198c5268af501d2 0x1792074c11d0d26 0x15aa09ac193181e 0x16240ee8135021a))) (q (q (w 0x181c555862309a6 0x25ac33089390ea6 0x35d44054135823a 0x4d43f4888b1206) (w 0x198c074832f070e 0x7040dc811d0d26 0x334c3c9406d80da 0x10c07c806c81d3)) (q (w 0x2e9c46a40418082 0x1e844b580bd0cc2 0x6b40e087eb101a 0x216c01e88e30372) (w 0x26c410940418082 0x181c49e8ad709a6 0x23744638a13065e 0x6b40d3817311c2)))) (q (q (q (w 0x22da036c03d0256 0x1c040868abd0262 0x284c3ee896b0e22 0x1ffc46e88c713fe) (w 0x279442640bd8ab2 0x2ea207cc071181e 0xd9461783270526 0x200c0998a7f18ce)) (q (w 0xa4c61b8c928267 0x4cc3bc8513021a 0x4ce34986af14a2 0x1dcc3ec850b1169) (w 0xec422285b30862 0x2de42c085e50bc2 0xcbc1c386230b12 0x1bcc4c586070266))) (q (q (w 0x24e44b587530cc2 0x4d61e186648267 0x3e4099417387de 0x57c03680bd0382) (w 0x10c020803d0ab2 0x1ba422883b880db 0x32bc32b89a3127e 0x6440988159116e)) (q (w 0x1a34086810f0222 0x1ee4349807d0ef2 0x209c46e88c70f26 0x6840d887ff112e) (w 0xf403681b9036a 0x1042b68559023a 0x6b410c406d8086 0x2f6036811d007a))))))))) (q (q (q (q (q (q (q (q (w 0x44608e803d0431 0x25ac330893703b9 0x2142098c1c101f2 0x442099c3c308e6) (w 0x10c02080bd0262 0x231a05ec06d023a 0x1e4c4b5866119a6 0x6d40d0887f0ffe)) (q (w 0xf405e81118372 0x2312036c06d023a 0x278c55c84f902e6 0x31bc0a68ba70d0a) (w 0x3e43f5890511aa 0x6e40d681c1101a 0x1b442d803d11c6 0x1f72020c0430082))) (q (q (w 0x47401e887f018a 0x78c19f84b880db 0x8dc6618848817b 0x1f2440387fd06d6) (w 0x26043c540c58fea 0x1792098c87d0fa6 0x32a41738c0f070e 0x34408680ed0262)) (q (w 0x1a4c3308663181a 0x2f40d681c112d6 0x26bc669415f8086 0x6b40af80c4832f) (w 0x104314811d00da 0x18a408e803d0222 0x28643bf406d8082 0x4c4654807d0316)))) (q (q (q (w 0x19843318c0d01a2 0x2ac2062c96b0d26 0x32bc3808ac50912 0x5445d287cf0da2) (w 0x231c509823706d6 0x68443f87dd11ba 0x47401e812b035a 0x198449a80e88223)) (q (w 0x2e943e786d1195e 0x284c4ff823706d6 0x1ffc3ee88dd118e 0x44408e803d10fe) (w 0xfd409a8d6c81d3 0x1b443e7866107de 0xdac21a8cc30a16 0x1f2440387fd046e))) (q (q (w 0x5cc43d41358fea 0x1a144f18ab909f2 0x1f4c4438131029a 0x802098c87d12ca) (w 0x19b44bf86990006 0x15845fd40038396 0xbb410d80030aba 0x2c141a9827f04ae)) (q (w 0x1ae2001c23712f6 0xbdc16885c10db2 0x18e431b82330822 0xd4c0c0817f0e3e) (w 0x1f041b582070a16 0x5ce001815f8fca 0x5cc4678a190fb5 0x29bc4e689b91742))))) (q (q (q (q (w 0x1a14344867d135a 0x3e409a81311952 0xc3407481bf0382 0x4742b685e90b96) (w 0x26e400140e98222 0x1a1434489ad14de 0x56c03e8cd30007 0x1ffc46e88c70f26)) (q (w 0x3a40dc81b510fe 0x15b42f4830d0222 0xa01ec11d007a 0x18a401e400382b6) (w 0xf6021804100da 0x42c19f8c5f0331 0x1061588c37189e 0x28e43b98b6d0ee1))) (q (q (w 0x1d42036c7ff1016 0x1fac033877316da 0x2e1c65b4067829a 0x3a646a88d30c0e) (w 0x284c074806713fd 0x281c1ab832880cf 0x3042085c11f0682 0x17945d380ed00e2)) (q (w 0x11143308bc1021a 0x1d444b584210e22 0x5e404f8a0c8223 0x1ed20b9c0410562) (w 0x231445b87d90d1e 0x5e64b587010a5e 0x5cc0bc811111b9 0x3a4033810b0386)))) (q (q (q (w 0xac41388a1300da 0x19e021803d0082 0x317c1ab8203064d 0x59c1b1406d8706) (w 0x82418f889b0162 0x6d4145828d12f2 0x30bc42780670166 0x1b453889df142a)) (q (w 0xf402082b1186e 0x180a020c62b0086 0x263c1d784931b6e 0xc7c4ed80ed0bca) (w 0x2d742e18c2d0646 0x11fc39b8a5f067e 0x30dc13880410c52 0x106021803d0562))) (q (q (w 0x74405884970e19 0x32431582410242 0x2984059823f0bc6 0x302c13d8a63067a) (w 0x82c14589f1051e 0xf41588c370082 0x2e843fe403d8086 0x29a43ac40419986)) (q (w 0x80c60540438b16 0x1b61708c8680cf 0x1afa074c445094d 0x2ec2076c2dd024a) (w 0x58c383410b977a 0x5ac389411182d2 0x7342fb412182d2 0xab403341738396)))))) (q (q (q (q (q (w 0xeac20b8a9c80cf 0x5e644f843b0746 0x5fe15682030515 0x1fea0c0c5b3109d) (w 0x31420ccc8070a5e 0x14cc45a41dd8aa2 0x24a20f9ccc50ffa 0x202440387f1191a)) (q (w 0x15642c342018c76 0x81e0dc80388407 0x2b9c26784931691 0x82600680391542) (w 0x1e4414e8ba10add 0x2344467887d0fb6 0x2012100c2010a62 0x802109c8cd0a62))) (q (q (w 0xcac19782070382 0x133c269821313ea 0x8241d18103078a 0x1302100c039025a) (w 0x133c5518201005e 0x1302100c12d078a 0x2a8c26782010156 0x1264314812d078a)) (q (w 0x7cc27580091546 0x14c44654201825a 0x308410082079006 0x8660048bb68403) (w 0x7ca029c00900a5 0x6b40f9421b9842 0xf140bc42338432 0x82423c821b0483)))) (q (q (q (w 0x8261008039025a 0xeac36583ff15d1 0x8ca136c0070072 0x804096826d0412) (w 0x17f42c342018072 0x2d541e484e30932 0x24100820f163a 0x2b408542018072)) (q (w 0x1b7c29888248217 0x234429888088413 0x1e445d082d6841f 0x14c4467884b10fa) (w 0x212c29887f08467 0x9be0b8843a84db 0x9ee01c84e3098a 0x1e9214cc05d0881))) (q (q (w 0x9ba14fc7b70a62 0x9be01c8493098e 0x14c411986d310f9 0xe40dc81c10456) (w 0xa64137422b84da 0x124c0b884c70026 0x2a82119c0130072 0x9be00984c5130a)) (q (w 0xa860f980a50455 0x180c19282910455 0xa840b785270976 0x13242a683bb0a3e) (w 0x4c01c8c9104de 0x82410382330c52 0x4ac0f98201024a 0x312c4e5801084df))))) (q (q (q (q (w 0xa8616c86148023 0x81c1158a0d0021 0x2a8426484370542 0x8cc137846702e2) (w 0x83c10386290e6e 0x4ac0f982090026 0x461008039024a 0x2a2a119c22b041d)) (q (w 0x9be23381710926 0x1b430184e30609 0xe41708497094a 0x1afc1fe8b8880db) (w 0x276c2498601075e 0x10fc05282328543 0x8241508a8b07fa 0x9bc314873700da))) (q (q (w 0x2a344ed8201040e 0x86c61080390022 0x202c50b88088023 0x12245774233900a) (w 0x58431082a18762 0x24643a4892715f6 0x154431d87630ed2 0x14c446942c78b16)) (q (w 0x83c1098a170466 0x233c29888068467 0x181c1638b3e85af 0xb7e2738b82858f) (w 0xb8646985311015 0x10ea173cb771289 0x1f8217bc393072a 0x49410442fd8372)))) (q (q (q (w 0x7cc100898509a2 0x4c00b8208824b 0x12240b082d68617 0x25142a882d6863f) (w 0x1d2418f81250762 0x5c430386210ea6 0x18ec26984e31542 0xb8410381f30072)) (q (w 0x84c2c582010616 0x16d45118160824b 0x162c24482d70c76 0x4942a684450426) (w 0xb843038039041e 0x154438e41618022 0x58426483b105ae 0x18ec092854d088a))) (q (q (w 0x162c00882e10072 0xe2092c213041e 0xb1c16b41618a8e 0x83c109812509fa) (w 0x30844fa801105c2 0x1ddc2b387868023 0x9a42b3877a824b 0xeec54e841f04d3)) (q (w 0x2f404c431f82f2 0x5ea04cc62905b2 0x18ac633817b867e 0x5ea04cc6bf0132) (w 0xac41048a0b00da 0x170c0dc8099014a 0x105c13d843f0e6e 0x2a8423984e7153a))))))) (q (q (q (q (q (q (w 0xc2c10380110072 0x11cc18f40998402 0x4404c8a83040e 0x15a42ef40998072) (w 0x1b4315417b8ace 0x1afc05181d301da 0x105c39b8a95087e 0x5ec1008aa1153a)) (q (w 0xe40958a8d08e6 0x1b60088099189e 0x10fc35f82530d59 0x2a0c2668613152a) (w 0x313c546817b00da 0x80423980990256 0x30840f980390022 0x21ec2858b808023))) (q (q (w 0x2c9a036c8b50fb2 0x7545234099856a 0x3b61e18adf161a 0x15640ea80651631) (w 0x31c0d6813280cb 0x256c523820b0d2e 0x17407684e700ca 0x26cc1e18441072a)) (q (w 0x15b4100803914fa 0x356403640658022 0x196032821a80db 0x19401c847303e5) (w 0x4ae0f980110782 0x2a84099c4931625 0x80453e830b02e2 0x7cc23380110ada)))) (q (q (q (w 0x3084095803900ca 0x19657f85d88023 0x297a095c1bf025d 0x2dac2f141d38562) (w 0x291c25a883f082e 0x14c443242019366 0x1a7210dc0110fe6 0x16ac028855f03f2)) (q (w 0xb142b885770c6a 0x16cc2c985ad0596 0x2a742a887250762 0x2734100821302f2) (w 0x1d5448c872d0e92 0xa7c19c86250ea6 0x134c27484e309ce 0x4401c863b1506))) (q (q (w 0x181c10d820703e6 0x156416b82e113ea 0x7cc173823284a7 0x84c2a8820f0c0e) (w 0x94c25e8af105c2 0xb5c4fa81f30072 0x204439242338ab2 0x24643a489270ae6)) (q (w 0x15442e8873b0e7e 0x12f42da82130b16 0x8cc2228473041e 0xe431d82d70ab2) (w 0x27d4303821b03e6 0x14c43fa423385c2 0x6fc14f425390fa 0x9ee10d80390672))))) (q (q (q (q (w 0x27b215ac00d0615 0x2ca42f180c70562 0x80425a84170bfa 0x7cc00889b30786) (w 0xad455084e30466 0x14ea100c039040e 0xe1c31283171836 0x249c4d282bb070a)) (q (w 0x1a9c35485e5135a 0x250c52a81050b12 0x2bc0fc8237001e 0x134c16b863b04da) (w 0x13a414f833909c6 0x7040dc80710436 0x94c4fa81d30072 0x10fc0f982410426))) (q (q (w 0x2a7409283b10b86 0x139c0f9820102f2 0xe410382b51542 0x1d3a082c2330c52) (w 0x1cc408686c9124e 0x17f455d8ac50e6a 0xf0c04c83ef0a9e 0x74e269863b1366)) (q (w 0x30b414582630845 0x7bc0fc81030cb6 0xe421d83b113ee 0x2d0c18d42018022) (w 0x10e410481ef092e 0x40c14680ab0516 0xff42d78231046e 0x2464396820107de)))) (q (q (q (w 0x1d743a982930d92 0x74c1098a6712c6 0x94c082820f0b6a 0xb5c11981f30c52) (w 0xad455084e709a6 0x13a414f8339040e 0x40e10d803913ea 0x26cc41f83fd01d9)) (q (w 0xe4081854c820b 0x188c1608c528207 0x249c13d863b0632 0x17443a3873f0d92) (w 0x1cdc2da89f50b16 0x124c0868b130426 0x5c4137820f1542 0x40c222847308ce))) (q (q (w 0x7cc01c863b05ae 0x8cc15a821b040e 0x23dc45983ae8207 0x58408141d389ce) (w 0x26cc20a883e82c3 0xe4239831f0403 0x81e10381f30206 0x83c25e82c70425)) (q (w 0x13f416b8559040e 0x40c0f982e113ea 0x8ce31d8a2a8437 0x125c2668bb90c05) (w 0x18a4115865b0412 0x8cc30287370022 0x414109858b04f6 0xb5c2da81f30436)))))) (q (q (q (q (q (w 0x27d415a8207041e 0x5844ae810309fa 0x40c01c854903e6 0x3ba008c039035a) (w 0x216c44689090102 0xe646289050f42 0x3be0e781db0b45 0x180a081cd4306a5)) (q (w 0x2e62082c4b10976 0xffc22141618486 0x81e1ef84c883e7 0x2a609480a90339) (w 0x24e2104c63f1069 0x2074297420f8022 0x86e49088ce8427 0x86a115c3390f81))) (q (q (w 0x27344f1823389ee 0x18fc31142418022 0x26b4493817504a7 0x18140a186850d0e) (w 0x15e45dc8603026a 0x2f8401a84c70796 0x4408685890c52 0x161c57b8a9c84c7)) (q (w 0x132425885fd0a4e 0x21ba136c17b17c2 0x8dc52782630456 0x213409a8ba106aa) (w 0x77c08c86291236 0x41426386030c32 0x2afc5f083cb0af2 0xd45dc854902f6)))) (q (q (q (w 0x46614982bd0022 0x4643fa82bd0261 0x4142938af70bc6 0xd45dc83cb0af2) (w 0x2afc63d826d17c2 0x6b448d854902f6 0x1c4a08cc0110c52 0x208441287170412)) (q (w 0x149c57b8a9d168a 0x133424484970962 0x4d60bd8be109fa 0x31c0efcc2d0bc5) (w 0xd408c8a430162 0x18a40d6826d026a 0x15240bd8abf18f6 0x202462285fa806b))) (q (q (w 0x31e00887fb100e 0x307403689490efd 0x50c5d08685139a 0x4414989e7018e) (w 0x79c124828d0382 0x41407d83050c32 0x13340868bb90c06 0x73c1e584970afe)) (q (w 0x9c45218b0d1536 0x18a40d68be109fa 0x18fc062406d806a 0x246c0e081850072) (w 0xd431481ad00da 0x190440e40398022 0x221c3e988891572 0x443fa887d10f6))))) (q (q (q (q (w 0xc401684ce80db 0x1b401c81c10162 0xc601a81ad0c52 0xd62da86411765) (w 0x1f643ed852f0fc9 0x26b44f1835306d6 0x445d081430d0a 0x1f2401a88088073)) (q (w 0x443fe87fb100e 0x1a345b787ae806b 0x3163c58703037a 0x178c12f82b10489) (w 0x12c42938af702de 0x3c2a481bf17ce 0x309c60540c78c52 0x4bc05a84cf0562))) (q (q (w 0x3c00381bf0382 0x15240bd8abf018e 0x31e31f881c816b 0x2d601881ad0169) (w 0x278c12084f70da5 0x1d8c11940fb8022 0xd4c36889470e02 0x1fc3bf41058022)) (q (w 0x32a4082836b0fb2 0x5bc11880fb0d0a 0x2f9c24484b10a4e 0x18a427e81bf0382) (w 0x4401a8ba1001e 0x3ec2448be6820b 0x1c46548685037e 0x13f401a8ba1020a)))) (q (q (q (w 0x31201ac011001e 0x222441d8ab9029a 0x21f443d88870fa6 0x2d401a87f510ba) (w 0x440d686290062 0x180439c832c8063 0x209201ac4cd099e 0x1b7c38b88211966)) (q (w 0x2a6205ac10d025a 0x2d426689d70c02 0x31c29740b5894a 0x1fec403880d1986) (w 0x233a062c0110ffa 0x293c11b863f02be 0x1682063cba11236 0x27340638067136a))) (q (q (w 0x1a14118867d135a 0x47c06281430072 0x18a42f48035021a 0x442e580b5061a) (w 0x15245f0817b157e 0xd627e81ad0062 0xe631f86411211 0xd405ac011007a)) (q (w 0x18fc01e40358062 0xd40088629111a 0x1b14018c1b90062 0x1be4596846e806b) (w 0x31600883f50dde 0x218a063c01112a5 0x190c0638113007a 0x18a445b87fb0f6a)))))))) (q (q (q (q (q (q (w 0x31e00880350062 0x1ee465788470ffd 0x25aa07dc86711ba 0x4664cf81058022) (w 0x3ee0088d9d01f5 0x1e443db8113162d 0x4407d87fd10ca 0x6c406389eb007a)) (q (w 0xc401a852309fa 0xc429181b50022 0x440628b02806b 0x13f40da878b08aa) (w 0x221c43d887d0a46 0xd4018887f0c86 0xd62a380318c52 0x151c36240c58d8a))) (q (q (w 0x1e4c6828702818f 0x1ffc0da809d02b6 0x231c45b88dd195e 0x31427e80350a46) (w 0x443218aac806b 0xd426984fd018b 0x4c454e40358062 0x25b42ed83eb0a3a)) (q (w 0x444418913157e 0x25c44f0853c81f7 0x1fc07d887f0c86 0xaf4158878b1236) (w 0x244c26984fd12da 0x221c43e83f51106 0xc443d80c70fea 0x3ee00880350c52)))) (q (q (q (w 0x220c273851d00d9 0x1fc0da878a80db 0x1b4291887f0e86 0x31c3fa80fb1112) (w 0x21f443d888707ea 0x13f401884d3006a 0xce449d40318c52 0xf6008803c806b)) (q (w 0xce401a826900a9 0x18fc3d9803d102a 0x134c086854509d2 0x32c44ed852103a6) (w 0xe840098017073e 0xe64006839d0726 0x1aaa018c0110062 0x237202ac01103f2))) (q (q (w 0x1e22036c8b70426 0x4403640c7836a 0x3ee5f1880880db 0x237a08fc0110ee1) (w 0x20400c41098212 0x4c60088aac825b 0x1ffa09ac3f51575 0x2ab20afc8c71a3e)) (q (w 0x5be00888c7178a 0x15940f2856716a1 0x826159828e830b 0x84e00889c3031d) (w 0x8ae3fd84531011 0x5ba119c2370cbd 0x5be46a88c70c8e 0x19fa120c0110a79))))) (q (q (q (q (w 0x5345b7425f829a 0x1f1c3f5880d10ea 0x23c02a42638022 0x1e640fc878884db) (w 0x4ee09d8be684f7 0x36ca14fc1e109d9 0x135454042b58022 0x133c24486fe858f)) (q (w 0xb5e2698011099a 0x1fec431895f0f69 0x8342c342e18022 0x90c0e8420d8792) (w 0xa8e35982a285cf 0xc2e47d81f910e1 0x23ec438826d1011 0xc7e3218d3084db))) (q (q (w 0x36b2191c0110ee9 0x4455743258022 0xcb65f988068657 0x63a1a0cbd31189) (w 0x440c9418f8022 0xd4600885408327 0x6320c8c0110321 0x444b9418d8022)) (q (w 0xd5e00884f886ab 0x14fa1adc01109e9 0x4429c435f8022 0xdfe00884fa86db) (w 0x10c21c0c011085d 0x4421643998022 0xe9e00884328747 0x28121d5c0110ef1)))) (q (q (q (w 0x4455543ad8022 0xf060088ac28773 0x1a4a1e5c0111279 0x4456b43eb8022) (w 0xff6008863c87e7 0x2b8a1fdc01107f5 0x4438844118022 0x107e0088ada882b)) (q (w 0x250208ec0110239 0x4455844238022 0x10be00887ee885b 0x2d6a218c01112a1) (w 0x4457944338022 0x10e60088b6e886b 0x32a222ec0110ee5 0x4464a44638022))) (q (q (w 0x11e60088cc088db 0x16a223fc01119ed 0x4451744a58022 0x12e600885fa894f) (w 0x6521b3c01106cd 0x4442041958022 0x131600889868977 0x212226cc0111a9d)) (q (w 0x4458b44e18022 0x13b60088da689d7 0x35c227ac0111b55 0x443e644f78022) (w 0xb3e00882ce89f3 0x10620f6c01103d9 0x4433d44198022 0x144e008897089f7)))))) (q (w 0x3420a1c0110285 0x444df40d18022 0x14860088ca68a3f 0x60a07ac01101e9) (w 0x4456c41838022 0x14c60088b568a4f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,47688366808428672603897123629693132814),(2,14794586003383372562438),(5,1026919682631073959),(8,95),(10,1026919682631073939),(12,657604719695413264),(18,10847144907794660253719),(21,109412682498185),(24,16309264590),(26,4685796227187843842207020359032854),(28,1966209),(29,2028404386284037923462673126735878),(30,1499264),(31,1288079525166702614),(32,86871888060443),(33,7464520988888724116151744219324464),(34,702640713217318928),(41,133050974462087),(42,4722830383870988599310),(50,8929264587446643253417),(51,1085468127255666827),(52,101166815223965),(54,67707446533491137155129370),(74,932325396946477086),(76,1080990919330308294),(78,12765561280205473407007),(80,1338782651207984607975840436797446),(84,113810125045895),(89,1067478468093370536),(90,1966263),(91,1026919683100868776),(94,1085469777059979420),(97,10067058771),(98,6510313560),(99,100066094661648),(101,8523413684433464967302),(104,10552375358860546007062),(113,127242468005662085500534803),(116,932356183070220359),(118,8523368653385798598790),(119,72544072590559982507868294),(122,576527279736946744),(124,72846304040940248829911055),(125,131951999426590),(129,94908277600911185399996458),(130,3506304),(131,111230030877608350300454959),(132,131956428611680),(133,7637740263871517638790),(136,6899798441129537486876),(140,2891904),(142,1425454),(143,70375254491216),(144,842260551895662712),(146,1085493967993790664),(147,13651680617611723145266),(149,8301854575173032886406),(150,44131105699797614385815567),(152,70375254491224),(153,1094501717541298383),(154,13355951674954057736271),(157,7969939295831846011032),(161,1288115259294605334),(174,1825580289944514897476308764278790),(175,86446460955412530855370799),(176,69520134529876093897367686),(182,86871888846983),(183,123155503611994),(184,8412728724089973891266),(185,203417369329699),(186,11585393034692177887279),(188,1085493967993823430),(189,16175112400),(191,1085468127255675049),(192,1085493965846020205),(193,86445796998760749590634518),(194,127008962429102),(198,1288046537603203086),(199,157232243359766),(200,157232243359758),(201,157232243326990),(202,18136064199188363872485390),(203,11621858626441855623185),(204,104579684166843116713918490),(226,80273610948643),(231,873790146729820294),(232,873792345753075846),(233,1013429227398725752),(234,124804368777350),(236,14905419600110310195234),(237,873791246241448070),(238,109412029908202684592807978),(239,8892267494516890919078),(246,4722911480553876947000),(249,932357286340444298),(255,10847144907794660253702),(256,127008425771215),(257,133056410730662),(258,1040428282691272873),(259,118761350373577),(260,1085463728604979342),(262,127008761045127),(263,3383424),(264,819750800968704134),(265,2066283055127776673814),(266,1035927981128999046),(267,8486511180284925698087),(268,133054799724679),(269,1711499805970874428),(275,102266997956777),(277,8855364983771751915550),(281,13356465085309967097903),(285,10994520702001000833034),(286,10994736881380184383498),(288,1585337444088905816),(290,102266259734699),(291,95669055742090),(292,102266125508746),(293,102266259726474),(297,1693419988130267192),(301,282270278373146871828672757766),(302,124523344187269095199424524),(303,32342160285471891861512209),(305,86444911428943329501315163),(307,103915594293390),(308,1085493967993798856),(310,4868347812306426716789043829792810),(311,73450656270311162935525526),(316,132505044328590),(317,8486322008206566809616),(332,936862535571259531),(335,132506654736553),(336,5973368903),(337,14462468055461750177808),(346,32342160285471891861487630),(348,932341339932188702),(351,1080963428250927248),(355,2454453842597533747582325095989266),(359,73148867559738736814784568),(360,11289920813158069854226),(361,11289920815357093109778),(363,45338112846334656269336590),(367,133056008151241),(368,62266395036648545372979214),(369,837769598330101906),(370,1089971177462849682),(371,7158178969948368552070),(378,517250467801930458530140274575428035346498),(379,13960339651),(380,122105197404640455812202525),(382,15369773084),(386,16443408569),(388,122407908650548009959440401),(389,8855473083357954695207),(399,16107962497),(400,133056410804390),(401,3440768),(402,8855364980475297538140),(405,576511335945879578),(406,86866720808990),(413,1089970077414260853),(416,133054732345422),(424,1585337444088873040),(426,1585329197751664657),(427,1558296054712582170),(429,1558296054712647754),(431,1585337444088905808),(435,21269676336944938004379873687386734623),(438,12987084341976316444752),(447,1558295504352788506),(448,1504246261309063182),(460,1504246261309030414),(461,14794739153262386675778),(465,1504246261309063238),(467,1504245711217672206),(469,70370824732686),(470,1771099121151404851214),(475,1468216364308684806),(476,66528171720760),(478,8929151952371149709393),(480,1288061931101593622),(483,1040445326933483655),(485,576527280542253112),(496,8486349051803691532462),(498,2842911),(499,8412692695292820635790),(501,3539072),(502,8892371093803075444872),(504,932356186828316687),(505,3408000),(507,127007620407462),(508,12175256455500821782538),(509,827043686533867342118183862342),(510,3473536),(511,13691871370),(518,132503299317935),(520,576493191252230170),(522,70370824765462),(524,576524531562012764),(527,4722852921662146830365),(528,6510305368),(529,70375254458448),(534,12765561280206010277917),(535,62129588469840),(536,4722884455657577693222),(537,576524531696156754),(538,544999334170386520),(540,1288059732078313497),(558,70376529690716),(559,13577312604388663763017),(561,1288115259294605326),(565,8412670175645416308881),(566,66528171753532),(567,12322906976431257542726),(568,68916594069877852527411339),(572,66526963761232),(573,8412728724089973784721),(574,72846193360509896266252482),(575,62129588420650),(578,8855450582408893153424),(579,1080990369439359072),(583,1522266157712302098),(584,1522279352187379730),(588,133055135768722),(589,1040456872140914830),(594,7708172342584394489531290641326106),(595,4722848401019082522671),(599,247605539200129040543652315146),(601,127008760782983),(602,8523422702080093708430),(603,127008090218646),(604,62129588273200),(605,576487143736950822),(606,1090003066722992335),(608,1026940026213752974),(610,4722830383871055749134),(613,8412661165696778182803),(620,576514084724908058),(624,576493741612023834),(629,576504185093275665),(630,106393072869272052497653851),(632,15532735037343917735992),(634,106394327491067842671681628),(635,1072128615400135867292757213198),(636,2066283061724846432270),(637,1734183115005848895502),(647,123314123386407213708361757),(649,12322861933837510909966),(653,2028478672963555933725056765018140),(654,8412728729037172129949),(655,1585337444088872989),(656,12987435652987311095905),(657,15034196124),(658,3023201),(659,70375254458397),(660,1585329197751689233),(661,12987052816778924777545),(662,32342344752912628957028366),(663,12765628834750780792858),(664,576522881220673615),(673,127558852665510),(681,194620672491619),(682,194621209362531),(683,7600842272124269838470),(684,1982691),(685,12765583798204147130397),(713,13208413748962376736809),(716,13282160193960348811304),(717,13282196226605859799080),(720,128108541313192),(721,1080990919329906854),(723,132502963167313),(731,153825742750172195952898288667683769876514),(739,16108069036),(740,15906611372),(764,65978416029795),(774,1666395090622799925),(777,1026942225236975816),(779,16443654324),(780,16443408564),(781,8855473062466562695215),(805,14351864145614343323654),(806,30226244894692669781499910),(807,14499438098204019736582),(808,14647012050793696149510),(809,14315123789751604543522),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(814,1914089222441615402),(816,3514655),(817,3547451),(818,1085491219147604166),(826,3449113),(827,3514649),(828,3547417),(833,3383583),(838,3547423),(840,14499591248083033849922),(842,3187043),(843,1085494517749637296),(849,3219787),(855,3547439),(859,3186995),(862,14647165200672710262850),(864,8929305058264664907793),(865,684627416971264024),(868,3547447),(870,2028448957264014187361744988487686),(871,1878064824006098994),(874,3350845),(875,80273610948709),(878,14942313105852063088706),(879,711649014735487006),(880,1035908187906162790),(882,15052993570294320398402),(885,1080944184179867760),(889,3514703),(890,3187027),(892,3383643),(893,1585333595798102089),(894,1711434386572542012),(896,3514715),(898,1044962122311065775),(899,702641815480746012),(901,1711431637323751453),(905,80273610948728),(907,80273610948714),(912,3449191),(913,14352080331592878678034),(914,13651113095330943262770),(919,711647911263723535),(921,299615645683329272013247643682),(924,15637995687),(928,3481969),(930,6715263390866586460175),(932,3383667),(934,3449203),(939,13023977843318680387640),(943,1013428677374484683),(944,114363102478407),(947,13577312603838975057999),(950,13208332681419164295238),(951,8053858397),(962,59485062437019639940388342522091995207),(963,132506722107595),(980,6715398548333900587023),(1031,13577348635934797389872),(1034,819735405792378934),(1036,837749804301860922),(1040,927821796849270862),(1042,80273610948698),(1044,1008886590141939808),(1046,12322934001327489499150),(1048,1711431636585504828),(1050,4722848418613416312911),(1052,2454431560583041301546289728946210),(1053,34156102417216046910119953),(1057,16175128745),(1062,927828394320977935),(1063,1085497268004847784),(1065,8892357580805304344770),(1066,123709823779017),(1103,114363102494918),(1111,12617908281),(1145,72846340956976084891861126),(1150,14496096279),(1161,1026942225639678146),(1162,8855139796093801996316),(1163,11142049619144025038865),(1167,1035951069798907993),(1169,1080987066072694873),(1170,837701418608730139),(1171,3449209),(1173,8264979067335235330075),(1174,576504186167091222),(1175,102262634700827),(1176,837755296490446875),(1177,1035930175721955355),(1188,576504185093308433),(1190,594245071879327059109264850984),(1191,3481959),(1195,15200693644017212915768),(1196,109415461452963107158966287),(1198,118761216139399),(1203,11142297321521979711530),(1204,1080949679992873053),(1207,1040445325188653191),(1210,127008089776263),(1211,1288079525166702606),(1213,11142315338119512449038),(1217,13893181590),(1222,13577348635934796931113),(1224,72846193301955953345216706),(1225,103916399558776),(1226,13577348635934730281008),(1227,10551974489564368805902),(1228,1085497268139466959),(1231,3514721),(1232,3481935),(1233,4722848418062922276878),(1234,3449143),(1235,1049465169229701263),(1236,2892123),(1238,3416379),(1241,127007553347786),(1243,936845487570288749),(1244,3481903),(1245,67705712620638843091812430),(1248,316949224343213723158590046230),(1250,2547999),(1254,3416445),(1255,1657386792527921232),(1256,932341891634380959),(1257,14315123807345938333762),(1258,1040432681274704047),(1260,842260551895662682),(1261,1597590),(1262,932341340804694166),(1263,132503769120943),(1265,3416411),(1268,2744607),(1269,1835137),(1271,1585329197751697487),(1273,8892344067255361183910),(1275,13208413754460270542886),(1276,711631969956159518),(1278,1008869545362612320),(1279,1008892084880662555),(1280,842269899086880907),(1285,1085493965846053032),(1288,132505715417264),(1289,15033663581),(1293,101717040799896),(1294,132502963200105),(1295,1085469226834428073),(1296,1035927975893524519),(1299,113812742193233),(1300,15906472108),(1302,13577312604388730871887),(1304,29922832695026112912244742),(1305,2170465435547780508135207559380998),(1306,113643749955256794804297784),(1307,13872496542762679066649),(1308,86869271273502),(1310,163425616307353245215308726278),(1311,1008893734148317239),(1312,1666398390298755122),(1313,837765749099577482),(1314,1089968428347703312),(1315,127008761307302),(1318,1085469777127088284),(1320,132503702012077),(1321,8597020504648110669993),(1324,87421510336535),(1325,13208332681418425950255),(1328,8412526042313250930856),(1333,3481963),(1334,96218677321870),(1335,3416427),(1336,132503769112745),(1337,8855446057364291846193),(1338,7158129430352400441490),(1339,11437499272096421175334),(1340,1612398074985767010),(1341,56826413423925238221193362),(1342,15369625702),(1343,810742502202261534),(1344,34458075586179676921987090),(1345,1085491220020134095),(1346,1558298803491651610),(1347,1711429987989159996),(1351,1657386792460615728),(1352,127007486197902),(1353,14094229639),(1355,132505044336841),(1358,8892393619499203035336),(1359,108862054252691),(1360,1026944424662892738),(1363,1085497267669557417),(1364,133055471313042),(1369,53332421525578),(1370,8929075413172348158118),(1372,12765628834200219279389),(1373,1630365194696540234),(1378,127007687565462),(1379,819750800968704143),(1382,38689205310399632647012378),(1383,132506721845420),(1390,1855553423006335036),(1398,8486475166888452751554),(1403,130307229155533),(1405,13208413754460270772294),(1408,127007485812883),(1411,1288072926217846801),(1412,8265096223605025980599),(1413,128105722544297),(1414,972886384183664778),(1417,127008090243279),(1418,8892172917825204510886),(1423,14497136663),(1424,101716571013289),(1425,824246152782233734),(1429,252569994259103259350857695238),(1431,132506722107537),(1432,113652604392412726822567977),(1433,14020102020550821240924),(1434,111838108835827811588194388),(1435,133055404212422),(1437,1630361895557636173),(1438,13318999609771288756258),(1439,14020070494803673833564),(1441,14094483479),(1443,1089975025887764626),(1445,8523413689381267292294),(1446,14496194583),(1448,8560329705972183711912),(1452,1080977169931051089),(1455,102816619479187),(1456,1612416766616059942),(1458,14563418203),(1460,15200693644017212915800),(1461,100067437764751),(1462,132502963200081),(1466,8264857502583775559738),(1468,127558852821199),(1469,1094493470600011923),(1470,819738701575430198),(1471,711622073545637913),(1472,14020102016151365050397),(1474,1026934524561440903),(1477,123615100291544634567647238),(1478,122407096840658888262115334),(1479,1666398390298886226),(1480,8744783635362990350530),(1481,1085463728873414798),(1482,1085463729074946190),(1483,932356186829086859),(1484,8486322025257252274310),(1485,837766299459616934),(1486,1044962122311000233),(1487,932356736584630410),(1488,85765866643483),(1489,1049465169229701254),(1491,1288079523287638030),(1493,1896072624640639014),(1494,3948013102772724670478),(1495,932353986262196362),(1500,873796744135131270),(1502,113812541137055),(1503,108864201736338),(1504,702645111263797276),(1505,1582191371073917348503010435743750),(1509,788217355763310608),(1511,109412078534791),(1512,10469777501),(1516,56826413423925238221193367),(1517,8486321992267675230262),(1518,842269348727054478),(1519,68915671597550781978534031),(1520,14832705692),(1523,7969939295830436675730),(1524,932341341543014539),(1525,1040455770549117063),(1526,6789226075725338370219),(1528,96768768688143),(1531,123705661571100),(1534,86867928915998),(1536,131957033410728),(1539,5829855740962542395422),(1540,1080981022584717456),(1541,96768768655499),(1544,128104850071694),(1545,58639359327890676726710406),(1547,8855364996965891448886),(1548,7600878300365559554063),(1553,13208386729564038815782),(1554,846776797316358296),(1555,128106460790951),(1558,1067455378080784550),(1561,96768767614991),(1563,16175112368),(1569,86867861291024),(1570,711630868967972894),(1571,8265069165717538734161),(1574,98967590600824),(1575,13087727775),(1576,13355924648408021327914),(1578,824254949747802251),(1579,132503500611645),(1581,8597119600882410184863),(1582,1085464278763643047),(1583,8412566580757278351528),(1586,8855477611151603654824),(1589,102816686661805),(1590,1090003059340124272),(1591,10469965917),(1593,100063410806838),(1594,109412103731213275081891914),(1595,113643749955257346237980728),(1596,127558852665531),(1598,123615100178952994481725446),(1599,1012654900665982928595003260938),(1604,1085481873164337325),(1606,8855148803289835233310),(1607,1040432681274720431),(1608,114363102224523),(1612,127005338452137),(1614,11437499272096421175318),(1618,1026919682631098536),(1621,15975362285431414972430),(1622,1035891143395270746),(1623,1008919573410086987),(1624,1769667),(1626,837769589873303595),(1628,8929233021562958790748),(1630,8264843986837359870045),(1631,1008905284121591904),(1633,711654509138894875),(1635,6862891406993494630427),(1637,810742502202146832),(1639,123707540848664),(1640,1035927977906790439),(1645,91282385702865980080119822),(1646,13355951674954057474095),(1649,14942313113000029519938),(1650,15052993577442286829634),(1651,222109000056931),(1652,8855477611151066710158),(1653,123617129618052973334986786),(1654,1914089222441812010),(1656,932341891634380939),(1657,117570471175457090184601610),(1662,68917073743777711762563266),(1664,13872496542763753201720),(1667,891425031574052344718489354278),(1669,132506722099345),(1670,6288294709540321106910483858055195),(1672,549957784193497929607120731413282958934050),(1674,122406174417886809864421391),(1675,1085495068646301872),(1676,1292559484488859662),(1678,1010267275345448851108805279782),(1679,10551947481162623344671),(1684,66497856824778177679360139),(1685,932341341542989959),(1687,1002758937318736161087940681743),(1689,927794855592730641),(1691,10551960991960700018710),(1693,79171347521552),(1694,8265136755452319170704),(1695,1080949679992332315),(1696,4722789871266356781078),(1700,1693423836756484184),(1702,1932094270001618958),(1704,1089956879381831773),(1705,6863008500583537827867),(1706,127006680727726),(1707,927827291252809756),(1708,131955220652110),(1711,132506721951920),(1712,7114334301),(1713,104576031436796394391986205),(1715,108203104088588605979025455),(1726,7600896314764337471503),(1729,10551893426970099425297),(1739,837753100084912186),(1741,6862837345655286128655),(1748,72846488427326089177825432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577925 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34da299c0111a81 0x353408240118022 0x14ee146811c8a73 0x47229ec0710102) (w 0xbc10a453f8562 0xa2c4d3828c8a83 0x63c01f8cc68a8b 0x152603f81928a8f)) (q (w 0xe62029c02d00a5 0x140c469456591fa 0x135c26e86e48ad7 0x137624e8a8089af) (w 0xd7a2b7c08f0731 0xe622bcc4470a02 0x52c0c8457f93d2 0x16a608786568b4b))) (q (q (w 0x170603e8d190325 0x171624f80df0d99 0x34e25580d30d99 0x634255c68d07d5) (w 0x17464e683f2831b 0x245a2ecc2370821 0x95c32c45f5853a 0x17fe5cf84428bf7)) (q (w 0x17fa300cbdd0339 0xf941bf4605806e 0x1fc2bf854887cb 0x1846380852e8aff) (w 0x6600980170031 0x18560ad83e512ed 0x26842a684450701 0x64415a868909fa)))) (q (q (q (w 0x1f40c842b587ea 0x2214262885c8c4b 0x27fc20a462f99b6 0x151c43e463b823e) (w 0x1d041fe41438286 0x18f636783f28a8f 0x178a32dc14d0871 0x19741fe465f88ee)) (q (w 0x199e28182408cbb 0x2b72335ca6b07f9 0x19b62da8641041e 0x150614685410515) (w 0xd7a33dc0f105c9 0x53420a467d88ca 0x1a061d884308cff 0x2b45d78739051d))) (q (q (w 0x1a3e10789568d17 0x1102349c6f30209 0xfd432e469d96d6 0x64c08b8c7c8cbb) (w 0xddc1c446a58322 0x1aa631f880c8d4f 0x18e2355c34313bd 0x360c3e845d18ba2)) (q (w 0x7040dc87f30f12 0x12c36646ad835a 0x10b404e80db093a 0x64400f870109b2) (w 0x52c20a81050cc2 0xf5608f813107aa 0x1b921fcc40307f1 0x47a224c44f0892))))) (q (q (q (q (w 0x1172227c6430a2a 0x154421946b38c0e 0x1ae628587e48d6b 0x22222d8c66b0b61) (w 0x1042335c8d102b6 0xce43d044118596 0xab410246bf8efa 0x1b2e0f78a468d8b)) (q (w 0xc8a367c63f1215 0xaa405b46d19756 0x1b6622984b88da7 0x202236dc9fd11b5) (w 0x1b8e40387fb0ece 0x237a374cbfd0ffd 0x1a3a377cb59188e 0x12ac4bb468f8c0e))) (q (q (w 0x56c00181908de3 0xe4c1ca84428007 0x110c20984408dff 0x5d40cb88d48827) (w 0x70431f888d0f42 0x27ac0d686a90372 0x1c0e31f8c4c832f 0x65e08e81970079)) (q (w 0x2312386c9eb0079 0x1c4601e870f8c7e 0x27cc39c820b02f1 0xcfc53084731a2e) (w 0x27ac1588c37067a 0x2f4505471b807a 0x11cc0dc85e304d6 0x1c6c4ef89d50e1a)))) (q (q (q (w 0x2d40cb82b10e22 0x65e31f8992817b 0x7bc08680f90759 0xa4c193832907c2) (w 0x65c381838905aa 0x3e601e86a914a2 0x29c415d8c5d1569 0x70408e80f903c6)) (q (w 0x2f4528870d035a 0xd640bf40f9816a 0x2f407c89df032e 0x168207cc03d016a) (w 0x170c44f83e30d2e 0x6fc2398d171b52 0x1c0c0d683870372 0x1c4401e833f067a))) (q (q (w 0x18a405a870d01f2 0x15a405940b5817a 0x2f627181d28167 0x147a07cc16b0221) (w 0x192433e41118c86 0x74e321866682ff 0x2a720f1ccb11619 0x32c4576417b82f6)) (q (w 0x60e0c481828577 0x149a193c6410831 0xe3c2e243298c86 0x10e3238042867b) (w 0x7b2167c63f059d 0x18fc35941ed8c8a 0xe1e3248530867f 0x31421f0c1c10ffd)))))) (q (q (q (q (q (w 0xf220cc37f0bde 0x147e38681ad0d52 0x1fac46a8ab91209 0x31bc12f89048a4f) (w 0x18fc3f587a111aa 0x1c340e081b9016a 0x235212fc03d0a3e 0x18fc3d0451f8c7e)) (q (w 0x332c03f8a7e8a63 0x171631f888c8b87 0x1b42320cba11249 0x191e46d88e10db6) (w 0x74a324c20b0b0d 0x2dfc3ff46678eae 0x219233ec7a50ffa 0x13b2359c7b70226))) (q (q (w 0x89414f41198232 0xce41e542118422 0x2e741168204844b 0x22d40ad887a840b) (w 0x235214fc7fb045b 0x24c40c843cb8672 0x44c27d446388c6 0x2400780b089db)) (q (w 0x12ae25581908da3 0x1972386c6e9023d 0x231c45b88dd0212 0x115408f431f863e) (w 0x1c6e08983aa8e23 0xc7418d82eb04b5 0x37e06f84dc8e3b 0x120a1eac50507a9)))) (q (q (q (w 0x1c343ff43df87be 0x1b4e15686d289bb 0x175c2e984531ab1 0xbe617882f88e1b) (w 0x64a38fc85502f5 0x51c67986550116 0x114c44441498292 0xd442268ce48e5b)) (q (w 0xa6454b47318482 0x21ba14cc3bb10a6 0x21c43e887891076 0x22c42db89048777) (w 0x162c2c7858d107a 0x16de2eb85d50abe 0x273a39ac3f50701 0x330c3e947378b6a))) (q (q (w 0x1ce65d0887d029a 0x219239ec23709c1 0x174076473f9aa6 0x3b64ae89b30882) (w 0x1f423a0c7850ae1 0x1e8c19c874384be 0x100c20585aa8e8f 0x88c10e85728807)) (q (w 0x124c27284cc843b 0x221c2a888848817 0x1d2e5ed886e89cb 0x34a3a7c23712cd) (w 0x1a8411e475187b2 0x1341da86cc847b 0xf3c246848b18a2 0x154429783a70806))))) (q (q (q (q (w 0x26841fa8735106a 0x41438083fd14d6 0x1a8622a84228807 0x175a366c58914f1) (w 0x1b6c55d45478a8e 0x20223aac8df11ba 0x5e23abc79d00fa 0x2940b0475990a6)) (q (w 0x33cc0084161800e 0xdb42e6833e8ebb 0x24521b6c20f0e12 0x17ea2e6c5cb0376) (w 0x17ee31a85d505e2 0x16fc39982eb1a21 0x338c2e685fb0b6a 0x1884111859519ca))) (q (q (w 0x1f543e587df086a 0x1cec3a3850d0c0e 0x1d3410787630ea6 0x1f422e6c6450646) (w 0x16fc3b2c25f19d6 0x14dc6728b310bf6 0x1d4c3b185cd09b6 0x1f2c3ef820f0e76)) (q (w 0x173630386450faa 0x1f7c3e983690ec9 0xee43f543698f96 0xc6406d848e8bf7) (w 0x97c17687d11482 0x19b425c82570cb2 0x1b243a68b350aa6 0x31dc2cb83eb0646)))) (q (q (q (w 0x1bd410787530c46 0x339467189d30e32 0x17342fd84db0a6e 0x1f7c281850d0a22) (w 0x181c32287d50f96 0x3442286c7dd0fd6 0x31dc2cb873305da 0x16fc30386450c46)) (q (w 0xda41a483708aa7 0x1b7436a855305e2 0x1d342df85bd0dca 0x1f7c191846d067e) (w 0xc9c32287d50f96 0x136c10787530c0e 0x1f743f5864509aa 0xdb45b443698a1a))) (q (q (w 0x1f742868369041e 0xda63f586070c8a 0x150c3ec436d837e 0x44c18d854903de) (w 0x6b40e087c90efe 0xfac36481050cc2 0x188c2c48c770fc6 0x181c322820f0ea6)) (q (w 0x1fac1b687470f46 0x339a1b4c74306d2 0x8dc4bd89671a2a 0x345402a855486db) (w 0xa6c32981d90d2a 0x8dc66e836d052e 0xdc631f87ea86db 0x1cd226dc42f1011))))))) (q (q (q (q (q (q (w 0x1a72286c4570102 0xf0c5bc8a470bba 0x2b1c0198b848a87 0xeba2a9ca471696) (w 0x80401845558826 0x214c48981328403 0xaea099c0310402 0x29f42aa4201840e)) (q (w 0x2c4c24982078786 0x180401b8bbe8577 0xe161c28c5e8aab 0x7240e68c511065) (w 0x160421b83de8b7f 0x150406486290ab2 0x106c0f0823f172a 0x97c2f085e5159e))) (q (q (w 0x1b4402c8a7a87bf 0x2e540d3802f0162 0x79c11f83750516 0x1aac530402f84be) (w 0x277a02ccc37070a 0x210c117854506b2 0xf7c12f805980b2 0x50425b402f805e)) (q (w 0x8fc6358545027a 0xbc02c83df04be 0xd2017c3df04be 0x22cc44c811309be) (w 0x19f41c988610f66 0x27ac0b2836114ea 0x199a01ac6290ab2 0x1b2c45b405989be)))) (q (q (q (w 0x44c30384eb1382 0x219c3dc88e311c2 0x17362ac89eb0f26 0x291c1e182870bfd) (w 0x27ac2e681190bf7 0x1643d245cd8ab2 0x90c2e687ff101a 0x1034314803506c6)) (q (w 0x8bc50d83471416 0x70c1bb89df065e 0xbc1ef858904be 0x18a4470403593d6) (w 0xc8c49386230c0e 0x46443388e3147e 0x27ac01a8a010d16 0xbc1ef858904be))) (q (q (w 0x1a1c27888e0805f 0x238c4ff84390c52 0x27ac3ff88670f72 0x16434787c4806b) (w 0x2034089867e80b3 0x1643e388750fd6 0x97c4f58629006a 0x6ec0d481b50b12)) (q (w 0xd61ef832f005e 0x3242f185b30ba1 0xd941c28c1113d6 0x6d4509803513be) (w 0xbe61b83df005e 0xd63218503023d 0xfaa02cc25f10e5 0x466346890b0c7e))))) (q (q (q (q (w 0x4640dd86250f3d 0x534469411990b2 0x4641efc1b10fd2 0x4640d3880a8233) (w 0x10e628288d28233 0x1fa2278c67f11a5 0x97c439865b036a 0x202c1f5868d11a6)) (q (w 0x1c6a2e6c7c50352 0x97c43985d180fa 0x4642e6879f0f8a 0x32e4485460190b2) (w 0x202c0d688e10872 0x10e63f481190c02 0x10e40d085d11015 0x1e7c3e2825f10e6))) (q (q (w 0x1b3c42c81190b9a 0xeac53589588233 0x1134372443987fa 0x135c098842309fe) (w 0x1736082899f0af2 0xdfa2e8c10d096d 0x1c040aa841501b6 0x15ac08f4601820a)) (q (w 0xbe158802e8ad7 0x113a333c281159d 0x644405467f88a6 0x1a2e08c8071015a) (w 0x1c72347c1e114a5 0x11c03b828f03de 0x46445683ab00e2 0x1b0234ac323134a)))) (q (q (q (w 0x1a7608c8a450562 0x1b0622180630bfd 0x15aa26bc5a909ad 0x354465c456b8c86) (w 0x242c29a81bb036a 0xef62b583bd0b53 0x1102365c9970f89 0x1a2a36ac28f184e)) (q (w 0x97c2f286d507be 0x1b5403886cb0232 0x241c2f28c5b1016 0xef42d4879f08ca) (w 0x111434e825f10e6 0x46408286610ad6 0x1b542f243bd8c86 0x10540a5869487bf))) (q (q (w 0x1f143cf81130d9e 0x6fc0e087e91016 0xef447081b9035a 0x242a08cc1190562) (w 0x1fa408984f10c8a 0x6fc0dc880b0f8a 0x238408c8907035a 0x1fc2b24119877a)) (q (w 0x46402c43bd8a92 0x275416c86d280b3 0x7043be4119991e 0x87c12781d90612) (w 0x174c2d782f30c1e 0x16d421a81ed085e 0x1eec3d887a70b16 0x29ac107873b09a6)))))) (q (q (q (q (q (w 0x1f1c3e0863f07fa 0x5ec3e141ed87de 0x2a84273841703da 0x1ef43d987b502e2) (w 0x1e920f6c7bf09c6 0x1edc3d78977035a 0x5c421f80710c52 0x138c3de87b30f6a)) (q (w 0x1f1c31f83eb0d1a 0x6e43d141ed83da 0x253c3b08afa843f 0x1ed40b8864507fa) (w 0x1f1c27187bd0f66 0xbc4128883885e7 0x29ac31086350b5a 0xff424f87530ec6))) (q (q (w 0xee419f8433041e 0x5ec2d986070c7e 0x1f1c20087b10f4e 0x472178c7bf0aa2) (w 0xa4c13983098516 0x9540f783cf0b6e 0x15cc57d85ab0462 0x253c53587410b62)) (q (w 0x182c30483ef0e76 0x10d4179820f07fa 0xbc43e186450b16 0x1efc0f680590aa2) (w 0x1f1c27384d30f76 0x1ed40b88aa10802 0x1f0427187bd0f66 0x1a5c12f8b6a83db)))) (q (q (q (w 0x17a42ac84bd148e 0x138c0b881ed096a 0x9ce3de87b30f6a 0x18a43d7897b0a7d) (w 0x1c434b82930f82 0x1abc1398059096a 0x138c0b881ed07d6 0x9ce3de87b30f6a)) (q (w 0x1f0c04c854f1575 0x1f041fe8a6b04e6 0x7b44d983ef0786 0x1ecc3da84e302e2) (w 0x18fc3e340998f7a 0x87a04cc09903db 0x1fc5d6427386d6 0x6b43be87a30f4a))) (q (q (w 0x2643db81c10372 0x181c33640998f82 0x9ce139863685e3 0x181c179c62900b1) (w 0x194a217c7c70803 0xa5411c87a50eba 0x2042628055035a 0x1eb43dd87b10f4e)) (q (w 0xa560e0877d04be 0x17240dc8be102f5 0xa543da8a8308e6 0xfac34680990f56) (w 0xcdc3df87c10c7e 0x97c3d687c70666 0x64214ac32f14a2 0x194c0ec82e10292))))) (q (q (q (q (w 0x16ec3d28071154e 0x1e8c0d68c110b66 0xddc5308d5f0c6a 0x277c158836506e6) (w 0xcdc1998a51052a 0x1eec3d887a7065e 0xfac346842f0f7a 0x97c3d6820f0ec6)) (q (w 0x5263e387c10c7e 0xac46af8c25159d 0x1a0402c429584be 0x434170c629099e) (w 0xa543d581f90636 0x1d4c0a486230b12 0x1eb41f5820f0d92 0x1f1c31f809904be))) (q (q (w 0x52621787bf0f82 0x1e92139c4fd04e5 0x1ed43d1877d1b06 0x2a0c0dc81c1035a) (w 0x83c346876304e6 0x1f1c31f809907d6 0x8020a4c1490f5e 0x2a0c2a6847d0926)) (q (w 0x5ec57b82688403 0x164100803108e6 0x2643e381490c0e 0x1b0a0bdc7bd0f66) (w 0x5ec1d28b7b0532 0x804018847312ba 0x1ef40a4860700b2 0xc63e380990f66)))) (q (q (q (w 0x3b20a4c3a50531 0x2cda0bdc4730786 0x153426484b10266 0x1e9403f85388267) (w 0x18fc0e081ad0efa 0x14743d187b70f8e 0x1ef42a68133077e 0x264018817b0f6a)) (q (w 0xad43e041338f66 0x6b43d2814d00fe 0x264018817b0f6a 0x4cc240877d0f66) (w 0x1a4c2374031843e 0xc601887b68267 0xcfa0bdc5510269 0x18a402c87b70a16))) (q (q (w 0x6e43d187c10b6a 0x8063e380310f86 0x1ed44a4814d0f6d 0x1edc29987a4843f) (w 0x26425b810d035a 0x1f0c32282010f5e 0x3022139c7c70062 0x1e9214cc0310382)) (q (w 0x11ec3be81ad077a 0x41434686f30532 0x2643d987bd07d6 0x1ed422287c70c8a) (w 0x9ce01887c304e6 0xf0410f810d04dd 0x6b43d1877d0f4a 0x1ecc3de81b90382)))))))) (q (q (q (q (q (q (q (w 0x8041f5868d0f5e 0xc43e187c70c8a 0x8c45368540843f 0x169408e841100e2) (w 0x1df43d2829d0296 0x6e40e081ad0f46 0x1cec34685d70526 0x87c02c820f07d6)) (q (w 0x111413987bf0b16 0x1f0c32282010f5e 0x97c3d687c70062 0x1edc244842c843f) (w 0x1054380810d099a 0xc43e18645020a 0x52c2a684fd0f8e 0x6e43d181ad0f4a))) (q (q (w 0x8043d78099043e 0x13fc28089d28063 0x87e11b83668133 0xb2c16182c906d9) (w 0xff410f86af14d6 0xc43dc426f87d6 0x1e2403f886284e7 0x203423c87fe8533)) (q (w 0xd540228240856b 0xd9e31f8904808b 0xd9c11b864310fd 0xefe31f88b286db) (w 0x10be0f581e50e05 0x7dc16682c51465 0xbcc18d831903e2 0xd9c11b85c4886b)))) (q (q (q (w 0x11bc21a836688df 0x1f40c98687134a 0x11e6314846e886b 0x334447f85511a0d) (w 0x123428f447b84be 0x28cc07b814701c6 0xa4c1d681f7061e 0x11ec42181970712)) (q (w 0x6e43f5847900b2 0x1a1c39085cb13d6 0xcbc19c807d0326 0x1964395803908de) (w 0xcd41b382350662 0x22c2071c1c9086a 0x18fc47a40f78c7e 0x7b2071c0f701c6))) (q (q (w 0x80207bc9eb037e 0x38c07b4147837e 0x7de314855881c7 0x38c4f581c10a61) (w 0xc3e31f887481c7 0x51c4f5433184be 0xcd619880e30226 0x44c19a8ccf06d9)) (q (w 0xd9c11b833101c6 0xcd60d686a881c7 0xc3a071c9eb01c6 0x1aa429885c10226) (w 0xc3e12f81ad01ee 0x13b2018c1130061 0x14c435481f900fa 0xdb607b81ad0662))))) (q (q (q (q (w 0x23fa1d6c9eb01c6 0x65c42184358c7e 0x52c0898194832f 0x6b43f586a900fa) (w 0x38c31f81b901ee 0x1714298833106ca 0x7044f583ad032e 0xdb421a419793d6)) (q (w 0x27ac07188430382 0x5d631f8174875b 0xec4060856f0e1d 0x134c2c381390aa6) (w 0x5d43148af70ab2 0x10bc138825f1452 0x38c27d81ef086a 0x1a1c33a8685135a))) (q (q (w 0x44c0c986891342 0x306354807d0662 0xec40ba86290405 0x178c38784450afe) (w 0x1a144d680c11b52 0x44c27d819303de 0xcc4354843500fa 0xcbc50d853106da)) (q (w 0x70407b81ad061e 0x97c1c481bf0372 0xeb40cb89eb01c6 0x3de239843e8183) (w 0x30414982bd061d 0x2242060c0e313d6 0x38e1c983950cca 0x16841d283e30eb1)))) (q (q (q (w 0x9c40c2855282eb 0xe240df8346830b 0x330c0cc419784be 0x6b43f942038ffa) (w 0x3060608038861f 0x197a1b6c1e9085d 0x89c52643a5857a 0x47401c89eb0372)) (q (w 0x6fc14a43ad8182 0x27ac060811d0072 0x8bc1148b1487c7 0xe415883ad07c6) (w 0xf7a117c0c1023a 0x1c403f870f08e6 0xe415889eb04be 0x26ca1d6c0c1023a))) (q (q (w 0xefc50885a11722 0x345c239822f06da 0x6240dc870f1b52 0x30408e80390562) (w 0x17242a6436d93d6 0x6240dc8da906da 0xe415889eb08e6 0x79c38780c1023a)) (q (w 0x1c0c135819686db 0x1c3c6d4836d032f 0x30408e80390562 0x27ac0dc8189045e) (w 0xac40cb89ea84d7 0x8bc060811d0072 0xc6c19c8526832f 0xdc21b6c28b03de)))))) (q (q (q (q (q (w 0xeb40dc81950296 0x27ac01881c10a62 0x8c41b641958662 0xd941b985c5032a) (w 0x30408e80390562 0x1a144f181b903da 0xeb40c98687134a 0x27ac01881c10a62)) (q (w 0x8320cac26b0662 0x282c1b385ad0a9e 0xa3c60582310162 0xcbc18d81ef0516) (w 0x65c0f3819513be 0x47401c82b10b66 0x29bc0c4822f0182 0x64c34389a50d0a))) (q (q (w 0xc40e08531075a 0x9ac212833113d6 0xd9c39a851e832b 0xeb40c986891342) (w 0xac40ca85e3088a 0x14c4060811d0072 0xcc44f580310382 0xcd44f581bf04d6)) (q (w 0x109405a403993d6 0x19840c880711732 0x20340048145020a 0x2d601c856d02d2) (w 0x2d605a8b0111fd 0x30605586051a55 0x23dc05a8bdf0515 0x29b45f480ab0e26)))) (q (q (q (w 0x2e9c35387ea832b 0xa1446a81050cc2 0x1c4056880d032a 0x65601c8b2114da) (w 0x31341538ac50a81 0xb745dc80f105b6 0x65e00780091166 0x6540cb899306c5)) (q (w 0x30438940b5816a 0xe401e81608183 0x11042ee8c00807b 0x33c401e83c30b02) (w 0x18a42ac80c1014a 0x235201ec195016a 0x2d601c89051346 0x10ca060c1b70fd5))) (q (q (w 0x29ac2d588350c5a 0x65601c83f507fa 0xed435e876d0265 0x16c411d8a3d0d3e) (w 0xe4191872107ea 0x238c222871e832f 0x14bc54280b509fa 0x122c0cb804d0092)) (q (w 0x16e42dd8195091a 0x5ec2d589090b66 0xff42d8870114d6 0x154446a83f5020a) (w 0x23fc3148059120a 0x9c41a488f51162 0x7b601c803d118a 0x2d41d383cf1655))))) (q (q (q (q (w 0x23d445880010092 0x1e82000c8d507ea 0xe9c22880711726 0x1a7c35e83b30266) (w 0x2424000823b147a 0x23d445881350b72 0x95408286f304e2 0x29ac62883f50b56)) (q (w 0x4d601c88d507fa 0x31bc1bd83791899 0x8be01c83650c6e 0x14f4135c4450169) (w 0x24242d986d30bc6 0x1d8c47b866d0c6a 0xe9a142c039041e 0x1a7c03d86bd0766))) (q (q (w 0x1974000823b147a 0x6dc3d082850c62 0x31bc281850911c6 0x1bcc13888f51162) (w 0x93446a83f5020a 0xe42b68205189a 0x178c038826a8003 0x24242d986d3172a)) (q (w 0x31340008b3308ba 0x814107876311ee 0x103448440018072 0x2a8409d407b8b6a) (w 0x238c0d9806b0346 0x13f46378503030e 0xbfc389807b08ba 0xd8c00082d505b6)))) (q (q (q (w 0x83409a85eb045e 0x22cc47b8559040a 0x17a401e88c50692 0x1234244820f0ec6) (w 0x7b42b688d50916 0x29c09040018072 0x111422b89b680d7 0x241446a80b50cba)) (q (w 0xa0c11888c50072 0x26c3d080ad00e2 0x238c0d18c6e80f7 0x405a883508aa) (w 0x1ec314805911aa 0x2314035890500e2 0xe404d87a1015a 0x25c04987128003))) (q (q (w 0x1ee0d9803080d7 0x20d447f84a90d69 0x1642ac848b0c92 0x274c03d88750c52) (w 0x9c3f581590c96 0xe9c5d38b070762 0x112c4d0866111c6 0x13ac300845108aa)) (q (w 0x22c405a83fd020a 0x23541fa883d11ea 0x20340388039120a 0x4c203dc8c50002) (w 0x2644e98835093a 0x64401381590c96 0x111c4d08661074e 0xff408283ab089a))))))) (q (q (q (q (q (q (w 0x23d44588071016a 0xfd4000880d107a 0x33c462890511aa 0xe403d87a100d6) (w 0x19845d380c080d7 0x238c3d088d5020a 0x1c403d806b0072 0x1faa035c001101a)) (q (w 0x163407f86e50d4a 0x1224250890901e6 0x16242fb85f30bce 0x10dc2bb8571062a) (w 0x23d445880710762 0x2940558713107a 0x1ee08987c7021a 0x264423484950995))) (q (q (w 0x1ec21d85b51212 0x1f1c1b0828311ee 0x1c845af88750226 0x41433083230e9a) (w 0x16b420385b307de 0x15442d883fd14d6 0x291c47f88b300b2 0x203405280ab0e26)) (q (w 0x18a42ac82870002 0x1ac01e8231120a 0x1ac01e835d0072 0x1c4000880d0756) (w 0x23c25540018072 0x1b64444406b8072 0x151a03dc88710f6 0x16f422e40938072)))) (q (q (q (w 0x208204bc0390a12 0x301c406409b825a 0x30616c8058816b 0x1562067c60300b1) (w 0x17f402c40f38bd2 0x4862f482e481ff 0xd42096c5e90931 0xe412041318072)) (q (w 0x4ee01c8626826b 0x1620d1c0390c41 0x125c02c41b78926 0x8ee01c85d4845f) (w 0x18e2120c0390c65 0xe42e9424d8072 0xa1601c863484d7 0x18aa153c03906bd))) (q (q (w 0x17a430b42d58bd2 0xb7601c83aa85b3 0x2b32172c0391469 0x17a459b42ff8072) (w 0x83e01c820e8663 0xc8a19ac03907d5 0xe41f943238072 0x41601c810486a3)) (q (w 0x20d21afc03907f9 0xe420a43678072 0xdc601c841e86db 0x108a17ac03905e9) (w 0xe44d143798072 0xeae01c843086f7 0x47a1d6c0390865 0x17a4636411f8072))))) (q (q (q (q (w 0xcee2f4833a8767 0x129a1dfc0390949 0xe425d43cf8072 0xfae01c8d4887c7) (w 0x24b21f9c0390989 0xe426c43fd8072 0x105601c84e0880f 0x13d220fc03909d5)) (q (w 0x17a416744238072 0x10be2f484bc859f 0x49a218c0390a41 0xe407a41278bd2) (w 0x10ce01c8b8081eb 0x14ca16fc5e905bd 0x17a402944358072 0x8662f4821880a7))) (q (q (w 0x152032c5e900c9 0x17a45a340558072 0xcae01c832a886f 0xd02136c03904d9) (w 0xe42bc43418bd2 0x112e01c862e8877 0x1042228c0390c75 0xe429c44118072)) (q (w 0x117601c85b088af 0xf52237c0390cb9 0xe40c643d58072 0x11e62f48aa8831b) (w 0x11ee01c85e90c8d 0xc8223ec0390c79 0xe419243218bd2 0x124e01c85d8864b)))) (q (q (q (w 0x89224bc0391665 0xe437842258072 0x127e01c87308933 0x1c32252c03909b9) (w 0xe439e44a78072 0x1b601c806c8953 0x1c42201c0390805 0xe42e644ab8072)) (q (w 0xaee15d80588963 0x19ea205c40b00b1 0xe435044b58bd2 0x10e601c84388977) (w 0x16225ec0390c01 0xe417040598232 0x4ce01c81328233 0x9ba10fc039043d))) (q (q (w 0xe4022426f8072 0x116056849a8073 0x21fc5358c7505e5 0xdc4193836706be) (w 0x22dc46e8109195e 0x1552170c8c711be 0x4b21b8c1290012 0x29c1b8412d890a)) (q (w 0xdc61fa8418814f 0x5ba20cc1e1143d 0x6b40d38a13005e 0x32bc3aa44858342) (w 0xd7c535832511ba 0x27740b08c12864b 0x13160538bbd015a 0x97c2628a130649)))))) (q (q (q (q (q (w 0xbcc0d381a1090a 0x47c17087dc864b 0x10bc37782e19426 0x6a417980f3064a) (w 0xc960d684850342 0x6a437781a105c1 0x83c3b142e1835a 0x142c3088104890b)) (q (w 0x276407c8145098b 0x5ac08588210e2e 0x29e1928169014e 0xd4a07ccb231029) (w 0x544285836b077e 0x42c03189d0864b 0x34a2031c0ad1522 0x11bc431410b80be))) (q (q (w 0xd7c2a88cec86a7 0x132645e88bf077f 0x29ac2378cad0b59 0x8c42d984cb86be) (w 0x302c5d18ace89b3 0x1376003825f0562 0x16cc11884d90991 0x1534269822489b3)) (q (w 0x1ae446e81b30402 0x233c303833f0a06 0x80612f886f120a 0x106c26c85c90b66) (w 0x21ba270c2651452 0x56c20884e784be 0x6843f244eb900e 0x3154437841102a2)))) (q (q (q (w 0x221c02f88cf09d6 0x13642708249048a 0x319202fc2650462 0x1c14032828f0bb6) (w 0x91402d80f30416 0x1abc19a406584ca 0x28a420d82008417 0x9942d982d50b92)) (q (w 0xb561978c568403 0x160a1a7ca77069e 0xb2c1a744118cce 0x94c16a8284869f) (w 0xd3c639887505ab 0x1b2433189270ec6 0xd3e19a8323041e 0x181c493876305a9))) (q (q (w 0xd3c4468323041e 0x16242ed8c0b03de 0x16cc2e380650822 0x91402f80f30462) (w 0x11bc43e406584ca 0x176c2c142d590f6 0x4040c3434f985a 0x2314293880c8203)) (q (w 0x15340d684d301ea 0x42c0668431195e 0xcbc1a183030056 0x267c53585af0712) (w 0x2cc082835f0e02 0x160c2c4859f0bb6 0x8c42d982110196 0x1c100805f01e6))))) (q (q (q (q (w 0x90c1ac805b00ae 0x171c514841b0b92 0xae12f826500ca 0x235202bc60704a5) (w 0x15c462805b88de 0xe241978323124e 0x162410082310b66 0x3cc12384110bb6)) (q (w 0x9241ac85c700be 0x221a015c2650056 0x11bc3ec405785aa 0x19628586b900bf) (w 0x3362168d5706b5 0x1d8c219805f0fc9 0x33c24480cd0df2 0xa540328c0b0af6))) (q (q (w 0x15c26e82b10d56 0xc142e382310b66 0x42c17d8a290752 0xc0412485c90606) (w 0x99412282270166 0x284a02bc02b05e6 0x1d8c020824d035a 0x1f6c1b5820f082a)) (q (w 0xc0c085805710fa 0x16cc11380b30602 0x9242e482450462 0x15e01582f304ca) (w 0x2cc50580c117d9 0x9242b4806700b2 0x9942e382f3048a 0xc6c2698b1e80b3)))) (q (q (q (w 0x16240f78c270276 0x153c26e8411069e 0x1d4c3648a6b0b5a 0x2194107833506be) (w 0x92411885b3119e 0xbcc13285c7048a 0x17e015805700b2 0xc6a032c35310dd)) (q (w 0x1b242698065163e 0x7bc61383350276 0x16cc2c485db1816 0x9242e382450462) (w 0x15c02c826505e6 0x15e3a9805f0056 0x91402b82b1159d 0xac13285c705e6))) (q (q (w 0x11bc0814057841e 0x1ae4066405f85aa 0x33c244805f110e 0x15ec206830706fa) (w 0x2b3c3478ba30166 0x91411885b31816 0x99412480070b8e 0x1c0419a866306ca)) (q (w 0xac401582f3020a 0x9942e3824513be 0x15c197805905e6 0x10420a405f8056) (w 0x277c0d381b106ca 0x21f443283390f6e 0x15c197805900be 0x171c17982450462))))))))) (q (q (q (q (q (q (q (q (w 0x2412015c2650056 0x16cc01588c500b6 0x2c2c0ba402b8462 0x9241ac839f0ad2) (w 0x105c21f8283159e 0x28a42348c91048e 0x3cc2fd82650056 0x3244124824705e6)) (q (w 0xac1328a2908d2 0x221c1d588848057 0x99401585c68083 0x15e0df80308057) (w 0x289a02cc58b1845 0x359c42e405b80e2 0x21ea02fc887110a 0x196444887f070e))) (q (q (w 0xbe2033c2cb0925 0x165428c85170dba 0x2ce111849705e2 0x21c41588a51159d) (w 0x204c434886f0166 0x68c2c4832f10be 0xee410787530ec6 0x21d43e884d318e6)) (q (w 0x30626983288167 0x115c43240cd8fa2 0x7040d687f30f52 0x2cc3e880cd10ce) (w 0x1d2c118845c8167 0xf141f78b9910de 0x1ea424d8413087e 0xf042d2810d00e2)))) (q (q (q (w 0x6b435687f310c6 0x41433081c10a96 0x1f44430886b1542 0x219a059c0b310ba) (w 0x6e43e880b30182 0x7bc105827c8167 0x33603882dc8183 0xfca081c68d0669)) (q (w 0x8fc2a0410b80fa 0x9418b417583c2 0x12643f940258632 0xde2100c85d10ca) (w 0x1084433420b888a 0x84626988650166 0x238a111c9a9054d 0x121454342458ede))) (q (q (w 0x9362da83be848f 0xb562b485671331 0x1ef217cc4211195 0xbe447b84df0362) (w 0x83c3b183250fc2 0x198c441835113c6 0xbe647588cb066a 0x159c2ef84450069)) (q (w 0xc9a180c8cb0ad2 0x140c18088ef0676 0xbe417988cb11d6 0xbe60f581e903ca) (w 0xbf2085c29d0215 0x83c3b188cb064a 0xd444f183350cc6 0xbf2180c2f911b2))))) (q (q (q (q (w 0xbe446c833f0a16 0xc0444182f311ee 0xb5447785b51196 0xb5647582f911b2) (w 0x6fc53f803105b9 0x7a40f281eb035a 0xbe446c825f10d6 0x6b40e085c285fb)) (q (w 0x7a40f281eb05fa 0xb5445d82f911b2 0x524238899083cb 0x56c1f2414983ca) (w 0xc841fb82ba83d3 0x7a401f41eb8ada 0xaee038844283d3 0x34ec15342d585ba))) (q (q (w 0x33422042f98f26 0x1c416e82b8819b 0x1b7c01685fe85fb 0x1f22180c4c701d6) (w 0xfbc1ad85050362 0x1c043fe84890886 0x4bc3ff84c7020a 0x3ac12f8301000e)) (q (w 0x47464683f2860b 0xc1403880a5012a 0x1fcc40280eb0602 0x1874406409584be) (w 0x4740fc8d670636 0x2acc1f784430572 0x201c24489f9075a 0x1c8419a86c90ffa)))) (q (q (q (w 0x257436f43018646 0xc040db814910a6 0xe5c0868805012a 0x1fcc26384c301d6) (w 0x2560f287ff04be 0x264175834d0e45 0xd6c18d831d01ba 0x117438086c906fe)) (q (w 0x2de42a78105066a 0x7bc1f783cd07d2 0x12240f58a91040e 0x1ff43ff87f71002) (w 0x3761cb81b70ada 0x24a060c0c10239 0x323406085850b12 0x37403882b9023a))) (q (q (w 0x6dc429846b1012 0x97c3f980eb021a 0x130c0768445100e 0x7941cb8095098e) (w 0x111426d88068183 0x3742a18cf081bb 0x16245a582b90d82 0x291c2c081e30066)) (q (w 0x25407680c101e6 0x130c12f80eb072e 0x1b045cc4095898e 0x25408682d48183) (w 0x131c19883a907fe 0x111444f40dd8986 0x4bc0d88a1308a2 0xcc41d480dd000e)))))) (q (q (q (q (q (w 0x130c12f80eb021a 0xbcc06ec095098e 0x33608680cc81db 0x1c406880c10239) (w 0x1c08282dd0cc2 0xfa407f8b788183 0x3042b680a5040e 0x7940db839708d6)) (q (w 0x47408180d0814b 0x3b4066846b014a 0x3740db8095021a 0x79412f8397098e) (w 0xb7403885fe814b 0x29404a84c7021a 0x3ac08682fc812b 0xffa052c4c70bfe))) (q (q (w 0x7ca060c43d0ebe 0x2ba060c0c108ce 0x304016812f037a 0x130c12f80eb014a) (w 0x4aa016c095098e 0x3ac12f802d000e 0xb60d68007812a 0x25654785250a51)) (q (w 0x21943e8850502fd 0x29643388710f12 0x1c04509835b02dd 0xb424481a1020a) (w 0x1c08d800707de 0x131c0cd8442805b 0x252003c007005a 0x7e41d5402d88ca)))) (q (q (q (w 0x25640a86e10e2e 0xeba060c2b71911 0x7940b840cd83ca 0x3ae0f283e681bb) (w 0x244a00ac1e50029 0x7945c240ed83ca 0x40e0f2849a81ff 0x130205bc1e5016d)) (q (w 0x794429411b83ca 0x5260f286128257 0x317a0b7c1e517bd 0x794652417183ca) (w 0x6de0f289908337 0x33f2005c1e50015 0x7941c241bd83ca 0x1160f2804483d7))) (q (q (w 0x1f740f2c325118d 0x1d8c33181a103e7 0x41410783350e02 0x21fa103c87f11ba) (w 0x198c3b180a703ca 0x41419a820f0e02 0xade46e81a10fba 0x1a3c017c02f118d)) (q (w 0xae61588d5f1416 0x357c15c82610a89 0x9864ef825f0562 0x26b44f189cd03c9) (w 0x79603885a50d0a 0x1a4133887f0fba 0xadc3ff88dd18d6 0x794146406993be))))) (q (q (q (q (w 0x794118841483cb 0x21fc1be87dd0296 0x237442181eb197e 0xd9415882b70ffe) (w 0x1a6034826113be 0x7bc109815b118d 0x1aac3dc81131736 0xadc3ff8867197e)) (q (w 0x10641c1832f04be 0xbc43f80690562 0x284c25b806c83cb 0x5043ee814b118e) (w 0x79450d81b1027a 0xadc3ff802f10fe 0x282a017c06904be 0x89c427854104ca))) (q (q (w 0xbc03482b104be 0x52e20c8a0a827b 0x1a4017813d02ea 0x3402017c25f0562) (w 0x238c19189270802 0xcbc46d802f11be 0xddc509824680d3 0xbc46f838906ca)) (q (w 0x238a034c06911ba 0x1cec46d8109101e 0x1a414988df041e 0x17441b64069805e) (w 0x12e40da84ef0dde 0xdbc12b87dd0a36 0x1a6c01282c503b2 0x225c41384050dba)))) (q (q (q (w 0x15b43ff827111ae 0x97c4338323134a 0x564518402591be 0x231c08b8115058a) (w 0x1c418d83170322 0x944145828d03de 0x9455d85af0462 0x134c1ed84a30b2e)) (q (w 0xcfc17883b904a6 0x41433087ff0c0e 0x29bc19189a5124e 0x237c12f886706a2) (w 0x964718389065e 0x941b282f111c5 0x1a446f82b711ba 0x96179802f0212))) (q (q (w 0x12e4377858918f1 0x9414982af04d6 0x237446f820f0e76 0x96017810900d2) (w 0xbe43f8435118d 0x44c3dc81b103e5 0x1c043318763005e 0x219c0828335041e)) (q (w 0x1ffc43f88dd04be 0x4e2012c2b7004a 0xbe20481370ea2 0x1a61c78391171d) (w 0x1d3411b887705e6 0xe441c6832308ba 0x6fc5098240827b 0x178414a81b10b66))))))) (q (q (q (q (q (q (w 0x1d8c19782530b12 0xac40b889df0ea6 0x181c03488450e92 0x22c41798843027a) (w 0x47411b845c80d3 0x4f643b8391071a 0x1e5898007096d 0xe3408681e91125)) (q (w 0x224a0b8c7f7071e 0x5c408180710c2a 0x5c61c7838d0fee 0x5c4022812300c5) (w 0x116158896f10ee 0x1bcc1188bf1074d 0x114447810508ba 0xe2c034813d0562))) (q (q (w 0x1a022c391071a 0x114452406389a6 0x15dc4a7835e808b 0xac42f0406983f2) (w 0x15c42d585890b66 0xc8c1af872114d6 0x22941c8838d0716 0x211209ec0451142)) (q (w 0x114450813d00d2 0x2aea022c3910716 0xe34452835f14d6 0x11602288a90722) (w 0x116022825f10bd 0x1a600380ed1365 0xf0c00384e301d5 0x2140ac819081d7)))) (q (q (q (w 0x1140878c7e81db 0x1ffc089836c821f 0xce4406413d8f72 0x1ac0268cf282e3) (w 0x34bc0c741e5808a 0xc620f4c0450326 0x28f42578117043a 0x13cc22e85ab04aa)) (q (w 0xd4453785510bda 0x5641918721134a 0x68a0f9c04502aa 0x84e2c8857107a2) (w 0x11340768cf30131 0x4141bc80c50cc2 0xf44099421d808a 0x89e02285370132))) (q (q (w 0x1bcc25584ef0a25 0x27140c74241820a 0x6ec37742518632 0x99612f887084c3) (w 0x4d2135c5511201 0x30c2ad428b92d2 0x1f9c46888df0516 0x83c08287090e02)) (q (w 0x30e0d081ad0246 0x67400780090aad 0x2224053812302d2 0x46448042b78186) (w 0x134c25b88fb0616 0x1c2415b81a10516 0x48c46f830d041e 0x30c44480a7023a))))) (q (q (q (q (w 0xdb2061c1ad04ca 0x30c40481b91a7e 0x994061880900ae 0x1a0c38481d28233) (w 0x1145194265831e 0xae60228650856f 0x1952002c0450009 0x11432b42d5808a)) (q (w 0xc06022839a85fb 0x1b92182c04513a5 0x1143484307808a 0xc9e022864a8643) (w 0xbd2198c0450c9d 0x1145c642f5808a 0xd360228b8a8677 0x338a1a7c0451479))) (q (q (w 0x1146724353808a 0xdbe0228d1486b7 0xea1bec04519e5 0x114287403b808a) (w 0x576022815c8707 0x34a12dc04504b5 0x11435240d3808a 0xe2e0228448870b)) (q (w 0x2f0a1c6c04507a9 0x11424f438f808a 0xe6e02284028723 0x2821d6c0450961) (w 0x11413740a1808a 0x65e022819684df 0x135a04cc0450131 0x11410f43af808a)))) (q (q (q (w 0xbe022802e843f 0x1ce2022c1770c81 0x97c06341778312 0xf0612f86ac818f) (w 0x2b12021c5cb0085 0x12e21e6c00708f2 0x78410a43d5888a 0xf9620c8a4c83c3)) (q (w 0x1ffc1f3c44f0f91 0x9ec1d5879887d3 0x19c3c543f78f36 0x64431287a90f36) (w 0x100608e81050cc2 0x1f4442e836b0829 0xc9c1824403996a 0xc6417282cd080b))) (q (q (w 0x104605580fe85cb 0xf6400d850101a5 0x4e409b81350262 0x11c3638677133e) (w 0x44c27c831904a2 0x6c0ac802e81a7 0x63c4cb81350262 0x19dc330899f0272)) (q (w 0x17b417f401b8226 0xc0416981590a02 0x19bc33886b7064e 0x7406a84ad01fa) (w 0xbbc09c813707ba 0xf5c172825a803b 0x4c40ac80210a02 0x1c540c78997026a)))))) (q (q (q (q (q (w 0x7433986790d06 0x28dc09d831b05de 0x34c00d875b0d8e 0x194a00dc4df0226) (w 0x1864067401d864e 0x75412481e705c6 0xbe0e883a1072e 0xc74067c10d13b5)) (q (w 0xb2c19189a501a7 0xe4c2c381ef1032 0x218206ac1d503a2 0x74406a80fd84be) (w 0xbc324824a81ab 0x7441c981d501aa 0x35607188aa805f 0x11744d285ef01a5))) (q (q (w 0xfd417983670646 0x7bc14386ff1042 0x8c406585870e2e 0xbc0e8839303aa) (w 0x20a4281825f102a 0x13a409740d3904a 0x4be4ed80e39962 0x4c60c481d104be)) (q (w 0x29c06540d381a6 0xe4c0ea80d30ff2 0xbe12f802f03a2 0x34e38b81dd1049) (w 0x1bfc038805501f9 0x4dc0698820826f 0x744118835f14d6 0x34e01786e1023a)))) (q (q (q (w 0x34e06982f30495 0x2ef436f80cf05b9 0xaec0e880d31122 0x7441ca83931122) (w 0x624186812e819f 0xeb40d787b2825f 0x358c25e870705fa 0x1b5c0e2871707ea)) (q (w 0x33c0e881050e02 0x1e340988829104a 0x33c03f808b010a 0x784521413183a2) (w 0x29c06941378492 0xbc09b80d28273 0x1fe40388c4f0272 0x1e32098c1d10262))) (q (q (w 0x4143798513036a 0x29c36f852d0e0e 0x1c5c09880cf07ea 0x4e641280d303a2) (w 0x2742898bcb0ff1 0x1c5c09b850307ea 0x1c04379813104be 0x209409c8819020a)) (q (w 0xbc06781d101a6 0xbc0d68898805f 0x4bc36f409d83a2 0x226412f8815013a) (w 0xbf2017c1d1005e 0xb741b6808b02aa 0x204c43483ad021e 0x276082866101da))))) (q (q (q (q (w 0x8c1e883270131 0x55427783a30702 0x140c19f40cf81da 0xc1426a80c481a7) (w 0x87426a8304821f 0x41433080ed06fa 0x11b42858368825f 0xe7c05e8cb08263)) (q (w 0x4de1b781d8817b 0x1f9a09cc3310dcd 0x32ac19a413b86d2 0x13420c7c8dd10fe) (w 0x4720d7c4cf08f2 0x27c08e41c58512 0x786159811c83a3 0x79e267811b09a1))) (q (q (w 0x92e1b68b4d0655 0x6c43f2814d0a0a 0x35840624251919e 0xa1c2698250850f) (w 0xd32128c1a7100e 0x169c07a42878116 0xa2619c80f586f2 0x44c00d815b04c9)) (q (w 0x23a441981a1100e 0x137c12f886f0672 0x1f9412887c1120a 0x1414062401b919e) (w 0x6c48284df119e 0xdb200dc2510f82 0x8c1d5425182aa 0x13c22e42658042)))) (q (q (q (w 0x8fc08e42b3809a 0xaee2158aba847f 0x632169c92b118d 0x1a64198808502ae) (w 0x327418e833703fe 0x63619a86c90596 0x5d207ac29301e9 0x71c13f41758552)) (q (w 0xbf41c541ff8392 0xb8e1f588f48553 0x21743e8838d10c9 0xd5a172c8691026) (w 0x219a177c11f084e 0x1bec09742e585ca 0x10ec440888d10ba 0xbba097c105133e))) (q (q (w 0x41433081910a06 0xc0626983bc85ff 0xd9a097c12f10fd 0x2234443852b058e) (w 0x10ec28181d31102 0x556169815b02aa 0x74e168836f0d75 0x74a0e7c1cf148d)) (q (w 0x1a163c2ed01b2 0x144415342d18422 0x1bcc1804305888e 0xcd408283790d1a) (w 0x1584516430188aa 0x13541c843198abe 0xc1e18286fb060e 0xdb21b4c1170325)))))))) (q (q (q (q (q (q (w 0xbf2143c2dd050e 0xdbe1438117022a 0x1322036c06d118d 0x2140c8438b8996) (w 0x1c040ad82fe871b 0x33c4f742ff820a 0x4ac220439188a6 0x1c0428282ee873f)) (q (w 0x49407b42ef820a 0x92a07bc47304f2 0xe8e281842109a6 0xfea1dec72d10f5) (w 0xc841e883db0e6e 0x22c1b443218d46 0x12f407683268117 0xfd43308227076a))) (q (q (w 0x4141bc8133023e 0x221443d83bd110e 0x178a099c881102e 0x124455942278056) (w 0x22c00286f70842 0xfd433084bd01da 0x21ec42e8887020a 0x11fc4194369902e)) (q (w 0x50a0e4c1c9039a 0x41433081b900ae 0x218c1e0885c839b 0x97c0828661039a) (w 0x22fc19287d8839b 0x50c0da87908783 0x1c24183403f807e 0x2324411820f050e)))) (q (q (q (w 0x235446388b5086a 0x5520a1c1cd086a 0x21ec107836d0e12 0x50e0e6814310fa) (w 0x57c0aac0250239 0xdbc1a6838c82bf 0x235441188c9060e 0x1984107870905fe)) (q (w 0x6240af8287820a 0x57e0828661022e 0x22d445b829f0745 0x50c0e6818902be) (w 0x21f4097887a82bf 0x97c0a1815f102e 0x6ec14c4143839a 0x217404e84990f5a))) (q (q (w 0x276433886510c6 0x50e0e6825f0286 0x1eba0afc1b10fb1 0x840c642ff8376) (w 0x24bc14f81531046 0xdb421a8183063a 0x414330818905ba 0x861658323134a)) (q (w 0x347c08e82870049 0x54e08b81050cc2 0x56c0a983a3116d 0xc040dd879082a7) (w 0x54c46388b50d66 0x7342b6825f0042 0x26408740218286 0x3b40978251064e))))) (q (q (q (q (w 0x21ec37d843b0116 0x205c446887f10fa 0x1c2433080211102 0x73412f820f020a) (w 0x8412f809c8043 0x6c43594021839a 0x40c038825f0932 0x1184202408b821a)) (q (w 0x21f43c5815909fe 0x45c08a809f0116 0x1224191874d02e6 0xde40628409158a) (w 0x64423181b905a6 0x40c03881050cc2 0x8400384d3021a 0x22c0da80ae8117))) (q (q (w 0x1d4c33082e308c6 0x8641078105001e 0x1c2698189079a 0x84086810300e2) (w 0x22e0ea81ce801f 0x134c220820b05a5 0x1c400383c301d6 0x8404cc2dd06da)) (q (w 0x16c1bc400f801e 0xb4202dc3c305ba 0x3e010825f001e 0x4741e38b970115) (w 0x8bc30a800307de 0x219443780710912 0x4341e18103158a 0x218400780210ada)))) (q (q (q (w 0x2192001c25f10ba 0x97c42e8003086a 0x12cc119811c8007 0x17424c88250822) (w 0x26cc038822f07de 0x11140818ac50036 0x16c1bc8a6f021a 0x1c269800f06a2)) (q (w 0x1264463400f8042 0x40c139807109d2 0x264003810d0226 0xe0108003001e) (w 0x21f40108b65000d 0x1c4231400f8006 0x3c43f80eb0372 0x8400181050cc2))) (q (q (w 0x3e0d881768007 0x27344f189ad0781 0x21c465a847e8043 0x237202dc74b10de) (w 0x239410f401b8036 0x19c68681c703f2 0x8dc02d805d8596 0xcd43578323134a)) (q (w 0x16e00d800304be 0xea033c8e504dd 0x12a201dc29b052e 0x80421a8493058e) (w 0x1cfc43288130312 0x47402d801b04be 0x208c464826e80b7 0x15ca045c15b0cd6)))))) (q (q (q (q (q (w 0x19c01d855f0aba 0xf8c0e583230e42 0xe8c468403b846e 0x20c01d88df00cf) (w 0x124c0c88117062a 0x414330808b06da 0x47400d800300b6 0xebc0d887ac8077)) (q (w 0x6d43c4835500e6 0x10d42038709003e 0x62410782e50402 0x204c434803b004a) (w 0x97c39f886510e2 0x17cc250848e803f 0xfe42d7405b8bee 0x86c08f89ef0696))) (q (q (w 0x1d8c38486ed06b6 0x23241a88a6f041e 0x1dc01f40738b6a 0x1cc1a6811705ba) (w 0x19ac41185b508be 0x6c0ad81571266 0x83c39d803b004a 0xc00f81050cc2)) (q (w 0x1ce1d188cc807f 0xd6c4f7817f0121 0x22e15c82fd0cd2 0x22c02580490b5d) (w 0x16d41d1845f1192 0x29bc107873b0e12 0x414330819106a2 0x9c400d81c90117)))) (q (q (q (w 0xdb408b8115004a 0x9401f807300ce 0x7e001801f0076 0x7f416e802313ed) (w 0xee1918721022e 0x1cfa01fc3a310c9 0x3c359406784be 0x1374124409184be)) (q (w 0xc6c19789df04ce 0x1c4146828f03de 0xac419189a505ba 0x7c0ad80910006) (w 0x1784608884e8123 0x644038828d0056 0xc15881050cc2 0xfa048c01f0122))) (q (q (w 0xfe048806704be 0x1faa048ca1d077d 0xc6c0da81bb0e8e 0x2694038820903de) (w 0xf7a04cc32305ba 0x17204ec477013e 0x1abc19189a5046e 0x233202ec003066a)) (q (w 0x34404fc18b00aa 0x414330823702b6 0x23ca057c11d0006 0xa4c20583b116c2) (w 0xf8c3be81e701fe 0x1e3c086811300e2 0xdb40c883150f32 0x2bc249806b0c4a))))) (q (q (q (q (w 0x1c840828661046e 0x47402e80030646 0x1984008822c80bb 0x8dc0ad809f020a) (w 0x16cc21c40118006 0x27c00884770cbe 0xaf4001823702b6 0x15d41d881e68023)) (q (w 0x8841d188cd116a 0xf8c3588257054a 0x434038808306fa 0xdb40c881cb062a) (w 0x44249806b0952 0x1984390805d0172 0xc2e581050646 0x218a008c11d046e))) (q (q (w 0x19c0358401074a 0x47411b83bf0b66 0x97c001801110da 0x19e008806680bb) (w 0x36417681d30321 0x124c254836d0cc2 0x204c02e8067020a 0x6c01f811d0022)) (q (w 0xc72008c01f04be 0xc8c4d282dd1866 0xfe00882d2803f 0x198431281bb0f25) (w 0x94082813d023a 0x4412f88670312 0xf441c14011807e 0x1944f7815d0732)))) (q (w 0x220443d8133077a 0x1bcc107870910fe 0xbf40c58889020a 0xacc42e8115022e) (w 0xfe40b888709ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102816082419832),(1,15503671327),(2,1805962143481282566),(3,15503917263),(5,98967590600871),(7,102264849293339),(8,123157785042975),(10,98967590600851),(12,107212048482320),(13,1835114),(14,247603725516224686323537100806),(15,6494042074120477466646),(16,15385512384765018882107),(18,15033819232),(21,1941675),(22,4169446099150908555281),(23,94018043199622),(24,1013393482733314071),(26,6510305360),(28,12987210468605815431256),(29,4464621029224144429063),(30,932347938948333688),(31,326709292092749579992111104093855236186135),(32,8486340006663701348390),(33,111226488611836796655640624),(34,102256661995547),(41,9597673587),(42,463901001343385614),(43,123698749366295),(44,108203325485551235583762470),(45,111838108831314865574789138),(47,886434588225968631786351575087),(49,15503843417),(50,8855446074959296397370),(52,1040453023850643650),(53,43433863667738),(54,1008919572671856666),(57,1035883995898044442),(61,8855364999164914516016),(69,18777515913334493674669222681838239750),(72,72844274403668141605183530),(73,62129386946608),(74,569507429583138232027809628207),(75,63779258458189),(76,72844237645259390738202646),(77,62265066808017147323080719),(78,8892262988718240293009),(80,143617366974359995321851920390),(82,106394327572149130518200374),(83,12550791327),(84,113810125045895),(89,1013429225384730678),(90,711652310518538270),(91,98968060395688),(94,15101091960),(96,132505111470253),(97,131952066846832),(98,6510313560),(99,10536534032),(101,8523413684433464967302),(102,116561924391106),(103,3724613747799689189566023328769629919654436891),(105,544998784078979163),(106,123708145270862),(110,1013426478418354370),(111,34458075608697675058839579),(113,68009272403253641537011846),(116,932356183070220359),(119,72544072590559982507868294),(121,1859699),(122,8891875632415135694897),(123,1085493969134674062),(124,716152614362857526),(125,131951999426590),(126,1597494),(128,66498779238556251163148428),(130,428),(131,111230030877608350300454959),(132,131956428611680),(133,4169428061659701960721),(136,193520556769309),(140,131956496031856),(141,119311173279886),(142,1425454),(143,6510313552),(144,819754100241612915),(146,1085493967993790664),(147,13651671604907192746034),(149,1085484072456282306),(150,72543851162083700652507251),(152,5755929149781794578492),(153,594280739692506654360572739615),(154,193520556802136),(155,2028369720335754596056372753874959),(156,1472695771055865862),(157,131951865258012),(163,15101026328),(164,121510196502728),(165,1085493966450065580),(170,15033172014),(174,222846737750257574251306500102),(175,113259965956124),(176,8486434621845811880075),(182,86871888846983),(183,6899879516919020281999),(184,711600080897163289),(186,8892366574258851537069),(187,102265050619931),(188,1085493967993823430),(189,109412029935226482185691215),(191,1585329197751697425),(192,1085493965846020205),(194,8523413689381267243055),(199,8264979067332349779982),(200,157232243359758),(201,157232243326990),(202,4243233075995502854223),(203,9774940824157369249809953751065154881345405730826),(204,104579684166843116713918490),(205,98967590625448),(209,1693419988130267224),(215,108861718675571),(219,8892285520462017511618),(222,8302025743848804311234),(226,792727004046802990),(232,113809185431598),(234,124804368777350),(236,14905419600110310195234),(237,873791246241448070),(238,109412029908202684592807978),(239,8892267494516890919078),(240,132503030603822),(241,118760544723082),(242,963141228878316783730038136855),(244,122414291183444772698447894),(245,103916399616168),(246,1035930730377855096),(249,10688513161489111981268767336894274006150851846171),(251,1859771),(255,166029410197518),(257,104579684166878301153353758),(258,1040455770481967273),(259,123157785862240),(262,127008761045127),(263,413),(264,119309226369078),(265,113652235457531251960594505),(266,1035927981128999046),(267,8486511180284925698087),(268,113809520910451),(270,2028481148239097785172451578339351),(273,190771777732688),(274,544999332492271641),(275,132505111232683),(277,8855364983771751915550),(285,1657386792527724592),(286,14905446625006609326090),(287,102815948431406),(288,3579078221298265104398),(290,15033368669),(291,62129588371516),(293,972828103154065434),(294,517976086736068650),(296,50029859618835),(297,1693419988130267192),(301,34456525915544701768908806),(302,124523344187269095199424524),(303,183),(304,1080987069696909393),(305,86444911428943329501315163),(306,517972787932028935),(308,1085493967993798856),(309,1080927140004552803),(310,594280738806936846278479700010),(313,10201333784),(316,132505044328590),(317,8486322008206566809616),(322,208914994790460),(324,72844274430684240670023705),(325,12987588777571517210712),(330,132506721837208),(332,7600878292668978028559),(336,5973368903),(337,14462468055461750177808),(339,193520556802128),(340,2292159898610926774211236304338950),(345,58830448975883),(346,1008893183855820830),(347,264949393471234821048244518918),(349,109411956121223640170160143),(351,1080963428250927248),(359,8855473049823051710520),(362,1823976541990764550),(363,45338112846334656269336590),(364,16443146355),(366,2080555022),(367,123708951306355),(368,16107815071),(371,7158178969948368552070),(375,3579078221298399395855),(376,544998784414605372),(377,1532018),(378,7707612789455434058513330266013768),(379,13960339651),(380,1585390223801057296),(382,1841990940500246534),(383,102264312643608),(386,193520556695629),(387,15054128497742993694799),(388,96768433111086),(389,8855473083357954695207),(391,123707272380446),(396,1657386792058101839),(399,1080987069696442410),(400,534985032062125982989581180713570436505676),(401,420),(402,114860719424477891580616733),(404,6510280733),(405,50583642456090),(406,86866720808990),(408,1769933346462318598),(410,432),(413,14942272545964605792262),(414,2028471242300489109506482273075206),(415,66528171884636),(416,113257550340174),(423,17531121683048928624328710),(424,416),(425,1824012831176761416),(427,1558296054712582170),(429,1837523630058872904),(431,424),(435,481935743771099215),(436,510087517951317060035281371167),(438,2080587798),(440,7343088965789655503642497999257626),(444,6510280784),(445,481935193277063182),(446,14351814606019314769930),(447,1558295504352788506),(448,1504246261309063182),(449,15052993577442286829597),(450,123623216840922668260892686),(451,62128917250127),(453,8486430078658799296554),(455,193132550029904561722414415878),(456,3925385819705789055910756245440643864077787163),(461,2332742054721878788405404268511246),(463,8892285520461749043342),(467,1504245711217672206),(469,517972787932479526),(470,15052993577442152669209),(473,1080930438875078768),(475,1468216364308684806),(476,66528171720760),(477,594266230737807716955831320607),(478,8855364999164914704442),(479,517973337956999210),(485,49481848905753),(487,481918149437308975),(490,114906549280816),(495,72845455409661261185933454),(496,86871150166046),(497,26391433527334),(498,1085469776590217372),(499,711654509541720094),(500,1008893188419223582),(502,8892371093803075444872),(504,932356186828316687),(505,463901001410535438),(507,69519949891265580780347408),(510,43433863667734),(511,13691871370),(512,56221766010628594618064922),(513,6863008536317665861658),(515,53332421484570),(517,117108257243250),(518,132503299317935),(521,113813212414094),(527,43432789852177),(528,6510305368),(529,12987588805061992259676),(535,1080990919330226291),(536,1585380328733802593),(537,1711427238203187229),(539,851280397144834163),(549,91282385720947998554710030),(551,6510215197),(555,50029859676174),(558,58830449360938),(559,13577312604388663763017),(566,66528171753532),(567,486447589735653418),(572,119311172780147),(573,8486511143451823439910),(574,63779392602162),(575,62129588420650),(579,1080990369439359072),(583,1522266157712302098),(594,123155906166814),(595,111230030769504917283151920),(597,53332488609809),(602,950359589014364275),(604,62129588273200),(605,53332220174353),(610,481935193209544730),(612,8486430078658799058986),(613,8486020247244350545962),(621,8855148782952561377310),(626,1035930176594927674),(627,868406),(635,1072128615400135867292757213198),(646,100949475383917387656323089),(649,12322861933837510909966),(657,15034196124),(660,1585329197751689233),(663,12765628834750780792858),(669,96768432914478),(671,16174686254),(672,8486322025807343861928),(673,8892371099300633428145),(674,8597218666330316988586),(676,1288072926217814033),(713,13208413748962376736809),(716,13282160193960348811304),(717,13282196226605859799080),(720,128108541313192),(721,1080990919329906854),(735,199017712181283),(762,11142342353119804121105),(764,65978416029795),(767,113812742193290),(770,932336941617201287),(774,1666395090622799925),(781,8855473062466562695215),(786,1288055334031802385),(806,30226244894692669781499910),(809,14315123789751604543522),(813,10551947467966604615705),(816,3514655),(817,3547451),(830,123155906756638),(831,62128917176349),(838,3547423),(853,1085470876437438617),(855,3547439),(857,819738701105192983),(863,684626312023171088),(864,113812742430862),(866,1085494515534741673),(868,3547447),(870,1612416773058781282),(872,927828394523099279),(877,1035951067315855456),(880,1035908187906162790),(881,111230030769529656294776862),(884,123155906273310),(885,1080944184179867760),(887,1080987069696835665),(889,3514703),(890,3187027),(893,1585333595798102089),(894,1711434386572542012),(896,3514715),(901,1711431637323751453),(907,80273610948714),(911,8892393619499001807056),(912,3449191),(914,13651113095330943262770),(919,711647911263723535),(922,12322906976431257542670),(928,7261360160768999016160686343028808),(930,6715263390866586460175),(933,1035927977571672118),(934,3449203),(935,91277847448039477437923375),(939,8855148803294063091727),(947,13577312603838975057999),(951,8053858397),(963,132506722107595),(1046,12322934001327489499150),(1048,1711431636585504828),(1057,16175128745),(1062,927828394320977935),(1111,12617908281),(1167,1035951069798907993),(1169,1080987066072694873),(1190,594245071879327059109264850984),(1191,3481959),(1203,11142297321521979711530),(1210,127008089776263),(1217,13893181590),(1222,13577348635934796931113),(1226,13577348635934730281008),(1231,3514721),(1234,3449143),(1244,3481903),(1245,67705712620638843091812430),(1260,842260551895662682),(1263,132503769120943),(1271,1585329197751697487),(1276,711631969956159518),(1285,1085493965846053032),(1289,15033663581),(1293,101717040799896),(1296,1035927975893524519),(1304,29922832695026112912244742),(1308,86869271273502),(1315,127008761307302),(1320,132503702012077),(1324,87421510336535),(1325,13208332681418425950255),(1333,3481963),(1335,3416427),(1337,8855446057364291846193),(1338,7158129430352400441490),(1353,14094229639),(1359,108862054252691),(1372,12765628834200219279389),(1373,1630365194696540234),(1383,132506721845420),(1405,13208413754460270772294),(1408,127007485812883),(1412,8265096223605025980599),(1425,824246152782233734),(1431,132506722107537),(1437,1630361895557636173),(1438,13318999609771288756258),(1439,14020070494803673833564),(1441,14094483479),(1445,8523413689381267292294),(1448,8560329705972183711912),(1456,1612416766616059942),(1462,132502963200081),(1466,8264857502583775559738),(1468,127558852821199),(1470,819738701575430198),(1481,1085463728873414798),(1484,8486322025257252274310),(1491,1288079523287638030),(1503,108864201736338),(1504,702645111263797276),(1511,109412078534791),(1512,10469777501),(1516,56826413423925238221193367),(1523,7969939295830436675730),(1525,1040455770549117063),(1531,123705661571100),(1544,128104850071694),(1547,8855364996965891448886),(1548,7600878300365559554063),(1553,13208386729564038815782),(1569,86867861291024),(1570,711630868967972894),(1589,102816686661805),(1593,100063410806838),(1612,127005338452137),(1623,1008919573410086987),(1624,1769667),(1630,8264843986837359870045),(1652,8855477611151066710158),(1669,132506722099345),(1675,1085495068646301872),(1678,1010267275345448851108805279782),(1685,932341341542989959),(1689,927794855592730641),(1693,79171347521552),(1694,8265136755452319170704),(1706,127006680727726),(1708,131955220652110),(1715,108203104088588605979025455),(1726,7600896314764337471503),(1739,837753100084912186),(1741,6862837345655286128655),(1748,72846488427326089177825432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577925 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10461183d3076d 0x117202ec887110a 0x7cc27981d7069e 0xc542f985f700b6) (w 0x1b9c01f842500ba 0x45400283310dee 0x221440b8881022e 0xc8c3a6872110ba)) (q (w 0x1644384e50566 0xc84127858f0545 0x220403d824d0ece 0x1bcc107873b110e) (w 0xef443d8889020a 0x27bc20f84a31676 0x21fc43d813300ca 0xd44537820f0e12))) (q (q (w 0x221444384e51112 0xe3a01fc0030022 0x109443e82510a52 0x1416e8265007e) (w 0x221440b84e50566 0x83c384888710fe 0x44444800304be 0x3c3d7400584e2)) (q (w 0x4412f885d0226 0xe1c1c8887c801f 0x1c2440b888110f6 0x4143798661041e) (w 0xec17a403f9112 0x140c22f838f08b2 0x16d429480350842 0x83c3b1873b0e12)))) (q (q (q (w 0xfc212887d04a2 0x1400782dd008e 0x217444288171102 0x221c001887f04be) (w 0x1613880111112 0xdb408b81150115 0x221440b8271000a 0x97c443887f10ba)) (q (w 0x1600888890006 0x45c08a8139076d 0x221c02c888c801f 0x21740fc83230e42) (w 0xee001888504be 0x42c3c5811305fd 0x97c42e8003110a 0x444448005023a))) (q (q (w 0x16e175825a807f 0xc7418d80890106 0xfc02ec36d05ba 0x1408e81f90076) (w 0xc8c4d2885d110a 0x44444800304be 0x15d41d881b6800b 0x178c0668589082e)) (q (w 0xee09589830bca 0x112a01fc36910f9 0x1abc14982bd1b36 0x196001825f066a) (w 0xfc3d7840b0075 0x21fc43c810d0226 0x21740fc83230e42 0x194001888504be))))) (q (q (q (q (w 0x7e402e8011000a 0xc8c4d2885d110a 0x176001825f0022 0xec09581ef03bd) (w 0x44c01f87af0816 0x21744428879021a 0x44191872110fe 0x474158800304be)) (q (w 0xc6a01dc00500ba 0x1e2c0f7807700b6 0x1c40238099051e 0xdb416e801f008a) (w 0x17408e82b10076 0x4419189a510ba 0x100200fc00504be 0x1094685800f02b2))) (q (q (w 0xee12f885d102e 0x8741cd85370e69 0x62401d887b1afa 0x221c43f88171102) (w 0x9c400281050de6 0x7e402083d30b12 0x1c8402f888510ba 0xc00f825f0646)) (q (w 0xacc200403b8022 0x205c2128d0b001e 0x162413884e5110e 0x21740fc804107a6) (w 0xc8c390805f110a 0x12aa01fc00304be 0xbf435882a50706 0x8d40f2822102ba)))) (q (q (q (w 0x1ac02a83f30566 0xec01f887b1afa 0x7e402f804107a6 0x221440b88810312) (w 0xc8c390888710fe 0x7c27280050b96 0x217408a81170006 0x113a01dc25f0022)) (q (w 0xbf201fc1df088a 0xefc2d5838300a2 0x178422285b3023e 0x308c1e985890bca) (w 0x1f4c01f81ef0082 0xec08e82b10362 0x45c08981150f5e 0x217444288171102))) (q (q (w 0xc8c390888710fe 0x1412f835114de 0x44001801f09ca 0x1624685878a8077) (w 0x97c02f8d7d00fa 0x308a01fc0030312 0xa340f782310122 0xfc08e82b1051e)) (q (w 0x7c01d82dd00e2 0xc8c3908887110a 0xe00280030022 0x13412782d50479) (w 0x45c0c5805507e6 0x13c4164005822a 0xa008c0850322 0x97c42e801f80ae)))))) (q (q (q (q (q (w 0xfe19c831a8077 0x47200fc01f06d9 0x6e4001404193be 0x21bc19287d0808b) (w 0x198c3b1803b0d66 0x83c1b6801f0e02 0x5dc12f8105066a 0xe0228003037e)) (q (w 0x22d200fc05706d9 0x18c06240218042 0x1d3c05f80548077 0x14a41854045846e) (w 0x14a4404404784f6 0x47a026c7fd0f02 0x1c92027c22b0dd2 0x14645e88c50c0e))) (q (q (w 0x16e00182070ffd 0x2192010c02110f5 0x134c658405d806a 0x1360da804c80bf) (w 0x247a031c0390515 0x10ca032c4d3000e 0x113a033c5b50a2a 0x22243c587d308ca)) (q (w 0x19c02687c880ef 0x13600187f51012 0x1ee3bf85290fb5 0x1ec107876300cd) (w 0x2342033c105133e 0x1dc03387e7064a 0x1d8c02681a90342 0x83c380899f0cc6)))) (q (q (q (w 0x13600d8105066a 0xb0c164825d1461 0x2ec03c807503e2 0x12e41f1847f079e) (w 0x21fc11b820f031e 0x1e4c3ee810906d6 0x6a40d0811d14e6 0x1ffc43f88df004a)) (q (w 0x96001801b009a 0x4144cf8a130269 0x1f2419287fc809b 0x1c043fa801b0362) (w 0x1d8c19a8663020a 0xc33e8003041e 0xac405683de80cf 0x3d43d0407584be))) (q (q (w 0x8dc02289670d7e 0x11619a86af06f2 0x168203ac0750239 0x2b414a83e504f2) (w 0x365c19440778562 0x60421940798fa6 0xa4c5e083e50a2a 0xcd4357874f008a)) (q (w 0x11603c820f0ec6 0x1143f1891f0651 0x9400d8077023a 0x19c0d081a9034e) (w 0x1dfc1928790808b 0x1e0422a83e880cf 0x129203bc1bb0362 0x145410140798006))))) (q (q (q (q (w 0x11543c081b50f92 0x1fec082870100f2 0x1e602280030fea 0x1f4c43d8455089d) (w 0x12ac010407b8f16 0x198c1a88bd100ce 0x1ec1078763066a 0x684010c1050e02)) (q (w 0x6c02280790352 0x1e9405a8288808b 0xea033c2bd0376 0xee00180450dd2) (w 0x19c05a84bb0f01 0xec3fd8077101a 0x132012c0250006 0x69c022856d00ca))) (q (q (w 0x6c01080250342 0x16c01281a10352 0x1ff41928bf68043 0x1c0400187f5100e) (w 0x1d8c19a8663020a 0x311426d4025841e 0x203440387fb0b16 0x47201dc809100a)) (q (w 0x6b40124045855e 0x75407740258042 0x16e055811c809b 0x472033c28f0239) (w 0xa4408e4077855a 0x1ee121811c80f3 0x472042c2ab0239 0xa0408e408b8506)))) (q (q (q (w 0x2665cc811c8123 0x2d2a04fc2710195 0x29d408e40ab84e2 0x2be0b7811c815b) (w 0x47205acc6b0239 0x304408e40b99726 0x2fe1388b508177 0x472065c40d0239)) (q (w 0x9c415f40d19a56 0x3b6106811c81d7 0x472077c5450239 0x150408e40f58d56) (w 0x40e362811c81ff 0x472087c2050239 0x2fac08e412f83d6 0x4d60b0811c8267))) (q (q (w 0x47209cc1ed0239 0xf408e40018002 0x4f6173811c807b 0x4720a1cce90239) (w 0x29c08e415382ea 0x55e1388a72814f 0x35520accc990239 0x27408e415b84e2)) (q (w 0x47601084e6813b 0x100c222807510e1 0xdac08e844f048e 0x21940a888670a2a) (w 0xc3f981a10fa2 0x1d612f802110ba 0x54428282230a5d 0x1d4431845510ca))))))) (q (q (q (q (q (q (w 0x6a43e88789023a 0x21743f988670342 0x86001825f0042 0xc0108025061d) (w 0x15742f9400384be 0x78404e40218ac6 0x1d61d8809e804b 0x166a04ec26b11f5)) (q (w 0x2d843c3411d967a 0x4ac1cf843f0762 0x17e02f837882a3 0x25320b0c787087d) (w 0x15243cd416f8b76 0xd240014173900e 0x5de179800282eb 0x22f20c0c24d11fd))) (q (q (w 0x62612681838cfe 0x113c22e84270709 0x2304404809d060e 0x624438883711da) (w 0xcd4346820f0e12 0x6060c089088313 0x42646d8109077d 0xc240e882930085)) (q (w 0x62e02c81ef00f2 0xb7406b82b3069d 0x93c0e280710322 0x129c0f780290526) (w 0x162c02c8afb0dc6 0x1a34107873b0aa2 0x5d41af894f066a 0x5ba014c1890306)))) (q (q (q (w 0xb1438580d789aa 0xc1437d81110b26 0x23ec04e81270766 0x1c2401488711182) (w 0xd7c4a7820f0ec6 0x2372014c3230e9a 0xb6c00141098212 0x5be1b980028223)) (q (w 0xa0b5c16b0005 0x58c001416782ce 0x60e1b0800282c7 0xa0b4c1690005) (w 0x594001418d86ee 0x63e1b1800282cb 0xa0dbc3590005 0x1ec00141c5847e))) (q (q (w 0x71e1ba800280f7 0xa0e4c35d0005 0x5d45ba41cb93b2 0x73e5df8002839b) (w 0xa0e8cbd90005 0x2d400140af815e 0x5760ba815c816b 0xa0e9ca510005)) (q (w 0x4d4001412f825e 0x2860ba80a0826b 0xa0a3c1470005 0x400141398272) (w 0x65e0ba81968003 0xa01ec03d0005 0x54c001413d827a 0x29e053800282a7))))) (q (q (q (q (w 0x12001c1f70005 0x1d2c2fb400582ea 0x36608a80d901b6 0x36e3a58c730be1) (w 0x23fa0bac53f1415 0x11e454941d58bf2 0x14c033803703c6 0x93403241d78012)) (q (w 0x78669d8b3e83bf 0x7961a183450335 0x7940efc1df1245 0x8c40c0832f059e) (w 0x78401688cc83cb 0x116c06b402d8086 0x108401a81f50426 0x1e7404e83bf0756))) (q (q (w 0x23ec46888710766 0x17fc17483b1005a 0x114042808b0336 0x6040f283890526) (w 0x1d8c3a9873b0036 0x7141af894f041e 0xb6118810900f6 0xd646685b501a5)) (q (w 0xb2021c24d10d9 0x16d4265402d836e 0xc8c3a6812700a2 0x6c40da8430810b) (w 0x6240f2c13b01af 0x6c0c0820f0e12 0xb6118802d0212 0x63a01ac18b0069)))) (q (q (q (w 0x49c41882c106ca 0x55401a88d10766 0x1d8c39d81390036 0x1d341af894f041e) (w 0xa40f241898646 0x4e4014c20f0e12 0xb40c4801b02aa 0x6261e285fe805b)) (q (w 0x1720c5c3191171 0xb40bb405d982e 0x19320f2c183005b 0x15dc2108117093a) (w 0x101c10985f1062a 0xecc093809d06da 0x23ec40488d110e2 0x51400d803511da))) (q (q (w 0x1d4c39d803d084a 0x1d341af894f041e 0x5dc01681e50646 0xdc402c88d0806b) (w 0x35640428073062a 0x60402e838b06da 0xb40a2801b009e 0x29ac4a781050e02)) (q (w 0xb6118803506be 0x23ec46881dd1181 0x23143b789ee809f 0x1c2400d80291212) (w 0x5dc01a802d041e 0x16fc067402982aa 0x1a34229838713de 0x1bcc1078709066a)))))) (q (q (q (q (q (w 0x62c1af8a6b020a 0x1322016c20f0e76 0x2f4437e40359ab2 0x2ec1b2818d0002) (w 0x5d40a58acf0082 0x54c10787630a7e 0x54c0778ace8003 0x5dc00080288083)) (q (w 0x1102000c25f02aa 0x1544014c1610d9a 0x6053800080bb 0x1ce02d83c50d81) (w 0x15c32d83cb0635 0x64c22b86b2810b 0x201a067c1050cc2 0x10fa077c805049a))) (q (q (w 0x46c06e81bd0292 0x93446740dd892a 0x2cc266411b919a 0xdb406e810d00ae) (w 0x4ec22b814d00e2 0x46408d81b905be 0x46407782310002 0x1cc0008231027a)) (q (w 0x3dc045822680e7 0x1ce000807308e6 0x5cc2a4817b0f31 0x29ac082866100ae) (w 0x6e41dd408b86be 0xd40e0808b0167 0x46408d80ef00e6 0x3760008231027a)))) (q (q (q (w 0x2ea0a4c0310fa1 0x5d40e08acf0162 0x8a403340b18a7e 0x37205dcacf1416) (w 0x1cc03d81c50162 0x46c46840b18002 0x48417d838881bb 0x1ec0eb411b886e)) (q (w 0x5cc045804e8243 0x1140df80b30062 0x29ac08286610242 0x8c406e803506be) (w 0x33c0a4404f8076 0x22e08286610326 0x201c3fd81dd0ff9 0x1c404540b3900a))) (q (q (w 0x14fc0df81b90176 0x29ac058804f0166 0x8c40e2807306be 0x164403404f8002) (w 0x4640dc808b100a 0xc240df81db03de 0x41af894f01fe 0x1ce04c8071026a)) (q (w 0x1b8438b89950dd5 0x2640398293015e 0x1ce09a820f0e76 0x1cc02d860501a1) (w 0x6e4045405b826a 0x1ce04c8071037e 0x1e40198037039d 0xec03980530012))))) (q (q (q (q (w 0x4027813900b6 0xde29f80408067 0x11ba019c04f0066 0x201c3fd87fd01f6) (w 0x1f4455c88628083 0x13e43281b910de 0x21c2019c03302ed 0x2022021c86f0086)) (q (w 0x60c019405381de 0x21bc178887080b7 0x62404c407390ea 0x141c3a0408b826a) (w 0x162c59f80970426 0x28e440487fd13f2 0x6444008805100e 0x1d4c3b18661129e))) (q (q (w 0x1094107810506be 0xdc0458071007a 0xde02d8033028a 0x514000801f009d) (w 0xdc08287010066 0x5b200fc0370076 0x1dc01882150366 0x2e403c853b0532)) (q (w 0x41b6819100e2 0xc60828661028a 0x12438f844506f5 0x12342d98255032e) (w 0x16ac27e840f0916 0x2cc0cc89f906fe 0x201c3fd87fd065a 0x7c0188801100a)))) (q (q (q (w 0x4141af870114d6 0x514000805b006e 0x97c05381770066 0x7e285846c8003) (w 0xc6079842f0001 0x984153403382ee 0x55406b8bd10846 0xde0198105133e)) (q (w 0x7bc04888af0635 0x1b2416e80710286 0x1040278057066a 0x3cc1188037036e) (w 0x401981050e02 0x71c005403382ee 0xc08785a302de 0x2e0008033031e))) (q (q (w 0x35c50940338392 0xde0aa86ef054e 0x84418b808502e1 0x4b409d814717ce) (w 0x11401b81bf0372 0x267c33082c10236 0xee19a86c9020a 0x286c0df81bb006d)) (q (w 0xec0888015016a 0x2c0188105133e 0x56407985a303de 0x2e0bb80330002) (w 0xffc03780690201 0x946d484690256 0xac03d81c50002 0x554509811e802b)))))))) (q (q (q (q (q (q (q (w 0x962228481036a 0x120c69e841d030d 0x152c0f140338386 0x1b44033857d0066) (w 0x4cc09e8015004a 0x1674181802b0bc6 0x4bc567838901ea 0x4421853f0336)) (q (w 0x3cc03d81c50016 0x1f440a684c4802b 0x1fcc437886310ca 0x4081812e804b) (w 0xae00a800b031e 0xfb409580c10199 0x50429186d1097e 0x4fc0df81b10376))) (q (q (w 0x39405b82d9068e 0x32c29d838901e2 0x40c29f811b025e 0xac00a80010016) (w 0x560c1800b82ee 0xda015c0e7153d 0x267c022829900ae 0x59c0264033820a)) (q (w 0x14ea01bc00102ca 0xdb40c880710066 0x198400a800b028a 0x1f22019c031020a) (w 0x1fec26280ed006e 0xc401988070ffa 0x2c0a2800101e6 0x458080ac8063)))) (q (q (q (w 0xc42a1800b002a 0x2cba019c0f30002 0xc24015857d0192 0x1b4400080ad0a76) (w 0x54005853b015a 0xc429f80330062 0x6053825f02ee 0x312005c26311a9)) (q (w 0x424509801b03be 0x8c40dd81c1036a 0x1f40f08756802b 0x6c023818104fe) (w 0x4144cf80530212 0xd7c4dc820f0ec6 0x5341b6402b81ba 0xac0dc80570276))) (q (q (w 0x10c029801501ba 0x85a00ac2310002 0xe2a015ca21008e 0x23c02a88f90b6a) (w 0x10c029803504da 0x5600a82310002 0xc61788131119d 0x203447f810b0f41)) (q (w 0x6340dd800a8067 0xc400f88d0806b 0xd940c6813b006a 0x2cfa00fc1050cc2) (w 0x2c0e0801b1426 0xb0409381b50376 0x414330801f031e 0xc8c3a6820f0ec6))))) (q (q (q (q (w 0x7e01880328017 0x20243ab8ba711a1 0x634039813b003e 0x7e082866106ca) (w 0x1b6c2698421020d 0x1cec2f981b9099a 0x4191874d041e 0x181c0198c728063)) (q (w 0x1b6c27482728067 0x13342698039044a 0x17cc018874b03aa 0xb0425a81270066) (w 0x2c00f818f03a2 0x1d34082899f002a 0x642005c0010646 0x19840ff82dd000a))) (q (q (w 0x161af89b9020a 0x561628333062d 0xb542c9855f03b1 0x8e411a85511ace) (w 0x15400280d9022e 0x253c4dc82dd03fe 0x7e400a874d06be 0xbe2002c323134a)) (q (w 0xea4134844508ee 0x267c0a8827901ee 0x7e1af894f020a 0xf8c12c881f026d) (w 0xb342c982b7077e 0x22fc02888b90aa2 0x224047807d003e 0x253c00a800500e2)))) (q (q (q (w 0xc8c3a689a506be 0x347200fc00103f2 0x45c110823905fa 0xb741f9805501b2) (w 0x7e42b983230e9a 0x1e82018c35f129e 0x23c03e88c51a16 0x24142b985890062)) (q (w 0x7e400f883d03aa 0x41af894f0b96 0x1bd419d848e803f 0xf6c2cc87270e52) (w 0xee4129847d093a 0x1d4c0f88313062a 0xc608b8607041e 0xadc19b822104a5))) (q (q (w 0xc400a827d04fe 0x64406c81170067 0x1d4c082866105ba 0x26941af89b9041e) (w 0x239441783230e9a 0x10fa01ac60711f2 0x1e6413c8477024a 0x1c4047807d117a)) (q (w 0x400f88ff006a 0x12c00e401f8b96 0xefc22e82650b76 0x111415a401d80aa) (w 0xa4c68b861f0bca 0x9c1f987fb0636 0x7415b8023076a 0x17cc00a8589059a)))))) (q (q (q (q (q (w 0x7e46b3859314b6 0x28e4406880713f2 0x7c3f68801100a 0x1d344d2835f129e) (w 0xcf200fc0010646 0xbb42368285081e 0xeaa011c0e10142 0xacc01181fb004e)) (q (w 0x41433082dd0322 0xc8c3a685f30ec6 0x1d4c1af894f0426 0xd6c2364023841e) (w 0x28417e886705da 0x2240418c1901ee 0x84c070802300e2 0x21d4639886f0be6))) (q (q (w 0x21b43f980db0e96 0x1d3400f881310d2 0xd7c1918753129e 0x2e0058001041e) (w 0x47200ec2b70039 0xfcc02a8221046a 0x1d1423b805c806b 0x6a01bc0711832)) (q (w 0xe6126879b0382 0x6ec01dc0590f8d 0x15c08980eb0036 0xb04088831d0236) (w 0x42c01c8231031e 0xc8c4d2835f129e 0x7201cc1f902de 0x142c982cd0112)))) (q (q (q (w 0x242404e8901024e 0xba401c883711da 0xc8c3a6835f129e 0x34c0e08108800b) (w 0x26e42fa879901ba 0x23ec47c85b506be 0xdf40f488cc803b 0x8d411c81d90ca6)) (q (w 0x23fc2da898d003a 0x20bc47288fb11f2 0x41433082e9000a 0x3a002c20f0e76) (w 0x164406401d87a6 0x2014404880703f2 0x161af894f000a 0x63c1608c730be5))) (q (q (w 0x1d340b780430462 0x4002874b0646 0x2e00f80058016 0x1fcc1af894f006d) (w 0x31cc011401f90de 0x1d3400f887501b6 0x21b443488130646 0x2c437874b0fe6)) (q (w 0x1efa002c001000a 0x1ed2005c7990376 0x1894005401f8376 0x414330836d0226) (w 0x3a005c1450002 0xeac3c187a10b22 0x9a400d84771ace 0xea413c81f901ee))))) (q (q (q (q (w 0x7e41af894f02a2 0x163400740238002 0x1e6c3c18d670756 0x742b9400f83f2) (w 0x253c41b809d14b6 0x1f0201bc1f906be 0xdc00781bb0076 0x1ac1af894f0046)) (q (w 0x1c41b681130c4a 0x41433081910106 0x1400581f9028a 0x741d5400f8002) (w 0x3c45f881f1ace 0xd7c4a7800b03f2 0x644041836d00d6 0x140a281050cc2))) (q (q (w 0xb3415b400b8002 0xd430385930be6 0xc8c3a6860d00aa 0x359c0fc83ab07a6) (w 0x74a007c35f129e 0x9c567831b065e 0x26941f9800f0526 0x16240fc83ab0646)) (q (w 0x172c1af894f1ace 0x104c03083fe803b 0x1fb400e80710886 0xeac1d889f91002) (w 0xa9a011c1f9100e 0x13dc2e783e106a6 0xcd4002814507e6 0xeac1e98105133e)))) (q (q (q (w 0x14c11a81d903f2 0x1d344fc860d1002 0x20242c787ed0646 0xd7c4a788071ace) (w 0x9e000800b100a 0x1c413a83d50879 0x14c55d83ef004e 0x29ac00280231012)) (q (w 0xeac1d889f906be 0x2c40281f9100e 0x6d41f340238002 0x3c397842907c2) (w 0xed440087ed0b96 0x3e00081f90756 0x3c40482bb004d 0xd7c53580230ff6))) (q (q (w 0x7e440383ab13f2 0x2e000800b100a 0x8ec1f780e90aed 0x16d455d827704ea) (w 0x83c39d88710086 0xd4453783230e42 0x1c4437886d0e96 0x3c23b8028801f)) (q (w 0x6443c4886300e2 0x1fcc436862500d6 0x1a34390800b0e96 0x140a283350646) (w 0x440ae40058002 0x1bcc330867f005a 0x141c154400b820a 0x231c59f82390702))))))) (q (q (q (q (q (q (w 0x238c18f8caf11ae 0x1bcc00580570036 0x1abc0ff820f0ec6 0xb7408b8115066a) (w 0x408286610322 0x24241d980328017 0x1b2400588ed1202 0x7fc2b6820f0ea6)) (q (w 0x45c08a83350d5e 0x414330819105ba 0x5f40af400b8002 0x23143da833f050a) (w 0x44c0058d590682 0x41433082dd0322 0x1f62005c20f0ec6 0x4426817d036a))) (q (q (w 0xdb4089801e801f 0xd04142884d001e 0x356419f820f0ec6 0x14005808f118a) (w 0xb5c062400b8002 0x235412288e307ea 0xc4401082b6801f 0x94c13f8015066e)) (q (w 0x6c00786070062 0x210c05f858900ae 0x83c3a986c90ada 0x6442e583230e9a) (w 0xcd4357800103fe 0xb7408b8115021a 0x3e07981050cc2 0x22fc1a080331189)))) (q (q (q (w 0x45408b800f1172 0x15b416e819103fe 0x1b2435781050cc2 0x172c1078753066a) (w 0x142c125400f8002 0x68c45a84d3029a 0x83c3a980bf0b12 0xd0446288430fb2)) (q (w 0x3c426808f036a 0x407980050016 0x14344168c428017 0x201c00087fd065a) (w 0x1fec40481050de6 0x25d403a400f8016 0xce426983a70f4a 0x162412981a3065a))) (q (q (w 0x28e44068843017e 0x1bcc0798005001e 0x41078753020a 0xfa2007c00b0ff6) (w 0xf8429a822b036a 0x4005800f109a 0x1c2c5b6844e8023 0x1f24621820f0ec6)) (q (w 0x4451c82bd036a 0x1fec007884d0102 0x612005c0010016 0x3e5238b790452) (w 0x14005800101e6 0x9412080c68017 0x1fcc0358c1910ca 0x13c433401190c6))))) (q (q (q (q (w 0x408287010022 0x844003800b0fe6 0x1612f80050016 0x862003c3c9035d) (w 0x2f3c0d7400b8252 0x1a004c0090252 0xe9a003c12902d2 0x22dc3c98caf0102)) (q (w 0x1bcc4cf81a90862 0x97c04f83b1020a 0x69c00d800101e6 0x123415b4011800a) (w 0x7742c98195076a 0x1b6c47183ab002a 0x219c463821711b6 0x6a421888d7116e))) (q (q (w 0x267c364872114de 0x41419a832306a2 0x6c000825f0022 0x12008c005034e) (w 0x34ca004c0110012 0xec424483f70656 0x47c26981af099a 0x6a4509806d018a)) (q (w 0x97c00080070252 0x240b48163028a 0x1e82003c011000a 0x194491817f00b2) (w 0x121c23d400980c6 0x267c509802b0012 0x6c1918721020a 0x407980ab04be)))) (q (q (q (w 0x6840d481a704be 0x2600280070152 0x1741d880a30129 0x47c032844502f2) (w 0x2ac1918721018a 0x296401f401181e6 0x26ec10b88e30f72 0x284c004801110ce)) (q (w 0xcd436484250342 0x407980ab0036 0x1c0d380a904be 0x173c6b34009800a) (w 0x9f40ab861b023e 0x267c06180a50056 0x1c8419a86af020a 0x2df2008ca130646))) (q (q (w 0x5e42a883b114b6 0x31408f844500ca 0x97c00d83230e42 0x236c36d801c802b) (w 0x4400a88d710ce 0x284c0ce807103fe 0x6a400481a10246 0x6c05583350d5e)) (q (w 0x40d380a901e6 0x26003825f000a 0x25419582a10189 0x5140e581cd197a) (w 0x3c0b4816302d6 0x4004800b01e6 0x6003825f000a 0x5dc00081ad0009)))))) (q (q (q (q (w 0x2002c00d0003 0xe5c0004007873a 0x2e1c980008013 0x2006c3a10001) (w 0x5c00040118026 0x561ca80008027 0x200bc81b0001 0x4c017401b913a)) (q (w 0x17a00ec011000a 0x224444c800108a6 0x4400980010dd6 0x38c268401f800a) (w 0x2400080050026 0x7c07e830d0016 0x56a00fc2e10002 0x1c00580011612))) (q (q (w 0x62003c009001a 0x2d0c1fe400d8172 0x400580091122 0xb72010c0010ff2) (w 0x2c00487f91686 0x1fc00640098002 0x400f889100e2 0x84004801d000a)) (q (w 0x312006c0010ff2 0xe6c1b3835701be 0x1c0cf88a3197a 0x1cd4223844d0e02) (w 0x41437985130032 0x229c006889507ea 0x5c00d88991122 0x400980050022)))) (q (q (q (w 0xbbc0a782fc800f 0x67c3d987d7075a 0x3444a8891034a 0x400d80171132) (w 0x1c04d8087011a 0x4c00280111122 0x29c00681ad0002 0x362128007801a)) (q (w 0x5e44c805f0001 0x10f400c844508ea 0x1fe4004807100fa 0x2c00280070002) (w 0x5c0004009802a 0x5c22282f6802f 0x24a00bc001000e 0x6414e83f307e2))) (q (q (w 0x35405e81ab0b16 0x3e400788a3002e 0x2c00380091646 0x340028001002a) (w 0x29c00880130006 0x2c22180068007 0x1fe40004005802a 0x1c400240018006)) (w 0xb7408681ce8007 0x400580030026 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h31 h55 h59 h61 h62 h80 h95 h96 h107 h109 h111 h117 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577925 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3973,(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,Z1905,(R u125 Z2957 125)⟩,⟨⟨Z310,Z4057,Z310,Z310⟩,Z1156,Z2057,Z3458⟩,⟨⟨Z504,(R Z4158 u117 117),Z504,Z504⟩,(R u82 Z1325 82),Z2331,Z3739⟩,⟨(R Z695 u16 16),(R Z1551 u126 126),(R (R Z2641 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u98 Z1949 98),(R Z3092 u59 59)⟩,⟨⟨Z340,Z4091,Z340,Z340⟩,Z1201,(R u34 Z2125 34),Z3524⟩,⟨Z550,Z1370,(R (R Z2376 u109 109) u126 126),Z3787⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1732 98),(R Z2697 u124 124),(R Z3916 u124 124)⟩⟩,⟨⟨⟨Z194,Z4017,Z194,Z194⟩,Z1052,(R (R Z2009 u111 111) u119 119),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z372,Z4110,Z372,Z372⟩,Z1235,(R u107 Z2198 107),Z3574⟩,⟨(R u80 Z610 80),(R u96 Z1426 96),(R Z2460 u16 16),Z3829⟩,⟨(R u96 (R u80 Z823 80) 96),(R u107 Z1781 107),Z2776,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4037,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z2029,Z3337⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1277,Z2243,Z3637⟩,⟨Z646,(R u125 Z1493 125),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3977,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u34 Z1916 34),Z2968⟩,⟨⟨Z317,Z4061,Z317,Z317⟩,(R Z1176 u95 95),Z2064,Z3464⟩,⟨⟨(R Z510 u66 66),(R Z4163 u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1334 82),(R u62 Z2337 62),Z3758⟩,⟨Z724,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2647,Z3901⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1000 82),Z1965,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z344,Z4095,Z344,Z344⟩,Z1212,(R u34 Z2134 34),Z3539⟩,⟨(R u107 Z556 107),(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),Z3799⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1739 98),Z2710,Z3921⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4022,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u117 117),Z2014,(R u63 Z3272 63)⟩,⟨⟨(R u80 Z388 80),(R Z4125 u109 109),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1247,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3579⟩,⟨Z620,Z1447,(R u80 Z2476 80),Z3833⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z1792 107),(R (R Z2804 u117 117) u126 126),Z3940⟩⟩,⟨⟨⟨Z281,Z4042,Z281,Z281⟩,(R u82 Z1115 82),Z2040,Z3385⟩,⟨⟨(R u65 Z446 65),(R Z4143 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R u107 Z2256 107),Z3651⟩,⟨Z656,(R u62 Z1509 62),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),Z2912,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R u34 Z1924 34),(R u62 Z2978 62)⟩,⟨⟨Z323,Z4080,Z323,Z323⟩,(R (R Z1181 u95 95) u119 119),(R Z2088 u43 43),Z3489⟩,⟨Z517,Z1344,(R u62 Z2343 62),Z3762⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 (R u1 Z1669 1) 34),Z2655,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R Z1983 u55 55),(R u62 Z3197 62)⟩,⟨⟨Z348,(R Z4099 u124 124),Z348,Z348⟩,(R u96 Z1217 96),(R u98 Z2148 98),Z3545⟩,⟨Z565,Z1397,(R u63 Z2398 63),Z3805⟩,⟨(R u96 (R u80 Z815 80) 96),Z1746,(R (R Z2726 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),Z2018,Z3321⟩,⟨⟨(R u1 Z408 1),(R Z4129 u109 109),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1259,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3595⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2499,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),(R Z2880 u55 55),Z3944⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,Z1129,Z2044,Z3417⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1299 18),Z2291,Z3684⟩,⟨(R Z668 u109 109),(R Z1521 u32 32),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z922,Z1854,(R (R Z2933 u59 59) u61 61),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3986,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z970,(R u98 Z1942 98),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨Z333,Z4086,Z333,Z333⟩,Z1188,(R Z2115 u109 109),Z3500⟩,⟨(R u107 Z542 107),(R (R Z1364 u31 31) u59 59),(R u62 Z2349 62),Z3773⟩,⟨(R u80 Z752 80),(R u98 (R u65 Z1695 65) 98),Z2670,Z3912⟩⟩,⟨⟨⟨Z146,Z4010,Z146,Z146⟩,Z1039,Z1997,(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z353,Z4106,Z353,Z353⟩,(R u96 Z1225 96),(R u98 Z2158 98),Z3559⟩,⟨(R Z590 u16 16),Z1404,Z2456,Z3823⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1770 u43 43),(R u62 Z2761 62),Z3931⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),Z2025,Z3328⟩,⟨⟨(R u1 Z420 1),Z4134,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1265,Z2239,Z3620⟩,⟨Z633,(R u125 Z1482 125),(R Z2539 u117 117),Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1812 34),Z2897,Z3949⟩⟩,⟨⟨⟨Z306,Z4052,Z306,Z306⟩,(R (R Z1151 u31 31) u55 55),Z2051,Z3439⟩,⟨⟨Z471,(R Z4153 u117 117),Z471,Z471⟩,Z1311,(R Z2300 u61 61),Z3733⟩,⟨Z679,Z1532,Z2623,Z3885⟩,⟨Z935,Z1874,(R u125 Z2943 125),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3974,(R u1 Z9 1),(R u1 Z9 1)⟩,Z948,(R u34 Z1906 34),(R Z2962 u123 123)⟩,⟨⟨Z314,Z4058,Z314,Z314⟩,Z1158,Z2059,Z3460⟩,⟨⟨(R Z506 u66 66),(R Z4159 u117 117),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1328 82),(R u62 Z2332 62),Z3741⟩,⟨(R u80 Z700 80),(R u96 (R u80 Z1644 80) 96),(R (R Z2642 u119 119) u123 123),Z3898⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3997 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),Z1955,(R Z3093 u59 59)⟩,⟨⟨Z341,Z4092,Z341,Z341⟩,(R Z1203 u32 32),(R u34 Z2128 34),Z3527⟩,⟨(R u107 Z551 107),Z1375,(R (R Z2378 u109 109) u126 126),Z3789⟩,⟨(R u80 Z807 80),(R u98 Z1735 98),(R Z2699 u124 124),Z3918⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4018,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1063,(R (R Z2010 u111 111) u119 119),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R Z377 u16 16),Z4111,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1236,(R u107 Z2200 107),Z3575⟩,⟨Z615,(R u96 Z1432 96),(R Z2461 u16 16),Z3830⟩,⟨(R u80 Z825 80),(R u107 Z1789 107),Z2795,Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z2030,Z3339⟩,⟨⟨Z429,(R Z4139 u124 124),Z429,Z429⟩,Z1282,(R u107 Z2250 107),Z3639⟩,⟨Z647,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3978,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u34 Z1917 34),Z2969⟩,⟨⟨Z318,Z4062,Z318,Z318⟩,(R (R Z1177 u95 95) u119 119),Z2070,Z3465⟩,⟨⟨(R Z511 u66 66),(R Z4165 u124 124),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1337,(R u62 Z2339 62),Z3759⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2652,Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),Z1971,(R (R u125 (R (R Z3175 u109 109) u117 117) 125) u126 126)⟩,⟨⟨Z345,Z4096,Z345,Z345⟩,(R u96 Z1213 96),(R u34 Z2135 34),Z3540⟩,⟨(R u107 Z557 107),(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3800⟩,⟨(R u80 Z812 80),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4024 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1075 u117 117),Z2015,Z3317⟩,⟨⟨(R u80 Z399 80),(R Z4126 u109 109),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1248,(R (R u107 Z2218 107) u111 111),Z3589⟩,⟨Z621,Z1455,(R u80 Z2479 80),Z3835⟩,⟨(R u18 (R u1 Z838 1) 18),Z1795,Z2859,Z3941⟩⟩,⟨⟨⟨Z282,Z4043,Z282,Z282⟩,(R u82 Z1120 82),Z2041,Z3399⟩,⟨⟨(R u65 Z447 65),(R Z4144 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),(R u107 Z2258 107),Z3663⟩,⟨Z658,(R u62 Z1510 62),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2920,(R Z3959 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,(R u98 Z1932 98),Z2989⟩,⟨⟨Z329,(R Z4083 u109 109),Z329,Z329⟩,Z1182,(R u107 Z2093 107),Z3491⟩,⟨Z518,Z1349,Z2344,Z3763⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R u65 Z1689 65) 98),Z2656,Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4007 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R Z1984 u55 55),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨Z349,(R Z4100 u124 124),Z349,Z349⟩,Z1218,(R u98 Z2151 98),Z3546⟩,⟨Z569,Z1398,(R u63 Z2402 63),Z3806⟩,⟨(R u80 Z816 80),Z1753,Z2753,Z3927⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1082 18),Z2019,Z3323⟩,⟨⟨(R u1 Z411 1),(R Z4130 u109 109),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2223,Z3596⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),Z2511,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),(R Z2881 u55 55),Z3945⟩⟩,⟨⟨⟨Z302,Z4047,Z302,Z302⟩,Z1130,Z2045,Z3432⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R u18 Z1303 18),Z2294,Z3686⟩,⟨(R Z669 u109 109),(R u96 Z1527 96),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z924,Z1860,(R (R Z2934 u59 59) u61 61),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3990,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u98 Z1943 98),Z3085⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,Z1189,Z2117,Z3505⟩,⟨(R u107 Z545 107),(R (R Z1366 u31 31) u59 59),Z2351,Z3774⟩,⟨(R u80 Z755 80),(R u34 (R Z1729 u2 2) 34),Z2673,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,Z1044,(R (R Z2005 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨⟨Z357,Z4107,Z357,Z357⟩,(R u96 Z1226 96),(R u98 Z2160 98),Z3560⟩,⟨(R u80 Z592 80),Z1410,(R Z2457 u16 16),Z3826⟩,⟨(R u96 (R u80 Z820 80) 96),(R u107 Z1777 107),(R u62 Z2762 62),Z3932⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4032 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1095 18),Z2026,Z3331⟩,⟨⟨(R u1 Z421 1),Z4135,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,Z2240,Z3632⟩,⟨Z634,Z1490,Z2541,Z3863⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2898,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z307,Z4053,Z307,Z307⟩,(R (R Z1153 u31 31) u55 55),Z2052,Z3445⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,(R u82 Z1316 82),(R Z2302 u61 61),Z3735⟩,⟨Z680,Z1534,Z2624,Z3886⟩,⟨Z936,Z1877,(R u125 Z2944 125),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3975,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u34 Z1910 34),Z2965⟩,⟨⟨Z315,Z4059,Z315,Z315⟩,Z1161,Z2060,Z3462⟩,⟨⟨(R Z507 u66 66),(R (R Z4160 u117 117) u124 124),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1329 82),Z2333,Z3745⟩,⟨(R u80 Z711 80),(R u96 (R u80 Z1646 80) 96),(R (R Z2645 u119 119) u123 123),Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3998 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z997 82),Z1958,(R Z3094 u59 59)⟩,⟨⟨Z342,(R Z4093 u117 117),Z342,Z342⟩,(R Z1208 u32 32),(R u34 Z2131 34),Z3536⟩,⟨(R u107 Z554 107),Z1381,(R (R Z2379 u109 109) u126 126),Z3792⟩,⟨(R u80 Z808 80),(R u98 Z1736 98),Z2706,Z3919⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1071 u117 117),Z2011,(R u63 Z3269 63)⟩,⟨⟨(R Z378 u16 16),(R Z4112 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1239,(R u107 Z2205 107),Z3577⟩,⟨Z618,(R u96 Z1437 96),Z2472,Z3831⟩,⟨Z830,(R u107 Z1790 107),(R (R Z2800 u117 117) u126 126),Z3937⟩⟩,⟨⟨⟨Z244,(R Z4040 u109 109),Z244,Z244⟩,(R u82 Z1109 82),Z2031,Z3341⟩,⟨⟨(R u65 Z440 65),Z4141,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1285,(R u107 Z2253 107),Z3641⟩,⟨Z650,Z1500,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3979 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u34 Z1918 34),(R u62 Z2972 62)⟩,⟨⟨Z319,(R Z4063 u124 124),Z319,Z319⟩,(R (R Z1179 u95 95) u119 119),Z2083,Z3467⟩,⟨Z512,Z1341,(R u62 Z2341 62),Z3760⟩,⟨(R Z746 u16 16),(R u34 (R u1 Z1666 1) 34),Z2653,Z3905⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1009 82),(R Z1979 u55 55),(R u62 Z3194 62)⟩,⟨⟨Z346,Z4097,Z346,Z346⟩,Z1215,(R u34 Z2137 34),Z3542⟩,⟨(R u107 Z558 107),(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3801⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4025,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z2016,Z3318⟩,⟨⟨Z402,(R Z4127 u109 109),Z402,Z402⟩,Z1251,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3591⟩,⟨Z622,Z1464,(R (R Z2482 u111 111) u128 128),Z3837⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2871,Z3942⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4044,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1121 82),Z2042,Z3405⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1293 18),(R Z2275 u124 124),Z3670⟩,⟨(R Z666 u109 109),(R u62 Z1519 62),Z2594,Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,Z2922,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u98 Z1936 98),Z3001⟩,⟨⟨Z330,(R Z4084 u109 109),Z330,Z330⟩,Z1185,(R u107 Z2094 107),Z3495⟩,⟨Z524,Z1355,(R u62 Z2345 62),Z3764⟩,⟨(R Z750 u31 31),(R u98 (R u65 Z1692 65) 98),Z2664,Z3910⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,Z1985,(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨Z350,(R Z4104 u109 109),Z350,Z350⟩,(R u96 Z1222 96),(R u98 Z2154 98),Z3547⟩,⟨Z574,Z1402,Z2435,Z3809⟩,⟨(R u96 (R u80 Z817 80) 96),Z1765,(R u62 Z2755 62),Z3928⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4029 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),Z2020,Z3325⟩,⟨⟨(R u1 Z414 1),(R (R Z4131 u109 109) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1262,Z2235,Z3604⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),Z2512,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R Z2883 u55 55),Z3947⟩⟩,⟨⟨⟨Z303,(R Z4048 u124 124),Z303,Z303⟩,Z1132,Z2046,Z3434⟩,⟨⟨Z459,(R Z4149 u124 124),Z459,Z459⟩,(R u18 Z1306 18),(R Z2297 u61 61),Z3697⟩,⟨(R Z670 u109 109),(R u96 Z1528 96),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z926,Z1866,(R (R Z2935 u59 59) u61 61),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),(R u98 Z1944 98),Z3086⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,Z1192,(R u34 Z2119 34),Z3517⟩,⟨(R u107 Z547 107),(R (R Z1367 u31 31) u59 59),Z2368,Z3784⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1730 98),Z2679,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4013 u124 124),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1048,(R Z2006 u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z359,Z4108,Z359,Z359⟩,(R u96 Z1228 96),(R u98 Z2163 98),Z3570⟩,⟨(R u80 Z597 80),(R u96 Z1421 96),(R Z2458 u16 16),Z3827⟩,⟨(R u80 Z821 80),Z1778,(R u62 Z2767 62),Z3933⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1100,Z2027,Z3333⟩,⟨⟨(R u1 Z423 1),(R Z4136 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1273,Z2241,Z3633⟩,⟨Z643,(R u125 Z1491 125),(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u82 Z902 82),(R u34 Z1815 34),Z2904,Z3952⟩⟩,⟨⟨⟨Z308,(R Z4055 u109 109),Z308,Z308⟩,(R (R Z1154 u31 31) u55 55),Z2054,Z3452⟩,⟨⟨(R Z484 u2 2),Z4155,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1319 82),Z2329,Z3737⟩,⟨Z681,(R u96 Z1538 96),Z2630,Z3895⟩,⟨Z937,Z1882,(R u125 Z2955 125),(R Z3971 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R u34 Z1911 34),(R u62 Z2966 62)⟩,⟨⟨Z316,(R Z4060 u117 117),Z316,Z316⟩,Z1167,Z2063,Z3463⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1332 82),(R u62 Z2335 62),Z3756⟩,⟨Z722,(R u96 (R u80 Z1649 80) 96),(R (R Z2646 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),Z1962,(R Z3096 u59 59)⟩,⟨⟨Z343,(R Z4094 u117 117),Z343,Z343⟩,(R u96 Z1210 96),(R u34 Z2132 34),Z3538⟩,⟨Z555,(R (R Z1389 u95 95) u123 123),(R (R Z2380 u109 109) u126 126),Z3793⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1737 98),Z2707,Z3920⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4021,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u117 117),Z2013,(R u63 Z3270 63)⟩,⟨⟨(R u80 Z387 80),(R Z4124 u109 109),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1242,(R u107 Z2211 107),Z3578⟩,⟨Z619,(R Z1444 u124 124),(R u80 Z2474 80),Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R (R Z2801 u117 117) u126 126),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4041,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1113 82),Z2039,Z3375⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,(R u107 Z2254 107),Z3644⟩,⟨Z652,(R u62 Z1507 62),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R Z2911 u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R u34 Z1922 34),(R u62 Z2977 62)⟩,⟨⟨Z320,Z4079,Z320,Z320⟩,(R (R Z1180 u95 95) u119 119),(R Z2086 u43 43),Z3488⟩,⟨Z513,Z1343,Z2342,Z3761⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 (R u1 Z1668 1) 34),Z2654,Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R Z1982 u55 55),(R u62 Z3196 62)⟩,⟨⟨Z347,Z4098,Z347,Z347⟩,(R u96 Z1216 96),(R u98 Z2145 98),Z3543⟩,⟨Z559,Z1394,(R u63 Z2396 63),Z3803⟩,⟨(R u80 Z814 80),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z2017,Z3319⟩,⟨⟨Z406,(R (R Z4128 u109 109) u117 117),Z406,Z406⟩,Z1256,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3594⟩,⟨Z625,(R (R Z1469 u31 31) u61 61),Z2488,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2878,Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4045 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1126,Z2043,Z3412⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1297 18),Z2285,Z3680⟩,⟨(R Z667 u109 109),(R u62 Z1520 62),Z2598,Z3880⟩,⟨Z917,Z1852,Z2932,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u98 Z1937 98),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨Z332,Z4085,Z332,Z332⟩,Z1186,(R u107 Z2106 107),Z3496⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R u62 Z2348 62),Z3765⟩,⟨(R u80 Z751 80),(R u98 (R u65 Z1694 65) 98),Z2665,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z1991,(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨Z351,Z4105,Z351,Z351⟩,(R u96 Z1223 96),(R u98 Z2157 98),Z3553⟩,⟨(R Z588 u16 16),Z1403,Z2446,Z3814⟩,⟨(R u80 Z818 80),(R Z1768 u43 43),Z2756,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),Z2021,Z3327⟩,⟨⟨(R u1 Z417 1),Z4133,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1264,Z2236,Z3613⟩,⟨Z632,(R u125 Z1480 125),(R Z2537 u117 117),Z3860⟩,⟨(R u18 Z894 18),(R u34 Z1811 34),(R Z2884 u55 55),Z3948⟩⟩,⟨⟨⟨Z305,Z4051,Z305,Z305⟩,Z1141,Z2047,Z3437⟩,⟨⟨Z460,(R Z4150 u124 124),Z460,Z460⟩,(R u18 Z1308 18),(R Z2299 u61 61),Z3703⟩,⟨Z671,(R u96 Z1529 96),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z934,Z1867,(R (R Z2938 u59 59) u61 61),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3993,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u98 Z1948 98),Z3091⟩,⟨⟨Z336,Z4090,Z336,Z336⟩,Z1198,(R u34 Z2122 34),Z3521⟩,⟨(R u107 Z548 107),Z1369,Z2370,Z3786⟩,⟨(R u80 Z805 80),(R u98 Z1731 98),Z2680,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4014 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1051,(R (R Z2008 u111 111) u119 119),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z363,(R Z4109 u117 117),Z363,Z363⟩,Z1231,Z2166,Z3572⟩,⟨(R u80 Z608 80),(R u96 Z1425 96),(R Z2459 u16 16),Z3828⟩,⟨(R u96 (R u80 Z822 80) 96),(R u107 Z1780 107),(R u62 Z2768 62),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z2028,Z3335⟩,⟨⟨(R u1 Z424 1),Z4137,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1274,Z2242,Z3635⟩,⟨Z645,(R u125 Z1492 125),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u82 Z903 82),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨Z309,Z4056,Z309,Z309⟩,(R (R Z1155 u31 31) u55 55),Z2055,Z3456⟩,⟨⟨Z486,(R Z4156 u124 124),Z486,Z486⟩,(R u82 Z1322 82),Z2330,Z3738⟩,⟨(R Z694 u16 16),(R u96 Z1540 96),Z2636,Z3896⟩,⟨Z940,(R (R Z1903 u109 109) u117 117),(R u125 Z2956 125),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
